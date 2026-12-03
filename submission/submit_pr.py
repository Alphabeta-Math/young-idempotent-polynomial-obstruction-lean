#!/usr/bin/env python3
"""Submit the frozen, verified batch once; safely retry transient GitHub failures."""
from pathlib import Path
from datetime import datetime, timezone, timedelta
import fcntl
import hashlib
import json
import subprocess

ROOT = Path(__file__).resolve().parents[1]
RUNTIME = ROOT / 'submission/official-checker/runtime'
STATUS = ROOT / 'submission/upstream/pr-status.json'
REPO = 'lefttosolve2/open-math-agents'
OWNER = 'Alphabeta-Math'
BRANCH = 'mo-469530-clean-20261203'
OLD_BRANCHES = ('mo-469530-verified-20261203', 'mo-469530-young-collapse-20261203')
TIMER = 'young-collapse-pr-retry.timer'
FILES = {
    'statements/mo-469530.lean': ('submission/StatementCandidate.lean',
        'b6a71dd21bb03824cf4a8bd051c64c6e978905eb3daa41ad623f5a701e4242d4'),
    'proofs/mo-469530.lean': ('submission/compat4.33/OfficialDisproofCandidate.lean',
        '1120b6e20fe00504d2871544077a5fa5b32a0f78edeb6588c412a752a344edca'),
}


def gh(*args):
    r = subprocess.run(['gh', 'api', '--include', *args], text=True, capture_output=True, timeout=75)
    headers, separator, body = r.stdout.partition('\n\n')
    if r.returncode:
        details = [line for line in headers.splitlines()
                   if line.startswith('HTTP/') or line.lower().startswith('x-github-request-id:')]
        details.append(r.stderr.strip() or 'Empty GitHub response')
        raise RuntimeError('; '.join(details))
    if not separator:
        raise RuntimeError('GitHub returned no HTTP response body')
    try:
        return json.loads(body)
    except json.JSONDecodeError as error:
        raise RuntimeError(f'GitHub returned invalid or empty JSON ({headers.splitlines()[0]})') from error


def lookup():
    found = []
    for branch in (BRANCH, *OLD_BRANCHES):
        found += gh('--method', 'GET', f'repos/{REPO}/pulls',
                    '-f', f'head={OWNER}:{branch}', '-f', 'state=all', '-F', 'per_page=20')
    if len(found) > 1:
        raise RuntimeError('Multiple matching PRs; stop rather than create a duplicate')
    return found[0] if found else None


def save(data):
    data['checked_at'] = datetime.now(timezone.utc).isoformat()
    STATUS.parent.mkdir(exist_ok=True)
    STATUS.write_text(json.dumps(data, indent=2) + '\n')
    print(json.dumps(data), flush=True)


def main():
    state = json.loads((ROOT / 'state.json').read_text())
    assert state['complete'] and state['proofGraph']['verified']
    assert subprocess.check_output(['git', 'branch', '--show-current'], cwd=ROOT,
                                   text=True).strip() == 'main'
    assert len(state['proved']) == len(state['plan']['items']) == 20
    for name, digest in state['proved'].items():
        assert hashlib.sha256((ROOT / f'Proofs/{name}.lean').read_bytes()).hexdigest() == digest
    blobs = {}
    for target, (source, digest) in FILES.items():
        data = (ROOT / source).read_bytes()
        assert hashlib.sha256(data).hexdigest() == digest
        blobs[target] = hashlib.sha1(b'blob ' + str(len(data)).encode() + b'\0' + data).hexdigest()
    for kind in ('statement', 'proof'):
        verdict = ROOT / f'submission/official-checker/receipts/{kind}-verdict.json'
        assert json.loads(verdict.read_text())['verdict'] == 'accepted'
    assert json.loads((ROOT / 'publication/live-verification.json').read_text())['published']
    assert hashlib.sha256((ROOT / 'english/young-idempotent-polynomial-obstruction.pdf')
                          .read_bytes()).hexdigest() == \
        '27448204b97de76b92899f72660ff6a308825bd45a7c42fbd069ae38ca7f44f9'
    assert gh('user')['login'] == OWNER
    counter = RUNTIME / 'pr-retry-count.json'
    attempts = json.loads(counter.read_text())['attempts'] if counter.exists() else 0
    pr = lookup()
    if not pr:
        if attempts >= 12:
            save({'status': 'retry_limit_reached', 'pr_created': False, 'attempts': attempts})
            subprocess.run(['systemctl', '--user', 'stop', TIMER], check=False)
            return 0
        attempts += 1
        counter.write_text(json.dumps({'attempts': attempts}) + '\n')
        request = RUNTIME / 'verified-pr-request.json'
        request.write_text(json.dumps({
            'base': 'main', 'head': f'{OWNER}:{BRANCH}',
            'title': '[batch] mo-469530: state and disprove Young-idempotent polynomial collapse',
            'body': (ROOT / 'submission/PR-body.md').read_text(),
            'maintainer_can_modify': True, 'draft': False,
        }, ensure_ascii=True))
        try:
            pr = gh('--method', 'POST', f'repos/{REPO}/pulls',
                    '-H', 'X-GitHub-Api-Version: 2022-11-28', '--input', str(request))
        except Exception as error:
            # A failed response may still follow a successful mutation.
            pr = lookup()
            if not pr:
                save({'status': 'pending_github', 'pr_created': False,
                      'attempts': attempts, 'error': str(error),
                      'head': f'{OWNER}:{BRANCH}', 'automatic_retry_limit': 12})
                return 75
    number = pr['number']
    save({'status': 'created_awaiting_file_verification', 'pr_created': True,
          'number': number, 'url': pr['html_url'], 'state': pr['state']})
    changed = gh(f'repos/{REPO}/pulls/{number}/files', '-F', 'per_page=100', '--method', 'GET')
    assert len(changed) == 2 and {f['filename'] for f in changed} == set(FILES)
    assert all(f['sha'] == blobs[f['filename']] for f in changed)
    save({'status': 'submitted', 'pr_created': True, 'number': number,
          'url': pr['html_url'], 'state': pr['state'], 'attempts': attempts,
          'head_sha': pr['head']['sha'], 'files': [f['filename'] for f in changed],
          'review': 'Upstream CI and independent human source review remain separate.'})
    subprocess.run(['git', 'add', '--', str(STATUS.relative_to(ROOT))], cwd=ROOT, check=True)
    subprocess.run(['git', 'commit', '--only', '-m', f'Record LeftToSolve PR {number}',
                    '--', str(STATUS.relative_to(ROOT))], cwd=ROOT, check=True)
    subprocess.run(['git', 'push', 'origin', 'main'], cwd=ROOT, check=True)
    subprocess.run(['systemctl', '--user', 'stop', TIMER], check=False)
    return 0


if __name__ == '__main__':
    RUNTIME.mkdir(exist_ok=True)
    with (RUNTIME / 'pr-submit.lock').open('w') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        deadline_file = RUNTIME / 'pr-retry-deadline.json'
        if not deadline_file.exists():
            deadline_file.write_text(json.dumps({'deadline':
                (datetime.now(timezone.utc) + timedelta(hours=2)).isoformat()}) + '\n')
        deadline = datetime.fromisoformat(json.loads(deadline_file.read_text())['deadline'])
        if datetime.now(timezone.utc) > deadline:
            prior = json.loads(STATUS.read_text()) if STATUS.exists() else {}
            prior.update(status='retry_deadline_reached')
            prior.setdefault('pr_created', None)
            save(prior)
            subprocess.run(['systemctl', '--user', 'stop', TIMER], check=False)
            raise SystemExit(0)
        try:
            result = main()
        except AssertionError:
            prior = json.loads(STATUS.read_text()) if STATUS.exists() else {}
            prior.update(status='held_changed_inputs',
                         error='Verified inputs, account, or expected two-file diff changed.')
            prior.setdefault('pr_created', None)
            save(prior)
            subprocess.run(['systemctl', '--user', 'stop', TIMER], check=False)
            result = 1
        except (RuntimeError, subprocess.TimeoutExpired, json.JSONDecodeError) as error:
            prior = json.loads(STATUS.read_text()) if STATUS.exists() else {}
            prior.update(status='pending_github_verification' if prior.get('pr_created')
                         else 'pending_github', error=str(error))
            save(prior)
            result = 75
        raise SystemExit(result)
