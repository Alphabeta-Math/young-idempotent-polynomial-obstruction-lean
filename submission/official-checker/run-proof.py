#!/usr/bin/env python3
"""Run the unchanged cached checker locally, with a private FC root and one Lean worker."""
from pathlib import Path
import datetime, hashlib, json, os, subprocess, time, sys
R = Path(__file__).resolve().parent
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
p = json.loads((R / 'provenance.json').read_text())
for relative, expected in p['files'].items():
    assert sha(R / relative) == expected['sha256'], relative
proof_provenance = json.loads((R / 'proof-provenance.json').read_text())
assert sha(R / 'proofs/mo-469530.lean') == proof_provenance['proof_source_sha256']
fc = R / 'runtime/formal-conjectures'
assert subprocess.check_output(['git', '-C', str(fc), 'rev-parse', 'HEAD'], text=True).strip() == p['formal_conjectures_pin']
assert (fc / 'lean-toolchain').read_text().strip() == p['lean']
assert next(x['rev'] for x in json.loads((fc / 'lake-manifest.json').read_text())['packages'] if x['name'] == 'mathlib') == p['mathlib']
env = os.environ.copy()
env.pop('OMA_FC_TEMPLATE', None)
env.pop('OMA_CHECK_GIT_SOURCE', None)
env['OMA_FC'] = str(fc)
env['PATH'] = str(R / 'runtime/bin') + ':/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1/bin:' + env['PATH']
lock = '/run/user/1000/leanworkflow-43dcb9611a764282.compile.lock'
cmd = ['flock', lock, 'timeout', '--kill-after=8s', '1900s', 'bash', 'tools/check.sh', 'proofs/mo-469530.lean', 'receipts/proof-verdict.json']
start = time.monotonic()
run = subprocess.run(cmd, cwd=R, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
log = R / 'receipts/proof-check.log'; log.write_text(run.stdout)
receipt = {'time_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'command': cmd, 'cwd': str(R), 'exit_code': run.returncode, 'elapsed_seconds': time.monotonic()-start, 'statement_sha256': sha(R/'statements/mo-469530.lean'), 'proof_source_sha256': sha(R/'proofs/mo-469530.lean'), 'proof_provenance_sha256': sha(R/'proof-provenance.json'), 'checker_sha256': sha(R/'tools/check.sh'), 'lint_sha256': sha(R/'tools/lint.py'), 'provenance_sha256': sha(R/'provenance.json'), 'resource_shim_sha256': sha(R/'runtime/bin/lake'), 'resource_adjustment': 'Unchanged checker invokes PATH shim; only lake env lean gets -j1. Strict autoImplicit flags remain from trusted check.sh.', 'formal_conjectures_pin': p['formal_conjectures_pin'], 'lean': p['lean'], 'mathlib': p['mathlib'], 'log_sha256': sha(log), 'verdict_sha256': sha(R/'receipts/proof-verdict.json') if (R/'receipts/proof-verdict.json').exists() else None, 'scope': 'Local official-script proof checker; verdict records lint/compile/audit stage; not remote CI or native proof credit.', 'upstream_rebuild': False, 'shared_checkout_mutated': False}
(R/'receipts/proof-check-receipt.json').write_text(json.dumps(receipt, indent=2)+'\n')
print(run.stdout, end=''); print(json.dumps(receipt,indent=2)); sys.exit(run.returncode)
