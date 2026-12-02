#!/usr/bin/env python3
"""Restore the exact compiled owner closure and perform its import/axiom audit."""
from pathlib import Path
import fcntl
import hashlib
import json
import os
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'evidence/owner-reuse'
meta = json.loads((OUT / 'manifest.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert (ROOT / 'lean-toolchain').read_text().strip() == meta['lean']
pins = json.loads((ROOT / 'lake-manifest.json').read_text())
assert any(p['name'] == 'mathlib' and p['rev'] == meta['mathlib']
           for p in pins['packages'])
expected = {}
for entry in meta['modules']:
    assert sha(ROOT / entry['source']) == entry['source_sha256']
    for suffix, digest in entry['artifacts'].items():
        name = '.lake/build/lib/lean/' + entry['module'].replace('.', '/') + '.' + suffix
        expected[name] = digest
archive = OUT / 'compiled-closure.tar.gz'
assert sha(archive) == (OUT / 'compiled-closure.sha256').read_text().split()[0]
with tarfile.open(archive, 'r:gz') as tf:
    assert {m.name for m in tf.getmembers()} == set(expected)
    for name, digest in expected.items():
        data = tf.extractfile(name).read()
        assert hashlib.sha256(data).hexdigest() == digest
        dest = ROOT / name
        dest.parent.mkdir(parents=True, exist_ok=True)
        if not dest.exists() or sha(dest) != digest:
            dest.write_bytes(data)
runtime = Path(os.environ.get('XDG_RUNTIME_DIR', '/tmp'))
identity = hashlib.sha256(str(ROOT).encode()).hexdigest()[:16]
lock = runtime / f'leanworkflow-{identity}.compile.lock'
command = ['lake', 'env', 'lean', '-j1', 'evidence/owner-reuse/Audit.lean']
with lock.open('a') as handle:
    fcntl.flock(handle, fcntl.LOCK_EX)
    run = subprocess.run(command, cwd=ROOT, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(OUT / 'ReplayAudit.log').write_text(run.stdout)
if run.returncode:
    raise SystemExit(run.stdout)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in ('MackeyDiagrams.AlgebraUpDot.eval',
             'MackeyDiagrams.AlgebraUpDot.eval_apply',
             'MackeyDiagrams.AlgebraUpDot.eval_ofGroupDot'):
    match = re.search("'" + re.escape(name) +
                      r"' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
    if not match or not {a.strip() for a in match[1].split(',')} <= allowed:
        raise SystemExit('Missing or disallowed axiom audit: ' + name)
print('Restored exact owner artifacts and passed their fresh recursive axiom audit.')
