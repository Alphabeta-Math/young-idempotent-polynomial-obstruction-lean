#!/usr/bin/env python3
"""Restore the exact Coxeter proof core and audit its imported declarations."""
from pathlib import Path
import fcntl
import hashlib
import json
import os
import re
import subprocess
import tarfile

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / 'evidence/type-a-owner-reuse'
meta = json.loads((OUT / 'manifest.json').read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
assert (ROOT / 'lean-toolchain').read_text().strip() == meta['lean']
pins = json.loads((ROOT / 'lake-manifest.json').read_text())
assert any(p['name'] == 'mathlib' and p['rev'] == meta['consumer_mathlib'] for p in pins['packages'])
expected = {}
for entry in meta['modules']:
    assert sha(ROOT / entry['source']) == entry['source_sha256']
    for suffix, digest in entry['artifacts'].items():
        expected['.lake/build/lib/lean/' + entry['module'].replace('.', '/') + '.' + suffix] = digest
archive = ROOT / meta['archive']['file']
assert sha(archive) == meta['archive']['sha256']
with tarfile.open(archive, 'r:gz') as tf:
    assert {member.name for member in tf.getmembers()} == set(expected)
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
with lock.open('a') as handle:
    fcntl.flock(handle, fcntl.LOCK_EX)
    run = subprocess.run(['lake', 'env', 'lean', '-j1', str(OUT / 'ConsumerImports.lean')],
                         cwd=ROOT, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
(OUT / 'ReplayAudit.log').write_text(run.stdout)
if run.returncode:
    raise SystemExit(run.stdout)
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
for name in ('TauCeti.permCoxeterSystem', 'TauCeti.permCoxeterSystem_simple'):
    hit = re.search("'" + re.escape(name) + r"' depends on axioms:\s*\[([^\]]*)\]", run.stdout)
    assert hit and {a.strip() for a in hit[1].split(',')} <= allowed, name
print('Restored exact Coxeter proof artifacts and passed the current-pin recursive axiom audit.')
