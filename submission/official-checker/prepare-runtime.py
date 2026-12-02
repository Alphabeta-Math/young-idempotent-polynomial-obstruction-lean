#!/usr/bin/env python3
"""Recreate ignored local runtime from recorded local sources, without a network fetch."""
from pathlib import Path
import hashlib, json, shutil, subprocess
R = Path(__file__).resolve().parent
p = json.loads((R/'provenance.json').read_text())
sha = lambda x: hashlib.sha256(x.read_bytes()).hexdigest()
for relative, expected in p['files'].items():
    if expected.get('ignored_runtime_copy'):
        src = Path(expected['origin']); assert sha(src) == expected['sha256'], src
        dst = R/relative; dst.parent.mkdir(parents=True, exist_ok=True); shutil.copyfile(src,dst)
    else:
        assert sha(R/relative) == expected['sha256'], relative
if not (R/'data').exists(): (R/'data').symlink_to('runtime/data', target_is_directory=True)
fc = R/'runtime/formal-conjectures'
if not (fc/'.git').exists():
    subprocess.run(['git','init',str(fc)],check=True)
    (fc/'.git/objects/info/alternates').write_text(p['alternates_origin']+'\n')
    (fc/'.git/HEAD').write_text(p['formal_conjectures_pin']+'\n')
    subprocess.run(['git','-C',str(fc),'checkout',p['formal_conjectures_pin'],'--',*p['available_pinned_root_files']],check=True)
assert subprocess.check_output(['git','-C',str(fc),'rev-parse','HEAD'],text=True).strip() == p['formal_conjectures_pin']
for name in p['available_pinned_root_files']:
    expected = subprocess.check_output(['git','-C',str(fc),'show',p['formal_conjectures_pin']+':'+name])
    # check.sh may append only local merged-library configuration to lakefile after execution.
    if name != 'lakefile.toml': assert (fc/name).read_bytes() == expected, name
(fc/'.lake').mkdir(exist_ok=True)
cache = Path(p['alternates_origin']).parent.parent/'.lake/packages'
if not (fc/'.lake/packages').exists(): (fc/'.lake/packages').symlink_to(cache,target_is_directory=True)
(R/'runtime/bin').mkdir(exist_ok=True);shutil.copyfile(R/'resource-lake.sh',R/'runtime/bin/lake');(R/'runtime/bin/lake').chmod(0o755)
print('Prepared ignored runtime; no Lean invocation, network fetch, or upstream build.')
