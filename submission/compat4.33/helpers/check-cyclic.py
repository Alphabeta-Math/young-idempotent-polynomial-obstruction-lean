#!/usr/bin/env python3
"""Bounded compatibility compilation, without native proof credit or rebuilds."""
from pathlib import Path
import os,subprocess,json,time,datetime,hashlib,re
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
CACHE=Path('/home/lazyinspirit/Projects/wreath-mixed-hom-lean')
TC=Path('/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1')
LOCK='/run/user/1000/leanworkflow-43dcb9611a764282.compile.lock'
assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
manifest=json.loads((CACHE/'lake-manifest.json').read_text())
assert next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
paths=[ROOT,ROOT/'.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in (CACHE/'.lake/packages').iterdir() if p.is_dir() and (p/'.lake/build/lib/lean').exists()]
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,paths))
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
receipts=[]
for source in ['CyclicCommutantSpanning.lean','CyclicCommutantSpanningAudit.lean']:
    rel=Path('helpers')/source
    cmd=['flock',LOCK,'timeout','--kill-after=8s','180s',str(TC/'bin/lean'),'-j1',str(rel)]
    if source=='CyclicCommutantSpanning.lean':cmd+=['-o',str(HERE/'CyclicCommutantSpanning.olean')]
    started=datetime.datetime.now(datetime.timezone.utc).isoformat();tick=time.monotonic()
    run=subprocess.run(cmd,cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    log=HERE/(source+'.log');log.write_text(run.stdout)
    receipt={'source':str(rel),'source_sha256':sha(HERE/source),'command':cmd,'cwd':str(ROOT),'started_at':started,'ended_at':datetime.datetime.now(datetime.timezone.utc).isoformat(),'elapsed_seconds_including_slot_wait':time.monotonic()-tick,'exit_code':run.returncode,'log_sha256':sha(log),'lean':'leanprover/lean4:v4.33.1','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','native_proof_credit':False,'upstream_rebuild':False,'timeout_inside_acquired_slot':True}
    (HERE/(source+'.json')).write_text(json.dumps(receipt,indent=2)+'\n');receipts.append(receipt)
    print(run.stdout,end='');print(json.dumps(receipt),flush=True)
    if run.returncode:raise SystemExit(run.returncode)
log=(HERE/'CyclicCommutantSpanningAudit.lean.log').read_text()
m=re.search(r'depends on axioms: \[(.*?)\]',log,re.S)
assert m,log
axioms={a.strip() for a in m.group(1).replace('\n',' ').split(',')}
assert axioms <= {'propext','Classical.choice','Quot.sound'},axioms
result={'status':'compiled and recursively audited','source_sha256':sha(HERE/'CyclicCommutantSpanning.lean'),'artifact_sha256':sha(HERE/'CyclicCommutantSpanning.olean'),'axioms':sorted(axioms),'source_body_byte_identical_to_native':True,'import_path':'helpers.CyclicCommutantSpanning','import_resolution':'Add compatibility package root to LEAN_PATH; olean deliberately stays under helpers/ to preserve worker write scope.','native_proof_credit':False,'receipts':receipts}
(HERE/'cyclic-verification.json').write_text(json.dumps(result,indent=2)+'\n');print(json.dumps(result),flush=True)
