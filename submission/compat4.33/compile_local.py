#!/usr/bin/env python3
"""Compile one necessary local port module using the existing official cache.
No lake build, upstream rebuild, native state edit or proof credit.
"""
from pathlib import Path
import subprocess,os,json,hashlib,time,sys,datetime
ROOT=Path(__file__).resolve().parent
TC=Path('/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.33.1')
CACHE=Path('/home/lazyinspirit/Projects/wreath-mixed-hom-lean')
assert (ROOT/'lean-toolchain').read_text().strip()=='leanprover/lean4:v4.33.1'
manifest=json.loads((CACHE/'lake-manifest.json').read_text())
assert next(p['rev'] for p in manifest['packages'] if p['name']=='mathlib')=='0df444a360eaa60ab8c11dca51a86af692955474'
source=ROOT/sys.argv[1]
assert source.is_relative_to(ROOT) and source.suffix=='.lean'
relative=source.relative_to(ROOT)
module='.'.join(relative.with_suffix('').parts)
out=ROOT/'.lake/build/lib/lean'/relative.with_suffix('.olean');out.parent.mkdir(parents=True,exist_ok=True)
paths=[ROOT/'.lake/build/lib/lean']+[p/'.lake/build/lib/lean' for p in (CACHE/'.lake/packages').iterdir() if p.is_dir() and (p/'.lake/build/lib/lean').exists()]
env=os.environ.copy();env['LEAN_PATH']=':'.join(map(str,paths));env['LEAN_WORKFLOW_COMPILE_JOBS']='1'
cmd=['bash','/home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh','/run/user/1000/leanworkflow-43dcb9611a764282.compile.lock',str(TC/'bin/lean'),'-j1','-o',str(out),str(relative)]
start=time.monotonic();run=subprocess.run(cmd,cwd=ROOT,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
tag=module.replace('.','-')+'-'+datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S%fZ')
log=ROOT/'receipts'/f'{tag}.log';log.write_text(run.stdout)
sha=lambda p:hashlib.sha256(p.read_bytes()).hexdigest()
receipt={'source':str(relative),'source_sha256':sha(source),'command':cmd,'lean_path':env['LEAN_PATH'],'lean':'leanprover/lean4:v4.33.1','mathlib':'0df444a360eaa60ab8c11dca51a86af692955474','exit_code':run.returncode,'elapsed_seconds':time.monotonic()-start,'log':str(log.relative_to(ROOT)),'log_sha256':sha(log),'artifact':str(out.relative_to(ROOT)) if out.exists() else None,'artifact_sha256':sha(out) if out.exists() and run.returncode==0 else None,'native_proof_credit':False,'upstream_rebuild':False}
rf=ROOT/'receipts'/f'{tag}.json';rf.write_text(json.dumps(receipt,indent=2)+'\n')
print(run.stdout,end='');print('COMPAT RECEIPT',rf,'EXIT',run.returncode,flush=True);sys.exit(run.returncode)
