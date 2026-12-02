from fractions import Fraction as F
from pathlib import Path
import json,hashlib
p=Path('/tmp/lts-newtarget-20261202b/hecke-testing/first-obstruction-row-column.json')
d=json.loads(p.read_text());vectors=[[F(x) for x in a] for a in d['span']];target=[F(x) for x in d['target']]
pivots=[]
for a in vectors:
 v=a[:]
 for k,q in pivots:
  if v[k]:
   c=v[k];v=[x-c*y for x,y in zip(v,q)]
 if any(v):
  k=next(i for i,x in enumerate(v) if x);c=v[k];pivots.append((k,[x/c for x in v]))
v=target[:]
for k,q in pivots:
 c=v[k];v=[x-c*y for x,y in zip(v,q)]
coord=next(i for i,x in enumerate(v) if x)
functional=[F(i==coord) for i in range(576)]
for k,q in reversed(pivots):
 c=sum(a*b for a,b in zip(functional,q));functional[k]-=c
assert all(sum(a*b for a,b in zip(functional,q))==0 for q in vectors)
value=sum(a*b for a,b in zip(functional,target));assert value and value==v[coord]
rec={'source_matrix_artifact':str(p),'source_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'mode':d['mode'],'shape_chain':[[2,1,1],[2,2],[3,1]],'basis':d['basis'],'T':d['T'],'S':d['S'],'R':d['R'],'dots':[d['i'],d['j']],'polynomial_image_dimension':len(pivots),'functional_nonzero_entries':[{'flat_coordinate':i,'row':i//24,'column':i%24,'row_monomial':d['basis'][i//24],'input_monomial':d['basis'][i%24],'coefficient':str(a)} for i,a in enumerate(functional) if a],'all24_polynomial_images_annihilated':True,'target_value':str(value),'independence_limit':'This independently checks rational linear separation of supplied matrices, not independent generation of the Hecke representation matrices.'}
Path(__file__).with_suffix('.json').write_text(json.dumps(rec,indent=2)+'\n');print(json.dumps(rec,indent=2))
