#!/usr/bin/env python3
"""Second implementation: direct polynomial actions, explicit JM idempotents.
No matrix multiplication, Gaussian elimination, or import of coinvariant_test.
"""
from fractions import Fraction as Q
from itertools import product,permutations
from functools import lru_cache
from pathlib import Path
import json,hashlib,sys
zero=(0,0,0,0); z4=(0,0,0,1)
def plus(*ps):
 out={}
 for p in ps:
  for a,c in p.items():out[a]=out.get(a,0)+c
 return {a:c for a,c in out.items() if c}
def times(p,c):return {a:b*c for a,b in p.items() if b*c}
def weak(m,n):
 if n==1:yield (m,);return
 for a in range(m+1):
  for b in weak(m-a,n-1):yield (a,)+b
# Iterative elimination using h_i(z_i,...,z_4)=0, leading term z_i^i.
def normal(p):
 out={}
 work=list(p.items())
 while work:
  a,c=work.pop()
  if not c:continue
  bad=next((i for i in range(4) if a[i]>i),None)
  if bad is None:
   out[a]=out.get(a,0)+c;continue
  i=bad
  for b in weak(i+1,4-i):
   if b==(i+1,)+(0,)*(3-i):continue
   r=list(a);r[i]-=i+1
   for j,v in enumerate(b,i):r[j]+=v
   work.append((tuple(r),-c))
 return {a:c for a,c in out.items() if c}
def s(p,i):
 out=[]
 for a,c in p.items():
  b=list(a);b[i],b[i+1]=b[i+1],b[i];out.append({tuple(b):c})
  u,v=a[i],a[i+1]
  if u==v:continue
  for r in range(abs(u-v)):
   b=list(a);b[i]=max(u,v)-1-r;b[i+1]=min(u,v)+r
   out.append({tuple(b):c*(1 if u>v else -1)})
 return normal(plus(*out))
@lru_cache(None)
def word(p):
 if p==(0,1,2,3):return ()
 i=next(i for i in range(3) if p[i]>p[i+1])
 r=list(p);r[i],r[i+1]=r[i+1],r[i]
 return word(tuple(r))+(i,)
def perm(p,f):
 for i in reversed(word(p)):f=s(f,i)
 return f
def swap(f,i,j):
 p=list(range(4));p[i],p[j]=p[j],p[i]
 return perm(tuple(p),f)
def JM(f,k):return plus(*(swap(f,i,k-1) for i in range(k-1)))
def sym3(f,alternating):
 out=[]
 for p in permutations(range(3)):
  sign=(-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)) if alternating else 1
  out.append(times(perm(p+(3,),f),Q(sign,6)))
 return plus(*out)
def ET(f):return sym3(times(plus(JM(f,4),times(f,3)),Q(1,4)),True)
def ER(f):return sym3(times(plus(times(f,3),times(JM(f,4),-1)),Q(1,4)),False)
def ES(f):
 f=times(plus(times(f,4),times(JM(JM(f,4),4),-1)),Q(1,4))
 f=times(plus(times(f,2),times(JM(f,3),-1)),Q(1,3))
 return times(plus(f,s(f,0)),Q(1,2))
mode=sys.argv[1] if len(sys.argv)>1 else 'seminormal'
if mode=='row-column':
 def ET(f):
  f=sym3(f,True)
  return times(plus(f,swap(f,0,3)),Q(3,4))
 def ER(f):return times(sym3(plus(f,times(swap(f,0,3),-1)),False),Q(3,4))
 def ES(f):
  f=plus(f,times(swap(f,0,2),-1))
  f=plus(f,times(swap(f,1,3),-1))
  f=plus(f,swap(f,0,1));f=plus(f,swap(f,2,3))
  return times(f,Q(1,12))
def monomial(f,a,source=False):
 return normal({tuple(u+v for u,v in zip(e,a)):c*((-1)**sum(a) if source else 1) for e,c in f.items()})
def corner(a,f):return ET(monomial(ER(f),a))
def target(f):return ET(monomial(ES(monomial(ER(f),(1,0,0,0),True)),(1,0,0,0),True))
def selected(op):
 a=op({(0,0,0,1):Q(1)})
 b=op({(0,0,0,2):Q(1)})
 c=op({(0,0,0,3):Q(1)})
 return (a.get(zero,0),b.get(zero,0),c.get(zero,0),a.get(z4,0),b.get(z4,0))
weights=(-48,-62,16,8,11) if mode=='seminormal' else (-169,-209,-2,32,39)
def functional(v):return sum(a*b for a,b in zip(weights,v))
basis=list(product(range(1),range(2),range(3),range(4)))
table=[]
for a in basis:
 v=selected(lambda f:corner(a,f));assert functional(v)==0
 if any(v):table.append({'monomial_exponents':a,'selected_entries':list(map(str,v))})
v=selected(target);assert functional(v)==(Q(1,3) if mode=='seminormal' else Q(13,4))
# Verify scalar entries against separately generated complete matrix certificate.
p=Path(__file__).with_name('certificate.json' if mode=='seminormal' else 'certificate-'+mode+'.json');matrix=json.loads(p.read_text());idx=(1,2,3,25,26)
for a,mat in zip(basis,matrix['columns']):
 assert selected(lambda f:corner(a,f))==tuple(Q(mat[i]) for i in idx)
assert v==tuple(Q(matrix['target'][i]) for i in idx)
# Direct idempotent and cross-relation checks on exactly the inputs used above.
for a in ((0,0,0,1),(0,0,0,2),(0,0,0,3)):
 f={a:Q(1)}
 for E in (ET,ES,ER):assert E(E(f))==E(f)
 for i in range(3):
  ai=tuple(int(j==i) for j in range(4));aj=tuple(int(j==i+1) for j in range(4))
  assert plus(s(monomial(f,aj,True),i),times(monomial(s(f,i),ai,True),-1))==f
out={'idempotent_mode':mode,'implementation':'direct rational polynomial operators; explicit JM formulas; independent of matrix/span routines','nonzero_selected_corner_columns':table,'selected_target_entries':list(map(str,v)),'dual_on_target':str(functional(v)),'all_24_columns_annihilated':True,'matched_separate_matrix_certificate':True,'source_sign_convention_checked':True,'script_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'certificate_sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
(Path(__file__).with_suffix('.json') if mode=='seminormal' else Path(__file__).with_name('independent-scalar-'+mode+'.json')).write_text(json.dumps(out,indent=2)+'\n');print(json.dumps(out,indent=2))
