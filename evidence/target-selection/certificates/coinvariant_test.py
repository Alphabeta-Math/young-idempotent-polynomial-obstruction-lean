#!/usr/bin/env python3
"""Exact rational necessary test for MO469530, standard library only."""
from itertools import product, permutations
from functools import lru_cache
from fractions import Fraction as F
from pathlib import Path
import json,time,hashlib
N=4
basis=list(product(range(1),range(2),range(3),range(4)))
bidx={a:i for i,a in enumerate(basis)}
D=len(basis)
@lru_cache(None)
def compositions(m,n):
 if n==1:return ((m,),)
 return tuple((a,)+b for a in range(m+1) for b in compositions(m-a,n-1))
# Groebner basis: h_i(x_i,...,x_n), i=1..n.
@lru_cache(None)
def reduce(a):
 for i in range(N):
  if a[i]>=i+1:
   ans={}
   for b in compositions(i+1,N-i):
    if b==(i+1,)+(0,)*(N-i-1):continue
    c=list(a);c[i]-=i+1
    for j,z in enumerate(b,i):c[j]+=z
    for e,k in reduce(tuple(c)).items():ans[e]=ans.get(e,0)-k
   return {e:k for e,k in ans.items() if k}
 return {a:1}
def zero():return [[F(0) for _ in range(D)] for _ in range(D)]
def eye():return [[F(i==j) for j in range(D)] for i in range(D)]
def add(A,B):return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def scale(A,k):return [[x*k for x in row] for row in A]
def mul(A,B):
 out=zero()
 for i,row in enumerate(A):
  for k,a in enumerate(row):
   if a:
    for j,b in enumerate(B[k]):
     if b:out[i][j]+=a*b
 return out
def from_action(fn):
 A=zero()
 for j,a in enumerate(basis):
  for b,c in fn(a).items():
   for e,k in reduce(b).items():A[bidx[e]][j]+=c*k
 return A
X=[];S=[]
for i in range(N):
 def xact(a,i=i):
  b=list(a);b[i]+=1;return {tuple(b):1}
 X.append(from_action(xact))
for i in range(N-1):
 def sact(a,i=i):
  b=list(a);b[i],b[i+1]=b[i+1],b[i];out={tuple(b):1}
  ai,aj=a[i],a[i+1]
  if ai!=aj:
   sign=1 if ai>aj else -1
   for k in range(abs(ai-aj)):
    b=list(a);b[i]=max(ai,aj)-1-k;b[i+1]=min(ai,aj)+k
    b=tuple(b);out[b]=out.get(b,0)+sign
  return out
 S.append(from_action(sact))
I=eye();Z=zero()
# For the author's convention, represent source dots by -X.
# Then S_i X_source_(i+1) - X_source_i S_i = I.
def equal(A,B):return A==B
# Minimum representation checks, independently of the later span computation.
checks=0
for i in range(3):
 assert mul(S[i],S[i])==I;checks+=1
 assert add(mul(S[i],X[i]),scale(mul(X[i+1],S[i]),-1))==I;checks+=1
 for j in range(4):
  if j not in (i,i+1):assert mul(S[i],X[j])==mul(X[j],S[i]);checks+=1
for i in range(3):
 assert add(scale(mul(S[i],X[i+1]),-1),mul(X[i],S[i]))==I;checks+=1
for i in range(2):assert mul(mul(S[i],S[i+1]),S[i])==mul(mul(S[i+1],S[i]),S[i+1]);checks+=1
assert mul(S[0],S[2])==mul(S[2],S[0]);checks+=1
for i in range(4):
 for j in range(i):assert mul(X[i],X[j])==mul(X[j],X[i]);checks+=1
# Symmetric polynomials e1,e2,e3,e4 vanish.
for k in range(1,5):
 from itertools import combinations
 E=zero()
 for subset in combinations(range(4),k):
  term=I
  for i in subset:term=mul(term,X[i])
  E=add(E,term)
 assert E==Z;checks+=1
idp=tuple(range(4))
def compose(a,b):return tuple(a[b[i]] for i in range(4))
def inverse(a):return tuple(a.index(i) for i in range(4))
@lru_cache(None)
def rep(p):
 if p==idp:return I
 # p * adjacent transposition shortens inversion count.
 for i in range(3):
  if p[i]>p[i+1]:
   q=list(p);q[i],q[i+1]=q[i+1],q[i]
   return mul(rep(tuple(q)),S[i])
 raise AssertionError(p)
@lru_cache(None)
def perm_sign(p):return (-1)**sum(p[i]>p[j] for i in range(4) for j in range(i+1,4))
def subgroup(blocks):
 out=[]
 for choices in product(*(list(permutations(b)) for b in blocks)):
  p=list(range(4))
  for block,choice in zip(blocks,choices):
   for i,j in zip(block,choice):p[i]=j
  out.append(tuple(p))
 return out
def tableaux(shape):
 out=[]
 cells=[(i,j) for i,r in enumerate(shape) for j in range(r)]
 for p in permutations(range(4)):
  d=dict(zip(cells,p))
  if all((j==0 or d[i,j-1]<d[i,j]) and (i==0 or d[i-1,j]<d[i,j]) for i,j in cells):
   out.append(tuple(tuple(d[i,j] for j in range(r)) for i,r in enumerate(shape)))
 return out
def young(T,order):
 rows=[list(r) for r in T];cols=[[r[j] for r in T if j<len(r)] for j in range(len(T[0]))]
 R=zero();C=zero()
 for p in subgroup(rows):R=add(R,rep(p))
 for p in subgroup(cols):C=add(C,scale(rep(p),perm_sign(p)))
 h=1
 for i,r in enumerate(T):
  for j in range(len(r)):h*=len(r)-j+sum(j<len(rr) for rr in T[i+1:])
 E=scale(mul(R,C) if order=='row-column' else mul(C,R),F(1,h))
 assert mul(E,E)==E
 return E
# Seminormal primitive orthogonal idempotents, from the JM spectral recursion.
def seminormal(T):
 pos={a:(i,j) for i,r in enumerate(T) for j,a in enumerate(r)}
 E=I
 for k in range(1,5):
  shape=[]
  for r in T:
   length=sum(a<k-1 for a in r)
   if length:shape.append(length)
  addable=[]
  for i in range(len(shape)+1):
   j=shape[i] if i<len(shape) else 0
   if i==0 or j<shape[i-1]:addable.append(j-i)
  i,j=pos[k-1];c=j-i
  JM=zero()
  for z in range(k-1):
   p=list(range(4));p[z],p[k-1]=p[k-1],p[z];JM=add(JM,rep(tuple(p)))
  for c2 in addable:
   if c2!=c:E=scale(mul(E,add(JM,scale(I,-c2))),F(1,c-c2))
 assert mul(E,E)==E
 return E
def flatten(A):return tuple(x for row in A for x in row)
class Span:
 def __init__(self):self.pivots={}
 def remainder(self,v):
  v=dict((i,x) for i,x in enumerate(v) if x)
  for k,p in self.pivots.items():
   a=v.get(k,0)
   if a:
    for i,x in p.items():
     z=v.get(i,0)-a*x
     if z:v[i]=z
     else:v.pop(i,None)
  return v
 def put(self,v):
  v=self.remainder(v)
  if not v:return False
  k=min(v);a=v[k];self.pivots[k]={i:x/a for i,x in v.items()};return True
# All basis monomial operators, so covers every polynomial modulo symmetric ideal.
Mons=[]
for a in basis:
 M=I
 for i,d in enumerate(a):
  for _ in range(d):M=mul(M,X[i])
 Mons.append(M)
def main():
 results=[]
 Tlist=tableaux((2,1,1));Slist=tableaux((2,2));Rlist=tableaux((3,1))
 start=time.time()
 for mode in ('row-column','column-row','seminormal'):
  fn=(lambda T:seminormal(T)) if mode=='seminormal' else (lambda T:young(T,mode))
  ET=[fn(t) for t in Tlist];ES=[fn(t) for t in Slist];ER=[fn(t) for t in Rlist]
  for ti,et in enumerate(ET):
   for ri,er in enumerate(ER):
    span=Span()
    for M in Mons:span.put(flatten(mul(mul(et,M),er)))
    failed=[]
    for si,es in enumerate(ES):
     for i in range(4):
      left=mul(mul(et,X[i]),es)
      for j in range(4):
       V=mul(mul(left,X[j]),er)
       rem=span.remainder(flatten(V))
       if rem:failed.append({'S_index':si,'i':i+1,'j':j+1,'nonzero_remainder_coordinate':min(rem),'value':str(rem[min(rem)])})
    result={'mode':mode,'T':Tlist[ti],'R':Rlist[ri],'polynomial_span_dimension':len(span.pivots),'linear_pairs_tested':32,'outside_count':len(failed),'first_outside':failed[:1]}
    results.append(result)
    print(json.dumps(result),flush=True)
    if failed:
     # Save complete matrices for independently reconstructible rational witness.
     out={'basis':basis,'mode':mode,'T':Tlist[ti],'S':Slist[failed[0]['S_index']],'R':Rlist[ri], 'i':failed[0]['i'],'j':failed[0]['j'], 'span':[list(map(str,flatten(mul(mul(et,M),er)))) for M in Mons], 'target':list(map(str,flatten(mul(mul(mul(mul(et,X[failed[0]['i']-1]),ES[failed[0]['S_index']]),X[failed[0]['j']-1]),er))))}
     witness_path=Path(__file__).with_name('first-obstruction-'+mode+'.json')
     if not witness_path.exists():witness_path.write_text(json.dumps(out,indent=2)+'\n')
 out={'n':4,'shape_chain':[[2,1,1],[2,2],[3,1]],'basis':basis,'representation_relation_checks':checks,'idempotents':'both normalized Young orders and seminormal until first obstruction','results':results,'elapsed_seconds':time.time()-start}
 Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2)+'\n')

if __name__=="__main__":main()
