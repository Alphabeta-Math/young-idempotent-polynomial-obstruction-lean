#!/usr/bin/env python3
"""Format-only expansion of existing local notation and resource scopes."""
from pathlib import Path
import re,hashlib,json
ROOT=Path(__file__).resolve().parent
p=ROOT/'SparseCertificate.lean';old=p.read_text();s=old
s=re.sub(r'^local infixl:[^\n]+\n','',s,flags=re.M)
replacements={
'def csub (a b : ColumnMatrix) : ColumnMatrix := a +ᶜ cneg b':'def csub (a b : ColumnMatrix) : ColumnMatrix := cadd a (cneg b)',
'matrix (a -ᶜ b)':'matrix (csub a b)',
'def tC : ColumnMatrix := sC 0 *ᶜ sC 1 *ᶜ sC 2 *ᶜ sC 1 *ᶜ sC 0':'def tC : ColumnMatrix := cmul (cmul (cmul (cmul (sC 0) (sC 1)) (sC 2)) (sC 1)) (sC 0)',
'  cone -ᶜ sC 0 -ᶜ sC 1 +ᶜ (sC 0 *ᶜ sC 1) +ᶜ (sC 1 *ᶜ sC 0) -ᶜ (sC 0 *ᶜ sC 1 *ᶜ sC 0)':'  csub (cadd (cadd (csub (csub cone (sC 0)) (sC 1)) (cmul (sC 0) (sC 1))) (cmul (sC 1) (sC 0))) (cmul (cmul (sC 0) (sC 1)) (sC 0))',
'  cone +ᶜ sC 0 +ᶜ sC 1 +ᶜ (sC 0 *ᶜ sC 1) +ᶜ (sC 1 *ᶜ sC 0) +ᶜ (sC 0 *ᶜ sC 1 *ᶜ sC 0)':'  cadd (cadd (cadd (cadd (cadd cone (sC 0)) (sC 1)) (cmul (sC 0) (sC 1))) (cmul (sC 1) (sC 0))) (cmul (cmul (sC 0) (sC 1)) (sC 0))',
'def tNumerator : ColumnMatrix := (cone +ᶜ tC) *ᶜ aC':'def tNumerator : ColumnMatrix := cmul (cadd cone tC) aC',
'def rNumerator : ColumnMatrix := bC *ᶜ (cone -ᶜ tC)':'def rNumerator : ColumnMatrix := cmul bC (csub cone tC)',
'def sLeft := cone +ᶜ sC 0':'def sLeft := cadd cone (sC 0)',
'def sNext := cone +ᶜ sC 2':'def sNext := cadd cone (sC 2)',
'def sPrev := cone -ᶜ (sC 0 *ᶜ sC 1 *ᶜ sC 0)':'def sPrev := csub cone (cmul (cmul (sC 0) (sC 1)) (sC 0))',
'def sRight := cone -ᶜ (sC 1 *ᶜ sC 2 *ᶜ sC 1)':'def sRight := csub cone (cmul (cmul (sC 1) (sC 2)) (sC 1))',
'def sNumerator : ColumnMatrix := sLeft *ᶜ sNext *ᶜ sPrev *ᶜ sRight':'def sNumerator : ColumnMatrix := cmul (cmul (cmul sLeft sNext) sPrev) sRight',
'  cpow (zC 1) a.val *ᶜ cpow (zC 2) b.val *ᶜ cpow (zC 3) c.val':'  cmul (cmul (cpow (zC 1) a.val) (cpow (zC 2) b.val)) (cpow (zC 3) c.val)',
'def lNumerator (k : Fin 24) : ColumnMatrix := tNumerator *ᶜ mC k *ᶜ rNumerator':'def lNumerator (k : Fin 24) : ColumnMatrix := cmul (cmul tNumerator (mC k)) rNumerator',
'def wNumerator : ColumnMatrix := tNumerator *ᶜ zC 0 *ᶜ sNumerator *ᶜ zC 0 *ᶜ rNumerator':'def wNumerator : ColumnMatrix := cmul (cmul (cmul (cmul tNumerator (zC 0)) sNumerator) (zC 0)) rNumerator',
'(A *ᶜ B)':'(cmul A B)',
'(cone +ᶜ tC)':'(cadd cone tC)',
}
for a,b in replacements.items():
 assert a in s,a
 s=s.replace(a,b)
assert not any(x in s for x in ['ᶜ','infixl','"'])
p.write_text(s)
q=ROOT/'YoungImages.lean';oldq=q.read_text();t=oldq.replace('set_option maxRecDepth 10000\n','').replace('set_option maxHeartbeats 2000000\n','')
# Exactly preserve the former effective numeric allowances for each declaration.
t=re.sub(r'^(?=(?:def|abbrev|theorem)\s)', 'set_option maxRecDepth 10000 in\nset_option maxHeartbeats 2000000 in\n',t,flags=re.M)
q.write_text(t)
manifest={'changes':'custom local infix notation expanded to the identical left-associated function applications; formerly global numeric resource allowances scoped per declaration','mathematical_statement_or_logic_changed':False,'sources':{'SparseCertificate.lean':{'before_sha256':hashlib.sha256(old.encode()).hexdigest(),'after_sha256':hashlib.sha256(s.encode()).hexdigest()},'YoungImages.lean':{'before_sha256':hashlib.sha256(oldq.encode()).hexdigest(),'after_sha256':hashlib.sha256(t.encode()).hexdigest()}},'trusted_compilation':'pending after official lint admission; no modular/helper rebuild'}
(ROOT/'format-repair.json').write_text(json.dumps(manifest,indent=2)+'\n')
