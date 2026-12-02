#!/usr/bin/env python3
"""Assemble the minimal proof support into one upstream-ready proof file.
The final switch changes only the frozen statement import, never its content.
"""
from pathlib import Path
import re,json,hashlib,sys
ROOT=Path(__file__).resolve().parent
files=['FiniteModel.lean','SparseCertificate.lean','helpers/CyclicCommutantSpanning.lean','MatrixObstruction.lean','TableauData.lean','QuotientModel.lean','YoungImages.lean','CompatDisproof.lean']
imports=[];bodies=[];sources=[]
for name in files:
 p=ROOT/name;s=p.read_text();sources.append({'source':name,'sha256':hashlib.sha256(p.read_bytes()).hexdigest()})
 for line in s.splitlines():
  if line.startswith('import Mathlib.') and line not in imports:imports.append(line)
 s=re.sub(r'^import [^\n]+\n','',s,flags=re.M)
 bodies.append('/- BEGIN compatibility source '+name+'; SHA256 '+sources[-1]['sha256']+' -/\n'+s.strip()+'\n/- END '+name+' -/\n')
imports.sort()
header='''/- Exact compatibility proof for Fan Zhou, MathOverflow469530.
Adapted from Ian Xiao's verified native finite certificate; source bindings in
assembly-manifest.json. Lean4.33.1 / Mathlib0df444a360eaa60ab8c11dca51a86af692955474.
Only the frozen problem statement and Mathlib are imported. All certificate
calculations use kernel proofs. The all-degree complex-polynomial span is
proved by the cyclic-commutant lemma and checked sparse integral operators. -/\n'''
local=header+'import StatementCandidate\n'+'\n'.join(imports)+'\n\n'+'\n'.join(bodies)
(ROOT/'DisproofCandidate.lean').write_text(local)
official=local.replace('import StatementCandidate\n','import OMAStatements.S_mo_469530\n',1)
(ROOT/'OfficialDisproofCandidate.lean').write_text(official)
manifest={'source_files':sources,'statement_sha256':hashlib.sha256((ROOT/'StatementCandidate.lean').read_bytes()).hexdigest(),'local_sha256':hashlib.sha256(local.encode()).hexdigest(),'official_sha256':hashlib.sha256(official.encode()).hexdigest(),'only_difference':'the frozen problem-statement module import; mathematical definitions/proofs unchanged','official_namespace':'OMA.S_mo_469530','theorem':'OMA.disproof','target':'not OMA.S_mo_469530.Crc','all_complex_polynomials':True,'native_proof_credit':False}
(ROOT/'assembly-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n');print(json.dumps(manifest,indent=2))
