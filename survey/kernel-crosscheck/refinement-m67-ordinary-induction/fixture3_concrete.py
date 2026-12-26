#!/usr/bin/env python3
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
rs=[json.loads(x) for x in (root/'fixture3/FixtureInd.ndjson').read_text().splitlines()]
n={0:[]};lv={0:'.zero'};er={}
for r in rs:
    if 'in' in r:
        if 'str' in r:
            x=r['str'];n[r['in']]=n[x['pre']]+[x['str']]
        else:
            x=r['num'];n[r['in']]=n[x['pre']]+[x['i']]
    elif 'il' in r:
        if 'succ' in r:lv[r['il']]=f"(.succ {lv[r['succ']]})"
        elif 'param' in r:lv[r['il']]=f"(.param {r['param']})"
    elif 'ie' in r:
        if 'sort' in r:e=f"(.sort {lv[r['sort']]})"
        elif 'const' in r:
            e="" # resolved below after exact name path renderer
        elif 'bvar' in r:e=f"(.bvar {r['bvar']})"
        else: e=''
        def path(xs):
            return '['+','.join(f'.str {list(x.encode())}' if isinstance(x,str) else f'.num {x}' for x in xs)+']'
        if 'const'in r:
            x=r['const'];e=f"(.constant {path(n[x['name']])} [{','.join(lv[u] for u in x['us'])}])"
        elif 'app'in r:
            x=r['app'];e=f"(.app {er[x['fn']]} {er[x['arg']]})"
        elif 'forallE'in r or 'lam'in r:
            k='forallE' if 'forallE'in r else 'lam';x=r[k]
            e=f"(.{'pi' if k=='forallE' else 'lam'} {path(n[x['name']])} {er[x['type']]} {er[x['body']]} .{x['binderInfo']})"
        er[r['ie']]=e
s='import IndTableProof\nimport IndExpected\nimport NameConcrete\nnamespace IndFixture\nopen Lean4Lean RustInd RustTypedReadback RustByteGate\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n'
ids=[2,3,4,10,11]
parts=sorted({x for i in ids for x in n[i]})
for p in parts:
    bs=list(p.encode());nm='part'+p
    s+=f'''theorem {nm} (pre : Lean.Name) : decodePart pre (.str {bs})=some (.str pre "{p}") := by
  have hb : (⟨({bs}.map UInt8.ofNat).toArray⟩ : ByteArray)="{p}".toUTF8 := rfl
  apply decode_part_of_string pre _ "{p}" hb
  rw [←hb]
  cbv
'''
for i in ids:
    s+=f'theorem path{i} : decodeName {path(n[i])}=some `{".".join(n[i])} := by simp [decodeName,decodeNameAux,{",".join("part"+p for p in n[i])}]\n'
    s+=f'theorem name{i} : indName expectTables {i}=some `{".".join(n[i])} := by\n  change decodeName {path(n[i])}=some `{".".join(n[i])}\n  exact path{i}\n'
exprs=[(0,[],'actualInd.cval.ty'),(1,[],'actualLeaf.cval.ty'),(2,[],'actualNode.cval.ty'),(21,[11],'actualRec.cval.ty'),(24,[11],'actualRec.rules[0]!.rhs'),(35,[11],'actualRec.rules[1]!.rhs')]
# use getD with default: Rule has no Inhabited; explicit definitions for rule RHS generated in IndExpected, pattern match via getElem? and map
for id,ps,target in exprs[:4]:
    s+=f'theorem expr{id} : indExpr expectTables {ps} {id}=some {target} := by\n  change toVExpr {ps} {er[id]}=some {target}\n  simp [toVExpr,{",".join("path"+str(i) for i in ids)},RustCheck.translate,actualInd,actualLeaf,actualNode,actualRec]\n'
# Rule types use exact list map instead of default indexing
for id,idx in [(24,0),(35,1)]:
    s+=f'theorem expr{id} : indExpr expectTables [11] {id}=(actualRec.rules[{idx}]?).map Rule.rhs := by\n  change toVExpr [11] {er[id]}=(actualRec.rules[{idx}]?).map Rule.rhs\n  simp [toVExpr,{",".join("path"+str(i) for i in ids)},RustCheck.translate,actualRec]\n'
for p in parts:s+=f'#print axioms part{p}\n'
for i in ids:s+=f'#print axioms path{i}\n#print axioms name{i}\n'
for i,_,_ in exprs:s+=f'#print axioms expr{i}\n'
s+='end IndFixture\n'
if len(sys.argv)==2 and sys.argv[1]=='--create':(root/'IndConcrete.lean').write_text(s)
else:assert (root/'IndConcrete.lean').read_text()==s
