#!/usr/bin/env python3
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
rs=[json.loads(x) for x in (root/'fixture3/FixtureInd.ndjson').read_text().splitlines()]
name={0:'anonymous'};lev={0:'.zero'};expr={};meta=None
for r in rs:
    if 'in' in r:
        if 'str'in r:
            x=r['str'];name[r['in']]=(name[x['pre']]+'.' if x['pre'] else '')+x['str']
        else:
            x=r['num'];name[r['in']]=name[x['pre']]+'.'+str(x['i'])
    elif 'il' in r:
        if 'succ' in r:lev[r['il']]=f"(.succ {lev[r['succ']]})"
        elif 'param' in r:
            assert name[r['param']]=='u';lev[r['il']]='(.param 0)'
    elif 'ie' in r:
        if 'sort' in r:e=f"(.sort {lev[r['sort']]})"
        elif 'const' in r:
            x=r['const'];e=f"(.const `{name[x['name']]} [{','.join(lev[u] for u in x['us'])}])"
        elif 'bvar' in r:e=f"(.bvar {r['bvar']})"
        elif 'app' in r:
            x=r['app'];e=f"(.app {expr[x['fn']]} {expr[x['arg']]})"
        elif 'forallE' in r:
            x=r['forallE'];e=f"(.forallE {expr[x['type']]} {expr[x['body']]})"
        elif 'lam' in r:
            x=r['lam'];e=f"(.lam {expr[x['type']]} {expr[x['body']]})"
        else:raise ValueError(r)
        expr[r['ie']]=e
    elif 'inductive'in r:meta=r['inductive']
assert meta
def n(id):return '`'+name[id]
def ns(ids):return '['+','.join(n(i) for i in ids)+']'
def b(v):return str(v).lower()
def cv(x):return f"⟨{n(x['name'])},{ns(x['levelParams'])},{expr[x['type']]}⟩"
def ind(x):return f"⟨{cv(x)},{x['numParams']},{x['numIndices']},{ns(x['all'])},{ns(x['ctors'])},{x['numNested']},{b(x['isRec'])},{b(x['isUnsafe'])},{b(x['isReflexive'])}⟩"
def ctor(x):return f"⟨{cv(x)},{n(x['induct'])},{x['cidx']},{x['numParams']},{x['numFields']},{b(x['isUnsafe'])}⟩"
def rule(x):return f"⟨{n(x['ctor'])},{x['nfields']},{expr[x['rhs']]}⟩"
def rec(x):return f"⟨{cv(x)},{ns(x['all'])},{x['numParams']},{x['numIndices']},{x['numMotives']},{x['numMinors']},{b(x['k'])},{b(x['isUnsafe'])},[{','.join(rule(y) for y in x['rules'])}]⟩"
s='import DecodeBlock\nimport IndBytes\nnamespace IndFixture\nopen Lean4Lean RustInd\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n'
s+='def actualInd : IndVal := '+ind(meta['types'][0])+'\n'
s+='def actualLeaf : CtorVal := '+ctor(meta['ctors'][0])+'\n'
s+='def actualNode : CtorVal := '+ctor(meta['ctors'][1])+'\n'
s+='def actualRec : RecVal := '+rec(meta['recs'][0])+'\n'
s+='def expectedBlock : IndBlock := ⟨[actualInd],[actualLeaf,actualNode],[actualRec]⟩\n'
s+='end IndFixture\n'
if len(sys.argv)==2 and sys.argv[1]=='--create': (root/'IndExpected.lean').write_text(s)
else: assert (root/'IndExpected.lean').read_text()==s
