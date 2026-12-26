#!/usr/bin/env python3
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
b=(root/'fixture6/FixtureQuot.ndjson').read_bytes()
def arr(s):return str(list(s.encode()))
def jval(o):
    if isinstance(o,bool):return f'(.bool {str(o).lower()})'
    if isinstance(o,int):return f'(.num {o})'
    if isinstance(o,str):return f'(.str {arr(o)})'
    if isinstance(o,list):return f'(.arr {jitems(o)})'
    if isinstance(o,dict):
        tail='JFields.nil'
        for k,v in reversed(list(o.items())):tail=f'(JFields.cons {arr(k)} {jval(v)} {tail})'
        return f'(.obj {tail})'
    raise ValueError(o)
def jitems(o):
    tail='JItems.nil'
    for v in reversed(o):tail=f'(JItems.cons {jval(v)} {tail})'
    return tail
def row(o):
    if 'meta' in o:
        x=o['meta']['lean'];return f'.metadata {arr(x["version"])} {arr(x["githash"])}'
    if 'in' in o:
        if 'str'in o:
            x=o['str'];return f'.nameStr {o["in"]} {x["pre"]} {arr(x["str"])}'
        x=o['num'];return f'.nameNum {o["in"]} {x["pre"]} {x["i"]}'
    if 'il'in o:
        for k,ctor in [('succ','levelSucc'),('param','levelParam')]:
            if k in o:return f'.{ctor} {o["il"]} {o[k]}'
        raise ValueError(o)
    if 'sort' in o:return f'.sort {o["ie"]} {o["sort"]}'
    if 'bvar' in o:return f'.bvar {o["ie"]} {o["bvar"]}'
    for k,ctor in [('forallE','pi'),('lam','lam')]:
        if k in o:
            x=o[k];return f'.{ctor} {o["ie"]} {x["name"]} {x["type"]} {x["body"]} .{x["binderInfo"]}'
    if 'const' in o:
        x=o['const'];return f'.constant {o["ie"]} {x["name"]} {x["us"]}'
    if 'app' in o:
        x=o['app'];return f'.app {o["ie"]} {x["fn"]} {x["arg"]}'
    if 'quot' in o:
        x=o['quot'];return f'.quot {x["name"]} {x["type"]} {x["levelParams"]} .{x["kind"]}'
    if 'inductive' in o:
        x=o['inductive'];return f".inductiveR {jitems(x['ctors'])} {jitems(x['recs'])} {jitems(x['types'])}"
    raise ValueError(o)
rows=[json.loads(x) for x in b.splitlines()]
assert len(rows)==121,len(rows)
s='import ByteGate\nnamespace QuotFixture\nopen RustByteGate CanonicalJson\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n'
s+='def quotBytes : List Nat := '+str(list(b))+'\n'
s+='def quotRows : List WRow := ['+',\n  '.join(row(o) for o in rows)+']\n'
s+='theorem actual_quot_bytes : encodeRows quotRows=quotBytes := by cbv\n'
s+='#print axioms actual_quot_bytes\nend QuotFixture\n'
if len(sys.argv)==2 and sys.argv[1]=='--create':
    (root/'QuotBytes.lean').write_text(s)
else:
    assert (root/'QuotBytes.lean').read_text()==s
    print('exact untrusted quotient source-row proposal regenerated; stock actual_quot_bytes independently checks encoding')
