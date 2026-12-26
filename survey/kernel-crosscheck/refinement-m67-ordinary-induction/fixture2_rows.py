#!/usr/bin/env python3
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
b=(root/'fixture2/FixtureChain.ndjson').read_bytes()
def arr(s):return str(list(s.encode()))
def row(o):
    if 'meta' in o:
        x=o['meta']['lean'];return f'.metadata {arr(x["version"])} {arr(x["githash"])}'
    if 'in' in o:
        x=o['str'];return f'.nameStr {o["in"]} {x["pre"]} {arr(x["str"])}'
    if 'sort' in o:return f'.sort {o["ie"]} {o["sort"]}'
    if 'bvar' in o:return f'.bvar {o["ie"]} {o["bvar"]}'
    for k,ctor in [('forallE','pi'),('lam','lam')]:
        if k in o:
            x=o[k];assert x['binderInfo']=='default'
            return f'.{ctor} {o["ie"]} {x["name"]} {x["type"]} {x["body"]} .default'
    if 'const' in o:
        x=o['const'];return f'.constant {o["ie"]} {x["name"]} {x["us"]}'
    if 'app' in o:
        x=o['app'];return f'.app {o["ie"]} {x["fn"]} {x["arg"]}'
    if 'thm' in o:
        x=o['thm'];return f'.thm {x["name"]} {x["type"]} {x["value"]} {x["levelParams"]} {x["all"]}'
    raise ValueError(o)
rows=[json.loads(x) for x in b.splitlines()]
assert len(rows)==20
s='import ByteGate\nnamespace ChainFixture\nopen RustByteGate CanonicalJson\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n'
s+='def chainBytes : List Nat := '+str(list(b))+'\n'
s+='def chainRows : List WRow := ['+',\n  '.join(row(o) for o in rows)+']\n'
s+='theorem actual_chain_bytes : encodeRows chainRows=chainBytes := by cbv\n'
s+='#print axioms actual_chain_bytes\nend ChainFixture\n'
if len(sys.argv)==2 and sys.argv[1]=='--create':
    (root/'ChainBytes.lean').write_text(s)
else:
    assert (root/'ChainBytes.lean').read_text()==s
    print('exact untrusted source row proposal regenerated; stock actual_chain_bytes independently checks encoding')
