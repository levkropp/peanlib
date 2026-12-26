#!/usr/bin/env python3
"""Untrusted proposal encoder; the stock proof actual_bytes independently checks equality."""
import json
from pathlib import Path
p=Path(__file__).resolve().parent
b=(p/'fixture/Fixture.ndjson').read_bytes()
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
    if 'thm' in o:
        x=o['thm'];return f'.thm {x["name"]} {x["type"]} {x["value"]} {x["levelParams"]} {x["all"]}'
    raise ValueError(o)
rows=[json.loads(x) for x in b.splitlines()]
s='import ByteGate\nnamespace FixtureGate\nopen RustByteGate CanonicalJson\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n'
s+='def rawBytes : List Nat := '+str(list(b))+'\n'
s+='def rows : List WRow := ['+',\n  '.join(row(o) for o in rows)+']\n'
s+='def authorization : NamePath := [.str '+arr('Tiny')+',.str '+arr('idProof')+']\n'
s+='theorem actual_bytes : encodeRows rows=rawBytes := by cbv\n'
s+='#print axioms actual_bytes\nend FixtureGate\n'
assert (p/'FixtureBytes.lean').read_text()==s,'generated fixture byte/typed-row proposal mismatch'
print('source byte proposal exact; stock proof actual_bytes checks independent encoding')
