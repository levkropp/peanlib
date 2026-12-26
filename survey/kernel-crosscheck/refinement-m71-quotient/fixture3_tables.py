#!/usr/bin/env python3
import json,sys
from pathlib import Path
root=Path(__file__).resolve().parent
rs=[json.loads(x) for x in (root/'fixture3/FixtureInd.ndjson').read_text().splitlines()]
name={0:[]};lev={0:'.zero'};expr={}
for r in rs:
    if 'in' in r:
        if 'str'in r:
            x=r['str'];name[r['in']]=name[x['pre']]+[f'.str {list(x["str"].encode())}']
        else:
            x=r['num'];name[r['in']]=name[x['pre']]+[f'.num {x["i"]}']
    elif 'il' in r:
        if 'succ' in r:lev[r['il']]=f"(.succ {lev[r['succ']]})"
        elif 'param' in r:lev[r['il']]=f"(.param {r['param']})"
    elif 'ie' in r:
        if 'sort' in r:e=f"(.sort {lev[r['sort']]})"
        elif 'const' in r:
            x=r['const'];e=f"(.constant [{','.join(name[x['name']])}] [{','.join(lev[u] for u in x['us'])}])"
        elif 'bvar' in r:e=f"(.bvar {r['bvar']})"
        elif 'app' in r:
            x=r['app'];e=f"(.app {expr[x['fn']]} {expr[x['arg']]})"
        elif 'forallE' in r:
            x=r['forallE'];e=f"(.pi [{','.join(name[x['name']])}] {expr[x['type']]} {expr[x['body']]} .{x['binderInfo']})"
        elif 'lam' in r:
            x=r['lam'];e=f"(.lam [{','.join(name[x['name']])}] {expr[x['type']]} {expr[x['body']]} .{x['binderInfo']})"
        else:raise ValueError(r)
        expr[r['ie']]=e
s='import DecodeBlock\nimport IndBytes\nnamespace IndFixture\nopen RustInd RustByteGate RustTypedReadback SleanMetadata RustLevelFlags\nset_option maxRecDepth 16384\nset_option maxHeartbeats 8000000\n'
s+='def expectNames : NameTable := ['+',\n'.join('some ['+','.join(name[i])+']' if i in name else 'none' for i in range(len(rs)+1))+']\n'
s+='def expectRaw : RawTable := ['+',\n'.join('some '+expr[i] if i in expr else 'none' for i in range(len(rs)+1))+']\n'
s+='def expectTables : IndTables := ⟨expectNames,expectRaw⟩\nend IndFixture\n'
if len(sys.argv)==2 and sys.argv[1]=='--create':(root/'IndTablesExpected.lean').write_text(s)
else:assert (root/'IndTablesExpected.lean').read_text()==s
