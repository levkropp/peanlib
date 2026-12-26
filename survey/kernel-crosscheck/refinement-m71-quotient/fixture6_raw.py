import pathlib,json,sys
root=pathlib.Path(__file__).resolve().parent
rows=[json.loads(l) for l in (root/'fixture6/FixtureQuot.ndjson').read_bytes().splitlines()]
names={0:[]};levels={0:'.zero'};es={};decls=[]
def path(n):
    return '['+', '.join(f'.str {list(v.encode())}' if isinstance(v,str) else f'.num {v}' for v in names[n])+']'
for r in rows:
    if 'in'in r:
        x=r.get('str',r.get('num'));names[r['in']]=names[x['pre']]+[x.get('str',x.get('i'))]
    elif 'il'in r:
        assert 'param'in r;levels[r['il']]=f'(.param {r["param"]})'
    elif 'ie'in r:
        i=r['ie']
        if 'sort'in r:es[i]=f'(.sort {levels[r["sort"]]})'
        elif 'bvar'in r:es[i]=f'(.bvar {r["bvar"]})'
        elif 'app'in r:
            x=r['app'];es[i]=f'(.app {es[x["fn"]]} {es[x["arg"]]})'
        elif 'const'in r:
            x=r['const'];es[i]=f'(.constant {path(x["name"])} ['+', '.join(levels[z] for z in x['us'])+'])'
        elif 'forallE'in r or 'lam'in r:
            k='forallE' if 'forallE'in r else 'lam';x=r[k];tag='pi' if k=='forallE' else 'lam'
            es[i]=f'(.{tag} {path(x["name"])} {es[x["type"]]} {es[x["body"]]} .{x["binderInfo"]})'
        else:raise Exception(r)
    elif 'quot'in r:decls.append(r['quot'])
    elif 'inductive'in r:
        decls.insert(0,r['inductive']['ctors'][0]);decls.insert(0,r['inductive']['types'][0])
s='import QuotBytes\nimport QuotTypes\nimport BoundTyped\nimport NameConcrete\nnamespace RustQuot\nopen RustByteGate CanonicalJson RustTypedReadback RustLevelFlags SleanMetadata Lean4Lean RustCheck QuotFixture\nset_option maxRecDepth 8192\nset_option maxHeartbeats 8000000\n'
for j,d in enumerate(decls):
    k=['eqRaw','reflRaw','quotRaw','ctorRaw','liftRaw','indRaw'][j]
    s+=f'def {k} : RawExpr := {es[d["type"]]}\n'
s+='end RustQuot\n'
p=root/'QuotRaw.lean'
if '--create'in sys.argv:p.write_text(s)
else:assert p.read_text()==s
