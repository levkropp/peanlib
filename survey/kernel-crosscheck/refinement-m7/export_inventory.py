import json,sys,collections
from pathlib import Path
for p in Path(sys.argv[1]).glob("*.ndjson"):
    records=[json.loads(x) for x in p.read_text(encoding="utf-8").splitlines()]
    names={0:""}; expr={}; decls=[]; levels={0:"zero"}
    for r in records:
        if "in" in r:
            if "str" in r:
                q=r["str"]; names[r["in"]]=(names[q["pre"]]+"." if names[q["pre"]] else "")+q["str"]
            else:
                q=r.get("num");names[r["in"]]=(names[q["pre"]]+"." if names[q["pre"]] else "")+str(q["i"])
        elif "ie" in r:
            k=next(k for k in r if k!="ie");expr[r["ie"]]=(k,r[k])
        elif "il" in r:
            levels[r["il"]]=next(k for k in r if k!="il")
        elif any(k in r for k in ["thm","def","opaque","axiom","inductive","quot"]):
            k=next(iter(r));decls.append((k,r[k]))
    allowed={"bvar","sort","const","app","lam","forallE"}
    print(p.name,"decls",len(decls),"declKinds",collections.Counter(k for k,_ in decls))
    print("exprKinds",collections.Counter(k for k,_ in expr.values()),"levelKinds",collections.Counter(levels.values()))
    for k,r in decls[:8]:
        if k=="inductive": print(" early inductive", [names[t["name"]] for t in r["types"]])
        else: print(" early",k,names.get(r.get("name")))
    def visit(e, seen):
        if e in seen:return
        seen.add(e)
        k,r=expr[e]
        if k=="app":
            visit(r["fn"],seen);visit(r["arg"],seen)
        elif k in ["lam","forallE"]:
            visit(r["type"],seen);visit(r["body"],seen)
        elif k=="letE":
            for a in ["type","value","body"]:visit(r[a],seen)
        elif k=="proj":visit(r["struct"],seen)
    for k,r in decls:
        if k=="inductive":
            continue
        if "type" in r and "value" in r:
            seen=set();visit(r["type"],seen);visit(r["value"],seen)
            bad=collections.Counter(expr[e][0] for e in seen if expr[e][0] not in allowed)
            if bad:
                print(" first unsupported non-inductive",names.get(r["name"]),dict(bad));break
    target=decls[-1][1];seen=set();visit(target["type"],seen);visit(target["value"],seen)
    print("target",names[target["name"]],"direct type+proof kinds",collections.Counter(expr[e][0] for e in seen))
    print()