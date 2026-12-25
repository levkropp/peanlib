from pathlib import Path
import json, hashlib, os
src=Path(os.environ["TEMP"])/"slean-peanis-refinement-m10-iota"
out=Path.cwd()/"ActualRuleRead.lean"
sources=[("RulesStock","StockRules",20),("PeanisRules","CheckerRules",24)]
rows,tickets=[],[]
for sid,(module,ns,expected) in enumerate(sources):
 p=src/(module+".stable.ndjson")
 raw=p.read_bytes()
 print(module,hashlib.sha256(raw).hexdigest())
 rs=[json.loads(x) for x in raw.splitlines()]
 names={q["in"]:q for q in rs if "in" in q}; levels={q["il"]:q for q in rs if "il" in q}; exprs={q["ie"]:q for q in rs if "ie" in q}
 def nm(i):
  if i==0:return "Lean.Name.anonymous"
  q=names[i]
  if "str" in q:return "(Lean.Name.str "+nm(q["str"]["pre"])+" "+json.dumps(q["str"]["str"],ensure_ascii=False)+")"
  if "num" in q:return "(Lean.Name.num "+nm(q["num"]["pre"])+" "+str(q["num"]["num"])+")"
  raise ValueError(q)
 def nstr(i):
  if i==0:return ""
  q=names[i]
  a=q.get("str") or q.get("num")
  b=nstr(a["pre"])
  return (b+"." if b else "")+str(a.get("str",a.get("num")))
 def lv(i,params):
  if i==0:return "VLevel.zero"
  q=levels[i]
  if "param" in q:return "(VLevel.param "+str(params.index(q["param"]))+")"
  if "succ" in q:return "(VLevel.succ "+lv(q["succ"],params)+")"
  for k in ("max","imax"):
   if k in q:return "(VLevel."+k+" "+lv(q[k][0],params)+" "+lv(q[k][1],params)+")"
  raise ValueError(q)
 def ex(i,params):
  q=exprs[i]
  if "app" in q:return "(RExpr.app "+ex(q["app"]["fn"],params)+" "+ex(q["app"]["arg"],params)+")"
  if "bvar" in q:return "(RExpr.bvar "+str(q["bvar"])+")"
  if "sort" in q:return "(RExpr.sort "+lv(q["sort"],params)+")"
  if "const" in q:
   c=q["const"];return "(RExpr.const "+nm(c["name"])+" ["+",".join(lv(x,params) for x in c["us"])+"])"
  for k,ctor in (("lam","lam"),("forallE","pi")):
   if k in q:return "(RExpr."+ctor+" "+ex(q[k]["type"],params)+" "+ex(q[k]["body"],params)+")"
  if "natVal" in q:return "(RExpr.nat "+q["natVal"]+")"
  raise ValueError(("unsupported",q))
 count=0
 for q in rs:
  if "thm" not in q:continue
  d=q["thm"]; name=nstr(d["name"])
  if not name.startswith(ns+"."):continue
  tid=d["type"];pid=d["value"]; di=d["name"]; params=d["levelParams"]
  typ=exprs[tid]["app"]; rhs=typ["arg"]; app2=exprs[typ["fn"]]["app"]; lhs=app2["arg"]
  for i in sorted(set([tid,pid,lhs,rhs])):
   rows.append(f"  ({sid},{di},{i},{ex(i,params)})")
  tickets.append(f"  ⟨{sid},{di},{len(params)},{tid},{pid},{lhs},{rhs}⟩")
  count+=1
 assert count==expected,(module,count)
header="""import RuleBinding
open Lean4Lean RestrictedDependent CompactDependent TypedRuleBinding
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def raw : List (Nat × Nat × Nat × RExpr) := [
"""
middle="""
]
def arena : RuleArena where
  expr s d i := (raw.find? fun (s',d',i',_) => s == s' && d == d' && i == i').map fun (_,_,_,e) => e
def tickets : List Ticket := [
"""
tail="""
]
#eval (fixedRules arena tickets).map List.length
theorem actual_44_rules : (fixedRules arena tickets).map List.length = some 44 := by decide
#print axioms actual_44_rules
"""
out.write_text(header+",\n".join(rows)+middle+",\n".join(tickets)+tail,encoding="utf-8")
print("fixture bytes",out.stat().st_size,len(rows),len(tickets))