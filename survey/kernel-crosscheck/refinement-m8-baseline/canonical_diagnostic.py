"""Diagnostic independent canonical-content digest, not production trust gate.
Normalize record references to typed content hashes; compare strict vs binder-name-erased."""
import json,hashlib,sys
from pathlib import Path
def digest(x):return hashlib.sha256(json.dumps(x,ensure_ascii=False,separators=(",",":"),sort_keys=True).encode()).hexdigest()
def manifest(path,alpha):
 names={0:("anon",)};levels={0:digest(("zero",))};expr={};decls={}
 for line in Path(path).read_text("utf8").splitlines():
  r=json.loads(line)
  if "in" in r:
   k=next(k for k in r if k!="in");q=r[k]
   names[r["in"]]=(k,names[q["pre"]],q["str" if k=="str" else "i"])
  elif "il" in r:
   k=next(k for k in r if k!="il");q=r[k]
   x=(k,names[q]) if k=="param" else (k,*[levels[i] for i in q]) if isinstance(q,list) else (k,levels[q])
   levels[r["il"]]=digest(x)
  elif "ie" in r:
   k=next(k for k in r if k!="ie");q=r[k]
   if k=="sort":x=(k,levels[q])
   elif k=="const":x=(k,names[q["name"]],[levels[i] for i in q["us"]])
   elif k=="app":x=(k,expr[q["fn"]],expr[q["arg"]])
   elif k in ("lam","forallE"):x=(k,expr[q["type"]],expr[q["body"]],q["binderInfo"],None if alpha else names[q["name"]])
   elif k=="letE":x=(k,expr[q["type"]],expr[q["value"]],expr[q["body"]],q["nondep"],None if alpha else names[q["name"]])
   elif k=="proj":x=(k,expr[q["struct"]],names[q["typeName"]],q["idx"])
   elif k in ("bvar","natVal","strVal"):x=(k,q)
   else:raise ValueError(k)
   expr[r["ie"]]=digest(x)
  elif "meta" not in r:
   kind=next(iter(r));q=r[kind]
   def normalize(d):
    out={}
    for k,v in d.items():
     if k in ("name","induct","ctor"):out[k]=names[v]
     elif k in ("all","levelParams","ctors"):out[k]=[names[i] for i in v]
     elif k in ("type","value","rhs"):out[k]=expr[v]
     elif k=="rules":out[k]=[normalize(x) for x in v]
     else:out[k]=v
    return out
   if kind=="inductive":
    for group in ("types","ctors","recs"):
     for entry in q[group]:
      decls[names[entry["name"]]]=digest((group,normalize(entry)))
   else:decls[names[q["name"]]]=digest((kind,normalize(q)))
 return decls
base=sys.argv[1]
for alpha in (False,True):
 b=manifest(base,alpha)
 print("semantic alpha erasure",alpha)
 for path in sys.argv[2:]:
  c=manifest(path,alpha)
  shared=b.keys() & c.keys()
  print(Path(path).name,"baseline",len(b),"candidate",len(c),"matches",sum(b[k]==c[k] for k in shared),"changed",sum(b[k]!=c[k] for k in shared),"absent",len(c.keys()-b.keys()))