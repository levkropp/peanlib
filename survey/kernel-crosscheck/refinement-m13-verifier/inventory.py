from pathlib import Path
import json, collections,os
p=Path(os.environ["TEMP"])/"slean-peanis-refinement-m7"/"replay-export"/"Replay.verified.ndjson"
rows=[json.loads(l) for l in p.read_bytes().splitlines()]
ns={q["in"]:q for q in rows if "in" in q}; es={q["ie"]:q for q in rows if "ie" in q}
def name(i):
 if i==0:return ""
 q=ns[i];r=q.get("str") or q.get("num");a=name(r["pre"]);return (a+"." if a else "")+str(r.get("str",r.get("num")))
for q in rows:
 if "def" not in q and "defn" not in q:continue
 d=q.get("def") or q.get("defn");n=name(d["name"])
 if n not in ("Replay.target","Replay.certificate"):continue
 todo=[d["value"]]; seen=set();tags=collections.Counter();heads=collections.Counter()
 while todo:
  i=todo.pop()
  if i in seen:continue
  seen.add(i);r=es[i];tag=next(k for k in r if k!="ie");tags[tag]+=1
  if tag=="app":todo+=list(r[tag].values())
  elif tag=="const":heads[name(r[tag]["name"])]+=1
 print(n,d["name"],d["type"],d["value"],len(seen),tags,heads)