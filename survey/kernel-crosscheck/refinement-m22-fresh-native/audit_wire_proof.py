import json,hashlib
from pathlib import Path
src=Path("FreshCandidate.ndjson");raw=src.read_bytes()
rows=[json.loads(l) for l in raw.splitlines()]
names={0:()};levels={0:0};expr={}
for r in rows:
 if "in" in r:
  if "str" in r:
   q=r["str"];names[r["in"]]=names[q["pre"]]+(q["str"],)
  else:
   q=r["num"];names[r["in"]]=names[q["pre"]]+(str(q.get("i")),)
 elif "il" in r:
  if "succ" in r and r["succ"] in levels:levels[r["il"]]=levels[r["succ"]]+1
 elif "ie" in r:expr[r["ie"]]=r
thm=rows[-1]["thm"];assert names[thm["name"]]==("PAFresh","directProofFresh") and thm["levelParams"]==[]
todo=[thm["type"],thm["value"]];seen=set()
while todo:
 i=todo.pop()
 if i in seen:continue
 seen.add(i);r=expr[i]
 if "app" in r:
  q=r["app"];assert q["fn"]<i and q["arg"]<i;todo.extend([q["fn"],q["arg"]])
 elif "const" in r or "natVal" in r:pass
 else:raise ValueError("unsupported emitted witness "+str(r))
ids={};out=[]
for i in sorted(seen):
 r=expr[i]
 if "app" in r:
  q=r["app"];line=f"A {ids[q['fn']]} {ids[q['arg']]}"
 elif "const" in r:
  q=r["const"];u=q["us"];us="none" if not u else "0" if len(u)==1 and levels[u[0]]==0 else "1" if len(u)==1 and levels[u[0]]==1 else None
  assert us is not None
  line=f"C {'.'.join(names[q['name']])} {us}"
 else:line="N "+r["natVal"]
 ids[i]=len(out);out.append(line)
out.extend([f"T {ids[thm['type']]}",f"P {ids[thm['value']]}"])
Path("WireProofRows.txt").write_text("\n".join(out)+"\n","ascii")
print("independent actual candidate proof+type decode",len(seen),"rows", "candidate sha",hashlib.sha256(raw).hexdigest())

