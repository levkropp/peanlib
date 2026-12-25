import json,re,hashlib,sys
from pathlib import Path
root=Path(r"C:\Users\Med\AppData\Local\Temp\slean-peanis-refinement-m11-replay-baseline")
pins={"baseline_replay_core.ndjson":"ff8c9d46488bcc6ac12b0ad7b11c85716a8710c549227a62e301bbba11c6e51b","baseline_rules_peanis.ndjson":"f4707a4999974731ca434ed75a65f9949427a3801377ef379e054f53aabed2af","baseline_rules_stock.ndjson":"46541b08dab283d49579bda2d43d9656fbb6aaD186e6ec95a995b3eac145a39f".lower()}
def read(f,pin):
 raw=f.read_bytes(); assert hashlib.sha256(raw).hexdigest()==pin
 names={0:()}; known={}
 for line in raw.decode("utf8").splitlines():
  r=json.loads(line)
  if "in" in r:
   k=next(k for k in r if k!="in");q=r[k];names[r["in"]]=names[q["pre"]]+((k,q.get("str",q.get("i"))),)
  elif not any(k in r for k in ("meta","ie","il")):
   k=next(iter(r));q=r[k]
   entries=[(k,q)] if k!="inductive" else [(kind,v) for kind in ("types","ctors","recs") for v in q[kind]]
   for kind,v in entries:
    name=names[v["name"]]
    # Match typed structured names, not mere tokens except at diagnostic display boundary.
    known[name]=(kind,v["name"])
 return known
def counts(path):
 text=path.read_text("utf-8-sig")
 entries=dict((k,int(n)) for k,n in re.findall(r"^unfold (.+): (\d+)$",text,re.M))
 assert len(entries)==59
 return entries
a=counts(Path("UnfoldStock.log"));b=counts(Path("UnfoldSlean.log"));assert a==b
sources={f:read(root/f,p) for f,p in pins.items()}
rows=[]
for n,c in sorted(a.items(),key=lambda p:-p[1]):
 # Diagnostic pretty-printed forms used here are all unescaped simple tokens.
 assert re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z0-9_]+)*",n),n
 name=tuple(('str',part) for part in n.split("."))
 hits=[{"file":f,"name-id":m[name][1],"kind":m[name][0]} for f,m in sources.items() if name in m]
 rows.append({"name":n,"count":c,"baseline":hits})
unmatched=[r["name"] for r in rows if not r["baseline"]]
print("declared baseline coverage",len(rows)-len(unmatched),"/",len(rows),"total diagnostic counts",sum(a.values()),"unmatched",unmatched)
Path("UnfoldProfile.json").write_text(json.dumps({"stock_slean_diagnostics_equal":True,"baseline_pins":pins,"rows":rows,"unmatched":unmatched},indent=2)+"\n","utf8")

