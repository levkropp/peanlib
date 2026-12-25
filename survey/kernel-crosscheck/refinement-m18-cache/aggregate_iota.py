import json,collections
from pathlib import Path
lines=Path("IotaTrace.log").read_text("utf-8-sig").splitlines()
rows=[];pending=None
header="rec ctor k eta literal str first major nargs args fields kargs ctor_arity ctor_fields levels required closed lam all".split()
for line in lines:
 if line.startswith("IOTA\t"):
  assert pending is None
  vals=line.split("\t")[1:];assert len(vals)==len(header)
  pending=dict(zip(header,vals))
  for key in ("first","major","nargs","args","fields","kargs","ctor_arity","ctor_fields","levels","required","all"):pending[key]=int(pending[key])
  for key in ("k","eta","str","closed","lam"):pending[key]=pending[key]=="true"
 elif line.startswith("IOTAARGS\t"):
  assert pending is not None
  pending["assembled_agrees"]=line.endswith("true")
  rows.append(pending);pending=None
assert pending is None
def eligible(r):
 return (not r["k"] and not r["eta"] and not r["str"] and r["all"]<=32 and r["closed"] and r["lam"] and
         r["ctor_arity"]==r["kargs"] and r["ctor_fields"]==r["fields"] and
         r["levels"]==r["required"] and r["args"]==r["nargs"] and r["assembled_agrees"])
bad=[r for r in rows if not eligible(r)]
summary={"events":len(rows),"eligible":len(rows)-len(bad),"ineligible":len(bad),"max_all":max(r["all"] for r in rows),"argument_mismatches":sum(not r["assembled_agrees"] for r in rows),
 "literal_counts":dict(collections.Counter(r["literal"] for r in rows)),"k_count":sum(r["k"] for r in rows),"eta_count":sum(r["eta"] for r in rows),"string_count":sum(r["str"] for r in rows),
 "raw_rhs_not_closed":sum(not r["closed"] for r in rows),"raw_rhs_not_lambda":sum(not r["lam"] for r in rows),
 "ctor_mismatch":sum(r["ctor_arity"]!=r["kargs"] or r["ctor_fields"]!=r["fields"] for r in rows),
 "recursors":dict(collections.Counter(r["rec"] for r in rows)),
 "rules": [{"rec":n,"ctor":c,"literal":l,"count":k} for (n,c,l),k in collections.Counter((r["rec"],r["ctor"],r["literal"]) for r in rows).items()],
 "ineligible_shapes":[{"event":dict(x),"count":n} for x,n in collections.Counter(tuple(r.items()) for r in bad).items()]}
Path("IotaSummary.json").write_text(json.dumps(summary,indent=2)+"\n","utf8")
print({k:v for k,v in summary.items() if k not in ("rules","ineligible_shapes")})
print("ineligible unique",len(summary["ineligible_shapes"]))


