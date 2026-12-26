import subprocess,sys,json
from pathlib import Path
p,exe=sys.argv[1:3]
path=Path(p)/"Genuine.ndjson"
with path.open("wb") as out,(Path(p)/"Export.log").open("wb") as err:
    subprocess.run([exe,"GenuineReceipt","--","GenuineReceipt.directProof"],cwd=p,stdout=out,stderr=err,check=True)
rows=[json.loads(x) for x in path.open(encoding="utf-8")]
n=sum(len(v["inductive"]["types"])+len(v["inductive"]["ctors"])+len(v["inductive"]["recs"]) if "inductive" in v else sum(k in v for k in ("def","thm","opaque","axiom")) for v in rows)
print("stock dependencies",n-1,"all declarations",n)