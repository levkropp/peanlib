import subprocess,sys,json
from pathlib import Path
p,exe=sys.argv[1:3]
with open(Path(p)/"Probe.ndjson","wb") as out,open(Path(p)/"ExportProbe.log","wb") as err:
    subprocess.run([exe,"M33Probe","--","M33Probe.natOrdinary"],cwd=p,stdout=out,stderr=err,check=True)
rows=[json.loads(x) for x in open(Path(p)/"Probe.ndjson",encoding="utf-8")]
n=sum(len(v["inductive"]["types"])+len(v["inductive"]["ctors"])+len(v["inductive"]["recs"]) if "inductive" in v else sum(k in v for k in ("def","thm","opaque","axiom")) for v in rows)
print("declarations",n,"stock",n-1)