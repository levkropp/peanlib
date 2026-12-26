import subprocess,sys
from pathlib import Path
p,exe=sys.argv[1:3]
with open(Path(p)/"Probe.ndjson","wb") as out,open(Path(p)/"ExportProbe.log","wb") as err:
    subprocess.run([exe,"M32Probe","--","M32Probe.deltaUnit"],cwd=p,stdout=out,stderr=err,check=True)