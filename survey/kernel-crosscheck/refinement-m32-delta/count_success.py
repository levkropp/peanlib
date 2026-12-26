from collections import Counter
from pathlib import Path
import hashlib,json,sys
f=Path(sys.argv[1]);D={};K=[]
for l in f.open(encoding="utf-8"):
 s=l.split()
 if not s:continue
 if s[0]=="D":D[int(s[1])]=(s[2],s[3])
 elif s[0]=="K":K.append((int(s[1]),s[2],*s[3:]))
C=Counter((k,*D[i]) for i,k,*_ in K if k in ("lazy","unit-like","reduce"))
print(json.dumps({"sha256":hashlib.sha256(f.read_bytes()).hexdigest(),"counts":[{"marker":k,"mode":m,"result":r,"count":n} for (k,m,r),n in sorted(C.items())]},indent=2))
