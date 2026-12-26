import sys,json,hashlib
from pathlib import Path
trace,manifest=map(Path,sys.argv[1:3])
B={};D={};V={};order=[]
for l in trace.open(encoding="utf-8"):
 q=l.split()
 if not q:continue
 if q[0]=="B":B[int(q[1])]=q[3:]
 elif q[0]=="D":D[int(q[1])]=q[2:];order.append(int(q[1]))
 elif q[0]=="V":V[int(q[1])]=q[2:]
m=json.loads(manifest.read_text(encoding="utf-8"))
assert [x["id"] for x in m]==order and len(B)==len(D)==len(m)
positive=failed=open_id=0
for x in m:
 i=x["id"]; mode,l,r,ctx=B[i];result=int(D[i][1])
 assert x["mode"].endswith("."+mode) or x["mode"]==mode
 assert (x["left"],x["right"],x["result"])==(int(l),int(r),result)
 if mode in ("E","C") and result==0:
  assert x["proofs"]==[],(i,x);failed+=1
 else:
  assert len(x["proofs"])==(2 if mode=="A" else 1)
  positive+=1
  if ctx!="-":
   assert mode=="E" and l==r and V[int(l)][1]=="0"
   open_id+=1
print(json.dumps({"traceSha256":hashlib.sha256(trace.read_bytes()).hexdigest(),"manifestSha256":hashlib.sha256(manifest.read_bytes()).hexdigest(),"positive":positive,"failedWithoutProof":failed,"closedIdentityUnderScope":open_id},indent=2))
