import json,sys,hashlib
from pathlib import Path
from functools import lru_cache
trace=Path(sys.argv[1]); candidate=Path(sys.argv[2]); out=Path(sys.argv[3])
allow={"Nat","Nat.zero","Nat.succ","Peanis.Term","Peanis.Term.var","Peanis.Term.zero","Peanis.Term.succ","Peanis.Term.add","Peanis.Term.mul","Peanis.Form","Peanis.Form.bot","Peanis.Form.eq","Peanis.Form.mem","Peanis.Form.imp","Peanis.Form.allN","Peanis.Form.allS","Peanis.Theory","Peanis.Theory.pa","Peanis.Theory.permits","Peanis.Theory.aca0","Bool","Bool.true","Bool.false"}
allowed_type={"Nat","Peanis.Term","Peanis.Form","Peanis.Theory","Bool"}
names={0:()}
for line in candidate.open(encoding="utf-8"):
 r=json.loads(line)
 if "in" not in r: continue
 if "str" in r: v=r["str"]; names[r["in"]]=names[v["pre"]]+(v["str"],)
 else: v=r["num"]; names[r["in"]]=names[v["pre"]]+(v["i"],)
nameids={i:".".join(n) for i,n in names.items() if all(isinstance(x,str) for x in n) and ".".join(n) in allow}
vals={};spines={};frames={};done={};ps=[]; runtime_names={}; universes={}
for line in trace.open(encoding="utf-8"):
 q=line.split()
 if q[0]=="V":
  i=int(q[1]); v=q[2:]
  assert i not in vals or vals[i]==v
  vals[i]=v
 if q[0]=="S":
  i=int(q[1]); v=[int(x) for x in q[2].split(",")]
  assert i not in spines or spines[i]==v
  spines[i]=v
 if q[0]=="N":
  i=int(q[1]); raw=q[2:]
  if raw==["anon"]: v=()
  elif raw[0]=="str": v=runtime_names[int(raw[1])]+(bytes.fromhex(raw[2]).decode("utf-8"),)
  elif raw[0]=="num": v=runtime_names[int(raw[1])]+(int(raw[2]),)
  else: raise ValueError(raw)
  assert i not in runtime_names or runtime_names[i]==v
  runtime_names[i]=v
 if q[0]=="U":
  i=int(q[1]); v=[] if q[2]=="-" else list(map(int,q[2].split(",")))
  assert i not in universes or universes[i]==v
  universes[i]=v
 if q[0]=="B": frames[int(q[1])]=q[2:]
 if q[0]=="D": done[int(q[1])]=q[2:]
 if q[0]=="P": ps.append(tuple(map(int,q[1:])))
@lru_cache(None)
def project(i,depth=0):
 if depth>64 or i not in vals:return None
 tag,opened,binds,a,b,c,d=vals[i]
 if opened!="0" or binds!="0": return None
 a,b,c,d=map(int,(a,b,c,d))
 if tag=="Const" and b==0 and a in nameids and runtime_names.get(a)==names[a] and universes.get(i)==[]: return (f"(.const «{nameids[a]}» [])",1)
 if tag=="Nat" and a<2**32 and b<2**32: return (f"(.nat {a+(b<<32)})",1)
 if tag=="App":
  if i not in spines or len(spines[i])!=c: return None
  f=project(a,depth+1)
  if f is None:return None
  e,size=f
  for k in spines[i]:
   x=project(k,depth+1)
   if x is None:return None
   ex,n=x;size+=n+1
   if size>4096:return None
   e=f"(.app {e} {ex})"
  return e,size
 return None
def is_const(i,name):
 if i not in vals:return False
 tag,o,binds,a,b,c,d=vals[i]
 return tag=="Const" and o=="0" and binds=="0" and b=="0" and nameids.get(int(a))==name and runtime_names.get(int(a))==names[int(a)] and universes.get(i)==[]
def is_permits(i):
 if i not in vals or i not in spines:return False
 tag,o,binds,a,b,c,d=vals[i]
 return tag=="App" and o=="0" and binds=="0" and c=="2" and len(spines[i])==2 and is_const(int(a),"Peanis.Theory.permits") and is_const(spines[i][0],"Peanis.Theory.pa")
eligible=[]
for event,f in frames.items():
 parent,mode,l,r,ctx=f
 if mode not in ("E","C") or ctx!="-" or done.get(event)!=[mode,"1"]:continue
 l,r=int(l),int(r)
 if not ((is_const(l,"Bool.true") and is_permits(r)) or (is_const(r,"Bool.true") and is_permits(l))):continue
 L,R=project(l),project(r)
 if L is None or R is None:continue
 eligible.append((event,l,r,L[0],R[0]))
unique={}
for e in eligible:
 key=(e[1],e[2]);unique.setdefault(key,e)
out.parent.mkdir(parents=True,exist_ok=True)
entries=sorted(unique.values(),key=lambda e:len(e[3])+len(e[4]))
chunks=[entries[j:j+64] for j in range(0,len(entries),64)]
def lean(e):return e.replace("«",chr(96)).replace("»","")
for k,chunk in enumerate(chunks):
 fn=out.parent/f"Batch{k:02d}.lean"
 with fn.open("w",encoding="utf-8",newline="\n") as f:
  f.write("import PermitsReadback\nopen Lean4Lean CompactDependent PermitsReadback\n")
  f.write("set_option maxRecDepth 50000\nset_option maxHeartbeats 2000000\n")
  f.write(f"namespace PermitBatch{k:02d}\n")
  f.write("def cases : List (Nat × Nat × Nat × RExpr × RExpr) := [\n")
  for j,(event,l,r,L,R) in enumerate(chunk):f.write(f"  ⟨{event},{l},{r},{lean(L)},{lean(R)}⟩"+("," if j+1<len(chunk) else "")+"\n")
  f.write("]\n")
  f.write("def checked : Bool := cases.all fun e => (readTruePermit e.2.2.2.1 e.2.2.2.2).isSome\n")
  f.write(f"theorem complete : checked=true := by decide\n#print axioms complete\nend PermitBatch{k:02d}\n")
print(f"{len(entries)} exact unique pairs in {len(chunks)} batches")