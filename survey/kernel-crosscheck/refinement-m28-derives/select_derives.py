import json,sys,hashlib
from pathlib import Path
from functools import lru_cache
trace=Path(sys.argv[1]); candidate=Path(sys.argv[2]); out=Path(sys.argv[3])
allow={"Nat","Nat.zero","Nat.succ","Peanis.Term","Peanis.Term.var","Peanis.Term.zero","Peanis.Term.succ","Peanis.Term.add","Peanis.Term.mul","Peanis.Sub","Peanis.Sub.mk","Peanis.Sub.num","Peanis.Sub.liftN","Peanis.Sub.liftS","Peanis.Term.sub","Peanis.push","id","Peanis.Form","Peanis.Form.bot","Peanis.Form.eq","Peanis.Form.mem","Peanis.Form.imp","Peanis.Form.allN","Peanis.Form.allS","Peanis.Form.atN","Peanis.Form.sub","Peanis.Form.neg","Peanis.Theory","Peanis.Theory.pa","List","List.nil","List.cons","Peanis.Derives"}
names={0:()}
for line in candidate.open(encoding="utf-8"):
 r=json.loads(line)
 if "in" not in r: continue
 if "str" in r: v=r["str"]; names[r["in"]]=names[v["pre"]]+(v["str"],)
 else: v=r["num"]; names[r["in"]]=names[v["pre"]]+(v["i"],)
nameids={i:".".join(n) for i,n in names.items() if all(isinstance(x,str) for x in n) and ".".join(n) in allow}
vals={};spines={};frames={};done={};ps=[]; runtime_names={}; universes={}; levels={}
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
 if q[0]=="L":
  i=int(q[1]); v=q[2:]
  assert i not in levels or levels[i]==v
  levels[i]=v
 if q[0]=="U":
  i=int(q[1]); v=[] if q[2]=="-" else list(map(int,q[2].split(",")))
  assert i not in universes or universes[i]==v
  universes[i]=v
 if q[0]=="B": frames[int(q[1])]=q[2:]
 if q[0]=="D": done[int(q[1])]=q[2:]
 if q[0]=="P": ps.append(tuple(map(int,q[1:])))
def one_level(i):
 ls=universes.get(i)
 if ls is None or len(ls)!=1:return False
 lev=levels.get(ls[0],[])
 return len(lev)==2 and lev[0]=="succ" and levels.get(int(lev[1]))==["zero"]
def zero_level(i):
 ls=universes.get(i)
 return ls is not None and len(ls)==1 and levels.get(ls[0])==["zero"]
def is_const(i,name,one=False,zero=False):
 if i not in vals:return False
 tag,o,binds,a,b,c,d=vals[i]
 return tag=="Const" and o=="0" and binds=="0" and nameids.get(int(a))==name and runtime_names.get(int(a))==names[int(a)] and (one_level(i) if one else zero_level(i) if zero else universes.get(i)==[])
def head(i,name,arity,one=False,zero=False):
 if i not in vals or i not in spines:return None
 tag,o,binds,a,b,c,d=vals[i]
 if tag!="App" or o!="0" or binds!="0" or int(c)!=arity or len(spines[i])!=arity or not is_const(int(a),name,one,zero):return None
 return spines[i]
@lru_cache(None)
def is_term(i,depth=0):
 if depth>64 or i not in vals:return False
 if is_const(i,"Peanis.Term.zero"):return True
 v=head(i,"Peanis.Term.var",1)
 if v:return vals.get(v[0],[""])[0]=="Nat"
 s=head(i,"Peanis.Term.succ",1)
 if s:return is_term(s[0],depth+1)
 for name in ("Peanis.Term.add","Peanis.Term.mul"):
  ab=head(i,name,2)
  if ab:return all(is_term(x,depth+1) for x in ab)
 return False
@lru_cache(None)
def is_sub(i,depth=0):
 if depth>64:return False
 for name in ("Peanis.Sub.liftN","Peanis.Sub.liftS"):
  s=head(i,name,1)
  if s:return is_sub(s[0],depth+1)
 mk=head(i,"Peanis.Sub.mk",2)
 if mk:
  push=head(mk[0],"Peanis.push",3); ident=head(mk[1],"id",1,True)
  return bool(push and ident and is_const(push[0],"Peanis.Term") and is_term(push[1]) and is_const(push[2],"Peanis.Term.var") and is_const(ident[0],"Nat"))
 return False
def is_subterm(i):
 args=head(i,"Peanis.Term.sub",2)
 if args:
  s=head(args[0],"Peanis.Sub.num",1)
  return bool(s and is_sub(s[0]) and is_term(args[1]))
 return False
@lru_cache(None)
def project(i,depth=0):
 if depth>64 or i not in vals:return None
 tag,opened,binds,a,b,c,d=vals[i]
 if opened!="0" or binds!="0": return None
 a,b,c,d=map(int,(a,b,c,d))
 if tag=="Const" and a in nameids and runtime_names.get(a)==names[a]:
  name=nameids[a]
  if universes.get(i)==[]:return (f"(.const «{name}» [])",1)
  if name=="id" and one_level(i):return (f"(.const «{name}» [.succ .zero])",1)
  if name in ("List","List.nil","List.cons") and zero_level(i):return (f"(.const «{name}» [.zero])",1)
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
def is_term_norm(i):return is_term(i) or is_subterm(i)
@lru_cache(None)
def is_form(i,depth=0):
 if depth>64:return False
 if is_const(i,"Peanis.Form.bot"):return True
 for name in ("Peanis.Form.allN","Peanis.Form.allS","Peanis.Form.neg"):
  v=head(i,name,1)
  if v:return is_form(v[0],depth+1)
 v=head(i,"Peanis.Form.eq",2)
 if v:return all(is_term_norm(x) for x in v)
 v=head(i,"Peanis.Form.mem",2)
 if v:return is_term_norm(v[0]) and vals.get(v[1],[""])[0]=="Nat"
 v=head(i,"Peanis.Form.imp",2)
 if v:return all(is_form(x,depth+1) for x in v)
 v=head(i,"Peanis.Form.atN",2)
 if v:return is_form(v[0],depth+1) and is_term_norm(v[1])
 v=head(i,"Peanis.Form.sub",2)
 if v:return is_sub(v[0]) and is_form(v[1],depth+1)
 return False
@lru_cache(None)
def is_ctx(i,depth=0):
 if depth>64:return False
 p=head(i,"List.nil",1,zero=True)
 if p:return is_const(p[0],"Peanis.Form")
 p=head(i,"List.cons",3,zero=True)
 if p:return is_const(p[0],"Peanis.Form") and is_form(p[1]) and is_ctx(p[2],depth+1)
 return False
def is_derives(i):
 p=head(i,"Peanis.Derives",3)
 return bool(p and is_const(p[0],"Peanis.Theory.pa") and is_ctx(p[1]) and is_form(p[2]))
eligible=[]
for event,f in frames.items():
 parent,mode,l,r,ctx=f
 if mode not in ("E","C") or ctx!="-" or done.get(event)!=[mode,"1"]:continue
 l,r=int(l),int(r)
 if l==r or not is_derives(l) or not is_derives(r):continue
 L,R=project(l),project(r)
 if L is None or R is None:continue
 eligible.append((event,l,r,L[0],R[0]))
unique={}
for e in eligible:
 key=(e[1],e[2]);unique.setdefault(key,e)
# Preserve actual source V IDs as a shared DAG; no duplicate expanded trees.
rows=[]; ids={}
def collect(i):
 if i in ids:return ids[i]
 tag,opened,binds,a,b,c,d=vals[i]
 assert opened=="0" and binds=="0"
 a,b,c,d=map(int,(a,b,c,d))
 if tag=="Const": row=f"(.constant {chr(96)}{nameids[a]} {1 if one_level(i) else 2 if zero_level(i) else 0})"
 elif tag=="Nat": row=f"(.nat {a+(b<<32)})"
 elif tag=="App":
  head=collect(a); args=[collect(k) for k in spines[i]]
  row=f"(.app {head} [{','.join(map(str,args))}])"
 else: raise ValueError(tag)
 index=len(rows);ids[i]=index;rows.append((i,row));return index
cases=[]
for e in sorted(unique.values(),key=lambda e:len(e[3])+len(e[4])):
 event,arg,expected,expr,typ=e
 cases.append((event,arg,expected,collect(arg),collect(expected)))
with out.open("w",encoding="utf-8",newline="\n") as f:
 f.write("import DerivesCompose\nopen Lean4Lean CompactDependent\nnamespace DerivesRaw\n")
 f.write("inductive Node where\n  | constant (n : Name) (levelKind : Nat)\n  | nat (n : Nat)\n  | app (head : Nat) (args : List Nat)\n")
 f.write("structure ValueRow where\n  raw : Nat\n  node : Node\n")
 for j in range(0,len(rows),128):
  chunk=rows[j:j+128];f.write(f"def ns{j//128} : List ValueRow := [\n")
  for i,(raw,row) in enumerate(chunk):
   f.write(f"  ⟨{raw},{row}⟩"+("," if i+1<len(chunk) else "")+"\n")
  f.write("]\n")
 f.write("def nodes : List ValueRow := ["+",".join(f"ns{j//128}" for j in range(0,len(rows),128))+"].flatten\n")
 f.write("structure Case where\n  event : Nat\n  arg : Nat\n  expected : Nat\n  expr : Nat\n  ty : Nat\n")
 for j in range(0,len(cases),128):
  chunk=cases[j:j+128];f.write(f"def cs{j//128} : List Case := [\n")
  for i,(event,arg,expected,expr,ty) in enumerate(chunk):
   f.write(f"  ⟨{event},{arg},{expected},{expr},{ty}⟩"+("," if i+1<len(chunk) else "")+"\n")
  f.write("]\n")
 f.write("def cases : List Case := ["+",".join(f"cs{j//128}" for j in range(0,len(cases),128))+"].flatten\nend DerivesRaw\n")
meta={"traceSha256":hashlib.sha256(trace.read_bytes()).hexdigest(),"candidateSha256":hashlib.sha256(candidate.read_bytes()).hexdigest(),"eligibleEvents":len(eligible),"uniquePairs":len(unique),"rawDagRows":len(rows),"runtimeNameRows":len(runtime_names),"actualEmptyUniverseConstRows":sum(1 for raw,_ in rows if vals[raw][0]=="Const" and universes.get(raw)==[]),"runtimeStructuredNameCrossCheck":True,"allECFrames":sum(1 for f in frames.values() if f[1] in ("E","C")),"nameIds":nameids,"allEligibleEventIDs":[e[0] for e in eligible],"selection":"successful empty-context distinct E/C PA Derives of typed normalized List Form contexts and Form conversion; exact runtime/candidate structured names and universe lists (id.{1}, List.nil/cons.{0}); tree size<=4096 depth<=64"}
out.with_suffix(".json").write_text(json.dumps(meta,indent=2),encoding="utf-8")
print(json.dumps({k:v for k,v in meta.items() if k!="allEligibleEventIDs"},indent=2))