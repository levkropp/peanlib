import json,hashlib,re
from pathlib import Path
base=Path("AuthorizedTarget.ndjson").read_bytes()
assert hashlib.sha256(base).hexdigest()=="8ae4ada7927e0aef8dd997195689d60a3481bd79f1639e7fd35bf61f13ae515f"
rawlines=base.decode("utf8").splitlines()
rows=[json.loads(l) for l in rawlines]
auth=rows.pop()["def"];rawlines.pop()
assert auth["levelParams"]==[]
authorized_type=auth["value"]
names={0:()};by_name={():0};levels={0:("zero",)};expr={}
def namekey(r):
 return names[r["pre"]]+(("str",r["str"]),)
def ekey(r):
 if "app" in r:return ("A",r["app"]["fn"],r["app"]["arg"])
 if "const" in r:return ("C",r["const"]["name"],tuple(r["const"]["us"]))
 if "natVal" in r:return ("N",r["natVal"])
 return None
for r in rows:
 if "in" in r:
  n=r["in"];q=r.get("str");q2=r.get("num")
  if q is not None: key=namekey(q)
  else: key=names[q2["pre"]]+(("num",str(q2.get("i"))),)
  names[n]=key;by_name[key]=n
 elif "il" in r:
  if "succ" in r:levels[r["il"]]=("succ",r["succ"])
 elif "ie" in r:
  k=ekey(r)
  if k is not None: expr.setdefault(k,r["ie"])
next_expr=max(r["ie"] for r in rows if "ie" in r)+1
next_name=max(names)+1
def dump(r):return json.dumps(r,ensure_ascii=False,separators=(",",":"),sort_keys=True)
def add_name(parts):
 global next_name
 parent=0;key=()
 for part in parts:
  key += (("str",part),)
  if key not in by_name:
   by_name[key]=next_name;names[next_name]=key
   rawlines.append(dump({"in":next_name,"str":{"pre":parent,"str":part}}));next_name+=1
  parent=by_name[key]
 return parent
target=add_name(["PAFresh","directProofFresh"])
assert names[target]==(("str","PAFresh"),("str","directProofFresh"))
def append_expr(key):
 global next_expr
 if key in expr:return expr[key]
 id=next_expr;next_expr+=1;expr[key]=id
 if key[0]=="A":r={"app":{"arg":key[2],"fn":key[1]},"ie":id}
 elif key[0]=="C":r={"const":{"name":key[1],"us":list(key[2])},"ie":id}
 elif key[0]=="N":r={"ie":id,"natVal":key[1]}
 else:raise ValueError(key)
 rawlines.append(dump(r));return id
zero=0;one=next(k for k,v in levels.items() if v==("succ",0))
fresh=[];type_id=proof_id=None
for line in Path("FreshRows.txt").read_text("ascii").splitlines():
 p=line.split(" ")
 if p[0]=="C":
  assert len(p)==3 and p[2] in ("none","0","1")
  name=tuple(("str",x) for x in p[1].split("."))
  assert name in by_name,"untrusted new constant forbidden"
  us=() if p[2]=="none" else (zero,) if p[2]=="0" else (one,)
  fresh.append(append_expr(("C",by_name[name],us)))
 elif p[0]=="A":
  assert len(p)==3 and all(x.isdigit() for x in p[1:])
  f,a=map(int,p[1:]);assert 0<=f<len(fresh) and 0<=a<len(fresh)
  fresh.append(append_expr(("A",fresh[f],fresh[a])))
 elif p[0]=="N":
  assert len(p)==2 and re.fullmatch(r"(0|[1-9][0-9]*)",p[1])
  fresh.append(append_expr(("N",p[1])))
 elif p[0] in ("T","P"):
  assert len(p)==2 and p[1].isdigit() and int(p[1])<len(fresh)
  if p[0]=="T":assert type_id is None;type_id=fresh[int(p[1])]
  else:assert proof_id is None;proof_id=fresh[int(p[1])]
 else:raise ValueError(line)
assert type_id==authorized_type and proof_id is not None
target_decl={"thm":{"all":[target],"levelParams":[],"name":target,"type":type_id,"value":proof_id}}
def save(name,ls,last):
 data=("\n".join(ls+[dump(last)])+"\n").encode("utf8")
 Path(name).write_bytes(data)
 print(name,len(data),hashlib.sha256(data).hexdigest())
save("FreshCandidate.ndjson",rawlines,target_decl)
def change(**kwargs):
 return {"thm":{**target_decl["thm"],**kwargs}}
save("WrongTarget.ndjson",rawlines,change(type=auth["type"]))
save("WrongProof.ndjson",rawlines,change(value=type_id))
save("WrongName.ndjson",rawlines,change(name=auth["name"],all=[auth["name"]]))
self_expr=next_expr
self_rows=rawlines+[dump({"const":{"name":target,"us":[]},"ie":self_expr})]
save("SelfProof.ndjson",self_rows,change(value=self_expr))
# A structurally closed modified stock definition: exact baseline gate must
# reject it, even when the separately authorized theorem type matches.
changed=list(rawlines)
for i,line in enumerate(changed):
 r=json.loads(line)
 if "def" in r:
  x=r["def"];x["value"]=x["type"];changed[i]=dump(r);break
else:raise ValueError("no baseline def")
save("ChangedBaseline.ndjson",changed,target_decl)
print("authorized proposition root",authorized_type,"fresh proof root",proof_id,"new theorem raw name",target,"fresh emitted nodes",len(fresh),"expr rows",next_expr)

