"""Read only candidate theorem TYPE, never proof value, and reconstruct
its constructor-only PA formula for the independent stock target audit."""
from pathlib import Path
import json,sys,hashlib
source=Path(sys.argv[1] if len(sys.argv)>1 else "FreshCandidate.ndjson")
raw=source.read_bytes();rows=[json.loads(x) for x in raw.splitlines()]
names={0:()};expr={}
for r in rows:
 if "in" in r:
  if "str" in r:
   q=r["str"];names[r["in"]]=names[q["pre"]]+(q["str"],)
  else:
   q=r["num"];names[r["in"]]=names[q["pre"]]+(str(q.get("i")),)
 elif "ie" in r:expr[r["ie"]]=r
thm=rows[-1]["thm"];assert names[thm["name"]]==("PAFresh","directProofFresh") and thm["levelParams"]==[]
def spine(i):
 args=[]
 while "app" in expr[i]:
  q=expr[i]["app"];args.append(q["arg"]);i=q["fn"]
 assert "const" in expr[i];q=expr[i]["const"]
 return ".".join(names[q["name"]]),list(reversed(args)),q["us"]
head,args,ls=spine(thm["type"])
assert head=="Peanis.Derives" and len(args)==3 and not ls
assert spine(args[0])==("Peanis.Theory.pa",[],[])
h,a,u=spine(args[1]);assert h=="List.nil" and len(a)==1 and spine(a[0])==("Peanis.Form",[],[])
arity={"Peanis.Term.var":1,"Peanis.Term.zero":0,"Peanis.Term.succ":1,"Peanis.Term.add":2,"Peanis.Term.mul":2,
       "Peanis.Form.bot":0,"Peanis.Form.eq":2,"Peanis.Form.mem":2,"Peanis.Form.imp":2,"Peanis.Form.allN":1,"Peanis.Form.allS":1}
def render(i):
 r=expr[i]
 if "natVal" in r:
  n=r["natVal"];assert isinstance(n,str) and n.isdigit();return n
 h,a,u=spine(i)
 assert h in arity and len(a)==arity[h] and not u
 return h if not a else "("+h+" "+" ".join(map(render,a))+")"
formula=render(args[2])
out="import AuthorizedStatement\nopen Peanis\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n-- candidate bytes SHA256 "+hashlib.sha256(raw).hexdigest()+"\n"
out+="def rawCandidateFormula : Form := "+formula+"\n"
out+="theorem actual_candidate_type_exact : Derives .pa [] rawCandidateFormula = AuthorizedPAFresh.statement := rfl\n#print axioms rawCandidateFormula\n#print axioms actual_candidate_type_exact\n"
Path("WireTargetAudit.lean").write_text(out,"utf8")
print("candidate type raw root",thm["type"],"formula root",args[2],"formula chars",len(formula),"decoded candidate PROOF value never rendered")

