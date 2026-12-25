from pathlib import Path
import os,hashlib
p=Path(os.environ["TEMP"])/"peanis-m12-binding-fixture"/"projection.txt"
lines=p.read_text().splitlines()
assert lines[0]=="M12-CONSTRUCTOR-1 21359" and lines[-2]=="T 331" and lines[-1]=="P 21358"
tags="termVar termZero termSucc termAdd termMul formBot formEq formMem formImp formAllN formAllS lawRefl lawInjective lawNonzero lawAddZero lawAddSucc lawMulZero lawMulSucc proofHole proofHyp proofLaw proofIntro proofApp proofDne proofGenN proofGenS proofSpecN proofSpecS proofSubst proofInd proofComp".split()
nodes=[]
for i,line in enumerate(lines[1:333]):
 q=line.split()
 if q[0]=="N":nodes.append(f"  .nat {int(q[1])}")
 elif q[0]=="C":nodes.append(f"  .constant .{tags[int(q[1])]}")
 elif q[0]=="A":
  f,a=map(int,q[1:]);assert f<i and a<i;nodes.append(f"  .app {f} {a}")
 else:raise ValueError(line)
out=Path("AuthorizedTarget.lean")
out.write_text("""import TargetAuthority
namespace PAData
open Peanis
/-- Fixed independent authorized target from the authenticated stable stock
source receipt target alone. Embedded 332 constructor rows; no proof data. -/
def targetNodes : List DataNode := [
"""+",\n".join(nodes)+"""
]
def expectedTarget : Option Form :=
  match (runData targetNodes #[])[331]?.join with
  | some (Value.form p) => some p
  | _ => none
end PAData
""",encoding="utf-8")
print("target rows",len(nodes),"generated",out.stat().st_size,"source projection hash",hashlib.sha256(p.read_bytes()).hexdigest())