import re,sys
from pathlib import Path
text=Path("ActualRustGate.log").read_text("utf-8-sig")
chunk=text.split("TRACE START\n",1)[1].split("\nTRACE END",1)[0].splitlines()
assert re.fullmatch(r"T \d+",chunk[0]);target=int(chunk[0].split()[1]);auth={};events=[];labels={"L":"load","V":"value","M":"semanticMissing"}
for line in chunk[1:]:
 parts=line.split()
 if parts[0]=="A":
  assert len(parts)==3 and parts[1].isdigit() and parts[2] in ("0","1")
  n=int(parts[1]);assert n not in auth;auth[n]=int(parts[2]);continue
 if parts[0]=="P":
  assert len(parts)==2;events.append(".probe none" if parts[1]=="-" else f".probe (some {int(parts[1])})")
 elif parts[0] in labels:
  assert len(parts)==2;events.append(f".{labels[parts[0]]} {int(parts[1])}")
 elif parts==["N"]:events.append(".native")
 else: raise ValueError(line)
assert len(auth)==155 and target not in auth
def liststr(xs):return "["+", ".join(map(str,xs))+"]"
stock=liststr(sorted(auth));vv=liststr(sorted(k for k,v in auth.items() if v))
code=f"""import ActualGate
open DirectRegistration
namespace ActualRustTrace
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def fixedAuthority : Authority := {{
 stock := {stock}
 target := {target}
 generated := fun n => n >= 2147483648
 hasValue := fun n => {vv}.contains n
}}
def events : List Event := [
  """+",\n  ".join(events)+"""
]
def final : Runtime := trace fixedAuthority {} events
theorem gated : register fixedAuthority final true = some (fixedAuthority.target :: fixedAuthority.stock) := by decide
theorem exact_registration : Good fixedAuthority final ∧ True ∧ fixedAuthority.target ∉ fixedAuthority.stock ∧
  fixedAuthority.target :: fixedAuthority.stock = fixedAuthority.target :: fixedAuthority.stock := by
  have h := register_trace gated
  exact ⟨h.1,True.intro,h.2.2.1,h.2.2.2⟩
theorem no_denied : final.denied = false := by decide
theorem no_native : final.native = false := by decide
theorem exact_loaded : final.loaded.length = 131 := by decide
theorem exact_values : final.values.length = 52 := by decide
theorem exact_optional_absences : final.optionalAbsent.length = 23 := by decide
#print axioms gated
#print axioms exact_registration
#print axioms no_denied
#print axioms no_native
#print axioms exact_loaded
#print axioms exact_values
#print axioms exact_optional_absences
end ActualRustTrace
"""
Path("ActualRustTrace.lean").write_text(code,"utf8")
print("stock authority",len(auth),"trace events",len(events),"target",target)

