from pathlib import Path
rows=[('Nonneg.add','exactAdd','{d:Nat} {a b:Zsqrtd (Int.ofNat d)} (ha:Zsqrtd.Nonneg a) (hb:Zsqrtd.Nonneg b) : Zsqrtd.Nonneg (a+b)',' ha hb'),('nonneg_add_lem','exactMixed','{d:Nat} {x y z w:Nat} (xy:Zsqrtd.Nonneg (⟨Int.ofNat x,-Int.ofNat y⟩:Zsqrtd (Int.ofNat d))) (zw:Zsqrtd.Nonneg (⟨-Int.ofNat z,Int.ofNat w⟩:Zsqrtd (Int.ofNat d))) : Zsqrtd.Nonneg ((⟨Int.ofNat x,-Int.ofNat y⟩:Zsqrtd (Int.ofNat d))+⟨-Int.ofNat z,Int.ofNat w⟩)',' xy zw')]
for src,thm,typ,args in rows:
 s='''import ZsqrtdAddExact
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace Peanlib.ZsqrtdAddFresh
theorem rawTHM TYPE := Peanlib.ZsqrtdAddExact.THM ARGS
end Peanlib.ZsqrtdAddFresh
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  unless (← collectAxioms `Peanlib.ZsqrtdAddExact.THM).isEmpty do throwError "saved theorem axioms"
  let source := `Zsqrtd.SRC
  let proof := `Peanlib.ZsqrtdAddFresh.rawTHM
  let some (.thmInfo raw) := env.find? source | throwError "source missing"
  let some (.thmInfo clean) := env.find? proof | throwError "saved theorem missing"
  let mut queue := #[proof]
  let mut visited : Std.HashSet Name := {}
  while queue.size > 0 do
    let name := queue.back!
    queue := queue.pop
    if visited.contains name then continue
    visited := visited.insert name
    if name == source then throwError "original source used transitively"
    if let some d := env.find? name then
      queue := queue ++ d.type.getUsedConstants
      if let some value := d.value? (allowOpaque := true) then
        queue := queue ++ value.getUsedConstants
  for need in #[`ZsqrtdAddReplay.exportedNegative,`ZsqrtdAddReplay.verified,`ZsqrtdAddReplay.certificate,`ZsqrtdAddReplay.target] do
    unless visited.contains need do throwError "actual PA proof lineage missing: {need}"
  logInfo m!"opaque-inclusive transitive dependency audit: source absent; PA export reached; visited {visited.size}"
  unless (← collectAxioms proof).isEmpty do throwError "saved theorem axiom dependencies"
  let mut rawDeps : Array Name := #[]
  for c in raw.type.getUsedConstants do
    for ax in ← collectAxioms c do
      unless rawDeps.contains ax do rawDeps := rawDeps.push ax
  let .ok true := Kernel.isDefEq env {} raw.type clean.type | throwError "kernel exact type conversion failed"
  unless rawDeps.isEmpty do throwError "raw source dependencies unexpectedly nonempty"
  logInfo m!"direct exact zero-axiom: {source}; raw source type dependencies: {rawDeps}"
'''
 s=s.replace('THM',thm).replace('TYPE',typ).replace('ARGS',args).replace('SRC',src)
 Path('ZsqrtdAddFresh'+thm+'.lean').write_text(s)
