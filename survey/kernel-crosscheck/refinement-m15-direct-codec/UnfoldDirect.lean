import SharedEmitter
import AuthorizedCarryTarget
open Lean Peanis PAData
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000
set_option Elab.async false
namespace PAFresh
run_cmd do
  let t0 ← IO.monoMsNow
  let input ← IO.FS.readFile "candidate.stream"
  let .ok parsed := parseStream input | throwError "invalid candidate"
  let .some expected := AuthorizedCarryTarget.expectedTarget | throwError "missing expected"
  let .some root := selectRoots parsed.nodes parsed.targetId parsed.certId | throwError "invalid roots"
  unless root.target == expected do throwError "wrong target"
  let t1 ← IO.monoMsNow
  IO.println s!"decoded exact target-certificate {t1-t0}ms"
  let .some ((ty,proof),n) := SharedDirect.run expected root.certificate | throwError "emitter rejected"
  let t2 ← IO.monoMsNow
  IO.println s!"shared proof expression emit {t2-t1}ms, interned nodes {n}"
  Lean.Elab.Command.liftCoreM do
    modifyEnv (fun env => Kernel.resetDiag (Kernel.enableDiag env true))
    addDecl (.thmDecl { name := `PAFresh.directProof, levelParams := [], type := ty, value := proof })
    let counts := (Kernel.getDiagnostics (← getEnv)).unfoldCounter.toList
    IO.println s!"unfolded distinct={counts.length}"
    for (n,c) in counts do IO.println s!"unfold {n}: {c}"
  let t3 ← IO.monoMsNow
  IO.println s!"stock kernel addDecl {t3-t2}ms; total {t3-t0}ms"
#print axioms PAFresh.directProof
end PAFresh
namespace PAFresh
def target : Form := AuthorizedCarryTarget.authorizedFormula

/-- Exact independently normalized authorized target, not emitter-supplied type. -/
theorem sourceExact : Derives .pa [] AuthorizedCarryTarget.authorizedFormula :=
  directProof

theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  ⟨rfl,rfl,sourceExact⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  sound sourceExact ρ (fun _ mem => nomatch mem)

theorem exportedNegative (ρ : Env) : (negative target).denote ρ :=
  (negative_iff target ρ).mp (paSound ρ)

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (translate target).denote emptyEnv :=
  (translation_iff em target emptyEnv).mp (paSound emptyEnv)

#print axioms exported
#print axioms sourceExact
#print axioms paProof
#print axioms paSound
#print axioms exportedNegative
end PAFresh
