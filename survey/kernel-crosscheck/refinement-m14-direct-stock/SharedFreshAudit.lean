import SharedFreshWitness
open Peanis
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