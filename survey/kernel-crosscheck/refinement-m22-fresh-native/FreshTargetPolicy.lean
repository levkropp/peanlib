import WireTargetAudit
open Lean Peanis
namespace FreshTargetPolicy
/-- Target authority contains proposition and declaration identity only.
    A candidate proof is separate and never grants its own authority. -/
structure Authority where
  targetName : Name
  proposition : Form
  stock : List Name
structure Candidate (P : Type) where
  name : Name
  proposition : Form
  dependencies : List Name
  proof : P
/-- Exact raw-form equality here is the semantic boundary of the actual
    exact canonical declaration type comparison. The independently checked
    source WireTargetAudit binds the actual fixed candidate type to this
    authorized proposition. No assertion of native checker soundness. -/
def authorize (a : Authority) (c : Candidate P) : Bool :=
  c.name == a.targetName && c.proposition == a.proposition &&
  !(a.stock.contains c.name) && c.dependencies.all (fun d => a.stock.contains d) &&
  !(c.dependencies.contains c.name)
theorem authorization_exact {a : Authority} {c : Candidate P}
    (h : authorize a c = true) :
    c.name=a.targetName ∧ c.proposition=a.proposition ∧
    c.name∉a.stock ∧ (∀ d∈c.dependencies,d∈a.stock) ∧ c.name∉c.dependencies := by
  -- Form's BEq is used by executable Peanis; use its checked equality law.
  simpa [authorize,Bool.and_eq_true,and_assoc,List.all_eq_true] using h
/-- The authority phase does not confer proof credit: candidate proof may
    differ arbitrarily, only metadata is compared before native proof check. -/
theorem authorization_proof_independent (a : Authority) (c : Candidate P) (p : P) :
    authorize a ({c with proof := p} : Candidate P) = authorize a c := rfl
def register (a : Authority) (c : Candidate P) (workerOk : Bool) : Option (Candidate P) :=
  if authorize a c && workerOk then some c else none
theorem registration_exact {a : Authority} {c r : Candidate P} {ok : Bool}
    (h : register a c ok = some r) :
    r=c ∧ ok=true ∧ authorize a c=true := by
  unfold register at h
  split at h
  next v =>
    simp at h
    have hv : authorize a c=true ∧ ok=true := by simpa [Bool.and_eq_true] using v
    obtain ⟨ha,ho⟩ := hv
    exact ⟨h.symm,ho,ha⟩
  next => contradiction
theorem rejected_worker_never_registers (a : Authority) (c : Candidate P) :
    register a c false = none := by simp [register]
/-- A sound checker supplying a derivation of the candidate proposition
    can be transported to the separately authorized proposition. The
    native checker must prove this premise; its Bool verdict is not used
    as a Lean proof of derivability. -/
theorem transfer_derivation {a : Authority} {c : Candidate P}
    (h : authorize a c=true) (proof : Derives .pa [] c.proposition) :
    Derives .pa [] a.proposition := by
  have he := (authorization_exact h).2.1
  rwa [he] at proof
theorem wire_candidate_exact : Derives .pa [] rawCandidateFormula = AuthorizedPAFresh.statement :=
  actual_candidate_type_exact
theorem wire_authority_exact : AuthorizedPAFresh.statement = Derives .pa [] AuthorizedCarryTarget.authorizedFormula :=
  AuthorizedPAFresh.exact_statement
end FreshTargetPolicy
#print axioms FreshTargetPolicy.authorization_exact
#print axioms FreshTargetPolicy.authorization_proof_independent
#print axioms FreshTargetPolicy.registration_exact
#print axioms FreshTargetPolicy.rejected_worker_never_registers
#print axioms FreshTargetPolicy.transfer_derivation
#print axioms FreshTargetPolicy.wire_candidate_exact
#print axioms FreshTargetPolicy.wire_authority_exact

