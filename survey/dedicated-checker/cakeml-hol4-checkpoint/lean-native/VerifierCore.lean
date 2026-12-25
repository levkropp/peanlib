import Topological
open Peanis
namespace PACompute
/-- Proof-carrying semantic checker. The native evaluator erases the proof
payload, so this is efficient compiled computation, not stock kernel replay.
Soundness of positive output is stock-proved at the source level. -/
def verify (goal : Form) (d : Proof) : Option (PLift (Derives .pa [] goal)) :=
  if h : accept .pa goal d then
    some ⟨(accept_iff.mp ⟨d,h⟩).2.2⟩
  else none

theorem verified_sound (goal : Form) (d : Proof)
    {cert : PLift (Derives .pa [] goal)} (_ : verify goal d = some cert) :
    Derives .pa [] goal := cert.down

theorem verify_iff (goal : Form) (d : Proof) :
    (verify goal d).isSome = true ↔ accept .pa goal d = true := by
  simp [verify]

#print axioms verify
#print axioms verified_sound
#print axioms verify_iff
end PACompute

