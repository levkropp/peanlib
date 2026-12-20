-- General statements for arbitrary accepted PA inputs. These theorems
-- are external to the object theory. No certificate is a premise of
-- consistency and no classical premise enters the negative interpretation.
namespace Peanlib
open Peanis

structure PAResult (p : Form) : Prop where
  closed : p.scoped 0 0
  arithmetic : p.firstOrder
  derivation : Derives .pa [] p
  sound : ∀ ρ, Holds ρ p
  negative : ∀ ρ, (negative p).denote ρ
  ordinary : ∀ ρ, (∀ Q : Prop, Q ∨ ¬Q) → (translate p).denote ρ

theorem accepted_iff (p : Form) :
    (∃ d, accept .pa p d) ↔ p.scoped 0 0 ∧ p.firstOrder ∧ Derives .pa [] p :=
  accept_iff (m := .pa) (p := p)

theorem certify {p : Form} {d : Proof} (h : accept .pa p d) : PAResult p :=
  let ⟨closed, arithmetic, proof⟩ := (accepted_iff p).mp ⟨d,h⟩
  ⟨closed, arithmetic, proof, accept_sound h, export_negative h, export_correct h⟩

theorem consistentPA : ¬ Derives .pa [] .bot := Peanis.consistent .pa

theorem noAcceptedFalse : ¬ ∃ d, accept .pa .bot d :=
  fun h => consistentPA ((accepted_iff .bot).mp h).2.2

#print axioms accepted_iff
#print axioms certify
#print axioms consistentPA
#print axioms noAcceptedFalse

open Lean in
run_cmd do
  for n in [``accepted_iff, ``certify, ``consistentPA, ``noAcceptedFalse] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end Peanlib
