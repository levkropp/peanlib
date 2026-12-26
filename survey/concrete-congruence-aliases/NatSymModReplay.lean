import IntMoreReplays

namespace NatSymModReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n4
v n1
* 1 2
+ 0 3
v n2
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
imp 15 10
+ 5 3
+ 0 7
= 17 18
imp 19 10
all 20
imp 21 10
imp 22 10
all 23
imp 24 10
imp 16 25
all 26
all 27
all 28"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
v n4
v n1
* 1 2
+ 0 3
v n2
v n0
* 1 6
+ 5 7
= 4 8
bot
imp 9 10
all 11
imp 12 10
imp 13 10
all 14
hyp
v n5
* 17 2
+ 0 18
* 17 6
+ 1 20
= 19 21
imp 22 10
all 23
imp 24 10
imp 25 10
all 26
imp 27 10
v n6
* 29 2
+ 1 30
* 29 6
+ 17 32
= 31 33
imp 34 10
all 35
imp 36 10
imp 37 10
all 38
imp 39 10
spec 38 6 16
= 8 4
spec 23 2 16
* 17 5
+ 1 44
= 6 45
refl 4
law 47
subst 46 4 8 16 48
mp 42 43 49
intro 50
mp 25 41 51
intro 52
mp 40 16 53
intro 54
gen 55
mp 12 16 56
intro 57
dne 58
mp 28 16 59
intro 60
gen 61
mp 15 16 62
intro 63
dne 64
intro 65
gen 66
gen 67
gen 68"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((n1 + (n0 * n3)) = (n2 + (n0 * n4))) → False)) → False) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n2 + (n0 * n3)) = (n1 + (n0 * n4))) → False)) → False) → False)) → False))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, ((n1 + (n0 * n3)) = (n2 + (n0 * n4))))) → (∃ n3 : Nat, (∃ n4 : Nat, ((n2 + (n0 * n3)) = (n1 + (n0 * n4))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end NatSymModReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace NatSymModReplay
open Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end NatSymModReplay
