import IntMoreReplays

namespace ValuationDivReplay
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n3
v n2
+ 0 1
v n1
v n0
* 3 4
= 2 5
z
= 0 7
bot
imp 8 9
= 1 7
imp 10 11
* 1 4
v n4
= 13 14
imp 15 9
all 16
imp 17 9
imp 12 18
imp 6 19
all 20
all 21
all 22
all 23"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
z
= 0 1
bot
imp 2 3
v n2
v n0
* 5 6
v n4
= 7 8
imp 9 3
all 10
imp 11 3
hyp
= 5 1
v n1
* 15 6
= 16 0
spec 10 6 13
* 5 15
= 19 6
+ 0 5
+ 8 0
= 22 6
+ 0 1
add0 0
law 25
+ 8 6
= 22 27
refl 21
law 29
subst 28 5 1 13 30
subst 23 24 0 26 31
= 6 22
subst 33 21 16 13 30
subst 20 21 0 32 34
mp 17 18 35
intro 36
intro 37
mp 4 13 13
mp 14 38 39
mp 12 13 40
intro 41
* 15 1
= 43 0
spec 10 1 13
* 5 1
= 46 6
= 6 8
refl 0
law 49
subst 48 0 1 13 50
mul0 15
law 52
subst 47 1 0 51 53
mp 44 45 54
intro 55
mp 12 13 56
intro 57
mp 4 42 58
intro 59
dne 60
intro 61
intro 62
gen 63
gen 64
gen 65
gen 66"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n1) = (n2 * n3)) → ((((n0 = 0) → False) → (n1 = 0)) → ((∀ n4 : Nat, (((n2 * n4) = n0) → False)) → False))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((n0 + n1) = (n2 * n3)) → ((((n0 = 0) → False) → (n1 = 0)) → (∃ n4 : Nat, ((n2 * n4) = n0)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end ValuationDivReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace ValuationDivReplay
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

end ValuationDivReplay
