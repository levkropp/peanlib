import IntMoreReplays

namespace IntXgcdReplay_gcd_zero_left
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "v n1
v n0
* 0 1
z
= 2 3
bot
imp 4 5
all 6
imp 7 5
= 2 0
imp 9 5
all 10
imp 11 5
v n2
= 2 13
imp 14 5
all 15
imp 16 5
imp 17 17
imp 8 18
all 19
imp 20 5
imp 12 21
imp 22 5
imp 23 5
imp 8 24
imp 25 5
all 26"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
v n0
+ 0 1
= 2 1
all 3
s 0
* 1 5
= 6 1
all 7
v n1
* 9 1
= 10 9
bot
imp 11 12
all 13
imp 14 12
all 15
= 10 0
imp 17 12
all 18
imp 19 12
all 20
v n2
= 10 22
imp 23 12
all 24
imp 25 12
imp 26 26
imp 20 27
all 28
imp 29 12
imp 15 30
imp 31 12
hyp
spec 20 1 33
mp 20 33 34
spec 15 1 33
mp 15 33 36
intro 33
intro 38
gen 39
mp 29 37 40
intro 41
mp 32 35 42
intro 43
gen 44
intro 45
* 1 0
= 47 0
spec 18 0 33
mul0 1
law 50
mp 48 49 51
intro 52
gen 53
mp 21 46 54
intro 55
spec 13 5 33
spec 7 1 33
mp 7 57 58
intro 59
gen 60
mp 16 56 61
intro 62
* 9 5
= 64 1
+ 47 1
* 9 0
+ 67 9
= 68 1
spec 3 1 33
+ 1 9
= 68 71
refl 66
law 73
subst 72 47 0 51 74
subst 69 2 1 70 75
mulS 1 0
law 77
subst 65 66 1 76 78
gen 79
mp 8 63 80
intro 81
s 1
+ 0 83
= 84 83
imp 3 85
all 86
+ 0 0
= 88 0
ind 3
add0 0
law 91
mp 89 90 92
s 9
+ 0 94
= 95 1
s 2
+ 0 9
s 98
= 99 83
refl 97
law 101
subst 100 2 1 33 102
addS 0 1
law 104
subst 96 97 83 103 105
intro 106
gen 107
mp 87 93 108
mp 4 82 109"
theorem verified : Peanis.accept Peanis.Theory.pa target certificate := by decide +kernel
theorem exportedNegative :
    (∀ n0 : Nat, ((((∀ n1 : Nat, (((n0 * n1) = 0) → False)) → False) → (((((∀ n1 : Nat, (((n0 * n1) = n0) → False)) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((n1 * n2) = 0) → False)) → False) → (((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False) → ((∀ n2 : Nat, (((n1 * n2) = n0) → False)) → False)))) → False)) → False) → False)) → False)) :=
  Peanis.export_negative verified Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, ((∃ n1 : Nat, ((n0 * n1) = 0)) ∧ ((∃ n1 : Nat, ((n0 * n1) = n0)) ∧ (∀ n1 : Nat, ((∃ n2 : Nat, ((n1 * n2) = 0)) → ((∃ n2 : Nat, ((n1 * n2) = n0)) → (∃ n2 : Nat, ((n1 * n2) = n0)))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end IntXgcdReplay_gcd_zero_left

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace IntXgcdReplay_gcd_zero_left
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

end IntXgcdReplay_gcd_zero_left
