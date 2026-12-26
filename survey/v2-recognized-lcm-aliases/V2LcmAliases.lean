import RootFactorSupport
import Mathlib.Data.Nat.GCD.Basic
import V2LcmReplay0
import V2LcmReplay1

namespace V2LcmReplay0
open RootExtract.Compare

theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))))))) ↔
    (∀ a0 : Nat, (∀ a1 : Nat, ((a0 ∣ a1) → (∀ a2 : Nat, (a0 ∣ (Nat.lcm a1 a2)))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (imp_congr (nDvdIff a0 a1) (forall_congr' (fun a2 : Nat => (by
    constructor
    · intro source
      exact (nDvdIff a0 (Nat.lcm a1 a2)).mp (source (Nat.lcm a1 a2) ((nLcmIff a1 a2 (Nat.lcm a1 a2)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nLcmIff a1 a2 g0).mp hg0
      subst g0
      exact (nDvdIff a0 (Nat.lcm a1 a2)).mpr source))))))))

theorem original : (∀ a0 : Nat, (∀ a1 : Nat, ((a0 ∣ a1) → (∀ a2 : Nat, (a0 ∣ (Nat.lcm a1 a2)))))) :=
  equivalent.mp exportedNegative

open Lean in
run_cmd do
  for n in [``equivalent, ``original] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

end V2LcmReplay0

namespace V2LcmReplay1
open RootExtract.Compare

theorem equivalent :
    (∀ n0 : Nat, (∀ n1 : Nat, (((∀ n2 : Nat, (((n0 * n2) = n1) → False)) → False) → (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((n2 * n4) = n3) → False)) → False) → (((((∀ n4 : Nat, (((n1 * n4) = n3) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((n2 * n5) = n4) → False)) → False) → (((∀ n5 : Nat, (((n1 * n5) = n4) → False)) → False) → ((∀ n5 : Nat, (((n3 * n5) = n4) → False)) → False)))) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((n0 * n4) = n3) → False)) → False))))))) ↔
    (∀ a0 : Nat, (∀ a1 : Nat, ((a0 ∣ a1) → (∀ a2 : Nat, (a0 ∣ (Nat.lcm a2 a1)))))) :=
  (forall_congr' (fun a0 : Nat => (forall_congr' (fun a1 : Nat => (imp_congr (nDvdIff a0 a1) (forall_congr' (fun a2 : Nat => (by
    constructor
    · intro source
      exact (nDvdIff a0 (Nat.lcm a2 a1)).mp (source (Nat.lcm a2 a1) ((nLcmIff a2 a1 (Nat.lcm a2 a1)).mpr rfl))
    · intro source g0 hg0
      have eg0 := (nLcmIff a2 a1 g0).mp hg0
      subst g0
      exact (nDvdIff a0 (Nat.lcm a2 a1)).mpr source))))))))

theorem original : (∀ a0 : Nat, (∀ a1 : Nat, ((a0 ∣ a1) → (∀ a2 : Nat, (a0 ∣ (Nat.lcm a2 a1)))))) :=
  equivalent.mp exportedNegative

open Lean in
run_cmd do
  for n in [``equivalent, ``original] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms in {n} = {deps}"

end V2LcmReplay1
