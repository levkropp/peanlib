import FinTableBase
import Mathlib.Data.Nat.Init
namespace Peanlib.NatLeRecExact
open Peanlib.FinTableBase Nat
abbrev Cert := NPair (∀ n : Nat, NLe n.succ n → False) (∀ a b c : Nat, NLe a b → NLe b c → NLe a c)
theorem noPred (c:Cert) (n:Nat) : ¬ n.succ ≤ n := fun h => c (fun a _ => a n ((nLeIff _ _).mpr h))
theorem transPA (c:Cert) {a b d:Nat} (x:a≤b) (y:b≤d):a≤d := (nLeIff _ _).mp (fun no=>c (fun _ t=>t a b d ((nLeIff _ _).mpr x) ((nLeIff _ _).mpr y) no))
theorem recSelf (c:Cert) {n:Nat} {motive : (m : Nat) → n ≤ m → Sort u}
    (refl : motive n (Nat.le_refl _))
    (step : ∀ ⦃k⦄ (h : n ≤ k), motive k h → motive (k + 1) (Nat.le_succ_of_le h)) :
    (Nat.leRec (motive := motive) refl step (Nat.le_refl _) : motive n (Nat.le_refl _)) = refl := by
  cases n with
  | zero => rw [Nat.leRec]
  | succ n => rw [Nat.leRec,Or.by_cases,dif_neg (noPred c n)]

theorem recSucc (c:Cert) {n m:Nat} {motive : (m : Nat) → n ≤ m → Sort u}
    (refl : motive n (Nat.le_refl _))
    (step : ∀ ⦃k⦄ (h : n ≤ k), motive k h → motive (k + 1) (Nat.le_succ_of_le h))
    (h1 : n ≤ m) {h2 : n ≤ m + 1} :
    Nat.leRec (motive := motive) refl step h2 = step h1 (Nat.leRec (motive := motive) refl step h1) := by
  conv =>
    lhs
    rw [Nat.leRec,Or.by_cases,dif_pos (transPA c h1 (Nat.le_refl m))]

theorem recSuccOne (c:Cert) {n} {motive : (m : Nat) → n ≤ m → Sort u} (refl step) :
    (Nat.leRec (motive := motive) refl step (Nat.le_succ _)) = step _ refl := by
  rw [recSucc c,recSelf c]

theorem recTrans (c:Cert) {n m k} {motive : (m : Nat) → n ≤ m → Sort u} (refl step)
    (hnm : n ≤ m) (hmk : m ≤ k) :
    Nat.leRec (motive := motive) refl step (Nat.le_trans hnm hmk) =
      Nat.leRec (Nat.leRec refl (fun _ h => step h) hnm) (fun _ h => step (Nat.le_trans hnm h)) hmk := by
  induction hmk with
  | refl => rw [recSelf c]
  | step hmk ih => rw [recSucc c _ _ (transPA c hnm hmk), ih, recSucc c]

theorem recSuccLeft (c:Cert) {motive : (m : Nat) → n ≤ m → Sort u}
    (refl step) {m} (h1 : n ≤ m) (h2 : n + 1 ≤ m) :
    @Nat.leRec _ _ (step (Nat.le_refl _) refl)
        (fun _ h ih => step (Nat.le_of_succ_le h) ih) _ h2 = Nat.leRec (motive := motive) refl step h1 := by
  rw [recTrans c _ _ (Nat.le_succ n) h2, recSuccOne c]
 theorem recOnSelf (c:Cert) {C : Nat → Sort u} {n} {next : ∀ {k}, C k → C (k + 1)} (x : C n) :
    (Nat.leRecOn n.le_refl next x : C n) = x := recSelf c _ _
 theorem recOnSucc (c:Cert) {C : Nat → Sort u} {n m} (h1 : n ≤ m) {h2 : n ≤ m + 1} {next} (x : C n) :
    (Nat.leRecOn h2 next x : C (m + 1)) = next (Nat.leRecOn h1 next x : C m) := recSucc c _ _ _
 theorem recOnSuccOne (c:Cert) {C : Nat → Sort u} {n} {h : n ≤ n + 1} {next : ∀ {k}, C k → C (k + 1)} (x : C n) :
    (Nat.leRecOn h next x : C (n + 1)) = next x := recSuccOne c _ _
 theorem recOnTrans (c:Cert) {C : Nat → Sort u} {n m k} (hnm : n ≤ m) (hmk : m ≤ k) {next} (x : C n) :
    (Nat.leRecOn (Nat.le_trans hnm hmk) (@next) x : C k) = Nat.leRecOn hmk (@next) (Nat.leRecOn hnm (@next) x) := recTrans c _ _ _ _
 theorem recOnSuccLeft (c:Cert) {C : Nat → Sort u} {n m} {next : ∀ {k}, C k → C (k + 1)} (x : C n) (h1 : n ≤ m) (h2 : n + 1 ≤ m) :
    (Nat.leRecOn h2 next (next x) : C m) = (Nat.leRecOn h1 next x : C m) := recSuccLeft c (motive := fun n _ => C n) _ (fun _ _ => @next _) _ _
 theorem decSelf (c:Cert) {n} {motive : (m : Nat) → m ≤ n → Sort u} (of_succ self) :
    Nat.decreasingInduction (motive := motive) of_succ self (Nat.le_refl _) = self := by
  dsimp only [Nat.decreasingInduction]
  rw [recSelf c]
 theorem decSucc (c:Cert) {n} {motive : (m : Nat) → m ≤ n + 1 → Sort u} (of_succ self) (mn : m ≤ n) (msn : m ≤ n + 1) :
    (Nat.decreasingInduction (motive := motive) of_succ self msn : motive m msn) =
      Nat.decreasingInduction (motive := fun m h => motive m (Nat.le_succ_of_le h)) (fun _ _ => of_succ _ _) (of_succ _ _ self) mn := by
  dsimp only [Nat.decreasingInduction]; rw [recSucc c]
 theorem decSuccOne (c:Cert) {n} {motive : (m : Nat) → m ≤ n + 1 → Sort u} (of_succ self) :
    Nat.decreasingInduction (motive := motive) of_succ self n.le_succ = of_succ _ _ self := by
  dsimp only [Nat.decreasingInduction]; rw [recSuccOne c]
 theorem decTrans (c:Cert) {motive : (m : Nat) → m ≤ k → Sort u} (hmn : m ≤ n) (hnk : n ≤ k) (of_succ self) :
    (Nat.decreasingInduction (motive := motive) of_succ self (Nat.le_trans hmn hnk) : motive m _) =
    Nat.decreasingInduction (fun _ _ => of_succ _ _) (Nat.decreasingInduction of_succ self hnk) hmn := by
  induction hnk with
  | refl => rw [decSelf c]
  | step hnk ih => rw [decSucc c _ _ (transPA c hmn hnk), ih, decSucc c]
 theorem decSuccLeft (c:Cert) {motive : (m : Nat) → m ≤ n → Sort u} (of_succ self) (smn : m + 1 ≤ n) (mn : m ≤ n) :
    Nat.decreasingInduction (motive := motive) of_succ self mn = of_succ m smn (Nat.decreasingInduction of_succ self smn) := by
  rw [Subsingleton.elim mn (transPA c (Nat.le_succ m) smn), decTrans c (n := m + 1) (Nat.le_succ m), decSuccOne c]
end Peanlib.NatLeRecExact
#print axioms Peanlib.NatLeRecExact.recSelf
#print axioms Peanlib.NatLeRecExact.recSucc
#print axioms Peanlib.NatLeRecExact.recSuccOne
#print axioms Peanlib.NatLeRecExact.recTrans
#print axioms Peanlib.NatLeRecExact.recSuccLeft


#print axioms Peanlib.NatLeRecExact.recOnSelf
#print axioms Peanlib.NatLeRecExact.recOnSucc
#print axioms Peanlib.NatLeRecExact.recOnSuccOne
#print axioms Peanlib.NatLeRecExact.recOnTrans
#print axioms Peanlib.NatLeRecExact.recOnSuccLeft
#print axioms Peanlib.NatLeRecExact.decSelf
#print axioms Peanlib.NatLeRecExact.decSucc
#print axioms Peanlib.NatLeRecExact.decSuccOne
#print axioms Peanlib.NatLeRecExact.decTrans
#print axioms Peanlib.NatLeRecExact.decSuccLeft
