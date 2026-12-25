import Replay
import Mathlib.NumberTheory.Multiplicity
namespace Peanlib.CheckedOddSquare
theorem subZero {x y : Nat} (h : x ≤ y) : x - y = 0 := by
  induction x generalizing y with
  | zero => exact Nat.zero_sub _
  | succ x ih =>
    cases y with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ y => exact (Nat.succ_sub_succ x y).trans (ih (Nat.le_of_succ_le_succ h))

theorem undo (x z : Nat) : x + z - x = z := by
  induction x with
  | zero => exact Nat.zero_add z
  | succ x ih =>
    exact (congrArg (fun a => a - x.succ) (Nat.succ_add x z)).trans
      ((Nat.succ_sub_succ (x + z) x).trans ih)

theorem readSub {x y z : Nat} (h : x + z = y) : z = y - x :=
  (undo x z).symm.trans (congrArg (fun a => a - x) h)

theorem addSub {x y : Nat} (h : x ≤ y) : x + (y - x) = y :=
  let ⟨_,h⟩ := Nat.le.dest h
  (congrArg (fun a => x + a) (readSub h)).symm.trans h

theorem splitFuel (m : Nat) (hm : 0 < m) (fuel n : Nat) (hn : n < fuel) :
    m * Nat.div.go m hm fuel n hn + Nat.modCore.go m hm fuel n hn = n := by
  induction fuel generalizing n with
  | zero => exact False.elim (Nat.not_lt_zero _ hn)
  | succ k ih =>
    rw [Nat.div.go, Nat.modCore.go]
    by_cases h : m ≤ n
    · rw [dif_pos h, dif_pos h, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
      exact (congrArg (fun r => m + r) (ih _ (Nat.div_rec_fuel_lemma hm h hn))).trans (addSub h)
    · rw [dif_neg h, dif_neg h]
      exact Nat.zero_add _

theorem splitCore {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + Nat.modCore n m = n := by
  change m * Nat.div n m + Nat.modCore n m = n
  unfold Nat.div Nat.modCore
  rw [dif_pos hm, dif_pos hm]
  exact splitFuel m hm _ n _

theorem remSmall {m n : Nat} (h : n < m) : Nat.modCore n m = n := by
  have hm : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le n) h
  unfold Nat.modCore
  rw [dif_pos hm, Nat.modCore.go, dif_neg (Nat.not_le_of_lt h)]

theorem splitNat {m : Nat} (hm : 0 < m) (n : Nat) :
    m * (n / m) + n % m = n := by
  have e : n % m = Nat.modCore n m := by
    cases n with
    | zero => exact (remSmall hm).symm
    | succ n =>
      change (if m ≤ n.succ then Nat.modCore n.succ m else n.succ) = _
      by_cases h : m ≤ n.succ
      · exact if_pos h
      · exact (if_neg h).trans (remSmall (Nat.lt_of_not_ge h)).symm
  exact (congrArg (fun r => m * (n / m) + r) e).trans (splitCore hm n)

theorem byZero (n : Nat) : n / 0 = 0 := by
  change Nat.div n 0 = _
  unfold Nat.div
  exact dif_neg (Nat.not_lt_zero _)

theorem modZero (n : Nat) : n % 0 = n := by
  cases n with
  | zero => rfl
  | succ n =>
    change (if 0 ≤ n.succ then Nat.modCore n.succ 0 else n.succ) = n.succ
    unfold Nat.modCore
    rw [if_pos (Nat.zero_le _), dif_neg (Nat.not_lt_zero _)]

theorem smaller {m a b r s : Nat} (hlt : a < b) (h : r < m) :
    m * a + r < m * b + s :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left h (m * a))
    (Nat.le_trans (Nat.mul_le_mul_left m hlt) (Nat.le_add_right _ _))

theorem splitUnique {m a b r s : Nat} (hr : r < m) (hs : s < m)
    (he : m * a + r = m * b + s) : a = b ∧ r = s := by
  have eq : a = b := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he) (smaller h hs))
    · exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_ge (Nat.le_of_eq he.symm) (smaller h hr))
  subst b
  exact ⟨rfl,(readSub he).trans (undo _ _)⟩
-- Decide divisibility via the remainder, without an axiom-dependent
-- decision instance. The zero-divisor case is included.
theorem dvdMod (m n : Nat) : m ∣ n ↔ n % m = 0 := by
  constructor
  · rintro ⟨q,hq⟩
    cases m with
    | zero => exact (modZero n).trans (hq.trans (Nat.zero_mul q))
    | succ m =>
      have h := Nat.succ_pos m
      exact (splitUnique (Nat.mod_lt n h) h ((splitNat h n).trans hq)).2
  · intro e
    cases m with
    | zero => exact ⟨0,(modZero n).symm.trans e⟩
    | succ m =>
      exact ⟨n / m.succ,(splitNat (Nat.succ_pos m) n).symm.trans (congrArg (_ + ·) e)⟩

def NLe (a b:Nat) : Prop := (∀ k:Nat,a+k=b→False)→False
def NSub (a b d:Nat) : Prop := ((NLe b a→b+d=a)→(NLe a b→d=0)→False)→False
def NRem (a m r : Nat) : Prop :=
  ((m = 0 → r = a) →
    (NLe 1 m → ((NLe (r + 1) m → ((∀ q : Nat, m * q + r = a → False) → False) → False) → False)) →
    False) → False
def NDvd (m n:Nat) : Prop := (∀ q:Nat,m*q=n→False)→False
def oddSq (n:Nat) : Nat := (2*n+1)*(2*n+1)
abbrev RemCert := ∀ n r : Nat, NRem (oddSq n) 4 r → r = 1
abbrev DivCert := ∀ n t:Nat,NSub (oddSq n) 1 t→NDvd 8 t

theorem nleToLe {a b:Nat} (h:NLe a b) : a≤b :=
  Decidable.byContradiction (fun no=>h (fun k e=>no (Nat.le.intro e)))
theorem leToNle {a b:Nat} (h:a≤b) : NLe a b :=
  fun no=>let ⟨k,e⟩:=Nat.le.dest h;no k e

theorem subGraphCF (a b:Nat) : NSub a b (a-b) :=
  fun no=>no (fun hb=>addSub (nleToLe hb)) (fun ha=>subZero (nleToLe ha))

theorem remGraphCF (a m:Nat) : NRem a m (a%m) := by
  intro no
  apply no
  · intro h;rw [h];exact modZero _
  · intro h bad
    have hm:0<m:=nleToLe h
    exact bad (leToNle (Nat.mod_lt a hm)) (fun no=>no (a/m) (splitNat hm a))

theorem ndvdToDvdCF {m n:Nat} (h:NDvd m n) : m∣n :=
  (dvdMod m n).mpr (Decidable.byContradiction (fun no=>h (fun q e=>no ((dvdMod m n).mp ⟨q,e.symm⟩))))

theorem sqModCF (C:RemCert) (n:Nat) : oddSq n%4=1 := C n _ (remGraphCF _ 4)
theorem sqDvdCF (C:DivCert) (n:Nat) : 8∣oddSq n-1 := ndvdToDvdCF (C n _ (subGraphCF _ 1))

def natOdd (x:Nat) : Prop := ∃ n:Nat,x=2*n+1
def intOdd (x:Int) : Prop := ∃ n:Int,x=2*n+1

theorem natSquareCF (n:Nat) : Nat.pow n 2=n*n:=by
  change (1*n)*n=n*n
  rw [Nat.one_mul]
theorem intSquareAbsCF (x:Int) : Int.pow x 2=Int.ofNat (x.natAbs*x.natAbs) := by
  cases x with
  | ofNat n=>exact congrArg Int.ofNat (natSquareCF n)
  | negSucc n=>exact congrArg Int.ofNat (natSquareCF n.succ)

theorem oddNegCF (n:Nat) : 2*Int.negSucc n+1=Int.negSucc (2*n) := by
  change Int.negOfNat (2*n.succ)+Int.ofNat 1=Int.negSucc (2*n)
  change Int.subNatNat 1 ((2*n).succ.succ)=Int.negSucc (2*n)
  exact Int.subNatNat_of_sub_eq_succ rfl

theorem signedOddSquareCF {x:Int} (h:intOdd x) : ∃ n:Nat,Int.pow x 2=Int.ofNat (oddSq n) := by
  obtain ⟨n,e⟩:=h
  cases n with
  | ofNat n=>
    rw [e,intSquareAbsCF]
    exact ⟨n,rfl⟩
  | negSucc n=>
    rw [e,oddNegCF,intSquareAbsCF]
    exact ⟨n,rfl⟩

theorem intOddSqModCF (C:RemCert) {x:Int} (h:intOdd x) : Int.pow x 2%4=1 := by
  obtain ⟨n,e⟩:=signedOddSquareCF h
  rw [e]
  exact congrArg Int.ofNat (sqModCF C n)

theorem intOddSqDvdCF (C:DivCert) {x:Int} (h:intOdd x) : (8:Int)∣Int.pow x 2-1 := by
  obtain ⟨n,e⟩:=signedOddSquareCF h
  obtain ⟨q,he⟩:=sqDvdCF C n
  have hp:0<oddSq n:=Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
  have E:Int.ofNat (oddSq n)-1=Int.ofNat (oddSq n-1):=Int.subNatNat_of_sub_eq_zero (subZero hp)
  exact ⟨Int.ofNat q,(congrArg (fun z:Int=>z-1) e).trans (E.trans (congrArg Int.ofNat he))⟩

theorem natOddSqDvdCF (C:DivCert) {x:Nat} (h:natOdd x) : 8∣Nat.pow x 2-1 := by
  obtain ⟨n,e⟩:=h
  rw [e,natSquareCF]
  exact sqDvdCF C n
end Peanlib.CheckedOddSquare
#print axioms Peanlib.CheckedOddSquare.intOddSqModCF
#print axioms Peanlib.CheckedOddSquare.intOddSqDvdCF
#print axioms Peanlib.CheckedOddSquare.natOddSqDvdCF
