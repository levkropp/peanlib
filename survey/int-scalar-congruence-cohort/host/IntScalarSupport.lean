import Mathlib.Algebra.BigOperators.ModEq
import IntPrimeSupport
import IntModEqCompletionSupport
import ModeqReplay_89db5769f79d04b3
namespace Peanlib.IntScalar
open Peanlib.SignedCongr Peanlib.SignedEncoding Peanlib.SignedBits Peanlib.SignedDiv Peanlib.ZModInt Peanlib.Compare Peanlib.IntPrime Peanlib.IntModEqCompletion

theorem zeroCongrDvdCF (D:DvdCert) (m n:Int) : Int.ModEq m 0 n↔m∣n := by
  have h:n-0=n:=addZeroCF n
  have E:=modEqDvdCF D m 0 n
  rw [h] at E
  exact E

theorem zeroCongrMagCF (m:Nat) (n:Int) : natCongr m (encode (0:Int)) (encode n)↔m∣n.natAbs := by
  cases n with
  | ofNat n=>
    constructor
    · rintro ⟨u,v,e⟩
      change (0+0)+m*v=(0+n)+m*u at e
      have H:0+m*v=n+m*u:=by rw [Nat.zero_add 0,Nat.zero_add n] at e;exact e
      exact (dvdMod m n).mpr ((readBalanced H).symm.trans ((dvdMod m 0).mp (dvdToZero m)))
    · intro h
      have H:n%m=0%m:=((dvdMod m n).mp h).trans ((dvdMod m 0).mp (dvdToZero m)).symm
      have E:=writeBalanced H
      refine ⟨0/m,n/m,?_⟩
      change (0+0)+m*(n/m)=(0+n)+m*(0/m)
      rw [Nat.zero_add,Nat.zero_add]
      exact (Nat.zero_add _).symm.trans E.symm
  | negSucc n=>
    constructor
    · rintro ⟨u,v,e⟩
      change (0+n.succ)+m*v=(0+0)+m*u at e
      have H:n.succ+m*v=0+m*u:=by rw [Nat.zero_add n.succ,Nat.zero_add 0] at e;exact e
      exact (dvdMod m n.succ).mpr ((readBalanced H).trans ((dvdMod m 0).mp (dvdToZero m)))
    · intro h
      have H:n.succ%m=0%m:=((dvdMod m n.succ).mp h).trans ((dvdMod m 0).mp (dvdToZero m)).symm
      have E:=writeBalanced H
      refine ⟨n.succ/m,0/m,?_⟩
      change (0+n.succ)+m*(0/m)=(0+0)+m*(n.succ/m)
      rw [Nat.zero_add,Nat.zero_add]
      exact E.trans (Nat.zero_add _)

theorem dvdMagnitudeViaPA (D:DvdCert) (m n:Int) : m∣n↔m.natAbs∣n.natAbs :=
  (zeroCongrDvdCF D m n).symm.trans ((modEqOrdinary m 0 n).symm.trans (zeroCongrMagCF m.natAbs n))

theorem powPosCF (a:Nat) (h:0<a) (k:Nat) : 0<Nat.pow a k := by
  induction k with
  | zero=>exact Nat.zero_lt_succ 0
  | succ k ih=>exact Nat.mul_pos ih h

theorem powStepLtCF (a:Nat) (h:1<a) (k:Nat) : Nat.pow a k<Nat.pow a k.succ := by
  have H:=Nat.mul_lt_mul_of_pos_left h (powPosCF a (Nat.lt_trans (Nat.zero_lt_succ _) h) k)
  rw [Nat.mul_one] at H
  exact H

theorem powLtCF (a:Nat) (h:1<a) {i j:Nat} (hij:i<j) : Nat.pow a i<Nat.pow a j := by
  induction j with
  | zero=>exact False.elim (Nat.not_lt_zero _ hij)
  | succ j ih=>
    cases Nat.decEq i j with
    | isTrue e=>rw [e];exact powStepLtCF a h j
    | isFalse e=>exact Nat.lt_trans (ih (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hij) e)) (powStepLtCF a h j)

theorem powInjectiveCF (S:NatSplitCert) {a:Int} (ha:1<a.natAbs) : Function.Injective (fun n:Nat=>Int.pow a n) := by
  intro i j e
  have E:Nat.pow a.natAbs i=Nat.pow a.natAbs j:=(absPowCF S a i).symm.trans ((congrArg Int.natAbs e).trans (absPowCF S a j))
  cases Nat.decEq i j with
  | isTrue h=>exact h
  | isFalse h=>
    cases Nat.le_total i j with
    | inl le=>exact False.elim (Nat.ne_of_lt (powLtCF _ ha (Nat.lt_of_le_of_ne le h)) E)
    | inr le=>exact False.elim (Nat.ne_of_lt (powLtCF _ ha (Nat.lt_of_le_of_ne le (fun x=>h x.symm))) E.symm)

def intListSum (l:List Int) : Int := l.foldr Int.add 0
def intListProd (l:List Int) : Int := l.foldr Int.mul 1

theorem listProdOneCF (M:MulCert) (n:Int) (l:List Int) (h:∀ x∈l,Int.ModEq n x 1) : Int.ModEq n (intListProd l) 1 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact modMulCF M n a 1 (intListProd l) 1 (h a (.head _)) (ih (fun x hx=>h x (.tail _ hx)))

-- The PA binary-add congruence replay's complete negative arithmetic statement.
def AddCert : Prop := (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((n2 + (n5 + ((n1 * n10) + (n0 * n11)))) = (n3 + (n4 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((n6 + (n9 + ((n1 * n10) + (n0 * n11)))) = (n7 + (n8 + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((n2 + n6) + ((n5 + n9) + ((n1 * n10) + (n0 * n11)))) = ((n3 + n7) + ((n4 + n8) + ((n0 * n10) + (n1 * n11))))) → False)) → False) → False)) → False)))))))))))))
theorem modAddCF (A:AddCert) (x0 x1 x2 x3 x4:Int) : Int.ModEq x0 x1 x2→Int.ModEq x0 x3 x4→Int.ModEq x0 (x1+x3) (x2+x4) :=
  (congrImp (modEqBridge (encode x0) (encode x1) (encode x2) (decode_encode x0) (decode_encode x1) (decode_encode x2)) (congrImp (modEqBridge (encode x0) (encode x3) (encode x4) (decode_encode x0) (decode_encode x3) (decode_encode x4)) (modEqBridge (encode x0) (rawAdd (encode x1) (encode x3)) (rawAdd (encode x2) (encode x4)) (decode_encode x0) (add_correct (encode x1) (encode x3) (decode_encode x1) (decode_encode x3)) (add_correct (encode x2) (encode x4) (decode_encode x2) (decode_encode x4))))).mp (A (encode x0).pos (encode x0).neg (encode x1).pos (encode x1).neg (encode x2).pos (encode x2).neg (encode x3).pos (encode x3).neg (encode x4).pos (encode x4).neg)

theorem listSumZeroCF (A:AddCert) (n:Int) (l:List Int) (h:∀ x∈l,Int.ModEq n x 0) : Int.ModEq n (intListSum l) 0 := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    exact modAddCF A n a 0 (intListSum l) 0 (h a (.head _)) (ih (fun x hx=>h x (.tail _ hx)))
end Peanlib.IntScalar
#print axioms Peanlib.IntScalar.dvdMagnitudeViaPA
#print axioms Peanlib.IntScalar.powInjectiveCF
#print axioms Peanlib.IntScalar.listProdOneCF
#print axioms Peanlib.IntScalar.listSumZeroCF
