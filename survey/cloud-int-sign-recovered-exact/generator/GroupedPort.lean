import Arithmetic
import Mathlib.Data.Sign.Defs
namespace Peanlib.CloudIntSign
def pos : Int→Nat
  | .ofNat n=>n
  | .negSucc _=>0
def neg : Int→Nat
  | .ofNat _=>0
  | .negSucc n=>n.succ
def code : SignType→Nat
  | .neg=>0
  | .zero=>1
  | .pos=>2
def tag : Int→Nat
  | .ofNat 0=>1
  | .ofNat (_+1)=>2
  | .negSucc _=>0
def render : Nat→Int
  | 0=>.negSucc 0
  | 1=>.ofNat 0
  | _=>.ofNat 1
def castCF : SignType→Int
  | .neg=>.negSucc 0
  | .zero=>.ofNat 0
  | .pos=>.ofNat 1
def signCF (n:Int) : SignType :=
  @ite SignType (Int.lt (Int.ofNat 0) n) (Int.decLt 0 n) SignType.pos
    (@ite SignType (Int.lt n (Int.ofNat 0)) (Int.decLt n 0) SignType.neg SignType.zero)
abbrev G (p q z:Nat) := (p<q → z=0) ∧ (p=q → z=1) ∧ (q<p → z=2)
theorem graphZero : G 0 0 1 := ⟨fun h=>False.elim (Nat.not_lt_zero 0 h),fun _=>rfl,fun h=>False.elim (Nat.not_lt_zero 0 h)⟩
theorem graphPos (n:Nat) : G n.succ 0 2 :=
  ⟨fun h=>False.elim (Nat.not_lt_zero _ h),fun h=>False.elim (Nat.noConfusion (P:=False) h),fun _=>rfl⟩
theorem graphNeg (n:Nat) : G 0 n.succ 0 :=
  ⟨fun _=>rfl,fun h=>False.elim (Nat.noConfusion (P:=False) h.symm),fun h=>False.elim (Nat.not_lt_zero _ h)⟩
theorem nativeGraph (n:Int) : G (pos n) (neg n) (tag (Int.sign n)) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact graphZero
    | succ n => exact graphPos n
  | negSucc n => exact graphNeg n
theorem zeroSign : signCF (.ofNat 0)=SignType.zero := by
  rfl
theorem posSign (n:Nat) : signCF (.ofNat n.succ)=SignType.pos := by
  have h : Int.lt (.ofNat 0) (.ofNat n.succ) := by
    change Int.NonNeg (Int.subNatNat n.succ 1)
    unfold Int.subNatNat
    rw [Nat.succ_sub_succ 0 n,Nat.zero_sub n]
    exact .mk _
  exact if_pos h
theorem negSign (n:Nat) : signCF (.negSucc n)=SignType.neg := by
  cases n <;> rfl
theorem otherGraph (n:Int) : G (pos n) (neg n) (code (signCF n)) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => rw [zeroSign]; exact graphZero
    | succ n => rw [posSign]; exact graphPos n
  | negSucc n => rw [negSign]; exact graphNeg n
theorem nativeRender (n:Int) : render (tag (Int.sign n))=Int.sign n := by
  cases n with
  | ofNat n => cases n <;> rfl
  | negSucc n => rfl
theorem castRender (s:SignType) : render (code s)=castCF s := by cases s <;> rfl
theorem signEq : ∀ n:Int, Int.sign n=castCF (signCF n) := by
  intro n
  have h := Replay.arithmetic (pos n) (neg n) (tag (Int.sign n)) (code (signCF n)) (nativeGraph n) (otherGraph n)
  exact (nativeRender n).symm.trans ((congrArg render h).trans (castRender _))
end Peanlib.CloudIntSign
#print axioms Peanlib.CloudIntSign.nativeGraph
#print axioms Peanlib.CloudIntSign.otherGraph
#print axioms Peanlib.CloudIntSign.signEq

#print axioms Int.sign
#print axioms Peanlib.CloudIntSign.pos
#print axioms Peanlib.CloudIntSign.neg
#print axioms Peanlib.CloudIntSign.tag
#print axioms Peanlib.CloudIntSign.graphZero
#print axioms Peanlib.CloudIntSign.graphPos
#print axioms Peanlib.CloudIntSign.graphNeg
#print axioms Peanlib.CloudIntSign.nativeRender
#print axioms Peanlib.CloudIntSign.zeroSign
#print axioms Peanlib.CloudIntSign.posSign
#print axioms Peanlib.CloudIntSign.negSign
