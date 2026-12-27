import QuadAddPA
import ClassSupport
namespace Peanlib.QuadClassRing
open Peanlib.ZsqrtdMulSupport
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
abbrev qZero {d:Int}:Zsqrtd d := ⟨0,0⟩
abbrev qOne {d:Int}:Zsqrtd d := ⟨1,0⟩
def qAdd {d:Int}(a b:Zsqrtd d):Zsqrtd d := ⟨Int.add a.re b.re,Int.add a.im b.im⟩
def qNeg {d:Int}(a:Zsqrtd d):Zsqrtd d := ⟨Int.neg a.re,Int.neg a.im⟩
def qSub {d:Int}(a b:Zsqrtd d):Zsqrtd d := qAdd a (qNeg b)
def qMul {d:Int}(a b:Zsqrtd d):Zsqrtd d := ⟨Int.add (Int.mul a.re b.re) (Int.mul (Int.mul d a.im) b.im),Int.add (Int.mul a.re b.im) (Int.mul a.im b.re)⟩
def qOfNat {d:Int}(n:Nat):Zsqrtd d := ⟨Int.ofNat n,0⟩
def qOfInt {d:Int}(n:Int):Zsqrtd d := ⟨n,0⟩
theorem qAddAssoc {d:Int}(a b c:Zsqrtd d):qAdd (qAdd a b) c=qAdd a (qAdd b c) := ext (q_int_add_assoc _ _ _) (q_int_add_assoc _ _ _)
theorem qAddComm {d:Int}(a b:Zsqrtd d):qAdd a b=qAdd b a := ext (q_int_add_comm _ _) (q_int_add_comm _ _)
theorem qZeroAdd {d:Int}(a:Zsqrtd d):qAdd qZero a=a := ext (q_int_zero_add _) (q_int_zero_add _)
theorem qAddZero {d:Int}(a:Zsqrtd d):qAdd a qZero=a := (qAddComm _ _).trans (qZeroAdd a)
theorem qNegAddCancel {d:Int}(a:Zsqrtd d):qAdd (qNeg a) a=qZero := ext (q_int_add_neg _) (q_int_add_neg _)
theorem qSubSelf {d:Int}(a:Zsqrtd d):qSub a a=qZero := ext (q_int_sub_self _) (q_int_sub_self _)
theorem qSubZero {d:Int}(a:Zsqrtd d):qSub a qZero=a := ext (q_int_sub_zero _) (q_int_sub_zero _)
theorem qSubAddSub {d:Int}(a b c:Zsqrtd d):qAdd (qSub a b) (qSub b c)=qSub a c := ext (q_int_sub_add_sub _ _ _) (q_int_sub_add_sub _ _ _)
theorem qNegSubSwap {d:Int}(a b:Zsqrtd d):qNeg (qSub a b)=qSub b a := ext (q_int_neg_sub_swap _ _) (q_int_neg_sub_swap _ _)
def qAddCommMonoid (d:Int):AddCommMonoid (Zsqrtd d) where
 add := qAdd
 zero := qZero
 nsmul := @nsmulRec (Zsqrtd d) ⟨qZero⟩ ⟨qAdd⟩
 add_assoc := qAddAssoc
 add_comm := qAddComm
 zero_add := qZeroAdd
 add_zero := qAddZero
def qAddMonoidOne (d:Int):AddMonoidWithOne (Zsqrtd d) where
 __ := qAddCommMonoid d
 one := qOne
 natCast := qOfNat
 natCast_zero := rfl
 natCast_succ _ := rfl
theorem exactCharZero {d:Int}:@CharZero (Zsqrtd d) (qAddMonoidOne d) := by
 constructor
 intro m n h
 exact Peanlib.QuadScalarClasses.injectCF m n ((congrArg (fun q:Nat=>q+0) (Int.ofNat.inj (congrArg Zsqrtd.re h))).trans (Nat.zero_add n).symm)
#print axioms qAddCommMonoid
#print axioms qAddMonoidOne
#print axioms exactCharZero
end Peanlib.QuadClassRing
