import QuadCharZeroBase
import OrderSupport
import TranslationSupport
import ZsqrtdAddExact
namespace Peanlib.QuadClassRing
open Peanlib.ZsqrtdMulSupport
set_option warn.classDefReducibility false
set_option linter.style.haveILetI false
abbrev qLe {d:Nat}(a b:Zsqrtd (Int.ofNat d)):Prop := Zsqrtd.Nonneg (qSub b a)
abbrev qLt {d:Nat}(a b:Zsqrtd (Int.ofNat d)):Prop := ¬qLe b a
theorem qLeRefl {d:Nat}(a:Zsqrtd (Int.ofNat d)):qLe a a := by
 change Zsqrtd.Nonneg (qSub a a)
 rw [qSubSelf]
 exact True.intro
theorem qLeTrans {d:Nat}(a b c:Zsqrtd (Int.ofNat d))(ab:qLe a b)(bc:qLe b c):qLe a c := by
 change Zsqrtd.Nonneg (qSub c a)
 rw [←qSubAddSub c b a]
 exact Peanlib.ZsqrtdAddExact.exactAdd bc ab
theorem qLtIff {d:Nat}(a b:Zsqrtd (Int.ofNat d)):qLt a b↔qLe a b∧¬qLe b a :=
 ⟨fun h=>⟨(Peanlib.QuadOrderRecovered.exactTotal a b).elim id (fun k=>False.elim (h k)),h⟩,fun h=>h.2⟩
def qPreorder (d:Nat):Preorder (Zsqrtd (Int.ofNat d)) where
 le := qLe
 lt := qLt
 le_refl := qLeRefl
 le_trans := qLeTrans
 lt_iff_le_not_ge := qLtIff
theorem exactOrdered {d:Nat} : @IsOrderedAddMonoid (Zsqrtd (Int.ofNat d)) (qAddCommMonoid (Int.ofNat d)) (qPreorder d) := by
 letI : AddCommMonoid (Zsqrtd (Int.ofNat d)) := qAddCommMonoid (Int.ofNat d)
 letI : Preorder (Zsqrtd (Int.ofNat d)) := qPreorder d
 refine {add_le_add_left := ?_,add_le_add_right := ?_}
 · intro a b h c; exact Peanlib.QuadOrderTranslationRecovered.exactRight a b h c
 · intro a b h c
   change qLe (qAdd c a) (qAdd c b)
   rw [qAddComm c a,qAddComm c b]
   exact Peanlib.QuadOrderTranslationRecovered.exactRight a b h c
#print axioms qPreorder
#print axioms exactOrdered
end Peanlib.QuadClassRing
