import Replay
import CleanSignedClasses
import SignedClassHost
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
namespace Peanlib.CloudIntAddOrder
open Peanlib.SignedEncoding Peanlib.Compare Peanlib.SignedClassHost Peanlib.CleanSignedClasses
theorem forward (a b c:Int) (h:a≤b) : a+c≤b+c := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have hx : decode x=a := decode_encode a
 have hy : decode y=b := decode_encode b
 have hz : decode z=c := decode_encode c
 have hi : nle (x.pos+y.neg) (x.neg+y.pos) := (sLeIff x y).mpr (hx.symm ▸ hy.symm ▸ h)
 have p : decode (rawAdd x z)≤decode (rawAdd y z) := Decidable.byContradiction (fun no=>Replay.exportedNegative x.pos x.neg y.pos y.neg z.pos z.neg (fun l _=>no ((sLeIff _ _).mp (l hi))))
 rw [rawAdd_correct,rawAdd_correct,hx,hy,hz] at p
 exact p
theorem exact : AddLeftMono Int where
 elim := by intro c a b h; change c+a≤c+b; rw [addCommCF c a,addCommCF c b]; exact forward a b c h
theorem exactMonoid : @IsOrderedAddMonoid Int addComm preorder where
 add_le_add_left a b h c := forward a b c h
 add_le_add_right a b h c := by
  change c+a≤c+b
  rw [addCommCF c a,addCommCF c b]
  exact forward a b c h
#print axioms exact
#print axioms exactMonoid
end Peanlib.CloudIntAddOrder
