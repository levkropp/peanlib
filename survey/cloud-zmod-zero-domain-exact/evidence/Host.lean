import Replay
import BundleSupport
import CleanIntRing
namespace Peanlib.CloudIntRingBundle
open Peanlib.Compare Peanlib.CloudRingBundleSupport Peanlib.SignedEncoding Peanlib.SignedClassHost Peanlib.CleanSignedClasses Peanlib.CleanIntRing
abbrev SLe (x y:Code) := nle (x.pos+y.neg) (x.neg+y.pos)
abbrev SLt (x y:Code) := nle (x.pos+y.neg).succ (x.neg+y.pos)
abbrev Pos (z:Code) := nle z.neg.succ z.pos
theorem sLtIff (x y:Code) : SLt x y ↔ decode x<decode y := ltBridge x y rfl rfl
theorem posIff (z:Code) : Pos z ↔ 0<decode z :=
 (nleIff _ _).trans (by
  have h := rawLtIff (natCode 0) z
  change (0+z.neg<0+z.pos) ↔ decode (natCode 0)<decode z at h
  rw [Nat.zero_add,Nat.zero_add,natCode_correct] at h
  exact h)
abbrev AddP (x y z:Code) := nPair (SLe x y→SLe (rawAdd x z) (rawAdd y z)) (SLe (rawAdd x z) (rawAdd y z)→SLe x y)
abbrev StrictP (x y z:Code) := Pos z→SLt x y→SLt (rawMul x z) (rawMul y z)
abbrev CancelP (x y z:Code) := (¬Eqv z (natCode 0))→Eqv (rawMul x z) (rawMul y z)→Eqv x y
abbrev AddLaw := ∀ ap an bp bn cp cn:Nat, AddP ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩
abbrev StrictLaw := ∀ ap an bp bn cp cn:Nat, StrictP ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩
abbrev CancelLaw := ∀ ap an bp bn cp cn:Nat, CancelP ⟨ap,an⟩ ⟨bp,bn⟩ ⟨cp,cn⟩
abbrev Bundle := nPair (nle 0 1) (nPair (0≠1) (nPair AddLaw (nPair StrictLaw CancelLaw)))
theorem bundle : Bundle := Replay.exportedNegative
theorem zeroLE : (0:Int)≤1 := Decidable.byContradiction (fun no=>bundle (fun h _=>no ((sLeIff (natCode 0) (natCode 1)).mp h)))
theorem zeroNE : (0:Int)≠1 := fun h=>(tail bundle) (fun l _=>l (congrArg Int.toNat h))
theorem addLE (a b c:Int) (h:a≤b) : a+c≤b+c := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have hx:decode x=a:=decode_encode a
 have hy:decode y=b:=decode_encode b
 have hz:decode z=c:=decode_encode c
 have hi : SLe x y := (sLeIff x y).mpr (hx.symm ▸ hy.symm ▸ h)
 have p:decode (rawAdd x z)≤decode (rawAdd y z) := Decidable.byContradiction (fun no=>(tail (tail bundle)) (fun l _=>l x.pos x.neg y.pos y.neg z.pos z.neg (fun f _=>no ((sLeIff _ _).mp (f hi)))))
 rw [rawAdd_correct,rawAdd_correct,hx,hy,hz] at p
 exact p
theorem addCancel (a b c:Int) (h:a+c≤b+c) : a≤b := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have hx:decode x=a:=decode_encode a
 have hy:decode y=b:=decode_encode b
 have hz:decode z=c:=decode_encode c
 have hi : SLe (rawAdd x z) (rawAdd y z) := (sLeIff _ _).mpr (by rw [rawAdd_correct,rawAdd_correct,hx,hy,hz]; exact h)
 have p:decode x≤decode y := Decidable.byContradiction (fun no=>(tail (tail bundle)) (fun l _=>l x.pos x.neg y.pos y.neg z.pos z.neg (fun _ r=>no ((sLeIff _ _).mp (r hi)))))
 exact hx ▸ hy ▸ p
theorem mulStrict (a b c:Int) (hc:0<c) (h:a<b) : a*c<b*c := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have hx:decode x=a:=decode_encode a
 have hy:decode y=b:=decode_encode b
 have hz:decode z=c:=decode_encode c
 have hi : SLt x y := (sLtIff x y).mpr (hx.symm ▸ hy.symm ▸ h)
 have hp : Pos z := (posIff z).mpr (hz.symm ▸ hc)
 have p:decode (rawMul x z)<decode (rawMul y z) := Decidable.byContradiction (fun no=>(tail (tail (tail bundle))) (fun l _=>no ((sLtIff _ _).mp (l x.pos x.neg y.pos y.neg z.pos z.neg hp hi))))
 rw [rawMul_correct,rawMul_correct,hx,hy,hz] at p
 exact p
theorem mulCancel (a b c:Int) (hc:c≠0) (h:a*c=b*c) : a=b := by
 let x:=encode a; let y:=encode b; let z:=encode c
 have hx:decode x=a:=decode_encode a
 have hy:decode y=b:=decode_encode b
 have hz:decode z=c:=decode_encode c
 have hn: ¬Eqv z (natCode 0) := fun e=>hc (hz.symm.trans (((eqv_iff _ _).mp e).trans (natCode_correct 0)))
 have he:Eqv (rawMul x z) (rawMul y z) := (eqv_iff _ _).mpr (by rw [rawMul_correct,rawMul_correct,hx,hy,hz]; exact h)
 have p:decode x=decode y := Decidable.byContradiction (fun no=>(tail (tail (tail bundle))) (fun _ r=>no ((eqv_iff _ _).mp (r x.pos x.neg y.pos y.neg z.pos z.neg hn he))))
 exact hx ▸ hy ▸ p
theorem exactDomain : @IsDomain Int semiring where
 exists_pair_ne := ⟨0,1,zeroNE⟩
 mul_left_cancel_of_ne_zero := by intro c hc a b h; change Int.mul c a=Int.mul c b at h; exact mulCancel a b c hc ((mulCommCF c a).symm.trans (h.trans (mulCommCF c b)))
 mul_right_cancel_of_ne_zero := by intro c hc a b h; exact mulCancel a b c hc h
theorem exactStrict : @IsStrictOrderedRing Int semiring partialOrder where
 exists_pair_ne := ⟨0,1,zeroNE⟩
 zero_le_one := zeroLE
 add_le_add_left a b h c := addLE a b c h
 add_le_add_right a b h c := by
  change c+a≤c+b
  rw [addCommCF c a,addCommCF c b]
  exact addLE a b c h
 le_of_add_le_add_left c a b h := by
  change c+a≤c+b at h
  rw [addCommCF c a,addCommCF c b] at h
  exact addCancel a b c h
 le_of_add_le_add_right c a b h := addCancel a b c h
 mul_lt_mul_of_pos_left c hc a b h := by
  change c*a<c*b
  rw [mulCommCF c a,mulCommCF c b]
  exact mulStrict a b c hc h
 mul_lt_mul_of_pos_right c hc a b h := mulStrict a b c hc h
#print axioms exactDomain
#print axioms exactStrict
end Peanlib.CloudIntRingBundle
