import Replay
import BundleSupport
import CleanNatRing
namespace Peanlib.CloudNatRingBundle
open Peanlib.Compare Peanlib.CloudRingBundleSupport Peanlib.CleanNatRing
abbrev AddLaw := ∀ a b c:Nat, nPair (nle a b→nle (a+c) (b+c)) (nle (a+c) (b+c)→nle a b)
abbrev StrictLaw := ∀ a b c:Nat,nle 1 c→nle a.succ b→nle (a*c).succ (b*c)
abbrev CancelLaw := ∀ a b c:Nat,c≠0→a*c=b*c→a=b
abbrev Bundle := nPair (nle 0 1) (nPair (0≠1) (nPair AddLaw (nPair StrictLaw CancelLaw)))
theorem bundle : Bundle := Replay.exportedNegative
theorem zeroLE : (0:Nat)≤1 := Stable.take (fun no=>bundle (fun h _=>no ((nleIff _ _).mp h)))
theorem zeroNE : (0:Nat)≠1 := fun h=>(tail bundle) (fun l _=>l h)
theorem addLE (a b c:Nat) (h:a≤b) : a+c≤b+c := Stable.take (fun no=>(tail (tail bundle)) (fun l _=>l a b c (fun f _=>no ((nleIff _ _).mp (f ((nleIff _ _).mpr h))))))
theorem addCancel (a b c:Nat) (h:a+c≤b+c) : a≤b := Stable.take (fun no=>(tail (tail bundle)) (fun l _=>l a b c (fun _ r=>no ((nleIff _ _).mp (r ((nleIff _ _).mpr h))))))
theorem mulStrict (a b c:Nat) (hc:0<c) (h:a<b) : a*c<b*c := Stable.take (fun no=>(tail (tail (tail bundle))) (fun l _=>no ((nleIff _ _).mp (l a b c ((nleIff _ _).mpr hc) ((nleIff _ _).mpr h)))))
theorem mulCancel (a b c:Nat) (hc:c≠0) (h:a*c=b*c) : a=b := Stable.take (fun no=>(tail (tail (tail bundle))) (fun _ r=>no (r a b c hc h)))
theorem exactDomain : @IsDomain Nat semiring where
 exists_pair_ne := ⟨0,1,zeroNE⟩
 mul_left_cancel_of_ne_zero := by intro c hc a b h; change Nat.mul c a=Nat.mul c b at h; exact mulCancel a b c hc ((Nat.mul_comm c a).symm.trans (h.trans (Nat.mul_comm c b)))
 mul_right_cancel_of_ne_zero := by intro c hc a b h; exact mulCancel a b c hc h
theorem exactStrict : @IsStrictOrderedRing Nat semiring partialOrder where
 exists_pair_ne := ⟨0,1,zeroNE⟩
 zero_le_one := zeroLE
 add_le_add_left a b h c := addLE a b c h
 add_le_add_right a b h c := by
  change Nat.le (Nat.add c a) (Nat.add c b)
  rw [show Nat.add c a=Nat.add a c from Nat.add_comm c a,show Nat.add c b=Nat.add b c from Nat.add_comm c b]
  exact addLE a b c h
 le_of_add_le_add_left c a b h := by
  change Nat.le (Nat.add c a) (Nat.add c b) at h
  rw [show Nat.add c a=Nat.add a c from Nat.add_comm c a,show Nat.add c b=Nat.add b c from Nat.add_comm c b] at h
  exact addCancel a b c h
 le_of_add_le_add_right c a b h := addCancel a b c h
 mul_lt_mul_of_pos_left c hc a b h := by
  change Nat.lt (Nat.mul c a) (Nat.mul c b)
  rw [show Nat.mul c a=Nat.mul a c from Nat.mul_comm c a,show Nat.mul c b=Nat.mul b c from Nat.mul_comm c b]
  exact mulStrict a b c hc h
 mul_lt_mul_of_pos_right c hc a b h := mulStrict a b c hc h
#print axioms exactDomain
#print axioms exactStrict
end Peanlib.CloudNatRingBundle
