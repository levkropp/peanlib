import GraphHost
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Group.Submonoid.Membership
namespace Peanlib.CloudStarClosure
open Peanlib.Compare
open Set
abbrev NEx (P:Nat→Prop) := (∀ k,P k→False)→False
abbrev SquareGap (a b:Nat) := NEx (fun k=>b=a+k*(1*1))
abbrev CodedStar := ∀ a b:Nat,nPair (nle a b→SquareGap a b) (SquareGap a b→nle a b)
abbrev RawStar := StarOrderedRing Nat
abbrev CodedOne := ∀ n:Nat,NEx (fun k=>n=k*1)
abbrev RawOne := AddSubmonoid.closure ({1}:Set Nat)=⊤
theorem oneMemSquare : (1:Nat)∈AddSubmonoid.closure (Set.range fun x:Nat=>star x*x) :=
 AddSubmonoid.subset_closure ⟨1,rfl⟩
theorem everyMemSquare (n:Nat) : n∈AddSubmonoid.closure (Set.range fun x:Nat=>star x*x) := by
 induction n with
 | zero=>exact AddSubmonoid.zero_mem _
 | succ n ih=>exact AddSubmonoid.add_mem _ ih oneMemSquare
theorem starRawToCoded : RawStar→CodedStar := by
 intro raw a b no
 apply no
 · intro hle deny
   obtain ⟨p,hmem,hp⟩:=(raw.le_iff a b).mp ((nleIff _ _).mp hle)
   apply deny p
   simpa only [Nat.one_mul,Nat.mul_one] using hp
 · intro h
   apply (nleIff _ _).mpr
   apply Decidable.byContradiction
   intro deny
   apply h
   intro k e
   exact deny ((raw.le_iff a b).mpr ⟨k*(1*1),everyMemSquare _,e⟩)
theorem starCodedToRaw : CodedStar→RawStar := by
 intro h
 constructor
 intro a b
 constructor
 · intro hle
   have ex : ∃ k:Nat,b=a+k*(1*1) := by
    classical
    by_contra deny
    exact h a b (fun l _=>l ((nleIff _ _).mpr hle) (fun k e=>deny ⟨k,e⟩))
   obtain ⟨k,e⟩:=ex
   exact ⟨k*(1*1),everyMemSquare _,e⟩
 · rintro ⟨p,hm,e⟩
   apply Decidable.byContradiction
   intro deny
   exact h a b (fun _ r=>deny ((nleIff _ _).mp (r (fun bad=>bad p (by simpa only [Nat.one_mul,Nat.mul_one] using e)))))
theorem oneRawToCoded : RawOne→CodedOne := by
 intro raw n no
 have hm:n∈AddSubmonoid.closure ({1}:Set Nat) := by rw [raw]; exact AddSubmonoid.mem_top _
 obtain ⟨k,h⟩:=AddSubmonoid.mem_closure_singleton.mp hm
 exact no k h.symm
theorem oneCodedToRaw : CodedOne→RawOne := by
 intro h
 apply le_antisymm le_top
 intro n _
 have ex : ∃ k:Nat,n=k*1 := by
  classical
  by_contra deny
  exact h n (fun k e=>deny ⟨k,e⟩)
 obtain ⟨k,e⟩:=ex
 exact AddSubmonoid.mem_closure_singleton.mpr ⟨k,e.symm⟩
#print axioms starRawToCoded
#print axioms starCodedToRaw
#print axioms oneRawToCoded
#print axioms oneCodedToRaw
end Peanlib.CloudStarClosure
