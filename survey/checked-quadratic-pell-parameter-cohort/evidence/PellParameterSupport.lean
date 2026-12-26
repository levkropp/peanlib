import PellRecurrenceSupport
import QuadDifference
namespace Peanlib.CheckedPellParameter
open Peanlib.CheckedPellRecurrence Peanlib.Compare
abbrev nSub (a b c:Nat) := nPair (nle b a → b+c=a) (nle a b → c=0)
structure ParamCert : Prop where
 equation : ∀ a d, nle 2 a → nSub (a*a) 1 d → a*a=d+1
 positive : ∀ a d, nle 2 a → nSub (a*a) 1 d → nle 1 d
 toEquation : ∀ A B, nSub A B 1 → A=B+1
 toSub : ∀ A B, A=B+1 → nSub A B 1

theorem dPosCF (C:ParamCert) (a:Nat) (h:1<a) : 0<a*a-1 :=
 (nltIff _ _).mp (C.positive a (a*a-1) ((nltIff _ _).mpr h) ((nsubIff _ _ _).mpr rfl))
theorem paramGap (C:ParamCert) (a:Nat) (h:1<a) : a*a=(a*a-1)+1 :=
 C.equation a (a*a-1) ((nltIff _ _).mpr h) ((nsubIff _ _ _).mpr rfl)

theorem subCastEqCF (a b:Nat) : Int.ofNat a-Int.ofNat b=Int.subNatNat a b := by
 cases b with
 | zero=>rw [Int.subNatNat_of_sub_eq_zero (Nat.zero_sub a)];rfl
 | succ b=>rfl

theorem intGapIff (A B:Nat) : Int.ofNat A-Int.ofNat B=1 ↔ A=B+1 := by
 constructor
 · intro h
   have E : Int.subNatNat A B=Int.subNatNat 1 0 := (subCastEqCF A B).symm.trans (h.trans (Peanlib.CheckedQuad.Difference.pos 1).symm)
   exact (Nat.add_zero A).symm.trans ((Peanlib.CheckedQuad.Difference.eq A B 1 0).mp E)
 · intro h
   exact (subCastEqCF A B).trans (((Peanlib.CheckedQuad.Difference.eq A B 1 0).mpr ((Nat.add_zero A).trans h)).trans (Peanlib.CheckedQuad.Difference.pos 1))

theorem subIntGap {A B C:Nat} (H:A+B=C) : Int.ofNat A=Int.ofNat C-Int.ofNat B := by
 rw [subCastEqCF,← H]
 have K := Peanlib.CheckedQuad.Difference.cancel_right A 0 B
 change Int.subNatNat (A+B) (0+B)=Int.subNatNat A 0 at K
 rw [Nat.zero_add] at K
 exact (K.trans (Peanlib.CheckedQuad.Difference.pos A)).symm

theorem dzCF (C:ParamCert) (a:Nat) (h:1<a) : Int.ofNat (a*a-1)=Int.ofNat a*Int.ofNat a-1 :=
 subIntGap (paramGap C a h).symm

def isPellClean {d:Int} : Zsqrtd d→Prop
 | ⟨x,y⟩ => x*x-d*y*y=1

theorem isPellNatCF (C:ParamCert) (a:Nat) (_h:1<a) (x y:Nat) :
 isPellClean (⟨Int.ofNat x,Int.ofNat y⟩:Zsqrtd (Int.ofNat (a*a-1))) ↔ x*x-(a*a-1)*y*y=1 := by
 let A:=x*x
 let B:=(a*a-1)*y*y
 change Int.ofNat A-Int.ofNat B=1 ↔ A-B=1
 constructor
 · intro h
   exact ((nsubIff A B 1).mp (C.toSub A B ((intGapIff A B).mp h))).symm
 · intro h
   exact (intGapIff A B).mpr (C.toEquation A B ((nsubIff A B 1).mpr h.symm))
end Peanlib.CheckedPellParameter
#print axioms Peanlib.CheckedPellParameter.dPosCF
#print axioms Peanlib.CheckedPellParameter.dzCF
#print axioms Peanlib.CheckedPellParameter.isPellNatCF
