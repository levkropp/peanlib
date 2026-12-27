import IntCongrBridge
import Mathlib.Data.Int.CardIntervalMod
namespace Peanlib.SignedIntervalCloud
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr
open Finset
abbrev NEx (P:Nat→Prop) := (∀ k, P k → False) → False
abbrev CE (P:Code→Prop) := NEx (fun p => NEx (fun n => P ⟨p,n⟩))
abbrev SLe (a b:Code) := nle (a.pos+b.neg) (a.neg+b.pos)
abbrev SLt (a b:Code) := nle (a.pos+b.neg).succ (a.neg+b.pos)
abbrev SDvd (m a:Code) := CE (fun c => Eqv a (rawMul m c))
abbrev SSub (a b:Code) := rawAdd a (rawNeg b)
theorem pairIff (P Q:Prop) : nPair P Q ↔ P∧Q := by
 classical
 unfold nPair
 tauto
theorem nexIff (P:Nat→Prop) : NEx P ↔ ∃ k,P k := by
 classical
 unfold NEx
 constructor
 · intro h
   by_contra no
   apply h
   intro k hk
   exact no ⟨k,hk⟩
 · rintro ⟨k,hk⟩ no
   exact no k hk
theorem ceIff (P:Code→Prop) : CE P ↔ ∃ c,P c := by
 unfold CE
 rw [nexIff]
 constructor
 · rintro ⟨p,h⟩; obtain ⟨n,h⟩:=(nexIff _).mp h; exact ⟨⟨p,n⟩,h⟩
 · rintro ⟨⟨p,n⟩,h⟩; exact ⟨p,(nexIff _).mpr ⟨n,h⟩⟩
theorem sleIff (a b:Code) : SLe a b ↔ decode a ≤ decode b := (negLeIff _ _).trans (le_iff _ _)
theorem sltIff (a b:Code) : SLt a b ↔ decode a < decode b := ltBridge _ _ rfl rfl
theorem ssubD (a b:Code) : decode (SSub a b)=decode a-decode b := by rw [rawAdd_correct, rawNeg_correct, Int.sub_eq_add_neg]
theorem sdvdIff (m a:Code) : SDvd m a ↔ decode m ∣ decode a := by
 unfold SDvd
 rw [ceIff]
 constructor
 · rintro ⟨c,h⟩; exact ⟨decode c, ((eqv_iff _ _).mp h).trans (rawMul_correct _ _)⟩
 · rintro ⟨z,h⟩; refine ⟨encode z,(eqv_iff _ _).mpr ?_⟩; rw [rawMul_correct,decode_encode]; exact h
theorem sModIff (m a b:Code) : negCongr m a b ↔ Int.ModEq (decode m) (decode a) (decode b) := (negCongrIff _ _ _).trans (rawModEq _ _ _)
abbrev CIco (a b x:Code) := nPair (SLe a x) (SLt x b)
abbrev CIoc (a b x:Code) := nPair (SLt a x) (SLe x b)
abbrev CMap (I:Code→Code→Code→Prop) (a b r v x:Code) := CE (fun y => nPair (I (SSub a v) (SSub b v) y) (nPair (SDvd r y) (Eqv x (rawAdd y v))))
theorem icoIff (a b x:Code) : CIco a b x ↔ decode a ≤ decode x ∧ decode x < decode b := by unfold CIco; rw [pairIff,sleIff,sltIff]
theorem iocIff (a b x:Code) : CIoc a b x ↔ decode a < decode x ∧ decode x ≤ decode b := by unfold CIoc; rw [pairIff,sltIff,sleIff]
def Lco (a b r v:Int) := {x ∈ Ico a b | x ≡ v [ZMOD r]}
def Rco (a b r v:Int) := {x ∈ Ico (a-v) (b-v) | r ∣ x}.map ⟨(·+v), add_left_injective v⟩
def Loc (a b r v:Int) := {x ∈ Ioc a b | x ≡ v [ZMOD r]}
def Roc (a b r v:Int) := {x ∈ Ioc (a-v) (b-v) | r ∣ x}.map ⟨(·+v), add_left_injective v⟩
theorem cMapIco (a b r v x:Code) : CMap CIco a b r v x ↔ decode x ∈ Rco (decode a) (decode b) (decode r) (decode v) := by
 unfold CMap
 rw [ceIff]; unfold Rco
 simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_Ico,Function.Embedding.coeFn_mk]
 constructor
 · rintro ⟨y,h⟩; rw [pairIff, pairIff, icoIff, sdvdIff, eqv_iff, ssubD,ssubD,rawAdd_correct] at h
   exact ⟨decode y,⟨h.1,h.2.1⟩,h.2.2.symm⟩
 · rintro ⟨y,⟨h,d⟩,e⟩; refine ⟨encode y,?_⟩; rw [pairIff,pairIff,icoIff,sdvdIff,eqv_iff,ssubD,ssubD,rawAdd_correct,decode_encode]; exact ⟨h,d,e.symm⟩
theorem cMapIoc (a b r v x:Code) : CMap CIoc a b r v x ↔ decode x ∈ Roc (decode a) (decode b) (decode r) (decode v) := by
 unfold CMap
 rw [ceIff]; unfold Roc
 simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_Ioc,Function.Embedding.coeFn_mk]
 constructor
 · rintro ⟨y,h⟩; rw [pairIff, pairIff, iocIff, sdvdIff, eqv_iff, ssubD,ssubD,rawAdd_correct] at h
   exact ⟨decode y,⟨h.1,h.2.1⟩,h.2.2.symm⟩
 · rintro ⟨y,⟨h,d⟩,e⟩; refine ⟨encode y,?_⟩; rw [pairIff,pairIff,iocIff,sdvdIff,eqv_iff,ssubD,ssubD,rawAdd_correct,decode_encode]; exact ⟨h,d,e.symm⟩
theorem cLeftIco (a b r v x:Code) : nPair (CIco a b x) (negCongr r x v) ↔ decode x ∈ Lco (decode a) (decode b) (decode r) (decode v) := by rw [pairIff,icoIff,sModIff]; simp only [Lco,Finset.mem_filter,Finset.mem_Ico]
theorem cLeftIoc (a b r v x:Code) : nPair (CIoc a b x) (negCongr r x v) ↔ decode x ∈ Loc (decode a) (decode b) (decode r) (decode v) := by rw [pairIff,iocIff,sModIff]; simp only [Loc,Finset.mem_filter,Finset.mem_Ioc]
end Peanlib.SignedIntervalCloud

namespace Peanlib.SignedIntervalCloud
open Peanlib.Compare Peanlib.SignedEncoding Peanlib.SignedCongr
open Finset
abbrev Nco (a b x:Nat) := nPair (nle a x) (nle x.succ b)
abbrev Noc (a b x:Nat) := nPair (nle a.succ x) (nle x b)
abbrev NMod (r x v:Nat) := NEx (fun u=>NEx (fun w=>x+r*u=v+r*w))
abbrev NMap (I:Nat→Nat→Nat→Prop) (a b r v:Nat) (x:Code) :=
 NEx (fun k=>nPair (I a b k) (nPair (NMod r k v) (Eqv x (natCode k))))
def LNco (a b r v:Nat):Finset Int := {x ∈ Ico a b | x ≡ v [MOD r]}.map Nat.castEmbedding
def Lnoc (a b r v:Nat):Finset Int := {x ∈ Ioc a b | x ≡ v [MOD r]}.map Nat.castEmbedding
theorem ncoIff (a b x:Nat) : Nco a b x ↔ a≤x ∧ x<b := (pairIff _ _).trans (and_congr (negLeIff a x) (negLeIff x.succ b))
theorem nocIff (a b x:Nat) : Noc a b x ↔ a<x ∧ x≤b := (pairIff _ _).trans (and_congr (negLeIff a.succ x) (negLeIff x b))
theorem nmodIff2 (r x v:Nat) : NMod r x v ↔ Nat.ModEq r x v := nModEqIff _ _ _
theorem nMapCo (a b r v:Nat) (x:Code) : NMap Nco a b r v x ↔ decode x ∈ LNco a b r v := by
 unfold NMap LNco
 rw [nexIff]
 simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_Ico,Nat.castEmbedding_apply]
 constructor
 · rintro ⟨k,h⟩; rw [pairIff,pairIff,ncoIff,nmodIff2,eqv_iff,natCode_correct] at h
   exact ⟨k,⟨h.1,h.2.1⟩,h.2.2.symm⟩
 · rintro ⟨k,⟨h,d⟩,e⟩; refine ⟨k,?_⟩; rw [pairIff,pairIff,ncoIff,nmodIff2,eqv_iff,natCode_correct]; exact ⟨h,d,e.symm⟩
theorem nMapOc (a b r v:Nat) (x:Code) : NMap Noc a b r v x ↔ decode x ∈ Lnoc a b r v := by
 unfold NMap Lnoc
 rw [nexIff]
 simp only [Finset.mem_map,Finset.mem_filter,Finset.mem_Ioc,Nat.castEmbedding_apply]
 constructor
 · rintro ⟨k,h⟩; rw [pairIff,pairIff,nocIff,nmodIff2,eqv_iff,natCode_correct] at h
   exact ⟨k,⟨h.1,h.2.1⟩,h.2.2.symm⟩
 · rintro ⟨k,⟨h,d⟩,e⟩; refine ⟨k,?_⟩; rw [pairIff,pairIff,nocIff,nmodIff2,eqv_iff,natCode_correct]; exact ⟨h,d,e.symm⟩
end Peanlib.SignedIntervalCloud
