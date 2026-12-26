import FinTableSupport
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Card
namespace Peanlib.FinsetCardSemantic
open Peanlib.FinTableBase
open Peanlib.FinTable
universe u
abbrev RawCard := ∀ {α:Type u} {s t:Finset α}, s⊆t→s.card≤t.card
abbrev CodedCard := InjectionLaw
def readCell (a b i:Nat) : Nat := a % modulus b i
theorem readCellCode (a b i:Nat) : Cell a b i (readCell a b i) := by
  have h : 0<modulus b i := Nat.succ_pos _
  exact fun no=>no ((nLtIff _ _).mpr (Nat.mod_lt _ h)) (fun no'=>no' (a/modulus b i) (by
    unfold readCell
    exact (Nat.mod_add_div a (modulus b i)).symm.trans (by rw [Nat.add_comm,Nat.mul_comm])))
def decode {m n a b:Nat} (h:MapsInto a b m n) (i:Fin m) : Fin n :=
  ⟨readCell a b i.val,(nLtIff _ _).mp (h i.val _ ((nLtIff _ _).mpr i.isLt) (readCellCode a b i.val))⟩
theorem decodeInj {m n a b:Nat} (h:MapsInto a b m n) (hi:Inj a b m) : Function.Injective (decode h) := by
  intro i j e
  exact Fin.eq_of_val_eq (hi i.val j.val (readCell a b i.val) ((nLtIff _ _).mpr i.isLt) ((nLtIff _ _).mpr j.isLt)
    (readCellCode a b i.val) (Eq.mpr (congrArg (Cell a b j.val) (show readCell a b i.val=readCell a b j.val from congrArg Fin.val e)) (readCellCode a b j.val)))
theorem rawToCoded (h:RawCard.{u}) : CodedCard := by
  intro n m a b hm hi
  let f : Fin m ↪ ULift.{u} (Fin n) :=
    ⟨fun i=>ULift.up (decode hm i),fun i j e=>decodeInj hm hi (congrArg ULift.down e)⟩
  let s:Finset (ULift.{u} (Fin n)) := Finset.univ.map f
  let t:Finset (ULift.{u} (Fin n)) := Finset.univ
  have hs:s⊆t := fun j hj=>Finset.mem_univ j
  have cle:=h hs
  have es:s.card=m := by simp [s]
  have et:t.card=n := by simp [t]
  exact (nLeIff _ _).mpr (Eq.mp (congrArg (fun z=>z≤n) es) (Eq.mp (congrArg (fun z=>s.card≤z) et) cle))
theorem codedToRaw (append:AppendLaw) (h:CodedCard) : RawCard.{u} := by
  intro α s t hst
  let es : s ≃ Fin s.card := Fintype.equivFinOfCardEq (Fintype.card_coe s)
  let et : t ≃ Fin t.card := Fintype.equivFinOfCardEq (Fintype.card_coe t)
  let f : Fin s.card → Fin t.card := fun i=>et ⟨(es.symm i).val,hst (es.symm i).prop⟩
  have hf : Function.Injective f := by
    intro i j e
    apply es.symm.injective
    exact Subtype.ext (congrArg (fun j:t=>j.val) (et.injective e))
  apply Decidable.byContradiction
  intro no
  apply tableExists append (extend f) s.card
  intro a ha; apply ha; intro b tab
  exact no ((nLeIff _ _).mp (h t.card s.card a b (mapCode f tab) (injCode f tab hf)))
theorem semanticEquivalence (append:AppendLaw) : RawCard.{u} ↔ CodedCard :=
  ⟨rawToCoded,codedToRaw append⟩
end Peanlib.FinsetCardSemantic
#print axioms Peanlib.FinsetCardSemantic.rawToCoded
#print axioms Peanlib.FinsetCardSemantic.codedToRaw
#print axioms Peanlib.FinsetCardSemantic.semanticEquivalence

