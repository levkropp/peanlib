import Native
namespace Peanlib.PNatFactorsExact
open Peanlib.ScopeListSum Peanlib.Compare Peanlib.PNatFactorsView Peanlib.PNatFactorsGraph
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
def valueList (l:List PNat) : List Nat := l.map Subtype.val

theorem natValues : ∀ l:List Nat, ∀ h:∀ p:Nat,p∈l → factorPrime p, valueList (natConverted l h)=l
  | [],_ => rfl
  | a::l,h => congrArg (List.cons a) (natValues l (fun p hp=>h p (.tail a hp)))

theorem pnatValues : ∀ l:List PNat, ∀ h:∀ p:PNat,p∈l → factorPrime p.val, valueList (pnatConverted l h)=valueList l
  | [],_ => rfl
  | a::l,h => congrArg (List.cons a.val) (pnatValues l (fun p hp=>h p (.tail a hp)))

theorem pProdValue : ∀ l:List PNat, (pProd l).val=nProd (valueList l)
  | [] => rfl
  | a::l => congrArg (Nat.mul a.val) (pProdValue l)

theorem memSplit {α:Type u} {x a:α} {l:List α} (h:x∈a::l) : x=a ∨ x∈l := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h

theorem memValue {p:PNat} {l:List PNat} : p∈l ↔ p.val∈valueList l := by
  constructor
  · intro h; induction h with
    | head _ => exact .head _
    | tail a _ ih => exact .tail a.val ih
  · induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      intro h
      change p.val∈a.val::valueList l at h
      cases memSplit h with
      | inl e =>
        have eq : p=a := Subtype.eq e
        exact Eq.mpr (congrArg (fun x:PNat=>x∈a::l) eq) (.head l)
      | inr h => exact .tail a (ih h)

theorem natProd (l:List Nat) (h:∀ p:Nat,p∈l → factorPrime p) : (pProd (natConverted l h)).val=nProd l := by
  rw [pProdValue]
  have e:=natValues l h
  apply Stable.take; intro deny; apply Peanlib.PNatFactorsNative.laws
  intro app rest; apply rest; intro prodLaw _memLaw
  exact deny (productEqual app prodLaw (valueList (natConverted l h)) l (congrArg List.length e) (fun i _=>congrArg (fun l=>readNat l i) e))

theorem pnatProd (l:List PNat) (h:∀ p:PNat,p∈l → factorPrime p.val) : pProd (pnatConverted l h)=pProd l := by
  apply Subtype.eq
  change (pProd (pnatConverted l h)).val=(pProd l).val
  rw [pProdValue,pProdValue]
  have e:=pnatValues l h
  apply Stable.take; intro deny; apply Peanlib.PNatFactorsNative.laws
  intro app rest; apply rest; intro prodLaw _memLaw
  exact deny (productEqual app prodLaw (valueList (pnatConverted l h)) (valueList l) (congrArg List.length e) (fun i _=>congrArg (fun l=>readNat l i) e))

theorem natMem {p:PNat} {l:List Nat} (h:∀ p:Nat,p∈l → factorPrime p) : p∈natConverted l h ↔ p.val∈l := by
  refine memValue.trans ?_
  have e := natValues l h
  apply Stable.take; intro deny; apply Peanlib.PNatFactorsNative.laws
  intro app rest; apply rest; intro _prodLaw memLaw
  exact deny (membershipEqual app memLaw (valueList (natConverted l h)) l (congrArg List.length e) (fun i _=>congrArg (fun l=>readNat l i) e) p.val)
end Peanlib.PNatFactorsExact
#print axioms Peanlib.PNatFactorsExact.natProd
#print axioms Peanlib.PNatFactorsExact.pnatProd
#print axioms Peanlib.PNatFactorsExact.natMem
