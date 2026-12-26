import FinTuplePartitions
namespace Peanlib.FinTupleSnocInjective
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleInsert
open Peanlib.FinTuplePartitions
theorem castNeLast (c:Cert) {n:Nat} (i:Fin n) : i.castSucc≠Fin.last n := by
  intro h
  exact ltNotEq c i.val n ((nLtIff _ _).mpr i.isLt) (congrArg Fin.val h)
theorem snocInjective (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n→α)
    (hx:Function.Injective x) (h0:¬∃ i,x i=x0) : Function.Injective (@Fin.snoc n (fun _=>α) x x0) := by
  intro i j e
  cases lastPartition c i with
  | inl a =>
    cases lastPartition c j with
    | inl b => exact a.trans b.symm
    | inr h =>
      obtain ⟨k,hk⟩:=h
      have eq : @Fin.snoc n (fun _=>α) x x0 (Fin.last n)=@Fin.snoc n (fun _=>α) x x0 k.castSucc := a ▸ hk.symm ▸ e
      exact False.elim (h0 ⟨k,(@snocCastSucc c n (fun _=>α) x x0 k).symm.trans (eq.symm.trans (@snocLast c n (fun _=>α) x x0))⟩)
  | inr h =>
    obtain ⟨k,hk⟩:=h
    cases lastPartition c j with
    | inl b =>
      have eq : @Fin.snoc n (fun _=>α) x x0 k.castSucc=@Fin.snoc n (fun _=>α) x x0 (Fin.last n) := hk.symm ▸ b ▸ e
      exact False.elim (h0 ⟨k,(@snocCastSucc c n (fun _=>α) x x0 k).symm.trans (eq.trans (@snocLast c n (fun _=>α) x x0))⟩)
    | inr h' =>
      obtain ⟨l,hl⟩:=h'
      have eq : @Fin.snoc n (fun _=>α) x x0 k.castSucc=@Fin.snoc n (fun _=>α) x x0 l.castSucc := hk.symm ▸ hl.symm ▸ e
      have hkl := hx ((@snocCastSucc c n (fun _=>α) x x0 k).symm.trans (eq.trans (@snocCastSucc c n (fun _=>α) x x0 l)))
      exact hk.symm.trans ((congrArg Fin.castSucc hkl).trans hl)
theorem snocInjectiveIff (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n→α) :
    Function.Injective (@Fin.snoc n (fun _=>α) x x0) ↔ Function.Injective x ∧ (¬∃ i,x i=x0) := by
  constructor
  · intro h
    constructor
    · intro i j e
      have h' := h ((@snocCastSucc c n (fun _=>α) x x0 i).trans (e.trans (@snocCastSucc c n (fun _=>α) x x0 j).symm))
      exact Fin.eq_of_val_eq (congrArg (fun k:Fin (n+1)=>k.val) h')
    · intro hh
      obtain ⟨i,hi⟩:=hh
      exact castNeLast c i (h ((@snocCastSucc c n (fun _=>α) x x0 i).trans (hi.trans (@snocLast c n (fun _=>α) x x0).symm)))
  · intro h; exact snocInjective c x0 x h.1 h.2
end Peanlib.FinTupleSnocInjective
#print axioms Peanlib.FinTupleSnocInjective.castNeLast
#print axioms Peanlib.FinTupleSnocInjective.snocInjective
#print axioms Peanlib.FinTupleSnocInjective.snocInjectiveIff
