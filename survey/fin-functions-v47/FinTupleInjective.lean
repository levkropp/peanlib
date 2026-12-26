import FinTuplePartitions
namespace Peanlib.FinTupleInjective
open Peanlib.FinTableBase
open Peanlib.FinTupleIndex
open Peanlib.FinTupleInsert
open Peanlib.FinTuplePartitions
open Peanlib.FinTupleCons
theorem castInjective {m n:Nat} (i j:Fin m) (h:Fin.castAdd n i=Fin.castAdd n j) : i=j :=
  Fin.eq_of_val_eq (congrArg (fun a:Fin (m+n)=>a.val) h)
theorem natAddInjective (c:Cert) {m n:Nat} (i j:Fin n) (h:Fin.natAdd m i=Fin.natAdd m j) : i=j :=
  let e : m+i.val=m+j.val := congrArg (fun a:Fin (m+n)=>a.val) h
  have ei := offset c m i.val (m+i.val-m) (subCode m (m+i.val))
  have ej := offset c m j.val (m+j.val-m) (subCode m (m+j.val))
  Fin.eq_of_val_eq (ei.symm.trans ((congrArg (fun z=>z-m) e).trans ej))
theorem castNeNatAdd (c:Cert) {m n:Nat} (i:Fin m) (j:Fin n) : Fin.castAdd n i≠Fin.natAdd m j := by
  intro e
  have h : i.val=m+j.val := congrArg (fun a:Fin (m+n)=>a.val) e
  exact leNotLt c m (m+j.val) (rightLow c m j.val) ((nLtIff _ _).mpr (Eq.mp (congrArg (fun z=>z<m) h) i.isLt))
theorem appendInjective (c:Cert) {m n:Nat} {α:Sort u} (f:Fin m→α) (g:Fin n→α) :
    Function.Injective (appendCF f g) ↔ Function.Injective f ∧ Function.Injective g ∧ ∀ i j,f i≠g j := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro i j e
      exact castInjective i j (h ((appendLeft c f g i).trans (e.trans (appendLeft c f g j).symm)))
    · intro i j e
      exact natAddInjective c i j (h ((appendRight c f g i).trans (e.trans (appendRight c f g j).symm)))
    · intro i j e
      exact castNeNatAdd c i j (h ((appendLeft c f g i).trans (e.trans (appendRight c f g j).symm)))
  · intro h i j e
    cases addPartition c i with
    | inl hi =>
      obtain ⟨a,ha⟩:=hi
      cases addPartition c j with
      | inl hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.castAdd n a)=appendCF f g (Fin.castAdd n b) := ha.symm ▸ hb.symm ▸ e
        have hab := h.1 ((appendLeft c f g a).symm.trans (eq.trans (appendLeft c f g b)))
        exact ha.symm.trans ((congrArg (Fin.castAdd n) hab).trans hb)
      | inr hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.castAdd n a)=appendCF f g (Fin.natAdd m b) := ha.symm ▸ hb.symm ▸ e
        exact False.elim (h.2.2 a b ((appendLeft c f g a).symm.trans (eq.trans (appendRight c f g b))))
    | inr hi =>
      obtain ⟨a,ha⟩:=hi
      cases addPartition c j with
      | inl hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.natAdd m a)=appendCF f g (Fin.castAdd n b) := ha.symm ▸ hb.symm ▸ e
        exact False.elim (h.2.2 b a ((appendLeft c f g b).symm.trans (eq.symm.trans (appendRight c f g a))))
      | inr hj =>
        obtain ⟨b,hb⟩:=hj
        have eq : appendCF f g (Fin.natAdd m a)=appendCF f g (Fin.natAdd m b) := ha.symm ▸ hb.symm ▸ e
        have hab := h.2.1 ((appendRight c f g a).symm.trans (eq.trans (appendRight c f g b)))
        exact ha.symm.trans ((congrArg (Fin.natAdd m) hab).trans hb)
theorem zeroPartition (_c:Cert) {n:Nat} (i:Fin (n+1)) : i=zeroAt n ∨ ∃ j:Fin n,i=j.succ := by
  by_cases h:i.val=0
  · exact Or.inl (Fin.eq_of_val_eq h)
  · have hp := Nat.pos_of_ne_zero h
    let j:Fin n := ⟨i.val-1,predBoundNat hp i.isLt⟩
    exact Or.inr ⟨j,Fin.eq_of_val_eq (predSplit hp).symm⟩
theorem zeroNeSucc (c:Cert) {n:Nat} (i:Fin n) : zeroAt n≠i.succ := by
  intro h
  exact ltNotEq c 0 (i.val+1) ((nLtIff _ _).mpr (Nat.succ_pos _)) (congrArg Fin.val h)
theorem consInjective (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n→α)
    (h0:¬∃ i,x i=x0) (hx:Function.Injective x) : Function.Injective (@consCF n (fun _=>α) x0 x) := by
  intro i j e
  cases zeroPartition c i with
  | inl a =>
    cases zeroPartition c j with
    | inl b => exact a.trans b.symm
    | inr h =>
      obtain ⟨k,hk⟩:=h
      have eq : @consCF n (fun _=>α) x0 x (zeroAt n)=@consCF n (fun _=>α) x0 x k.succ := a ▸ hk ▸ e
      exact False.elim (h0 ⟨k,(@consSucc c n (fun _=>α) x0 x k).symm.trans (eq.symm.trans (@consZero c n (fun _=>α) x0 x))⟩)
  | inr h =>
    obtain ⟨k,hk⟩:=h
    cases zeroPartition c j with
    | inl b =>
      have eq : @consCF n (fun _=>α) x0 x k.succ=@consCF n (fun _=>α) x0 x (zeroAt n) := hk ▸ b ▸ e
      exact False.elim (h0 ⟨k,(@consSucc c n (fun _=>α) x0 x k).symm.trans (eq.trans (@consZero c n (fun _=>α) x0 x))⟩)
    | inr h' =>
      obtain ⟨l,hl⟩:=h'
      have eq : @consCF n (fun _=>α) x0 x k.succ=@consCF n (fun _=>α) x0 x l.succ := hk ▸ hl ▸ e
      have hkl := hx ((@consSucc c n (fun _=>α) x0 x k).symm.trans (eq.trans (@consSucc c n (fun _=>α) x0 x l)))
      exact hk.trans ((congrArg Fin.succ hkl).trans hl.symm)
theorem consInjectiveIff (c:Cert) {n:Nat} {α:Sort u} (x0:α) (x:Fin n→α) :
    Function.Injective (@consCF n (fun _=>α) x0 x) ↔ (¬∃ i,x i=x0) ∧ Function.Injective x := by
  constructor
  · intro h
    constructor
    · intro hh
      obtain ⟨i,hi⟩:=hh
      exact zeroNeSucc c i (h ((@consZero c n (fun _=>α) x0 x).trans (hi.symm.trans (@consSucc c n (fun _=>α) x0 x i).symm)))
    · intro i j e
      have h' := h ((@consSucc c n (fun _=>α) x0 x i).trans (e.trans (@consSucc c n (fun _=>α) x0 x j).symm))
      exact Fin.eq_of_val_eq (Nat.succ.inj (congrArg (fun k:Fin (n+1)=>k.val) h'))
  · intro h; exact consInjective c x0 x h.1 h.2
end Peanlib.FinTupleInjective
#print axioms Peanlib.FinTupleInjective.castInjective
#print axioms Peanlib.FinTupleInjective.natAddInjective
#print axioms Peanlib.FinTupleInjective.castNeNatAdd
#print axioms Peanlib.FinTupleInjective.appendInjective



#print axioms Peanlib.FinTupleInjective.zeroPartition
#print axioms Peanlib.FinTupleInjective.zeroNeSucc
#print axioms Peanlib.FinTupleInjective.consInjective
#print axioms Peanlib.FinTupleInjective.consInjectiveIff


