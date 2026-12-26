import FinBasicExact
namespace Peanlib.FinBasicRelations
open Peanlib.FinBasicExact

theorem strongInd (c:Cert) {n:Nat} {P:Fin n→Prop} (step:∀ j:Fin n,(∀ k:Fin n,k<j→P k)→P j) (i:Fin n) : P i := by
  have go : ∀ bound:Nat,∀ j:Fin n,j.val<bound→P j := by
    intro bound
    induction bound with
    | zero => intro j hj;exact False.elim (Nat.not_lt_zero _ hj)
    | succ k ih =>
      intro j hj
      by_cases h:j.val<k
      · exact ih j h
      · have ge:=notLt c j.val k h
        have eq : j.val=k := Nat.le_antisymm (Nat.le_of_lt_succ hj) ge
        exact step j (fun l hl=>ih l (eq ▸ hl))
  exact go n i i.isLt

theorem adjStep (c:Cert) {n:Nat} {α:Type u} (r:α→α→Prop) (f:Fin (n+1)→α)
    (h:∀ i:Fin n,r (f i.castSucc) (f i.succ)) {i j:Fin (n+1)} (he:i.val.succ=j.val) : r (f i) (f j) := by
  have hb:i.val.succ<n.succ:=he.symm ▸ j.isLt
  let k:Fin n:=⟨i.val,predBound c hb⟩
  have e₁:k.castSucc=i:=Fin.eq_of_val_eq rfl
  have e₂:k.succ=j:=Fin.eq_of_val_eq he
  exact e₁ ▸ e₂ ▸ h k

theorem relationGap (c:Cert) {n:Nat} {α:Type u} (r:α→α→Prop) [IsTrans α r]
    (f:Fin (n+1)→α) (h:∀ i:Fin n,r (f i.castSucc) (f i.succ)) (d:Nat) :
    ∀ (i j:Fin (n+1)),i.val+d.succ=j.val → r (f i) (f j) := by
  induction d with
  | zero => intro i j he;exact adjStep c r f h he
  | succ d ih =>
    intro i j he
    have e:(i.val+d.succ).succ=j.val:=he
    have hb:i.val+d.succ<n+1:=Nat.lt_trans (Nat.lt_of_succ_le (Nat.le_of_eq e)) j.isLt
    let k:Fin (n+1):=⟨i.val+d.succ,hb⟩
    have p:r (f i) (f k):=ih i k rfl
    have q:r (f k) (f j):=adjStep c r f h e
    exact IsTrans.trans _ _ _ p q

theorem liftSucc (c:Cert) {n:Nat} {α:Type u} (r:α→α→Prop) [IsTrans α r] (f:Fin (n+1)→α) :
    Relator.LiftFun (fun x y:Fin (n+1)=>x<y) r f f ↔ ∀ i:Fin n,r (f i.castSucc) (f i.succ) := by
  constructor
  · intro h i;exact h (Nat.lt_succ_self i.val)
  · intro h i j hij
    obtain ⟨d,e⟩:=Nat.le.dest hij
    exact relationGap c r f h d i j ((Nat.succ_add i.val d).symm.trans e)
end Peanlib.FinBasicRelations
#print axioms Peanlib.FinBasicRelations.strongInd
#print axioms Peanlib.FinBasicRelations.adjStep
#print axioms Peanlib.FinBasicRelations.relationGap
#print axioms Peanlib.FinBasicRelations.liftSucc