import FinTupleCons
import FinTupleIndex
namespace Peanlib.FinTupleEtaExact
open Peanlib.FinTableBase Peanlib.FinTupleIndex Peanlib.FinTupleCons

theorem tupleZeroLe (c:Cert) {α:Fin 0→Type u} [∀ i,Preorder (α i)] (f g:∀ i,α i) : f≤g := by
  intro i
  have h : NLe 0 i.val := (nLeIff _ _).mpr (Nat.zero_le _)
  exact False.elim (leNotLt c 0 i.val h ((nLtIff _ _).mpr i.isLt))

theorem tailConsDefEq {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (f:∀ i:Fin n,α i.succ) : Fin.tail (consCF x f)=f := rfl

theorem consInjTwo (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} {x y:α (zeroAt n)} {f g:∀ i:Fin n,α i.succ} (h:consCF x f=consCF y g) : x=y∧f=g := by
  constructor
  · exact (consZero c x f).symm.trans ((congrFun h (zeroAt n)).trans (consZero c y g))
  · exact (tailConsDefEq x f).symm.trans ((congrArg Fin.tail h).trans (tailConsDefEq y g))

theorem consInjIff (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} {x y:α (zeroAt n)} {f g:∀ i:Fin n,α i.succ} : consCF x f=consCF y g↔x=y∧f=g := ⟨consInjTwo c,fun h=>congrArg₂ consCF h.1 h.2⟩

theorem consInjRight (c:Cert) {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) : Function.Injective (consCF x) := by intro f g h; exact (consInjTwo c h).2

theorem contractLt (c:Cert) {n:Nat} {α:Sort u} (j:Fin (n+1)) (op:α→α→α) (g:Fin (n+1)→α) (k:Fin n) (h:k.val<j.val) : Fin.contractNth j op g k=g k.castSucc := by
  have h' : k.val<j.val:=Decidable.byContradiction (fun nh=>leNotLt c j.val k.val (notLt c k.val j.val (fun e=>nh ((nLtIff _ _).mp e))) ((nLtIff _ _).mpr h))
  unfold Fin.contractNth;rw [if_pos h']

#print axioms tupleZeroLe
#print axioms tailConsDefEq
#print axioms consInjTwo
#print axioms consInjIff
#print axioms consInjRight
#print axioms contractLt
end Peanlib.FinTupleEtaExact
