namespace Peanlib.FinEmbeddingExact
open Peanlib.FinTableBase Peanlib.FinTupleIndex Peanlib.FinTupleInsert
open Peanlib.FinTupleCons Peanlib.FinTupleInjective Peanlib.FinTupleSnocInjective
universe u
abbrev C := Peanlib.FinTupleIndex.Cert
def succCode (c:C) {n:Nat} (i:Fin n) : Fin (n+1) :=
  ⟨i.val+1, (Nat.add_comm 1 n) ▸ ((Nat.add_comm 1 i.val) ▸ ((nLtIff _ _).mp (rightBound c 1 n i.val ((nLtIff _ _).mpr i.isLt))))⟩
def tailEmbCF (c:C) {A:Type u} {n:Nat} (x:Fin (n+1)↪A) : Fin n↪A :=
  ⟨fun i=>x (succCode c i),fun _ _ h=>Fin.eq_of_val_eq (Nat.succ.inj (congrArg Fin.val (x.injective h)))⟩
def consEmbCF (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) : Fin (n+1)↪A :=
  ⟨Peanlib.FinTupleCons.consCF a x,(consInjectiveIff c a x).mpr ⟨h,x.injective⟩⟩
def snocEmbCF (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) : Fin (n+1)↪A :=
  ⟨Fin.snoc (α:=fun _=>A) x a,snocInjective c a x x.injective h⟩
abbrev DisjointCF {A:Type u} {m n:Nat} (x:Fin m↪A) (y:Fin n↪A) : Prop :=
  ∀ ⦃s:A→Prop⦄, (∀ a,s a→∃ i,x i=a)→(∀ a,s a→∃ j,y j=a)→∀ a,s a→False
theorem disjointFiniteCF {A:Type u} {m n:Nat} (x:Fin m↪A) (y:Fin n↪A) :
    DisjointCF x y ↔ (∀ i j,x i≠y j) := by
  constructor
  · intro h i j e
    exact h (s:=fun a=>a=x i)
      (fun a ha=>⟨i,ha.symm⟩)
      (fun a ha=>⟨j,e.symm.trans ha.symm⟩) (x i) rfl
  · intro h s hx hy a ha
    obtain ⟨i,e⟩:=hx a ha
    obtain ⟨j,g⟩:=hy a ha
    exact h i j (e.trans g.symm)
def appendEmbCF (c:C) {A:Type u} {m n:Nat} {x:Fin m↪A} {y:Fin n↪A} (h:DisjointCF x y) : Fin (m+n)↪A :=
  ⟨appendCF x y,(appendInjective c x y).mpr ⟨x.injective,y.injective,(disjointFiniteCF x y).mp h⟩⟩
theorem coeTailPA (c:C) {A:Type u} {n:Nat} (x:Fin (n+1)↪A) : (tailEmbCF c x).toFun=(fun i=>x i.succ) :=
  Eq.refl (tailEmbCF c x).toFun
theorem coeConsPA (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) :
    (consEmbCF c x h).toFun=Peanlib.FinTupleCons.consCF a x :=
  Eq.refl (consEmbCF c x h).toFun
theorem tailConsPA (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) :
    tailEmbCF c (consEmbCF c x h)=x :=
  Eq.refl (tailEmbCF c (consEmbCF c x h))
theorem coeSnocPA (c:C) {A:Type u} {n:Nat} (x:Fin n↪A) {a:A} (h:¬∃ i,x i=a) :
    (snocEmbCF c x h).toFun=Fin.snoc (α:=fun _=>A) x a :=
  Eq.refl (snocEmbCF c x h).toFun
theorem coeAppendPA (c:C) {A:Type u} {m n:Nat} {x:Fin m↪A} {y:Fin n↪A} (h:DisjointCF x y) :
    (appendEmbCF c h).toFun=appendCF x y :=
  Eq.refl (appendEmbCF c h).toFun

def finZero : Fin 2 := ⟨0,Nat.succ_pos 1⟩
def finOne : Fin 2 := ⟨1,Nat.lt_succ_self 1⟩
theorem zeroNeOnePA (c:C) : finZero≠finOne := fun e=>ltNotEq c 0 1 ((nLtIff _ _).mpr (Nat.succ_pos 0)) (congrArg Fin.val e)
theorem finTwoCasesPA (c:C) (i:Fin 2) : i=finZero∨i=finOne := by
  by_cases h:i.val=0
  · exact Or.inl (Fin.eq_of_val_eq h)
  · have hi:1≤i.val:=Nat.pos_of_ne_zero h
    exact Or.inr (Fin.eq_of_val_eq (lastIndex c 1 i.val ((nLeIff _ _).mpr hi) ((nLtIff _ _).mpr i.isLt)))
def twoEmbCF (c:C) {A:Type u} {a b:A} (h:a≠b) : Fin 2↪A := by
  refine ⟨fun i=>if i=finZero then a else b,?_⟩
  intro i j e
  cases finTwoCasesPA c i with
  | inl hi=>cases finTwoCasesPA c j with
    | inl hj=>exact hi.trans hj.symm
    | inr hj=>
      cases hi
      cases hj
      exact False.elim (h ((if_pos rfl).symm.trans (e.trans (if_neg (fun e=>zeroNeOnePA c e.symm)))))
  | inr hi=>cases finTwoCasesPA c j with
    | inr hj=>exact hi.trans hj.symm
    | inl hj=>
      cases hi
      cases hj
      exact False.elim (h ((if_pos rfl).symm.trans (e.symm.trans (if_neg (fun e=>zeroNeOnePA c e.symm)))))
theorem twoZeroPA (c:C) {A:Type u} {a b:A} (h:a≠b) : twoEmbCF c h finZero=a := by
  change (if finZero=finZero then a else b)=a
  exact if_pos rfl
theorem twoOnePA (c:C) {A:Type u} {a b:A} (h:a≠b) : twoEmbCF c h finOne=b := by
  change (if finOne=finZero then a else b)=b
  exact if_neg (fun e=>zeroNeOnePA c e.symm)
end Peanlib.FinEmbeddingExact
