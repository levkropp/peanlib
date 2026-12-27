import GroupedPort
import Mathlib.Order.Fin.Tuple
namespace Peanlib.CloudFinVectorOrder
open Peanlib.CloudFinSuccPartition Peanlib.CloudFinSuccOrder
universe u
set_option linter.unusedVariables false

-- Provenance: choice-free dependent Fin.cons normalization in the public
-- FinTupleCons support. Keeping its exact brecOn/cases shape is essential
-- for whole native Fin.cons and Matrix.vecCons kernel conversion.
def zeroAt (n:Nat) : Fin (n+1) := ⟨0,Nat.succ_pos n⟩
abbrev NatMot {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := (hi:i<n+1)→C ⟨i,hi⟩
abbrev NatBelow {n:Nat} (C:Fin (n+1)→Sort u) (i:Nat) := Nat.below (motive:=NatMot C) i
def goBody {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (f:NatBelow C i) (hi:i<n+1) : C ⟨i,hi⟩ :=
  Nat.casesOn (motive:=fun i=>(hi:i<n+1)→NatBelow C i→C ⟨i,hi⟩) i
    (fun h _=>Eq.mpr (congrArg C (Fin.eq_of_val_eq (show (⟨0,h⟩:Fin (n+1)).val=(zeroAt n).val from rfl))) zero)
    (fun j h below=>step ⟨j,Nat.lt_of_succ_lt_succ h⟩ (below.1 (Nat.lt_trans (Nat.lt_succ_self j) h))) hi f
def goCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Nat) (hi:i<n+1) : C ⟨i,hi⟩ := Nat.brecOn (motive:=NatMot C) i (goBody zero step) hi
def inductionCF {n:Nat} {C:Fin (n+1)→Sort u} (zero:C (zeroAt n)) (step:∀ i:Fin n,C i.castSucc→C i.succ)
    (i:Fin (n+1)) : C i := Fin.casesOn (motive:=C) i (fun v hv=>goCF zero step v hv)
def depConsCF {n:Nat} {α:Fin (n+1)→Sort u} (x:α (zeroAt n)) (p:∀ i:Fin n,α i.succ) (i:Fin (n+1)) : α i :=
  inductionCF x (fun j _=>p j) i
def consCF {n:Nat} {α:Type u} (a : α) (f : Fin n → α) : Fin (n+1) → α :=
  depConsCF (α:=fun _=>α) a f

theorem consZero {n:Nat} {α:Type u} (a:α) (f:Fin n→α) : consCF a f (zeroAt n) = a := rfl
theorem consSucc {n:Nat} {α:Type u} (a:α) (f:Fin n→α) (i:Fin n) : consCF a f i.succ = f i := rfl

-- The closed PA predecessor law used in the prior public checked receipt
-- supplies this genuine partition and strict order cancellation.
theorem splitFin {n : Nat} (i : Fin (n+1)) : i=zeroAt n ∨ ∃ j:Fin n,i=j.succ := by
  cases partition i with
  | inl h => exact Or.inl (h.trans (Fin.eq_of_val_eq (Nat.zero_mod _)))
  | inr h => exact Or.inr h

abbrev RAll {α:Type u} {n:Nat} (r:α→α→Prop) (f:Fin n→α) :=
  ∀ ⦃i j : Fin n⦄, i.val<j.val → r (f i) (f j)
abbrev WAll {α:Type u} {n:Nat} (r:α→α→Prop) (f:Fin n→α) :=
  ∀ ⦃i j : Fin n⦄, i.val≤j.val → r (f i) (f j)

theorem relCons {α:Type u} {n:Nat} (r:α→α→Prop) {a:α} {f:Fin n→α} :
    RAll r (consCF a f) ↔ (∀ i,r a (f i)) ∧ RAll r f := by
  constructor
  · intro h
    constructor
    · intro i
      have e := h (i:=zeroAt n) (j:=i.succ) (Nat.succ_pos _)
      exact e
    · intro i j hij
      exact h (i:=i.succ) (j:=j.succ) (Nat.succ_lt_succ hij)
  · intro h i j hij
    cases splitFin i with
    | inl ei =>
      cases splitFin j with
      | inl ej =>
        subst i; subst j
        exact False.elim (Nat.not_lt_zero _ hij)
      | inr e =>
        obtain ⟨k,ek⟩ := e
        subst i; subst j
        exact h.1 k
    | inr e =>
      obtain ⟨k,ek⟩ := e
      cases splitFin j with
      | inl ej =>
        subst i; subst j
        exact False.elim (Nat.not_lt_zero _ hij)
      | inr e' =>
        obtain ⟨l,el⟩ := e'
        subst i; subst j
        exact h.2 (predBound hij)

theorem relVec {α:Type u} {n:Nat} (r:α→α→Prop)
    (trans : ∀ x y z,r x y → r y z → r x z) {f:Fin (n+1)→α} {a:α} :
    RAll r (consCF a f) ↔ r a (f (zeroAt n)) ∧ RAll r f := by
  constructor
  · intro h
    have c := (relCons r).mp h
    exact ⟨c.1 _,c.2⟩
  · intro h
    apply (relCons r).mpr
    refine ⟨?_,h.2⟩
    intro i
    cases splitFin i with
    | inl e => exact e.symm ▸ h.1
    | inr e =>
      obtain ⟨j,ej⟩ := e
      subst i
      exact trans _ _ _ h.1 (h.2 (i:=zeroAt n) (j:=j.succ) (Nat.succ_pos _))

theorem weakStrict {α:Type u} {n:Nat} (r:α→α→Prop)
    (refl : ∀ x,r x x) (f:Fin n→α) : WAll r f ↔ RAll r f := by
  constructor
  · intro h i j e; exact h (Nat.le_of_lt e)
  · intro h i j e
    cases Nat.eq_or_lt_of_le e with
    | inl he =>
      have eq : i=j := Fin.eq_of_val_eq he
      cases eq
      exact refl _
    | inr hlt => exact h hlt

theorem weakVec {α:Type u} {n:Nat} (r:α→α→Prop)
    (refl : ∀ x,r x x) (trans : ∀ x y z,r x y → r y z → r x z)
    {f:Fin (n+1)→α} {a:α} :
    WAll r (consCF a f) ↔ r a (f (zeroAt n)) ∧ WAll r f := by
  constructor
  · intro h
    have c := (relVec r trans).mp ((weakStrict r refl _).mp h)
    exact ⟨c.1,(weakStrict r refl _).mpr c.2⟩
  · intro h
    apply (weakStrict r refl _).mpr
    exact (relVec r trans).mpr ⟨h.1,(weakStrict r refl _).mp h.2⟩

theorem liftFunVecCons : ∀ {α:Type u} {n:Nat} (r:α→α→Prop) [IsTrans α r]
    {f:Fin (n+1)→α} {a:α}, RAll r (consCF a f) ↔ r a (f (zeroAt n)) ∧ RAll r f := by
  intro α n r inst f a
  exact relVec r (fun x y z => IsTrans.trans x y z)
theorem liftFunCons : ∀ {α:Type u} {n:Nat} (r:α→α→Prop) [IsTrans α r]
    {f:Fin n→α} {a:α}, RAll r (consCF a f) ↔ (∀ j,r a (f j)) ∧ RAll r f := by
  intro α n r inst f a
  exact relCons r

theorem strictMonoCons : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin n→α} {a:α},
    RAll (· < ·) (consCF a f) ↔ (∀ j,a < f j) ∧ RAll (· < ·) f := by
  intro α inst n f a
  exact relCons (· < ·)

theorem strictMonoVecCons : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    RAll (· < ·) (consCF a f) ↔ a < f (zeroAt n) ∧ RAll (· < ·) f := by
  intro α inst n f a
  exact relVec (· < ·) (fun _ _ _ => lt_trans)

theorem strictAntiVecCons : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    RAll (fun x y => y < x) (consCF a f) ↔ f (zeroAt n) < a ∧ RAll (fun x y => y < x) f := by
  intro α inst n f a
  exact relVec (fun x y => y < x) (fun _ _ _ h1 h2 => lt_trans h2 h1)

theorem monoVecCons : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    WAll (· ≤ ·) (consCF a f) ↔ a ≤ f (zeroAt n) ∧ WAll (· ≤ ·) f := by
  intro α inst n f a
  exact weakVec (· ≤ ·) (fun _ => le_rfl) (fun _ _ _ => le_trans)

theorem antiVecCons : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    WAll (fun x y => y ≤ x) (consCF a f) ↔ f (zeroAt n) ≤ a ∧ WAll (fun x y => y ≤ x) f := by
  intro α inst n f a
  exact weakVec (fun x y => y ≤ x) (fun _ => le_rfl) (fun _ _ _ h1 h2 => le_trans h2 h1)

theorem strictMonoVecConsOf : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    RAll (· < ·) f → a < f (zeroAt n) → RAll (· < ·) (consCF a f) := by
  intro α inst n f a hf ha
  exact strictMonoVecCons.mpr ⟨ha,hf⟩
theorem strictAntiVecConsOf : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    RAll (fun x y => y < x) f → f (zeroAt n) < a → RAll (fun x y => y < x) (consCF a f) := by
  intro α inst n f a hf ha
  exact strictAntiVecCons.mpr ⟨ha,hf⟩
theorem monoVecConsOf : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    WAll (· ≤ ·) f → a ≤ f (zeroAt n) → WAll (· ≤ ·) (consCF a f) := by
  intro α inst n f a hf ha
  exact monoVecCons.mpr ⟨ha,hf⟩
theorem antiVecConsOf : ∀ {α:Type u} [Preorder α] {n:Nat} {f:Fin (n+1)→α} {a:α},
    WAll (fun x y => y ≤ x) f → f (zeroAt n) ≤ a → WAll (fun x y => y ≤ x) (consCF a f) := by
  intro α inst n f a hf ha
  exact antiVecCons.mpr ⟨ha,hf⟩
end Peanlib.CloudFinVectorOrder
#print axioms Peanlib.CloudFinVectorOrder.liftFunVecCons
#print axioms Peanlib.CloudFinVectorOrder.liftFunCons
#print axioms Peanlib.CloudFinVectorOrder.strictMonoCons
#print axioms Peanlib.CloudFinVectorOrder.strictMonoVecCons
#print axioms Peanlib.CloudFinVectorOrder.strictAntiVecCons
#print axioms Peanlib.CloudFinVectorOrder.monoVecCons
#print axioms Peanlib.CloudFinVectorOrder.antiVecCons
#print axioms Peanlib.CloudFinVectorOrder.strictMonoVecConsOf
#print axioms Peanlib.CloudFinVectorOrder.strictAntiVecConsOf
#print axioms Peanlib.CloudFinVectorOrder.monoVecConsOf
#print axioms Peanlib.CloudFinVectorOrder.antiVecConsOf
