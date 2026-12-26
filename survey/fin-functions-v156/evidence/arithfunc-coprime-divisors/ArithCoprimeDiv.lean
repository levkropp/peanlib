import Replay
import PrimeDivisorFold
import Mathlib.Data.Finset.NatDivisors
import Mathlib.NumberTheory.ArithmeticFunction.Defs
namespace Peanlib.ArithCoprimeDiv
open Peanlib.Compare Peanlib.PrimeDivisorFold Peanlib.ScopeListSum
universe u
abbrev CopCF (a b : Nat) := ∀ d, Peanlib.Compare.nDvd d a → Peanlib.Compare.nDvd d b → d=1
abbrev InjLaw := ∀ m n x y z w : Nat, CopCF m n → Peanlib.Compare.nDvd x m → Peanlib.Compare.nDvd y n →
  Peanlib.Compare.nDvd z m → Peanlib.Compare.nDvd w n → x≠0 → x*y=z*w → NPair (x=z) (y=w)

theorem certInj : InjLaw := by
  intro m n x y z w h dx dy dz dw hx eq reject
  exact Replay.exportedNegative (fun law _=>law m n x y z w h dx dy dz dw hx eq reject)

theorem certZeroLeft (n : Nat) (h : Nat.Coprime 0 n) : n=1 := by
  apply Decidable.byContradiction
  intro bad
  exact Replay.exportedNegative (fun _ rest=>rest (fun law _=>bad (law n ((nCoprimeIff _ _).mpr h))))

theorem certZeroRight (n : Nat) (h : Nat.Coprime n 0) : n=1 := by
  apply Decidable.byContradiction
  intro bad
  exact Replay.exportedNegative (fun _ rest=>rest (fun _ laws=>laws (fun law _=>bad (law n ((nCoprimeIff _ _).mpr h)))))

theorem certMulOne (x y : Nat) (h : x*y=1) : x=1 ∧ y=1 := by
  constructor
  · apply Decidable.byContradiction
    intro bad
    exact Replay.exportedNegative (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law x y h (fun ex _=>bad ex))))
  · apply Decidable.byContradiction
    intro bad
    exact Replay.exportedNegative (fun _ rest=>rest (fun _ rest=>rest (fun _ law=>law x y h (fun _ ey=>bad ey))))

def cartCF (m n : Nat) : List (Nat×Nat) := (divList m).flatMap (fun a => (divList n).map (Prod.mk a))

theorem appMem {A : Type u} {x : A} {l r : List A} : x∈l++r ↔ x∈l ∨ x∈r := by
  induction l with
  | nil => exact ⟨fun h=>.inr h,fun h=>h.elim (fun z=>nomatch z) id⟩
  | cons a l ih =>
    constructor
    · intro h
      cases h with
      | head => exact .inl (.head _)
      | tail _ h => exact (ih.mp h).elim (fun z=>.inl (.tail _ z)) Or.inr
    · intro h
      cases h with
      | inr h=>exact .tail _ (ih.mpr (.inr h))
      | inl h=>
        cases h with
        | head=>exact .head _
        | tail _ h=>exact .tail _ (ih.mpr (.inl h))

theorem rowMem {p : Nat×Nat} {a : Nat} {l : List Nat} (h : p∈l.map (Prod.mk a)) : p.1=a ∧ p.2∈l := by
  induction l with
  | nil => nomatch h
  | cons b l ih=>
    cases h with
    | head => exact ⟨rfl,.head _⟩
    | tail _ h => have q:=ih h;exact ⟨q.1,.tail _ q.2⟩

theorem cartMem {p : Nat×Nat} {l r : List Nat} (h : p∈l.flatMap (fun a=>r.map (Prod.mk a))) : p.1∈l ∧ p.2∈r := by
  induction l with
  | nil => nomatch h
  | cons a l ih =>
    change p∈r.map (Prod.mk a) ++ l.flatMap (fun a=>r.map (Prod.mk a)) at h
    cases appMem.mp h with
    | inl hr =>
      have e:=rowMem hr
      exact ⟨e.1 ▸ List.Mem.head l,e.2⟩
    | inr hr => have e:=ih hr;exact ⟨.tail _ e.1,e.2⟩

theorem exactInj {m n : Nat} (hmn : Nat.Coprime m n) :
    ∀ ⦃a : Nat×Nat⦄, a∈cartCF m n → ∀ ⦃b : Nat×Nat⦄, b∈cartCF m n → a.1*a.2=b.1*b.2 → a=b := by
  intro a ha b hb he
  let xa := cartMem ha
  let xb := cartMem hb
  have dx := (divMem m a.1).mp xa.1
  have dy := (divMem n a.2).mp xa.2
  have dz := (divMem m b.1).mp xb.1
  have dw := (divMem n b.2).mp xb.2
  have eq := certInj m n a.1 a.2 b.1 b.2 ((nCoprimeIff _ _).mpr hmn) ((nDvdIff _ _).mpr dx.2.2) ((nDvdIff _ _).mpr dy.2.2)
    ((nDvdIff _ _).mpr dz.2.2) ((nDvdIff _ _).mpr dw.2.2) (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one dx.1)) he
  have e1 : a.1=b.1 := Decidable.byContradiction (fun no=>eq (fun h _=>no h))
  have e2 : a.2=b.2 := Decidable.byContradiction (fun no=>eq (fun _ h=>no h))
  cases a; cases b; cases e1; cases e2; rfl

abbrev MultCF {R : Type u} [MonoidWithZero R] (f : @ZeroHom Nat R ⟨0⟩ inferInstance) : Prop :=
  f.toFun 1 = 1 ∧ ∀ {m n : Nat}, Nat.gcd m n=1 → f.toFun (m*n)=f.toFun m*f.toFun n

theorem exactIffNZ {R : Type u} [MonoidWithZero R] {f : @ZeroHom Nat R ⟨0⟩ inferInstance} :
    MultCF f ↔ f.toFun 1=1 ∧ ∀ {m n : Nat}, m≠0 → n≠0 → Nat.Coprime m n → f.toFun (m*n)=f.toFun m*f.toFun n := by
  constructor
  · intro h
    exact ⟨h.1,fun _ _ hcop=>h.2 hcop⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro m n cop
    by_cases hm : m=0
    · subst m
      have hn := certZeroLeft n cop
      subst n
      rw [Nat.zero_mul,h.1,mul_one]
    by_cases hn : n=0
    · subst n
      have hm' := certZeroRight m cop
      subst m
      rw [Nat.mul_zero,h.1,one_mul]
    exact h.2 hm hn cop

def oneCF {R : Type u} [MonoidWithZero R] : @ZeroHom Nat R ⟨0⟩ inferInstance := ⟨fun n=>if n=1 then 1 else 0, rfl⟩

theorem exactOne {R : Type u} [MonoidWithZero R] : MultCF (oneCF (R:=R)) := by
  refine ⟨rfl,?_⟩
  intro m n cop
  unfold oneCF
  change (if m*n=1 then 1 else 0 : R)=(if m=1 then 1 else 0)*(if n=1 then 1 else 0)
  by_cases h : m*n=1
  · have e:=certMulOne m n h
    rw [if_pos h,if_pos e.1,if_pos e.2,one_mul]
  · rw [if_neg h]
    by_cases hm : m=1
    · have hn : n≠1 := fun e=>h (by rw [hm,e])
      rw [if_pos hm,if_neg hn,mul_zero]
    · rw [if_neg hm,zero_mul]
end Peanlib.ArithCoprimeDiv
#print axioms Peanlib.ArithCoprimeDiv.exactInj
#print axioms Peanlib.ArithCoprimeDiv.exactIffNZ
#print axioms Peanlib.ArithCoprimeDiv.exactOne

