import Replay
import FinTableSupport
import Mathlib.Order.Preorder.Finite
namespace Peanlib.CloudStrictInfiniteFinite
universe u
private theorem finiteIncreasing {A:Type u} [Preorder A] [Nonempty A]
    (s:A→Prop) (h:∀ a:A,∃ b:A,s b ∧ a<b) (n:Nat) :
    ∃ f:Nat→A,(∀ i,i≤n→s (f i)) ∧ (∀ i j,i<j→j≤n→f i<f j) := by
  induction n with
  | zero =>
    obtain ⟨a⟩:=‹Nonempty A›
    obtain ⟨b,hb,_⟩:=h a
    exact ⟨fun _=>b,fun _ _=>hb,fun i j hij hj=>False.elim (Nat.not_lt_zero i (Nat.lt_of_lt_of_le hij hj))⟩
  | succ n ih =>
    obtain ⟨f,hf,hm⟩:=ih
    obtain ⟨b,hb,hs⟩:=h (f n)
    let g:Nat→A:=fun i=>if i≤n then f i else b
    refine ⟨g,?_,?_⟩
    · intro i hi
      by_cases hni:i≤n
      · unfold g;rw [if_pos hni];exact hf i hni
      · unfold g;rw [if_neg hni];exact hb
    · intro i j hij hj
      have hi:i≤n:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hij hj)
      by_cases hjn:j≤n
      · unfold g;rw [if_pos hi,if_pos hjn];exact hm i j hij hjn
      · unfold g;rw [if_pos hi,if_neg hjn]
        cases Nat.eq_or_lt_of_le hi with
        | inl e=>exact e.symm ▸ hs
        | inr hlt=>exact lt_trans (hm i n hlt (Nat.le_refl n)) hs
private theorem finiteDecreasing {A:Type u} [Preorder A] [Nonempty A]
    (s:A→Prop) (h:∀ a:A,∃ b:A,s b ∧ b<a) (n:Nat) :
    ∃ f:Nat→A,(∀ i,i≤n→s (f i)) ∧ (∀ i j,i<j→j≤n→f j<f i) := by
  induction n with
  | zero =>
    obtain ⟨a⟩:=‹Nonempty A›
    obtain ⟨b,hb,_⟩:=h a
    exact ⟨fun _=>b,fun _ _=>hb,fun i j hij hj=>False.elim (Nat.not_lt_zero i (Nat.lt_of_lt_of_le hij hj))⟩
  | succ n ih =>
    obtain ⟨f,hf,hm⟩:=ih
    obtain ⟨b,hb,hs⟩:=h (f n)
    let g:Nat→A:=fun i=>if i≤n then f i else b
    refine ⟨g,?_,?_⟩
    · intro i hi
      by_cases hni:i≤n
      · unfold g;rw [if_pos hni];exact hf i hni
      · unfold g;rw [if_neg hni];exact hb
    · intro i j hij hj
      have hi:i≤n:=Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hij hj)
      by_cases hjn:j≤n
      · unfold g;rw [if_pos hi,if_pos hjn];exact hm i j hij hjn
      · unfold g;rw [if_pos hi,if_neg hjn]
        cases Nat.eq_or_lt_of_le hi with
        | inl e=>exact e.symm ▸ hs
        | inr hlt=>exact lt_trans hs (hm i n hlt (Nat.le_refl n))
private theorem contradictCard {n:Nat} (j:Fin (n+1)→Fin n) (hj:Function.Injective j) : False :=
  Nat.not_succ_le_self n (Peanlib.FinTable.leOfInjective Replay.exportedNegative j hj)
theorem infiniteGT {A:Type u} [Preorder A] {s:A→Prop} [Nonempty A]
    (h:∀ a:A,∃ b:A,s b ∧ a<b) : ¬Finite {a:A//s a} := by
  intro hs
  cases hs with
  | @intro n e =>
    obtain ⟨f,hf,hm⟩:=finiteIncreasing s h n
    let j:Fin (n+1)→Fin n:=fun i=>e.toFun ⟨f i.val,hf i.val (Nat.le_of_lt_succ i.isLt)⟩
    apply contradictCard j
    intro i k q
    have ee:f i.val=f k.val:=congrArg Subtype.val ((e.left_inv _).symm.trans ((congrArg e.invFun q).trans (e.left_inv _)))
    cases Nat.lt_trichotomy i.val k.val with
    | inl lt=>exact False.elim ((lt_irrefl _) (ee.symm ▸ hm i.val k.val lt (Nat.le_of_lt_succ k.isLt)))
    | inr rest=>
      cases rest with
      | inl eq=>exact Fin.ext eq
      | inr lt=>exact False.elim ((lt_irrefl _) (ee ▸ hm k.val i.val lt (Nat.le_of_lt_succ i.isLt)))
theorem infiniteLT {A:Type u} [Preorder A] {s:A→Prop} [Nonempty A]
    (h:∀ a:A,∃ b:A,s b ∧ b<a) : ¬Finite {a:A//s a} := by
  intro hs
  cases hs with
  | @intro n e =>
    obtain ⟨f,hf,hm⟩:=finiteDecreasing s h n
    let j:Fin (n+1)→Fin n:=fun i=>e.toFun ⟨f i.val,hf i.val (Nat.le_of_lt_succ i.isLt)⟩
    apply contradictCard j
    intro i k q
    have ee:f i.val=f k.val:=congrArg Subtype.val ((e.left_inv _).symm.trans ((congrArg e.invFun q).trans (e.left_inv _)))
    cases Nat.lt_trichotomy i.val k.val with
    | inl lt=>exact False.elim ((lt_irrefl _) (ee ▸ hm i.val k.val lt (Nat.le_of_lt_succ k.isLt)))
    | inr rest=>
      cases rest with
      | inl eq=>exact Fin.ext eq
      | inr lt=>exact False.elim ((lt_irrefl _) (ee.symm ▸ hm k.val i.val lt (Nat.le_of_lt_succ i.isLt)))
#print axioms infiniteGT
#print axioms infiniteLT
end Peanlib.CloudStrictInfiniteFinite
