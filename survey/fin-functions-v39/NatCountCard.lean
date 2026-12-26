import NatCountPA
namespace Peanlib.NatCountCard
open Peanlib.FinCountClean
open Peanlib.NatCountPA
def filtered (p:Nat→Prop) [DecidablePred p] (n:Nat) := (List.range n).filter (fun i=>decide (p i))
theorem filteredTally (p:Nat→Prop) [DecidablePred p] (n:Nat) : (filtered p n).length=tally (indicator p) n :=
  (rangeCount p n []).trans (Nat.add_zero _)
theorem countFilter (cert:NatCountPA.Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) : Nat.count p n=(filtered p n).length := by
  induction n with
  | zero => exact zero cert p
  | succ n ih =>
    exact (succ cert p n).trans ((congrArg (fun z=>z+indicator p n) ih).trans
      ((congrArg (fun z=>z+indicator p n) (filteredTally p n)).trans (filteredTally p (n+1)).symm))
theorem rangeLoopBound (n N:Nat) (hn:n≤N) (l:List Nat) (H:∀ x∈l,x<N) : ∀ x∈List.range.loop n l,x<N := by
  induction n generalizing l with
  | zero => exact H
  | succ n ih =>
    apply ih (Nat.le_trans (Nat.le_succ n) hn) (n::l)
    intro x hx
    cases hx with
    | head => exact hn
    | tail _ h => exact H x h
theorem rangeBound {n x:Nat} (h:x∈List.range n) : x<n :=
  rangeLoopBound n n (Nat.le_refl n) [] (fun _ h=>nomatch h) x h
theorem filterMem (f:Nat→Bool) (l:List Nat) (x:Nat) (h:x∈l.filter f) : x∈l ∧ f x=true := by
  induction l with
  | nil => nomatch h
  | cons a l ih =>
    change x ∈ (match f a with | true=>a::l.filter f | false=>l.filter f) at h
    cases e:f a with
    | false =>
      rw [e] at h
      exact ⟨List.Mem.tail a (ih h).1,(ih h).2⟩
    | true =>
      rw [e] at h
      cases h with
      | head => exact ⟨List.Mem.head _,e⟩
      | tail _ hh => exact ⟨List.Mem.tail a (ih hh).1,(ih hh).2⟩
theorem valid (p:Nat→Prop) [DecidablePred p] (n:Nat) : ∀ x∈filtered p n,x<n∧p x := by
  intro x h
  have hh := filterMem (fun i=>decide (p i)) (List.range n) x h
  exact ⟨rangeBound hh.1,of_decide_eq_true hh.2⟩
def filteredSubtype (p:Nat→Prop) [DecidablePred p] (n:Nat) : List {k:Nat // k<n∧p k} :=
  List.pmap Subtype.mk (filtered p n) (valid p n)
theorem pmapLength (P:Nat→Prop) (l:List Nat) (h:∀ x∈l,P x) : (List.pmap Subtype.mk l h).length=l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (List.pmap Subtype.mk l _).length+1=l.length+1
    exact congrArg Nat.succ (ih _)
theorem countSubtype (cert:NatCountPA.Cert) (p:Nat→Prop) [DecidablePred p] (n:Nat) :
    Nat.count p n=(filteredSubtype p n).length :=
  (countFilter cert p n).trans (pmapLength (fun x=>x<n∧p x) (filtered p n) (valid p n)).symm
end Peanlib.NatCountCard
#print axioms Peanlib.NatCountCard.filtered
#print axioms Peanlib.NatCountCard.filteredTally
#print axioms Peanlib.NatCountCard.countFilter
#print axioms Peanlib.NatCountCard.rangeLoopBound
#print axioms Peanlib.NatCountCard.rangeBound
#print axioms Peanlib.NatCountCard.filterMem
#print axioms Peanlib.NatCountCard.valid
#print axioms Peanlib.NatCountCard.filteredSubtype
#print axioms Peanlib.NatCountCard.pmapLength
#print axioms Peanlib.NatCountCard.countSubtype
