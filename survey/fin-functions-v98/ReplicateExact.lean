import NatRangeSubperm
import Mathlib.Data.Multiset.Replicate
namespace Peanlib.ReplicateExact
open Peanlib.FinCountClean Peanlib.ListUnitShape Peanlib.NatRangeExact Peanlib.NatRangeSubperm

theorem replicateShape {α:Type u} (n:Nat) (a:α) : (List.replicate n a).length=tally unit n := by
  induction n with
  | zero=>rfl
  | succ n ih=>exact congrArg Nat.succ ih
theorem card (c:RangeCert) {α:Type u} (n:Nat) (a:α) : (List.replicate n a).length=n := (replicateShape n a).trans (unitIdentity (sumCert c) n)
theorem memLength {α:Type u} {l:List α} {b:α} (h:b∈l) : 0<l.length := by cases h <;> exact Nat.succ_pos _
theorem memValue {α:Type u} {a b:α} {n:Nat} (h:b∈List.replicate n a) : b=a := by
  induction n with
  | zero=>exact False.elim (nomatch h)
  | succ n ih=>cases h with | head=>rfl | tail _ h=>exact ih h
theorem mem (c:RangeCert) {α:Type u} (a b:α) (n:Nat) : b∈List.replicate n a↔n≠0∧b=a := by
  constructor
  · intro h
    have hl:=memLength h
    rw [card c n a] at hl
    exact ⟨fun e=>Nat.not_lt_zero _ (e ▸ hl),memValue h⟩
  · intro h
    obtain ⟨hn,e⟩:=h
    cases n with
    | zero=>exact False.elim (hn rfl)
    | succ n=>subst b;exact List.Mem.head _
theorem eqMem (c:RangeCert) {α:Type u} (a b:α) (n:Nat) (h:b∈List.replicate n a) : b=a := ((mem c a b n).mp h).2
theorem singletonSubset (c:RangeCert) {α:Type u} (n:Nat) (a:α) : ∀ ⦃b:α⦄,b∈List.replicate n a→b∈[a] := by
  intro b h;have e:=eqMem c a b n h;subst b;exact List.Mem.head []

theorem permMem {α:Type u} {l r:List α} (p:l.Perm r) {x:α} (h:x∈l) : x∈r := by
  induction p with
  | nil=>exact False.elim (nomatch h)
  | cons a p ih=>cases h with | head=>exact .head _ | tail _ h=>exact .tail a (ih h)
  | swap a b l=>cases h with | head=>exact .tail _ (.head _) | tail _ h=>cases h with | head=>exact .head _ | tail _ h=>exact .tail _ (.tail _ h)
  | trans p q ihp ihq=>exact ihq (ihp h)

theorem allReplicate {α:Type u} (a:α) (l:List α) (h:∀ x∈l,x=a) : l=List.replicate l.length a := by
  induction l with
  | nil=>rfl
  | cons b l ih=>
    have e:=h b (.head l)
    have hl:=ih (fun x hx=>h x (.tail b hx))
    change b::l=a::List.replicate l.length a
    exact (congrArg (List.cons b) hl).trans (congrArg (fun x=>x::List.replicate l.length a) e)

theorem repLeCoe (c:RangeCert) {α:Type u} (a:α) (n:Nat) (l:List α) : (List.replicate n a).Subperm l↔List.Sublist (List.replicate n a) l := by
  constructor
  · intro h
    obtain ⟨r,p,s⟩:=h
    have e:=allReplicate a r (fun x hx=>eqMem c a x n (permMem p hx))
    have f:=permLen p
    rw [card c n a] at f
    rw [f] at e
    exact e ▸ s
  · intro h;exact ⟨List.replicate n a,permRefl _,h⟩
theorem repSublist {α:Type u} (a:α) {k n:Nat} (h:k≤n) : List.Sublist (List.replicate k a) (List.replicate n a) := by
  induction h with
  | refl=>exact List.Sublist.refl _
  | step h ih=>exact .cons a ih

theorem repLeRep (c:RangeCert) {α:Type u} (a:α) (k n:Nat) : (List.replicate k a).Subperm (List.replicate n a)↔k≤n := by
  constructor
  · intro h
    have f:=sublistLen ((repLeCoe c a k _).mp h)
    rw [card c k a,card c n a] at f
    exact f
  · intro h
    exact (repLeCoe c a k _).mpr (repSublist a h)
theorem repMono (c:RangeCert) {α:Type u} (a:α) (k n:Nat) (h:k≤n) : (List.replicate k a).Subperm (List.replicate n a) := (repLeRep c a k n).mpr h

theorem goEqual {α:Type u} [DecidableEq α] (a:α) (n k:Nat) : List.countP.go (fun x=>decide (a=x)) (List.replicate n a) k=tally unit n+k := by
  induction n generalizing k with
  | zero=>exact (Nat.zero_add _).symm
  | succ n ih=>
    change (bif decide (a=a) then List.countP.go (fun x=>decide (a=x)) (List.replicate n a) (k+1) else List.countP.go (fun x=>decide (a=x)) (List.replicate n a) k)=_
    rw [decide_eq_true rfl]
    change List.countP.go (fun x=>decide (a=x)) (List.replicate n a) (k+1)=(tally unit n+1)+k
    rw [ih]
    exact (congrArg (Nat.add (tally unit n)) (Nat.add_comm k 1)).trans (Nat.add_assoc _ _ _).symm

theorem goDifferent {α:Type u} [DecidableEq α] (a b:α) (e:b≠a) (n k:Nat) : List.countP.go (fun x=>decide (a=x)) (List.replicate n b) k=k := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change (bif decide (a=b) then List.countP.go (fun x=>decide (a=x)) (List.replicate n b) (k+1) else List.countP.go (fun x=>decide (a=x)) (List.replicate n b) k)=k
    rw [decide_eq_false (fun h=>e h.symm)];exact ih

theorem countSelf (c:RangeCert) {α:Type u} [DecidableEq α] (a:α) (n:Nat) : (List.replicate n a).countP (fun x=>decide (a=x))=n :=
  (goEqual a n 0).trans ((Nat.add_zero _).trans (unitIdentity (sumCert c) n))
theorem countRep (c:RangeCert) {α:Type u} [DecidableEq α] (a b:α) (n:Nat) : (List.replicate n b).countP (fun x=>decide (a=x))=if b=a then n else 0 := by
  by_cases e:b=a
  · subst b;rw [if_pos rfl];exact countSelf c a n
  · rw [if_neg e];exact goDifferent a b e n 0
theorem eqLength (c:RangeCert) {α:Type u} (a:α) (l:List α) : l=List.replicate l.length a↔∀ b∈l,b=a := by
  constructor
  · intro h b hb;exact eqMem c a b l.length (h ▸ hb)
  · exact allReplicate a l

theorem subsetOne (c:RangeCert) {α:Type u} (a:α) (l:List α) : (∀ ⦃b:α⦄,b∈l→b∈[a])↔∃ n,l=List.replicate n a := by
  constructor
  · intro h
    refine ⟨l.length,(eqLength c a l).mpr (fun b hb=>?_ )⟩
    have hm:=h hb
    cases hm with | head=>rfl | tail _ h=>exact False.elim (nomatch h)
  · intro h
    obtain ⟨n,e⟩:=h
    subst l;exact singletonSubset c n a

theorem rightInj (c:RangeCert) {α:Type u} (n:Nat) (hn:n≠0) : Function.Injective (fun a:α=>List.replicate n a) := by
  intro a b h
  change List.replicate n a=List.replicate n b at h
  exact eqMem c b a n (h ▸ (mem c a a n).mpr ⟨hn,rfl⟩)
theorem rightIff (c:RangeCert) {α:Type u} (a b:α) (n:Nat) (hn:n≠0) : List.replicate n a=List.replicate n b↔a=b := ⟨fun h=>rightInj c n hn h,fun h=>congrArg (List.replicate n) h⟩
theorem rightIffZero (c:RangeCert) {α:Type u} (a b:α) (n:Nat) : List.replicate n a=List.replicate n b↔n=0∨a=b := by
  by_cases h:n=0
  · subst n;exact ⟨fun _=>Or.inl rfl,fun _=>rfl⟩
  · exact ⟨fun e=>Or.inr ((rightIff c a b n h).mp e),fun g=>g.elim (fun e=>False.elim (h e)) (rightIff c a b n h).mpr⟩
theorem leftInj (c:RangeCert) {α:Type u} (a:α) : Function.Injective (fun n:Nat=>List.replicate n a) := by
  intro n m h
  exact (card c n a).symm.trans ((congrArg List.length h).trans (card c m a))
theorem leftIff (c:RangeCert) {α:Type u} (a:α) (n m:Nat) : List.replicate n a=List.replicate m a↔n=m := ⟨fun h=>leftInj c a h,fun e=>congrArg (fun k=>List.replicate k a) e⟩

theorem appendLen {α:Type u} (l r:List α) : (l++r).length=l.length+r.length := by
  induction l with
  | nil=>exact (Nat.zero_add _).symm
  | cons a l ih=>exact (congrArg Nat.succ ih).trans (Nat.succ_add _ _).symm

theorem appendMem {α:Type u} (l r:List α) (x:α) (h:x∈l++r) : x∈l∨x∈r := by
  induction l with
  | nil=>exact Or.inr h
  | cons a l ih=>cases h with | head=>exact Or.inl (.head _) | tail _ h=>exact (ih h).elim (fun e=>Or.inl (.tail _ e)) Or.inr

theorem add (c:RangeCert) {α:Type u} (m n:Nat) (a:α) : List.replicate (m+n) a=List.replicate m a++List.replicate n a := by
  have hl:=allReplicate a (List.replicate m a++List.replicate n a) (fun x hx=>(appendMem _ _ _ hx).elim (eqMem c a x m) (eqMem c a x n))
  rw [appendLen,card c m a,card c n a] at hl
  exact hl.symm
end Peanlib.ReplicateExact
#print axioms Peanlib.ReplicateExact.replicateShape
#print axioms Peanlib.ReplicateExact.card
#print axioms Peanlib.ReplicateExact.memLength
#print axioms Peanlib.ReplicateExact.memValue
#print axioms Peanlib.ReplicateExact.mem
#print axioms Peanlib.ReplicateExact.eqMem
#print axioms Peanlib.ReplicateExact.singletonSubset
#print axioms Peanlib.ReplicateExact.permMem
#print axioms Peanlib.ReplicateExact.allReplicate
#print axioms Peanlib.ReplicateExact.repLeCoe
#print axioms Peanlib.ReplicateExact.repSublist
#print axioms Peanlib.ReplicateExact.repLeRep
#print axioms Peanlib.ReplicateExact.repMono
#print axioms Peanlib.ReplicateExact.goEqual
#print axioms Peanlib.ReplicateExact.goDifferent
#print axioms Peanlib.ReplicateExact.countSelf
#print axioms Peanlib.ReplicateExact.countRep
#print axioms Peanlib.ReplicateExact.eqLength
#print axioms Peanlib.ReplicateExact.subsetOne
#print axioms Peanlib.ReplicateExact.rightInj
#print axioms Peanlib.ReplicateExact.rightIff
#print axioms Peanlib.ReplicateExact.rightIffZero
#print axioms Peanlib.ReplicateExact.leftInj
#print axioms Peanlib.ReplicateExact.leftIff
#print axioms Peanlib.ReplicateExact.appendLen
#print axioms Peanlib.ReplicateExact.appendMem
#print axioms Peanlib.ReplicateExact.add