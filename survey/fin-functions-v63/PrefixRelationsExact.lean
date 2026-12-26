import PrefixExact
namespace Peanlib.PrefixRelationsExact
open Peanlib.NatRangeExact Peanlib.PrefixExact Peanlib.InitsTailsExact Peanlib.ReplicateExact

theorem suffixSplit (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsSuffix l r) : ∃ n:Nat,l=r.drop n∧r=r.take n++l := by
  obtain ⟨i,e⟩:=memGet ((memTails c l r).mpr h)
  have he:l=r.drop i.val:=e.symm.trans (getTailsFin c r i)
  exact ⟨i.val,he,((congrArg (List.append (r.take i.val)) he).trans (splitAppend r i.val)).symm⟩

theorem flattenAppend {α:Type u} (l r:List (List α)) : (l++r).flatten=l.flatten++r.flatten := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change a++(l++r).flatten=(a++l.flatten)++r.flatten
    exact (congrArg (List.append a) ih).trans (appendAssoc a l.flatten r.flatten).symm

theorem flatMapAppend {α:Type u} {β:Type v} (l r:List α) (f:α→List β) : (l++r).flatMap f=l.flatMap f++r.flatMap f := by
  induction l with
  | nil=>rfl
  | cons a l ih=>
    change f a++(l++r).flatMap f=(f a++l.flatMap f)++r.flatMap f
    exact (congrArg (List.append (f a)) ih).trans (appendAssoc (f a) (l.flatMap f) (r.flatMap f)).symm

theorem prefixFlatten (c:RangeCert) {α:Type u} (l r:List (List α)) (h:List.IsPrefix l r) : List.IsPrefix l.flatten r.flatten := by
  have e:=prefixDropAppend c l r h
  exact ⟨(r.drop l.length).flatten, (flattenAppend l (r.drop l.length)).symm.trans (congrArg List.flatten e.symm)⟩
theorem prefixFlatMap (c:RangeCert) {α:Type u} {β:Type v} (l r:List α) (h:List.IsPrefix l r) (f:α→List β) : List.IsPrefix (l.flatMap f) (r.flatMap f) := by
  have e:=prefixDropAppend c l r h
  exact ⟨(r.drop l.length).flatMap f,(flatMapAppend l (r.drop l.length) f).symm.trans (congrArg (fun t=>t.flatMap f) e.symm)⟩

theorem suffixFlatten (c:RangeCert) {α:Type u} (l r:List (List α)) (h:List.IsSuffix l r) : List.IsSuffix l.flatten r.flatten := by
  obtain ⟨n,_,e⟩:=suffixSplit c l r h
  exact ⟨(r.take n).flatten,(flattenAppend (r.take n) l).symm.trans (congrArg List.flatten e.symm)⟩
theorem suffixFlatMap (c:RangeCert) {α:Type u} {β:Type v} (l r:List α) (h:List.IsSuffix l r) (f:α→List β) : List.IsSuffix (l.flatMap f) (r.flatMap f) := by
  obtain ⟨n,_,e⟩:=suffixSplit c l r h
  exact ⟨(r.take n).flatMap f,(flatMapAppend (r.take n) l f).symm.trans (congrArg (fun t=>t.flatMap f) e.symm)⟩

theorem infixAsPrefixSuffix {α:Type u} {l r:List α} (h:List.IsInfix l r) : ∃ m,List.IsPrefix l m∧List.IsSuffix m r := by
  obtain ⟨s,t,e⟩:=h
  exact ⟨l++t,⟨t,rfl⟩,⟨s,(appendAssoc s l t).symm.trans e⟩⟩
theorem infixOfPrefixSuffix {α:Type u} {l m r:List α} (h:List.IsPrefix l m) (g:List.IsSuffix m r) : List.IsInfix l r := by
  obtain ⟨t,e⟩:=h;obtain ⟨s,f⟩:=g
  exact ⟨s,t,(appendAssoc s l t).trans ((congrArg (List.append s) e).trans f)⟩
theorem infixFlatten (c:RangeCert) {α:Type u} (l r:List (List α)) (h:List.IsInfix l r) : List.IsInfix l.flatten r.flatten := by
  obtain ⟨m,p,s⟩:=infixAsPrefixSuffix h
  exact infixOfPrefixSuffix (prefixFlatten c l m p) (suffixFlatten c m r s)
theorem infixFlatMap (c:RangeCert) {α:Type u} {β:Type v} (l r:List α) (h:List.IsInfix l r) (f:α→List β) : List.IsInfix (l.flatMap f) (r.flatMap f) := by
  obtain ⟨m,p,s⟩:=infixAsPrefixSuffix h
  exact infixOfPrefixSuffix (prefixFlatMap c l m p f) (suffixFlatMap c m r s f)

theorem reduceOptionAppend {α:Type u} (l r:List (Option α)) : (l++r).reduceOption=l.reduceOption++r.reduceOption := by
  induction l with
  | nil=>rfl
  | cons a l ih=>cases a with | none=>exact ih | some a=>exact congrArg (List.cons a) ih

theorem prefixReduce (c:RangeCert) {α:Type u} (l r:List (Option α)) (h:List.IsPrefix l r) : List.IsPrefix l.reduceOption r.reduceOption := by
  have e:=prefixDropAppend c l r h
  exact ⟨(r.drop l.length).reduceOption,(reduceOptionAppend l (r.drop l.length)).symm.trans (congrArg List.reduceOption e.symm)⟩

theorem nodupTake {α:Type u} (l:List α) (n:Nat) (h:l.Nodup) : (l.take n).Nodup := by
  induction n generalizing l with
  | zero=>exact List.Pairwise.nil
  | succ n ih=>
    cases l with
    | nil=>exact List.Pairwise.nil
    | cons a l=>
      cases h with
      | cons ha hl=>
        apply List.Pairwise.cons
        · intro x hx
          exact ha x (splitAppend l n ▸ memAppendLeft (l.drop n) hx)
        · exact ih l hl

theorem nodupDrop {α:Type u} (l:List α) (n:Nat) (h:l.Nodup) : (l.drop n).Nodup := by
  induction n generalizing l with
  | zero=>exact h
  | succ n ih=>cases l with | nil=>exact List.Pairwise.nil | cons a l=>cases h with | cons ha hl=>exact ih l hl

theorem prefixNodup (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) (hn:r.Nodup) : l.Nodup :=
  Eq.mpr (congrArg List.Nodup (prefixTake c l r h)) (nodupTake r l.length hn)
theorem suffixNodup (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsSuffix l r) (hn:r.Nodup) : l.Nodup := by
  obtain ⟨n,e,_⟩:=suffixSplit c l r h
  exact Eq.mpr (congrArg List.Nodup e) (nodupDrop r n hn)
theorem infixNodup (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsInfix l r) (hn:r.Nodup) : l.Nodup := by
  obtain ⟨m,p,s⟩:=infixAsPrefixSuffix h
  exact prefixNodup c l m p (suffixNodup c m r s hn)

theorem prefixEqLen (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsPrefix l r) (e:l.length=r.length) : l=r :=
  (prefixTake c l r h).trans ((congrArg (fun n=>r.take n) e).trans ((Peanlib.TakeBoundaryExact.takeSelf c r r.length).mpr (Nat.le_refl _)))
theorem suffixLen {α:Type u} {l r:List α} (h:List.IsSuffix l r) : l.length≤r.length := by
  obtain ⟨s,e⟩:=h
  exact Eq.mp (congrArg (Nat.le l.length) ((appendLen s l).symm.trans (congrArg List.length e))) (Nat.le_add_left _ _)
theorem suffixEqLen {α:Type u} (l r:List α) (h:List.IsSuffix l r) (e:l.length=r.length) : l=r := by
  obtain ⟨s,hs⟩:=h
  have he:s.length+l.length=l.length := (appendLen s l).symm.trans ((congrArg List.length hs).trans e.symm)
  cases s with
  | nil=>exact hs
  | cons a s=>
    have hlt:l.length<(a::s).length+l.length := Nat.lt_add_of_pos_left (Nat.succ_pos _)
    rw [he] at hlt;exact False.elim (Nat.lt_irrefl _ hlt)
theorem infixAnti (c:RangeCert) {α:Type u} (l r:List α) (h:List.IsInfix l r) (g:List.IsInfix r l) : l=r := by
  obtain ⟨m,p,s⟩:=infixAsPrefixSuffix h
  have h1:=prefixLen p
  have h2:=suffixLen s
  have h3:=infixLen g
  exact (prefixEqLen c l m p (Nat.le_antisymm h1 (Nat.le_trans h2 h3))).trans (suffixEqLen m r s (Nat.le_antisymm h2 (Nat.le_trans h3 h1)))
end Peanlib.PrefixRelationsExact
#print axioms Peanlib.PrefixRelationsExact.suffixSplit
#print axioms Peanlib.PrefixRelationsExact.flattenAppend
#print axioms Peanlib.PrefixRelationsExact.flatMapAppend
#print axioms Peanlib.PrefixRelationsExact.prefixFlatten
#print axioms Peanlib.PrefixRelationsExact.prefixFlatMap
#print axioms Peanlib.PrefixRelationsExact.suffixFlatten
#print axioms Peanlib.PrefixRelationsExact.suffixFlatMap
#print axioms Peanlib.PrefixRelationsExact.infixAsPrefixSuffix
#print axioms Peanlib.PrefixRelationsExact.infixOfPrefixSuffix
#print axioms Peanlib.PrefixRelationsExact.infixFlatten
#print axioms Peanlib.PrefixRelationsExact.infixFlatMap
#print axioms Peanlib.PrefixRelationsExact.reduceOptionAppend
#print axioms Peanlib.PrefixRelationsExact.prefixReduce
#print axioms Peanlib.PrefixRelationsExact.nodupTake
#print axioms Peanlib.PrefixRelationsExact.nodupDrop
#print axioms Peanlib.PrefixRelationsExact.prefixNodup
#print axioms Peanlib.PrefixRelationsExact.suffixNodup
#print axioms Peanlib.PrefixRelationsExact.infixNodup
#print axioms Peanlib.PrefixRelationsExact.prefixEqLen
#print axioms Peanlib.PrefixRelationsExact.suffixLen
#print axioms Peanlib.PrefixRelationsExact.suffixEqLen
#print axioms Peanlib.PrefixRelationsExact.infixAnti