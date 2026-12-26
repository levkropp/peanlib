namespace Peanlib.ScopeListSum
universe u
set_option linter.style.haveILetI false
open Peanlib.ListBagInterExact Peanlib.ListBagClean Peanlib.ListCountErase
open Peanlib.ListNodupCount Peanlib.ListDedupCount Peanlib.ListUnionInterExact
abbrev LatticeCert := Peanlib.ListCountErase.Cert
theorem permLatticeBagRightPA {α:Type u} [DecidableEq α] (c:LatticeCert) (t:List α) {l r:List α} (h:l.Perm r) :
    (bagCF l t).Perm (bagCF r t) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [bagCount c,bagCount c,countPerm a h]
theorem permLatticeErasePA {α:Type u} [DecidableEq α] (c:LatticeCert) (a:α) {l r:List α} (h:l.Perm r) :
    (l.erase a).Perm (r.erase a) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro b
  rw [eraseSingle c,eraseSingle c,countPerm b h]
theorem permLatticeBagLeftPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l:List α) {t r:List α} (h:t.Perm r) :
    bagCF l t=bagCF l r := by
  induction l generalizing t r with
  | nil=>rfl
  | cons a l ih=>
    letI := decMemCF a t
    by_cases ht:a∈t
    · have hr:a∈r:=countPositiveMem c a r ((countPerm a h) ▸ lower (listCert c) a t ht)
      rw [consMem c a l t ht,consMem c a l r hr]
      exact congrArg (List.cons a) (ih (permLatticeErasePA c a h))
    · have hr:a∉r:=(countZero (listCert c) a r).mp ((countPerm a h).symm.trans ((countZero (listCert c) a t).mpr ht))
      rw [consNotMem c a l t ht,consNotMem c a l r hr]
      exact ih h
theorem permLatticeBagSymmPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l r:List α) :
    (bagCF l r).Perm (bagCF r l) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [bagCount c,bagCount c]
  exact Nat.le_antisymm (leMin (minLERight _ _) (minLELeft _ _)) (leMin (minLERight _ _) (minLELeft _ _))
theorem permLatticeMemAppendCF {α:Type u} (a:α) (l r:List α) : a∈l++r↔a∈l ∨ a∈r := by
  induction l with
  | nil=>exact ⟨Or.inr,fun h=>h.elim (fun h=>nomatch h) id⟩
  | cons b l ih=>
    constructor
    · intro h
      cases h with
      | head=>exact Or.inl (List.Mem.head _)
      | tail _ h=>exact (ih.mp h).elim (fun h=>Or.inl (List.Mem.tail b h)) Or.inr
    · intro h
      cases h with
      | inl h=>
        cases h with
        | head=>exact List.Mem.head _
        | tail _ h=>exact List.Mem.tail _ (ih.mpr (Or.inl h))
      | inr h=>exact List.Mem.tail _ (ih.mpr (Or.inr h))
theorem permLatticeInterCountPA {α:Type u} [DecidableEq α] (c:LatticeCert) (a:α) (l r:List α) :
    (l.inter r).count a = @ite Nat (a∈r) (decMemCF a r) (l.count a) 0 := by
  change (l.filter (fun x=>r.elem x)).count a=_
  rw [filterCount]
  letI := decMemCF a r
  by_cases h:a∈r
  · have e:r.elem a=true:=(elemIff a r).mpr h
    rw [if_pos h,if_pos e]
  · have e:¬r.elem a=true:=fun e=>h ((elemIff a r).mp e)
    rw [if_neg h,if_neg e]
theorem permLatticeInterAppendPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l t r:List α) (h:t.Disjoint r) :
    (l.inter (t++r)).Perm (l.inter t++l.inter r) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [Peanlib.ListSubpermCount.countAppend,permLatticeInterCountPA c,permLatticeInterCountPA c,permLatticeInterCountPA c]
  letI := decMemCF a t
  letI := decMemCF a r
  letI := decMemCF a (t++r)
  by_cases ht:a∈t
  · have hr:a∉r:=h ht
    rw [if_pos ((permLatticeMemAppendCF a t r).mpr (Or.inl ht)),if_pos ht,if_neg hr,Nat.add_zero]
  · by_cases hr:a∈r
    · rw [if_pos ((permLatticeMemAppendCF a t r).mpr (Or.inr hr)),if_neg ht,if_pos hr,Nat.zero_add]
    · rw [if_neg (fun hm=>(permLatticeMemAppendCF a t r).mp hm |>.elim ht hr),if_neg ht,if_neg hr]
theorem permLatticeSublistInterPA {α:Type u} [DecidableEq α] (c:LatticeCert) (l r s:List α) (h:l.Perm r) (hn:r.Nodup) (hs:s.Sublist l) :
    s.Perm (r.inter s) := by
  apply Peanlib.ListSubpermCount.permConverse c
  intro a
  rw [permLatticeInterCountPA c]
  letI := decMemCF a s
  by_cases ha:a∈s
  · rw [if_pos ha]
    have hlow:1≤s.count a:=lower (listCert c) a s ha
    have hle:s.count a≤r.count a:=Nat.le_trans (countSublist a hs) (Nat.le_of_eq (countPerm a h))
    have hup:r.count a≤1:=nodupBound (listCert c) r hn a
    exact Nat.le_antisymm hle (Nat.le_trans hup hlow)
  · rw [if_neg ha]
    exact (countZero (listCert c) a s).mpr ha
theorem permLatticeDropSubCF {α:Type u} (n:Nat) (l:List α) : (l.drop n).Sublist l := by
  induction n generalizing l with
  | zero=>exact subRefl l
  | succ n ih=>cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>exact List.Sublist.cons a (ih l)
theorem permLatticeDropSliceSubCF {α:Type u} (n m:Nat) (l:List α) : (List.dropSlice n m l).Sublist l := by
  induction n generalizing l with
  | zero=>cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>exact permLatticeDropSubCF m (a::l)
  | succ n ih=>
    cases l with
    | nil=>exact List.Sublist.slnil
    | cons a l=>exact List.Sublist.cons_cons a (ih l)
end Peanlib.ScopeListSum
