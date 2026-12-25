namespace Peanlib.ScopeListSum

def countBefore (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i=t then countBefore t i+1 else countBefore t i

def idxBefore (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if i<t then idxBefore t i+1 else idxBefore t i

theorem finValEqClean {n : Nat} {x y : Fin n} (e : x.val=y.val) : x=y := by
  cases x with
  | mk x hx =>
    cases y with
    | mk y hy =>
      cases e
      rfl

theorem finBEqTrue {n : Nat} (x y : Fin n) (h : x.val=y.val) : (x==y)=true :=
  decide_eq_true (finValEqClean h)

theorem finBEqFalse {n : Nat} (x y : Fin n) (h : x.val≠y.val) : (x==y)=false :=
  decide_eq_false (fun e=>h (congrArg Fin.val e))

theorem countLoopFin (n k : Nat) (h : k≤n) (a : Fin n) (acc : List (Fin n)) (v : Nat) :
    List.countP.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k h acc) v =
    List.countP.go (fun x=>x==a) acc (v+countBefore a.val k) := by
  induction k generalizing acc v with
  | zero => rfl
  | succ k ih =>
    let x : Fin n := ⟨k,h⟩
    change List.countP.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k _ (x::acc)) v=_
    rw [ih (Nat.le_of_lt h) (x::acc) v]
    change (bif x==a then List.countP.go (fun x=>x==a) acc (v+countBefore a.val k+1) else List.countP.go (fun x=>x==a) acc (v+countBefore a.val k)) =
      List.countP.go (fun x=>x==a) acc (v+if k=a.val then countBefore a.val k+1 else countBefore a.val k)
    by_cases e : k=a.val
    · rw [finBEqTrue x a e,if_pos e,Nat.add_assoc]; rfl
    · rw [finBEqFalse x a e,if_neg e]; rfl

theorem finRangeCountEq {n : Nat} (a : Fin n) : List.count a (List.finRange n)=countBefore a.val n := by
  have h := countLoopFin n n (Nat.le_refl n) a [] 0
  exact h.trans (Nat.zero_add _)

theorem idxLoopFin (n k : Nat) (h : k≤n) (a : Fin n) (acc : List (Fin n)) (v : Nat) :
    List.findIdx.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k h acc) v =
    if a.val<k then v+idxBefore a.val k else List.findIdx.go (fun x=>x==a) acc (v+idxBefore a.val k) := by
  induction k generalizing acc v with
  | zero =>
    rw [if_neg (Nat.not_lt_zero _)]
    rfl
  | succ k ih =>
    let x : Fin n := ⟨k,h⟩
    change List.findIdx.go (fun x=>x==a) (Fin.foldr.loop n (fun x l=>x::l) k _ (x::acc)) v =
      if a.val<k+1 then v+(if k<a.val then idxBefore a.val k+1 else idxBefore a.val k) else
      List.findIdx.go (fun x=>x==a) acc (v+if k<a.val then idxBefore a.val k+1 else idxBefore a.val k)
    rw [ih (Nat.le_of_lt h) (x::acc) v]
    by_cases lo : a.val<k
    · rw [if_pos lo,if_pos (Nat.lt_trans lo (Nat.lt_succ_self _)),if_neg (Nat.not_lt_of_ge (Nat.le_of_lt lo))]
    · rw [if_neg lo]
      change (bif x==a then v+idxBefore a.val k else List.findIdx.go (fun x=>x==a) acc (v+idxBefore a.val k+1))=_
      by_cases e : k=a.val
      · have e' : a.val<k+1 := e ▸ Nat.lt_succ_self k
        have ne : ¬ k<a.val := fun h=>Nat.lt_irrefl k (e.symm ▸ h)
        rw [finBEqTrue x a e,if_pos e',if_neg ne]; rfl
      · have kl : k<a.val := Nat.lt_of_le_of_ne (Nat.le_of_not_gt lo) e
        rw [finBEqFalse x a e,if_neg (Nat.not_lt_of_ge kl),if_pos kl,Nat.add_assoc]; rfl

theorem finRangeIdxEq {n : Nat} (a : Fin n) : List.idxOf a (List.finRange n)=idxBefore a.val n := by
  have h := idxLoopFin n n (Nat.le_refl n) a [] 0
  rw [if_pos a.isLt] at h
  exact h.trans (Nat.zero_add _)

end Peanlib.ScopeListSum

namespace Peanlib.ScopeListSum

abbrev CountFinStep (a b n t : Nat) :=
  ∀ i x, NLt i n → Cell a b i x → NPair (i=t → Cell a b (i+1) (x+1)) (i≠t → Cell a b (i+1) x)

theorem countFinStepLaw {a b n t : Nat} (tf : Table a b (n+1) (countBefore t)) : CountFinStep a b n t := by
  intro i x hi hx no
  have il := (nLtIff _ _).mp hi
  have live := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have e := cellUnique hx (tf i live)
  cases e
  apply no
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i=t then countBefore t i+1 else countBefore t i) at p
    rw [if_pos h] at p
    exact p
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i=t then countBefore t i+1 else countBefore t i) at p
    rw [if_neg h] at p
    exact p

abbrev IdxFinStep (a b n t : Nat) :=
  ∀ i x, NLt i n → Cell a b i x → NPair (NLt i t → Cell a b (i+1) (x+1)) (NLe t i → Cell a b (i+1) x)

theorem idxFinStepLaw {a b n t : Nat} (tf : Table a b (n+1) (idxBefore t)) : IdxFinStep a b n t := by
  intro i x hi hx no
  have il := (nLtIff _ _).mp hi
  have live := (nLtIff _ _).mpr (Nat.lt_trans il (Nat.lt_succ_self _))
  have fresh := (nLtIff _ _).mpr (Nat.succ_lt_succ il)
  have e := cellUnique hx (tf i live)
  cases e
  apply no
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i<t then idxBefore t i+1 else idxBefore t i) at p
    rw [if_pos ((nLtIff _ _).mp h)] at p
    exact p
  · intro h
    have p := tf (i+1) fresh
    change Cell a b (i+1) (if i<t then idxBefore t i+1 else idxBefore t i) at p
    rw [if_neg (Nat.not_lt_of_ge ((nLeIff _ _).mp h))] at p
    exact p

end Peanlib.ScopeListSum
