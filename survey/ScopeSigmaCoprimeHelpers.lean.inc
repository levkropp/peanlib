namespace Peanlib.ScopeListSum
theorem mapAppend {α : Type u} {β : Type v} (f : α → β) (l r : List α) : (l++r).map f = l.map f++r.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih

theorem memAppend {α : Type u} {x : α} (l r : List α) (h : x∈l++r) : x∈l ∨ x∈r := by
  induction l with
  | nil => exact Or.inr h
  | cons a l ih =>
    cases h with
    | head _ => exact Or.inl (.head l)
    | tail _ h => exact (ih h).elim (fun h=>.inl (.tail a h)) Or.inr


end Peanlib.ScopeListSum
namespace Peanlib.ScopeListSum
theorem divNatFilterPairwise (n : Nat) (l : List Nat) (h : l.Pairwise (·<·)) :
    (divNatFilter n l).Pairwise (·<·) := by
  induction h with
  | nil => exact List.Pairwise.nil
  | @cons a l rel hs ih =>
    rw [divNatFilterStep]
    let : Decidable (a∣n) := cleanDvdDec a n
    by_cases h:a∣n
    · rw [show @decide (a∣n) (cleanDvdDec a n)=true from decide_eq_true h]
      exact List.Pairwise.cons (fun x hx=>rel x ((divNatFilterMem n l x).mp hx).1) ih
    · rw [show @decide (a∣n) (cleanDvdDec a n)=false from decide_eq_false h]
      exact ih

def factorsMemDec (x : Nat) (l : List Nat) : Decidable (x∈l) :=
  match l with
  | [] => isFalse (fun h=>by cases h)
  | y::l =>
    if e : x=y then isTrue (Eq.mpr (congrArg (fun t=>t∈y::l) e) (List.Mem.head l))
    else
      match factorsMemDec x l with
      | isTrue h => isTrue (List.Mem.tail y h)
      | isFalse h => isFalse (fun m=>by cases m with
                             | head => exact e rfl
                             | tail _ m => exact h m)

theorem permSplitMember {l : List Nat} {p : Nat} (h:p∈l) :
    ∃ r : List Nat, l.Perm (p::r) ∧ ∀ x∈r,x∈l := by
  induction h with
  | head l => exact ⟨l,List.Perm.refl _,fun x hx=>List.Mem.tail _ hx⟩
  | tail y h ih =>
    obtain ⟨r,pr,sub⟩ := ih
    refine ⟨y::r,(List.Perm.cons y pr).trans (List.Perm.swap p y r),?_⟩
    intro x hx
    cases hx with
    | head => exact List.Mem.head _
    | tail _ hx => exact List.Mem.tail y (sub x hx)


def permCount (x : Nat) : List Nat → Nat
  | [] => 0
  | y::ys => if x=y then (permCount x ys)+1 else permCount x ys

theorem permCountZero (x : Nat) (l : List Nat) (h : x∉l) : permCount x l=0 := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have ne : x≠y := fun eq=>h (Eq.mpr (congrArg (fun t=>t∈y::ys) eq) (List.Mem.head _))
    exact (if_neg ne).trans (ih (fun hm=>h (List.Mem.tail y hm)))

theorem permCountPos {x : Nat} {l : List Nat} (h : x∈l) : 0<permCount x l := by
  induction h with
  | head ys =>
    change 0 < (if x=x then permCount x ys+1 else permCount x ys)
    exact Eq.mpr (congrArg (Nat.lt 0) (if_pos rfl)) (Nat.zero_lt_succ _)
  | tail y hm ih =>
    change 0 < (if x=y then permCount x _+1 else permCount x _)
    by_cases e : x=y
    · exact Eq.mpr (congrArg (Nat.lt 0) (if_pos e)) (Nat.zero_lt_succ _)
    · exact Eq.mpr (congrArg (Nat.lt 0) (if_neg e)) ih

theorem permCountPerm {l r : List Nat} (h : l.Perm r) (x : Nat) : permCount x l=permCount x r := by
  induction h with
  | nil => rfl
  | cons y h ih =>
    change (if x=y then permCount x _+1 else permCount x _)=(if x=y then permCount x _+1 else permCount x _)
    exact congrArg (fun n=>if x=y then n+1 else n) ih
  | swap a b l =>
    change (if x=b then (if x=a then permCount x l+1 else permCount x l)+1 else (if x=a then permCount x l+1 else permCount x l))=
      (if x=a then (if x=b then permCount x l+1 else permCount x l)+1 else (if x=b then permCount x l+1 else permCount x l))
    by_cases ea : x=a
    · by_cases eb : x=b
      · repeat first | rw [if_pos ea] | rw [if_pos eb]
      · repeat first | rw [if_pos ea] | rw [if_neg eb]
    · by_cases eb : x=b
      · repeat first | rw [if_neg ea] | rw [if_pos eb]
      · repeat first | rw [if_neg ea] | rw [if_neg eb]
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem permCountComplete (l r : List Nat) (h : ∀ x,permCount x l=permCount x r) : l.Perm r := by
  induction l generalizing r with
  | nil =>
    cases r with
    | nil => exact List.Perm.nil
    | cons x r =>
      have hp := permCountPos (x:=x) (List.Mem.head r)
      exact False.elim (Nat.ne_of_gt hp (h x).symm)
  | cons x l ih =>
    have mem : x∈r := by
      let : Decidable (x∈r) := factorsMemDec x r
      apply Decidable.byContradiction
      intro hn
      exact Nat.ne_of_gt (permCountPos (List.Mem.head l)) ((h x).trans (permCountZero x r hn))
    obtain ⟨s,ps,hs⟩ := permSplitMember mem
    have tail : ∀ y,permCount y l=permCount y s := by
      intro y
      have e := (h y).trans (permCountPerm ps y)
      by_cases he : y=x
      · change (if y=x then permCount y l+1 else permCount y l)=(if y=x then permCount y s+1 else permCount y s) at e
        rw [if_pos he,if_pos he] at e
        exact Nat.succ.inj e
      · change (if y=x then permCount y l+1 else permCount y l)=(if y=x then permCount y s+1 else permCount y s) at e
        rw [if_neg he,if_neg he] at e
        exact e
    exact (List.Perm.cons x (ih s tail)).trans ps.symm

theorem cleanNodupCounts (l : List Nat) (h : l.Nodup) (p : Nat) : permCount p l≤1 := by
  induction h with
  | nil => exact Nat.zero_le _
  | @cons a l all rest ih =>
    change (if p=a then permCount p l+1 else permCount p l)≤1
    by_cases e : p=a
    · subst p
      rw [if_pos rfl,permCountZero a l (fun hm=>all a hm rfl)]
    · rw [if_neg e]; exact ih


end Peanlib.ScopeListSum
