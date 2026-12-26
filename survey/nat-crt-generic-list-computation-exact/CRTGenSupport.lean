import CRTMapExact
import CRTArith
namespace Peanlib.CRTListFactory
open CRTListPA.CRTGenericList CRTListPA.ScopeListSum CRTArithPA
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384

abbrev prodMap (s:α → Nat) (l:List α) := prodNat (l.map s)

theorem headCo {α:Type u} {s:α → Nat} {i:α} {l:List α} (co:(i::l).Pairwise (fun i j=>Nat.Coprime (s i) (s j))) :
    ∀ j∈l,Nat.Coprime (s i) (s j) := by
  cases co with
  | cons h _=>exact h

theorem tailCo {α:Type u} {s:α → Nat} {i:α} {l:List α} (co:(i::l).Pairwise (fun i j=>Nat.Coprime (s i) (s j))) :
    l.Pairwise (fun i j=>Nat.Coprime (s i) (s j)) := by
  cases co with
  | cons _ h=>exact h

theorem copProduct {α:Type u} (m:Nat) (s:α → Nat) (l:List α) (h:∀ j∈l,Nat.Coprime m (s j)) : Nat.Coprime m (prodMap s l) := by
  induction l with
  | nil=>exact cpOne m
  | cons a l ih=>
    exact cpMul (h a (.head l)) (ih (fun j hj=>h j (.tail a hj)))

theorem prodNonzero {α:Type u} (s:α → Nat) (l:List α) (h:∀ i∈l,s i≠0) : prodMap s l≠0 := by
  induction l with
  | nil=>exact fun e=>Nat.noConfusion e
  | cons a l ih=>exact Nat.ne_of_gt (Nat.mul_pos (Nat.zero_lt_of_ne_zero (h a (.head l))) (Nat.zero_lt_of_ne_zero (ih (fun j hj=>h j (.tail a hj)))))

theorem memberPerm {α:Type u} {l r:List α} (h:l.Perm r) (i:α) : i∈l ↔ i∈r := by
  induction h with
  | nil=>exact Iff.rfl
  | cons a h ih=>
    exact ⟨fun hh=>match memSplit hh with | .inl e=>e.symm ▸ List.Mem.head _ | .inr hx=>.tail a (ih.mp hx),
      fun hh=>match memSplit hh with | .inl e=>e.symm ▸ List.Mem.head _ | .inr hx=>.tail a (ih.mpr hx)⟩
  | swap a b l=>
    constructor
    · intro h; cases memSplit h with
      | inl e=>exact e.symm ▸ List.Mem.tail a (List.Mem.head l)
      | inr h=>cases memSplit h with
        | inl e=>exact e.symm ▸ List.Mem.head (b::l)
        | inr h=>exact .tail a (.tail b h)
    · intro h; cases memSplit h with
      | inl e=>exact e.symm ▸ List.Mem.tail b (List.Mem.head l)
      | inr h=>cases memSplit h with
        | inl e=>exact e.symm ▸ List.Mem.head (a::l)
        | inr h=>exact .tail b (.tail a h)
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

theorem prodPerm {α:Type u} (s:α → Nat) {l r:List α} (h:l.Perm r) : prodMap s l=prodMap s r := by
  induction h with
  | nil=>rfl
  | cons a h ih=>exact congrArg (Nat.mul (s a)) ih
  | swap a b l=>
    change s b*(s a*prodMap s l)=s a*(s b*prodMap s l)
    exact (mulAssoc _ _ _).symm.trans ((congrArg (fun x=>x*prodMap s l) (Nat.mul_comm _ _)).trans (mulAssoc _ _ _))
  | trans h1 h2 ih1 ih2=>exact ih1.trans ih2

theorem coPerm {α:Type u} (s:α → Nat) {l r:List α} (hl:l.Perm r)
    (co:l.Pairwise (fun i j=>Nat.Coprime (s i) (s j))) : r.Pairwise (fun i j=>Nat.Coprime (s i) (s j)) := by
  induction hl with
  | nil=>exact .nil
  | cons a h ih=>
    exact .cons (fun j hj=>headCo co j ((memberPerm h j).mpr hj)) (ih (tailCo co))
  | swap a b l=>
    have hb:=headCo co
    have ha:=headCo (tailCo co)
    have hl:=tailCo (tailCo co)
    exact .cons (fun j hj=>match memSplit hj with
      | .inl e=>e.symm ▸ cpSym (hb a (.head l))
      | .inr h=>ha j h) (.cons (fun j hj=>hb j (.tail a hj)) hl)
  | trans h1 h2 ih1 ih2=>exact ih2 (ih1 co)

end Peanlib.CRTListFactory
