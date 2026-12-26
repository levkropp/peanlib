import CRTListExact
namespace CRTListPA.CRTGenericList
open CRTListPA.CRTListExact CRTListPA.Compare CRTListPA.ScopeListSum
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
set_option autoImplicit true
theorem memSplit {α:Type u} {x a:α} {l:List α} (h:x∈a::l) : x=a∨x∈l := by
  cases h with
  | head => exact .inl rfl
  | tail _ h => exact .inr h
theorem memMapped {α:Type u} {β:Type v} (s:α → β) {l:List α} {j:α} (h:j∈l) : s j∈l.map s := by
  induction h with
  | head l=>exact .head _
  | tail a _ ih=>exact .tail (s a) ih
theorem memPreimage {α:Type u} {β:Type v} (s:α → β) {l:List α} {x:β} (h:x∈l.map s) : ∃ j,j∈l ∧ x=s j := by
  induction l with
  | nil=>cases h
  | cons a l ih=>
    change x∈s a::l.map s at h
    cases memSplit h with
    | inl e=>exact ⟨a,.head l,e⟩
    | inr t=>obtain ⟨j,hj,e⟩:=ih t; exact ⟨j,.tail a hj,e⟩
theorem pairwiseMap {α:Type u} (s:α → Nat) {l:List α} (co:l.Pairwise (fun i j=>Nat.Coprime (s i) (s j))) : (l.map s).Pairwise Nat.Coprime := by
  induction co with
  | nil=>exact .nil
  | @cons a l h _ ih=>
    apply List.Pairwise.cons _ ih
    intro x hx
    obtain ⟨j,hj,e⟩:=memPreimage s hx
    exact e.symm ▸ h j hj
theorem memGet {α:Type u} {l:List α} {x:α} (h:x∈l) : ∃ i:Fin l.length,l.get i=x := by
  induction h with
  | head l=>exact ⟨⟨0,Nat.succ_pos _⟩,rfl⟩
  | tail a h ih=>
    obtain ⟨i,e⟩:=ih
    exact ⟨⟨i.val+1,Nat.succ_lt_succ i.isLt⟩,e⟩
theorem getMemClean {α:Type u} (l:List α) (i:Fin l.length) : l.get i∈l := by
  induction l with
  | nil=>exact False.elim (Nat.not_lt_zero _ i.isLt)
  | cons a l ih=>
    cases i with
    | mk n h=>
      cases n with
      | zero=>exact .head l
      | succ n=>exact .tail a (ih ⟨n,Nat.lt_of_succ_lt_succ h⟩)
theorem modEqMap {α:Type u} {a b:Nat} {s:α → Nat} {l:List α} (co:l.Pairwise (fun i j=>Nat.Coprime (s i) (s j))) :
    Nat.ModEq (prodNat (l.map s)) a b ↔ ∀ i∈l,Nat.ModEq (s i) a b := by
  have law := @CRTListPA.CRTListExact.modEqListProd a b (l.map s) (pairwiseMap s co)
  constructor
  · intro h j hj
    obtain ⟨i,e⟩:=memGet (memMapped s hj)
    have hm:=law.mp h i
    exact e ▸ hm
  · intro h
    apply law.mpr
    intro i
    obtain ⟨j,hj,e⟩:=memPreimage s (getMemClean (l.map s) i)
    exact e.symm ▸ h j hj
end CRTListPA.CRTGenericList
#print axioms CRTListPA.CRTGenericList.modEqMap
