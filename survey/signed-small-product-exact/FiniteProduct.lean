import SignedPairSemantics
namespace Peanlib.ScopeListSum

def finiteDisj {α : Type} (x : α) : List α → Prop
  | [] => False
  | [a] => x=a
  | a::b::l => x=a ∨ finiteDisj x (b::l)

theorem disjMem {α : Type} (x : α) (l : List α) : finiteDisj x l ↔ x∈l := by
  induction l with
  | nil => exact ⟨False.elim,fun h=>nomatch h⟩
  | cons a l ih =>
    cases l with
    | nil => exact ⟨fun h=>h.symm ▸ List.Mem.head [],fun h=>by cases h with | head => rfl | tail _ h => cases h⟩
    | cons b l =>
      constructor
      · intro h
        exact h.elim (fun e=>e.symm ▸ List.Mem.head _) (fun e=>List.Mem.tail a (ih.mp e))
      · intro h
        cases h with
        | head => exact .inl rfl
        | tail _ h => exact .inr (ih.mpr h)

def prod123 : List (Int×Int) := [(1,1),(-1,-1),(1,2),(2,1),(-1,-2),(-2,-1),(1,3),(3,1),(-1,-3),(-3,-1)]
def prod01234 : List (Int×Int) := [(0,0),(1,1),(-1,-1),(1,2),(2,1),(-1,-2),(-2,-1),(1,3),(3,1),(-1,-3),(-3,-1),(4,1),(1,4),(-4,-1),(-1,-4),(2,2),(-2,-2)]
def target123 : Prop := ∀ {a b : Int}, finiteDisj (a*b) [1,2,3] ↔ finiteDisj (a,b) prod123
def target01234 : Prop := ∀ {a b : Int}, (a=0↔b=0) → finiteDisj (a*b) [0,1,2,3,4] ↔ finiteDisj (a,b) prod01234
end Peanlib.ScopeListSum
