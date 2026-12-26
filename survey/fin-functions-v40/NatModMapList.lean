import NatModList
namespace Peanlib.NatModMapList
open Peanlib.NatModList
theorem mapOrigin {α:Type u} (f:α→Nat) (l:List α) (x:Nat) (h:x∈l.map f) :
    ∃ a, a∈l ∧ f a=x := by
  induction l with
  | nil => nomatch h
  | cons a l ih =>
    change x∈f a::l.map f at h
    cases h with
    | head => exact ⟨a,List.Mem.head _,rfl⟩
    | tail _ hh =>
      obtain ⟨i,hi,e⟩ := ih hh
      exact ⟨i,List.Mem.tail a hi,e⟩
theorem sumMapZero (cert:Cert) {α:Type u} (m:Nat) (l:List α) (f:α→Nat)
    (h:∀x∈l,Nat.ModEq m (f x) 0) : Nat.ModEq m (sumNat (l.map f)) 0 := by
  apply sumMod cert m (l.map f)
  intro x hx
  obtain ⟨a,ha,e⟩ := mapOrigin f l x hx
  exact Eq.mp (congrArg (fun z=>Nat.ModEq m z 0) e) (h a ha)
theorem prodMapOne (cert:Cert) {α:Type u} (m:Nat) (l:List α) (f:α→Nat)
    (h:∀x∈l,Nat.ModEq m (f x) 1) : Nat.ModEq m (prodNat (l.map f)) 1 := by
  apply prodMod cert m (l.map f)
  intro x hx
  obtain ⟨a,ha,e⟩ := mapOrigin f l x hx
  exact Eq.mp (congrArg (fun z=>Nat.ModEq m z 1) e) (h a ha)
end Peanlib.NatModMapList
#print axioms Peanlib.NatModMapList.mapOrigin
#print axioms Peanlib.NatModMapList.sumMapZero
#print axioms Peanlib.NatModMapList.prodMapOne
