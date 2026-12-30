import CompareTagExact
import Mathlib.Order.Monotone.Monovary
namespace Peanlib.CloudVariance
open Function Set Peanlib.CompareTagExact
universe u v w z
set_option linter.unusedSectionVars false
local instance (priority:=3000) cleanPartial {T:Type u} [l:LinearOrder T] : PartialOrder T := l.toPartialOrder
local instance (priority:=3000) cleanPre {T:Type u} [l:LinearOrder T] : Preorder T := l.toPartialOrder.toPreorder
local instance (priority:=3000) cleanLE {T:Type u} [l:LinearOrder T] : LE T := l.toPartialOrder.toPreorder.toLE
local instance (priority:=3000) cleanLT {T:Type u} [l:LinearOrder T] : LT T := l.toPartialOrder.toPreorder.toLT
local instance (priority:=3000) cleanDecLT {T:Type u} [l:LinearOrder T] : DecidableLT T := l.toDecidableLT
private theorem tri {T:Type u} [LinearOrder T] (a b:T) : a<b∨a=b∨b<a := by
  cases h:cmp a b with
  | lt=>exact Or.inl ((cmpLtIffCF a b).mp h)
  | eq=>exact Or.inr (Or.inl ((cmpEqIffCF a b).mp h))
  | gt=>exact Or.inr (Or.inr ((cmpGtIffCF a b).mp h))
private theorem leOfNoGT {T:Type u} [LinearOrder T] {a b:T} (h:¬b<a) : a≤b := by
  obtain e|e|e:=tri a b
  · exact e.le
  · exact le_of_eq e
  · exact False.elim (h e)
private theorem ltOfNoGE {T:Type u} [LinearOrder T] {a b:T} (h:¬b≤a) : a<b := by
  obtain e|e|e:=tri a b
  · exact e
  · exact False.elim (h (le_of_eq e.symm))
  · exact False.elim (h e.le)
private theorem monoReflect {T:Type u} {B:Type v} [LinearOrder T] [Preorder B] {g:T→B} {s:Set T} (hg:MonotoneOn g s) {i j:T} (hi:i∈s) (hj:j∈s) (h:g i<g j) : i<j :=
  ltOfNoGE (fun hji=>not_le_of_gt h (hg hj hi hji))
private theorem antiReflect {T:Type u} {B:Type v} [LinearOrder T] [Preorder B] {g:T→B} {s:Set T} (hg:AntitoneOn g s) {i j:T} (hi:i∈s) (hj:j∈s) (h:g i<g j) : j<i :=
  ltOfNoGE (fun hij=>not_le_of_gt h (hg hi hj hij))
variable {I:Type u} {A:Type v} {B:Type w} {C:Type z}
section Index
variable [Preorder A] [Preorder B] {f:I→A} {g:I→B} {s:Set I} [LinearOrder I]
theorem monoMono (hf:Monotone f) (hg:Monotone g) : Monovary f g := by
  intro i j h
  exact hf (le_of_lt (monoReflect (s:=Set.univ) (fun _ _ _ _ e=>hg e) trivial trivial h))
theorem monoAnti (hf:Monotone f) (hg:Antitone g) : Antivary f g := by
  intro i j h
  exact hf (le_of_lt (antiReflect (s:=Set.univ) (fun _ _ _ _ e=>hg e) trivial trivial h))
theorem antiAnti (hf:Antitone f) (hg:Antitone g) : Monovary f g := by
  intro i j h
  exact hf (le_of_lt (antiReflect (s:=Set.univ) (fun _ _ _ _ e=>hg e) trivial trivial h))
theorem antiMono (hf:Antitone f) (hg:Monotone g) : Antivary f g := by
  intro i j h
  exact hf (le_of_lt (monoReflect (s:=Set.univ) (fun _ _ _ _ e=>hg e) trivial trivial h))
theorem monoMonoOn (hf:MonotoneOn f s) (hg:MonotoneOn g s) : MonovaryOn f g s := by
  intro i hi j hj h
  exact hf hi hj (monoReflect hg hi hj h).le
theorem monoAntiOn (hf:MonotoneOn f s) (hg:AntitoneOn g s) : AntivaryOn f g s := by
  intro i hi j hj h
  exact hf hj hi (antiReflect hg hi hj h).le
theorem antiAntiOn (hf:AntitoneOn f s) (hg:AntitoneOn g s) : MonovaryOn f g s := by
  intro i hi j hj h
  exact hf hj hi (antiReflect hg hi hj h).le
theorem antiMonoOn (hf:AntitoneOn f s) (hg:MonotoneOn g s) : AntivaryOn f g s := by
  intro i hi j hj h
  exact hf hi hj (monoReflect hg hi hj h).le
end Index
section Compose
variable [Preorder A] [LinearOrder B] [Preorder C] {f:I→A} {g:I→B} {g':B→C} {s:Set I}
theorem composeMonoMono (h:MonovaryOn f g s) (hg:MonotoneOn g' (g '' s)) : MonovaryOn f (g' ∘ g) s := by
  intro i hi j hj e
  exact h hi hj (monoReflect hg ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ e)
theorem composeMonoAnti (h:MonovaryOn f g s) (hg:AntitoneOn g' (g '' s)) : AntivaryOn f (g' ∘ g) s := by
  intro i hi j hj e
  exact h hj hi (antiReflect hg ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ e)
theorem composeAntiMono (h:AntivaryOn f g s) (hg:MonotoneOn g' (g '' s)) : AntivaryOn f (g' ∘ g) s := by
  intro i hi j hj e
  exact h hi hj (monoReflect hg ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ e)
theorem composeAntiAnti (h:AntivaryOn f g s) (hg:AntitoneOn g' (g '' s)) : MonovaryOn f (g' ∘ g) s := by
  intro i hi j hj e
  exact h hj hi (antiReflect hg ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩ e)
end Compose
section Symm
variable [Preorder A] [LinearOrder B] {f:I→A} {g:I→B} {s:Set I}
theorem symmMono (h:Monovary f g) : Monovary g f := by
  intro i j e
  exact leOfNoGT (fun k=>not_le_of_gt e (h k))
theorem symmAnti (h:Antivary f g) : Antivary g f := by
  intro i j e
  exact leOfNoGT (fun k=>not_le_of_gt e (h k))
theorem symmMonoOn (h:MonovaryOn f g s) : MonovaryOn g f s := by
  intro i hi j hj e
  exact leOfNoGT (fun k=>not_le_of_gt e (h hj hi k))
theorem symmAntiOn (h:AntivaryOn f g s) : AntivaryOn g f s := by
  intro i hi j hj e
  exact leOfNoGT (fun k=>not_le_of_gt e (h hi hj k))
end Symm
section Comm
variable [LinearOrder A] [LinearOrder B] {f:I→A} {g:I→B} {s:Set I}
theorem commMono : Monovary f g↔Monovary g f := ⟨symmMono,symmMono⟩
theorem commAnti : Antivary f g↔Antivary g f := ⟨symmAnti,symmAnti⟩
theorem commMonoOn : MonovaryOn f g s↔MonovaryOn g f s := ⟨symmMonoOn,symmMonoOn⟩
theorem commAntiOn : AntivaryOn f g s↔AntivaryOn g f s := ⟨symmAntiOn,symmAntiOn⟩
end Comm
end Peanlib.CloudVariance
