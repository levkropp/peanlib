
namespace Peanlib.ScopeListSum
universe u v
theorem piTailCF {ι:Type u} (i j:ι) (l:List ι) (h:j∈i::l) (hn:j≠i) : j∈l := by
  cases h with
  | head=>exact False.elim (hn rfl)
  | tail _ h=>exact h
def piConsCF {ι:Type u} [DecidableEq ι] {α:ι→Sort v} (i:ι) (l:List ι) (a:α i) (f:∀ j∈l,α j) (j:ι) (hj:j∈i::l) : α j :=
  if h:j=i then h.symm.rec a else f j (piTailCF i j l hj h)
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst ``List.Pi.cons [Level.zero,Level.succ Level.zero]) (mkConst ``piConsCF [Level.zero,Level.succ Level.zero]) | throwError "native dependent List.Pi.cons defeq failed"
theorem piConsRelPA {ι:Type u} [DecidableEq ι] {α:ι→Sort v} {i:ι} {l:List ι} {r:⦃i:ι⦄→α i→α i→Prop}
    {a₁ a₂:α i} {f₁ f₂:∀ j∈l,α j} (shift:VecShift) (unshift:VecUnshift) (zero:VecZero)
    (ha:r a₁ a₂) (hf:∀ j (hj:j∈l),r (f₁ j hj) (f₂ j hj)) (j:ι) (hj:j∈i::l) :
    r (piConsCF i l a₁ f₁ j hj) (piConsCF i l a₂ f₂ j hj) := by
  by_cases e:j=i
  · subst j
    rw [piConsCF,piConsCF,dif_pos rfl,dif_pos rfl]
    exact ha
  · have htail:j∈l:=((basicConsMemPA shift unshift zero j i l).mp hj).resolve_left e
    rw [piConsCF,piConsCF,dif_neg e,dif_neg e]
    exact hf j htail
end Peanlib.ScopeListSum
