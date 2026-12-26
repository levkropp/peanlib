
namespace Peanlib.ScopeProdCompare
open Peanlib.SumBasicExact
universe u v
def ordCode : Ordering→Unit⊕(Unit⊕Unit)
  | .lt=>.inl ()
  | .eq=>.inr (.inl ())
  | .gt=>.inr (.inr ())
theorem ordCasesPA (cert:Cert) (o:Ordering) : o=.lt∨o=.eq∨o=.gt := by
  rcases caseTag cert (ordCode o) with ⟨p,e⟩|⟨p,e⟩
  · left
    cases o with
    | lt=>rfl
    | eq=>cases e
    | gt=>cases e
  · rcases caseTag cert p with ⟨q,hq⟩|⟨q,hq⟩ <;> subst p
    · right;left
      cases o with
      | lt=>cases e
      | eq=>rfl
      | gt=>cases e
    · right;right
      cases o with
      | lt=>cases e
      | eq=>cases e
      | gt=>rfl
def ordHasNotBit (m n:Nat) : Prop := Peanlib.ScopeListSum.cleanLand 1 (Nat.shiftRight m n)≠1
noncomputable def ordThenSparseCF {motive:Ordering→Sort u} (t:Ordering) (eq:motive Ordering.eq)
    (other:ordHasNotBit 2 t.ctorIdx→motive t) : motive t :=
  @Ordering.rec (fun t=>(ordHasNotBit 2 t.ctorIdx→motive t)→motive t)
    (fun o=>o (show ordHasNotBit 2 0 from by unfold ordHasNotBit;decide))
    (fun _=>eq)
    (fun o=>o (show ordHasNotBit 2 2 from by unfold ordHasNotBit;decide)) t other
noncomputable def ordThenCF (a b:Ordering) : Ordering := ordThenSparseCF (motive:=fun _=>Ordering) a b (fun _=>a)
open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let .ok true := Kernel.isDefEq env {} (mkConst ``Ordering.then) (mkConst ``ordThenCF) | throwError "native Ordering.then sparse matcher defeq failed"
theorem ordThenSwapPA (cert:Cert) (a b:Ordering) : (ordThenCF a b).swap=ordThenCF a.swap b.swap := by
  rcases ordCasesPA cert a with e|e|e <;> subst a <;> rfl
noncomputable def prodLexCmp {α:Type u} {β:Type v} (f:α→α→Ordering) (g:β→β→Ordering) (p q:α×β) : Ordering :=
  ordThenCF (f p.1 q.1) (g p.2 q.2)
theorem cmpLexOrientedPA (cert:Cert) {α:Type u} {β:Type v} (f:α→α→Ordering) (g:β→β→Ordering)
    [Std.OrientedCmp f] [Std.OrientedCmp g] : Std.OrientedCmp (prodLexCmp f g) := by
  constructor
  intro p q
  have h1:f p.1 q.1=(f q.1 p.1).swap:=Std.OrientedCmp.eq_swap
  have h2:g p.2 q.2=(g q.2 p.2).swap:=Std.OrientedCmp.eq_swap
  unfold prodLexCmp
  rw [h1,h2,ordThenSwapPA cert]
end Peanlib.ScopeProdCompare
