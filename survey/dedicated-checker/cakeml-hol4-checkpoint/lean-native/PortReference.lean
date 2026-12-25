import Replay
namespace PAReference
open Peanis
/-- Reference specialization intentionally matches the HOL4 PA-only port branches, including
set-valued syntax but no set generalization, specification, comprehension proofs. -/
def checkPa (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => a.firstOrder && checkPa (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => a.firstOrder && checkPa Γ (.imp a goal) f && checkPa Γ a x
  | .dne d => checkPa Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => checkPa (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS _ => false
  | .specN p t d => p.firstOrder && decide (goal = p.atN t) && checkPa Γ (.allN p) d
  | .specS .. => false
  | .subst p a b e d => p.firstOrder && decide (goal = p.atN b) &&
      checkPa Γ (.eq a b) e && checkPa Γ (p.atN a) d
  | .ind p => p.firstOrder && p.arith && decide (goal = p.inductionAx)
  | .comp _ => false
termination_by structural d => d
def acceptPa (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && goal.firstOrder && checkPa [] goal d

theorem check_exact (Γ : List Form) (goal : Form) (d : Proof) :
    checkPa Γ goal d = check .pa Γ goal d := by
  induction d generalizing Γ goal with
  | hole | hyp | law | specS | ind | comp => rfl
  | intro d ih =>
      cases goal with
      | imp a b =>
        exact congrArg (fun x : Bool => a.firstOrder && x) (ih (a::Γ) b)
      | bot | eq | mem | allN | allS => rfl
  | app a f x ihf ihx =>
      change (a.firstOrder && checkPa Γ (.imp a goal) f && checkPa Γ a x) =
        (a.firstOrder && check .pa Γ (.imp a goal) f && check .pa Γ a x)
      exact Eq.trans
        (congrArg (fun z : Bool => a.firstOrder && z && checkPa Γ a x) (ihf Γ (.imp a goal)))
        (congrArg (fun z : Bool => a.firstOrder && check .pa Γ (.imp a goal) f && z) (ihx Γ a))
  | dne d ih => exact ih Γ goal.neg.neg
  | genN d ih =>
      cases goal with
      | allN p => exact ih (Γ.map Form.upN) p
      | bot | eq | mem | imp | allS => rfl
  | genS d ih => cases goal <;> rfl
  | specN p t d ih =>
      change (p.firstOrder && decide (goal = p.atN t) && checkPa Γ (.allN p) d) =
        (p.firstOrder && decide (goal = p.atN t) && check .pa Γ (.allN p) d)
      exact congrArg (fun z : Bool => p.firstOrder && decide (goal = p.atN t) && z) (ih Γ (.allN p))
  | subst p a b e d ihe ihd =>
      change (p.firstOrder && decide (goal = p.atN b) &&
        checkPa Γ (.eq a b) e && checkPa Γ (p.atN a) d) =
        (p.firstOrder && decide (goal = p.atN b) &&
        check .pa Γ (.eq a b) e && check .pa Γ (p.atN a) d)
      exact Eq.trans
        (congrArg (fun z : Bool => p.firstOrder && decide (goal = p.atN b) && z && checkPa Γ (p.atN a) d) (ihe Γ (.eq a b)))
        (congrArg (fun z : Bool => p.firstOrder && decide (goal = p.atN b) && check .pa Γ (.eq a b) e && z) (ihd Γ (p.atN a)))
theorem accept_exact (p : Form) (d : Proof) : acceptPa p d = accept .pa p d :=
  congrArg (fun x : Bool => p.scoped 0 0 && p.firstOrder && x) (check_exact [] p d)
theorem derivable_of_accept (p : Form) (d : Proof) (h : acceptPa p d = true) :
    Derives .pa [] p := by
  exact (accept_iff.mp ⟨d, Eq.mp (congrArg (fun b : Bool => b = true) (accept_exact p d)) h⟩).2.2
#print axioms check_exact
#print axioms accept_exact
#print axioms derivable_of_accept
end PAReference
