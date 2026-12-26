import SameSource
import Trim
namespace RustSame
open Lean4Lean RustApp RustEval
set_option maxHeartbeats 8000000
/-- Independent full structural same comparison for supported VExpr syntax.
Native view carries alpha-erased de Bruijn indices and complete leaf payload.
The source arg-before-head order is preserved. Unsupported native shapes
have no VExpr interpretation and must be rejected before this comparison. -/
def sameTerm : VExpr→VExpr→Bool
  | .bvar i,.bvar j => i==j
  | .sort l,.sort m => decide (l=m)
  | .const n ls,.const m ms => decide (n=m ∧ ls=ms)
  | .app f a,.app g b => sameTerm a b && sameTerm f g
  | .lam d b,.lam e c => sameTerm d e && sameTerm b c
  | .forallE d b,.forallE e c => sameTerm d e && sameTerm b c
  | _,_ => false

theorem same_term_eq (a b : VExpr) : sameTerm a b=true ↔ a=b := by
  induction a generalizing b <;> cases b <;> simp_all [sameTerm,and_comm]

def readSame (a b : VExpr) : Bool :=
  if parseApp ExactSame.termRust SameGrammar.termRust &&
    parseApp ExactSame.partsRust SameGrammar.partsRust &&
    parseApp ExactSame.atRust SameGrammar.atRust &&
    parseApp ExactSame.underRust SameGrammar.underRust then sameTerm a b else false

theorem read_same_exact (a b : VExpr) : readSame a b=true ↔ a=b := by
  simp [readSame,source_same_term,source_same_parts,source_same_at,source_same_under,same_term_eq]

/-- Shared binder opening in the agreed independently read-back context:
 exact equality of bodies after opening is independent of original names.
 A source shortcut instead needs exact semantic key equality. -/
theorem opened_bodies_equal (e f : VExpr) (envA envB : PartialEnv) (σ : VExpr.Subst)
    (hA : Agrees envA σ) (hB : Agrees envB σ)
    (outA outB : VExpr)
    (ra : evalReadback (under envA) e=some outA)
    (rb : evalReadback (under envB) f=some outB)
    (h : readSame outA outB=true) :
    e.subst σ.lift=f.subst σ.lift := by
  have ha := eval_readback_sound _ _ _ _ (under_agrees _ _ hA) ra
  have hb := eval_readback_sound _ _ _ _ (under_agrees _ _ hB) rb
  rw [ha,hb]
  exact (read_same_exact _ _).mp h

/-- A successful same-term comparison under closed capture readback may be
composed independently, regardless of physical closure layout. -/
theorem read_same_under_inst (e f x : VExpr) (envA envB : PartialEnv) (σ : VExpr.Subst)
    (hA : Agrees envA σ) (hB : Agrees envB σ)
    (a b : VExpr) (ra : evalReadback (under envA) e=some a)
    (rb : evalReadback (under envB) f=some b) (hs : readSame a b=true) :
    e.subst (σ.cons x)=f.subst (σ.cons x) := by
  rw [←closure_push_inst e x σ,←closure_push_inst f x σ,opened_bodies_equal _ _ _ _ _ hA hB _ _ ra rb hs]

#print axioms same_term_eq
#print axioms read_same_exact
#print axioms opened_bodies_equal
#print axioms read_same_under_inst
end RustSame
