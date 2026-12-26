import ClosureSubst
import Unread
namespace RustEval
open Lean4Lean RustApp
set_option maxHeartbeats 8000000

def AgreeOn (e : VExpr) (a b : PartialEnv) : Prop :=
  ∀ i, readsV e i=true→lookup a i=lookup b i

theorem under_lookup (env : PartialEnv) (i : Nat) :
    lookup (under env) (i+1)=(lookup env i).map VExpr.lift := by
  simp only [lookup,under,List.getElem?_cons_succ,liftEnv,List.getElem?_map]
  cases h : env[i]? <;> simp [h]

theorem under_zero (env : PartialEnv) : lookup (under env) 0=some (.bvar 0) := rfl

theorem under_agree (d body : VExpr) (a b : PartialEnv)
    (h : ∀ i, (readsV d i || readsV body (i+1))=true→lookup a i=lookup b i) :
    AgreeOn body (under a) (under b) := by
  intro i hi
  cases i with
  | zero => simp [under_zero]
  | succ j =>
    rw [under_lookup,under_lookup,h j (by simp [hi])]

theorem eval_trim_agree (e : VExpr) (a b : PartialEnv) (h : AgreeOn e a b) :
    evalReadback a e=evalReadback b e := by
  induction e generalizing a b with
  | bvar i => exact h _ (by simp [readsV])
  | sort | const => rfl
  | app f x hf hx =>
    have ef := hf a b (fun i hi=>h i (by simp [readsV,hi]))
    have ex := hx a b (fun i hi=>h i (by simp [readsV,hi]))
    simp [evalReadback,ef,ex]
  | lam d body hd hb | forallE d body hd hb =>
    have ed := hd a b (fun i hi=>h i (by simp [readsV,hi]))
    have eb := hb (under a) (under b) (under_agree d body a b h)
    simp [evalReadback,ed,eb]

/-- Trimming keeps exact read slots, substitutes unread for the rest, and
drops all slots above k. This is the semantic frame content, not physical
arena publication. -/
def trim (mask : Nat→Bool) (env : PartialEnv) (k : Nat) : PartialEnv :=
  (List.range k).map fun i=>if mask i then lookup env i else none

theorem trim_lookup (mask : Nat→Bool) (env : PartialEnv) (k i : Nat) (h : i<k) :
    lookup (trim mask env k) i=(if mask i then lookup env i else none) := by
  simp [lookup,trim,List.getElem?_range,h]

theorem trim_exact (e : VExpr) (env : PartialEnv) (k : Nat) (mask : Nat→Bool)
    (bound : ∀ i,readsV e i=true→i<k)
    (read : ∀ i,readsV e i=true→mask i=true) :
    evalReadback (trim mask env k) e=evalReadback env e := by
  apply eval_trim_agree
  intro i hi
  rw [trim_lookup _ _ _ _ (bound i hi),read i hi,if_pos rfl]

/-- Exact support/range permit an empty closure environment for a closed
term; even partial malformed ambient environments cannot alter its readback. -/
theorem trim_closed (e : VExpr) (env : PartialEnv) (closed : ∀ i,readsV e i=false) :
    evalReadback [] e=evalReadback env e := by
  apply eval_trim_agree
  intro i hi
  rw [closed i] at hi
  cases hi

#print axioms under_lookup
#print axioms under_zero
#print axioms under_agree
#print axioms eval_trim_agree
#print axioms trim_lookup
#print axioms trim_exact
#print axioms trim_closed
end RustEval
