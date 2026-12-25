import TraceChecker
open Lean4Lean CompactDependent SleanTrace
namespace TraceTests
def sig : REnv := fun _ => none
def env : VEnv := eraseEnv sig
theorem incl : eraseEnv sig ≤ env := by constructor <;> intros <;> assumption
theorem ord : env.Ordered := by exact .empty
def auth : Authority env 0 := ⟨#[]⟩
def A : RExpr := .sort (.succ .zero)
def p : RExpr := .sort .zero
def v : RExpr := .bvar 0
def body : J := ⟨[A],v,v,A⟩
def argument : J := ⟨[],p,p,A⟩
def result : J := ⟨[],.app (.lam A v) p,p,A⟩
def rows : List Row :=
  [⟨.leaf [A] v,body⟩,⟨.leaf [] p,argument⟩,⟨.beta 0 1,result⟩]
def accepted (rows : List Row) (expected : J) : Bool :=
  (verify sig env 0 incl ord auth rows expected).isSome
example : accepted rows result = true := by decide
example : accepted [⟨.leaf [A] v,body⟩,⟨.leaf [] p,argument⟩,⟨.beta 1 0,result⟩] result = false := by decide
example : accepted [⟨.leaf [A] v,body⟩,⟨.leaf [] p,argument⟩,⟨.beta 0 2,result⟩] result = false := by decide
example : accepted rows ⟨[A],result.lhs,result.rhs,A⟩ = false := by decide
example : accepted rows ⟨[],result.lhs,result.rhs,p⟩ = false := by decide
example : accepted [⟨.authority 0,result⟩] result = false := by decide
example : accepted [⟨.leaf [A] v,⟨[],v,v,A⟩⟩] body = false := by decide
example : accepted [⟨.leaf [] v,⟨[],v,v,A⟩⟩] body = false := by decide
theorem checked_beta : Holds env 0 result := verify_sound (sig:=sig) (incl:=incl) (ord:=ord) (auth:=auth) (rows:=rows) (by decide)
#print axioms checked_beta
end TraceTests