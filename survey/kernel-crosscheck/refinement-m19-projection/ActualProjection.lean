import Replay
import Lean
open Lean Peanis
set_option maxHeartbeats 0
namespace ActualProjection
theorem subNum :
  (fun (n : Nat → Peanis.Term) (s : Nat → Nat) => Sub.num ⟨n,s⟩) =
  (fun n _ => n) := rfl
theorem subSet :
  (fun (n : Nat → Peanis.Term) (s : Nat → Nat) => Sub.set ⟨n,s⟩) =
  (fun _ s => s) := rfl
universe u v
theorem prodFst :
  (fun (A : Type u) (B : Type v) (a:A) (b:B) => Prod.fst (a,b)) =
  (fun _ _ a _ => a) := rfl
theorem prodSnd :
  (fun (A : Type u) (B : Type v) (a:A) (b:B) => Prod.snd (a,b)) =
  (fun _ _ _ b => b) := rfl
theorem sigmaFst :
  (fun (A : Type u) (B : A → Type v) (a:A) (b:B a) => Sigma.fst (⟨a,b⟩ : Sigma B)) =
  (fun _ _ a _ => a) := rfl
theorem sigmaSnd :
  (fun (A : Type u) (B : A → Type v) (a:A) (b:B a) => Sigma.snd (⟨a,b⟩ : Sigma B)) =
  (fun _ _ _ b => b) := rfl
theorem andLeft :
  (fun (A B : Prop) (a:A) (b:B) => And.left ⟨a,b⟩) =
  (fun _ _ a _ => a) := rfl
theorem andRight :
  (fun (A B : Prop) (a:A) (b:B) => And.right ⟨a,b⟩) =
  (fun _ _ _ b => b) := rfl

def splitLam : Expr → List (Name × Expr × BinderInfo) × Expr
  | .lam n t b bi => let (bs,r) := splitLam b; ((n,t,bi)::bs,r)
  | e => ([],e)
def close (bs : List (Name × Expr × BinderInfo)) (body : Expr) : Expr :=
  bs.foldr (fun (n,t,bi) b => .lam n t b bi) body

run_cmd do
  let env ← getEnv
  for (s,c,ix,n) in [(``Peanis.Sub,``Peanis.Sub.mk,0,``subNum),(``Peanis.Sub,``Peanis.Sub.mk,1,``subSet),
      (``Prod,``Prod.mk,0,``prodFst),(``Prod,``Prod.mk,1,``prodSnd),
      (``Sigma,``Sigma.mk,0,``sigmaFst),(``Sigma,``Sigma.mk,1,``sigmaSnd),
      (``And,``And.intro,0,``andLeft),(``And,``And.intro,1,``andRight)] do
    let some (.inductInfo iv) := env.find? s | throwError "inductive absent"
    let some (.ctorInfo cv) := env.find? c | throwError "constructor absent"
    let some th := env.find? n | throwError "rule absent {n}"
    unless iv.ctors == [c] && cv.induct == s && iv.numParams == cv.numParams && ix < cv.numFields do
      throwError "invalid source constructor metadata"
    let #[ty,lhs,rhs] := th.type.getAppArgs | throwError "expected equality"
    let (bs, _) := splitLam lhs
    let total := cv.numParams+cv.numFields
    unless bs.length == total do throwError "binder/constructor arity mismatch"
    let ls := th.levelParams.map Level.param
    unless ls.length == cv.levelParams.length do throwError "universe arity mismatch"
    let args := (List.range total).map fun i => Expr.bvar (total-1-i)
    let major := mkAppN (.const c ls) args.toArray
    let raw := close bs (.proj s ix major)
    let some field := args[cv.numParams+ix]? | throwError "selected field absent"
    let picked := close bs field
    let .ok rawTy := Kernel.check env {} raw | throwError "stock primitive projection rejected {n}"
    let .ok pickedTy := Kernel.check env {} picked | throwError "stock selected field rejected {n}"
    let .ok true := Kernel.isDefEq env {} rawTy ty | throwError "raw type mismatch {n}"
    let .ok true := Kernel.isDefEq env {} pickedTy ty | throwError "field type mismatch {n}"
    let .ok true := Kernel.isDefEq env {} raw lhs | throwError "raw projection mismatch {n}"
    let .ok true := Kernel.isDefEq env {} picked rhs | throwError "field mismatch {n}"
    unless (← collectAxioms n).isEmpty do throwError "axiom dependency {n}"
    logInfo m!"{n}: raw .proj + exact source args[{cv.numParams+ix}] and dependent type checked; zero axioms"
end ActualProjection