import SemanticBridge
import ActualDelta
import Lean
open Lean Lean4Lean CompactDependent RestrictedDependent TypedConversion TypedIota
namespace NatIotaAuthority

def nty : RExpr := .const `Nat []
def z : RExpr := .const `Nat.zero []
def sc (n:RExpr) : RExpr := .app (.const `Nat.succ []) n
def ap (f:RExpr) (a:List RExpr) : RExpr := SleanIota.apps f a
def rec (m z s n:RExpr) : RExpr := ap (.const `Nat.rec [.param 0]) [m,z,s,n]
def motive : RExpr := .pi nty (.sort (.param 0))
def zeroTy : RExpr := .app (.bvar 0) z
def stepTy : RExpr := .pi nty (.pi (.app (.bvar 2) (.bvar 0)) (.app (.bvar 3) (sc (.bvar 1))))
def close (body:RExpr) : RExpr := .lam motive (.lam zeroTy (.lam stepTy body))
def closeTy (body:RExpr) : RExpr := .pi motive (.pi zeroTy (.pi stepTy body))
def recTy := closeTy (.pi nty (.app (.bvar 3) (.bvar 0)))

def rz : TypedIota.Rule := ⟨1,closeTy (.app (.bvar 2) z),
    close (rec (.bvar 2) (.bvar 1) (.bvar 0) z),close (.bvar 1)⟩
def rs : TypedIota.Rule := ⟨1,closeTy (.pi nty (.app (.bvar 3) (sc (.bvar 0)))),
    close (.lam nty (rec (.bvar 3) (.bvar 2) (.bvar 1) (sc (.bvar 0)))),
    close (.lam nty (ap (.bvar 1) [.bvar 0,rec (.bvar 3) (.bvar 2) (.bvar 1) (.bvar 0)]))⟩
def rules := [rz,rs]
def decls : List (Name×RConstant) :=
  [(`Nat,⟨0,.sort (.succ .zero)⟩),(`Nat.zero,⟨0,nty⟩),
   (`Nat.succ,⟨0,.pi nty nty⟩),(`Nat.rec,⟨1,recTy⟩)] ++ ProbeAuthority.decls
def checked : SleanCheckedSig.CheckedSig := (SleanCheckedSig.build decls SleanCheckedSig.initial).getD SleanCheckedSig.initial
theorem built : (SleanCheckedSig.build decls SleanCheckedSig.initial).isSome=true := by decide +kernel
def C : CheckEnv := ⟨checked.sig,fun _=>none⟩
def env := withRules C rules

-- Exact official stock signature and actual raw RecursorVal equation RHS;
-- independent kernel defeq of complete closed lambda equations.
run_cmd do
  let e ← getEnv
  for (n,c) in decls do
    let some d:=e.find? n | throwError "missing {n}"
    unless d.levelParams.length=c.uvars ∧ DeltaAuthority.exprRead d.levelParams d.type=some (erase c.type) do
      throwError "stock signature mismatch {n}"
    unless (←collectAxioms n).isEmpty do throwError "stock axiom dependency {n}"
    logInfo m!"{n}: exact stock raw signature, zero axioms"
  let some (.recInfo r):=e.find? `Nat.rec | throwError "missing stock recursor"
  unless !r.k && !r.isUnsafe && r.numParams==0 && r.numIndices==0 &&
      r.numMotives==1 && r.numMinors==2 && r.rules.length==2 do throwError "stock recursor metadata mismatch"
  for (n,fields,q,i) in [(`Nat.zero,0,rz,0),(`Nat.succ,1,rs,1)] do
    let some rule:=r.rules[i]? | throwError "missing stock rule"
    unless rule.ctor==n && rule.nfields==fields do throwError "stock rule metadata mismatch"
    unless DeltaAuthority.exprRead r.levelParams rule.rhs=some (erase q.rhs) do throwError "exact recursor RHS mismatch {n}"
    let l:=ProbeAuthority.rawExpr r.levelParams (erase q.lhs)
    let rr:=ProbeAuthority.rawExpr r.levelParams (erase q.rhs)
    let ty:=ProbeAuthority.rawExpr r.levelParams (erase q.type)
    let .ok lt:=Kernel.check e {} l | throwError "raw selected LHS failed stock type check"
    let .ok rt:=Kernel.check e {} rr | throwError "raw RHS failed stock type check"
    let .ok true:=Kernel.isDefEq e {} lt ty | throwError "selected LHS type mismatch"
    let .ok true:=Kernel.isDefEq e {} rt ty | throwError "raw RHS type mismatch"
    let some (.ctorInfo ctor):=e.find? n | throwError "stock ctor metadata absent"
    unless ctor.numParams==r.numParams && ctor.numFields==rule.nfields && ctor.induct==`Nat do
      throwError "stock constructor arity/inductive mismatch"
    let .ok true:=Kernel.isDefEq e {} l rr | throwError "stock closed equation rejected {n}"
    logInfo m!"{n}: exact stock raw RHS, closed full dependent iota equation kernel-defeq"
  unless (←collectAxioms `Eq.rec).isEmpty do throwError "Eq.rec stock dependency"

#print axioms built
end NatIotaAuthority