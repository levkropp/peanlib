import TypedUnit
import ProbeAuthority
import Lean
open Lean Lean4Lean RestrictedDependent CompactDependent SleanCheckedSig
namespace DeltaAuthority
def unitTy : RExpr := .sort (.succ .zero)
def idTy : RExpr := .pi (.sort (.param 0)) (.pi (.bvar 0) (.bvar 1))
def idBody : RExpr := .lam (.sort (.param 0)) (.lam (.bvar 0) (.bvar 0))
def decls : List (Name×RConstant) :=
  [(`PUnit,⟨1,.sort (.param 0)⟩),(`Unit,⟨0,unitTy⟩),(`id,⟨1,idTy⟩)] ++ ProbeAuthority.decls
def checked : CheckedSig := (build decls initial).getD initial
theorem built : (build decls initial).isSome=true := by decide +kernel
def base : VEnv := eraseEnv checked.sig
def unitDelta : VDefEq := ⟨0,.const `Unit [],TypedUnit.carrier,erase unitTy⟩
def idDelta : VDefEq := ⟨1,.const `id [.param 0],erase idBody,erase idTy⟩

theorem wfEq (d:VDefEq)
    (hl:infer base d.uvars [] d.lhs=some d.type)
    (hr:infer base d.uvars [] d.rhs=some d.type) : d.WF base :=
  ⟨infer_sound hl,infer_sound hr⟩
theorem unitWF : unitDelta.WF base := wfEq _ (by decide +kernel) (by decide +kernel)
theorem idWF : idDelta.WF base := wfEq _ (by decide +kernel) (by decide +kernel)
theorem singletonWF : TypedUnit.equation.WF base := wfEq _ (by decide +kernel) (by decide +kernel)
def e1 := base.addDefEq unitDelta
def e2 := e1.addDefEq idDelta
def env := e2.addDefEq TypedUnit.equation
theorem e1ord : e1.Ordered := .defeq checked.ordered unitWF
theorem wf_mono {a b:VEnv} {d:VDefEq} (h:a≤b) (w:d.WF a) : d.WF b := ⟨w.1.mono h,w.2.mono h⟩
theorem e2ord : e2.Ordered := .defeq e1ord (wf_mono VEnv.addDefEq_le idWF)
theorem ordered : env.Ordered := .defeq e2ord (wf_mono (VEnv.LE.trans VEnv.addDefEq_le VEnv.addDefEq_le) singletonWF)
def deltaAuth : TypedLazy.Authority env := fun n =>
  if h:n=`Unit then some ⟨unitDelta,by subst n;rfl,Or.inr (Or.inr (Or.inl rfl))⟩
  else if h:n=`id then some ⟨idDelta,by subst n;rfl,Or.inr (Or.inl rfl)⟩
  else none
theorem unitAuth : TypedUnit.Authority env :=
  ⟨Or.inl rfl,by decide +kernel,ordered⟩

-- Exact public stock declarations and values; independent official kernel
-- validates the closed singleton definitional-equality equation directly.

def levelRead (ps:List Name) : Lean.Level → Option VLevel
 | .zero=>some .zero
 | .succ l=>return .succ (←levelRead ps l)
 | .max a b=>return .max (←levelRead ps a) (←levelRead ps b)
 | .imax a b=>return .imax (←levelRead ps a) (←levelRead ps b)
 | .param n=>return .param (←ps.findIdx? (·==n))
 | _=>none

def exprRead (ps:List Name) : Lean.Expr → Option VExpr
 | .bvar i=>some (.bvar i)
 | .sort l=>return .sort (←levelRead ps l)
 | .const n ls=>return .const n (←ls.mapM (levelRead ps))
 | .app x y=>return .app (←exprRead ps x) (←exprRead ps y)
 | .lam _ A B _=>return .lam (←exprRead ps A) (←exprRead ps B)
 | .forallE _ A B _=>return .forallE (←exprRead ps A) (←exprRead ps B)
 | _=>none

run_cmd do
  let e ← getEnv
  for (n,c) in decls do
    let some d:=e.find? n | throwError "missing {n}"
    unless exprRead d.levelParams d.type=some (erase c.type) do throwError "stock raw erased type mismatch {n}"
    unless d.levelParams.length=c.uvars do throwError "wrong arity {n}"
    let .ok true:=Kernel.isDefEq e {} (ProbeAuthority.rawExpr d.levelParams (erase c.type)) d.type | throwError "stock type mismatch {n}"
    unless (←collectAxioms n).isEmpty do throwError "stock axiom dependency {n}"
    logInfo m!"{n}: exact stock signature and zero axioms"
  for (n,q) in [(`Unit,unitDelta),(`id,idDelta)] do
    let some (.defnInfo d):=e.find? n | throwError "missing definition {n}"
    let .ok true:=Kernel.isDefEq e {} (ProbeAuthority.rawExpr d.levelParams q.rhs) d.value | throwError "definition mismatch {n}"
    unless exprRead d.levelParams d.value=some q.rhs do throwError "exact stock raw erased RHS mismatch {n}"
    logInfo m!"{n}: exact authorized definition RHS (stock kernel defeq)"
  let .ok true:=Kernel.isDefEq e {} (ProbeAuthority.rawExpr [] TypedUnit.lhs) (ProbeAuthority.rawExpr [] TypedUnit.rhs) |
    throwError "singleton equation failed stock conversion"
  let some (.inductInfo i):=e.find? `PUnit | throwError "missing PUnit metadata"
  let some (.ctorInfo c):=e.find? `PUnit.unit | throwError "missing PUnit ctor"
  unless !i.isRec && i.numIndices==0 && i.ctors==[`PUnit.unit] &&
    c.induct==`PUnit && c.numFields==0 do throwError "stock structure_ctor metadata mismatch"
  logInfo "PUnit exact stock structure_ctor: one nonrecursive constructor, no indices, no fields"
  for n in [`PUnit.unit,`PUnit.rec,`Eq.rec] do
    unless (←collectAxioms n).isEmpty do throwError "stock group axiom dependency {n}"
  logInfo "exact closed PUnit singleton lambda law: stock kernel defeq; complete PUnit/Eq group zero axioms"

#print axioms built
#print axioms ordered
#print axioms deltaAuth
#print axioms unitAuth
end DeltaAuthority