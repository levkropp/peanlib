import OrderedGen
namespace RustQuot
open Lean4Lean RustRec RustApp RestrictedDependent
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

def u : VLevel := .param 0
def v : VLevel := .param 1
def su : VExpr := .sort u
def sv : VExpr := .sort v
def prop : VExpr := .sort .zero
def b := VExpr.bvar
def pi := VExpr.forallE
def relTy (k : Nat) : VExpr := pi (b k) (pi (b (k+1)) prop)
def eqType : VExpr := pi su (relTy 0)
def eqReflType : VExpr := pi su (pi (b 0) (apps (.const `Eq [u]) [b 1,b 0,b 0]))
def quotType : VExpr := pi su (pi (relTy 0) su)
def quotCtorType : VExpr := pi su (pi (relTy 0) (pi (b 1) (apps (.const `Quot [u]) [b 2,b 1])))
def liftFunType : VExpr := pi (b 2) (b 1)
def sanityType : VExpr :=
  pi (b 3) (pi (b 4)
    (pi (apps (b 4) [b 1,b 0])
      (apps (.const `Eq [v]) [b 4,.app (b 3) (b 2),.app (b 3) (b 1)])))
def quotLiftType : VExpr :=
  pi su (pi (relTy 0) (pi sv (pi liftFunType (pi sanityType
    (pi (apps (.const `Quot [u]) [b 4,b 3]) (b 3))))))
def indMotive : VExpr := pi (apps (.const `Quot [u]) [b 1,b 0]) prop
def indMinor : VExpr := pi (b 2) (.app (b 1) (apps (.const `Quot.mk [u]) [b 3,b 2,b 0]))
def quotIndType : VExpr :=
  pi su (pi (relTy 0) (pi indMotive (pi indMinor
    (pi (apps (.const `Quot [u]) [b 3,b 2]) (.app (b 2) (b 0))))))

def quotSignatures : List (Name × VConstant) :=
  [(`Eq,⟨1,eqType⟩),(`Eq.refl,⟨1,eqReflType⟩),(`Quot,⟨1,quotType⟩),
   (`Quot.mk,⟨1,quotCtorType⟩),(`Quot.lift,⟨2,quotLiftType⟩),(`Quot.ind,⟨1,quotIndType⟩)]
def liftPrefix : List VExpr := [su,relTy 0,sv,liftFunType,sanityType,b 4]
def indPrefix : List VExpr := [su,relTy 0,indMotive,indMinor,b 3]
def liftLhs : VExpr := apps (.const `Quot.lift [u,v])
  [b 5,b 4,b 3,b 2,b 1,apps (.const `Quot.mk [u]) [b 5,b 4,b 0]]
def liftRhs : VExpr := .app (b 2) (b 0)
def liftResult : VExpr := b 3
def indLhs : VExpr := apps (.const `Quot.ind [u])
  [b 4,b 3,b 2,b 1,apps (.const `Quot.mk [u]) [b 4,b 3,b 0]]
def indRhs : VExpr := .app (b 1) (b 0)
def indResult : VExpr := .app (b 2) (apps (.const `Quot.mk [u]) [b 4,b 3,b 0])
def liftSchema : VDefEq :=
  ⟨2,wrapLam liftPrefix liftLhs,wrapLam liftPrefix liftRhs,wrapPi liftPrefix liftResult⟩
def indSchema : VDefEq :=
  ⟨1,wrapLam indPrefix indLhs,wrapLam indPrefix indRhs,wrapPi indPrefix indResult⟩

def checkedQuot : Option VEnv := do
  let e ← checkedSignatures VEnv.empty quotSignatures
  checkedRules e [liftSchema,indSchema]

theorem checked_quot_ordered (env : VEnv) (h : checkedQuot=some env) : env.Ordered := by
  unfold checkedQuot at h
  change ((checkedSignatures VEnv.empty quotSignatures).bind fun e=>checkedRules e [liftSchema,indSchema])=some env at h
  rw [Option.bind_eq_some_iff] at h
  obtain ⟨mid,hm,hr⟩ := h
  exact checked_rules_ordered _ _ _ (checked_signatures_ordered _ _ _ .empty hm) hr

theorem actual_quot_checked : checkedQuot.isSome=true := by decide

#print axioms checked_quot_ordered
#print axioms actual_quot_checked
end RustQuot
