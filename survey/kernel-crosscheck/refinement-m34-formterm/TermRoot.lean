import RootComposeBase
open Lean4Lean CompactDependent RestrictedDependent TypedIota
namespace RootCompose
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Term
def vTy := fn [N] N
def sTy := fn [T,N] N
def aTy := fn [T,T,N,N] N
def g : List RExpr := [aTy,aTy,sTy,N,vTy]
def zT : RExpr := .const `Peanis.Term.zero []
def sT (p:RExpr) : RExpr := .app (.const `Peanis.Term.succ []) p
def aT (p q:RExpr) : RExpr := ap (.const `Peanis.Term.add []) [p,q]
def rec (p:RExpr) : RExpr := ap (.const `Peanis.Term.rec [.succ .zero]) [.lam T N,.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0,p]
def zR := rec zT
def sR := rec (sT zT)
def aR := rec (aT zT (sT zT))
def sH := ap (.bvar 2) [zT]
def aH := ap (.bvar 1) [zT,sT zT]
def sMid := ap sH [zR]
def aMid := ap aH [zR,sR]
def sFinal := ap sH [.bvar 3]
def final := ap aH [.bvar 3,sFinal]

theorem aExists : (fromTerm 0 94 g aR aMid).isSome=true := by decide +kernel
theorem zExists : (fromTerm 1 81 g zR (.bvar 3)).isSome=true := by decide +kernel
theorem sExists : (fromTerm 2 99 g sR sMid).isSome=true := by decide +kernel
theorem ra : Eq g aR aMid := extract _ aExists
theorem rz : Eq g zR (.bvar 3) := extract _ zExists
theorem rs : Eq g sR sMid := extract _ sExists

theorem sHead : FormTermAuthority.env.HasType 0 (g.map erase) (erase sH) (erase (fn [N] N)) :=
  infer_sound (by decide +kernel)
theorem aHead : FormTermAuthority.env.HasType 0 (g.map erase) (erase aH) (erase (fn [N,N] N)) :=
  infer_sound (by decide +kernel)

theorem root_sound : Eq g aR final := by
  have hS : Eq g sMid sFinal := by exact .appDF sHead rz
  have hS' : Eq g sR sFinal := .trans rs hS
  have hA : Eq g aMid final := by exact .appDF (.appDF aHead rz) hS'
  exact .trans ra hA

#print axioms aExists
#print axioms zExists
#print axioms sExists
#print axioms root_sound
end Term

end RootCompose
