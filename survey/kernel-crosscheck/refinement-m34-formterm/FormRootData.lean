import RootComposeBase
open Lean4Lean CompactDependent RestrictedDependent TypedIota
namespace RootCompose
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
namespace Form
def eqTy := fn [T,T] N
def memTy := fn [T,N] N
def impTy := fn [F,F,N,N] N
def allTy := fn [F,N] N
def g : List RExpr := [allTy,allTy,impTy,memTy,eqTy,N]
def bot : RExpr := .const `Peanis.Form.bot []
def tz : RExpr := .const `Peanis.Term.zero []
def tv : RExpr := .app (.const `Peanis.Term.var []) (.const `Nat.zero [])
def eqF := ap (.const `Peanis.Form.eq []) [tz,tv]
def allF := ap (.const `Peanis.Form.allN []) [eqF]
def impF := ap (.const `Peanis.Form.imp []) [bot,allF]
def rec (p:RExpr) : RExpr := ap (.const `Peanis.Form.rec [.succ .zero]) [.lam F N,.bvar 5,.bvar 4,.bvar 3,.bvar 2,.bvar 1,.bvar 0,p]
def botR := rec bot
def eqR := rec eqF
def allR := rec allF
def impR := rec impF
def eFinal := ap (.bvar 4) [tz,tv]
def allH := ap (.bvar 1) [eqF]
def impH := ap (.bvar 2) [bot,allF]
def allMid := ap allH [eqR]
def impMid := ap impH [botR,allR]
def allFinal := ap allH [eFinal]
def final := ap impH [.bvar 5,allFinal]

end Form
end RootCompose
