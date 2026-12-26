import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import GRRatFractSupport
import GRRatSignedFractionAddSupport
import GaussianFloorPAArithmetic
import GaussianAddPAArithmetic
import Lean.Util.CollectAxioms
set_option maxHeartbeats 0
namespace GaussianRat.RoundBridge
open GaussianRat.RatCoreBridge GaussianRat.RatOrderBridge GaussianRat.RatProductBridge GaussianRat.RatDivisionBridge GaussianRat.RatAdditionBridge GaussianRat.GRNNRatCeilSupport GaussianRat.GRRatFractSupport
abbrev pc : ProductCert := GaussianFloorPAReplay.arithmetic.1
abbrev fc : FloorCert := GaussianFloorPAReplay.arithmetic.2.1
abbrev sc : GaussianRat.GRRatFloorSupport.ScaleCert := GaussianFloorPAReplay.arithmetic.2.2.1
abbrev ac : AddCert := GaussianAddPAReplay.arithmetic.1
def rnd (q:Rat) : Int :=
  if rlt (rmul pc (rnat 2) (rfract ac q)) (rnat 1) then Rat.floor q else rceil q
def rawRnd (q:Rat) : Int := round q
def gdiv (x y:GaussianInt) : GaussianInt :=
  let inv := rinv (rint y.norm)
  let c:=star y
  ⟨rnd (rmul pc (rint (x*c).re) inv),rnd (rmul pc (rint (x*c).im) inv)⟩
def rawGdiv (x y:GaussianInt) : GaussianInt := x/y
def gsub (x y:GaussianInt) : GaussianInt := ⟨Int.sub x.re y.re,Int.sub x.im y.im⟩
def gmod (x y:GaussianInt) : GaussianInt := gsub x (y*gdiv x y)
def rawGmod (x y:GaussianInt) : GaussianInt := x%y
end GaussianRat.RoundBridge
open Lean Meta Elab Command
run_cmd liftTermElabM do
  let env ← getEnv
  for (a,b) in #[(`GaussianRat.RoundBridge.rawRnd,`GaussianRat.RoundBridge.rnd),(`GaussianRat.RoundBridge.rawGdiv,`GaussianRat.RoundBridge.gdiv),(`GaussianRat.RoundBridge.rawGmod,`GaussianRat.RoundBridge.gmod)] do
    let .ok true := Kernel.isDefEq env {} (mkConst a) (mkConst b) | throwError "not defeq {a} {b}"
    let ax ← collectAxioms b
    unless ax.isEmpty do throwError "constructive definition {b} deps {ax}"
    logInfo m!"whole raw operation kernel defeq true, clean zero: {b}"
