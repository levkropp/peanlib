import Binders
import ChainFinal
namespace RustApp
open Lean4Lean RestrictedDependent RustTypedReadback ChainFixture
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
def actualHead : VExpr := .const `TinyChain.first []
def actualArgs : List VExpr := [.bvar 1,.bvar 0]
def actualCtx : List VExpr := [.bvar 0,.sort .zero]
def actualDomains : List VExpr := [.sort .zero,.bvar 0]
theorem actual_app_computes : sourceAppStructural firstEnv 0 actualCtx actualHead actualArgs=some (.bvar 1) := by decide
theorem actual_app_typed : firstEnv.HasType 0 actualCtx (apps actualHead actualArgs) (.bvar 1) :=
  source_app_structural_typed _ _ _ _ _ _ actual_app_computes
theorem actual_domains : Telescope firstEnv 0 [] actualDomains [.succ .zero,.zero] := by
  apply Telescope.cons
  · exact VEnv.IsDefEq.sortDF (l:=.zero) (l':=.zero) (by trivial) (by trivial) (by rfl)
  · apply Telescope.cons
    · exact .bvar .zero
    · exact .nil _
theorem actual_second_typed : firstEnv.HasType 0 [] secondValue idType := by
  exact lambda_telescope_typed _ _ _ _ _ _ _ actual_domains actual_app_typed
theorem actual_local_h : sourceLocal actualCtx 0=some (.bvar 1) := by decide
theorem actual_local_P : sourceLocal actualCtx 1=some (.sort .zero) := by decide
#print axioms actual_app_computes
#print axioms actual_app_typed
#print axioms actual_domains
#print axioms actual_second_typed
#print axioms actual_local_h
#print axioms actual_local_P
end RustApp
