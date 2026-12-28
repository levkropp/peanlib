-- Source-only, use separate computation-map-finite GroupedPort.
import GroupedPort
namespace Peanlib.ComputationMapResidualDraft
open Computation Peanlib.ComputationLength Peanlib.ComputationMapFinite
universe u v
private abbrev c:=Replay.exportedNegative
theorem termMap {α:Type u} {β:Type v} (f:α→β) (s:Computation α) [hs:Terminates s] :
    Terminates (map f s) :=
  (mapTermIffPA c f s).mpr hs
end Peanlib.ComputationMapResidualDraft
