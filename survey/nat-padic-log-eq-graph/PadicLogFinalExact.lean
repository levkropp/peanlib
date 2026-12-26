import PadicLogReplay
import PadicLogGraphBase
import Mathlib.NumberTheory.Padics.PadicVal.Basic
namespace Peanlib.PadicLogGraphExact
open Peanlib.LegendreExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 16384
theorem fullLogLaw : LogLaw := PadicLogReplay.exportedNegative
theorem nat_log_eq_padicValNat_iff {p n:Nat} [hp:Fact (cleanPrime p)] (hn:n≠0) :
    CleanLog p n=cleanVal p n ↔ n<Nat.pow p (cleanVal p n+1) := logExactGraph fullLogLaw p n hp.out hn
end Peanlib.PadicLogGraphExact
#print axioms Peanlib.PadicLogGraphExact.fullLogLaw
#print axioms Peanlib.PadicLogGraphExact.nat_log_eq_padicValNat_iff
