import Raw_exactStrong
import StrongDvd
namespace Peanlib.FibDvdExact
set_option maxHeartbeats 64000000
set_option maxRecDepth 8192
theorem fibDvdSequence : IsDvdSequence Nat.fib :=
  Peanlib.StrongDvdSequencePA.strongIsDvd Peanlib.FastFibExact.raw_exactStrong
end Peanlib.FibDvdExact
#print axioms Peanlib.FibDvdExact.fibDvdSequence
