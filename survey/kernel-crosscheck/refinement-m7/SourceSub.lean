import KernelLevels.Right
namespace RestrictedDependent
open KernelLevels
-- Actual subst_level on represented universe trees. Cache/writeback state is
-- represented by a lookup function; index validity, flags and cache invariant remain.
def sourceSub (isId : Bool) (ps : List Nat) (ls : List Level)
    (cache : Level → Option Level) (l : Level) : Level :=
  if isId || !hasParam l then l else
  match l with
  | .param p => ((ps.findIdx? (· == p)).bind fun i => ls[i]?).getD l
  | _ => (cache l).getD (instantiateLevel ps ls false l)
end RestrictedDependent
