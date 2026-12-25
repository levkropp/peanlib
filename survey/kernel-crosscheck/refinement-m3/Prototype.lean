import Extracted
namespace KernelLevels.SourceGuard.Extracted
namespace Prototype
-- Source local/base dispatch plus base allocation watermark and Option pointer-read model.
def readBounded (s : Arena) (baseLen : UInt32) (i : Nat) : Option Row :=
  if i >= 4294967296 then none else
  let u := UInt32.ofNat i
  if (u &&& 2147483648) != 0 then s.overlay[(u &&& 2147483647).toNat]?
  else if u >= baseLen then none else getBase s u
-- Exact specialized sequential model of the prototype's checked_zero_level.
-- Reads supplied by readBounded; fuel counts depth, not aggregate calls.
def checkedZero (read : Nat → Option Row) : Nat → Nat → Option Bool
  | 0, _ => none
  | f+1,i => do
    let row ← read i
    match row.kind with
    | .hole => none
    | .zero => some true
    | .succ => do
      let _ ← checkedZero read f row.a.toNat
      some false
    | .max => do
      let a ← checkedZero read f row.a.toNat
      let b ← checkedZero read f row.b.toNat
      some (a && b)
    | .imax => do
      let _ ← checkedZero read f row.a.toNat
      checkedZero read f row.b.toNat
    | .param | .mvar => some false
def theoremGate (s : Arena) (baseLen : UInt32) (i : Nat) : Bool :=
  checkedZero (readBounded s baseLen) 128 i == some true
end Prototype
end KernelLevels.SourceGuard.Extracted
