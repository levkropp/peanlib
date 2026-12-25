import SourceGuard
namespace KernelLevels.SourceGuard
namespace Extracted
inductive Kind where
  | hole | zero | succ | max | imax | param | mvar
  deriving DecidableEq
structure Row where
  kind : Kind
  a : UInt32
  b : UInt32
structure Arena where
  overlay : Array Row
  base : Array (Array Row)
-- Bounds and pointer-read success modeled by Option; no claim to establish actual pointer safety.
def getBase (s : Arena) (i : UInt32) : Option Row := do
  let chunk ← s.base[(i >>> 16).toNat]?
  chunk[(i &&& 65535).toNat]?
def getRow (s : Arena) (i : Nat) : Option Row :=
  if i >= 4294967296 then none else
  let u := UInt32.ofNat i
  if (u &&& 2147483648) != 0 then s.overlay[(u &&& 2147483647).toNat]?
  else getBase s u
def decodeRow (row : Row) : View := match row.kind with
  | .succ => .succ row.a.toNat
  | .max => .max row.a.toNat row.b.toNat
  | .imax => .imax row.a.toNat row.b.toNat
  | .param => .param row.a.toNat
  | .mvar => .mvar row.a.toNat
  | .zero => .zero
  | .hole => .zero
def getView (s : Arena) (i : Nat) : Option View := (getRow s i).map decodeRow
def runZero : Nat → Arena → Nat → Option Bool
  | 0, _, _ => none
  | fuel+1, s, i => match getView s i with
    | some (.zero) => some true
    | some (.param _) => some false
    | some (.mvar _) => some false
    | some (.succ _) => some false
    | some (.max a b) => do if ← runZero fuel s a then runZero fuel s b else some false
    | some (.imax _ b) => runZero fuel s b
    | none => none
end Extracted
end KernelLevels.SourceGuard
