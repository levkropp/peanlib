import Lean
namespace DecoderBinding

def appendId (ids : List Nat) (i v : Nat) : Option (List Nat) :=
  if i = ids.length ∧ v ∉ ids then some (ids ++ [v]) else none

def readback {α : Type} [DecidableEq α] (actual : Nat → Option α) :
    List Nat → List α → Bool
  | [], [] => true
  | i::is, r::rs => decide (actual i = some r) && readback actual is rs
  | _, _ => false

def allocatedExact (ids live : List Nat) : Bool :=
  ids.all live.contains && live.all ids.contains

end DecoderBinding
