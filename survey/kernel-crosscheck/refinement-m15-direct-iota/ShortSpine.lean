import SemanticBridge
namespace SleanIota
open Lean4Lean RestrictedDependent CompactDependent TypedConversion TypedIota SleanSourceExtract

/-- Relevant fields of actual Tag::App short value node. Open/binds/hash
flags are not read by the argument-order theorem. This is a logical view,
with source arena validity and publication/atomicity as separate premises. -/
structure ShortNode where
  head : Nat
  start : Nat
  len : Nat
  isApp : Bool
  hash : Nat

def argsRead (arena : List Nat) (n : ShortNode) : List Nat :=
  if n.isApp then readSlice arena n.start n.len else []

def appRead (view : Nat → RExpr) (arena : List Nat) (n : ShortNode) : RExpr :=
  apps (view n.head) ((argsRead arena n).map view)

/-- Exact short cache-hit guard in mk_spine; hash is not used to infer
semantic equality. The actual candidate node must match content as well. -/
def hitGuard (arena : List Nat) (n : ShortNode) (head hash : Nat) (args : List Nat) : Bool :=
  n.isApp && n.hash == hash && n.head == head && n.len == args.length &&
    readSlice arena n.start n.len == args

theorem short_hit_sound {arena : List Nat} {n : ShortNode} {head hcode : Nat} {args : List Nat} (h : hitGuard arena n head hcode args = true) :
    argsRead arena n = args ∧ n.head = head := by
  simp [hitGuard] at h
  obtain ⟨⟨⟨⟨ht,hh⟩,hhead⟩,hlen⟩,hargs⟩ := h
  exact ⟨by simp [argsRead,ht,hargs],hhead⟩

theorem short_hit_readback {arena : List Nat} {n : ShortNode} {head hcode : Nat} {args : List Nat} (h : hitGuard arena n head hcode args = true) :
    appRead view arena n = apps (view head) (args.map view) := by
  obtain ⟨ha,hh⟩ := short_hit_sound h
  simp [appRead,ha,hh]

/-- Newly appended arena slice readback exactly equals its argument list.
This is the source publishShort model (actual allocation is external). -/
theorem published_slice (arena args : List Nat) :
    readSlice (publishShort arena args).1 (publishShort arena args).2.1
      (publishShort arena args).2.2 = args := by
  simp [publishShort,readSlice,List.drop_append_length]

def publishedNode (arena args : List Nat) (head hash : Nat) : ShortNode :=
  ⟨head,arena.length,args.length,true,hash⟩

theorem short_new_readback (view : Nat → RExpr) (arena args : List Nat) (head hash : Nat) :
    appRead view (arena++args) (publishedNode arena args head hash) =
      apps (view head) (args.map view) := by
  simp [appRead,argsRead,publishedNode,readSlice,List.drop_append_length]

theorem apps_append (f : RExpr) (as bs : List RExpr) :
    apps f (as++bs) = apps (apps f as) bs := by
  induction as generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem short_extend_readback (view : Nat → RExpr) (arena newArgs : List Nat) (n : ShortNode)
    (hash : Nat) (h : n.isApp = true) :
    appRead view (arena ++ argsRead arena n ++ newArgs)
      (publishedNode arena (argsRead arena n ++ newArgs) n.head hash) =
      apps (appRead view arena n) (newArgs.map view) := by
  rw [List.append_assoc,short_new_readback]
  simp [appRead,List.map_append,apps_append]

#print axioms short_hit_sound
#print axioms short_hit_readback
#print axioms published_slice
#print axioms short_new_readback
#print axioms apps_append
#print axioms short_extend_readback
end SleanIota