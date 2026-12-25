import ArenaMemo
open Lean4Lean RestrictedDependent CompactDependent TypedConversion TypedArenaMemo
def nt : RExpr := .const ``Nat []
def C : CheckEnv :=
  ⟨fun n => if n = ``Nat then some ⟨0,.sort (.succ .zero)⟩ else
    if n = ``Nat.zero then some ⟨0,nt⟩ else
    if n = ``Nat.succ then some ⟨0,.pi nt nt⟩ else none, fun _ => none⟩
def A : Arena where
  expr i := if i = 1 then some (.nat 24) else if i = 2 then some (.nat 23) else none
  ctx i := if i = 0 then some [] else if i = 1 then some [nt] else none
def k : Key := ⟨0,0,1⟩
def wrongCtx : Key := ⟨0,1,1⟩
def wrongExpr : Key := ⟨0,0,2⟩
def wrongScope : Key := ⟨1,0,1⟩
def experiment : Option (Bool × Bool × Bool × Bool) := do
  let p ← structuralResult C 0 [] (.nat 24)
  let s := put C A k [] (.nat 24) (by decide) (by decide) p {}
  let x ← s[k]?
  -- Simulate malicious cache contents under wrong buckets; exact stored keys
  -- differ, so all wrong hits are declined despite the map returning the cell.
  let s := (s.insert wrongCtx x |>.insert wrongExpr x |>.insert wrongScope x)
  return ((get C A k [] (.nat 24) (by decide) (by decide) s).isSome,
    (get C A wrongCtx [nt] (.nat 24) (by decide) (by decide) s).isNone,
    (get C A wrongExpr [] (.nat 23) (by decide) (by decide) s).isNone,
    (get C A wrongScope [] (.nat 24) (by decide) (by decide) s).isNone)
#eval experiment
