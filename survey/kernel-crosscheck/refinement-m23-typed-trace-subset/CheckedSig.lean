import TraceChecker
open Lean4Lean CompactDependent
namespace SleanCheckedSig

def emptySig : REnv := fun _ => none
def extend (sig : REnv) (n : Name) (c : RConstant) : REnv :=
  fun x => if n=x then some c else sig x

theorem extend_readback (sig : REnv) (n : Name) (c : RConstant) (h : sig n=none) :
    (eraseEnv sig).addConst n ⟨c.uvars,erase c.type⟩ = some (eraseEnv (extend sig n c)) := by
  simp only [VEnv.addConst,eraseEnv,h,Option.map_none]
  congr 1
  apply VEnv.ext
  · funext x
    by_cases hx : n=x <;> simp [extend,hx]
  · rfl

structure CheckedSig where
  sig : REnv
  ordered : (eraseEnv sig).Ordered

def initial : CheckedSig := ⟨emptySig,.empty⟩

/-- Only admit fresh exact signatures whose type is independently checked
under earlier signatures. This is abstract environment construction, not
authority of arbitrary new exported declaration bodies. Baseline signature
identity must also be externally bound to stock. -/
def add (s : CheckedSig) (n : Name) (c : RConstant) : Option CheckedSig :=
  if h : s.sig n = none then
    match ht : inferR s.sig c.uvars [] c.type with
    | some (.sort l) =>
      some ⟨extend s.sig n c,.const s.ordered ⟨l,inferR_sound ht⟩ (extend_readback s.sig n c h)⟩
    | _ => none
  else none

def build : List (Name×RConstant) → CheckedSig → Option CheckedSig
  | [],s => some s
  | (n,c)::rest,s => do build rest (← add s n c)

/-- An accepted row bundle with independently checked ordered signature,
and no extra equality authority. -/
def verifyUsing (decls : List (Name×RConstant)) (rows : List SleanTrace.Row)
    (expected : SleanTrace.J) : Bool :=
  match build decls initial with
  | none => false
  | some s => (SleanTrace.verify s.sig (eraseEnv s.sig) 0 VEnv.LE.rfl s.ordered ⟨#[]⟩ rows expected).isSome

#print axioms extend_readback
#print axioms add
#print axioms verifyUsing
end SleanCheckedSig