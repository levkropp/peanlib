import Lean
namespace DecoderBinding

inductive Kind where
  | name | level | expr
  deriving DecidableEq, Repr

structure Counts where
  name : Nat
  level : Nat
  expr : Nat
  deriving DecidableEq, Repr

def Counts.get (s : Counts) : Kind → Nat
  | .name => s.name
  | .level => s.level
  | .expr => s.expr

def Counts.put (s : Counts) (k : Kind) (n : Nat) : Counts :=
  match k with
  | .name => {s with name := n}
  | .level => {s with level := n}
  | .expr => {s with expr := n}

@[simp] theorem get_put_same (s : Counts) (k : Kind) (n : Nat) :
    (s.put k n).get k = n := by cases k <;> rfl

@[simp] theorem get_put_other (s : Counts) (k l : Kind) (n : Nat) (h : l ≠ k) :
    (s.put k n).get l = s.get l := by
  cases k <;> cases l <;> simp_all [Counts.get,Counts.put]

structure Event where
  refs : List (Kind × Nat)
  publish : Option (Kind × Nat)
  deriving DecidableEq, Repr

def initial : Counts := ⟨1,1,0⟩

def referenceOK (s : Counts) (r : Kind × Nat) : Bool :=
  decide (r.2 < s.get r.1)

-- Exact typed reference / publication abstraction of binding_order.rs::Counts.accept.
-- Rust's u64 addition is safe because accepted id < 2^31.
def step (s : Counts) (e : Event) : Option Counts :=
  if e.refs.all (referenceOK s) then
    match e.publish with
    | none => some s
    | some (k,i) => if i = s.get k ∧ i < 2^31 then some (s.put k (i+1)) else none
  else none

def run : Counts → List Event → Option Counts
  | s, [] => some s
  | s, e::rest => (step s e).bind (fun t => run t rest)

end DecoderBinding

