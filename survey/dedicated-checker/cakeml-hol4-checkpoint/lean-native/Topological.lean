import Quote
namespace PAData
open Peanis
/-- Semantic constructor-tree readback of a projected data DAG row. This is
used solely in proofs; runtime never builds fully expanded trees. -/
def treeStep (trees : Array (Option Tree)) : DataNode → Option Tree
  | .constant t => some (.constant t)
  | .nat n => some (.nat n)
  | .app f a => do
    let fn ← trees[f]?.join
    let arg ← trees[a]?.join
    some (.app fn arg)
  | .unsupported => none

def Correspond (values : Array (Option Value)) (trees : Array (Option Tree)) : Prop :=
  values.size = trees.size ∧ ∀ (i : Nat) (v : Value), values[i]?.join = some v → trees[i]?.join = some (quoteV v)

theorem step_sound {values : Array (Option Value)} {trees : Array (Option Tree)}
    (inv : Correspond values trees) (node : DataNode) (v : Value)
    (h : step values node = some v) :
    treeStep trees node = some (quoteV v) := by
  cases node with
  | constant t =>
    exact congrArg some (const_quote h).symm
  | nat n =>
    have hv : Value.nat n = v := Option.some.inj h
    subst v
    simp [treeStep,quoteV]
  | unsupported => contradiction
  | app f a =>
    cases hf : values[f]?.join with
    | none => simp [step,hf] at h
    | some fv =>
      cases ha : values[a]?.join with
      | none => simp [step,hf,ha] at h
      | some av =>
        simp [step,hf,ha] at h
        simp [treeStep,inv.2 f fv hf,inv.2 a av ha,apply_quote h]

theorem push_sound {values : Array (Option Value)} {trees : Array (Option Tree)}
    (inv : Correspond values trees) (node : DataNode) :
    Correspond (values.push (step values node)) (trees.push (treeStep trees node)) := by
  constructor
  · simp [inv.1]
  · intro i v h
    rw [Array.getElem?_push] at h ⊢
    by_cases hi : i = values.size
    · have hit : i = trees.size := hi.trans inv.1
      simp [hi,inv.1] at h ⊢
      exact step_sound inv node v h
    · have hit : i ≠ trees.size := by intro e; exact hi (e.trans inv.1.symm)
      simp [hi,hit] at h ⊢
      exact inv.2 i v h

def runData (nodes : List DataNode) (values : Array (Option Value)) :
    Array (Option Value) :=
  nodes.foldl (fun vs n => vs.push (step vs n)) values
def runTrees (nodes : List DataNode) (trees : Array (Option Tree)) :
    Array (Option Tree) :=
  nodes.foldl (fun ts n => ts.push (treeStep ts n)) trees

theorem decode_sound (nodes : List DataNode) {values : Array (Option Value)}
    {trees : Array (Option Tree)} (inv : Correspond values trees) :
    Correspond (runData nodes values) (runTrees nodes trees) := by
  induction nodes generalizing values trees with
  | nil => exact inv
  | cons n ns ih =>
    exact ih (push_sound inv n)

theorem empty_correspond : Correspond #[] #[] := by
  constructor
  · rfl
  · intro i v h
    have hnone : (#[] : Array (Option Value))[i]? = none := Array.getElem?_eq_none (by simp)
    simp [hnone] at h

/-- Exact data selected by bound root indices. No alternative values may
be substituted by the caller of the topological decoder. -/
structure RootData where
  target : Form
  certificate : Proof

def selectRoots (nodes : List DataNode) (t p : Nat) : Option RootData := do
  let vals := runData nodes #[]
  let .form goal ← vals[t]?.join | none
  let .proof cert ← vals[p]?.join | none
  return ⟨goal,cert⟩

theorem roots_sound {nodes : List DataNode} {t p : Nat} {r : RootData}
    (h : selectRoots nodes t p = some r) :
    (runTrees nodes #[])[t]?.join = some (quoteForm r.target) ∧
    (runTrees nodes #[])[p]?.join = some (quoteProof r.certificate) := by
  unfold selectRoots at h
  cases ht : (runData nodes #[])[t]?.join with
  | none => simp [ht] at h
  | some v =>
    cases v <;> simp [ht] at h
    next goal =>
      cases hp : (runData nodes #[])[p]?.join with
      | none => simp [hp] at h
      | some d =>
        cases d <;> simp [hp] at h
        next cert =>
          have h' := decode_sound nodes empty_correspond
          subst r
          constructor
          · simpa [quoteV] using h'.2 t (.form goal) ht
          · simpa [quoteV] using h'.2 p (.proof cert) hp

#print axioms step_sound
#print axioms push_sound
#print axioms decode_sound
#print axioms roots_sound
end PAData