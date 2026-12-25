import Lean
namespace OverlayIdentity
def high : Nat := 2^31
def localEncode (i : Nat) : Nat := i ||| high
def baseEncode (i : Nat) : Nat := i
def index (id : Nat) : Nat := id &&& (high-1)
def isLocal (id : Nat) : Bool := id.testBit 31
theorem local_value (i : Nat) (h : i < high) : localEncode i = i+high := by
  exact Nat.or_two_pow_eq_add_of_lt h
theorem local_index (i : Nat) (h : i < high) : index (localEncode i) = i := by
  rw [local_value i h]
  unfold index high
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.add_mod_right]
  exact Nat.mod_eq_of_lt h
theorem base_index (i : Nat) (h : i < high) : index (baseEncode i) = i := by
  exact Nat.and_two_pow_sub_one_of_lt_two_pow h
theorem local_tag (i : Nat) : isLocal (localEncode i) = true := by
  change (i ||| 2^31).testBit 31 = true
  rw [Nat.testBit_or,Nat.testBit_two_pow_self]; simp
theorem base_tag (i : Nat) (h : i < high) : isLocal (baseEncode i) = false :=
  Nat.testBit_lt_two_pow h
theorem no_alias (i j : Nat) (hi : i < high) (hj : j < high) :
    localEncode i ≠ baseEncode j := by
  intro same
  have h := congrArg isLocal same
  rw [local_tag,base_tag j hj] at h
  contradiction
theorem local_injective (i j : Nat) (hi : i < high) (hj : j < high)
    (h : localEncode i = localEncode j) : i=j := by
  have hh := congrArg index h
  rwa [local_index i hi,local_index j hj] at hh
theorem fresh_local_not_sentinel (i : Nat) (h : i < high-1) :
    localEncode i < 4294967295 := by
  have hb : i < high := by omega
  rw [local_value i hb]
  simp [high] at h ⊢
  omega
/-- A checked readback is sound even if a hash-index returns a colliding
    arbitrary address. Completeness of probing is not a soundness premise. -/
def checkedReturn [DecidableEq D] (arena : List D) (i : Nat) (expected : D) : Option Nat :=
  if arena[i]? = some expected then some i else none
theorem checked_identity [DecidableEq D] {arena : List D} {i j : Nat} {expected : D}
    (h : checkedReturn arena i expected = some j) :
    j=i ∧ arena[j]? = some expected := by
  by_cases hr : arena[i]? = some expected
  · simp [checkedReturn,hr] at h; subst j; exact ⟨rfl,hr⟩
  · simp [checkedReturn,hr] at h
theorem collision_rejected [DecidableEq D] {arena : List D} {i : Nat} {expected actual : D}
    (h : arena[i]? = some actual) (neq : actual ≠ expected) :
    checkedReturn arena i expected = none := by simp [checkedReturn,h,neq]
theorem append_fresh (arena : List D) (d : D) :
    (arena++[d])[arena.length]?=some d := by simp
theorem append_old {arena : List D} {i : Nat} (h : i < arena.length) (d : D) :
    (arena++[d])[i]?=arena[i]? := List.getElem?_append_left h
/-- Node descriptor abstracts exact tag, ordered payload words and child IDs.
    The same address names a fixed descriptor, and all children are older. -/
structure Desc where
  tag : Nat
  words : List Nat
  children : List Nat
deriving DecidableEq
inductive Tree where
 | node (tag : Nat) (words : List Nat) (children : List Tree)
def WellFormed (a : List Desc) : Prop :=
  ∀ (i : Nat) (d : Desc), a[i]?=some d → ∀ j∈d.children, j<i
def readFuel (a : List Desc) (fuel : Nat) (i : Nat) : Option Tree :=
  match fuel with
  | 0 => none
  | n+1 => do
    let d ← a[i]?
    let subs ← d.children.mapM (readFuel a n)
    return .node d.tag d.words subs
theorem mapM_congr {f g : Nat→Option Tree} (xs : List Nat)
    (h : ∀ i∈xs, f i = g i) : xs.mapM f = xs.mapM g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.mapM_cons]
    rw [h x (by simp),ih (fun i hi => h i (by simp [hi]))]
theorem old_readback (a : List Desc) (wf : WellFormed a) (d : Desc)
    (fuel i : Nat) (hi : i<a.length) :
    readFuel (a++[d]) fuel i = readFuel a fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [readFuel,append_old hi d]
    cases h : a[i]? with
    | none => simp
    | some old =>
      simp [h]
      rw [mapM_congr old.children (fun j hj => ih j (Nat.lt_trans (wf i old h j hj) hi))]
theorem append_wf {a : List Desc} (wf : WellFormed a) (d : Desc)
    (fresh : ∀ j∈d.children, j<a.length) : WellFormed (a++[d]) := by
  intro i row got j hj
  by_cases hi : i<a.length
  · exact wf i row (by simpa [append_old hi d] using got) j hj
  · have le : i≥a.length := by omega
    rw [List.getElem?_append_right le] at got
    have zero : i-a.length=0 := by
      cases h : i-a.length with
      | zero => rfl
      | succ n => simp [h] at got
    simp [zero] at got
    subst row
    have hj' := fresh j hj
    omega
/-- Application and environment assembly have exact sequence denotations;
    equality of flattened head/args implies same semantic application. -/
def appSpine (f : Tree) (args : List Tree) : Tree :=
  args.foldl (fun f a => Tree.node 7 [] [f,a]) f
theorem app_append (head : Tree) (args more : List Tree) :
    appSpine head (args++more)=appSpine (appSpine head args) more := by
  simp [appSpine,List.foldl_append]
def push (env vals : List Tree) : List Tree := vals.reverse ++ env
theorem push_exact (env vals : List Tree) :
    push env vals = vals.reverse ++ env := rfl
end OverlayIdentity
#print axioms OverlayIdentity.local_index
#print axioms OverlayIdentity.base_index
#print axioms OverlayIdentity.local_tag
#print axioms OverlayIdentity.no_alias
#print axioms OverlayIdentity.local_injective
#print axioms OverlayIdentity.fresh_local_not_sentinel
#print axioms OverlayIdentity.checked_identity
#print axioms OverlayIdentity.collision_rejected
#print axioms OverlayIdentity.append_fresh
#print axioms OverlayIdentity.append_old
#print axioms OverlayIdentity.old_readback
#print axioms OverlayIdentity.append_wf
#print axioms OverlayIdentity.app_append
#print axioms OverlayIdentity.push_exact


