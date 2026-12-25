import Lean
namespace FixedBaseline
abbrev NameId := Nat
abbrev Key := Nat   -- exact shared typed descriptor index, NOT a content hash
abbrev Manifest := List (NameId × Key)

inductive Kind where
  | thm | defn | inductive
  deriving DecidableEq

inductive Class where
  | matched | newConst | newInductive
  deriving DecidableEq

structure Block where
  names : List NameId
  external : List NameId
  internal : List NameId
  kind : Kind
  allowed : Bool
  key : Key
  deriving DecidableEq

def lookup : Manifest → NameId → Option Key
  | [], _ => none
  | (a,k)::ps, n => if a=n then some k else lookup ps n

theorem lookup_member {m n k} (h : lookup m n=some k) : (n,k)∈m := by
  induction m with
  | nil => simp [lookup] at h
  | cons p ps ih =>
    obtain ⟨a,b⟩ := p
    by_cases e : a=n
    · simp [lookup,e] at h
      simp [e,h]
    · simp [lookup,e] at h
      exact List.mem_cons_of_mem _ (ih h)

def entries (blocks : List Block) : Manifest :=
  blocks.flatMap fun b => b.names.map fun n => (n,b.key)

theorem entry_origin {bs : List Block} {n k : Nat} (h : (n,k) ∈ entries bs) :
    ∃ b ∈ bs, n ∈ b.names ∧ b.key=k := by
  simp only [entries,List.mem_flatMap,List.mem_map] at h
  obtain ⟨b,hb,p,hp,he⟩ := h
  cases he
  exact ⟨b,hb,hp,rfl⟩

def shape (target : NameId) (prior : List NameId) (b : Block) : Prop :=
  b.allowed=true ∧ b.names≠[] ∧ b.names.Nodup ∧
  (∀ n ∈ b.names, n ∉ prior) ∧
  (∀ n ∈ b.external, n ∈ prior) ∧
  (∀ n ∈ b.internal, n ∈ b.names) ∧
  (b.kind≠.inductive → b.internal=[]) ∧
  (target ∈ b.names → b.kind=.thm ∧ b.names=[target])

def shapeB (target : NameId) (prior : List NameId) (b : Block) : Bool :=
  b.allowed && !b.names.isEmpty && decide b.names.Nodup &&
    b.names.all (fun n => !(prior.contains n)) &&
    b.external.all (fun n => prior.contains n) &&
    b.internal.all (fun n => b.names.contains n) &&
    (decide (b.kind=.inductive) || b.internal.isEmpty) &&
    (!(b.names.contains target) || (decide (b.kind=.thm) && decide (b.names=[target])))

theorem shapeB_iff {target prior b} : shapeB target prior b=true ↔ shape target prior b := by
  simp [shapeB,shape,List.all_eq_true]
  grind

def known (m : Manifest) (b : Block) : Prop :=
  ∀ n ∈ b.names, lookup m n=some b.key

def absent (m : Manifest) (b : Block) : Prop :=
  ∀ n ∈ b.names, lookup m n=none

def sameOrAbsent (m : Manifest) (b : Block) : Prop :=
  ∀ n ∈ b.names, lookup m n=none ∨ lookup m n=some b.key

def priorStock (stock : List NameId) (b : Block) : Prop :=
  ∀ n ∈ b.external, n ∈ stock

def knownB (m : Manifest) (b : Block) : Bool :=
  b.names.all fun n => lookup m n == some b.key

def absentB (m : Manifest) (b : Block) : Bool :=
  b.names.all fun n => (lookup m n).isNone

def sameB (m : Manifest) (b : Block) : Bool :=
  b.names.all fun n => (lookup m n).isNone || lookup m n == some b.key

def stockB (stock : List NameId) (b : Block) : Bool :=
  b.external.all fun n=>stock.contains n

theorem knownB_iff {m b} : knownB m b=true ↔ known m b := by
  simp [knownB,known,List.all_eq_true]
theorem absentB_iff {m b} : absentB m b=true ↔ absent m b := by
  simp [absentB,absent,List.all_eq_true]
theorem sameB_iff {m b} : sameB m b=true ↔ sameOrAbsent m b := by
  simp [sameB,sameOrAbsent,List.all_eq_true]
theorem stockB_iff {s b} : stockB s b=true ↔ priorStock s b := by
  simp [stockB,priorStock,List.all_eq_true]

def newClass (b : Block) : Class := if b.kind=.inductive then .newInductive else .newConst

def choose (m : Manifest) (target : NameId) (stock : List NameId) (b : Block) : Option Class :=
  if sameB m b then
    if knownB m b && !b.names.contains target then
      if stockB stock b then some .matched else none
    else
      if absentB m b || (b.names == [target] && knownB m b) then some (newClass b) else none
  else none

inductive Chosen (m : Manifest) (target : NameId) (stock : List NameId) (b : Block) : Class → Prop
  | matched : known m b → target∉b.names → priorStock stock b → Chosen m target stock b .matched
  | fresh : absent m b → Chosen m target stock b (newClass b)
  | forceTarget : b.names=[target] → known m b → Chosen m target stock b (newClass b)

theorem choose_sound {m target stock b c} (h : choose m target stock b=some c) :
    sameOrAbsent m b ∧ Chosen m target stock b c := by
  unfold choose at h
  split at h
  next hs =>
    refine ⟨sameB_iff.mp hs,?_⟩
    split at h
    next hk =>
      split at h
      next hp =>
        simp at h
        subst c
        simp at hk
        exact .matched (knownB_iff.mp hk.1) hk.2 (stockB_iff.mp hp)
      next => contradiction
    next =>
      split at h
      next hf =>
        simp at h
        subst c
        simp at hf
        rcases hf with h|⟨ht,hk⟩
        · exact .fresh (absentB_iff.mp h)
        · exact .forceTarget ht (knownB_iff.mp hk)
      next => contradiction
  next => contradiction

def step (m : Manifest) (target : NameId) (prior stock : List NameId) (b : Block) : Option Class :=
  if shapeB target prior b then choose m target stock b else none

def nextStock (s : List Nat) (b : Block) (c : Class) : List Nat :=
  if c=.matched then b.names++s else s

def run (m : Manifest) (t : NameId) (prior stock : List NameId) : List Block → Option (List Class)
  | [] => some []
  | b::bs => do
      let c ← step m t prior stock b
      let cs ← run m t (b.names++prior) (nextStock stock b c) bs
      some (c::cs)

inductive ValidPlan (m : Manifest) (t : NameId) : List NameId → List NameId → List Block → List Class → Prop
  | nil : ValidPlan m t prior stock [] []
  | cons :
      shape t prior b → sameOrAbsent m b → Chosen m t stock b c →
      ValidPlan m t (b.names++prior) (nextStock stock b c) bs cs →
      ValidPlan m t prior stock (b::bs) (c::cs)

theorem run_sound {m t prior stock bs cs} (h : run m t prior stock bs=some cs) :
    ValidPlan m t prior stock bs cs := by
  induction bs generalizing prior stock cs with
  | nil => simp [run] at h; subst cs; exact .nil
  | cons b bs ih =>
    unfold run at h
    cases e : step m t prior stock b with
    | none => simp [e] at h
    | some c =>
      simp [e] at h
      cases q : run m t (b.names++prior) (nextStock stock b c) bs with
      | none => simp [q] at h
      | some rest =>
        simp [q] at h
        subst cs
        unfold step at e
        split at e
        next sh =>
          obtain ⟨same,ch⟩ := choose_sound e
          exact .cons (shapeB_iff.mp sh) same ch (ih q)
        next => contradiction

theorem plan_length {m t p s bs cs} (h : ValidPlan m t p s bs cs) :
    bs.length=cs.length := by
  induction h <;> simp_all

theorem matched_from_fixed_aux {m t s b c} (h : Chosen m t s b c) (hc : c=.matched) :
    known m b ∧ t∉b.names ∧ priorStock s b := by
  cases h with
  | matched a b c => exact ⟨a,b,c⟩
  | fresh => unfold newClass at hc; split at hc <;> contradiction
  | forceTarget => unfold newClass at hc; split at hc <;> contradiction

theorem matched_from_fixed {m t s b} (h : Chosen m t s b .matched) :
    known m b ∧ t∉b.names ∧ priorStock s b := matched_from_fixed_aux h rfl

theorem plan_matched_auth {blocks : List Block} {stockAuth : Block→Prop}
    (ha : ∀ b ∈ blocks, stockAuth b)
    {target s b} (h : Chosen (entries blocks) target s b .matched) :
    (∀ n∈b.names, ∃ origin∈blocks, stockAuth origin ∧ n∈origin.names ∧ origin.key=b.key) ∧
      target∉b.names ∧ priorStock s b := by
  obtain ⟨known,nt,ps⟩ := matched_from_fixed h
  refine ⟨?_,nt,ps⟩
  intro n hn
  obtain ⟨o,ho,hn',hk⟩ := entry_origin (lookup_member (known n hn))
  exact ⟨o,ho,ha o ho,hn',hk⟩

theorem target_never_matched {m t s b c} (h : Chosen m t s b c)
    (sh : shape t p b) (ht : t∈b.names) : c=.newConst := by
  cases h with
  | matched _ nt _ => contradiction
  | fresh => simp [newClass,(sh.2.2.2.2.2.2.2 ht).1]
  | forceTarget => simp [newClass,(sh.2.2.2.2.2.2.2 ht).1]

#print axioms run_sound
#print axioms plan_length
#print axioms plan_matched_auth
#print axioms target_never_matched
end FixedBaseline

