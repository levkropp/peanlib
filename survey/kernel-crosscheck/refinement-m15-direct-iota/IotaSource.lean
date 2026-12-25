import Lean
import SourceExtract
namespace SleanIota

/-- Exact source metadata arithmetic in engines/slean-term/src/decl.rs.
Rust usize is wide enough for the u32 sums on shipped 64-bit target. -/
structure RecMeta where
  params : Nat
  motives : Nat
  minors : Nat
  indices : Nat
  uvars : Nat
  deriving DecidableEq

def firstIndex (r : RecMeta) := SleanSourceExtract.firstIndex r.params r.motives r.minors
def majorIndex (r : RecMeta) := SleanSourceExtract.majorIndex r.params r.motives r.minors r.indices

structure Rule where
  ctor : Nat
  nfields : Nat
  rhsId : Nat
  deriving DecidableEq

/-- Model of exact Rust iter.position followed by rule-table lookup.
No reliance on hash equality. -/
def findRule (rules : List Rule) (ctor : Nat) : Option (Nat × Rule) := do
  let i ← rules.findIdx? fun x => x.ctor == ctor
  let r ← rules[i]?
  return (i,r)

theorem findRule_sound (h : findRule rs ctor = some (i,r)) :
    rs[i]? = some r ∧ r.ctor = ctor ∧
      ∀ j, j < i → ∀ q, rs[j]? = some q → q.ctor ≠ ctor := by
  unfold findRule at h
  cases hi : rs.findIdx? (fun x => x.ctor == ctor) with
  | none => simp [hi] at h
  | some k =>
    cases hk : rs[k]? with
    | none => simp [hi,hk] at h
    | some q =>
      simp [hi,hk] at h
      obtain ⟨rfl,rfl⟩ := h
      obtain ⟨hb,hc,he⟩ := List.findIdx?_eq_some_iff_getElem.mp hi
      have hq : rs[k] = q := (List.getElem?_eq_some_iff.mp hk).2
      constructor
      · exact hk
      constructor
      · simpa [hq] using hc
      · intro j hj u hu hu'
        obtain ⟨_,hju⟩ := List.getElem?_eq_some_iff.mp hu
        exact he j hj (by simp [hju,hu'])

/-- Actual cached rule lookup is permitted only if the immutable RecursorVal
identity and exact original first-match search answer are preserved. -/
def cachedRule (cache : Option (Option Nat)) (rules : List Rule) (ctor : Nat) : Option Nat :=
  match cache with
  | some i => i
  | none => rules.findIdx? (fun x => x.ctor == ctor)

theorem cachedRule_exact (h : ∀ i, cache = some i → i = rules.findIdx? (fun x => x.ctor == ctor)) :
    cachedRule cache rules ctor = rules.findIdx? (fun x => x.ctor == ctor) := by
  cases cache with
  | none => rfl
  | some i => exact h i rfl

/-- Exact normalized major premise view after ordinary WHNF, no K-like or
structure-eta transformation. Native Nat literal path abstracted by predecessor. -/
inductive MajorView (α : Type) where
  | ctor (name : Nat) (args : List α)
  | natZero (name : Nat)
  | natSucc (name : Nat) (pred : α)

def majorInfo : MajorView α → Nat × Nat
  | .ctor c as => (c,as.length)
  | .natZero c => (c,0)
  | .natSucc c _ => (c,1)

/-- Source constructor-argument suffix and compact Nat literal cases.
Intentionally mirrors even malformed-rule behavior (zero fields for succ)
until authenticated stock recursor metadata supplies exact field counts. -/
def fields (m : MajorView α) (n : Nat) : List α :=
  match m with
  | .ctor _ as => SleanSourceExtract.suffixFields as n
  | .natZero _ => []
  | .natSucc _ pred => if n == 1 then [pred] else []

structure Selection (α : Type) where
  ruleIndex : Nat
  rhsId : Nat
  arguments : List α
  deriving DecidableEq

/-- Exact ordinary recursor selection and argument assembly model after
authenticated declaration, major normalization and ordered value-spine
readback. Universe substitution/evaluation/cache and mk_apps are separate. -/
def reduceArgs (r : RecMeta) (rules : List Rule) (args : List α)
    (major : MajorView α) (levelCount : Nat) (natEnabled : Bool) :
    Option (Selection α) :=
  if majorIndex r >= args.length then none
  else if (match major with | .ctor .. => false | _ => !natEnabled) then none
  else do
    let (ctor,k) := majorInfo major
    let (i,rule) ← findRule rules ctor
    if rule.nfields > k || levelCount != r.uvars then none
    else return ⟨i,rule.rhsId,SleanSourceExtract.assemble args (firstIndex r) (majorIndex r) (fields major rule.nfields)⟩

theorem split_prefix (r : RecMeta) (pre indices extra : List α) (major : α)
    (hp : pre.length = firstIndex r) (hi : indices.length = r.indices) :
    (pre ++ indices ++ major::extra).take (firstIndex r) = pre ∧
    (pre ++ indices ++ major::extra).drop (majorIndex r+1) = extra := by
  constructor
  · rw [List.append_assoc, ← hp, List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  · have h : (pre++indices).length = majorIndex r := by simp [List.length_append,hp,hi,majorIndex,SleanSourceExtract.majorIndex,SleanSourceExtract.firstIndex,firstIndex]
    rw [← h, ← List.drop_drop, List.drop_append_length]
    rfl

theorem ctor_fields (params fields' : List α) (c : Nat) :
    fields (.ctor c (params++fields')) fields'.length = fields' := by
  simp [fields,SleanSourceExtract.suffixFields,List.length_append,List.drop_append_length]

theorem ordinary_ctor_exact (r : RecMeta) (rules : List Rule)
    (pre indices extra params fields' : List α) (major : α)
    (i : Nat) (q : Rule)
    (hp : pre.length = firstIndex r) (hi : indices.length = r.indices)
    (hf : q.nfields = fields'.length)
    (hs : findRule rules q.ctor = some (i,q)) :
    reduceArgs r rules (pre++indices++major::extra) (.ctor q.ctor (params++fields')) r.uvars true =
      some ⟨i,q.rhsId,pre++fields'++extra⟩ := by
  have hlen : majorIndex r < (pre++indices++major::extra).length := by
    simp [List.length_append,hp,hi,majorIndex,SleanSourceExtract.majorIndex,SleanSourceExtract.firstIndex,firstIndex]
  have hfields : q.nfields ≤ (params++fields').length := by simp [hf]
  obtain ⟨hpre,hpost⟩ := split_prefix r pre indices extra major hp hi
  simp only [List.append_assoc] at hpre hpost
  simp only [List.length_append,List.length_cons,Nat.add_assoc] at hlen
  simp [reduceArgs,SleanSourceExtract.assemble,hlen,majorInfo,hs,hfields,hpre,hpost,hf,ctor_fields]

theorem ordinary_nat_zero_exact (r : RecMeta) (rules : List Rule)
    (pre indices extra : List α) (major : α) (i : Nat) (q : Rule)
    (hp : pre.length = firstIndex r) (hi : indices.length = r.indices)
    (hf : q.nfields = 0) (hs : findRule rules q.ctor = some (i,q)) :
    reduceArgs r rules (pre++indices++major::extra) (.natZero q.ctor) r.uvars true =
      some ⟨i,q.rhsId,pre++extra⟩ := by
  have hlen : majorIndex r < (pre++indices++major::extra).length := by
    simp [List.length_append,hp,hi,majorIndex,SleanSourceExtract.majorIndex,SleanSourceExtract.firstIndex,firstIndex]
  obtain ⟨hpre,hpost⟩ := split_prefix r pre indices extra major hp hi
  simp only [List.append_assoc] at hpre hpost
  simp only [List.length_append,List.length_cons,Nat.add_assoc] at hlen
  simp [reduceArgs,SleanSourceExtract.assemble,hlen,majorInfo,hs,hf,fields,hpre,hpost]

theorem ordinary_nat_succ_exact (r : RecMeta) (rules : List Rule)
    (pre indices extra : List α) (major pred : α) (i : Nat) (q : Rule)
    (hp : pre.length = firstIndex r) (hi : indices.length = r.indices)
    (hf : q.nfields = 1) (hs : findRule rules q.ctor = some (i,q)) :
    reduceArgs r rules (pre++indices++major::extra) (.natSucc q.ctor pred) r.uvars true =
      some ⟨i,q.rhsId,pre++[pred]++extra⟩ := by
  have hlen : majorIndex r < (pre++indices++major::extra).length := by
    simp [List.length_append,hp,hi,majorIndex,SleanSourceExtract.majorIndex,SleanSourceExtract.firstIndex,firstIndex]
  obtain ⟨hpre,hpost⟩ := split_prefix r pre indices extra major hp hi
  simp only [List.append_assoc] at hpre hpost
  simp only [List.length_append,List.length_cons,Nat.add_assoc] at hlen
  simp [reduceArgs,SleanSourceExtract.assemble,hlen,majorInfo,hs,hf,fields,hpre,hpost]

theorem disabled_nat_reject (r : RecMeta) (rules : List Rule) (args : List α) c p u :
    reduceArgs r rules args (.natSucc c p) u false = none := by simp [reduceArgs]

#print axioms findRule_sound
#print axioms cachedRule_exact
#print axioms split_prefix
#print axioms ctor_fields
#print axioms ordinary_ctor_exact
#print axioms ordinary_nat_zero_exact
#print axioms ordinary_nat_succ_exact
#print axioms disabled_nat_reject
end SleanIota