import Lean
import PolicyModel
namespace StrictExport
structure Decl where
  name : Nat
  kind : Kind
  roots : List Nat
  related : List Nat
def names (ds : List Decl) := ds.map Decl.name
def allowedDecls (ds : List Decl) : Bool :=
  ds.all fun d => allowed d.kind && d.related.all (fun n => (names ds).contains n)
def Good (ns : List Nat) (read : Nat → Option Node) (e : Nat) : Prop :=
  ∃ x, read e = some x ∧ x.admissible = true ∧ ∀ n ∈ x.refs, n ∈ ns
/-- Successful finite refinement of the Rust while-pop loop; set membership models HashSet.
The order of the worklist is next-first, so the Vec implementation is represented reversed. -/
inductive Visit (ns : List Nat) (read : Nat → Option Node) :
    List Nat → List Nat → List Nat → Prop
  | done : Visit ns read seen [] seen
  | skip : e ∈ seen → Visit ns read seen todo out → Visit ns read seen (e::todo) out
  | step : e ∉ seen → read e = some x → x.admissible = true →
      (∀ n ∈ x.refs, n ∈ ns) →
      Visit ns read (e::seen) (x.children ++ todo) out →
      Visit ns read seen (e::todo) out

def Invariant (ns : List Nat) (read : Nat → Option Node)
    (roots seen todo : List Nat) : Prop :=
  (∀ i ∈ roots, i ∈ seen ∨ i ∈ todo) ∧
  (∀ i ∈ seen, Good ns read i) ∧
  (∀ i ∈ seen, ∀ x, read i = some x → ∀ c ∈ x.children, c ∈ seen ∨ c ∈ todo)

theorem visit_sound {read : Nat → Option Node} (v : Visit ns read seen todo out)
    (inv : Invariant ns read roots seen todo) :
    Invariant ns read roots out [] := by
  induction v with
  | done => exact inv
  | skip he _ ih =>
    apply ih
    rcases inv with ⟨hr,hg,hc⟩
    refine ⟨?_,hg,?_⟩
    · intro i hi
      specialize hr i hi
      rcases hr with hs | ht
      · exact Or.inl hs
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact Or.inl he
        · exact Or.inr ht
    · intro i hi x hx c hchild
      specialize hc i hi x hx c hchild
      rcases hc with hs | ht
      · exact Or.inl hs
      · simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact Or.inl he
        · exact Or.inr ht
  | @step e seen x todo out hnew hread hadm href v ih =>
    apply ih
    rcases inv with ⟨hr,hg,hc⟩
    refine ⟨?_,?_,?_⟩
    · intro i hi
      specialize hr i hi
      simp only [List.mem_cons, List.mem_append] at hr ⊢
      grind
    · intro i hi
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · exact ⟨x,hread,hadm,href⟩
      · exact hg i hi
    · intro i hi y hy c hchild
      simp only [List.mem_cons] at hi
      rcases hi with rfl | hi
      · rw [hread] at hy
        cases hy
        exact Or.inr (List.mem_append_left _ hchild)
      · specialize hc i hi y hy c hchild
        simp only [List.mem_cons, List.mem_append] at hc ⊢
        grind

inductive Reach (read : Nat → Option Node) (roots : List Nat) : Nat → Prop
  | root : i ∈ roots → Reach read roots i
  | child : Reach read roots i → read i = some x → c ∈ x.children → Reach read roots c

theorem all_reachable_good {read : Nat → Option Node} (v : Visit ns read [] roots out) (h : Reach read roots i) :
    Good ns read i := by
  have inv : Invariant ns read roots [] roots := by
    refine ⟨?_,?_,?_⟩ <;> simp
  obtain ⟨hr,hg,hc⟩ := visit_sound v inv
  have reachMem : ∀ j, Reach read roots j → j ∈ out := by
    intro j hj
    induction hj with
    | root hm => simpa using hr _ hm
    | child _ he hm ih => simpa using hc _ ih _ he _ hm
  exact hg _ (reachMem _ h)

/-- No accepted declaration is axiom, quot, opaque, unsafe, or partial.
    Also closure of each declaration's explicit metadata. -/
theorem allowedDecls_sound (h : allowedDecls ds = true) (hd : d ∈ ds) :
    allowed d.kind = true ∧ ∀ n ∈ d.related, n ∈ names ds := by
  simp [allowedDecls, List.all_eq_true] at h
  exact h d hd

theorem target_bound (candidate expected : List UInt8) (equal : candidate == expected) :
    candidate = expected := by simpa using equal

/-- Every syntactically referenced declaration in the successfully traversed
    target closure belongs to the permitted, audited whole-export declaration set. -/
theorem reachable_reference_allowed {read : Nat → Option Node}
    (ha : allowedDecls ds = true) (v : Visit (names ds) read [] roots out)
    (reach : Reach read roots e) (atNode : read e = some x) (hn : n ∈ x.refs) :
    ∃ d ∈ ds, d.name = n ∧ allowed d.kind = true := by
  obtain ⟨y,hy,_,hrefs⟩ := all_reachable_good v reach
  rw [atNode] at hy
  cases hy
  have hmem : n ∈ names ds := hrefs n hn
  simp only [names, List.mem_map] at hmem
  obtain ⟨d,hd,he⟩ := hmem
  exact ⟨d,hd,he,(allowedDecls_sound ha hd).1⟩

theorem forbidden_none (h : allowedDecls ds = true) (d : Decl) (hd : d ∈ ds) :
    d.kind ≠ .axiom ∧ d.kind ≠ .quot ∧ d.kind ≠ .opaque ∧
    d.kind ≠ .unsafeDef ∧ d.kind ≠ .partialDef ∧
    d.kind ≠ .unsafeInduct ∧ d.kind ≠ .unsafeCtor ∧ d.kind ≠ .unsafeRec := by
  have ha := (allowedDecls_sound h hd).1
  cases hk : d.kind <;> simp_all [allowed]

theorem execVisit_refines {read : Nat → Option Node}
    (h : execVisit ns read f seen todo = some out) : Visit ns read seen todo out := by
  induction f generalizing seen todo with
  | zero =>
    cases todo with
    | nil => simp [execVisit] at h; subst out; exact .done
    | cons e todo => simp [execVisit] at h
  | succ f ih =>
    cases todo with
    | nil => simp [execVisit] at h; subst out; exact .done
    | cons e todo =>
      cases hr : read e with
      | none => simp [execVisit,hr] at h
      | some x =>
        by_cases hm : e ∈ seen
        · simp [execVisit,hr,hm] at h
          exact .skip hm (ih h)
        · simp [execVisit,hr,hm] at h
          exact .step hm hr h.1.1 h.1.2 (ih h.2)

theorem exec_reachable_good {read : Nat → Option Node}
    (h : execVisit ns read f [] roots = some out) (r : Reach read roots i) :
    Good ns read i := all_reachable_good (execVisit_refines h) r

#print axioms execVisit_refines
#print axioms exec_reachable_good
#print axioms reachable_reference_allowed
#print axioms forbidden_none
#print axioms visit_sound
#print axioms all_reachable_good
#print axioms allowedDecls_sound
#print axioms target_bound
end StrictExport