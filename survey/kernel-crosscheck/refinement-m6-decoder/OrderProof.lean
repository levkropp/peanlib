import OrderModel
namespace DecoderBinding

theorem step_refs {s t : Counts} {e : Event} (h : step s e = some t) :
    ∀ r ∈ e.refs, r.2 < s.get r.1 := by
  by_cases q : e.refs.all (referenceOK s)
  · intro r hr
    have hh := List.all_eq_true.mp q r hr
    exact of_decide_eq_true hh
  · simp [step,q] at h

theorem step_none {s t : Counts} {e : Event} (h : step s e = some t)
    (p : e.publish = none) : t = s := by
  have q : e.refs.all (referenceOK s) = true := List.all_eq_true.mpr (fun r hr => decide_eq_true (step_refs h r hr))
  simpa [step,q,p] using h.symm

theorem step_some {s t : Counts} {e : Event} {k : Kind} {i : Nat}
    (h : step s e = some t) (p : e.publish = some (k,i)) :
    i = s.get k ∧ i < 2^31 ∧ t = s.put k (i+1) := by
  have q : e.refs.all (referenceOK s) = true := List.all_eq_true.mpr (fun r hr => decide_eq_true (step_refs h r hr))
  simp only [step,q,if_true,p] at h
  split at h
  · rename_i good
    exact ⟨good.1,good.2,Option.some.inj h.symm⟩
  · contradiction

def InitialSeen (k : Kind) (i : Nat) : Prop :=
  match k with
  | .name | .level => i = 0
  | .expr => False

def Seen (history : List Event) (k : Kind) (i : Nat) : Prop :=
  InitialSeen k i ∨ ∃ e ∈ history, e.publish = some (k,i)

def Precisely (history : List Event) (s : Counts) : Prop :=
  ∀ k i, Seen history k i ↔ i < s.get k

theorem precise_initial : Precisely [] initial := by
  intro k i
  cases k <;> simp [Seen,InitialSeen,initial,Counts.get]

theorem seen_cons (e : Event) (h : List Event) (k : Kind) (i : Nat) :
    Seen (e::h) k i ↔ Seen h k i ∨ e.publish = some (k,i) := by
  simp only [Seen,List.mem_cons]
  constructor
  · rintro (hi | ⟨x,hx,p⟩)
    · exact Or.inl (Or.inl hi)
    · rcases hx with rfl | hh
      · exact Or.inr p
      · exact Or.inl (Or.inr ⟨x,hh,p⟩)
  · rintro ((hi | ⟨x,hx,p⟩) | p)
    · exact Or.inl hi
    · exact Or.inr ⟨x,Or.inr hx,p⟩
    · exact Or.inr ⟨e,Or.inl rfl,p⟩

theorem step_preserves_precise {s t : Counts} {e : Event} {history : List Event}
    (inv : Precisely history s) (h : step s e = some t) :
    Precisely (e::history) t := by
  intro k i
  rw [seen_cons,inv k i]
  cases p : e.publish with
  | none =>
    have tt := step_none h p
    simp [tt,p]
  | some pub =>
    rcases pub with ⟨l,x⟩
    obtain ⟨hx,_,tt⟩ := step_some h p
    subst x
    subst t
    by_cases kl : k = l
    · subst l
      simp only [get_put_same,p,Option.some.injEq,Prod.mk.injEq,true_and]
      omega
    · simp only [get_put_other _ _ _ _ kl,p,Option.some.injEq,Prod.mk.injEq]
      simp [Ne.symm kl]

theorem step_references_defined {s t : Counts} {e : Event} {history : List Event}
    (inv : Precisely history s) (h : step s e = some t) :
    ∀ r ∈ e.refs, Seen history r.1 r.2 := by
  intro r hr
  exact (inv _ _).mpr (step_refs h r hr)

theorem step_publication_fresh {s t : Counts} {e : Event} {history : List Event}
    (inv : Precisely history s) (h : step s e = some t) :
    ∀ k i, e.publish = some (k,i) → ¬ Seen history k i := by
  intro k i p hi
  obtain ⟨eqi,_,_⟩ := step_some h p
  have hi' := (inv k i).mp hi
  omega

/-- All event references resolve to earlier accepted records, and each publication
is globally fresh in typed namespace. No assumption about concrete input shape. -/
inductive ValidTrace : List Event → List Event → Prop
  | nil : ValidTrace history []
  | cons :
      (∀ r ∈ e.refs, Seen history r.1 r.2) →
      (∀ k i, e.publish = some (k,i) → ¬Seen history k i) →
      ValidTrace (e::history) rest →
      ValidTrace history (e::rest)

theorem run_valid {s t : Counts} {history es : List Event}
    (inv : Precisely history s) (h : run s es = some t) :
    ValidTrace history es ∧ Precisely (es.reverse ++ history) t := by
  induction es generalizing s history with
  | nil =>
    simp [run] at h
    subst t
    exact ⟨.nil,by simpa using inv⟩
  | cons e rest ih =>
    simp only [run] at h
    cases hs : step s e with
    | none => simp [hs] at h
    | some mid =>
      simp [hs] at h
      have i := step_preserves_precise inv hs
      obtain ⟨v,p⟩ := ih i h
      refine ⟨.cons (step_references_defined inv hs) (step_publication_fresh inv hs) v,?_⟩
      simpa [List.reverse_cons,List.append_assoc] using p

theorem accepted_envelope {es : List Event} {t : Counts}
    (h : run initial es = some t) :
    ValidTrace [] es ∧ Precisely es.reverse t := by
  simpa using run_valid precise_initial h

#print axioms step_refs
#print axioms step_publication_fresh
#print axioms step_preserves_precise
#print axioms accepted_envelope
end DecoderBinding

