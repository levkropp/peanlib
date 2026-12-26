namespace Peanlib.WalkBypass
open SimpleGraph SimpleGraph.Walk Peanlib.WalkFind Peanlib.WalkFindConsequences Peanlib.WalkLength Peanlib.WalkIndex Peanlib.WalkSupport Peanlib.ScopeListSum

abbrev NP (P Q:Prop) := (P→Q→False)→False
abbrev TCell (a b i x:Nat) := NP (NLt x ((i+1)*b+1)) (NEx fun q=>a=q*((i+1)*b+1)+x)
abbrev StepG (x y:Nat) := (y=x+1→False)→NLe y x
abbrev LawG (a b n:Nat) := ∀ i x y:Nat,NLt i n→TCell a b i x→TCell a b (i+1) y→StepG x y
abbrev TraceG (n m:Nat) := NEx fun a=>NEx fun b=>NP (TCell a b 0 0) (NP (TCell a b n m) (LawG a b n))
abbrev TraceCert := NP (TraceG 0 0) (NP (∀ n m t,TraceG n m→StepG m t→TraceG (n+1) t) (∀ n m,TraceG n m→NLe m n))
abbrev Combo := NP Cert TraceCert

theorem findCert (c:Combo) : Cert := fun deny=>c (fun a _=>a deny)

theorem traceZero (c:Combo) : TraceG 0 0 := fun deny=>c (fun _ new=>new (fun base _=>base deny))

theorem traceStep (c:Combo) {n m t:Nat} (h:TraceG n m) (step:StepG m t) : TraceG (n+1) t := by
  intro deny
  apply c
  intro _ new
  apply new
  intro _ rest
  apply rest
  intro next _
  exact next n m t h step deny

theorem traceBound (c:Combo) {n m:Nat} (h:TraceG n m) : m≤n := by
  apply (nLeIff _ _).mp
  intro deny
  apply c
  intro _ new
  apply new
  intro _ rest
  apply rest
  intro _ bound
  exact bound n m h deny

theorem nativeTrace (c:Combo) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V}
    (p:G.Walk a b) : TraceG p.length (bypassCF p).length := by
  induction p with
  | nil=>exact traceZero c
  | @cons a d b e p ih=>
    rw [bypassCF]
    letI : Decidable (a∈(bypassCF p).support):=decMemCF a (bypassCF p).support
    by_cases h:a∈(bypassCF p).support
    · rw [dif_pos h]
      apply traceStep c ih
      intro _
      exact (nLeIff _ _).mpr (dropLenLePA (findCert c) (bypassCF p) a h)
    · rw [dif_neg h]
      apply traceStep c ih
      intro deny
      exact False.elim (deny rfl)

theorem bypassLenTracePA (c:Combo) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V}
    (p:G.Walk a b) : (bypassCF p).length≤p.length :=
  traceBound c (nativeTrace c p)

theorem bypassEqTracePA (c:Combo) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V}
    (p:G.Walk a b) (h:p.length≤(bypassCF p).length) : bypassCF p=p := by
  have e:(bypassCF p).length=p.length:=Nat.le_antisymm (bypassLenTracePA c p) h
  apply walkExtSupportPA (walkC (findCert c))
  apply (bypassSupportPA (findCert c) p).eq_of_length_le
  rw [walkSupportLengthPA (arithC (walkC (findCert c))),walkSupportLengthPA (arithC (walkC (findCert c))),e]

theorem bypassFixedTracePA (c:Combo) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a b:V}
    {p:G.Walk a b} (h:p.IsPath) : bypassCF p=p :=
  bypassEqTracePA c p (Nat.le_of_eq (bypassNoDeleteLenPA (findCert c) p h.support_nodup).symm)

theorem cycleLenTracePA (c:Combo) {V:Type u} [DecidableEq V] {G:SimpleGraph V} {a:V}
    (p:G.Walk a a) : (cycleBypassCF p).length≤p.length := by
  cases p with
  | nil=>exact Nat.le_refl _
  | cons e p=>exact Nat.succ_le_succ (bypassLenTracePA c p)
end Peanlib.WalkBypass
