import Lean4Lean.Theory.Typing.Lemmas
open Lean4Lean
namespace SleanConv
/-- Actual Rust zipped comparisons only succeed when every pair succeeds
and the argument counts are equal. Evaluation order in def_eq_args is reversed. -/
def pairs (eq : α → β → Bool) : List α → List β → Bool
  | [],[] => true
  | a::as,b::bs => eq a b && pairs eq as bs
  | _,_ => false

theorem pairs_iff (eq : α → β → Bool) (as : List α) (bs : List β) :
    pairs eq as bs = true ↔ List.Forall₂ (fun a b => eq a b = true) as bs := by
  induction as generalizing bs with
  | nil => cases bs <;> constructor <;> intro h <;> first | exact .nil | rfl | cases h
  | cons a as ih =>
    cases bs with
    | nil => constructor <;> intro h <;> cases h
    | cons b bs =>
      simp only [pairs,Bool.and_eq_true,ih]
      constructor
      · intro ⟨h1,h2⟩; exact .cons h1 h2
      · intro h; cases h; exact ⟨‹_›,‹_›⟩

def sourceArgs (eq : α→β→Bool) (as : List α) (bs : List β) : Bool :=
  pairs eq as.reverse bs.reverse

theorem sourceArgs_iff (eq : α→β→Bool) (as : List α) (bs : List β) :
    sourceArgs eq as bs = true ↔ List.Forall₂ (fun a b => eq a b = true) as bs := by
  rw [sourceArgs,pairs_iff,Lean4Lean.List.Forall₂.reverse]

variable {env : VEnv} {U : Nat} {G : List VExpr}
/-- Left-typed argument sequence. Conversion retains the exact dependent
result type, substituting each left argument in source order. -/
inductive ArgTypes (env : VEnv) (U : Nat) (G : List VExpr) :
    VExpr → List VExpr → VExpr → Prop where
  | nil : ArgTypes env U G T [] T
  | cons : env.HasType U G a A → ArgTypes env U G (B.inst a) as T →
    ArgTypes env U G (.forallE A B) (a::as) T

def apps (f : VExpr) (args : List VExpr) : VExpr := args.foldl VExpr.app f

/-- Actual recursive defeq is untyped at runtime. To use its result in a
typed judgment, its soundness contract must transport equality to the
left argument's independently established type. This is NOT assumed to
have been proved for full Rust defeq. Under that explicit premise, the
application spine assembly proof is universal and dependent. -/
theorem applyPairs (eq : VExpr → VExpr → Bool)
    (pairSound : ∀ {a b A}, eq a b = true → env.HasType U G a A →
      env.IsDefEq U G a b A)
    (t : ArgTypes env U G F as T)
    (h : List.Forall₂ (fun a b => eq a b = true) as bs)
    (head : env.IsDefEq U G f g F) :
    env.IsDefEq U G (apps f as) (apps g bs) T := by
  induction t generalizing bs f g with
  | nil => cases h; exact head
  | cons ha rest ih =>
    cases h with
    | cons hab htail =>
      simp only [apps,List.foldl_cons]
      exact ih htail (.appDF head (pairSound hab ha))

theorem sourceArgs_sound (eq : VExpr → VExpr → Bool)
    (pairSound : ∀ {a b A}, eq a b = true → env.HasType U G a A →
      env.IsDefEq U G a b A)
    (t : ArgTypes env U G F as T)
    (h : sourceArgs eq as bs = true)
    (head : env.IsDefEq U G f g F) :
    env.IsDefEq U G (apps f as) (apps g bs) T :=
  applyPairs eq pairSound t ((sourceArgs_iff eq as bs).mp h) head

theorem sourceApp_sound (eq : VExpr → VExpr → Bool)
    (pairSound : ∀ {a b A}, eq a b = true → env.HasType U G a A →
      env.IsDefEq U G a b A)
    (t : ArgTypes env U G F as T)
    (headOK : eq f g = true) (headType : env.HasType U G f F)
    (h : pairs eq as bs = true) :
    env.IsDefEq U G (apps f as) (apps g bs) T :=
  applyPairs eq pairSound t ((pairs_iff eq as bs).mp h) (pairSound headOK headType)

/-- For accepted proof-irrel: checked types P and Q, is_prop(P), and
recursive comparison of the propositions at sort zero. -/
theorem proofIrrel_sound (hP : env.HasType U G P (.sort .zero))
    (ht : env.HasType U G t P) (hs : env.HasType U G s Q)
    (hEq : env.IsDefEq U G P Q (.sort .zero)) :
    env.IsDefEq U G t s P :=
  .proofIrrel hP ht (.defeqDF (.symm hEq) hs)

/-- Actual lambda eta expansion allocates a locally fresh binder and
applies the right side to it. If arena readback is the stated de Bruijn
expansion and recursive comparison is sound, equality holds. -/
theorem eta_sound (hs : env.HasType U G s (.forallE A B))
    (recursive : env.IsDefEq U G t (.lam A (.app s.lift (.bvar 0))) (.forallE A B)) :
    env.IsDefEq U G t s (.forallE A B) :=
  .trans recursive (.eta hs)

#print axioms pairs_iff
#print axioms sourceArgs_iff
#print axioms applyPairs
#print axioms sourceArgs_sound
#print axioms sourceApp_sound
#print axioms proofIrrel_sound
#print axioms eta_sound
end SleanConv