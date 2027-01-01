-- Self-contained GosperWitnessPA.Peanis certificate. Use Lean 4.33.1. See exported at the end.
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace GosperWitnessPA.Peanis
-- The default constructor .injEq helpers use propositional extensionality.
set_option genInjectivity false

inductive Term where
  | var (i : Nat)
  | zero
  | succ (a : Term)
  | add (a b : Term)
  | mul (a b : Term)
  deriving DecidableEq, Repr

inductive Form where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Form)
  | allN (body : Form)
  | allS (body : Form)
  deriving DecidableEq, Repr

def push {α : Type} (x : α) (xs : Nat → α) : Nat → α
  | 0 => x
  | n+1 => xs n

def Term.sub (σ : Nat → Term) : Term → Term
  | .var i => σ i
  | .zero => .zero
  | .succ t => .succ (t.sub σ)
  | .add t u => .add (t.sub σ) (u.sub σ)
  | .mul t u => .mul (t.sub σ) (u.sub σ)

def Term.up (t : Term) := t.sub (fun i => .var (i+1))

structure Sub where
  num : Nat → Term := Term.var
  set : Nat → Nat := id

def Sub.liftN (σ : Sub) : Sub :=
  { σ with num := push (.var 0) (fun i => (σ.num i).up) }

def Sub.liftS (σ : Sub) : Sub :=
  { σ with set := push 0 (fun i => σ.set i + 1) }

def Form.sub (σ : Sub) : Form → Form
  | .bot => .bot
  | .eq a b => .eq (a.sub σ.num) (b.sub σ.num)
  | .mem a i => .mem (a.sub σ.num) (σ.set i)
  | .imp a b => .imp (a.sub σ) (b.sub σ)
  | .allN p => .allN (p.sub σ.liftN)
  | .allS p => .allS (p.sub σ.liftS)

namespace Form
def upN (p : Form) := p.sub { num := fun i => .var (i+1) }
def upS (p : Form) := p.sub { set := Nat.succ }
def atN (p : Form) (t : Term) := p.sub { num := push t Term.var }
def atS (p : Form) (i : Nat) := p.sub { set := push i id }
def step (p : Form) := p.sub { num := push (.succ (.var 0)) (fun i => .var (i+1)) }

def neg (a : Form) := imp a bot
def conj (a b : Form) := (imp a b.neg).neg
def iff (a b : Form) := conj (imp a b) (imp b a)
def exN (p : Form) := (allN p.neg).neg
def exS (p : Form) := (allS p.neg).neg

/-- Set parameters are legal. Bound set variables are not. -/
def arith : Form → Bool
  | .imp a b => a.arith && b.arith
  | .allN p => p.arith
  | .allS _ => false
  | .eq .. | .bot | .mem .. => true

/-- The smaller signature of first-order PA also excludes membership. -/
def firstOrder : Form → Bool
  | .imp a b => a.firstOrder && b.firstOrder
  | .allN p => p.firstOrder
  | .allS _ | .mem .. => false
  | .eq .. | .bot => true

def inductionAx (p : Form) :=
  imp (p.atN .zero) (imp (allN (imp p p.step)) (allN p))

/-- The new set cannot occur in its defining formula. -/
def comprehension (p : Form) :=
  exS (allN (iff (mem (.var 0) 0) p.upS))
end Form

def Term.scoped (n : Nat) : Term → Bool
  | .var i => decide (i < n)
  | .zero => true
  | .succ a => a.scoped n
  | .add a b | .mul a b => a.scoped n && b.scoped n

def Form.scoped (n s : Nat) : Form → Bool
  | .bot => true
  | .eq a b => a.scoped n && b.scoped n
  | .mem a i => a.scoped n && decide (i < s)
  | .imp a b => a.scoped n s && b.scoped n s
  | .allN p => p.scoped (n+1) s
  | .allS p => p.scoped n (s+1)

end GosperWitnessPA.Peanis



namespace GosperWitnessPA.Peanis
set_option genInjectivity false

inductive Theory where
  | pa
  | aca0
  deriving DecidableEq, Repr

def Theory.permits (m : Theory) (p : Form) : Bool :=
  match m with
  | .pa => p.firstOrder
  | .aca0 => true

inductive Law where
  | refl (t : Term)
  | injective (a b : Term)
  | nonzero (a : Term)
  | addZero (a : Term)
  | addSucc (a b : Term)
  | mulZero (a : Term)
  | mulSucc (a b : Term)
  deriving Repr

def Law.claim : Law → Form
  | .refl a => .eq a a
  | .injective a b => .imp (.eq a.succ b.succ) (.eq a b)
  | .nonzero a => .neg (.eq a.succ .zero)
  | .addZero a => .eq (.add a .zero) a
  | .addSucc a b => .eq (.add a b.succ) (.succ (.add a b))
  | .mulZero a => .eq (.mul a .zero) .zero
  | .mulSucc a b => .eq (.mul a b.succ) (.add (.mul a b) a)

/-- Declarative calculus. A fresh variable is introduced by shifting all
    hypotheses. The extra slot in a rewrite motive is a number variable. -/
inductive Derives (m : Theory) : List Form → Form → Prop where
  | hyp : p ∈ Γ → Derives m Γ p
  | law (l : Law) : Derives m Γ l.claim
  | intro : m.permits a → Derives m (a :: Γ) b → Derives m Γ (.imp a b)
  | app : m.permits a → Derives m Γ (.imp a b) → Derives m Γ a → Derives m Γ b
  | dne : Derives m Γ p.neg.neg → Derives m Γ p
  | genN : Derives m (Γ.map Form.upN) p → Derives m Γ (.allN p)
  | genS : m = .aca0 → Derives m (Γ.map Form.upS) p → Derives m Γ (.allS p)
  | specN (t : Term) : m.permits p → Derives m Γ (.allN p) → Derives m Γ (p.atN t)
  | specS (i : Nat) : m = .aca0 → Derives m Γ (.allS p) → Derives m Γ (p.atS i)
  | subst (p : Form) : m.permits p → Derives m Γ (.eq a b) →
      Derives m Γ (p.atN a) → Derives m Γ (p.atN b)
  | ind (p : Form) : m.permits p → p.arith → Derives m Γ p.inductionAx
  | comp (p : Form) : m = .aca0 → p.arith → Derives m Γ p.comprehension

/-- Finite certificates with no embedded Lean proofs, functions or oracles. -/
inductive Proof where
  | hole
  | hyp
  | law (l : Law)
  | intro (body : Proof)
  | app (a : Form) (f x : Proof)
  | dne (d : Proof)
  | genN (d : Proof)
  | genS (d : Proof)
  | specN (p : Form) (t : Term) (d : Proof)
  | specS (p : Form) (i : Nat) (d : Proof)
  | subst (p : Form) (a b : Term) (e d : Proof)
  | ind (p : Form)
  | comp (p : Form)
  deriving Repr

/-- Keep membership computational without the axioms of the generic instance. -/
def decHyp (p : Form) : (l : List Form) → Decidable (p ∈ l)
  | [] => isFalse (fun h => nomatch h)
  | q :: qs =>
    if e : p = q then isTrue (e.symm ▸ List.Mem.head _)
    else match decHyp p qs with
      | isTrue h => isTrue (.tail _ h)
      | isFalse h => isFalse (fun mem => by
          cases mem with
          | head => exact e rfl
          | tail _ ht => exact h ht)

def check (m : Theory) (Γ : List Form) (goal : Form) : Proof → Bool
  | .hole => false
  | .hyp => @decide _ (decHyp goal Γ)
  | .law l => decide (goal = l.claim)
  | .intro d => match goal with
    | .imp a b => m.permits a && check m (a :: Γ) b d
    | .bot | .eq .. | .mem .. | .allN .. | .allS .. => false
  | .app a f x => m.permits a && check m Γ (.imp a goal) f && check m Γ a x
  | .dne d => check m Γ goal.neg.neg d
  | .genN d => match goal with
    | .allN p => check m (Γ.map Form.upN) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allS .. => false
  | .genS d => match goal with
    | .allS p => decide (m = .aca0) && check m (Γ.map Form.upS) p d
    | .bot | .eq .. | .mem .. | .imp .. | .allN .. => false
  | .specN p t d => m.permits p && decide (goal = p.atN t) && check m Γ (.allN p) d
  | .specS p i d => decide (m = .aca0) && decide (goal = p.atS i) && check m Γ (.allS p) d
  | .subst p a b e d => m.permits p && decide (goal = p.atN b) &&
      check m Γ (.eq a b) e && check m Γ (p.atN a) d
  | .ind p => m.permits p && p.arith && decide (goal = p.inductionAx)
  | .comp p => decide (m = .aca0) && p.arith && decide (goal = p.comprehension)

/-- Only closed sentences with no outstanding hypotheses are theorems. -/
def accept (m : Theory) (goal : Form) (d : Proof) : Bool :=
  goal.scoped 0 0 && m.permits goal && check m [] goal d

end GosperWitnessPA.Peanis



namespace GosperWitnessPA.Peanis
set_option genInjectivity false

structure Env where
  num : Nat → Nat
  set : Nat → Nat → Prop

def Env.withN (ρ : Env) (n : Nat) : Env := { ρ with num := push n ρ.num }
def Env.withS (ρ : Env) (X : Nat → Prop) : Env := { ρ with set := push X ρ.set }

def Term.eval (ρ : Env) : Term → Nat
  | .var i => ρ.num i
  | .zero => 0
  | .succ a => (a.eval ρ).succ
  | .add a b => a.eval ρ + b.eval ρ
  | .mul a b => a.eval ρ * b.eval ρ

/-- Negative interpretation of classical logic. Equality on naturals is
    decidable. Membership in an arbitrary Lean predicate need not be. -/
def Holds (ρ : Env) : Form → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem a i => ¬¬ρ.set i (a.eval ρ)
  | .imp a b => Holds ρ a → Holds ρ b
  | .allN p => ∀ n, Holds (ρ.withN n) p
  | .allS p => ∀ X, Holds (ρ.withS X) p

theorem stable (ρ : Env) (p : Form) : (¬¬Holds ρ p) → Holds ρ p := by
  induction p generalizing ρ with
  | bot => exact fun h => h id
  | eq a b => unfold Holds; exact fun h => Decidable.byContradiction h
  | mem a i => exact fun h k => h (fun m => m k)
  | imp a b _ ih => exact fun h x => ih ρ (fun k => h (fun f => k (f x)))
  | allN a ih => exact fun h n => ih _ (fun k => h (fun f => k (f n)))
  | allS a ih => exact fun h X => ih _ (fun k => h (fun f => k (f X)))

theorem Term.eval_sub (t : Term) (σ : Nat → Term) (ρ δ : Env)
    (h : ∀ i, (σ i).eval ρ = δ.num i) : (t.sub σ).eval ρ = t.eval δ := by
  induction t with
  | var i => exact h i
  | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

theorem Term.eval_withS (t : Term) (ρ : Env) (X : Nat → Prop) :
    t.eval (ρ.withS X) = t.eval ρ := by
  induction t with
  | var | zero => rfl
  | succ a ih => exact congrArg Nat.succ ih
  | add a b ih ik => exact (congr (congrArg Nat.add ih) ik : Nat.add _ _ = Nat.add _ _)
  | mul a b ih ik => exact (congr (congrArg Nat.mul ih) ik : Nat.mul _ _ = Nat.mul _ _)

/-- Pointwise agreement avoids any need to identify environments as functions. -/
theorem holds_sub (p : Form) (σ : Sub) (ρ δ : Env)
    (hn : ∀ i, (σ.num i).eval ρ = δ.num i)
    (hs : ∀ i, ρ.set (σ.set i) = δ.set i) :
    Holds ρ (p.sub σ) ↔ Holds δ p := by
  induction p generalizing σ ρ δ with
  | bot => exact Iff.rfl
  | eq a b =>
    change ((a.sub _).eval _ = (b.sub _).eval _) ↔ (a.eval _ = b.eval _)
    rw [a.eval_sub σ.num ρ δ hn, b.eval_sub σ.num ρ δ hn]
  | mem a i =>
    change (¬¬ρ.set _ ((a.sub _).eval _)) ↔ (¬¬δ.set _ (a.eval _))
    rw [a.eval_sub σ.num ρ δ hn, hs i]
  | imp a b ia ib =>
    exact imp_congr (ia σ ρ δ hn hs) (ib σ ρ δ hn hs)
  | allN p ih =>
    apply forall_congr'
    intro n
    apply ih σ.liftN (ρ.withN n) (δ.withN n) _ hs
    intro i
    cases i with
    | zero => rfl
    | succ j =>
      exact ((σ.num j).eval_sub (fun k => .var (k+1)) (ρ.withN n) ρ
        (fun _ => rfl)).trans (hn j)
  | allS p ih =>
    apply forall_congr'
    intro X
    apply ih σ.liftS (ρ.withS X) (δ.withS X)
    · exact fun i => ((σ.num i).eval_withS ρ X).trans (hn i)
    · intro i
      cases i with
      | zero => rfl
      | succ j => exact hs j

theorem holds_upN (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.upN ↔ Holds ρ p :=
  holds_sub p { num := fun i => .var (i+1) } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_upS (ρ : Env) (X : Nat → Prop) (p : Form) :
    Holds (ρ.withS X) p.upS ↔ Holds ρ p :=
  holds_sub p { set := Nat.succ } _ _ (fun _ => rfl) (fun _ => rfl)

theorem holds_atN (ρ : Env) (t : Term) (p : Form) :
    Holds ρ (p.atN t) ↔ Holds (ρ.withN (t.eval ρ)) p := by
  apply holds_sub p { num := push t Term.var } ρ (ρ.withN (t.eval ρ)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_atS (ρ : Env) (j : Nat) (p : Form) :
    Holds ρ (p.atS j) ↔ Holds (ρ.withS (ρ.set j)) p := by
  apply holds_sub p { set := push j id } ρ (ρ.withS (ρ.set j)) (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem holds_step (ρ : Env) (n : Nat) (p : Form) :
    Holds (ρ.withN n) p.step ↔ Holds (ρ.withN (n+1)) p := by
  apply holds_sub p { num := push (.succ (.var 0)) (fun i => .var (i+1)) }
    (ρ.withN n) (ρ.withN (n+1)) _ (fun _ => rfl)
  intro i
  cases i <;> rfl

theorem induction_valid (ρ : Env) (p : Form) : Holds ρ p.inductionAx := by
  intro base step n
  induction n with
  | zero => exact (holds_atN ρ .zero p).mp base
  | succ n ih => exact (holds_step ρ n p).mp (step n ih)

theorem comprehension_valid (ρ : Env) (p : Form) : Holds ρ p.comprehension := by
  let X := fun n => Holds (ρ.withN n) p
  intro reject
  apply reject X
  intro n k
  have h := holds_upS (ρ.withN n) X p
  exact k (fun m => h.mpr (stable _ _ m)) (fun b c => c (h.mp b))

end GosperWitnessPA.Peanis



namespace GosperWitnessPA.Peanis

variable {m : Theory} {Γ : List Form} {p : Form} {d : Proof}

private theorem splitAnd {a b : Bool} (h : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | contradiction

private theorem joinAnd {a b : Bool} (ha : a) (hb : b) : (a && b) = true :=
  ha.symm ▸ hb.symm ▸ (show (true && true) = true from rfl)

theorem check_correct (h : check m Γ p d) : Derives m Γ p := by
  induction d generalizing Γ p with
  | hole => exact nomatch h
  | hyp => exact .hyp (@of_decide_eq_true _ (decHyp p Γ) h)
  | law l =>
    have e : p = l.claim := of_decide_eq_true h
    exact e.symm ▸ Derives.law l
  | intro d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ha, hb⟩ := splitAnd h
    exact .intro ha (ih hb)
  | app a f x ih ik =>
    obtain ⟨hfx, hx⟩ := splitAnd h
    obtain ⟨ha, hf⟩ := splitAnd hfx
    exact .app ha (ih hf) (ik hx)
  | dne d ih => exact .dne (ih h)
  | genN d ih =>
    cases p <;> try (change false = true at h; contradiction)
    exact .genN (ih h)
  | genS d ih =>
    cases p <;> try (change false = true at h; contradiction)
    obtain ⟨ok, hd⟩ := splitAnd h
    exact .genS (of_decide_eq_true ok) (ih hd)
  | specN a t d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specN t ok (ih hd)
  | specS a i d ih =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨ok, eq⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .specS i (of_decide_eq_true ok) (ih hd)
  | subst a t u e d ih ik =>
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨okEq, he⟩ := splitAnd guard
    obtain ⟨ok, eq⟩ := splitAnd okEq
    rw [of_decide_eq_true eq]
    exact .subst a ok (ih he) (ik hd)
  | ind a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .ind a ok ar
  | comp a =>
    obtain ⟨guard, eq⟩ := splitAnd h
    obtain ⟨ok, ar⟩ := splitAnd guard
    rw [of_decide_eq_true eq]
    exact .comp a (of_decide_eq_true ok) ar

theorem check_complete (h : Derives m Γ p) : ∃ d, check m Γ p d := by
  induction h with
  | hyp h => exact ⟨.hyp, @decide_eq_true _ (decHyp _ _) h⟩
  | law l => exact ⟨.law l, decide_eq_true rfl⟩
  | intro ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.intro d, joinAnd ok h⟩
  | @app a b Γ ok _ _ ih ik =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨x, hx⟩ := ik
    exact ⟨.app a f x, joinAnd (joinAnd ok hf) hx⟩
  | dne _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.dne d, h⟩
  | genN _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genN d, h⟩
  | genS ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.genS d, joinAnd (decide_eq_true ok) h⟩
  | @specN a Γ t ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specN a t d, joinAnd (joinAnd ok (decide_eq_true rfl)) h⟩
  | @specS Γ a i ok _ ih =>
    obtain ⟨d, h⟩ := ih
    exact ⟨.specS a i d, joinAnd (joinAnd (decide_eq_true ok) (decide_eq_true rfl)) h⟩
  | @subst Γ t u a ok _ _ ih ik =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨d, hd⟩ := ik
    exact ⟨.subst a t u e d, joinAnd (joinAnd (joinAnd ok (decide_eq_true rfl)) he) hd⟩
  | ind a ok ar => exact ⟨.ind a, joinAnd (joinAnd ok ar) (decide_eq_true rfl)⟩
  | comp a ok ar => exact ⟨.comp a, joinAnd (joinAnd (decide_eq_true ok) ar) (decide_eq_true rfl)⟩

theorem accept_iff :
    (∃ d, accept m p d) ↔ p.scoped 0 0 ∧ m.permits p ∧ Derives m [] p := by
  constructor
  · rintro ⟨d, h⟩
    obtain ⟨guard, hd⟩ := splitAnd h
    obtain ⟨sc, ok⟩ := splitAnd guard
    exact ⟨sc, ok, check_correct hd⟩
  · rintro ⟨sc, ok, der⟩
    obtain ⟨d, h⟩ := check_complete der
    exact ⟨d, joinAnd (joinAnd sc ok) h⟩

theorem Law.valid (ρ : Env) (l : Law) : Holds ρ l.claim := by
  cases l with
  | injective a b => exact fun e => Nat.succ.inj e
  | nonzero a => exact fun e => nomatch e
  | _ => rfl

private theorem mapOrigin {a : Form} {f : Form → Form} (h : a ∈ Γ.map f) :
    ∃ b ∈ Γ, f b = a := by
  induction Γ with
  | nil => exact nomatch h
  | cons x xs ih =>
    change a ∈ f x :: xs.map f at h
    cases h with
    | head => exact ⟨x, .head _, rfl⟩
    | tail _ ht =>
      obtain ⟨b, hb, eq⟩ := ih ht
      exact ⟨b, .tail _ hb, eq⟩

theorem sound (h : Derives m Γ p) (ρ : Env)
    (ctx : ∀ a ∈ Γ, Holds ρ a) : Holds ρ p := by
  induction h generalizing ρ with
  | hyp h => exact ctx _ h
  | law l => exact l.valid ρ
  | intro _ _ ih =>
    intro ha
    apply ih
    intro c hc
    cases hc with
    | head => exact ha
    | tail _ mem => exact ctx _ mem
  | app _ _ _ ih ik => exact ih ρ ctx (ik ρ ctx)
  | dne _ ih => exact stable _ _ (ih ρ ctx)
  | genN _ ih =>
    intro n
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upN ρ n a).mpr (ctx _ ha)
  | genS _ _ ih =>
    intro X
    apply ih
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mapOrigin hc
    exact (holds_upS ρ X a).mpr (ctx _ ha)
  | specN t _ _ ih => exact (holds_atN ρ t _).mpr (ih ρ ctx (t.eval ρ))
  | specS i _ _ ih => exact (holds_atS ρ i _).mpr (ih ρ ctx (ρ.set i))
  | @subst Γ a b q _ _ _ ih ik =>
    have eq : a.eval ρ = b.eval ρ := ih ρ ctx
    apply (holds_atN ρ b q).mpr
    rw [← eq]
    exact (holds_atN ρ a q).mp (ik ρ ctx)
  | ind a _ _ => exact induction_valid ρ a
  | comp a _ _ => exact comprehension_valid ρ a

theorem accept_sound (h : accept m p d) (ρ : Env) : Holds ρ p :=
  sound (accept_iff.mp ⟨d, h⟩).2.2 ρ (fun _ mem => nomatch mem)

def emptyEnv : Env := ⟨fun _ => 0, fun _ _ => False⟩

theorem consistent (m : Theory) : ¬ Derives m [] .bot :=
  fun h => sound h emptyEnv (fun _ mem => nomatch mem)

theorem rejectsFalse (m : Theory) (d : Proof) : ¬ accept m .bot d :=
  fun h => accept_sound h emptyEnv

end GosperWitnessPA.Peanis



namespace GosperWitnessPA.Peanis
set_option genInjectivity false

-- Avoid axiom dependencies introduced by optimized sparse matchers.
set_option backward.match.sparseCases false

/-- Readable connectives for Lean. The core stores conjunction and existence
    via negation, so a proof of the recovered statement uses classical logic. -/
inductive Surface where
  | bot
  | eq (a b : Term)
  | mem (a : Term) (i : Nat)
  | imp (a b : Surface)
  | allN (p : Surface)
  | allS (p : Surface)
  | conj (a b : Surface)
  | exN (p : Surface)
  | exS (p : Surface)

def Surface.lower : Surface → Form
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .imp a.lower b.lower
  | .allN p => .allN p.lower
  | .allS p => .allS p.lower
  | .conj a b => .conj a.lower b.lower
  | .exN p => .exN p.lower
  | .exS p => .exS p.lower

/-- Recover connectives only when they encode exactly the same core syntax. -/
def Surface.arrow : Surface → Surface → Surface
  | .allN (.imp a .bot), .bot => .exN a
  | .allS (.imp a .bot), .bot => .exS a
  | .imp a (.imp b .bot), .bot => .conj a b
  | a, b => .imp a b

def translate : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .mem t i
  | .imp a b => .arrow (translate a) (translate b)
  | .allN p => .allN (translate p)
  | .allS p => .allS (translate p)

theorem roundtrip (p : Form) : (translate p).lower = p := by
  induction p with
  | bot | eq | mem => rfl
  | imp a b ha hb =>
    have arrow (x y : Surface) : (x.arrow y).lower = .imp x.lower y.lower := by
      unfold Surface.arrow
      split <;> rfl
    exact (arrow (translate a) (translate b)).trans
      (congr (congrArg Form.imp ha) hb)
  | allN p h => exact congrArg Form.allN h
  | allS p h => exact congrArg Form.allS h

def Surface.denote (ρ : Env) : Surface → Prop
  | .bot => False
  | .eq a b => a.eval ρ = b.eval ρ
  | .mem t i => ρ.set i (t.eval ρ)
  | .imp a b => a.denote ρ → b.denote ρ
  | .allN p => ∀ n, p.denote (ρ.withN n)
  | .allS p => ∀ X, p.denote (ρ.withS X)
  | .conj a b => a.denote ρ ∧ b.denote ρ
  | .exN p => ∃ n, p.denote (ρ.withN n)
  | .exS p => ∃ X, p.denote (ρ.withS X)

/-- The unconditional export preserves the negative interpretation of
    membership. This translation is also used by the standalone printer. -/
def negative : Form → Surface
  | .bot => .bot
  | .eq a b => .eq a b
  | .mem t i => .imp (.imp (.mem t i) .bot) .bot
  | .imp a b => .imp (negative a) (negative b)
  | .allN p => .allN (negative p)
  | .allS p => .allS (negative p)

theorem negative_iff (p : Form) (ρ : Env) :
    Holds ρ p ↔ (negative p).denote ρ := by
  induction p generalizing ρ with
  | bot | eq | mem => exact Iff.rfl
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))

theorem export_negative {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) : (negative p).denote ρ :=
  (negative_iff p ρ).mp (accept_sound accepted ρ)

private theorem recover {P : Prop} (em : ∀ Q : Prop, Q ∨ ¬Q) (h : ¬¬P) : P :=
  (em P).elim id (fun no => False.elim (h no))

theorem Surface.equivalent (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Surface) (ρ : Env) :
    Holds ρ p.lower ↔ p.denote ρ := by
  induction p generalizing ρ with
  | bot | eq => exact Iff.rfl
  | mem t i => exact ⟨recover em, fun h k => k h⟩
  | imp a b ha hb => exact imp_congr (ha ρ) (hb ρ)
  | allN p h => exact forall_congr' (fun n => h (ρ.withN n))
  | allS p h => exact forall_congr' (fun X => h (ρ.withS X))
  | conj a b ha hb =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun x y => k ⟨(ha ρ).mp x, (hb ρ).mp y⟩))
    · intro h k
      exact k ((ha ρ).mpr h.1) ((hb ρ).mpr h.2)
  | exN p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun n hn => k ⟨n, (h _).mp hn⟩))
    · rintro ⟨n, hn⟩ k
      exact k n ((h _).mpr hn)
  | exS p h =>
    constructor
    · intro hyp
      exact recover em (fun k => hyp (fun X hx => k ⟨X, (h _).mp hx⟩))
    · rintro ⟨X, hx⟩ k
      exact k X ((h _).mpr hx)

theorem translation_iff (em : ∀ Q : Prop, Q ∨ ¬Q) (p : Form) (ρ : Env) :
    Holds ρ p ↔ (translate p).denote ρ := by
  have h := (translate p).equivalent em ρ
  rw [roundtrip] at h
  exact h

theorem export_correct {m : Theory} {p : Form} {d : Proof}
    (accepted : accept m p d) (ρ : Env) (em : ∀ Q : Prop, Q ∨ ¬Q) :
    (translate p).denote ρ :=
  (translation_iff em p ρ).mp (accept_sound accepted ρ)

end GosperWitnessPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace GosperWitnessPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``GosperWitnessPA.Peanis.Term.var
  | "z" => some ``GosperWitnessPA.Peanis.Term.zero
  | "s" => some ``GosperWitnessPA.Peanis.Term.succ
  | "+" => some ``GosperWitnessPA.Peanis.Term.add
  | "*" => some ``GosperWitnessPA.Peanis.Term.mul
  | "bot" => some ``GosperWitnessPA.Peanis.Form.bot
  | "=" => some ``GosperWitnessPA.Peanis.Form.eq
  | "in" => some ``GosperWitnessPA.Peanis.Form.mem
  | "imp" => some ``GosperWitnessPA.Peanis.Form.imp
  | "all" => some ``GosperWitnessPA.Peanis.Form.allN
  | "allS" => some ``GosperWitnessPA.Peanis.Form.allS
  | "refl" => some ``GosperWitnessPA.Peanis.Law.refl
  | "inj" => some ``GosperWitnessPA.Peanis.Law.injective
  | "nz" => some ``GosperWitnessPA.Peanis.Law.nonzero
  | "add0" => some ``GosperWitnessPA.Peanis.Law.addZero
  | "addS" => some ``GosperWitnessPA.Peanis.Law.addSucc
  | "mul0" => some ``GosperWitnessPA.Peanis.Law.mulZero
  | "mulS" => some ``GosperWitnessPA.Peanis.Law.mulSucc
  | "?" => some ``GosperWitnessPA.Peanis.Proof.hole
  | "hyp" => some ``GosperWitnessPA.Peanis.Proof.hyp
  | "law" => some ``GosperWitnessPA.Peanis.Proof.law
  | "intro" => some ``GosperWitnessPA.Peanis.Proof.intro
  | "mp" => some ``GosperWitnessPA.Peanis.Proof.app
  | "dne" => some ``GosperWitnessPA.Peanis.Proof.dne
  | "gen" => some ``GosperWitnessPA.Peanis.Proof.genN
  | "genS" => some ``GosperWitnessPA.Peanis.Proof.genS
  | "spec" => some ``GosperWitnessPA.Peanis.Proof.specN
  | "specS" => some ``GosperWitnessPA.Peanis.Proof.specS
  | "subst" => some ``GosperWitnessPA.Peanis.Proof.subst
  | "ind" => some ``GosperWitnessPA.Peanis.Proof.ind
  | "comp" => some ``GosperWitnessPA.Peanis.Proof.comp
  | _ => none

def readTable (resolve : String → Option Name) (table : String) : Elab.Term.TermElabM Expr := do
  let mut nodes : Array Expr := #[]
  for line in table.splitOn "\n" do
    let op :: args := line.splitOn " " | throwError "missing constructor"
    let some name := resolve op | throwError "unknown constructor {op}"
    let mut e := mkConst name
    for arg in args do
      if arg.startsWith "n" then
        let some n := (arg.drop 1).toString.toNat? | throwError "bad index literal"
        e := mkApp e (mkRawNatLit n)
      else
        let some i := arg.toNat? | throwError "bad reference"
        let some a := nodes[i]? | throwError "forward reference"
        e := mkApp e a
    nodes := nodes.push e
  let some result := nodes.back? | throwError "empty table"
  return result

elab "gosperwitness_pa_table% " table:str : term => readTable constructorName table.getString

end GosperWitnessPA.Peanis.Export



/- Reduce memory during independent replay. Each block discharges only
   ordinary cuts in the given proof, in order. A non-cut leaves the whole
   remaining proof for the original checker. -/
namespace GosperWitnessPA.Peanis.ReplayBlock
set_option genInjectivity false
set_option backward.match.sparseCases false

structure State where
  ctx : List Form
  cert : Proof

structure Block where
  rest : State
  passed : Bool

def start (d : Proof) : State := ⟨[],d⟩
def done (m : Theory) (p : Form) (s : State) : Bool := check m s.ctx p s.cert
def allowed (m : Theory) (p : Form) : Bool := p.scoped 0 0 && m.permits p

def take (m : Theory) (s : State) : Nat → Block
  | 0 => ⟨s,true⟩
  | k+1 => match s.cert with
    | .app q (.intro body) arg =>
      let next := take m ⟨q :: s.ctx,body⟩ k
      ⟨next.rest, m.permits q && check m s.ctx q arg && next.passed⟩
    | _ => ⟨s,true⟩

private theorem both {a b : Bool} (h : a) (g : b) : (a && b) = true :=
  h.symm ▸ g.symm ▸ (show (true && true) = true from rfl)

private theorem parts {a b : Bool} (e : (a && b) = true) : a ∧ b := by
  cases a <;> cases b <;> first | exact ⟨rfl,rfl⟩ | contradiction

/-- Exact for every theory, context, proof, target and block length. -/
theorem exactness (m : Theory) (p : Form) (s : State) (k : Nat) :
    done m p s ↔ (take m s k).passed ∧ done m p (take m s k).rest := by
  induction k generalizing s with
  | zero => exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
  | succ k ih =>
    obtain ⟨Γ,d⟩ := s
    cases d <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
    case app q f arg =>
      cases f <;> try exact ⟨fun h => ⟨rfl,h⟩,fun h => h.2⟩
      case intro body =>
        let next : State := ⟨q :: Γ,body⟩
        constructor
        · intro h
          have h₁ := parts (parts h).1
          have h₂ := (ih next).mp (parts h₁.2).2
          exact ⟨both (both h₁.1 (parts h).2) h₂.1,h₂.2⟩
        · intro h
          have hs := parts h.1
          obtain ⟨permitted,argOk⟩ := parts hs.1
          have bodyOk := (ih next).mpr ⟨hs.2,h.2⟩
          exact both (both permitted (both permitted bodyOk)) argOk

theorem link (m : Theory) (p : Form) (s : State) (k : Nat)
    (h : (take m s k).passed) (tail : done m p (take m s k).rest) : done m p s :=
  (exactness m p s k).mpr ⟨h,tail⟩

theorem finish (m : Theory) (p : Form) (d : Proof)
    (goal : allowed m p) (last : done m p (start d)) : accept m p d :=
  both goal last

end GosperWitnessPA.Peanis.ReplayBlock


namespace GosperWitnessReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : GosperWitnessPA.Peanis.Form :=
  gosperwitness_pa_table% "z
s 0
s 1
v n2
* 2 3
s 4
v n0
+ 5 6
= 7 3
bot
imp 8 9
all 10
imp 11 9
= 6 0
imp 12 13
+ 3 6
= 15 4
imp 16 9
all 17
imp 18 9
v n5
v n3
+ 20 21
* 2 20
= 22 23
+ 2 6
v n1
* 1 26
s 27
= 25 28
imp 29 9
all 30
imp 31 9
* 6 28
+ 33 1
= 3 34
imp 35 9
all 36
imp 37 9
imp 38 9
imp 32 39
imp 40 9
s 3
+ 42 6
v n10
* 2 44
= 43 45
imp 46 9
all 47
imp 48 9
s 26
+ 50 6
* 42 21
s 52
= 51 53
imp 54 9
all 55
imp 56 9
v n4
* 6 53
+ 59 26
= 58 60
imp 61 9
all 62
imp 63 9
imp 64 9
imp 57 65
imp 66 9
* 42 26
s 68
+ 69 6
s 42
* 71 21
s 72
= 70 73
imp 74 9
all 75
imp 76 9
* 6 73
+ 78 68
= 58 79
imp 80 9
all 81
imp 82 9
imp 83 9
imp 77 84
imp 85 9
imp 67 86
imp 49 87
all 88
all 89
s 20
+ 91 6
v n8
* 2 93
s 94
* 95 26
s 96
= 92 97
imp 98 9
all 99
imp 100 9
* 6 97
+ 102 20
= 3 103
imp 104 9
all 105
imp 106 9
imp 107 9
imp 101 108
imp 109 9
imp 110 9
imp 90 111
imp 112 9
imp 113 9
imp 41 114
imp 115 9
imp 116 9
all 117
imp 118 9
imp 119 9
all 120
imp 121 9
= 43 44
imp 123 9
all 124
imp 125 9
imp 126 87
all 127
all 128
s 58
+ 130 6
s 93
* 132 26
s 133
= 131 134
imp 135 9
all 136
imp 137 9
* 6 134
+ 139 58
= 3 140
imp 141 9
all 142
imp 143 9
imp 144 9
imp 138 145
imp 146 9
imp 147 9
imp 129 148
imp 149 9
imp 150 9
imp 41 151
imp 152 9
imp 153 9
all 154
imp 155 9
imp 156 9
all 157
imp 158 9
= 43 93
imp 160 9
all 161
imp 162 9
imp 163 87
all 164
all 165
s 21
+ 167 6
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 9
all 174
imp 175 9
* 6 172
+ 177 21
= 3 178
imp 179 9
all 180
imp 181 9
imp 182 9
imp 176 183
imp 184 9
imp 185 9
imp 166 186
imp 187 9
imp 188 9
imp 41 189
imp 190 9
imp 191 9
all 192
imp 193 9
imp 194 9
all 195
imp 196 9
* 26 6
* 198 58
= 199 3
imp 200 9
imp 197 201
imp 202 9
imp 203 9
imp 159 204
imp 205 9
imp 206 9
imp 122 207
imp 208 9
imp 209 9
imp 24 210
imp 211 9
imp 212 9
all 213
imp 214 9
imp 215 9
all 216
imp 217 9
imp 218 9
all 219
imp 220 9
imp 221 9
all 222
imp 223 9
imp 19 224
imp 225 9
imp 14 226
imp 227 9
+ 3 1
* 229 6
= 230 26
imp 231 9
all 232
imp 233 9
imp 228 234
all 235
all 236"
noncomputable def certificate : GosperWitnessPA.Peanis.Proof :=
  gosperwitness_pa_table% "z
v n0
+ 0 1
= 2 1
all 3
v n1
s 5
+ 6 1
+ 5 1
s 8
= 7 9
all 10
all 11
+ 1 5
= 8 13
all 14
all 15
v n2
+ 17 5
+ 18 1
+ 17 8
= 19 20
all 21
all 22
all 23
+ 17 1
+ 25 5
= 19 26
all 27
all 28
all 29
+ 5 25
= 20 31
all 32
all 33
all 34
= 25 8
= 17 5
imp 36 37
all 38
all 39
all 40
+ 1 17
= 42 13
imp 43 37
all 44
all 45
all 46
* 0 1
= 48 0
all 49
s 0
* 1 51
= 52 1
all 53
* 51 1
= 55 1
all 56
* 6 1
* 5 1
+ 59 1
= 58 60
all 61
all 62
* 1 5
= 59 64
all 65
all 66
* 17 8
* 17 5
* 17 1
+ 69 70
= 68 71
all 72
all 73
all 74
* 18 1
+ 70 59
= 76 77
all 78
all 79
all 80
* 69 1
* 17 59
= 82 83
all 84
all 85
all 86
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
= 0 0
imp 191 236
+ 132 117
v n5
= 238 239
s 51
+ 241 1
* 51 5
s 243
= 242 244
imp 245 89
all 246
imp 247 89
* 1 244
+ 249 51
= 17 250
imp 251 89
all 252
imp 253 89
imp 254 89
imp 248 255
imp 256 89
v n10
= 174 258
imp 259 89
all 260
imp 261 89
* 173 117
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 132 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 173 5
s 278
+ 279 1
s 173
* 281 117
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 132 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
s 239
+ 301 1
v n8
s 303
* 304 5
s 305
= 302 306
imp 307 89
all 308
imp 309 89
* 1 306
+ 311 239
= 17 312
imp 313 89
all 314
imp 315 89
imp 316 89
imp 310 317
imp 318 89
imp 319 89
imp 300 320
imp 321 89
imp 322 89
imp 257 323
imp 324 89
imp 325 89
all 326
imp 327 89
imp 328 89
all 329
imp 330 89
v n9
= 174 332
imp 333 89
all 334
imp 335 89
imp 336 297
all 337
all 338
s 132
+ 340 1
v n7
s 342
* 343 5
s 344
= 341 345
imp 346 89
all 347
imp 348 89
* 1 345
+ 350 132
= 17 351
imp 352 89
all 353
imp 354 89
imp 355 89
imp 349 356
imp 357 89
imp 358 89
imp 339 359
imp 360 89
imp 361 89
imp 257 362
imp 363 89
imp 364 89
all 365
imp 366 89
imp 367 89
all 368
imp 369 89
= 174 303
imp 371 89
all 372
imp 373 89
imp 374 297
all 375
all 376
s 117
+ 378 1
v n6
s 380
* 381 5
s 382
= 379 383
imp 384 89
all 385
imp 386 89
* 1 383
+ 388 117
= 17 389
imp 390 89
all 391
imp 392 89
imp 393 89
imp 387 394
imp 395 89
imp 396 89
imp 377 397
imp 398 89
imp 399 89
imp 257 400
imp 401 89
imp 402 89
all 403
imp 404 89
imp 405 89
all 406
imp 407 89
* 59 0
= 409 17
imp 410 89
imp 408 411
imp 412 89
imp 413 89
imp 370 414
imp 415 89
imp 416 89
imp 331 417
imp 418 89
imp 419 89
imp 240 420
imp 421 89
imp 422 89
all 423
imp 424 89
imp 425 89
all 426
imp 427 89
imp 428 89
all 429
imp 430 89
imp 431 89
all 432
imp 433 89
imp 209 434
imp 435 89
imp 237 436
imp 437 89
imp 191 438
all 439
all 440
= 174 0
imp 442 89
all 443
imp 444 89
imp 445 297
all 446
all 447
imp 257 89
imp 448 449
imp 450 89
imp 451 89
imp 257 452
imp 453 89
imp 454 89
all 455
imp 456 89
imp 457 89
all 458
imp 459 89
+ 51 1
= 461 6
imp 462 89
all 463
imp 464 89
all 465
= 461 17
imp 467 89
all 468
imp 469 89
= 461 5
imp 471 89
all 472
imp 473 89
= 461 69
imp 475 89
all 476
imp 477 89
imp 474 478
imp 470 479
all 480
all 481
* 117 1
= 483 17
imp 484 89
all 485
imp 486 89
= 483 69
imp 488 89
all 489
imp 490 89
imp 487 491
all 492
all 493
all 494
imp 178 113
all 496
all 497
= 25 69
imp 499 89
all 500
imp 501 89
imp 474 502
all 503
all 504
= 8 117
imp 506 89
all 507
imp 508 89
= 59 17
imp 510 89
all 511
imp 512 89
imp 509 513
imp 474 514
all 515
imp 126 89
imp 516 517
imp 518 89
imp 519 89
imp 474 520
imp 521 89
imp 522 89
all 523
imp 524 89
all 525
all 526
= 7 378
imp 528 89
all 529
imp 530 89
* 378 1
+ 532 5
= 533 17
imp 534 89
all 535
imp 536 89
imp 537 89
imp 531 538
imp 539 89
imp 540 89
all 541
imp 542 89
all 543
all 544
* 264 1
+ 546 5
= 547 132
imp 548 89
all 549
imp 550 89
imp 551 89
imp 268 552
imp 553 89
imp 554 277
all 555
all 556
all 557
all 558
imp 277 89
all 560
imp 561 89
all 562
all 563
all 564
imp 474 202
all 566
* 5 5
* 5 568
s 569
= 58 570
imp 571 89
all 572
imp 573 89
imp 474 574
all 575
* 117 17
* 577 59
* 153 70
= 578 579
all 580
all 581
all 582
all 583
= 461 132
imp 585 89
all 586
imp 587 89
= 8 132
imp 589 89
all 590
imp 591 89
= 59 239
imp 593 89
all 594
imp 595 89
imp 592 596
imp 474 597
all 598
= 25 117
imp 600 89
all 601
imp 602 89
= 7 17
imp 604 89
all 605
imp 606 89
* 173 239
s 608
* 609 5
* 378 239
s 611
* 612 1
s 613
= 610 614
imp 615 89
all 616
imp 617 89
imp 618 89
all 619
imp 620 89
imp 607 621
imp 603 622
imp 599 623
imp 588 624
all 625
all 626
all 627
all 628
s 70
* 5 630
+ 631 1
* 17 632
s 633
s 69
* 635 630
= 634 636
all 637
all 638
all 639
= 59 117
imp 641 89
all 642
imp 643 89
imp 209 644
imp 474 645
all 646
= 7 117
imp 648 89
all 649
imp 650 89
* 6 132
s 652
* 653 1
* 378 132
s 655
* 656 17
s 657
= 654 658
imp 659 89
all 660
imp 661 89
imp 651 662
all 663
imp 664 89
all 665
imp 666 89
imp 647 667
imp 470 668
all 669
all 670
s 532
+ 577 5
* 672 673
+ 17 674
* 1 673
+ 676 17
* 677 378
+ 678 5
= 675 679
all 680
all 681
all 682
all 683
= 174 656
imp 685 89
all 686
imp 687 89
* 1 656
+ 689 17
= 239 690
imp 691 89
all 692
imp 693 89
imp 694 89
imp 688 695
imp 696 89
* 656 1
= 698 5
imp 699 89
all 700
imp 701 89
+ 239 5
= 703 690
imp 704 89
all 705
imp 706 89
imp 707 89
imp 688 708
imp 709 89
imp 702 710
imp 697 711
all 712
all 713
all 714
all 715
all 716
= 461 117
imp 718 89
all 719
imp 720 89
= 59 132
imp 722 89
all 723
imp 724 89
imp 509 725
imp 474 726
all 727
= 5 690
imp 729 89
all 730
imp 731 89
imp 732 89
imp 688 733
imp 734 89
= 174 239
imp 736 89
all 737
imp 738 89
* 173 380
s 740
= 7 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 5
= 342 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 117 747
imp 755 89
all 756
imp 757 89
imp 758 89
imp 745 759
imp 760 89
imp 754 761
imp 739 762
all 763
all 764
imp 765 89
imp 735 766
imp 767 89
imp 768 89
all 769
imp 770 89
imp 509 771
imp 728 772
imp 721 773
all 774
all 775
all 776
all 777
imp 277 592
all 779
all 780
all 781
all 782
imp 205 607
all 784
all 785
= 341 301
imp 787 89
all 788
imp 789 89
* 340 5
+ 791 117
= 792 239
* 340 1
+ 794 17
= 795 239
imp 796 209
imp 793 797
imp 790 798
all 799
all 800
all 801
all 802
all 803
all 804
= 174 378
imp 806 89
all 807
imp 808 89
+ 532 17
= 810 132
imp 811 89
all 812
imp 813 89
imp 814 89
imp 809 815
imp 816 89
= 533 132
imp 818 89
all 819
imp 820 89
imp 821 89
imp 531 822
imp 823 89
imp 824 109
imp 817 825
all 826
all 827
all 828
all 829
imp 277 554
all 831
all 832
all 833
all 834
= 7 656
imp 836 89
all 837
imp 838 89
+ 689 5
= 239 840
imp 841 89
all 842
imp 843 89
imp 844 89
imp 839 845
imp 846 89
imp 847 109
imp 697 848
all 849
all 850
all 851
all 852
all 853
= 133 5
imp 855 89
all 856
imp 857 89
* 173 132
s 859
= 7 860
imp 861 89
all 862
imp 863 89
* 1 860
+ 865 5
= 117 866
imp 867 89
all 868
imp 869 89
imp 870 89
imp 864 871
imp 872 89
imp 754 873
imp 739 874
all 875
all 876
imp 877 89
all 878
imp 879 89
imp 858 880
imp 516 881
imp 474 882
all 883
all 884
all 885
all 886
s 791
= 379 888
imp 889 89
all 890
imp 891 89
* 1 888
+ 893 117
= 17 894
imp 895 89
all 896
imp 897 89
imp 898 89
imp 892 899
imp 900 89
= 174 380
imp 902 89
all 903
imp 904 89
* 173 342
s 906
= 7 907
imp 908 89
all 909
imp 910 89
* 1 907
+ 912 5
= 303 913
imp 914 89
all 915
imp 916 89
imp 917 89
imp 911 918
imp 919 89
imp 920 277
imp 905 921
all 922
all 923
imp 924 89
imp 901 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
all 933
all 934
all 935
all 936
* 173 303
s 938
= 7 939
imp 940 89
all 941
imp 942 89
* 1 939
+ 944 5
= 332 945
imp 946 89
all 947
imp 948 89
imp 949 89
imp 943 950
imp 951 89
imp 952 754
imp 739 953
all 954
all 955
= 174 117
imp 957 89
all 958
imp 959 89
= 239 866
imp 961 89
all 962
imp 963 89
imp 964 89
imp 864 965
imp 966 89
imp 967 754
imp 960 968
imp 956 969
all 970
all 971
all 972
all 973
all 974
all 975
all 976
imp 905 297
all 978
all 979
imp 901 89
imp 980 981
imp 982 89
imp 983 89
imp 257 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 989 89
all 990
imp 991 89
= 174 381
imp 993 89
all 994
imp 995 89
imp 996 297
all 997
all 998
* 340 117
s 1000
+ 1001 1
s 340
* 1003 5
s 1004
= 1002 1005
imp 1006 89
all 1007
imp 1008 89
* 1 1005
+ 1010 1000
= 17 1011
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
imp 1009 1016
imp 1017 89
imp 1018 89
imp 999 1019
imp 1020 89
imp 1021 89
imp 257 1022
imp 1023 89
imp 1024 89
all 1025
imp 1026 89
imp 1027 89
all 1028
imp 1029 89
imp 992 1030
all 1031
all 1032
imp 992 89
all 1034
imp 1035 89
all 1036
+ 239 117
= 1038 380
v n11
= 174 1040
imp 1041 89
all 1042
imp 1043 89
imp 1044 297
all 1045
all 1046
s 332
* 1048 5
s 1049
= 302 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 239
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1047 1064
imp 1065 89
imp 1066 89
imp 257 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
= 341 306
imp 1076 89
all 1077
imp 1078 89
+ 311 132
= 17 1080
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1079 1085
imp 1086 89
imp 1087 89
imp 300 1088
imp 1089 89
imp 1090 89
imp 257 1091
imp 1092 89
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
all 1097
imp 1098 89
* 59 132
= 1100 17
+ 343 1
= 1102 380
imp 1103 89
all 1104
imp 1105 89
= 132 0
imp 1106 1107
+ 380 1
= 1109 342
imp 1110 89
all 1111
imp 1112 89
+ 332 117
= 1114 258
v n15
= 174 1116
imp 1117 89
all 1118
imp 1119 89
imp 1120 297
all 1121
all 1122
v n13
s 1124
* 1125 5
s 1126
= 302 1127
imp 1128 89
all 1129
imp 1130 89
* 1 1127
+ 1132 239
= 17 1133
imp 1134 89
all 1135
imp 1136 89
imp 1137 89
imp 1131 1138
imp 1139 89
imp 1140 89
imp 1123 1141
imp 1142 89
imp 1143 89
imp 257 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
imp 1149 89
all 1150
imp 1151 89
v n14
= 174 1153
imp 1154 89
all 1155
imp 1156 89
imp 1157 297
all 1158
all 1159
v n12
s 1161
* 1162 5
s 1163
= 341 1164
imp 1165 89
all 1166
imp 1167 89
* 1 1164
+ 1169 132
= 17 1170
imp 1171 89
all 1172
imp 1173 89
imp 1174 89
imp 1168 1175
imp 1176 89
imp 1177 89
imp 1160 1178
imp 1179 89
imp 1180 89
imp 257 1181
imp 1182 89
imp 1183 89
all 1184
imp 1185 89
imp 1186 89
all 1187
imp 1188 89
* 59 303
= 1190 17
imp 1191 89
imp 408 1192
imp 1193 89
imp 1194 89
imp 1189 1195
imp 1196 89
imp 1197 89
imp 1152 1198
imp 1199 89
imp 1200 89
imp 1115 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1113 1215
imp 1216 89
imp 1108 1217
imp 1218 89
imp 1101 1219
imp 408 1220
imp 1099 1221
imp 1075 1222
imp 1039 1223
all 1224
all 1225
all 1226
all 1227
all 1228
all 1229
all 1230
= 7 0
imp 1232 89
all 1233
imp 1234 89
= 51 0
imp 1235 1236
+ 0 117
= 1238 132
= 302 345
imp 1240 89
all 1241
imp 1242 89
+ 350 239
= 17 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
imp 1243 1249
imp 1250 89
imp 1251 89
imp 339 1252
imp 1253 89
imp 1254 89
imp 257 1255
imp 1256 89
imp 1257 89
all 1258
imp 1259 89
imp 1260 89
all 1261
imp 1262 89
= 341 244
imp 1264 89
all 1265
imp 1266 89
+ 249 132
= 17 1268
imp 1269 89
all 1270
imp 1271 89
imp 1272 89
imp 1267 1273
imp 1274 89
imp 1275 89
imp 448 1276
imp 1277 89
imp 1278 89
imp 257 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
* 59 51
= 1288 17
imp 1289 89
imp 408 1290
imp 1291 89
imp 1292 89
imp 1287 1293
imp 1294 89
imp 1295 89
imp 1263 1296
imp 1297 89
imp 1298 89
imp 1239 1299
imp 1300 89
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 102 1313
imp 1314 89
imp 1237 1315
imp 1316 89
all 1317
imp 191 89
imp 1319 209
all 1320
all 1321
= 379 244
imp 1323 89
all 1324
imp 1325 89
+ 249 117
= 17 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1326 1332
imp 1333 89
imp 1334 89
imp 448 1335
imp 1336 89
imp 1337 89
imp 257 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
= 1 51
imp 1346 1347
all 1348
= 379 1005
imp 1350 89
all 1351
imp 1352 89
+ 1010 117
= 17 1354
imp 1355 89
all 1356
imp 1357 89
imp 1358 89
imp 1353 1359
imp 1360 89
imp 1361 89
imp 999 1362
imp 1363 89
imp 1364 89
imp 257 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
= 174 342
imp 1374 89
all 1375
imp 1376 89
imp 1377 297
all 1378
all 1379
* 301 5
s 1381
= 379 1382
imp 1383 89
all 1384
imp 1385 89
* 1 1382
+ 1387 117
= 17 1388
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
imp 1386 1393
imp 1394 89
imp 1395 89
imp 1380 1396
imp 1397 89
imp 1398 89
imp 257 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
* 173 1
= 5 1408
imp 1409 89
imp 1407 1410
imp 1411 89
imp 1412 89
all 1413
imp 1414 89
imp 1373 1415
all 1416
all 1417
= 341 1382
imp 1419 89
all 1420
imp 1421 89
+ 1387 132
= 17 1423
imp 1424 89
all 1425
imp 1426 89
imp 1427 89
imp 1422 1428
imp 1429 89
imp 1430 89
imp 1380 1431
imp 1432 89
imp 1433 89
imp 257 1434
imp 1435 89
imp 1436 89
all 1437
imp 1438 89
imp 1439 89
all 1440
imp 1441 89
imp 1407 109
imp 1442 1443
all 1444
all 1445
all 1446
imp 408 1101
imp 1099 1448
imp 1075 1449
imp 1039 1450
imp 1219 1451
all 1452
all 1453
all 1454
all 1455
all 1456
all 1457
all 1458
+ 378 17
= 1460 132
= 302 132
imp 1462 89
all 1463
imp 1464 89
= 5 0
imp 1465 1466
= 133 239
imp 1468 89
all 1469
imp 1470 89
+ 342 117
= 1472 303
= 174 1124
imp 1474 89
all 1475
imp 1476 89
imp 1477 297
all 1478
all 1479
s 1040
* 1481 5
s 1482
= 302 1483
imp 1484 89
all 1485
imp 1486 89
* 1 1483
+ 1488 239
= 17 1489
imp 1490 89
all 1491
imp 1492 89
imp 1493 89
imp 1487 1494
imp 1495 89
imp 1496 89
imp 1480 1497
imp 1498 89
imp 1499 89
imp 257 1500
imp 1501 89
imp 1502 89
all 1503
imp 1504 89
imp 1505 89
all 1506
imp 1507 89
= 174 1161
imp 1509 89
all 1510
imp 1511 89
imp 1512 297
all 1513
all 1514
s 258
* 1516 5
s 1517
= 341 1518
imp 1519 89
all 1520
imp 1521 89
* 1 1518
+ 1523 132
= 17 1524
imp 1525 89
all 1526
imp 1527 89
imp 1528 89
imp 1522 1529
imp 1530 89
imp 1531 89
imp 1515 1532
imp 1533 89
imp 1534 89
imp 257 1535
imp 1536 89
imp 1537 89
all 1538
imp 1539 89
imp 1540 89
all 1541
imp 1542 89
* 59 239
= 1544 17
imp 1545 89
imp 408 1546
imp 1547 89
imp 1548 89
imp 1543 1549
imp 1550 89
imp 1551 89
imp 1508 1552
imp 1553 89
imp 1554 89
imp 1473 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 1563 89
all 1564
imp 1565 89
imp 1566 89
all 1567
imp 1568 89
imp 1471 1569
imp 1570 89
imp 1467 1571
imp 1572 89
= 302 340
imp 1574 89
all 1575
imp 1576 89
imp 1577 196
= 341 239
imp 1579 89
all 1580
imp 1581 89
+ 343 117
= 1583 303
= 174 1162
imp 1585 89
all 1586
imp 1587 89
imp 1588 297
all 1589
all 1590
s 1516
* 1592 5
s 1593
= 341 1594
imp 1595 89
all 1596
imp 1597 89
* 1 1594
+ 1599 132
= 17 1600
imp 1601 89
all 1602
imp 1603 89
imp 1604 89
imp 1598 1605
imp 1606 89
imp 1607 89
imp 1591 1608
imp 1609 89
imp 1610 89
imp 257 1611
imp 1612 89
imp 1613 89
all 1614
imp 1615 89
imp 1616 89
all 1617
imp 1618 89
imp 1101 89
imp 408 1620
imp 1621 89
imp 1622 89
imp 1619 1623
imp 1624 89
imp 1625 89
imp 1508 1626
imp 1627 89
imp 1628 89
imp 1584 1629
imp 1630 89
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
all 1635
imp 1636 89
imp 1637 89
all 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1582 1643
imp 1644 89
imp 1578 1645
imp 1646 89
s 301
+ 1648 1
= 1649 340
imp 1650 89
all 1651
imp 1652 89
imp 1653 221
= 1583 304
= 174 1125
imp 1656 89
all 1657
imp 1658 89
imp 1659 297
all 1660
all 1661
s 1481
* 1663 5
s 1664
= 302 1665
imp 1666 89
all 1667
imp 1668 89
* 1 1665
+ 1670 239
= 17 1671
imp 1672 89
all 1673
imp 1674 89
imp 1675 89
imp 1669 1676
imp 1677 89
imp 1678 89
imp 1662 1679
imp 1680 89
imp 1681 89
imp 257 1682
imp 1683 89
imp 1684 89
all 1685
imp 1686 89
imp 1687 89
all 1688
imp 1689 89
+ 239 132
* 59 1691
= 1692 17
imp 1693 89
imp 408 1694
imp 1695 89
imp 1696 89
imp 1619 1697
imp 1698 89
imp 1699 89
imp 1690 1700
imp 1701 89
imp 1702 89
imp 1655 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1714 89
all 1715
imp 1716 89
imp 790 1717
imp 1718 89
imp 1654 1719
imp 1720 89
imp 1647 1721
imp 1573 1722
imp 1461 1723
all 1724
all 1725
all 1726
all 1727
all 1728
imp 992 474
all 1730
all 1731
= 379 17
imp 1733 89
all 1734
imp 1735 89
imp 1736 196
imp 1099 1623
imp 1738 89
imp 1739 89
imp 1075 1740
imp 1741 89
imp 1742 89
imp 1039 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 603 1757
imp 1758 89
imp 1737 1759
imp 1760 89
imp 1761 196
imp 1736 1762
all 1763
all 1764
all 1765
= 341 117
imp 1767 89
all 1768
imp 1769 89
imp 1770 1466
= 118 132
imp 1772 89
all 1773
imp 1774 89
+ 380 117
= 1776 342
= 302 1518
imp 1778 89
all 1779
imp 1780 89
+ 1523 239
= 17 1782
imp 1783 89
all 1784
imp 1785 89
imp 1786 89
imp 1781 1787
imp 1788 89
imp 1789 89
imp 1515 1790
imp 1791 89
imp 1792 89
imp 257 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
= 341 1050
imp 1802 89
all 1803
imp 1804 89
+ 1055 132
= 17 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
imp 1805 1811
imp 1812 89
imp 1813 89
imp 1047 1814
imp 1815 89
imp 1816 89
imp 257 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1825 1549
imp 1826 89
imp 1827 89
imp 1801 1828
imp 1829 89
imp 1830 89
imp 1777 1831
imp 1832 89
imp 1833 89
all 1834
imp 1835 89
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
imp 1775 1845
imp 1846 89
imp 1771 1847
imp 1848 89
imp 1770 196
imp 1825 1623
imp 1851 89
imp 1852 89
imp 1801 1853
imp 1854 89
imp 1855 89
imp 1777 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 89
all 1862
imp 1863 89
imp 1864 89
all 1865
imp 1866 89
imp 1867 89
all 1868
imp 1869 89
imp 1775 1870
imp 1871 89
imp 1850 1872
imp 1873 89
imp 1874 109
imp 1849 1875
all 1876
all 1877
all 1878
all 1879
imp 185 1236
= 238 132
imp 370 1293
imp 1883 89
imp 1884 89
imp 1263 1885
imp 1886 89
imp 1887 89
imp 1882 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
imp 1896 89
all 1897
imp 1898 89
imp 1899 89
all 1900
imp 1901 89
imp 97 1902
imp 1903 89
imp 1881 1904
imp 1905 89
all 1906
= 341 378
imp 1908 89
all 1909
imp 1910 89
imp 1911 196
= 379 132
imp 1913 89
all 1914
imp 1915 89
+ 381 117
= 1917 342
= 174 1481
imp 1919 89
all 1920
imp 1921 89
imp 1922 297
all 1923
all 1924
s 1048
* 1926 5
s 1927
= 341 1928
imp 1929 89
all 1930
imp 1931 89
* 1 1928
+ 1933 132
= 17 1934
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
imp 1932 1939
imp 1940 89
imp 1941 89
imp 1925 1942
imp 1943 89
imp 1944 89
imp 257 1945
imp 1946 89
imp 1947 89
all 1948
imp 1949 89
imp 1950 89
all 1951
imp 1952 89
imp 1953 1623
imp 1954 89
imp 1955 89
imp 1801 1956
imp 1957 89
imp 1958 89
imp 1918 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
imp 1916 1973
imp 1974 89
imp 1912 1975
imp 1976 89
+ 1003 1
= 1978 378
imp 1979 89
all 1980
imp 1981 89
imp 1982 221
= 379 340
imp 1984 89
all 1985
imp 1986 89
= 1917 343
= 302 1594
imp 1989 89
all 1990
imp 1991 89
+ 1599 239
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1992 1998
imp 1999 89
imp 2000 89
imp 1591 2001
imp 2002 89
imp 2003 89
imp 257 2004
imp 2005 89
imp 2006 89
all 2007
imp 2008 89
imp 2009 89
all 2010
imp 2011 89
imp 1953 1697
imp 2013 89
imp 2014 89
imp 2012 2015
imp 2016 89
imp 2017 89
imp 1988 2018
imp 2019 89
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
all 2027
imp 2028 89
imp 2029 89
all 2030
imp 2031 89
imp 1987 2032
imp 2033 89
imp 1983 2034
imp 2035 89
imp 1977 2036
imp 1849 2037
all 2038
all 2039
all 2040
all 2041
imp 1761 89
all 2043
imp 2044 89
all 2045
all 2046
imp 221 89
all 2048
imp 2049 89
imp 2050 196
all 2051
= 483 18
imp 2053 89
all 2054
imp 2055 89
= 483 5
imp 2057 89
all 2058
imp 2059 89
imp 2056 2060
imp 487 2061
all 2062
all 2063
all 2064
imp 1982 196
imp 2012 1956
imp 2067 89
imp 2068 89
imp 1988 2069
imp 2070 89
imp 2071 89
all 2072
imp 2073 89
imp 2074 89
all 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 1987 2083
imp 2084 89
imp 2066 2085
imp 2086 89
* 378 5
* 1 173
= 2088 2089
imp 2087 2090
imp 1849 2091
all 2092
all 2093
all 2094
all 2095
= 17 0
imp 1465 2097
* 59 380
= 2099 17
imp 2100 89
imp 408 2101
imp 2102 89
imp 2103 89
imp 1543 2104
imp 2105 89
imp 2106 89
imp 1508 2107
imp 2108 89
imp 2109 89
imp 1473 2110
imp 2111 89
imp 2112 89
all 2113
imp 2114 89
imp 2115 89
all 2116
imp 2117 89
imp 2118 89
all 2119
imp 2120 89
imp 2121 89
all 2122
imp 2123 89
imp 1471 2124
imp 2125 89
imp 2098 2126
imp 2127 89
imp 1577 1466
imp 1619 1549
imp 2130 89
imp 2131 89
imp 1508 2132
imp 2133 89
imp 2134 89
imp 1584 2135
imp 2136 89
imp 2137 89
all 2138
imp 2139 89
imp 2140 89
all 2141
imp 2142 89
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 1582 2149
imp 2150 89
imp 2129 2151
imp 2152 89
imp 1471 1772
+ 239 1
= 2155 132
imp 2156 89
all 2157
imp 2158 89
imp 2159 196
imp 2160 89
imp 2154 2161
imp 2162 89
* 5 378
= 2164 70
imp 2163 2165
imp 2153 2166
imp 2128 2167
all 2168
all 2169
all 2170
all 2171
all 2172
imp 603 206
imp 122 196
imp 2175 89
imp 2174 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
all 2181
all 2182
imp 206 2178
all 2184
all 2185
all 2186
* 241 117
s 2188
+ 2189 1
= 2190 378
imp 2191 89
all 2192
imp 2193 89
imp 2194 196
= 379 2188
imp 2196 89
all 2197
imp 2198 89
* 241 380
= 1917 2200
* 241 1040
= 174 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 297
all 2207
all 2208
* 241 332
s 2210
* 2211 5
s 2212
= 302 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 239
= 17 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
imp 2226 89
imp 2209 2227
imp 2228 89
imp 2229 89
imp 257 2230
imp 2231 89
imp 2232 89
all 2233
imp 2234 89
imp 2235 89
all 2236
imp 2237 89
imp 2238 1956
imp 2239 89
imp 2240 89
imp 2201 2241
imp 2242 89
imp 2243 89
all 2244
imp 2245 89
imp 2246 89
all 2247
imp 2248 89
imp 2249 89
all 2250
imp 2251 89
imp 2252 89
all 2253
imp 2254 89
imp 2199 2255
imp 2256 89
imp 2195 2257
imp 2258 89
imp 2259 89
all 2260
* 241 132
s 2262
+ 2263 1
= 2264 17
imp 2265 89
all 2266
imp 2267 89
imp 2268 196
= 25 2262
imp 2270 89
all 2271
imp 2272 89
* 241 342
= 1038 2274
* 241 1161
= 174 2276
imp 2277 89
all 2278
imp 2279 89
imp 2280 297
all 2281
all 2282
* 241 258
s 2284
* 2285 5
s 2286
= 302 2287
imp 2288 89
all 2289
imp 2290 89
* 1 2287
+ 2292 239
= 17 2293
imp 2294 89
all 2295
imp 2296 89
imp 2297 89
imp 2291 2298
imp 2299 89
imp 2300 89
imp 2283 2301
imp 2302 89
imp 2303 89
imp 257 2304
imp 2305 89
imp 2306 89
all 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 1740
imp 2313 89
imp 2314 89
imp 2275 2315
imp 2316 89
imp 2317 89
all 2318
imp 2319 89
imp 2320 89
all 2321
imp 2322 89
imp 2323 89
all 2324
imp 2325 89
imp 2326 89
all 2327
imp 2328 89
imp 2273 2329
imp 2330 89
imp 2269 2331
imp 2332 89
imp 2333 89
all 2334
imp 2335 89
* 241 5
hyp
spec 2046 2337 2338
spec 2336 6 2339
+ 117 51
* 2341 1
= 2342 17
imp 2343 89
all 2344
imp 2345 89
* 17 117
+ 2347 17
= 2342 2348
imp 2349 89
all 2350
imp 2351 89
= 2342 2347
imp 2353 89
all 2354
imp 2355 89
+ 132 51
* 2357 1
* 117 132
= 2358 2359
imp 2360 89
all 2361
imp 2362 89
+ 2359 5
= 2358 2364
imp 2365 89
all 2366
imp 2367 89
= 2358 5
imp 2369 89
all 2370
imp 2371 89
imp 2368 2372
imp 2363 2373
+ 239 51
* 2375 1
= 2376 17
imp 2377 89
all 2378
imp 2379 89
= 2376 18
imp 2381 89
all 2382
imp 2383 89
= 2376 5
imp 2385 89
all 2386
imp 2387 89
imp 2384 2388
imp 2380 2389
all 2390
* 5 17
+ 17 51
spec 2064 2393 2338
spec 2391 2392 2394
spec 2374 5 2395
* 2393 1
= 2397 2392
spec 2354 1 2338
* 2341 5
= 2400 1
= 118 2188
imp 2402 89
all 2403
imp 2404 89
+ 17 17
* 241 17
= 2406 2407
imp 2405 2408
+ 2188 1
= 2410 117
imp 2411 89
all 2412
imp 2413 89
imp 2414 2097
imp 2415 89
imp 2409 2416
imp 2417 89
= 2190 117
imp 2419 89
all 2420
imp 2421 89
imp 2422 1466
= 1776 2200
imp 2238 1828
imp 2425 89
imp 2426 89
imp 2424 2427
imp 2428 89
imp 2429 89
all 2430
imp 2431 89
imp 2432 89
all 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2405 2441
imp 2442 89
imp 2423 2443
imp 2444 89
= 2264 132
imp 2446 89
all 2447
imp 2448 89
imp 2449 2097
= 133 2262
imp 2451 89
all 2452
imp 2453 89
= 1472 2274
imp 2312 2107
imp 2456 89
imp 2457 89
imp 2455 2458
imp 2459 89
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2454 2472
imp 2473 89
imp 2450 2474
imp 2475 89
= 2264 340
imp 2477 89
all 2478
imp 2479 89
imp 2480 1466
= 341 2262
imp 2482 89
all 2483
imp 2484 89
= 1583 2274
imp 2312 2132
imp 2487 89
imp 2488 89
imp 2486 2489
imp 2490 89
imp 2491 89
all 2492
imp 2493 89
imp 2494 89
all 2495
imp 2496 89
imp 2497 89
all 2498
imp 2499 89
imp 2500 89
all 2501
imp 2502 89
imp 2485 2503
imp 2504 89
imp 2481 2505
imp 2506 89
imp 2454 2402
+ 2262 1
= 2509 132
imp 2510 89
all 2511
imp 2512 89
imp 2513 196
imp 2514 89
imp 2508 2515
imp 2516 89
imp 2517 2165
imp 2507 2518
imp 2476 2519
* 241 239
s 2521
+ 2522 1
= 2523 239
imp 2524 89
all 2525
imp 2526 89
= 117 0
imp 2527 2528
= 2155 2521
imp 2530 89
all 2531
imp 2532 89
+ 303 117
* 241 303
= 2534 2535
* 241 1124
= 174 2537
imp 2538 89
all 2539
imp 2540 89
imp 2541 297
all 2542
all 2543
s 2202
* 2545 5
s 2546
= 302 2547
imp 2548 89
all 2549
imp 2550 89
* 1 2547
+ 2552 239
= 17 2553
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
imp 2551 2558
imp 2559 89
imp 2560 89
imp 2544 2561
imp 2562 89
imp 2563 89
imp 257 2564
imp 2565 89
imp 2566 89
all 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
= 341 1483
imp 2573 89
all 2574
imp 2575 89
+ 1488 132
= 17 2577
imp 2578 89
all 2579
imp 2580 89
imp 2581 89
imp 2576 2582
imp 2583 89
imp 2584 89
imp 1480 2585
imp 2586 89
imp 2587 89
imp 257 2588
imp 2589 89
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
all 2594
imp 2595 89
* 59 342
= 2597 17
imp 2598 89
imp 408 2599
imp 2600 89
imp 2601 89
imp 2596 2602
imp 2603 89
imp 2604 89
imp 2572 2605
imp 2606 89
imp 2607 89
imp 2536 2608
imp 2609 89
imp 2610 89
all 2611
imp 2612 89
imp 2613 89
all 2614
imp 2615 89
imp 2616 89
all 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2533 2622
imp 2623 89
imp 2529 2624
imp 2625 89
= 2523 301
imp 2627 89
all 2628
imp 2629 89
imp 2630 1466
= 302 2521
imp 2632 89
all 2633
imp 2634 89
+ 304 117
= 2636 2535
= 341 1665
imp 2638 89
all 2639
imp 2640 89
+ 1670 132
= 17 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 89
imp 2641 2647
imp 2648 89
imp 2649 89
imp 1662 2650
imp 2651 89
imp 2652 89
imp 257 2653
imp 2654 89
imp 2655 89
all 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 1549
imp 2662 89
imp 2663 89
imp 2572 2664
imp 2665 89
imp 2666 89
imp 2637 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
all 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
imp 2635 2681
imp 2682 89
imp 2631 2683
imp 2684 89
imp 2533 2451
+ 2521 1
= 2687 239
imp 2688 89
all 2689
imp 2690 89
imp 2691 196
imp 2692 89
imp 2686 2693
imp 2694 89
* 5 340
= 2696 483
imp 2695 2697
imp 2685 2698
imp 2626 2699
all 2700
s 2200
+ 2702 1
= 2703 380
imp 2704 89
all 2705
imp 2706 89
imp 2707 2097
= 1109 2200
imp 2709 89
all 2710
imp 2711 89
= 1114 2210
* 241 1153
= 174 2714
imp 2715 89
all 2716
imp 2717 89
imp 2718 297
all 2719
all 2720
s 2276
* 2722 5
s 2723
= 302 2724
imp 2725 89
all 2726
imp 2727 89
* 1 2724
+ 2729 239
= 17 2730
imp 2731 89
all 2732
imp 2733 89
imp 2734 89
imp 2728 2735
imp 2736 89
imp 2737 89
imp 2721 2738
imp 2739 89
imp 2740 89
imp 257 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 1189 2104
imp 2750 89
imp 2751 89
imp 2749 2752
imp 2753 89
imp 2754 89
imp 2713 2755
imp 2756 89
imp 2757 89
all 2758
imp 2759 89
imp 2760 89
all 2761
imp 2762 89
imp 2763 89
all 2764
imp 2765 89
imp 2766 89
all 2767
imp 2768 89
imp 2712 2769
imp 2770 89
imp 2708 2771
imp 2772 89
= 2703 381
imp 2774 89
all 2775
imp 2776 89
imp 2777 1466
+ 381 1
= 2779 2200
imp 2780 89
all 2781
imp 2782 89
+ 1048 117
= 2784 2210
s 1153
= 174 2786
imp 2787 89
all 2788
imp 2789 89
imp 2790 297
all 2791
all 2792
s 1162
* 2794 5
s 2795
= 341 2796
imp 2797 89
all 2798
imp 2799 89
* 1 2796
+ 2801 132
= 17 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
imp 2800 2807
imp 2808 89
imp 2809 89
imp 2793 2810
imp 2811 89
imp 2812 89
imp 257 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 1549
imp 2822 89
imp 2823 89
imp 2749 2824
imp 2825 89
imp 2826 89
imp 2785 2827
imp 2828 89
imp 2829 89
all 2830
imp 2831 89
imp 2832 89
all 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
imp 2783 2841
imp 2842 89
imp 2778 2843
imp 2844 89
imp 2712 2530
+ 2200 1
= 2847 380
imp 2848 89
all 2849
imp 2850 89
imp 2851 196
imp 2852 89
imp 2846 2853
imp 2854 89
* 5 301
= 2856 70
imp 2855 2857
imp 2845 2858
imp 2773 2859
all 2860
all 2861
s 2274
+ 2863 1
= 2864 132
imp 2865 89
all 2866
imp 2867 89
imp 2868 2097
= 133 2274
imp 2870 89
all 2871
imp 2872 89
= 1472 2284
* 241 1116
= 174 2875
imp 2876 89
all 2877
imp 2878 89
imp 2879 297
all 2880
all 2881
s 2537
* 2883 5
s 2884
= 302 2885
imp 2886 89
all 2887
imp 2888 89
* 1 2885
+ 2890 239
= 17 2891
imp 2892 89
all 2893
imp 2894 89
imp 2895 89
imp 2889 2896
imp 2897 89
imp 2898 89
imp 2882 2899
imp 2900 89
imp 2901 89
imp 257 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 2107
imp 2911 89
imp 2912 89
imp 2874 2913
imp 2914 89
imp 2915 89
all 2916
imp 2917 89
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2873 2927
imp 2928 89
imp 2869 2929
imp 2930 89
= 2864 340
imp 2932 89
all 2933
imp 2934 89
imp 2935 1466
= 341 2274
imp 2937 89
all 2938
imp 2939 89
= 1583 2284
imp 2910 2132
imp 2942 89
imp 2943 89
imp 2941 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2949 89
all 2950
imp 2951 89
imp 2952 89
all 2953
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2940 2958
imp 2959 89
imp 2936 2960
imp 2961 89
= 118 2200
imp 2873 2963
+ 2274 1
= 2965 132
imp 2966 89
all 2967
imp 2968 89
imp 2969 196
imp 2970 89
imp 2964 2971
imp 2972 89
imp 2973 2165
imp 2962 2974
imp 2931 2975
all 2976
all 2977
all 2978
spec 2172 2407 2338
spec 2979 17 2980
spec 2862 5 2981
spec 2701 1 2982
spec 2520 17 2983
mp 2445 2984 2338
mp 2259 2985 2338
imp 2402 2517
= 8 2262
= 25 2521
imp 2989 89
all 2990
imp 2991 89
imp 2992 2988
= 2687 17
imp 2994 89
all 2995
imp 2996 89
imp 2997 196
imp 2998 89
imp 2993 2999
imp 3000 89
imp 2988 3001
all 3002
spec 2186 2407 2338
spec 3003 17 3004
spec 2987 17 3005
= 1 2188
= 2188 1
+ 51 51
* 3009 17
* 3009 117
= 3011 1
* 51 17
+ 3013 3013
* 51 117
+ 3015 3015
= 3016 1
+ 17 3013
+ 117 3015
= 3019 118
spec 56 17 2338
refl 3018
law 3022
subst 3020 3013 17 3021 3023
+ 1 3015
= 3016 3025
refl 3014
law 3027
subst 3026 3013 17 3021 3028
subst 3017 3018 2406 3024 3029
* 3009 1
+ 55 55
= 3031 3032
+ 51 5
* 3034 1
+ 55 59
= 3035 3036
all 3037
spec 80 51 2338
spec 3038 51 3039
spec 3033 17 3040
subst 3012 3014 2406 3030 3041
* 1 117
= 2188 3043
= 1 3009
= 3009 1
+ 51 0
s 3047
= 3048 198
add0 51
law 3050
refl 3048
law 3052
subst 3049 3047 51 3051 3053
addS 51 0
law 3055
subst 3046 3048 241 3054 3056
refl 3009
law 3058
subst 3045 3009 241 3057 3059
refl 2407
law 3061
subst 3044 241 3009 3060 3062
subst 3008 3010 2406 3042 3063
subst 3007 2407 2406 3064 3062
mp 2408 3006 3065
mp 2418 2986 3066
* 1 17
+ 1 3068
= 1 2164
= 2164 1
+ 51 17
* 1 3072
+ 51 117
* 5 3074
= 3075 1
+ 52 3068
* 5 51
* 5 117
+ 3078 3079
+ 1 3079
= 3080 3081
spec 53 1 2338
refl 3077
law 3084
subst 3082 52 1 3083 3085
* 5 461
+ 3078 59
= 3087 3088
spec 74 1 2338
spec 73 51 3090
spec 3089 17 3091
subst 3076 3077 3069 3086 3092
= 2164 59
= 378 1
+ 1 117
= 118 3096
spec 15 17 2338
spec 3097 51 3098
= 1 2341
= 2341 1
+ 17 0
s 3102
+ 117 0
s 3104
= 3105 198
add0 17
law 3107
refl 3103
law 3109
subst 3106 3102 17 3108 3110
addS 17 0
law 3112
subst 3101 3103 173 3111 3113
refl 2393
law 3115
subst 3100 2393 173 3114 3116
subst 3095 2393 3072 3099 3117
refl 2089
law 3119
subst 3094 173 3072 3118 3120
subst 3071 3073 3069 3093 3121
subst 3070 2089 3069 3122 3120
* 3072 1
* 3074 5
= 3125 1
+ 55 70
+ 243 153
= 3128 1
+ 1 70
+ 5 153
= 3131 8
= 483 3043
spec 66 17 2338
spec 3133 1 3134
refl 3130
law 3136
subst 3132 70 3068 3135 3137
+ 1 153
= 3128 3139
spec 56 1 2338
refl 3127
law 3142
subst 3140 55 1 3141 3143
subst 3129 3130 3069 3138 3144
* 3074 1
+ 55 483
= 3146 3147
spec 3038 17 3039
spec 3148 1 3149
subst 3126 3127 3069 3145 3150
= 2400 64
refl 2397
law 3153
subst 3152 2393 3072 3099 3154
subst 2401 3124 3069 3151 3155
subst 2401 3069 2089 3123 3156
subst 2401 2089 2392 3067 3157
mp 2398 2399 3158
intro 3159
mp 2356 2396 3160
* 2393 5
+ 2392 5
= 3162 3163
spec 2350 5 2338
* 2341 17
= 3166 1
+ 5 2392
= 1 2348
+ 2347 1
+ 1 2347
= 3170 3171
spec 15 2392 2338
spec 3172 5 3173
refl 3163
law 3175
subst 3169 3163 3168 3174 3176
* 3072 5
* 3074 17
= 3179 1
+ 243 69
+ 3013 577
= 3182 1
+ 5 69
+ 17 577
= 3185 25
spec 3133 5 3134
refl 3184
law 3188
subst 3186 69 2392 3187 3189
+ 1 577
= 3182 3191
spec 56 5 2338
refl 3181
law 3194
subst 3192 243 5 3193 3195
subst 3183 3184 3168 3190 3196
spec 3148 5 3149
subst 3180 3181 3168 3197 3198
= 3166 3068
refl 3162
law 3201
subst 3200 2393 3072 3099 3202
subst 3167 3178 3168 3199 3203
subst 3167 3168 3163 3177 3204
mp 3164 3165 3205
intro 3206
mp 2352 3161 3207
mp 2346 2338 3208
intro 3209
gen 3210
mp 2261 2340 3211
intro 3212
dne 3213
intro 3214
gen 3215
gen 3216
intro 3217
imp 1775 600
imp 137 196
imp 3220 89
imp 3219 3221
imp 3222 89
imp 3223 89
all 3224
= 25 239
imp 3226 89
all 3227
imp 3228 89
imp 3229 589
= 2155 17
imp 3231 89
all 3232
imp 3233 89
imp 3234 196
imp 3235 89
imp 3230 3236
imp 3237 89
imp 3238 89
all 3239
imp 3240 89
spec 2182 17 2338
spec 3241 5 3242
= 18 117
imp 1775 3244
imp 137 1466
imp 3246 89
imp 3245 3247
imp 3248 89
= 25 18
= 13 42
= 5 17
imp 3251 3252
spec 46 1 2338
spec 45 5 3254
spec 3253 17 3255
= 140 1
+ 117 17
= 1 3258
refl 18
law 3260
subst 3259 18 117 2338 3261
mp 3219 2338 2338
intro 3263
intro 3264
mp 3222 2338 3265
intro 3266
dne 3267
spec 1773 5 2338
mp 3244 3269 2338
intro 3270
mp 1775 3268 3271
subst 3257 117 18 3262 3272
mp 3250 3256 3273
subst 2163 1 5 3274 2338
mp 3249 2338 3275
intro 3276
gen 3277
mp 3225 3243 3278
intro 3279
dne 3280
intro 3281
gen 3282
gen 3283
gen 3284
mp 2187 3218 3285
intro 3286
imp 517 509
spec 211 5 2338
spec 3288 1 3289
mp 205 3290 2338
imp 3225 89
spec 3224 1 2338
intro 2338
mp 2174 2338 3294
mp 122 2338 2338
intro 3296
dne 3297
intro 3298
mp 2175 3295 3299
intro 3300
mp 2178 3293 3301
intro 3302
mp 3292 2338 3303
intro 3304
gen 3305
mp 208 3291 3306
intro 3307
dne 3308
mp 2181 2338 3309
intro 3310
+ 1 0
= 3312 5
imp 209 3313
imp 113 236
imp 3315 89
imp 3314 3316
imp 3317 89
spec 2179 0 2338
+ 5 0
= 3320 1
spec 219 1 2338
spec 218 5 3322
mp 209 3323 2338
mp 113 3324 2338
add0 1
law 3326
subst 3321 1 5 3325 3327
intro 3328
mp 3314 2338 3329
refl 0
law 3331
intro 3332
mp 3315 3330 3333
intro 3334
mp 3318 3319 3335
intro 3336
mp 2181 2338 3337
intro 3338
mp 205 3311 3339
intro 3340
dne 3341
gen 3342
gen 3343
mp 2183 3287 3344
intro 3345
imp 1465 89
* 17 378
+ 2164 3348
+ 70 3348
= 3349 3350
* 17 340
+ 3352 1
+ 153 1
= 3353 3354
= 3352 153
imp 3355 3356
* 117 301
+ 3358 1
= 3359 8
= 3358 5
imp 3360 3361
all 3362
spec 40 2164 2338
spec 3363 70 3364
spec 3357 3348 3365
* 117 340
+ 3352 3367
= 3368 1
* 18 378
* 3258 340
= 3371 1
* 340 17
* 198 117
+ 153 3367
= 3374 3375
= 1 239
+ 132 5
= 1 3378
mp 2154 2338 2338
intro 3380
intro 3381
mp 2162 2338 3382
intro 3383
dne 3384
= 2779 5
imp 3386 89
all 3387
imp 3388 89
imp 3389 89
= 8 380
imp 3391 89
all 3392
imp 3393 89
imp 3390 3394
spec 1321 132 2338
spec 3395 117 3396
mp 3347 3397 2338
mp 1471 3385 3398
refl 118
law 3400
subst 3379 118 132 3399 3401
refl 132
law 3403
subst 3377 132 118 3402 3404
s 3378
* 3406 117
= 3407 1
+ 17 2347
+ 3068 3409
= 1 3375
= 3375 1
+ 3068 3348
+ 3079 3367
+ 3079 1
= 3414 3415
= 3367 1
* 17 3074
+ 51 132
* 117 3419
= 3420 1
* 17 51
+ 3422 2347
* 117 51
+ 3424 2359
+ 1 2359
= 3425 3426
spec 53 17 2338
refl 3423
law 3429
subst 3427 3422 17 3428 3430
* 117 461
+ 3424 483
= 3432 3433
* 132 8
* 132 5
* 132 1
+ 3436 3437
= 3435 3438
all 3439
spec 74 17 2338
spec 3440 51 3441
spec 3434 117 3442
subst 3421 3423 3409 3431 3443
= 3367 483
= 340 1
+ 1 132
= 133 3447
spec 15 117 2338
spec 3448 51 3449
= 1 2357
= 2357 1
+ 132 0
s 3453
= 3454 198
add0 117
law 3456
refl 3105
law 3458
subst 3455 3104 117 3457 3459
addS 117 0
law 3461
subst 3452 3105 378 3460 3462
refl 2341
law 3464
subst 3451 2341 378 3463 3465
subst 3446 2341 3074 3450 3466
refl 3348
law 3468
subst 3445 378 3074 3467 3469
subst 3417 3418 3409 3444 3470
refl 3413
law 3472
subst 3416 3348 3409 3471 3473
+ 1 3367
= 3375 3475
refl 3350
law 3477
subst 3476 70 3068 3135 3478
subst 3412 3413 3410 3474 3479
subst 3411 3350 3410 3480 3478
+ 51 3096
* 3482 17
+ 5 132
+ 51 3484
* 3485 117
= 3486 1
+ 3068 2347
+ 17 3488
+ 117 3415
+ 3079 118
= 3490 3491
+ 132 8
+ 5 133
= 3493 3494
all 3495
spec 34 17 2338
spec 3496 3068 3497
spec 3492 2347 3498
* 3096 17
+ 3013 3500
* 3484 117
+ 3015 3502
= 3503 1
+ 17 3500
+ 117 3502
= 3506 118
= 3502 1
+ 3068 577
* 132 117
+ 3079 3510
= 3511 3415
* 1 132
= 3437 3513
spec 66 117 2338
spec 3514 17 3515
refl 3509
law 3517
subst 3512 577 2347 3516 3518
* 3484 1
+ 59 3437
= 3520 3521
spec 80 1 2338
spec 79 117 3523
spec 3522 17 3524
subst 3508 3509 3488 3519 3525
refl 3505
law 3527
subst 3507 3500 3488 3526 3528
+ 1 3502
= 3503 3530
refl 3501
law 3532
subst 3531 3013 17 3021 3533
subst 3504 3505 3489 3529 3534
* 3485 1
+ 55 3520
= 3536 3537
spec 3038 3096 3039
spec 3538 17 3539
subst 3487 3501 3489 3535 3540
subst 3487 3489 3410 3499 3541
= 3407 3043
s 118
= 3406 1
+ 3096 51
+ 3484 51
= 3547 1
+ 1 3074
+ 5 461
+ 51 8
= 3550 3551
spec 34 1 2338
spec 33 51 3553
spec 3552 117 3554
+ 1 2341
+ 5 2357
= 3557 8
refl 3556
law 3559
subst 3558 2341 3074 3450 3560
+ 3484 1
= 3562 3494
spec 23 1 2338
spec 22 117 3564
spec 3563 51 3565
subst 3548 3556 3549 3561 3566
subst 3548 3549 3482 3555 3567
s 3096
= 1 3547
+ 3096 0
s 3571
+ 3484 0
s 3573
= 3574 198
add0 3096
law 3576
refl 3572
law 3578
subst 3575 3571 3096 3577 3579
addS 3096 0
law 3581
subst 3548 3572 3569 3580 3582
refl 3546
law 3584
subst 3570 3546 3569 3583 3585
= 3406 198
spec 3448 1 3449
refl 3544
law 3589
subst 3587 118 3096 3588 3590
subst 3545 3569 3546 3586 3591
subst 3545 3546 3482 3568 3592
* 3544 17
refl 3594
law 3595
subst 3543 3544 3482 3593 3596
subst 3408 3483 3410 3542 3597
subst 3408 3410 3350 3481 3598
subst 3376 118 132 3405 3599
* 301 117
= 1 3601
= 18 0
imp 1653 3603
+ 380 239
* 59 3605
= 3606 17
imp 3607 89
imp 408 3608
imp 3609 89
imp 3610 89
imp 1619 3611
imp 3612 89
imp 3613 89
imp 1690 3614
imp 3615 89
imp 3616 89
imp 1655 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 790 3631
imp 3632 89
imp 3604 3633
imp 3634 89
= 2779 239
imp 3636 89
all 3637
imp 3638 89
imp 3639 2528
= 2155 380
imp 3641 89
all 3642
imp 3643 89
= 2534 332
= 302 1164
imp 3646 89
all 3647
imp 3648 89
+ 1169 239
= 17 3650
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
imp 3649 3655
imp 3656 89
imp 3657 89
imp 1160 3658
imp 3659 89
imp 3660 89
imp 257 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
imp 3666 89
all 3667
imp 3668 89
imp 3669 2605
imp 3670 89
imp 3671 89
imp 3645 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
imp 3677 89
all 3678
imp 3679 89
imp 3680 89
all 3681
imp 3682 89
imp 3683 89
all 3684
imp 3685 89
imp 3644 3686
imp 3687 89
imp 3640 3688
imp 3689 89
s 381
+ 3691 1
= 3692 301
imp 3693 89
all 3694
imp 3695 89
imp 3696 196
= 302 381
imp 3698 89
all 3699
imp 3700 89
= 2636 1048
= 302 2796
imp 3703 89
all 3704
imp 3705 89
+ 2801 239
= 17 3707
imp 3708 89
all 3709
imp 3710 89
imp 3711 89
imp 3706 3712
imp 3713 89
imp 3714 89
imp 2793 3715
imp 3716 89
imp 3717 89
imp 257 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 2661 1623
imp 3727 89
imp 3728 89
imp 3726 3729
imp 3730 89
imp 3731 89
imp 3702 3732
imp 3733 89
imp 3734 89
all 3735
imp 3736 89
imp 3737 89
all 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3701 3746
imp 3747 89
imp 3697 3748
imp 3749 89
* 1 340
= 3601 3751
imp 3750 3752
imp 3690 3753
imp 1106 1466
imp 1189 1549
imp 3756 89
imp 3757 89
imp 1152 3758
imp 3759 89
imp 3760 89
imp 1115 3761
imp 3762 89
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
imp 3769 89
all 3770
imp 3771 89
imp 3772 89
all 3773
imp 3774 89
imp 1113 3775
imp 3776 89
imp 3755 3777
imp 3778 89
s 343
+ 3780 1
= 3781 381
imp 3782 89
all 3783
imp 3784 89
imp 3785 196
= 2779 343
imp 3787 89
all 3788
imp 3789 89
= 2784 1516
s 1116
= 174 3792
imp 3793 89
all 3794
imp 3795 89
imp 3796 297
all 3797
all 3798
s 1125
* 3800 5
s 3801
= 302 3802
imp 3803 89
all 3804
imp 3805 89
* 1 3802
+ 3807 239
= 17 3808
imp 3809 89
all 3810
imp 3811 89
imp 3812 89
imp 3806 3813
imp 3814 89
imp 3815 89
imp 3799 3816
imp 3817 89
imp 3818 89
imp 257 3819
imp 3820 89
imp 3821 89
all 3822
imp 3823 89
imp 3824 89
all 3825
imp 3826 89
imp 2821 1623
imp 3828 89
imp 3829 89
imp 3827 3830
imp 3831 89
imp 3832 89
imp 3791 3833
imp 3834 89
imp 3835 89
all 3836
imp 3837 89
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
all 3842
imp 3843 89
imp 3844 89
all 3845
imp 3846 89
imp 3790 3847
imp 3848 89
imp 3786 3849
imp 3850 89
* 1 301
= 382 3852
imp 3851 3853
imp 3779 3854
all 3855
+ 304 1
= 3857 117
imp 3858 89
all 3859
imp 3860 89
imp 3861 1466
= 118 303
imp 3863 89
all 3864
imp 3865 89
= 1776 1040
v n16
= 174 3868
imp 3869 89
all 3870
imp 3871 89
imp 3872 297
all 3873
all 3874
* 2786 5
s 3876
= 302 3877
imp 3878 89
all 3879
imp 3880 89
* 1 3877
+ 3882 239
= 17 3883
imp 3884 89
all 3885
imp 3886 89
imp 3887 89
imp 3881 3888
imp 3889 89
imp 3890 89
imp 3875 3891
imp 3892 89
imp 3893 89
imp 257 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 1828
imp 3903 89
imp 3904 89
imp 3867 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3910 89
all 3911
imp 3912 89
imp 3913 89
all 3914
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3866 3919
imp 3920 89
imp 3862 3921
imp 3922 89
s 304
+ 3924 1
= 3925 378
imp 3926 89
all 3927
imp 3928 89
imp 3929 196
= 379 304
imp 3931 89
all 3932
imp 3933 89
= 1917 1481
s 3868
= 174 3936
imp 3937 89
all 3938
imp 3939 89
imp 3940 297
all 3941
all 3942
s 2786
* 3944 5
s 3945
= 302 3946
imp 3947 89
all 3948
imp 3949 89
* 1 3946
+ 3951 239
= 17 3952
imp 3953 89
all 3954
imp 3955 89
imp 3956 89
imp 3950 3957
imp 3958 89
imp 3959 89
imp 3943 3960
imp 3961 89
imp 3962 89
imp 257 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 1956
imp 3972 89
imp 3973 89
imp 3935 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3934 3988
imp 3989 89
imp 3930 3990
imp 3991 89
= 344 2089
imp 3992 3993
imp 3923 3994
all 3995
all 3996
spec 2095 132 2338
spec 3997 117 3998
spec 3856 17 3999
spec 3754 18 4000
mp 2128 4001 2338
= 2779 301
imp 4003 89
all 4004
imp 4005 89
imp 4006 196
= 302 380
imp 4008 89
all 4009
imp 4010 89
= 2636 332
imp 3669 3729
imp 4013 89
imp 4014 89
imp 4012 4015
imp 4016 89
imp 4017 89
all 4018
imp 4019 89
imp 4020 89
all 4021
imp 4022 89
imp 4023 89
all 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4011 4029
imp 4030 89
imp 4007 4031
imp 4032 89
= 118 0
imp 3696 4034
+ 342 132
* 59 4036
= 4037 17
imp 4038 89
imp 408 4039
imp 4040 89
imp 4041 89
imp 2661 4042
imp 4043 89
imp 4044 89
imp 3726 4045
imp 4046 89
imp 4047 89
imp 3702 4048
imp 4049 89
imp 4050 89
all 4051
imp 4052 89
imp 4053 89
all 4054
imp 4055 89
imp 4056 89
all 4057
imp 4058 89
imp 4059 89
all 4060
imp 4061 89
imp 3701 4062
imp 4063 89
imp 4035 4064
imp 4065 89
imp 4033 4066
imp 3690 4067
= 1102 381
imp 4069 89
all 4070
imp 4071 89
imp 4072 196
= 2779 342
imp 4074 89
all 4075
imp 4076 89
= 2784 258
imp 1152 3830
imp 4079 89
imp 4080 89
imp 4078 4081
imp 4082 89
imp 4083 89
all 4084
imp 4085 89
imp 4086 89
all 4087
imp 4088 89
imp 4089 89
all 4090
imp 4091 89
imp 4092 89
all 4093
imp 4094 89
imp 4077 4095
imp 4096 89
imp 4073 4097
imp 4098 89
imp 3785 221
imp 2821 1697
imp 4101 89
imp 4102 89
imp 3827 4103
imp 4104 89
imp 4105 89
imp 3791 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 4114 89
all 4115
imp 4116 89
imp 4117 89
all 4118
imp 4119 89
imp 3790 4120
imp 4121 89
imp 4100 4122
imp 4123 89
imp 4099 4124
imp 3779 4125
all 4126
= 3857 378
imp 4128 89
all 4129
imp 4130 89
imp 4131 196
= 379 303
imp 4133 89
all 4134
imp 4135 89
= 1917 1040
imp 3902 1956
imp 4138 89
imp 4139 89
imp 4137 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4136 4154
imp 4155 89
imp 4132 4156
imp 4157 89
imp 3929 221
imp 3971 2015
imp 4160 89
imp 4161 89
imp 3935 4162
imp 4163 89
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
imp 4170 89
all 4171
imp 4172 89
imp 4173 89
all 4174
imp 4175 89
imp 3934 4176
imp 4177 89
imp 4159 4178
imp 4179 89
imp 4158 4180
imp 3923 4181
all 4182
all 4183
spec 2041 132 2338
spec 4184 117 4185
spec 4127 17 4186
spec 4068 5 4187
mp 2128 4188 2338
mp 2153 4189 2338
mp 3635 4002 4190
refl 3373
law 4192
subst 3602 3373 3370 4191 4193
subst 3372 3373 3350 3600 4194
+ 3079 3409
+ 5 4196
= 1 3371
+ 5 17
* 4199 3074
+ 17 117
* 4201 3419
= 4202 1
+ 5 3079
+ 4204 3409
* 17 132
+ 17 4206
+ 4207 1
+ 4206 1
+ 17 4209
= 4208 4210
+ 117 8
= 164 4212
all 4213
spec 23 5 2338
spec 4214 3079 4215
spec 4211 3409 4216
+ 3075 3418
* 17 3419
+ 4219 3420
= 4220 1
+ 4204 3418
+ 4207 3420
= 4223 4208
refl 4222
law 4225
subst 4224 3418 3409 3444 4226
+ 1 3420
= 4220 4228
= 4219 1
+ 3422 4206
+ 1 4206
= 4231 4232
spec 53 5 2338
refl 3080
law 4235
subst 4233 3078 5 4234 4236
* 17 461
+ 3422 70
= 4238 4239
* 117 8
+ 153 483
= 4241 4242
all 4243
spec 74 5 2338
spec 4244 51 4245
spec 4240 117 4246
subst 4230 3080 4204 4237 4247
refl 4218
law 4249
subst 4229 3075 4204 4248 4250
subst 4221 4222 4205 4227 4251
* 4201 1
+ 70 483
= 4253 4254
* 140 1
+ 483 59
= 4256 4257
all 4258
spec 80 5 2338
spec 4259 17 4260
spec 4255 3074 4261
subst 4203 4218 4205 4252 4262
subst 4203 4205 4197 4217 4263
* 4199 378
* 4201 340
= 4266 4253
refl 4265
law 4268
subst 4267 378 3074 3467 4269
= 3371 3751
spec 3097 5 3098
refl 3370
law 4273
subst 4271 18 4199 4272 4274
subst 3372 4265 4200 4270 4275
subst 3372 4200 4197 4264 4276
subst 4198 3370 4197 4277 4274
+ 4204 3348
+ 4207 3367
= 4280 4208
refl 4279
law 4282
subst 4281 3348 3409 3471 4283
= 3368 3475
= 3352 1
= 3352 70
refl 2164
law 4288
subst 4287 378 3074 3467 4289
subst 4286 3075 4204 4248 4290
refl 3349
law 4292
subst 4285 2164 4204 4291 4293
subst 3369 4279 4205 4284 4294
subst 3369 4205 4197 4217 4295
subst 3369 4197 3370 4278 4296
subst 3369 3370 3350 4195 4297
mp 3351 3366 4298
mp 2165 2338 4299
intro 4300
= 3352 64
= 1 117
imp 3639 196
imp 2596 1623
imp 4305 89
imp 4306 89
imp 3669 4307
imp 4308 89
imp 4309 89
imp 3645 4310
imp 4311 89
imp 4312 89
all 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 3644 4324
imp 4325 89
imp 4304 4326
imp 4327 89
imp 4328 196
imp 3639 4329
= 1102 17
imp 4331 89
all 4332
imp 4333 89
imp 4334 196
= 25 342
imp 4336 89
all 4337
imp 4338 89
= 1038 258
imp 1152 1740
imp 4341 89
imp 4342 89
imp 4340 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4354 89
all 4355
imp 4356 89
imp 4339 4357
imp 4358 89
imp 4335 4359
imp 4360 89
imp 4361 196
imp 4334 4362
all 4363
spec 1765 132 2338
spec 4364 117 4365
spec 4330 17 4366
mp 1465 4367 2338
mp 2128 4368 2338
refl 17
law 4370
subst 4303 17 0 4369 4371
* 0 5
= 3751 4373
= 1 17
imp 4033 196
imp 4006 4376
spec 4364 378 4365
spec 4377 5 4378
= 133 340
imp 4380 89
all 4381
imp 4382 89
= 2155 5
imp 4384 89
all 4385
imp 4386 89
imp 4387 3389
imp 3639 4388
= 1102 5
imp 4390 89
all 4391
imp 4392 89
imp 113 4393
imp 4334 4394
all 4395
spec 130 340 2338
spec 4396 117 4397
spec 4389 378 4398
mp 1465 4399 2338
spec 107 117 2338
mp 4383 4400 4401
mp 1577 4379 4402
mp 2153 4403 2338
refl 5
law 4405
subst 4375 5 0 4404 4406
* 0 340
= 4408 1
= 1 4373
spec 49 1 2338
refl 48
law 4412
subst 4410 48 0 4411 4413
* 0 3074
spec 49 3074 2338
= 4408 48
* 0 378
refl 4418
law 4419
subst 4417 378 3074 3467 4420
subst 4409 4415 0 4416 4421
subst 4409 0 48 4414 4422
subst 4374 0 5 4407 4423
subst 4302 0 17 4372 4424
mp 2165 2338 4425
intro 4426
mp 3347 4301 4427
intro 4428
dne 4429
intro 4430
intro 4431
intro 4432
gen 4433
gen 4434
gen 4435
gen 4436
gen 4437
mp 2173 3346 4438
intro 4439
imp 1770 89
= 302 5
imp 4442 89
all 4443
imp 4444 89
imp 4445 89
= 8 239
imp 4447 89
all 4448
imp 4449 89
imp 4446 4450
spec 1321 117 2338
spec 4451 17 4452
mp 4441 4453 2338
= 3373 2164
= 379 306
imp 4456 89
all 4457
imp 4458 89
+ 311 117
= 17 4460
imp 4461 89
all 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
imp 4467 89
imp 300 4468
imp 4469 89
imp 4470 89
imp 257 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4479 89
all 4480
spec 1036 132 2338
= 3601 3352
* 381 132
= 4484 3358
imp 408 89
all 4486
spec 1036 17 2338
* 343 239
* 132 381
= 4489 4490
= 69 198
imp 4492 89
all 4493
spec 203 59 2338
= 0 59
= 0 1
imp 4497 89
imp 474 4498
spec 194 0 2338
spec 4499 59 4500
= 461 153
imp 4502 89
all 4503
imp 4504 89
imp 474 4505
imp 721 4506
spec 481 5 2338
spec 4507 1 4508
= 379 1518
imp 4510 89
all 4511
imp 4512 89
+ 1523 117
= 17 4514
imp 4515 89
all 4516
imp 4517 89
imp 4518 89
imp 4513 4519
imp 4520 89
imp 4521 89
imp 1515 4522
imp 4523 89
imp 4524 89
imp 257 4525
imp 4526 89
imp 4527 89
all 4528
imp 4529 89
imp 4530 89
all 4531
imp 4532 89
imp 4533 474
spec 1731 380 2338
spec 4534 5 4535
mp 1825 4536 2338
mp 470 4509 4537
= 379 345
imp 4539 89
all 4540
imp 4541 89
+ 350 117
= 17 4543
imp 4544 89
all 4545
imp 4546 89
imp 4547 89
imp 4542 4548
imp 4549 89
imp 4550 89
imp 339 4551
imp 4552 89
imp 4553 89
imp 257 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
imp 4562 474
spec 1731 117 2338
spec 4563 1 4564
mp 408 4565 2338
mp 474 4538 4566
mp 478 4501 4567
= 1 69
refl 59
law 4570
subst 4569 59 0 2338 4571
mp 4496 4568 4572
intro 4573
mp 90 4495 4574
* 304 380
* 239 343
= 4576 4577
* 4576 198
* 4577 198
= 4579 4580
* 1048 342
* 4582 198
* 380 304
* 4584 198
= 4583 4585
= 4582 4584
imp 4586 4587
* 1516 303
* 4589 198
= 4590 226
= 4589 5
imp 4591 4592
all 4593
spec 234 4576 2338
spec 4594 4577 4595
spec 4588 1 4596
* 4582 1
* 4584 1
= 4598 4599
* 4582 577
= 4601 1
* 69 380
* 304 4603
* 4577 69
* 577 342
* 1048 4606
= 4607 1
* 304 117
* 1048 132
= 4610 1
* 343 17
* 4612 5
* 4613 239
* 4609 17
* 4615 380
= 4616 1
* 17 239
* 5 4618
* 239 342
* 17 4620
* 5 4621
+ 4619 4622
* 4584 577
= 1 4624
= 4624 1
+ 239 4620
* 4627 2392
* 380 303
+ 380 4629
* 4630 2347
= 4631 1
* 239 2392
* 4620 2392
+ 4633 4634
* 380 2347
* 4629 2347
+ 4636 4637
= 4638 1
+ 4619 4634
* 117 380
* 17 4641
+ 4642 4637
+ 4642 1
= 4643 4644
= 4637 1
* 17 342
* 5 4647
* 239 4648
* 117 303
* 17 4650
* 380 4651
= 4652 1
* 239 4647
* 5 4654
* 380 4650
* 17 4656
= 4657 70
= 4656 1
* 4618 342
* 4641 1
* 380 1
* 117 4662
= 4661 4663
* 3436 1
* 132 59
= 4665 4666
all 4667
spec 86 17 2338
spec 4668 239 4669
spec 4664 342 4670
* 239 17
* 4672 342
* 380 117
* 4674 303
* 1 303
= 4675 4676
* 1 380
= 4662 4678
spec 66 239 2338
spec 4679 17 4680
refl 4673
law 4682
subst 4677 4672 4618 4681 4683
= 1 4675
* 4674 1
* 380 483
= 4686 4687
* 342 5
* 4689 1
* 342 59
= 4690 4691
all 4692
spec 86 239 2338
spec 4693 17 4694
spec 4688 342 4695
subst 4685 4673 4654 4696 4683
subst 4659 4673 4660 4684 4697
subst 4659 4660 4621 4671 4698
refl 4655
law 4700
subst 4658 4654 4621 4699 4701
* 5 239
* 4703 4647
* 17 380
* 4705 1
* 17 4662
= 4706 4707
* 153 1
* 117 59
= 4709 4710
all 4711
spec 86 5 2338
spec 4712 239 4713
spec 4708 4647 4714
* 239 5
* 4716 4647
* 380 17
* 4718 4650
* 1 4650
= 4719 4720
spec 4679 5 4680
refl 4717
law 4723
subst 4721 4716 4703 4722 4724
= 1 4719
* 4718 1
* 380 70
= 4727 4728
spec 4693 5 4694
spec 4729 4647 4730
subst 4726 4717 4649 4731 4724
subst 4653 4717 4704 4725 4732
subst 4653 4704 4655 4715 4733
subst 4653 4655 4622 4702 4734
* 342 2392
* 239 4736
* 303 2347
* 380 4738
= 4739 4662
= 4738 1
* 342 17
* 5 4742
* 303 117
* 17 4744
= 4745 70
* 303 1
= 4747 4676
spec 66 342 2338
spec 4748 17 4749
refl 4743
law 4751
subst 4746 4742 4647 4750 4752
* 5 342
* 4754 17
* 17 303
* 4756 1
* 17 4747
= 4757 4758
spec 4712 342 4713
spec 4759 17 4760
* 4689 17
* 303 17
* 4763 117
= 4764 3043
spec 4748 5 4749
refl 4762
law 4767
subst 4765 4689 4754 4766 4768
= 1 4764
* 4763 1
* 303 70
= 4771 4772
* 332 5
* 4774 1
* 332 59
= 4775 4776
all 4777
spec 86 342 2338
spec 4778 5 4779
spec 4773 17 4780
subst 4770 4762 4736 4781 4768
subst 4741 4762 4755 4769 4782
subst 4741 4755 4743 4761 4783
subst 4741 4743 4648 4753 4784
refl 4737
law 4786
subst 4740 4736 4648 4785 4787
* 4629 1
* 380 4747
= 4789 4790
spec 4693 342 4694
spec 4791 2392 4792
subst 4646 4737 4649 4788 4793
subst 4646 4649 4622 4735 4794
refl 4640
law 4796
subst 4645 4634 4622 4795 4797
+ 1 4637
= 4638 4799
= 4636 1
* 5 4672
* 17 4674
= 4803 70
refl 4802
law 4805
subst 4804 4672 4618 4681 4806
* 4703 17
spec 4708 17 4714
* 4716 17
* 4718 117
= 4811 3043
refl 4810
law 4813
subst 4812 4716 4703 4722 4814
= 1 4811
spec 4729 17 4730
subst 4816 4810 4633 4817 4814
subst 4801 4810 4808 4815 4818
subst 4801 4808 4802 4809 4819
subst 4801 4802 4619 4807 4820
refl 4635
law 4822
subst 4800 4633 4619 4821 4823
subst 4639 4640 4623 4798 4824
* 4630 1
+ 4662 4789
= 4826 4827
+ 342 5
* 4829 1
* 342 1
+ 4831 59
= 4830 4832
all 4833
spec 80 239 2338
spec 4834 4620 4835
spec 4828 2392 4836
subst 4632 4635 4623 4825 4837
* 4627 69
* 4630 577
= 4840 4826
refl 4839
law 4842
subst 4841 69 2392 3187 4843
* 1 577
= 4624 4845
= 4584 1
+ 51 342
* 239 4848
+ 51 303
* 380 4850
= 4851 1
* 239 51
+ 4853 4620
* 380 51
+ 4855 4629
+ 1 4629
= 4856 4857
spec 53 239 2338
refl 4854
law 4860
subst 4858 4853 239 4859 4861
* 380 461
+ 4855 4662
= 4863 4864
* 342 8
+ 4689 4831
= 4866 4867
all 4868
spec 74 239 2338
spec 4869 51 4870
spec 4865 342 4871
subst 4852 4854 4627 4862 4872
= 4584 4662
= 304 1
+ 342 51
+ 303 1
+ 1 303
= 4877 4878
spec 15 342 2338
spec 4879 51 4880
+ 303 51
= 1 4882
= 4882 1
+ 342 0
s 4885
+ 303 0
s 4887
= 4888 198
add0 342
law 4890
refl 4886
law 4892
subst 4889 4885 342 4891 4893
addS 342 0
law 4895
subst 4884 4886 343 4894 4896
refl 4876
law 4898
subst 4883 4876 343 4897 4899
subst 4875 4876 4848 4881 4900
refl 4577
law 4902
subst 4874 343 4848 4901 4903
subst 4847 4849 4627 4873 4904
refl 4605
law 4906
subst 4846 4577 4627 4905 4907
subst 4626 4839 4628 4844 4908
subst 4626 4628 4623 4838 4909
subst 4625 4605 4623 4910 4907
+ 2392 4648
* 4912 239
+ 2347 4651
* 4914 380
= 4915 1
* 2392 239
* 4648 239
+ 4917 4918
* 2347 380
* 4651 380
+ 4920 4921
= 4922 1
+ 4619 4918
+ 4642 4921
= 4925 4644
= 4921 1
* 4647 239
* 5 4928
* 4650 380
* 17 4930
= 4931 70
= 4930 1
* 342 239
* 17 4934
* 303 380
* 117 4936
= 4937 483
spec 4748 239 4749
refl 4935
law 4940
subst 4938 4934 4620 4939 4941
* 4650 1
* 117 4747
= 4943 4944
spec 4668 342 4669
spec 4945 239 4946
subst 4933 4935 4621 4942 4947
refl 4929
law 4949
subst 4932 4928 4621 4948 4950
* 4651 1
* 17 4943
= 4952 4953
spec 4712 4647 4713
spec 4954 239 4955
subst 4927 4929 4622 4951 4956
refl 4924
law 4958
subst 4926 4918 4622 4957 4959
+ 1 4921
= 4922 4961
* 2347 1
* 17 483
= 4963 4964
spec 4712 17 4713
spec 4965 239 4966
refl 4919
law 4968
subst 4962 4917 4619 4967 4969
subst 4923 4924 4623 4960 4970
* 4914 1
+ 4963 4952
= 4972 4973
* 2364 1
* 2359 1
+ 4976 59
= 4975 4977
all 4978
spec 80 2392 2338
spec 4979 4648 4980
spec 4974 239 4981
subst 4916 4919 4623 4971 4982
= 4616 4678
= 4615 1
+ 17 4647
* 4986 5
+ 117 4650
* 4988 17
= 4989 1
* 4647 5
+ 69 4991
* 4650 17
+ 577 4993
= 4994 1
+ 2392 4991
+ 2347 4993
= 4997 3170
= 4993 1
* 17 4754
* 117 4756
= 5001 1
* 2392 342
spec 4965 342 4966
* 69 342
* 577 303
= 5006 4676
refl 5005
law 5008
subst 5007 69 2392 3187 5009
= 1 5006
* 577 1
* 117 70
= 5012 5013
spec 4668 5 4669
spec 5014 342 5015
subst 5011 5005 5000 5016 5009
subst 5002 5005 5003 5010 5017
subst 5002 5003 4648 5004 5018
* 17 4689
* 117 4763
= 5021 483
refl 5020
law 5023
subst 5022 4689 4754 4766 5024
spec 4945 5 4946
subst 4999 5020 5000 5025 5026
subst 4999 5000 4648 5019 5027
refl 4996
law 5029
subst 4998 4991 4648 5028 5030
+ 1 4993
= 4994 5032
refl 4992
law 5034
subst 5033 69 2392 3187 5035
subst 4995 4996 4912 5031 5036
* 4988 1
+ 483 4943
= 5038 5039
* 3378 1
+ 3437 59
= 5041 5042
all 5043
spec 80 17 2338
spec 5044 4647 5045
spec 5040 5 5046
subst 4990 4992 4912 5037 5047
= 4615 3068
= 4609 1
* 4848 17
* 4850 117
= 5052 1
+ 3013 4742
+ 3015 4744
= 5055 1
+ 17 4742
+ 117 4744
= 5058 118
refl 5057
law 5060
subst 5059 4742 4647 4750 5061
+ 1 4744
= 5055 5063
refl 5054
law 5065
subst 5064 3013 17 3021 5066
subst 5056 5057 4986 5062 5067
* 4850 1
+ 55 4747
= 5069 5070
spec 3038 342 3039
spec 5071 17 5072
subst 5053 5054 4986 5068 5073
= 4609 3043
refl 4612
law 5076
subst 5075 343 4848 4901 5077
subst 5050 5051 4986 5074 5078
refl 4613
law 5080
subst 5049 4612 4986 5079 5081
subst 4985 4987 4912 5048 5082
refl 4614
law 5084
subst 4984 4613 4912 5083 5085
subst 4617 4913 4623 4983 5086
subst 4617 4623 4605 4911 5087
= 1 4616
* 1516 239
s 5090
+ 5091 1
= 5092 1594
imp 5093 89
all 5094
imp 5095 89
+ 1599 5090
= 17 5097
imp 5098 89
all 5099
imp 5100 89
imp 5101 89
imp 5096 5102
imp 5103 89
imp 5104 89
imp 1591 5105
imp 5106 89
imp 5107 89
imp 257 5108
imp 5109 89
imp 5110 89
all 5111
imp 5112 89
imp 5113 89
all 5114
imp 5115 89
* 1481 380
s 5117
+ 5118 1
= 5119 1665
imp 5120 89
all 5121
imp 5122 89
+ 1670 5117
= 17 5124
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
imp 5123 5129
imp 5130 89
imp 5131 89
imp 1662 5132
imp 5133 89
imp 5134 89
imp 257 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5140 89
all 5141
imp 5142 89
+ 343 132
= 5144 304
+ 1926 1
= 5146 304
imp 5147 89
all 5148
imp 5149 89
= 239 0
imp 5150 5151
= 3857 1048
imp 5153 89
all 5154
imp 5155 89
+ 1481 117
= 5157 1162
v n17
s 5159
= 174 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 297
all 5165
all 5166
s 3792
* 5168 5
s 5169
= 302 5170
imp 5171 89
all 5172
imp 5173 89
* 1 5170
+ 5175 239
= 17 5176
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
imp 5174 5181
imp 5182 89
imp 5183 89
imp 5167 5184
imp 5185 89
imp 5186 89
imp 257 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
= 341 3946
imp 5196 89
all 5197
imp 5198 89
+ 3951 132
= 17 5200
imp 5201 89
all 5202
imp 5203 89
imp 5204 89
imp 5199 5205
imp 5206 89
imp 5207 89
imp 3943 5208
imp 5209 89
imp 5210 89
imp 257 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
* 59 332
= 5220 17
imp 5221 89
imp 408 5222
imp 5223 89
imp 5224 89
imp 5219 5225
imp 5226 89
imp 5227 89
imp 5195 5228
imp 5229 89
imp 5230 89
imp 5158 5231
imp 5232 89
imp 5233 89
all 5234
imp 5235 89
imp 5236 89
all 5237
imp 5238 89
imp 5239 89
all 5240
imp 5241 89
imp 5242 89
all 5243
imp 5244 89
imp 5156 5245
imp 5246 89
imp 5152 5247
imp 5248 89
+ 1592 1
= 5250 1048
imp 5251 89
all 5252
imp 5253 89
= 380 0
imp 5254 5255
+ 1048 1
= 5257 1516
imp 5258 89
all 5259
imp 5260 89
+ 1162 117
= 5262 1125
v n18
s 5264
= 174 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 297
all 5270
all 5271
s 3936
* 5273 5
s 5274
= 302 5275
imp 5276 89
all 5277
imp 5278 89
* 1 5275
+ 5280 239
= 17 5281
imp 5282 89
all 5283
imp 5284 89
imp 5285 89
imp 5279 5286
imp 5287 89
imp 5288 89
imp 5272 5289
imp 5290 89
imp 5291 89
imp 257 5292
imp 5293 89
imp 5294 89
all 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
= 341 5170
imp 5301 89
all 5302
imp 5303 89
+ 5175 132
= 17 5305
imp 5306 89
all 5307
imp 5308 89
imp 5309 89
imp 5304 5310
imp 5311 89
imp 5312 89
imp 5167 5313
imp 5314 89
imp 5315 89
imp 257 5316
imp 5317 89
imp 5318 89
all 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
* 59 258
= 5325 17
imp 5326 89
imp 408 5327
imp 5328 89
imp 5329 89
imp 5324 5330
imp 5331 89
imp 5332 89
imp 5300 5333
imp 5334 89
imp 5335 89
imp 5263 5336
imp 5337 89
imp 5338 89
all 5339
imp 5340 89
imp 5341 89
all 5342
imp 5343 89
imp 5344 89
all 5345
imp 5346 89
imp 5347 89
all 5348
imp 5349 89
imp 5261 5350
imp 5351 89
imp 5256 5352
imp 5353 89
+ 304 239
= 5355 1048
* 1162 342
s 5357
+ 5358 1
= 5359 2796
imp 5360 89
all 5361
imp 5362 89
+ 2801 5357
= 17 5364
imp 5365 89
all 5366
imp 5367 89
imp 5368 89
imp 5363 5369
imp 5370 89
imp 5371 89
imp 2793 5372
imp 5373 89
imp 5374 89
imp 257 5375
imp 5376 89
imp 5377 89
all 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
* 4609 1
* 5384 380
= 5385 4610
imp 4479 5386
imp 5143 5387
imp 5383 5388
imp 5356 5389
imp 5354 5390
+ 1663 1
= 5392 1516
imp 5393 89
all 5394
imp 5395 89
= 342 0
imp 5396 5397
+ 1516 1
= 5399 1481
imp 5400 89
all 5401
imp 5402 89
+ 1125 117
= 5404 2786
v n19
s 5406
= 174 5407
imp 5408 89
all 5409
imp 5410 89
imp 5411 297
all 5412
all 5413
s 5160
* 5415 5
s 5416
= 302 5417
imp 5418 89
all 5419
imp 5420 89
* 1 5417
+ 5422 239
= 17 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5421 5428
imp 5429 89
imp 5430 89
imp 5414 5431
imp 5432 89
imp 5433 89
imp 257 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
= 341 5275
imp 5443 89
all 5444
imp 5445 89
+ 5280 132
= 17 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5446 5452
imp 5453 89
imp 5454 89
imp 5272 5455
imp 5456 89
imp 5457 89
imp 257 5458
imp 5459 89
imp 5460 89
all 5461
imp 5462 89
imp 5463 89
all 5464
imp 5465 89
* 59 1040
= 5467 17
imp 5468 89
imp 408 5469
imp 5470 89
imp 5471 89
imp 5466 5472
imp 5473 89
imp 5474 89
imp 5442 5475
imp 5476 89
imp 5477 89
imp 5405 5478
imp 5479 89
imp 5480 89
all 5481
imp 5482 89
imp 5483 89
all 5484
imp 5485 89
imp 5486 89
all 5487
imp 5488 89
imp 5489 89
all 5490
imp 5491 89
imp 5403 5492
imp 5493 89
imp 5398 5494
imp 5495 89
+ 1048 380
= 5497 1516
* 1125 303
s 5499
+ 5500 1
= 5501 3802
imp 5502 89
all 5503
imp 5504 89
+ 3807 5499
= 17 5506
imp 5507 89
all 5508
imp 5509 89
imp 5510 89
imp 5505 5511
imp 5512 89
imp 5513 89
imp 3799 5514
imp 5515 89
imp 5516 89
imp 257 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5522 89
all 5523
imp 5524 89
= 379 1050
imp 5526 89
all 5527
imp 5528 89
+ 1055 117
= 17 5530
imp 5531 89
all 5532
imp 5533 89
imp 5534 89
imp 5529 5535
imp 5536 89
imp 5537 89
imp 1047 5538
imp 5539 89
imp 5540 89
imp 257 5541
imp 5542 89
imp 5543 89
all 5544
imp 5545 89
imp 5546 89
all 5547
imp 5548 89
= 2597 5090
imp 5549 5550
imp 2821 5551
imp 5525 5552
imp 5498 5553
imp 5496 5554
all 5555
+ 2794 1
= 5557 1481
imp 5558 89
all 5559
imp 5560 89
= 303 0
imp 5561 5562
+ 1481 1
= 5564 1162
imp 5565 89
all 5566
imp 5567 89
+ 2786 117
= 5569 3792
v n20
s 5571
= 174 5572
imp 5573 89
all 5574
imp 5575 89
imp 5576 297
all 5577
all 5578
s 5265
* 5580 5
s 5581
= 302 5582
imp 5583 89
all 5584
imp 5585 89
* 1 5582
+ 5587 239
= 17 5588
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 5586 5593
imp 5594 89
imp 5595 89
imp 5579 5596
imp 5597 89
imp 5598 89
imp 257 5599
imp 5600 89
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
all 5605
imp 5606 89
= 341 5417
imp 5608 89
all 5609
imp 5610 89
+ 5422 132
= 17 5612
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
imp 5611 5617
imp 5618 89
imp 5619 89
imp 5414 5620
imp 5621 89
imp 5622 89
imp 257 5623
imp 5624 89
imp 5625 89
all 5626
imp 5627 89
imp 5628 89
all 5629
imp 5630 89
* 59 1161
= 5632 17
imp 5633 89
imp 408 5634
imp 5635 89
imp 5636 89
imp 5631 5637
imp 5638 89
imp 5639 89
imp 5607 5640
imp 5641 89
imp 5642 89
imp 5570 5643
imp 5644 89
imp 5645 89
all 5646
imp 5647 89
imp 5648 89
all 5649
imp 5650 89
imp 5651 89
all 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5568 5657
imp 5658 89
imp 5563 5659
imp 5660 89
+ 1516 342
= 5662 1481
= 341 3802
imp 5664 89
all 5665
imp 5666 89
+ 3807 132
= 17 5668
imp 5669 89
all 5670
imp 5671 89
imp 5672 89
imp 5667 5673
imp 5674 89
imp 5675 89
imp 3799 5676
imp 5677 89
imp 5678 89
imp 257 5679
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 4533 1191
imp 5687 5688
imp 3971 5689
imp 5663 5690
imp 5661 5691
all 5692
all 5693
+ 3800 1
= 5695 1162
imp 5696 89
all 5697
imp 5698 89
= 332 0
imp 5699 5700
+ 1162 1
= 5702 1125
imp 5703 89
all 5704
imp 5705 89
+ 3792 117
= 5707 3936
v n21
s 5709
= 174 5710
imp 5711 89
all 5712
imp 5713 89
imp 5714 297
all 5715
all 5716
s 5407
* 5718 5
s 5719
= 302 5720
imp 5721 89
all 5722
imp 5723 89
* 1 5720
+ 5725 239
= 17 5726
imp 5727 89
all 5728
imp 5729 89
imp 5730 89
imp 5724 5731
imp 5732 89
imp 5733 89
imp 5717 5734
imp 5735 89
imp 5736 89
imp 257 5737
imp 5738 89
imp 5739 89
all 5740
imp 5741 89
imp 5742 89
all 5743
imp 5744 89
= 341 5582
imp 5746 89
all 5747
imp 5748 89
+ 5587 132
= 17 5750
imp 5751 89
all 5752
imp 5753 89
imp 5754 89
imp 5749 5755
imp 5756 89
imp 5757 89
imp 5579 5758
imp 5759 89
imp 5760 89
imp 257 5761
imp 5762 89
imp 5763 89
all 5764
imp 5765 89
imp 5766 89
all 5767
imp 5768 89
* 59 1124
= 5770 17
imp 5771 89
imp 408 5772
imp 5773 89
imp 5774 89
imp 5769 5775
imp 5776 89
imp 5777 89
imp 5745 5778
imp 5779 89
imp 5780 89
imp 5708 5781
imp 5782 89
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
all 5787
imp 5788 89
imp 5789 89
all 5790
imp 5791 89
imp 5792 89
all 5793
imp 5794 89
imp 5706 5795
imp 5796 89
imp 5701 5797
imp 5798 89
imp 408 5221
imp 5219 5800
imp 5195 5801
imp 5158 5802
imp 5799 5803
all 5804
all 5805
all 5806
+ 3944 1
= 5808 1125
imp 5809 89
all 5810
imp 5811 89
imp 5812 1107
+ 1125 1
= 5814 2786
imp 5815 89
all 5816
imp 5817 89
+ 3936 117
= 5819 5160
v n22
s 5821
= 174 5822
imp 5823 89
all 5824
imp 5825 89
imp 5826 297
all 5827
all 5828
s 5572
* 5830 5
s 5831
= 302 5832
imp 5833 89
all 5834
imp 5835 89
* 1 5832
+ 5837 239
= 17 5838
imp 5839 89
all 5840
imp 5841 89
imp 5842 89
imp 5836 5843
imp 5844 89
imp 5845 89
imp 5829 5846
imp 5847 89
imp 5848 89
imp 257 5849
imp 5850 89
imp 5851 89
all 5852
imp 5853 89
imp 5854 89
all 5855
imp 5856 89
= 341 5720
imp 5858 89
all 5859
imp 5860 89
+ 5725 132
= 17 5862
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
imp 5861 5867
imp 5868 89
imp 5869 89
imp 5717 5870
imp 5871 89
imp 5872 89
imp 257 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
all 5879
imp 5880 89
imp 5881 1195
imp 5882 89
imp 5883 89
imp 5857 5884
imp 5885 89
imp 5886 89
imp 5820 5887
imp 5888 89
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
all 5893
imp 5894 89
imp 5895 89
all 5896
imp 5897 89
imp 5898 89
all 5899
imp 5900 89
imp 5818 5901
imp 5902 89
imp 5813 5903
imp 5904 89
imp 5324 1448
imp 5300 5906
imp 5263 5907
imp 5905 5908
all 5909
all 5910
all 5911
all 5912
+ 5168 1
= 5914 380
imp 5915 89
all 5916
imp 5917 89
imp 5918 1107
= 1109 3792
imp 5920 89
all 5921
imp 5922 89
= 1114 5265
v n23
s 5925
= 174 5926
imp 5927 89
all 5928
imp 5929 89
imp 5930 297
all 5931
all 5932
s 5710
* 5934 5
s 5935
= 302 5936
imp 5937 89
all 5938
imp 5939 89
* 1 5936
+ 5941 239
= 17 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5940 5947
imp 5948 89
imp 5949 89
imp 5933 5950
imp 5951 89
imp 5952 89
imp 257 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
imp 5961 1198
imp 5962 89
imp 5963 89
imp 5924 5964
imp 5965 89
imp 5966 89
all 5967
imp 5968 89
imp 5969 89
all 5970
imp 5971 89
imp 5972 89
all 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5923 5978
imp 5979 89
imp 5919 5980
imp 5981 89
= 1038 2786
imp 5442 1449
imp 5983 5984
imp 5982 5985
all 5986
all 5987
all 5988
all 5989
all 5990
spec 1458 304 2338
spec 5991 343 5992
spec 5913 239 5993
spec 5807 132 5994
spec 5694 4609 5995
spec 5556 4612 5996
spec 5391 5 5997
mp 5249 5998 2338
= 5355 1
s 4036
+ 303 239
s 6002
= 6003 198
refl 6001
law 6005
subst 6004 4036 303 2338 6006
+ 132 342
+ 51 6008
= 1 6003
= 6003 1
+ 6008 51
+ 239 303
+ 6013 51
= 6014 1
+ 132 4848
+ 239 461
+ 51 2155
= 6017 6018
+ 380 8
+ 5 1109
= 6020 6021
all 6022
spec 34 132 2338
spec 6023 51 6024
spec 6019 342 6025
+ 132 4876
+ 239 4882
= 6028 2155
refl 6027
law 6030
subst 6029 4876 4848 4881 6031
+ 6013 1
+ 239 4877
= 6033 6034
+ 380 5
+ 6036 1
= 6037 6020
all 6038
spec 23 132 2338
spec 6039 342 6040
spec 6035 51 6041
subst 6015 6027 6016 6032 6042
subst 6015 6016 6009 6026 6043
s 6008
= 1 6014
+ 6008 0
s 6047
+ 6013 0
s 6049
= 6050 198
add0 6008
law 6052
refl 6048
law 6054
subst 6051 6047 6008 6053 6055
addS 6008 0
law 6057
subst 6015 6048 6045 6056 6058
refl 6012
law 6060
subst 6046 6012 6045 6059 6061
spec 4879 132 4880
subst 6004 4036 6008 6063 6006
subst 6011 6045 6012 6062 6064
subst 6011 6012 6009 6044 6065
subst 6010 6001 6009 6066 6006
+ 4848 132
+ 4850 239
= 6069 1
+ 51 4036
+ 51 6002
= 6072 461
refl 6071
law 6074
subst 6073 4036 6008 6063 6075
+ 4850 1
+ 51 4877
= 6077 6078
+ 3034 1
= 6080 3551
all 6081
spec 23 51 2338
spec 6082 342 6083
spec 6079 132 6084
subst 6070 6071 6009 6076 6085
+ 1 239
= 5355 6087
refl 5144
law 6089
subst 6088 343 4848 4901 6090
subst 6000 6068 6009 6086 6091
subst 6000 6009 6001 6067 6092
subst 6000 6001 304 6007 6093
mp 5145 5999 6094
= 2779 1483
imp 6096 89
all 6097
imp 6098 89
+ 1488 380
= 17 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
imp 6107 89
imp 1480 6108
imp 6109 89
imp 6110 89
imp 257 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
imp 6116 89
all 6117
imp 6118 89
= 379 1164
imp 6120 89
all 6121
imp 6122 89
+ 1169 117
= 17 6124
imp 6125 89
all 6126
imp 6127 89
imp 6128 89
imp 6123 6129
imp 6130 89
imp 6131 89
imp 1160 6132
imp 6133 89
imp 6134 89
imp 257 6135
imp 6136 89
imp 6137 89
all 6138
imp 6139 89
imp 6140 89
all 6141
imp 6142 89
* 1162 117
s 6144
+ 6145 1
= 6146 2796
imp 6147 89
all 6148
imp 6149 89
+ 2801 6144
= 17 6151
imp 6152 89
all 6153
imp 6154 89
imp 6155 89
imp 6150 6156
imp 6157 89
imp 6158 89
imp 2793 6159
imp 6160 89
imp 6161 89
imp 257 6162
imp 6163 89
imp 6164 89
all 6165
imp 6166 89
imp 6167 89
all 6168
imp 6169 89
imp 6143 6170
spec 1032 303 2338
spec 6171 117 6172
mp 6119 6173 2338
mp 5143 6095 6174
= 379 1483
imp 6176 89
all 6177
imp 6178 89
+ 1488 117
= 17 6180
imp 6181 89
all 6182
imp 6183 89
imp 6184 89
imp 6179 6185
imp 6186 89
imp 6187 89
imp 1480 6188
imp 6189 89
imp 6190 89
imp 257 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6196 89
all 6197
imp 6198 89
* 1481 117
s 6200
+ 6201 1
= 6202 1665
imp 6203 89
all 6204
imp 6205 89
+ 1670 6200
= 17 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
imp 6214 89
imp 1662 6215
imp 6216 89
imp 6217 89
imp 257 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6199 6226
spec 1032 342 2338
spec 6227 17 6228
mp 1801 6229 2338
mp 5116 6175 6230
mp 370 6231 2338
subst 5089 4614 4609 6232 5085
subst 4611 4614 4605 5088 6233
* 1048 1
= 4607 6235
= 4036 303
= 5257 303
imp 6238 89
all 6239
imp 6240 89
imp 6241 5255
= 4877 332
imp 6243 89
all 6244
imp 6245 89
+ 1040 117
= 6247 1161
= 174 5159
imp 6249 89
all 6250
imp 6251 89
imp 6252 297
all 6253
all 6254
* 3792 5
s 6256
= 302 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 239
= 17 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
imp 6270 89
imp 6255 6271
imp 6272 89
imp 6273 89
imp 257 6274
imp 6275 89
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
all 6280
imp 6281 89
= 341 3877
imp 6283 89
all 6284
imp 6285 89
+ 3882 132
= 17 6287
imp 6288 89
all 6289
imp 6290 89
imp 6291 89
imp 6286 6292
imp 6293 89
imp 6294 89
imp 3875 6295
imp 6296 89
imp 6297 89
imp 257 6298
imp 6299 89
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
all 6304
imp 6305 89
imp 6306 5330
imp 6307 89
imp 6308 89
imp 6282 6309
imp 6310 89
imp 6311 89
imp 6248 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
imp 6317 89
all 6318
imp 6319 89
imp 6320 89
all 6321
imp 6322 89
imp 6323 89
all 6324
imp 6325 89
imp 6246 6326
imp 6327 89
imp 6242 6328
imp 6329 89
= 5399 332
imp 6331 89
all 6332
imp 6333 89
imp 6334 5397
+ 332 1
= 6336 258
imp 6337 89
all 6338
imp 6339 89
+ 1161 117
= 6341 1124
= 174 5264
imp 6343 89
all 6344
imp 6345 89
imp 6346 297
all 6347
all 6348
* 3936 5
s 6350
= 302 6351
imp 6352 89
all 6353
imp 6354 89
* 1 6351
+ 6356 239
= 17 6357
imp 6358 89
all 6359
imp 6360 89
imp 6361 89
imp 6355 6362
imp 6363 89
imp 6364 89
imp 6349 6365
imp 6366 89
imp 6367 89
imp 257 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
imp 6373 89
all 6374
imp 6375 89
= 341 6257
imp 6377 89
all 6378
imp 6379 89
+ 6262 132
= 17 6381
imp 6382 89
all 6383
imp 6384 89
imp 6385 89
imp 6380 6386
imp 6387 89
imp 6388 89
imp 6255 6389
imp 6390 89
imp 6391 89
imp 257 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
imp 6397 89
all 6398
imp 6399 89
imp 6400 5472
imp 6401 89
imp 6402 89
imp 6376 6403
imp 6404 89
imp 6405 89
imp 6342 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
all 6415
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6340 6420
imp 6421 89
imp 6335 6422
imp 6423 89
= 6002 332
= 1102 1164
imp 6426 89
all 6427
imp 6428 89
+ 1169 342
= 17 6430
imp 6431 89
all 6432
imp 6433 89
imp 6434 89
imp 6429 6435
imp 6436 89
imp 6437 89
imp 1160 6438
imp 6439 89
imp 6440 89
imp 257 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
imp 6446 89
all 6447
imp 6448 89
* 483 342
= 6450 132
imp 4479 6451
imp 6119 6452
imp 6449 6453
imp 6425 6454
imp 6424 6455
= 5564 258
imp 6457 89
all 6458
imp 6459 89
imp 6460 5562
+ 258 1
= 6462 1040
imp 6463 89
all 6464
imp 6465 89
+ 1124 117
= 6467 1153
= 174 5406
imp 6469 89
all 6470
imp 6471 89
imp 6472 297
all 6473
all 6474
* 5160 5
s 6476
= 302 6477
imp 6478 89
all 6479
imp 6480 89
* 1 6477
+ 6482 239
= 17 6483
imp 6484 89
all 6485
imp 6486 89
imp 6487 89
imp 6481 6488
imp 6489 89
imp 6490 89
imp 6475 6491
imp 6492 89
imp 6493 89
imp 257 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
imp 6499 89
all 6500
imp 6501 89
= 341 6351
imp 6503 89
all 6504
imp 6505 89
+ 6356 132
= 17 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6506 6512
imp 6513 89
imp 6514 89
imp 6349 6515
imp 6516 89
imp 6517 89
imp 257 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6526 5637
imp 6527 89
imp 6528 89
imp 6502 6529
imp 6530 89
imp 6531 89
imp 6468 6532
imp 6533 89
imp 6534 89
all 6535
imp 6536 89
imp 6537 89
all 6538
imp 6539 89
imp 6540 89
all 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 6466 6546
imp 6547 89
imp 6461 6548
imp 6549 89
+ 332 380
= 6551 258
= 3857 1127
imp 6553 89
all 6554
imp 6555 89
+ 1132 303
= 17 6557
imp 6558 89
all 6559
imp 6560 89
imp 6561 89
imp 6556 6562
imp 6563 89
imp 6564 89
imp 1123 6565
imp 6566 89
imp 6567 89
imp 257 6568
imp 6569 89
imp 6570 89
all 6571
imp 6572 89
imp 6573 89
all 6574
imp 6575 89
= 1190 239
imp 5549 6577
imp 1189 6578
imp 6576 6579
imp 6552 6580
imp 6550 6581
all 6582
= 5702 1040
imp 6584 89
all 6585
imp 6586 89
imp 6587 5700
+ 1040 1
= 6589 1161
imp 6590 89
all 6591
imp 6592 89
+ 1153 117
= 6594 1116
= 174 5571
imp 6596 89
all 6597
imp 6598 89
imp 6599 297
all 6600
all 6601
* 5265 5
s 6603
= 302 6604
imp 6605 89
all 6606
imp 6607 89
* 1 6604
+ 6609 239
= 17 6610
imp 6611 89
all 6612
imp 6613 89
imp 6614 89
imp 6608 6615
imp 6616 89
imp 6617 89
imp 6602 6618
imp 6619 89
imp 6620 89
imp 257 6621
imp 6622 89
imp 6623 89
all 6624
imp 6625 89
imp 6626 89
all 6627
imp 6628 89
= 341 6477
imp 6630 89
all 6631
imp 6632 89
+ 6482 132
= 17 6634
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
imp 6633 6639
imp 6640 89
imp 6641 89
imp 6475 6642
imp 6643 89
imp 6644 89
imp 257 6645
imp 6646 89
imp 6647 89
all 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 5775
imp 6654 89
imp 6655 89
imp 6629 6656
imp 6657 89
imp 6658 89
imp 6595 6659
imp 6660 89
imp 6661 89
all 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6593 6673
imp 6674 89
imp 6588 6675
imp 6676 89
+ 258 342
= 6678 1040
= 341 1127
imp 6680 89
all 6681
imp 6682 89
+ 1132 132
= 17 6684
imp 6685 89
all 6686
imp 6687 89
imp 6688 89
imp 6683 6689
imp 6690 89
imp 6691 89
imp 1123 6692
imp 6693 89
imp 6694 89
imp 257 6695
imp 6696 89
imp 6697 89
all 6698
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 4533 5221
imp 6703 6704
imp 3902 6705
imp 6679 6706
imp 6677 6707
all 6708
all 6709
= 5814 1161
imp 6711 89
all 6712
imp 6713 89
= 258 0
imp 6714 6715
+ 1161 1
= 6717 1124
imp 6718 89
all 6719
imp 6720 89
+ 1116 117
= 6722 3868
= 174 5709
imp 6724 89
all 6725
imp 6726 89
imp 6727 297
all 6728
all 6729
* 5407 5
s 6731
= 302 6732
imp 6733 89
all 6734
imp 6735 89
* 1 6732
+ 6737 239
= 17 6738
imp 6739 89
all 6740
imp 6741 89
imp 6742 89
imp 6736 6743
imp 6744 89
imp 6745 89
imp 6730 6746
imp 6747 89
imp 6748 89
imp 257 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
= 341 6604
imp 6758 89
all 6759
imp 6760 89
+ 6609 132
= 17 6762
imp 6763 89
all 6764
imp 6765 89
imp 6766 89
imp 6761 6767
imp 6768 89
imp 6769 89
imp 6602 6770
imp 6771 89
imp 6772 89
imp 257 6773
imp 6774 89
imp 6775 89
all 6776
imp 6777 89
imp 6778 89
all 6779
imp 6780 89
* 59 1153
= 6782 17
imp 6783 89
imp 408 6784
imp 6785 89
imp 6786 89
imp 6781 6787
imp 6788 89
imp 6789 89
imp 6757 6790
imp 6791 89
imp 6792 89
imp 6723 6793
imp 6794 89
imp 6795 89
all 6796
imp 6797 89
imp 6798 89
all 6799
imp 6800 89
imp 6801 89
all 6802
imp 6803 89
imp 6804 89
all 6805
imp 6806 89
imp 6721 6807
imp 6808 89
imp 6716 6809
imp 6810 89
imp 408 5326
imp 6306 6812
imp 6282 6813
imp 6248 6814
imp 6811 6815
all 6816
all 6817
all 6818
+ 2786 1
= 6820 1124
imp 6821 89
all 6822
imp 6823 89
imp 6824 1107
+ 1124 1
= 6826 1153
imp 6827 89
all 6828
imp 6829 89
+ 3868 117
= 6831 5159
= 174 5821
imp 6833 89
all 6834
imp 6835 89
imp 6836 297
all 6837
all 6838
* 5572 5
s 6840
= 302 6841
imp 6842 89
all 6843
imp 6844 89
* 1 6841
+ 6846 239
= 17 6847
imp 6848 89
all 6849
imp 6850 89
imp 6851 89
imp 6845 6852
imp 6853 89
imp 6854 89
imp 6839 6855
imp 6856 89
imp 6857 89
imp 257 6858
imp 6859 89
imp 6860 89
all 6861
imp 6862 89
imp 6863 89
all 6864
imp 6865 89
= 341 6732
imp 6867 89
all 6868
imp 6869 89
+ 6737 132
= 17 6871
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
imp 6870 6876
imp 6877 89
imp 6878 89
imp 6730 6879
imp 6880 89
imp 6881 89
imp 257 6882
imp 6883 89
imp 6884 89
all 6885
imp 6886 89
imp 6887 89
all 6888
imp 6889 89
imp 6890 1195
imp 6891 89
imp 6892 89
imp 6866 6893
imp 6894 89
imp 6895 89
imp 6832 6896
imp 6897 89
imp 6898 89
all 6899
imp 6900 89
imp 6901 89
all 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
imp 6830 6910
imp 6911 89
imp 6825 6912
imp 6913 89
imp 6400 1448
imp 6376 6915
imp 6342 6916
imp 6914 6917
all 6918
all 6919
all 6920
all 6921
+ 3792 1
= 6923 380
imp 6924 89
all 6925
imp 6926 89
imp 6927 1107
= 1109 1116
imp 6929 89
all 6930
imp 6931 89
= 1114 5264
= 174 5925
imp 6934 89
all 6935
imp 6936 89
imp 6937 297
all 6938
all 6939
* 5710 5
s 6941
= 302 6942
imp 6943 89
all 6944
imp 6945 89
* 1 6942
+ 6947 239
= 17 6948
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 6946 6953
imp 6954 89
imp 6955 89
imp 6940 6956
imp 6957 89
imp 6958 89
imp 257 6959
imp 6960 89
imp 6961 89
all 6962
imp 6963 89
imp 6964 89
all 6965
imp 6966 89
imp 6967 1198
imp 6968 89
imp 6969 89
imp 6933 6970
imp 6971 89
imp 6972 89
all 6973
imp 6974 89
imp 6975 89
all 6976
imp 6977 89
imp 6978 89
all 6979
imp 6980 89
imp 6981 89
all 6982
imp 6983 89
imp 6932 6984
imp 6985 89
imp 6928 6986
imp 6987 89
= 1038 1153
imp 6502 1449
imp 6989 6990
imp 6988 6991
all 6992
all 6993
all 6994
all 6995
all 6996
spec 1458 303 2338
spec 6997 342 6998
spec 6922 380 6999
spec 6819 132 7000
spec 6710 117 7001
spec 6583 17 7002
spec 6456 5 7003
mp 6330 7004 2338
mp 6237 7005 2338
mp 6119 7006 2338
mp 1801 7007 2338
mp 370 7008 2338
refl 4604
law 7010
subst 6236 4603 117 7009 7011
subst 4608 4609 4605 6234 7012
* 5 4705
* 17 4629
* 5 7015
+ 7014 7016
= 1 4607
* 4850 7014
+ 51 332
* 117 342
* 17 7021
* 7020 7022
= 7023 1
* 51 7014
* 303 7014
+ 7025 7026
* 51 7022
* 332 7022
+ 7028 7029
= 7030 1
+ 7014 7026
+ 7022 7029
+ 7022 1
= 7033 7034
= 7029 1
* 303 4705
* 5 7037
* 332 7021
* 17 7039
= 7040 70
= 7039 1
* 17 4936
* 332 342
* 117 7044
= 7045 483
* 332 1
* 1 332
= 7047 7048
spec 66 303 2338
spec 7049 380 7050
refl 7043
law 7052
subst 7046 4936 4629 7051 7053
* 4756 380
* 117 332
* 7056 1
* 117 7047
= 7057 7058
spec 4668 303 4669
spec 7059 380 7060
* 4763 380
* 332 117
* 7063 342
* 1 342
= 7064 7065
spec 7049 17 7050
refl 7062
law 7068
subst 7066 4763 4756 7067 7069
= 1 7064
* 7063 1
* 332 483
= 7072 7073
* 258 5
* 7075 1
* 258 59
= 7076 7077
all 7078
spec 86 303 2338
spec 7079 17 7080
spec 7074 380 7081
subst 7071 7062 7037 7082 7069
subst 7042 7062 7055 7070 7083
subst 7042 7055 7043 7061 7084
subst 7042 7043 7015 7054 7085
refl 7038
law 7087
subst 7041 7037 7015 7086 7088
* 5 303
* 7090 4705
* 17 332
* 7092 1
* 17 7047
= 7093 7094
spec 4712 303 4713
spec 7095 4705 7096
* 303 5
* 7098 4705
* 332 17
* 7100 7021
* 1 7021
= 7101 7102
spec 7049 5 7050
refl 7099
law 7105
subst 7103 7098 7090 7104 7106
= 1 7101
* 7100 1
* 332 70
= 7109 7110
spec 7079 5 7080
spec 7111 4705 7112
subst 7108 7099 7026 7113 7106
subst 7036 7099 7091 7107 7114
subst 7036 7091 7038 7097 7115
subst 7036 7038 7016 7089 7116
refl 7032
law 7118
subst 7035 7026 7016 7117 7119
+ 1 7029
= 7030 7121
spec 56 7014 2338
refl 7027
law 7124
subst 7122 7025 7014 7123 7125
subst 7031 7032 7017 7120 7126
* 7020 1
+ 55 7047
= 7128 7129
spec 3038 303 3039
spec 7130 7014 7131
subst 7024 7027 7017 7127 7132
* 4850 4603
* 7020 4606
= 7135 7128
= 4606 1
* 2392 380
spec 4965 380 4966
= 4606 7065
refl 4603
law 7141
subst 7140 69 2392 3187 7142
subst 7137 7138 7014 7139 7143
refl 7134
law 7145
subst 7136 4603 7014 7144 7146
* 1 4606
= 4607 7148
= 1048 1
+ 1 332
= 6336 7151
spec 15 303 2338
spec 7152 51 7153
+ 332 51
= 1 7155
= 7155 1
+ 332 0
s 7158
= 7159 198
add0 303
law 7161
refl 4888
law 7163
subst 7160 4887 303 7162 7164
addS 303 0
law 7166
subst 7157 4888 304 7165 7167
refl 4882
law 7169
subst 7156 4882 304 7168 7170
subst 7150 4882 4850 7154 7171
subst 7149 304 4850 7172 7011
subst 4608 7134 7019 7147 7173
subst 4608 7019 7017 7133 7174
subst 7018 4604 7017 7175 7011
* 4630 2392
* 342 332
+ 342 7178
* 7179 2347
= 7180 1
* 380 2392
* 4629 2392
+ 7182 7183
* 342 2347
* 7178 2347
+ 7185 7186
= 7187 1
+ 7014 7183
+ 7022 7186
= 7190 7034
= 7186 1
* 5 4756
* 380 7193
* 17 7056
* 342 7195
= 7196 1
* 380 4756
* 5 7198
* 342 7056
* 17 7200
= 7201 70
= 7200 1
* 4705 303
* 7021 1
* 117 4831
= 7205 7206
spec 4668 380 4669
spec 7207 303 7208
* 4718 303
* 342 117
* 7211 332
= 7212 7048
= 4831 7065
spec 66 380 2338
spec 7214 17 7215
refl 7210
law 7217
subst 7213 4718 4705 7216 7218
= 1 7212
* 7211 1
* 342 483
= 7221 7222
* 7098 1
* 303 59
= 7224 7225
all 7226
spec 86 380 2338
spec 7227 17 7228
spec 7223 303 7229
subst 7220 7210 7198 7230 7218
subst 7203 7210 7204 7219 7231
subst 7203 7204 7015 7209 7232
refl 7199
law 7234
subst 7202 7198 7015 7233 7235
* 5 380
* 7237 4756
* 4647 1
* 17 4831
= 7239 7240
spec 4712 380 4713
spec 7241 4756 7242
* 380 5
* 7244 4756
* 4742 7056
* 1 7056
= 7246 7247
spec 7214 5 7215
refl 7245
law 7250
subst 7248 7244 7237 7249 7251
= 1 7246
* 4742 1
* 342 70
= 7254 7255
spec 7227 5 7228
spec 7256 4756 7257
subst 7253 7245 7194 7258 7251
subst 7197 7245 7238 7252 7259
subst 7197 7238 7199 7243 7260
subst 7197 7199 7016 7236 7261
* 303 2392
* 380 7263
* 332 2347
* 342 7265
= 7266 4831
= 7265 1
* 5 4763
* 17 7063
= 7270 70
refl 7269
law 7272
subst 7271 4763 4756 7067 7273
* 7090 17
spec 7095 17 7096
* 7098 17
* 7100 117
= 7278 3043
refl 7277
law 7280
subst 7279 7098 7090 7104 7281
= 1 7278
spec 7111 17 7112
subst 7283 7277 7263 7284 7281
subst 7268 7277 7275 7282 7285
subst 7268 7275 7269 7276 7286
subst 7268 7269 7193 7274 7287
refl 7264
law 7289
subst 7267 7263 7193 7288 7290
* 7178 1
* 342 7047
= 7292 7293
spec 7227 303 7228
spec 7294 2392 7295
subst 7192 7264 7194 7291 7296
subst 7192 7194 7016 7262 7297
refl 7189
law 7299
subst 7191 7183 7016 7298 7300
+ 1 7186
= 7187 7302
= 7185 1
* 5 4718
* 17 7211
= 7306 70
refl 7305
law 7308
subst 7307 4718 4705 7216 7309
* 7237 17
spec 7241 17 7242
* 7244 17
* 4742 117
= 7314 3043
refl 7313
law 7316
subst 7315 7244 7237 7249 7317
= 1 7314
spec 7256 17 7257
subst 7319 7313 7182 7320 7317
subst 7304 7313 7311 7318 7321
subst 7304 7311 7305 7312 7322
subst 7304 7305 7014 7310 7323
refl 7184
law 7325
subst 7303 7182 7014 7324 7326
subst 7188 7189 7017 7301 7327
* 7179 1
+ 4831 7292
= 7329 7330
+ 303 5
* 7332 1
+ 4747 59
= 7333 7334
all 7335
spec 80 380 2338
spec 7336 4629 7337
spec 7331 2392 7338
subst 7181 7184 7017 7328 7339
* 4630 69
* 7179 577
= 7342 7329
refl 7341
law 7344
subst 7343 69 2392 3187 7345
= 4601 4845
= 4582 1
* 4850 380
* 7020 342
= 7350 1
* 51 380
+ 7352 4936
* 51 342
+ 7354 7044
= 7355 1
+ 380 4936
+ 342 7044
+ 342 1
= 7358 7359
refl 7357
law 7361
subst 7360 4936 4629 7051 7362
+ 1 7044
= 7355 7364
spec 56 380 2338
refl 7353
law 7367
subst 7365 7352 380 7366 7368
subst 7356 7357 4630 7363 7369
spec 7130 380 7131
subst 7351 7353 4630 7370 7371
= 4582 7065
refl 4576
law 7374
subst 7373 304 4850 7172 7375
subst 7348 7349 4630 7372 7376
* 4576 69
refl 7378
law 7379
subst 7347 4576 4630 7377 7380
subst 4602 7341 7177 7346 7381
subst 4602 7177 7017 7340 7382
subst 4602 7017 4604 7176 7383
subst 4602 4604 4605 7013 7384
subst 4600 69 198 2338 7385
mp 4581 4597 7386
mp 4578 2338 7387
intro 7388
gen 7389
mp 4494 4575 7390
intro 7391
dne 7392
mp 4491 2338 7393
intro 7394
gen 7395
mp 4487 4488 7396
intro 7397
dne 7398
mp 4485 2338 7399
intro 7400
gen 7401
mp 4481 4482 7402
intro 7403
dne 7404
mp 4483 2338 7405
intro 7406
gen 7407
mp 4481 4482 7408
intro 7409
dne 7410
mp 4455 2338 7411
intro 7412
gen 7413
mp 1774 4454 7414
intro 7415
dne 7416
mp 2090 2338 7417
intro 7418
= 794 2164
imp 1465 196
imp 1543 1623
imp 7422 89
imp 7423 89
imp 1508 7424
imp 7425 89
imp 7426 89
imp 1473 7427
imp 7428 89
imp 7429 89
all 7430
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 89
all 7436
imp 7437 89
imp 7438 89
all 7439
imp 7440 89
imp 1471 7441
imp 7442 89
imp 7421 7443
imp 7444 89
imp 7445 196
imp 1465 7446
= 2779 17
imp 7448 89
all 7449
imp 7450 89
imp 7451 196
= 25 380
imp 7453 89
all 7454
imp 7455 89
= 1038 332
imp 3669 1740
imp 7458 89
imp 7459 89
imp 7457 7460
imp 7461 89
imp 7462 89
all 7463
imp 7464 89
imp 7465 89
all 7466
imp 7467 89
imp 7468 89
all 7469
imp 7470 89
imp 7471 89
all 7472
imp 7473 89
imp 7456 7474
imp 7475 89
imp 7452 7476
imp 7477 89
imp 7478 196
imp 7451 7479
all 7480
spec 1765 117 2338
spec 7481 17 7482
spec 7447 5 7483
mp 1770 7484 2338
mp 1849 7485 2338
subst 4375 5 0 7486 4406
* 340 0
* 1 378
= 7488 7489
= 1 5
imp 1653 196
imp 1690 1626
imp 7493 89
imp 7494 89
imp 1655 7495
imp 7496 89
imp 7497 89
all 7498
imp 7499 89
imp 7500 89
all 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 790 7509
imp 7510 89
imp 7492 7511
imp 7512 89
imp 7513 196
imp 1653 7514
= 3692 17
imp 7516 89
all 7517
imp 7518 89
imp 7519 196
= 25 381
imp 7521 89
all 7522
imp 7523 89
= 1038 1048
imp 3726 1740
imp 7526 89
imp 7527 89
imp 7525 7528
imp 7529 89
imp 7530 89
all 7531
imp 7532 89
imp 7533 89
all 7534
imp 7535 89
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
all 7540
imp 7541 89
imp 7524 7542
imp 7543 89
imp 7520 7544
imp 7545 89
imp 7546 196
imp 7519 7547
all 7548
spec 1765 378 2338
spec 7549 173 7550
spec 7515 1 7551
= 1649 6
imp 7553 89
all 7554
imp 7555 89
imp 4445 7556
spec 180 378 2338
spec 7557 17 7558
mp 1770 7559 2338
mp 1982 7552 7560
mp 2087 7561 2338
refl 1
law 7563
subst 7491 1 0 7562 7564
= 7488 1
* 0 173
= 1 4418
= 4418 1
* 0 3072
spec 49 3072 2338
= 4418 48
refl 7567
law 7573
subst 7572 173 3072 3118 7574
subst 7569 7570 0 7571 7575
subst 7568 7567 0 7576 7574
* 3074 0
mul0 3074
law 7579
* 1 0
= 7488 7581
* 378 0
refl 7583
law 7584
subst 7582 378 3074 3467 7585
subst 7566 7578 0 7580 7586
subst 7566 0 7567 7577 7587
subst 7490 0 1 7565 7588
subst 7420 0 5 7487 7589
mp 2090 2338 7590
intro 7591
mp 4441 7419 7592
intro 7593
dne 7594
intro 7595
intro 7596
gen 7597
gen 7598
gen 7599
gen 7600
mp 2096 4440 7601
intro 7602
= 3437 17
imp 7604 89
all 7605
imp 7606 89
= 3437 3258
imp 7608 89
all 7609
* 239 1
= 7611 117
imp 7612 89
all 7613
imp 7614 89
+ 238 1
= 7616 132
imp 7617 89
all 7618
imp 7619 89
= 4662 5
imp 7621 89
all 7622
imp 7623 89
subst 4303 17 0 2338 4371
spec 92 132 2338
subst 7624 0 17 7625 7626
intro 7627
imp 4034 89
all 7629
imp 7630 89
spec 2051 17 2338
+ 117 132
+ 7633 1
+ 0 132
= 7634 7635
imp 7636 89
all 7637
imp 7638 89
+ 3378 1
+ 0 5
= 7640 7641
imp 7642 89
all 7643
imp 7644 89
= 133 0
imp 7646 89
all 7647
imp 7648 89
imp 7645 7649
+ 703 1
= 7651 18
imp 7652 89
all 7653
imp 7654 89
imp 7655 3234
all 7656
spec 171 17 2338
spec 7657 0 7658
spec 7650 117 7659
= 7616 7635
imp 7661 89
all 7662
imp 7663 89
= 7634 238
imp 7665 89
all 7666
imp 7667 89
+ 132 239
+ 7669 1
= 7670 1691
imp 7671 89
all 7672
imp 7673 89
+ 1691 1
= 7675 5
imp 7676 89
all 7677
imp 7678 89
= 7670 5
imp 7680 89
all 7681
imp 7682 89
imp 7679 7683
imp 7674 7684
+ 239 380
+ 7686 1
= 7687 17
imp 7688 89
all 7689
imp 7690 89
= 7687 5
imp 7692 89
all 7693
imp 7694 89
imp 113 7695
imp 7691 7696
all 7697
spec 130 4201 2338
spec 7698 3258 7699
spec 7685 1238 7700
= 4201 3258
= 7633 1
imp 7703 7683
spec 115 4201 2338
spec 7704 3258 7705
= 1 238
spec 3448 17 3449
refl 3258
law 7709
subst 7707 3258 4201 7708 7710
mp 7702 7706 7711
mp 7668 7701 7712
= 133 7635
imp 7714 89
all 7715
imp 7716 89
= 7675 239
imp 7718 89
all 7719
imp 7720 89
imp 4387 7679
imp 7721 7722
+ 3605 1
= 7724 17
imp 7725 89
all 7726
imp 7727 89
= 7724 5
imp 7729 89
all 7730
imp 7731 89
imp 113 7732
imp 7728 7733
all 7734
spec 130 3258 2338
spec 7735 117 7736
spec 7723 1238 7737
mp 7620 7738 2338
= 117 1238
= 132 1
imp 7741 4387
spec 115 117 2338
spec 7742 1238 7743
= 1 7635
spec 3 117 2338
refl 1238
law 7747
subst 7745 1238 117 7746 7748
mp 7740 7744 7749
mp 7717 7739 7750
mp 7664 7713 7751
mp 7639 7660 7752
mp 7631 7632 7753
mp 2097 7628 7754
intro 7755
+ 4716 1
= 7757 132
imp 7758 89
all 7759
imp 7760 89
= 7616 4716
imp 7762 89
all 7763
imp 7764 89
= 7675 4718
imp 7766 89
all 7767
imp 7768 89
+ 4718 1
= 7770 5
imp 7771 89
all 7772
imp 7773 89
imp 7774 7679
imp 7769 7775
spec 7735 3437 7736
spec 7776 117 7777
= 3258 3437
= 238 1
imp 7780 7679
spec 115 3258 2338
spec 7781 3437 7782
= 1 4716
refl 3437
law 7785
subst 7784 3437 3258 2338 7786
mp 7779 7783 7787
mp 7765 7778 7788
+ 4672 1
= 7790 132
imp 7791 89
all 7792
imp 7793 89
= 7757 4672
imp 7795 89
all 7796
imp 7797 89
= 7770 4674
imp 7799 89
all 7800
imp 7801 89
+ 4674 1
= 7803 5
imp 7804 89
all 7805
imp 7806 89
imp 7807 7774
imp 7802 7808
+ 7211 1
= 7810 17
imp 7811 89
all 7812
imp 7813 89
= 7810 5
imp 7815 89
all 7816
imp 7817 89
imp 113 7818
imp 7814 7819
all 7820
spec 130 3437 2338
spec 7821 3436 7822
spec 7809 117 7823
= 2155 239
imp 7825 89
all 7826
imp 7827 89
= 1109 380
imp 7829 89
all 7830
imp 7831 89
= 7770 7244
imp 7833 89
all 7834
imp 7835 89
imp 113 7836
imp 7832 7837
= 7359 342
imp 7839 89
all 7840
imp 7841 89
+ 4742 1
= 7843 4689
imp 7844 89
all 7845
imp 7846 89
imp 113 7847
imp 7842 7848
all 7849
= 4877 117
imp 7851 89
all 7852
imp 7853 89
+ 4763 1
= 7855 153
imp 7856 89
all 7857
imp 7858 89
imp 113 7859
imp 7854 7860
all 7861
all 7862
spec 162 132 2338
spec 7863 132 7864
spec 7850 1 7865
spec 7838 5 7866
spec 97 132 2338
mp 7828 7867 7868
mp 209 7869 3291
mp 7798 7824 7870
= 3436 117
= 4672 1
imp 7873 7807
spec 115 3436 2338
spec 7874 117 7875
mp 7872 7876 2338
mp 7794 7871 7877
mp 7761 7789 7878
mp 7620 7756 7879
mp 7615 2338 7880
intro 7881
= 4662 132
imp 7883 89
all 7884
imp 7885 89
spec 7884 1 2338
+ 132 7611
= 7888 238
+ 1 7244
= 7890 3447
= 7244 132
imp 7891 7892
+ 1 4742
= 7894 13
= 4742 5
imp 7895 7896
all 7897
spec 46 7611 2338
spec 7898 117 7899
spec 7893 132 7900
+ 239 7244
= 7902 1
+ 4672 7611
+ 4674 7244
= 7905 1
* 239 25
* 380 140
= 7908 1
= 7908 4662
refl 7907
law 7911
subst 7910 25 5 2338 7912
subst 7909 4716 238 2338 7913
= 1 7908
* 380 118
+ 4674 4662
= 7916 7917
spec 4869 17 4870
spec 7918 1 7919
subst 7915 7907 7904 7920 7912
subst 7906 7907 238 7914 7921
= 7902 7890
= 1 4674
refl 4672
law 7925
subst 7924 4672 132 2338 7926
refl 7888
law 7928
subst 7923 132 4672 7927 7929
subst 7903 7904 238 7922 7930
mp 7889 7901 7931
mp 7612 7887 7932
intro 7933
mp 7886 2338 7934
intro 7935
gen 7936
mp 112 2338 7937
intro 7938
dne 7939
mp 7615 2338 7940
intro 7941
mp 205 7882 7942
intro 7943
dne 7944
mp 7615 2338 7945
intro 7946
gen 7947
mp 7610 2338 7948
intro 7949
dne 7950
mp 7607 2338 7951
intro 7952
gen 7953
mp 486 2338 7954
intro 7955
dne 7956
intro 7957
intro 7958
gen 7959
gen 7960
gen 7961
mp 2065 7603 7962
intro 7963
spec 218 0 3322
mp 2050 7965 2338
spec 102 1 2338
mp 102 7966 7967
intro 7968
gen 7969
mp 2052 7964 7970
intro 7971
s 378
+ 7973 1
= 7974 17
imp 7975 89
all 7976
imp 7977 89
imp 7978 196
= 25 378
imp 7980 89
all 7981
imp 7982 89
= 1038 381
= 302 1928
imp 7985 89
all 7986
imp 7987 89
+ 1933 239
= 17 7989
imp 7990 89
all 7991
imp 7992 89
imp 7993 89
imp 7988 7994
imp 7995 89
imp 7996 89
imp 1925 7997
imp 7998 89
imp 7999 89
imp 257 8000
imp 8001 89
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 8008 1740
imp 8009 89
imp 8010 89
imp 7984 8011
imp 8012 89
imp 8013 89
all 8014
imp 8015 89
imp 8016 89
all 8017
imp 8018 89
imp 8019 89
all 8020
imp 8021 89
imp 8022 89
all 8023
imp 8024 89
imp 7983 8025
imp 8026 89
imp 7979 8027
imp 8028 89
imp 8029 89
all 8030
imp 8031 89
all 8032
imp 2046 8033
all 8034
imp 470 196
= 25 0
imp 8037 89
all 8038
imp 8039 89
= 1038 0
= 302 244
imp 8042 89
all 8043
imp 8044 89
+ 249 239
= 17 8046
imp 8047 89
all 8048
imp 8049 89
imp 8050 89
imp 8045 8051
imp 8052 89
imp 8053 89
imp 448 8054
imp 8055 89
imp 8056 89
imp 257 8057
imp 8058 89
imp 8059 89
all 8060
imp 8061 89
imp 8062 89
all 8063
imp 8064 89
imp 8065 1740
imp 8066 89
imp 8067 89
imp 8041 8068
imp 8069 89
imp 8070 89
all 8071
imp 8072 89
imp 8073 89
all 8074
imp 8075 89
imp 8076 89
all 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8040 8082
imp 8083 89
imp 8036 8084
imp 8085 89
imp 8086 89
all 8087
imp 8088 89
all 8089
ind 2046
imp 474 236
= 238 0
imp 8065 417
imp 8094 89
imp 8095 89
imp 8093 8096
imp 8097 89
imp 8098 89
all 8099
imp 8100 89
imp 8101 89
all 8102
imp 8103 89
imp 8104 89
all 8105
imp 8106 89
imp 8107 89
all 8108
imp 8109 89
imp 2050 8110
imp 8111 89
imp 8092 8112
imp 8113 89
spec 8087 0 2338
imp 474 8114
spec 440 0 2338
spec 8116 1 8117
imp 4498 474
imp 102 8119
spec 215 0 2338
spec 8120 1 8121
mp 102 8122 7967
subst 196 0 1 2338 3332
mp 196 2338 8124
intro 8125
mp 4498 8123 8126
mp 474 8118 8127
mp 8114 8115 8128
intro 8129
mp 8089 2338 8130
intro 8131
imp 474 1236
imp 8065 1885
imp 8134 89
imp 8135 89
imp 8093 8136
imp 8137 89
imp 8138 89
all 8139
imp 8140 89
imp 8141 89
all 8142
imp 8143 89
imp 8144 89
all 8145
imp 8146 89
imp 8147 89
all 8148
imp 8149 89
imp 2050 8150
imp 8151 89
imp 8133 8152
imp 8153 89
spec 8087 51 2338
subst 7491 1 0 2338 7564
spec 1317 0 2338
subst 8154 0 1 8156 8157
mp 8154 8155 8158
intro 8159
mp 8089 2338 8160
intro 8161
mp 197 8132 8162
intro 8163
dne 8164
gen 8165
mp 8090 8091 8166
spec 203 1 2338
mp 197 8168 2338
= 1978 117
imp 8170 89
all 8171
imp 8172 89
imp 8173 196
= 118 340
imp 8175 89
all 8176
imp 8177 89
= 1776 343
imp 2012 1853
imp 8180 89
imp 8181 89
imp 8179 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
all 8194
imp 8195 89
imp 8178 8196
imp 8197 89
imp 8174 8198
imp 8199 89
imp 8200 89
all 8201
imp 8202 89
= 341 17
imp 8204 89
all 8205
imp 8206 89
imp 8207 196
= 25 132
imp 8209 89
all 8210
imp 8211 89
= 1038 342
imp 1801 1740
imp 8214 89
imp 8215 89
imp 8213 8216
imp 8217 89
imp 8218 89
all 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
imp 8224 89
all 8225
imp 8226 89
imp 8227 89
all 8228
imp 8229 89
imp 8212 8230
imp 8231 89
imp 8208 8232
imp 8233 89
imp 8234 89
all 8235
= 302 17
imp 8237 89
all 8238
imp 8239 89
imp 8240 196
= 1038 303
imp 1508 1740
imp 8243 89
imp 8244 89
imp 8242 8245
imp 8246 89
imp 8247 89
all 8248
imp 8249 89
imp 8250 89
all 8251
imp 8252 89
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 3229 8259
imp 8260 89
imp 8241 8261
imp 8262 89
imp 8263 89
all 8264
imp 8265 89
spec 8266 1 2338
= 1649 132
imp 8268 89
all 8269
imp 8270 89
imp 8271 196
= 133 301
imp 8273 89
all 8274
imp 8275 89
= 1472 304
imp 1690 7424
imp 8278 89
imp 8279 89
imp 8277 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
imp 8291 89
all 8292
imp 8293 89
imp 8276 8294
imp 8295 89
imp 8272 8296
imp 8297 89
imp 8298 89
all 8299
imp 8300 89
= 302 378
imp 8302 89
all 8303
imp 8304 89
imp 8305 196
= 379 239
imp 8307 89
all 8308
imp 8309 89
= 1917 303
imp 1508 1956
imp 8312 89
imp 8313 89
imp 8311 8314
imp 8315 89
imp 8316 89
all 8317
imp 8318 89
imp 8319 89
all 8320
imp 8321 89
imp 8322 89
all 8323
imp 8324 89
imp 8325 89
all 8326
imp 8327 89
imp 8310 8328
imp 8329 89
imp 8306 8330
imp 8331 89
imp 8332 89
all 8333
imp 7478 89
all 8335
imp 8336 89
spec 8337 6 2338
= 3692 239
imp 8339 89
all 8340
imp 8341 89
imp 8342 196
= 2155 381
imp 8344 89
all 8345
imp 8346 89
= 2534 1048
imp 3726 4307
imp 8349 89
imp 8350 89
imp 8348 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8362 89
all 8363
imp 8364 89
imp 8347 8365
imp 8366 89
imp 8343 8367
imp 8368 89
imp 8369 89
all 8370
imp 8371 89
imp 8271 221
imp 1543 1697
imp 8374 89
imp 8375 89
imp 1690 8376
imp 8377 89
imp 8378 89
imp 8277 8379
imp 8380 89
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 8387 89
all 8388
imp 8389 89
imp 8390 89
all 8391
imp 8392 89
imp 8276 8393
imp 8394 89
imp 8373 8395
imp 8396 89
spec 8370 8 2338
= 3692 5
imp 8399 89
all 8400
imp 8401 89
imp 8402 3603
= 8 381
imp 8404 89
all 8405
imp 8406 89
= 238 1048
imp 370 3611
imp 8409 89
imp 8410 89
imp 3726 8411
imp 8412 89
imp 8413 89
imp 8408 8414
imp 8415 89
imp 8416 89
all 8417
imp 8418 89
imp 8419 89
all 8420
imp 8421 89
imp 8422 89
all 8423
imp 8424 89
imp 8425 89
all 8426
imp 8427 89
imp 8407 8428
imp 8429 89
imp 8403 8430
imp 8431 89
= 1 132
refl 117
law 8434
subst 8433 117 173 2338 8435
= 302 117
imp 8437 89
all 8438
imp 8439 89
imp 8440 1466
= 118 239
imp 8442 89
all 8443
imp 8444 89
= 1776 303
imp 1508 1828
imp 8447 89
imp 8448 89
imp 8446 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8454 89
all 8455
imp 8456 89
imp 8457 89
all 8458
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8445 8463
imp 8464 89
imp 8441 8465
imp 8466 89
= 2779 132
imp 8468 89
all 8469
imp 8470 89
imp 8471 2097
= 133 380
imp 8473 89
all 8474
imp 8475 89
= 1472 332
imp 3669 2107
imp 8478 89
imp 8479 89
imp 8477 8480
imp 8481 89
imp 8482 89
all 8483
imp 8484 89
imp 8485 89
all 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8476 8494
imp 8495 89
imp 8472 8496
imp 8497 89
= 2779 340
imp 8499 89
all 8500
imp 8501 89
imp 8502 196
= 341 380
imp 8504 89
all 8505
imp 8506 89
= 1583 332
imp 3669 1626
imp 8509 89
imp 8510 89
imp 8508 8511
imp 8512 89
imp 8513 89
all 8514
imp 8515 89
imp 8516 89
all 8517
imp 8518 89
imp 8519 89
all 8520
imp 8521 89
imp 8522 89
all 8523
imp 8524 89
imp 8507 8525
imp 8526 89
imp 8503 8527
imp 8528 89
= 3692 340
imp 8530 89
all 8531
imp 8532 89
imp 8533 8037
= 341 381
imp 8535 89
all 8536
imp 8537 89
= 1583 1048
+ 380 132
* 59 8540
= 8541 17
imp 8542 89
imp 408 8543
imp 8544 89
imp 8545 89
imp 1619 8546
imp 8547 89
imp 8548 89
imp 3726 8549
imp 8550 89
imp 8551 89
imp 8539 8552
imp 8553 89
imp 8554 89
all 8555
imp 8556 89
imp 8557 89
all 8558
imp 8559 89
imp 8560 89
all 8561
imp 8562 89
imp 8563 89
all 8564
imp 8565 89
imp 8538 8566
imp 8567 89
imp 8534 8568
imp 8569 89
imp 8529 8570
imp 8498 8571
= 1102 239
imp 8573 89
all 8574
imp 8575 89
imp 8576 1466
= 2155 342
imp 8578 89
all 8579
imp 8580 89
= 2534 258
imp 2596 1549
imp 8583 89
imp 8584 89
imp 1152 8585
imp 8586 89
imp 8587 89
imp 8582 8588
imp 8589 89
imp 8590 89
all 8591
imp 8592 89
imp 8593 89
all 8594
imp 8595 89
imp 8596 89
all 8597
imp 8598 89
imp 8599 89
all 8600
imp 8601 89
imp 8581 8602
imp 8603 89
imp 8577 8604
imp 8605 89
= 1102 301
imp 8607 89
all 8608
imp 8609 89
imp 8610 196
= 302 342
imp 8612 89
all 8613
imp 8614 89
= 2636 258
imp 1152 3729
imp 8617 89
imp 8618 89
imp 8616 8619
imp 8620 89
imp 8621 89
all 8622
imp 8623 89
imp 8624 89
all 8625
imp 8626 89
imp 8627 89
all 8628
imp 8629 89
imp 8630 89
all 8631
imp 8632 89
imp 8615 8633
imp 8634 89
imp 8611 8635
imp 8636 89
= 3781 301
imp 8638 89
all 8639
imp 8640 89
imp 8641 221
= 302 343
imp 8643 89
all 8644
imp 8645 89
= 2636 1516
imp 2661 1697
imp 8648 89
imp 8649 89
imp 3827 8650
imp 8651 89
imp 8652 89
imp 8647 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
imp 8661 89
all 8662
imp 8663 89
imp 8664 89
all 8665
imp 8666 89
imp 8646 8667
imp 8668 89
imp 8642 8669
imp 8670 89
imp 8637 8671
imp 8606 8672
all 8673
spec 4184 17 4185
spec 8674 5 8675
spec 8572 1 8676
mp 8467 8677 2338
mp 8332 8678 2338
subst 8432 173 117 8436 8679
mp 8397 8398 8680
intro 8681
mp 8372 2338 8682
intro 8683
gen 8684
mp 8334 8338 8685
intro 8686
dne 8687
mp 8301 2338 8688
intro 8689
gen 8690
mp 8236 8267 8691
intro 8692
dne 8693
mp 8203 2338 8694
intro 8695
gen 8696
mp 201 8169 8697
intro 8698
dne 8699
mp 8032 2338 8700
intro 8701
+ 281 1
= 8703 5
imp 8704 89
all 8705
imp 8706 89
imp 8707 1236
= 8 173
imp 8709 89
all 8710
imp 8711 89
= 238 301
= 174 1516
imp 8714 89
all 8715
imp 8716 89
imp 8717 297
all 8718
all 8719
* 3924 5
s 8721
= 302 8722
imp 8723 89
all 8724
imp 8725 89
* 1 8722
+ 8727 239
= 17 8728
imp 8729 89
all 8730
imp 8731 89
imp 8732 89
imp 8726 8733
imp 8734 89
imp 8735 89
imp 8720 8736
imp 8737 89
imp 8738 89
imp 257 8739
imp 8740 89
imp 8741 89
all 8742
imp 8743 89
imp 8744 89
all 8745
imp 8746 89
imp 8747 1885
imp 8748 89
imp 8749 89
imp 8713 8750
imp 8751 89
imp 8752 89
all 8753
imp 8754 89
imp 8755 89
all 8756
imp 8757 89
imp 8758 89
all 8759
imp 8760 89
imp 8761 89
all 8762
imp 8763 89
imp 8712 8764
imp 8765 89
imp 8708 8766
imp 8767 89
spec 8030 51 2338
= 7974 5
imp 8770 89
all 8771
imp 8772 89
imp 8773 1236
= 8 378
imp 8775 89
all 8776
imp 8777 89
= 238 381
imp 8008 1885
imp 8780 89
imp 8781 89
imp 8779 8782
imp 8783 89
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
all 8788
imp 8789 89
imp 8790 89
all 8791
imp 8792 89
imp 8793 89
all 8794
imp 8795 89
imp 8778 8796
imp 8797 89
imp 8774 8798
imp 8799 89
spec 1317 6 2338
subst 8800 0 1 8156 8801
mp 8768 8769 8802
intro 8803
mp 8032 2338 8804
intro 8805
mp 197 8702 8806
intro 8807
dne 8808
gen 8809
intro 8810
gen 8811
mp 8035 8167 8812
mp 2047 7972 8813
intro 8814
= 117 17
imp 8816 89
= 17 117
imp 8818 89
= 117 1
imp 8820 89
= 341 5
imp 8822 89
all 8823
imp 8824 89
imp 8821 8825
imp 858 8826
spec 215 17 2338
spec 8827 117 8828
mp 1775 8829 4454
subst 4303 17 117 2338 4371
mp 8816 2338 8831
intro 8832
mp 8819 8830 8833
+ 340 5
= 8835 239
imp 8836 4068
+ 301 17
= 8838 380
imp 8839 4126
all 8840
+ 381 17
= 8842 342
= 3857 342
imp 8844 89
all 8845
imp 8846 89
imp 8847 1466
= 7359 303
imp 8849 89
all 8850
imp 8851 89
+ 258 117
= 8853 1040
imp 6703 1549
imp 8855 89
imp 8856 89
imp 3902 8857
imp 8858 89
imp 8859 89
imp 8854 8860
imp 8861 89
imp 8862 89
all 8863
imp 8864 89
imp 8865 89
all 8866
imp 8867 89
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
all 8872
imp 8873 89
imp 8852 8874
imp 8875 89
imp 8848 8876
imp 8877 89
= 3857 343
imp 8879 89
all 8880
imp 8881 89
imp 8882 196
= 1102 303
imp 8884 89
all 8885
imp 8886 89
+ 1516 117
= 8888 1040
imp 5687 1623
imp 8890 89
imp 8891 89
imp 3902 8892
imp 8893 89
imp 8894 89
imp 8889 8895
imp 8896 89
imp 8897 89
all 8898
imp 8899 89
imp 8900 89
all 8901
imp 8902 89
imp 8903 89
all 8904
imp 8905 89
imp 8906 89
all 8907
imp 8908 89
imp 8887 8909
imp 8910 89
imp 8883 8911
imp 8912 89
= 3925 343
imp 8914 89
all 8915
imp 8916 89
imp 8917 221
= 1102 304
imp 8919 89
all 8920
imp 8921 89
= 8888 1481
imp 5687 1697
imp 8924 89
imp 8925 89
imp 3971 8926
imp 8927 89
imp 8928 89
imp 8923 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8922 8943
imp 8944 89
imp 8918 8945
imp 8946 89
imp 8913 8947
imp 8878 8948
imp 8843 8949
all 8950
all 8951
= 1460 303
= 5257 132
imp 8954 89
all 8955
imp 8956 89
imp 8957 1466
= 133 332
imp 8959 89
all 8960
imp 8961 89
= 1472 1161
imp 6282 1552
imp 8964 89
imp 8965 89
imp 8963 8966
imp 8967 89
imp 8968 89
all 8969
imp 8970 89
imp 8971 89
all 8972
imp 8973 89
imp 8974 89
all 8975
imp 8976 89
imp 8977 89
all 8978
imp 8979 89
imp 8962 8980
imp 8981 89
imp 8958 8982
imp 8983 89
= 5257 340
imp 8985 89
all 8986
imp 8987 89
imp 8988 196
= 341 332
imp 8990 89
all 8991
imp 8992 89
= 1583 1161
imp 6282 1626
imp 8995 89
imp 8996 89
imp 8994 8997
imp 8998 89
imp 8999 89
all 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 8993 9011
imp 9012 89
imp 8989 9013
imp 9014 89
= 5146 340
imp 9016 89
all 9017
imp 9018 89
imp 9019 221
= 341 1048
imp 9021 89
all 9022
imp 9023 89
= 1583 1162
imp 5195 1700
imp 9026 89
imp 9027 89
imp 9025 9028
imp 9029 89
imp 9030 89
all 9031
imp 9032 89
imp 9033 89
all 9034
imp 9035 89
imp 9036 89
all 9037
imp 9038 89
imp 9039 89
all 9040
imp 9041 89
imp 9024 9042
imp 9043 89
imp 9020 9044
imp 9045 89
imp 9015 9046
imp 8984 9047
imp 8953 9048
all 9049
all 9050
all 9051
spec 1728 132 2338
spec 9052 117 9053
spec 8952 1 9054
spec 8841 17 9055
spec 8837 5 9056
mp 1913 9057 2338
mp 2128 9058 2338
mp 2153 9059 2338
mp 3635 2338 9060
intro 9061
gen 9062
mp 1915 8834 9063
intro 9064
dne 9065
mp 2036 2338 9066
intro 9067
= 1 18
= 13 51
= 379 117
imp 9071 89
all 9072
imp 9073 89
imp 9074 1236
= 118 117
imp 9076 89
all 9077
imp 9078 89
= 1776 380
imp 1825 1293
imp 9081 89
imp 9082 89
imp 1075 9083
imp 9084 89
imp 9085 89
imp 9080 9086
imp 9087 89
imp 9088 89
all 9089
imp 9090 89
imp 9091 89
all 9092
imp 9093 89
imp 9094 89
all 9095
imp 9096 89
imp 9097 89
all 9098
imp 9099 89
imp 9079 9100
imp 9101 89
imp 9075 9102
imp 9103 89
imp 9074 1466
imp 1075 1828
imp 9106 89
imp 9107 89
imp 9080 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 9113 89
all 9114
imp 9115 89
imp 9116 89
all 9117
imp 9118 89
imp 9119 89
all 9120
imp 9121 89
imp 9079 9122
imp 9123 89
imp 9105 9124
imp 9125 89
= 341 132
imp 9127 89
all 9128
imp 9129 89
imp 9130 2097
= 133 132
imp 9132 89
all 9133
imp 9134 89
= 1472 342
imp 1801 2107
imp 9137 89
imp 9138 89
imp 9136 9139
imp 9140 89
imp 9141 89
all 9142
imp 9143 89
imp 9144 89
all 9145
imp 9146 89
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
all 9151
imp 9152 89
imp 9135 9153
imp 9154 89
imp 9131 9155
imp 9156 89
imp 9130 196
imp 1801 7424
imp 9159 89
imp 9160 89
imp 9136 9161
imp 9162 89
imp 9163 89
all 9164
imp 9165 89
imp 9166 89
all 9167
imp 9168 89
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
all 9173
imp 9174 89
imp 9135 9175
imp 9176 89
imp 9158 9177
imp 9178 89
= 17 1
imp 9179 9180
imp 9157 9181
= 302 239
imp 9183 89
all 9184
imp 9185 89
imp 9186 1466
= 2534 303
imp 1508 8585
imp 9189 89
imp 9190 89
imp 9188 9191
imp 9192 89
imp 9193 89
all 9194
imp 9195 89
imp 9196 89
all 9197
imp 9198 89
imp 9199 89
all 9200
imp 9201 89
imp 9202 89
all 9203
imp 9204 89
imp 7828 9205
imp 9206 89
imp 9187 9207
imp 9208 89
imp 9186 196
imp 1508 4307
imp 9211 89
imp 9212 89
imp 9188 9213
imp 9214 89
imp 9215 89
all 9216
imp 9217 89
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
all 9225
imp 9226 89
imp 7828 9227
imp 9228 89
imp 9210 9229
imp 9230 89
imp 9231 109
imp 9209 9232
all 9233
= 2779 117
imp 9235 89
all 9236
imp 9237 89
imp 9238 1466
= 118 380
imp 9240 89
all 9241
imp 9242 89
= 1776 332
imp 3669 1828
imp 9245 89
imp 9246 89
imp 9244 9247
imp 9248 89
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
all 9253
imp 9254 89
imp 9255 89
all 9256
imp 9257 89
imp 9258 89
all 9259
imp 9260 89
imp 9243 9261
imp 9262 89
imp 9239 9263
imp 9264 89
imp 9238 196
imp 3669 1853
imp 9267 89
imp 9268 89
imp 9244 9269
imp 9270 89
imp 9271 89
all 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9243 9283
imp 9284 89
imp 9266 9285
imp 9286 89
imp 9287 109
imp 9265 9288
all 9289
all 9290
spec 1879 17 2338
spec 9291 17 9292
spec 9234 5 9293
spec 9182 51 9294
= 7 132
imp 9296 89
all 9297
imp 9298 89
imp 9299 2097
= 1472 132
imp 1263 2107
imp 9302 89
imp 9303 89
imp 9301 9304
imp 9305 89
imp 9306 89
all 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9312 89
all 9313
imp 9314 89
imp 9315 89
all 9316
imp 9317 89
imp 858 9318
imp 9319 89
imp 9300 9320
imp 9321 89
subst 9322 117 17 2338 2338
mp 9126 9295 9323
spec 1906 17 2338
mp 9104 9324 9325
subst 4375 5 51 9326 4406
= 461 51
imp 1647 196
imp 1577 9329
spec 7481 173 7482
spec 9330 1 9331
= 7 340
imp 9333 89
all 9334
imp 9335 89
subst 8433 117 17 2338 8435
spec 97 173 2338
subst 9336 17 117 9337 9338
mp 1911 9332 9339
mp 1977 9340 2338
subst 7491 1 0 9341 7564
subst 9328 0 1 9342 3051
subst 9070 51 5 9327 9343
refl 8
law 9345
subst 9069 8 51 9344 9346
imp 9336 1236
= 1583 132
imp 1619 1293
imp 9350 89
imp 9351 89
imp 1263 9352
imp 9353 89
imp 9354 89
imp 9349 9355
imp 9356 89
imp 9357 89
all 9358
imp 9359 89
imp 9360 89
all 9361
imp 9362 89
imp 9363 89
all 9364
imp 9365 89
imp 9366 89
all 9367
imp 9368 89
imp 8825 9369
imp 9370 89
imp 9348 9371
imp 9372 89
= 378 198
refl 173
law 9375
subst 9374 17 117 9337 9376
spec 1906 173 2338
subst 9373 173 378 9377 9378
subst 7513 51 8 9347 9379
mp 2036 2338 9380
intro 9381
mp 8817 9068 9382
intro 9383
dne 9384
mp 2036 2338 9385
intro 9386
= 13 0
= 2 0
= 118 378
imp 9390 89
all 9391
imp 9392 89
imp 858 4445
imp 1465 9394
imp 113 3389
imp 7451 9396
all 9397
spec 130 378 2338
spec 9398 17 9399
spec 9395 173 9400
mp 1770 9401 2338
spec 107 17 2338
mp 9393 9402 9403
mp 1911 9332 9404
mp 1977 9405 2338
subst 7491 1 0 9406 7564
add0 0
law 9408
subst 9389 0 1 9407 9409
subst 9388 0 5 7487 9410
subst 9069 8 0 9411 9346
= 1649 5
imp 9413 89
all 9414
imp 9415 89
imp 9416 236
= 8 301
imp 9418 89
all 9419
imp 9420 89
= 238 304
imp 1690 417
imp 9423 89
imp 9424 89
imp 9422 9425
imp 9426 89
imp 9427 89
all 9428
imp 9429 89
imp 9430 89
all 9431
imp 9432 89
imp 9433 89
all 9434
imp 9435 89
imp 9436 89
all 9437
imp 9438 89
imp 9421 9439
imp 9440 89
imp 9417 9441
imp 9442 89
imp 9416 9443
spec 440 378 2338
spec 9444 173 9445
mp 1982 9446 7560
subst 7513 0 8 9412 9447
mp 2036 2338 9448
intro 9449
mp 4441 9387 9450
intro 9451
dne 9452
intro 9453
intro 9454
gen 9455
gen 9456
gen 9457
gen 9458
mp 2042 8815 9459
intro 9460
spec 1036 1 2338
= 174 17
imp 9463 89
all 9464
imp 9465 89
imp 9466 1236
= 25 17
imp 9468 89
all 9469
imp 9470 89
= 1038 239
imp 1099 1293
imp 9473 89
imp 9474 89
imp 331 9475
imp 9476 89
imp 9477 89
imp 9472 9478
imp 9479 89
imp 9480 89
all 9481
imp 9482 89
imp 9483 89
all 9484
imp 9485 89
imp 9486 89
all 9487
imp 9488 89
imp 9489 89
all 9490
imp 9491 89
imp 9471 9492
imp 9493 89
imp 9467 9494
imp 9495 89
* 52 51
= 9497 1
= 3320 5
= 3102 17
= 1288 5
imp 9501 9104
imp 1346 9502
imp 1442 9503
imp 1442 9504
imp 9500 9505
= 3104 117
= 302 383
imp 9508 89
all 9509
imp 9510 89
+ 388 239
= 17 9512
imp 9513 89
all 9514
imp 9515 89
imp 9516 89
imp 9511 9517
imp 9518 89
imp 9519 89
imp 377 9520
imp 9521 89
imp 9522 89
imp 257 9523
imp 9524 89
imp 9525 89
all 9526
imp 9527 89
imp 9528 89
all 9529
imp 9530 89
= 341 383
imp 9532 89
all 9533
imp 9534 89
+ 388 132
= 17 9536
imp 9537 89
all 9538
imp 9539 89
imp 9540 89
imp 9535 9541
imp 9542 89
imp 9543 89
imp 377 9544
imp 9545 89
imp 9546 89
imp 257 9547
imp 9548 89
imp 9549 89
all 9550
imp 9551 89
imp 9552 89
all 9553
imp 9554 89
imp 9130 1236
imp 1543 1293
imp 9557 89
imp 9558 89
imp 1801 9559
imp 9560 89
imp 9561 89
imp 9136 9562
imp 9563 89
imp 9564 89
all 9565
imp 9566 89
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
all 9571
imp 9572 89
imp 9573 89
all 9574
imp 9575 89
imp 9135 9576
imp 9577 89
imp 9556 9578
imp 9579 89
imp 1289 9580
imp 1346 9581
imp 9555 9582
imp 9531 9583
imp 9507 9584
all 9585
= 3453 132
imp 9186 1236
imp 2596 1293
imp 9589 89
imp 9590 89
imp 1508 9591
imp 9592 89
imp 9593 89
imp 9188 9594
imp 9595 89
imp 9596 89
all 9597
imp 9598 89
imp 9599 89
all 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
imp 9605 89
all 9606
imp 9607 89
imp 7828 9608
imp 9609 89
imp 9588 9610
imp 9611 89
imp 1289 9612
imp 1346 9613
imp 370 9614
imp 1263 9615
imp 9587 9616
all 9617
all 9618
= 2779 380
imp 9620 89
all 9621
imp 9622 89
imp 9623 1236
= 1114 332
imp 1189 1293
imp 9626 89
imp 9627 89
imp 3669 9628
imp 9629 89
imp 9630 89
imp 9625 9631
imp 9632 89
imp 9633 89
all 9634
imp 9635 89
imp 9636 89
all 9637
imp 9638 89
imp 9639 89
all 9640
imp 9641 89
imp 9642 89
all 9643
imp 9644 89
imp 7832 9645
imp 9646 89
imp 9624 9647
imp 9648 89
imp 1289 9649
imp 408 9650
imp 1099 9651
imp 331 9652
imp 9472 9653
all 9654
all 9655
all 9656
= 1102 342
imp 9658 89
all 9659
imp 9660 89
imp 9661 1107
= 8853 258
imp 6703 1195
imp 9664 89
imp 9665 89
imp 1152 9666
imp 9667 89
imp 9668 89
imp 9663 9669
imp 9670 89
imp 9671 89
all 9672
imp 9673 89
imp 9674 89
all 9675
imp 9676 89
imp 9677 89
all 9678
imp 9679 89
imp 9680 89
all 9681
imp 9682 89
imp 7842 9683
imp 9684 89
imp 9662 9685
imp 9686 89
imp 1101 9687
imp 408 9688
imp 1825 9689
imp 1075 9690
imp 9080 9691
all 9692
all 9693
all 9694
all 9695
= 3857 380
imp 9697 89
all 9698
imp 9699 89
imp 9700 1107
= 1109 303
imp 9702 89
all 9703
imp 9704 89
= 1114 1040
imp 3902 1198
imp 9707 89
imp 9708 89
imp 9706 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
all 9715
imp 9716 89
imp 9717 89
all 9718
imp 9719 89
imp 9720 89
all 9721
imp 9722 89
imp 9705 9723
imp 9724 89
imp 9701 9725
imp 9726 89
imp 1101 9727
imp 408 9728
imp 1099 9729
imp 1801 9730
imp 8213 9731
all 9732
all 9733
all 9734
all 9735
all 9736
spec 1230 5 2338
spec 9737 5 9738
spec 9696 51 9739
spec 9657 0 9740
spec 9619 1 9741
spec 9586 1 9742
spec 9506 51 9743
add0 5
law 9745
mp 9499 9744 9746
mp 992 9747 2338
mp 992 9748 2338
mp 460 9749 2338
* 3078 51
= 9751 1
= 9751 52
refl 9497
law 9754
subst 9753 52 1 3083 9755
subst 9752 52 1 3083 9756
mp 9498 9750 9757
mp 9496 2338 9758
intro 9759
gen 9760
mp 1035 9462 9761
intro 9762
dne 9763
gen 9764
mp 1907 9461 9765
intro 9766
= 132 117
= 239 132
= 380 239
* 380 198
* 239 198
= 9771 9772
* 342 198
= 9774 9771
= 342 380
imp 9775 9776
* 303 198
= 9778 226
= 303 5
imp 9779 9780
all 9781
spec 234 380 2338
spec 9782 239 9783
spec 9777 1 9784
= 4831 4662
* 342 577
= 9787 1
* 239 69
* 69 239
* 577 380
= 9791 1
* 380 577
= 1 9793
= 9793 1
= 9793 4662
refl 9789
law 9797
subst 9796 69 2392 3187 9798
subst 9795 4633 4619 4821 9799
subst 9794 9789 4619 9800 9798
= 9791 4678
refl 9790
law 9803
subst 9802 69 2392 3187 9804
subst 9792 4917 4619 4967 9805
subst 9792 4619 9789 9801 9806
= 1 9791
imp 6241 5151
imp 6306 5225
imp 9810 89
imp 9811 89
imp 6282 9812
imp 9813 89
imp 9814 89
imp 6248 9815
imp 9816 89
imp 9817 89
all 9818
imp 9819 89
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
all 9824
imp 9825 89
imp 9826 89
all 9827
imp 9828 89
imp 6246 9829
imp 9830 89
imp 9809 9831
imp 9832 89
imp 6334 5255
imp 6400 5330
imp 9835 89
imp 9836 89
imp 6376 9837
imp 9838 89
imp 9839 89
imp 6342 9840
imp 9841 89
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
imp 9847 89
imp 9848 89
all 9849
imp 9850 89
imp 9851 89
all 9852
imp 9853 89
imp 6340 9854
imp 9855 89
imp 9834 9856
imp 9857 89
* 483 380
= 9859 132
imp 4479 9860
imp 6119 9861
imp 6449 9862
imp 6425 9863
imp 9858 9864
imp 6460 5397
imp 6526 5472
imp 9867 89
imp 9868 89
imp 6502 9869
imp 9870 89
imp 9871 89
imp 6468 9872
imp 9873 89
imp 9874 89
all 9875
imp 9876 89
imp 9877 89
all 9878
imp 9879 89
imp 9880 89
all 9881
imp 9882 89
imp 9883 89
all 9884
imp 9885 89
imp 6466 9886
imp 9887 89
imp 9866 9888
imp 9889 89
= 2597 239
imp 5549 9891
imp 1189 9892
imp 6576 9893
imp 6552 9894
imp 9890 9895
all 9896
imp 6587 5562
imp 6653 5637
imp 9899 89
imp 9900 89
imp 6629 9901
imp 9902 89
imp 9903 89
imp 6595 9904
imp 9905 89
imp 9906 89
all 9907
imp 9908 89
imp 9909 89
all 9910
imp 9911 89
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
all 9916
imp 9917 89
imp 6593 9918
imp 9919 89
imp 9898 9920
imp 9921 89
imp 6703 5688
imp 3902 9923
imp 6679 9924
imp 9922 9925
all 9926
all 9927
imp 6714 5700
imp 6781 5775
imp 9930 89
imp 9931 89
imp 6757 9932
imp 9933 89
imp 9934 89
imp 6723 9935
imp 9936 89
imp 9937 89
all 9938
imp 9939 89
imp 9940 89
all 9941
imp 9942 89
imp 9943 89
all 9944
imp 9945 89
imp 9946 89
all 9947
imp 9948 89
imp 6721 9949
imp 9950 89
imp 9929 9951
imp 9952 89
imp 6306 5800
imp 6282 9954
imp 6248 9955
imp 9953 9956
all 9957
all 9958
all 9959
spec 6922 239 6999
spec 9960 132 9961
spec 9928 117 9962
spec 9897 17 9963
spec 9865 5 9964
mp 9833 9965 2338
mp 6237 9966 2338
mp 6119 9967 2338
mp 1801 9968 2338
mp 370 9969 2338
subst 9808 9790 117 9970 9804
subst 7741 9790 9789 9807 9971
subst 7137 117 9789 9972 7009
= 1 4606
subst 9974 4603 7014 7144 7142
= 9787 4831
* 380 69
refl 9977
law 9978
subst 9976 69 2392 3187 9979
subst 9788 7182 7014 7324 9980
subst 9788 7014 4603 9975 9981
subst 9788 4603 9789 9973 9982
subst 9786 69 198 2338 9983
mp 9773 9785 9984
mp 9770 2338 9985
intro 9986
gen 9987
mp 4494 4575 9988
intro 9989
dne 9990
mp 9769 2338 9991
intro 9992
gen 9993
mp 4487 4488 9994
intro 9995
dne 9996
mp 9768 2338 9997
intro 9998
gen 9999
mp 4481 4482 10000
intro 10001
dne 10002
mp 8816 2338 10003
intro 10004
gen 10005
mp 4481 4482 10006
intro 10007
dne 10008
mp 37 2338 10009
intro 10010
gen 10011
mp 1774 4454 10012
intro 10013
dne 10014
mp 109 2338 10015
intro 10016
spec 7447 1 7483
mp 1770 10018 2338
mp 1874 10019 2338
subst 7491 1 0 10020 7564
subst 9180 0 1 10021 7486
mp 109 2338 10022
intro 10023
mp 4441 10017 10024
intro 10025
dne 10026
intro 10027
intro 10028
gen 10029
gen 10030
gen 10031
gen 10032
mp 1880 9767 10033
intro 10034
mp 1737 2338 2338
intro 10036
intro 10037
mp 1760 2338 10038
intro 10039
dne 10040
mp 1736 10041 2338
intro 10042
intro 10043
gen 10044
gen 10045
gen 10046
mp 1766 10035 10047
intro 10048
imp 1373 474
all 10050
imp 1731 10051
all 10052
imp 1346 474
all 10054
ind 1731
spec 1348 1 2338
mp 1346 10057 2338
subst 7491 1 51 10058 7564
spec 465 0 2338
subst 474 51 1 10059 10060
intro 10061
gen 10062
mp 10055 10056 10063
= 174 343
imp 10065 89
all 10066
imp 10067 89
imp 10068 297
all 10069
all 10070
* 1648 5
s 10072
= 379 10073
imp 10074 89
all 10075
imp 10076 89
* 1 10073
+ 10078 117
= 17 10079
imp 10080 89
all 10081
imp 10082 89
imp 10083 89
imp 10077 10084
imp 10085 89
imp 10086 89
imp 10071 10087
imp 10088 89
imp 10089 89
imp 257 10090
imp 10091 89
imp 10092 89
all 10093
imp 10094 89
imp 10095 89
all 10096
imp 10097 89
= 5 532
imp 10099 89
imp 408 10100
imp 10101 89
imp 10102 89
all 10103
imp 10104 89
imp 10098 10105
spec 1417 5 2338
spec 10106 1 10107
mp 1373 10108 2338
subst 4375 5 1408 2338 4406
= 461 378
imp 10111 89
all 10112
imp 10113 89
= 461 340
imp 10115 89
all 10116
imp 10117 89
= 461 791
imp 10119 89
all 10120
imp 10121 89
imp 474 10122
imp 10118 10123
spec 481 173 2338
spec 10124 1 10125
spec 465 17 2338
mp 10114 10126 10127
imp 408 474
spec 10129 1 2338
mp 1407 10130 2338
mp 474 10128 10131
subst 474 1408 5 10110 10132
intro 10133
mp 1409 2338 2338
intro 10135
intro 10136
mp 1411 2338 10137
intro 10138
dne 10139
mp 1409 10134 10140
intro 10141
mp 1407 2338 2338
intro 10143
intro 10144
mp 1411 2338 10145
intro 10146
dne 10147
mp 1407 10142 10148
intro 10149
mp 1412 10150 2338
mp 470 2338 10151
intro 10152
gen 10153
mp 1414 10109 10154
intro 10155
dne 10156
intro 10157
gen 10158
intro 10159
gen 10160
mp 10053 10064 10161
mp 1732 10049 10162
intro 10163
imp 3696 3603
imp 2661 3611
imp 10166 89
imp 10167 89
imp 3726 10168
imp 10169 89
imp 10170 89
imp 3702 10171
imp 10172 89
imp 10173 89
all 10174
imp 10175 89
imp 10176 89
all 10177
imp 10178 89
imp 10179 89
all 10180
imp 10181 89
imp 10182 89
all 10183
imp 10184 89
imp 3701 10185
imp 10186 89
imp 10165 10187
imp 10188 89
= 3258 0
imp 3785 10190
+ 342 380
* 59 10192
= 10193 17
imp 10194 89
imp 408 10195
imp 10196 89
imp 10197 89
imp 2821 10198
imp 10199 89
imp 10200 89
imp 3827 10201
imp 10202 89
imp 10203 89
imp 3791 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
imp 10209 89
all 10210
imp 10211 89
imp 10212 89
all 10213
imp 10214 89
imp 10215 89
all 10216
imp 10217 89
imp 3790 10218
imp 10219 89
imp 10191 10220
imp 10221 89
imp 8917 8093
+ 303 342
* 59 10224
= 10225 17
imp 10226 89
imp 408 10227
imp 10228 89
imp 10229 89
imp 5687 10230
imp 10231 89
imp 10232 89
imp 3971 10233
imp 10234 89
imp 10235 89
imp 8923 10236
imp 10237 89
imp 10238 89
all 10239
imp 10240 89
imp 10241 89
all 10242
imp 10243 89
imp 10244 89
all 10245
imp 10246 89
imp 10247 89
all 10248
imp 10249 89
imp 8922 10250
imp 10251 89
imp 10223 10252
imp 10253 89
* 301 1
* 382 10255
* 10256 238
= 10257 4612
s 4609
+ 10259 1
= 10260 8722
imp 10261 89
all 10262
imp 10263 89
+ 8727 4609
= 17 10265
imp 10266 89
all 10267
imp 10268 89
imp 10269 89
imp 10264 10270
imp 10271 89
imp 10272 89
imp 8720 10273
imp 10274 89
imp 10275 89
imp 257 10276
imp 10277 89
imp 10278 89
all 10279
imp 10280 89
imp 10281 89
all 10282
imp 10283 89
s 4610
+ 10285 1
= 10286 1928
imp 10287 89
all 10288
imp 10289 89
+ 1933 4610
= 17 10291
imp 10292 89
all 10293
imp 10294 89
imp 10295 89
imp 10290 10296
imp 10297 89
imp 10298 89
imp 1925 10299
imp 10300 89
imp 10301 89
imp 257 10302
imp 10303 89
imp 10304 89
all 10305
imp 10306 89
imp 10307 89
all 10308
imp 10309 89
+ 381 301
= 10311 343
+ 343 381
= 10313 304
= 379 1928
imp 10315 89
all 10316
imp 10317 89
+ 1933 117
= 17 10319
imp 10320 89
all 10321
imp 10322 89
imp 10323 89
imp 10318 10324
imp 10325 89
imp 10326 89
imp 1925 10327
imp 10328 89
imp 10329 89
imp 257 10330
imp 10331 89
imp 10332 89
all 10333
imp 10334 89
imp 10335 89
all 10336
imp 10337 89
* 4612 1
* 10339 1691
= 10340 4609
= 1691 0
imp 5150 10342
+ 332 303
* 59 10344
= 10345 17
imp 10346 89
imp 408 10347
imp 10348 89
imp 10349 89
imp 5219 10350
imp 10351 89
imp 10352 89
imp 5195 10353
imp 10354 89
imp 10355 89
imp 5158 10356
imp 10357 89
imp 10358 89
all 10359
imp 10360 89
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
all 10365
imp 10366 89
imp 10367 89
all 10368
imp 10369 89
imp 5156 10370
imp 10371 89
imp 10343 10372
imp 10373 89
imp 10341 10374
imp 10338 10375
imp 5116 10376
imp 5143 10377
imp 10314 10378
+ 304 343
= 10380 1048
= 379 1594
imp 10382 89
all 10383
imp 10384 89
+ 1599 117
= 17 10386
imp 10387 89
all 10388
imp 10389 89
imp 10390 89
imp 10385 10391
imp 10392 89
imp 10393 89
imp 1591 10394
imp 10395 89
imp 10396 89
imp 257 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
= 3606 4610
= 3605 0
imp 5254 10407
+ 258 332
* 59 10409
= 10410 17
imp 10411 89
imp 408 10412
imp 10413 89
imp 10414 89
imp 5324 10415
imp 10416 89
imp 10417 89
imp 5300 10418
imp 10419 89
imp 10420 89
imp 5263 10421
imp 10422 89
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
all 10427
imp 10428 89
imp 10429 89
all 10430
imp 10431 89
imp 10432 89
all 10433
imp 10434 89
imp 5261 10435
imp 10436 89
imp 10408 10437
imp 10438 89
imp 10406 10439
imp 10405 10440
imp 2661 10441
imp 5383 10442
imp 10381 10443
all 10444
+ 1048 304
= 10446 1516
= 379 1665
imp 10448 89
all 10449
imp 10450 89
+ 1670 117
= 17 10452
imp 10453 89
all 10454
imp 10455 89
imp 10456 89
imp 10451 10457
imp 10458 89
imp 10459 89
imp 1662 10460
imp 10461 89
imp 10462 89
imp 257 10463
imp 10464 89
imp 10465 89
all 10466
imp 10467 89
imp 10468 89
all 10469
imp 10470 89
= 10192 0
imp 5396 10472
+ 1040 258
* 59 10474
= 10475 17
imp 10476 89
imp 408 10477
imp 10478 89
imp 10479 89
imp 5466 10480
imp 10481 89
imp 10482 89
imp 5442 10483
imp 10484 89
imp 10485 89
imp 5405 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
imp 10491 89
all 10492
imp 10493 89
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 5403 10500
imp 10501 89
imp 10473 10502
imp 10503 89
imp 10194 10504
imp 10471 10505
imp 2821 10506
imp 3827 10507
imp 10447 10508
all 10509
all 10510
= 10224 0
imp 5561 10512
+ 1161 1040
* 59 10514
= 10515 17
imp 10516 89
imp 408 10517
imp 10518 89
imp 10519 89
imp 5631 10520
imp 10521 89
imp 10522 89
imp 5607 10523
imp 10524 89
imp 10525 89
imp 5570 10526
imp 10527 89
imp 10528 89
all 10529
imp 10530 89
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
imp 5568 10540
imp 10541 89
imp 10513 10542
imp 10543 89
imp 10226 10544
imp 408 10545
imp 5687 10546
imp 3971 10547
imp 8923 10548
all 10549
all 10550
all 10551
imp 5699 1107
imp 5769 1195
imp 10554 89
imp 10555 89
imp 5745 10556
imp 10557 89
imp 10558 89
imp 5708 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 89
all 10565
imp 10566 89
imp 10567 89
all 10568
imp 10569 89
imp 10570 89
all 10571
imp 10572 89
imp 5706 10573
imp 10574 89
imp 10553 10575
imp 10576 89
imp 1101 10577
imp 408 10578
imp 5219 10579
imp 5195 10580
imp 5158 10581
all 10582
all 10583
all 10584
all 10585
= 1038 1125
= 5808 380
imp 10588 89
all 10589
imp 10590 89
imp 10591 1107
= 1109 2786
imp 10593 89
all 10594
imp 10595 89
= 1114 5160
imp 5857 1198
imp 10598 89
imp 10599 89
imp 10597 10600
imp 10601 89
imp 10602 89
all 10603
imp 10604 89
imp 10605 89
all 10606
imp 10607 89
imp 10608 89
all 10609
imp 10610 89
imp 10611 89
all 10612
imp 10613 89
imp 10596 10614
imp 10615 89
imp 10592 10616
imp 10617 89
imp 1101 10618
imp 408 10619
imp 1099 10620
imp 5300 10621
imp 10587 10622
all 10623
all 10624
all 10625
all 10626
all 10627
spec 1230 343 2338
spec 10628 381 10629
spec 10586 238 10630
spec 10552 301 10631
spec 10511 4612 10632
spec 10445 382 10633
spec 10379 10255 10634
= 10313 1
+ 381 239
s 10637
+ 343 380
s 10639
= 10640 198
refl 10638
law 10642
subst 10641 10637 342 2338 10643
+ 51 7686
+ 51 10645
= 1 10640
= 10640 1
+ 10645 51
+ 380 342
+ 51 10650
+ 10651 51
= 10652 1
+ 7686 51
+ 51 10654
+ 10650 51
+ 51 10656
= 10657 461
= 10656 1
+ 51 380
+ 239 10660
+ 380 461
+ 51 1109
= 10662 10663
+ 342 8
+ 5 7359
= 10665 10666
all 10667
spec 34 239 2338
spec 10668 51 10669
spec 10664 380 10670
+ 380 51
+ 239 10672
+ 380 4876
= 10674 1109
+ 1 342
= 7359 10676
spec 15 380 2338
spec 10677 51 10678
refl 10673
law 10680
subst 10675 10672 10660 10679 10681
+ 10650 1
+ 380 7359
= 10683 10684
+ 4829 1
= 10686 10665
all 10687
spec 23 239 2338
spec 10688 380 10689
spec 10685 51 10690
subst 10659 10673 10661 10682 10691
subst 10659 10661 10645 10671 10692
refl 10655
law 10694
subst 10658 10654 10645 10693 10695
+ 10651 1
+ 51 10683
= 10697 10698
spec 6082 7686 6083
spec 10699 51 10700
subst 10653 10655 10646 10696 10701
s 10645
= 1 10652
+ 10645 0
s 10705
+ 10651 0
s 10707
= 10708 198
add0 10645
law 10710
refl 10706
law 10712
subst 10709 10705 10645 10711 10713
addS 10645 0
law 10715
subst 10653 10706 10703 10714 10716
refl 10649
law 10718
subst 10704 10649 10703 10717 10719
= 10639 1
+ 10660 239
+ 4848 380
= 10723 1
+ 51 3605
+ 51 10192
= 10726 461
spec 10677 239 10678
refl 10725
law 10729
subst 10727 3605 7686 10728 10730
+ 4848 1
+ 51 7359
= 10732 10733
spec 6082 380 6083
spec 10734 239 10735
subst 10724 10725 10645 10731 10736
+ 1 380
= 10639 10738
= 343 1
= 1 4876
= 4876 1
+ 380 0
s 10743
= 4886 198
add0 380
law 10746
refl 10744
law 10748
subst 10745 10743 380 10747 10749
addS 380 0
law 10751
subst 10742 10744 381 10750 10752
refl 10672
law 10754
subst 10741 10672 381 10753 10755
subst 10740 10672 10660 10679 10756
refl 10637
law 10758
subst 10739 381 10660 10757 10759
subst 10721 10722 10645 10737 10760
subst 10641 10637 10645 10761 10643
subst 10648 10703 10649 10720 10762
subst 10648 10649 10646 10702 10763
subst 10647 10638 10646 10764 10643
+ 51 239
+ 10660 10766
+ 4848 10660
= 10768 1
+ 380 10766
+ 51 10770
+ 342 10660
+ 51 10772
= 10773 461
= 10772 1
+ 342 461
= 10776 10733
+ 303 8
+ 5 4877
= 10778 10779
all 10780
spec 34 380 2338
spec 10781 51 10782
spec 10777 239 10783
subst 10775 10725 10645 10731 10784
refl 10771
law 10786
subst 10774 10770 10645 10785 10787
spec 10734 10766 10735
subst 10769 10771 10646 10788 10789
+ 10660 301
+ 4848 381
= 10792 10732
= 381 1
= 1109 10738
spec 15 239 2338
spec 10795 51 10796
= 1 10672
= 10672 1
+ 239 0
s 10800
= 10744 198
add0 239
law 10803
refl 10801
law 10805
subst 10802 10800 239 10804 10806
addS 239 0
law 10808
subst 10799 10801 301 10807 10809
refl 2375
law 10811
subst 10798 2375 301 10810 10812
subst 10794 2375 10766 10797 10813
refl 10791
law 10815
subst 10793 301 10766 10814 10816
+ 1 381
= 10313 10818
refl 10311
law 10820
subst 10819 381 10660 10757 10821
subst 10636 10791 10767 10817 10822
subst 10636 10767 10646 10790 10823
subst 10636 10646 10638 10765 10824
subst 10636 10638 343 10644 10825
mp 10312 10635 10826
mp 5116 10827 6230
* 1516 117
s 10829
+ 10830 1
= 10831 1594
imp 10832 89
all 10833
imp 10834 89
+ 1599 10829
= 17 10836
imp 10837 89
all 10838
imp 10839 89
imp 10840 89
imp 10835 10841
imp 10842 89
imp 10843 89
imp 1591 10844
imp 10845 89
imp 10846 89
imp 257 10847
imp 10848 89
imp 10849 89
all 10850
imp 10851 89
imp 10852 89
all 10853
imp 10854 89
imp 4533 10855
spec 1032 380 2338
spec 10856 5 10857
mp 1825 10858 2338
mp 10310 10828 10859
* 1048 117
s 10861
+ 10862 1
= 10863 1928
imp 10864 89
all 10865
imp 10866 89
+ 1933 10861
= 17 10868
imp 10869 89
all 10870
imp 10871 89
imp 10872 89
imp 10867 10873
imp 10874 89
imp 10875 89
imp 1925 10876
imp 10877 89
imp 10878 89
imp 257 10879
imp 10880 89
imp 10881 89
all 10882
imp 10883 89
imp 10884 89
all 10885
imp 10886 89
imp 5549 10887
spec 1032 239 2338
spec 10888 1 10889
mp 4479 10890 2338
mp 10284 10860 10891
* 4612 382
* 10893 1691
= 10894 1
* 5 10255
* 10896 132
* 381 10897
* 382 1
* 10899 117
* 301 10900
+ 10898 10901
* 17 382
* 10903 239
* 343 10904
* 4613 132
* 381 10906
+ 10905 10907
= 10908 1
* 381 17
* 301 17
+ 10910 10911
* 343 117
* 381 117
+ 10913 10914
= 10915 3374
= 1 303
= 1 10639
subst 10918 10637 342 2338 10759
refl 342
law 10920
subst 10917 342 10637 10919 10921
= 10915 1
+ 4618 4705
+ 17 10924
+ 17 10925
* 10638 17
* 10640 117
= 1 10928
= 10928 1
* 10646 17
+ 51 10651
* 10932 117
= 10933 1
* 10645 17
+ 3013 10935
* 10651 117
+ 3015 10937
= 10938 1
+ 17 10935
+ 117 10937
= 10941 118
= 10937 1
* 7686 17
+ 3013 10944
* 10650 117
+ 3015 10946
= 10947 1
+ 17 10944
+ 117 10946
= 10950 118
= 10946 1
+ 4672 4718
+ 4674 7211
= 10954 1
+ 4618 4718
+ 4641 7211
+ 4641 1
= 10957 10958
refl 10956
law 10960
subst 10959 4718 4705 7216 10961
+ 1 7211
= 10954 10963
refl 10953
law 10965
subst 10964 4672 4618 4681 10966
subst 10955 10956 10924 10962 10967
* 10650 1
+ 4662 4831
= 10969 10970
spec 4834 380 4835
spec 10971 17 10972
subst 10952 10953 10924 10968 10973
refl 10949
law 10975
subst 10951 10944 10924 10974 10976
+ 1 10946
= 10947 10978
refl 10945
law 10980
subst 10979 3013 17 3021 10981
subst 10948 10949 10925 10977 10982
* 10651 1
+ 55 10969
= 10984 10985
spec 3038 7686 3039
spec 10986 17 10987
subst 10943 10945 10925 10983 10988
refl 10940
law 10990
subst 10942 10935 10925 10989 10991
+ 1 10937
= 10938 10993
refl 10936
law 10995
subst 10994 3013 17 3021 10996
subst 10939 10940 10926 10992 10997
* 10932 1
+ 55 10984
= 10999 11000
spec 3038 10645 3039
spec 11001 17 11002
subst 10934 10936 10926 10998 11003
= 10928 3043
refl 10927
law 11006
subst 11005 10638 10646 10764 11007
subst 10930 10931 10926 11004 11008
subst 10929 10927 10926 11009 11007
+ 17 4705
+ 17 4618
+ 11011 11012
+ 117 7021
+ 117 4641
+ 11014 11015
= 11016 1
+ 4705 11012
+ 17 11018
+ 7021 11015
+ 117 11020
= 11021 118
= 11020 1
+ 4705 4618
+ 17 11024
+ 7021 4641
+ 117 11026
= 11027 118
+ 7021 1
+ 1 7021
= 11029 11030
spec 15 4705 2338
spec 11031 4618 11032
refl 11025
law 11034
subst 11028 11024 10924 11033 11035
+ 7021 118
+ 117 11029
= 11037 11038
* 132 303
+ 11040 8
+ 11040 1
+ 5 11042
= 11041 11043
all 11044
spec 34 4705 2338
spec 11045 17 11046
spec 11039 4618 11047
subst 11023 11025 10925 11036 11048
refl 11019
law 11050
subst 11022 11018 10925 11049 11051
+ 11014 1
= 11053 11038
= 7640 3493
all 11055
spec 23 17 2338
spec 11056 4705 11057
spec 11054 11012 11058
subst 11017 11019 10926 11052 11059
+ 11011 10911
+ 11014 10914
= 11062 11053
= 10914 1
* 10766 17
* 10660 117
= 11066 1
+ 3013 4672
+ 3015 4674
= 11069 1
+ 17 4672
+ 117 4674
= 11072 118
refl 11071
law 11074
subst 11073 4672 4618 4681 11075
+ 1 4674
= 11069 11077
refl 11068
law 11079
subst 11078 3013 17 3021 11080
subst 11070 11071 11012 11076 11081
* 10660 1
+ 55 4662
= 11083 11084
spec 3038 239 3039
spec 11085 17 11086
subst 11067 11068 11012 11082 11087
= 10914 3043
refl 10911
law 11090
subst 11089 301 10766 10814 11091
subst 11064 11065 11012 11088 11092
refl 11061
law 11094
subst 11063 10911 11012 11093 11095
+ 1 10914
= 10915 11097
= 10913 1
* 10660 17
* 4848 117
= 11101 1
+ 3013 4718
+ 3015 7211
= 11104 1
+ 17 4718
+ 117 7211
= 11107 118
refl 11106
law 11109
subst 11108 4718 4705 7216 11110
= 11104 10963
refl 11103
law 11113
subst 11112 3013 17 3021 11114
subst 11105 11106 11011 11111 11115
* 4848 1
+ 55 4831
= 11117 11118
spec 3038 380 3039
spec 11119 17 11120
subst 11102 11103 11011 11116 11121
= 10913 3043
refl 10910
law 11124
subst 11123 381 10660 10757 11125
subst 11099 11100 11011 11122 11126
refl 10912
law 11128
subst 11098 10910 11011 11127 11129
subst 10923 11061 11013 11096 11130
subst 10923 11013 10926 11060 11131
subst 10923 10926 10927 11010 11132
subst 10916 10637 342 10922 11133
* 343 1
+ 11135 10907
= 11136 10915
= 1 10904
+ 380 301
= 11139 342
imp 8847 1107
imp 3902 9666
imp 11142 89
imp 11143 89
imp 8854 11144
imp 11145 89
imp 11146 89
all 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
imp 11152 89
all 11153
imp 11154 89
imp 11155 89
all 11156
imp 11157 89
imp 8852 11158
imp 11159 89
imp 11141 11160
imp 11161 89
+ 342 381
= 11163 303
* 70 239
= 11165 117
imp 10338 11166
imp 1801 11167
imp 6119 11168
imp 11164 11169
imp 9833 11170
+ 303 343
= 11172 332
= 2099 132
imp 10405 11174
imp 2596 11175
imp 6449 11176
imp 11173 11177
imp 9858 11178
all 11179
+ 332 304
= 11181 258
imp 10471 2598
imp 1189 11183
imp 1152 11184
imp 11182 11185
imp 9890 11186
all 11187
all 11188
imp 408 1191
imp 6703 11190
imp 3902 11191
imp 8854 11192
imp 9922 11193
all 11194
all 11195
all 11196
imp 6714 1107
imp 6781 1195
imp 11199 89
imp 11200 89
imp 6757 11201
imp 11202 89
imp 11203 89
imp 6723 11204
imp 11205 89
imp 11206 89
all 11207
imp 11208 89
imp 11209 89
all 11210
imp 11211 89
imp 11212 89
all 11213
imp 11214 89
imp 11215 89
all 11216
imp 11217 89
imp 6721 11218
imp 11219 89
imp 11198 11220
imp 11221 89
imp 6306 1448
imp 6282 11223
imp 6248 11224
imp 11222 11225
all 11226
all 11227
all 11228
all 11229
= 6820 380
imp 11231 89
all 11232
imp 11233 89
imp 11234 1107
= 1109 1153
imp 11236 89
all 11237
imp 11238 89
= 1114 5159
imp 6866 1198
imp 11241 89
imp 11242 89
imp 11240 11243
imp 11244 89
imp 11245 89
all 11246
imp 11247 89
imp 11248 89
all 11249
imp 11250 89
imp 11251 89
all 11252
imp 11253 89
imp 11254 89
all 11255
imp 11256 89
imp 11239 11257
imp 11258 89
imp 11235 11259
imp 11260 89
= 1038 1124
imp 6376 1449
imp 11262 11263
imp 11261 11264
all 11265
all 11266
all 11267
all 11268
all 11269
spec 1458 342 2338
spec 11270 380 11271
spec 11230 132 11272
spec 11197 301 11273
spec 11189 17 11274
spec 11180 5 11275
spec 11171 10255 11276
mp 11162 11277 2338
= 11163 1
subst 10918 10637 10645 10761 10759
= 11163 7359
refl 11139
law 11282
subst 11281 301 10766 10814 11283
subst 11279 10770 10645 10785 11284
subst 11279 10645 10637 11280 11285
subst 11279 10637 342 2338 11286
mp 11140 11278 11287
mp 1801 11288 2338
mp 1825 11289 2338
mp 10284 11290 10891
refl 10897
law 11292
subst 11138 10897 17 11291 11293
* 381 1
+ 10913 11295
= 11296 10915
= 1 10906
= 10637 342
imp 8882 2528
imp 5687 2602
imp 11301 89
imp 11302 89
imp 3902 11303
imp 11304 89
imp 11305 89
imp 8889 11306
imp 11307 89
imp 11308 89
all 11309
imp 11310 89
imp 11311 89
all 11312
imp 11313 89
imp 11314 89
all 11315
imp 11316 89
imp 11317 89
all 11318
imp 11319 89
imp 8887 11320
imp 11321 89
imp 11300 11322
imp 11323 89
= 5257 304
imp 11325 89
all 11326
imp 11327 89
imp 11328 1107
= 3857 332
imp 11330 89
all 11331
imp 11332 89
= 5157 1161
imp 5219 1195
imp 11335 89
imp 11336 89
imp 6282 11337
imp 11338 89
imp 11339 89
imp 11334 11340
imp 11341 89
imp 11342 89
all 11343
imp 11344 89
imp 11345 89
all 11346
imp 11347 89
imp 11348 89
all 11349
imp 11350 89
imp 11351 89
all 11352
imp 11353 89
imp 11333 11354
imp 11355 89
imp 11329 11356
imp 11357 89
= 10639 303
* 10339 132
= 11360 117
imp 5549 11361
imp 5116 11362
imp 6119 11363
imp 11359 11364
imp 11358 11365
= 5399 1048
imp 11367 89
all 11368
imp 11369 89
imp 11370 5151
= 5257 258
imp 11372 89
all 11373
imp 11374 89
= 5262 1124
imp 5324 5225
imp 11377 89
imp 11378 89
imp 6376 11379
imp 11380 89
imp 11381 89
imp 11376 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
imp 11387 89
all 11388
imp 11389 89
imp 11390 89
all 11391
imp 11392 89
imp 11393 89
all 11394
imp 11395 89
imp 11375 11396
imp 11397 89
imp 11371 11398
imp 11399 89
+ 304 342
= 11401 332
= 1544 132
imp 4533 11403
imp 2661 11404
imp 6449 11405
imp 11402 11406
imp 11400 11407
all 11408
= 5564 1516
imp 11410 89
all 11411
imp 11412 89
imp 11413 5255
= 5399 1040
imp 11415 89
all 11416
imp 11417 89
= 5404 1153
imp 5466 5330
imp 11420 89
imp 11421 89
imp 6502 11422
imp 11423 89
imp 11424 89
imp 11419 11425
imp 11426 89
imp 11427 89
all 11428
imp 11429 89
imp 11430 89
all 11431
imp 11432 89
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
imp 11418 11439
imp 11440 89
imp 11414 11441
imp 11442 89
+ 1048 303
= 11444 258
imp 6199 2100
imp 2821 11446
imp 1152 11447
imp 11445 11448
imp 11443 11449
all 11450
all 11451
= 5702 1481
imp 11453 89
all 11454
imp 11455 89
imp 11456 5397
= 5564 1161
imp 11458 89
all 11459
imp 11460 89
= 5569 1116
imp 5631 5472
imp 11463 89
imp 11464 89
imp 6629 11465
imp 11466 89
imp 11467 89
imp 11462 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
imp 11473 89
all 11474
imp 11475 89
imp 11476 89
all 11477
imp 11478 89
imp 11479 89
all 11480
imp 11481 89
imp 11461 11482
imp 11483 89
imp 11457 11484
imp 11485 89
imp 408 2598
imp 5687 11487
imp 3902 11488
imp 8889 11489
imp 11486 11490
all 11491
all 11492
all 11493
= 5814 1162
imp 11495 89
all 11496
imp 11497 89
imp 11498 1107
= 5702 1124
imp 11500 89
all 11501
imp 11502 89
= 5707 3868
imp 6757 10556
imp 11505 89
imp 11506 89
imp 11504 11507
imp 11508 89
imp 11509 89
all 11510
imp 11511 89
imp 11512 89
all 11513
imp 11514 89
imp 11515 89
all 11516
imp 11517 89
imp 11518 89
all 11519
imp 11520 89
imp 11503 11521
imp 11522 89
imp 11499 11523
imp 11524 89
imp 5219 1448
imp 6282 11526
imp 11334 11527
imp 11525 11528
all 11529
all 11530
all 11531
all 11532
spec 11270 381 11271
spec 11533 117 11534
spec 11494 239 11535
spec 11452 17 11536
spec 11409 382 11537
spec 11366 1 11538
mp 11324 11539 2338
mp 11299 11540 2338
mp 1801 11541 2338
mp 10310 11542 10859
mp 4479 11543 2338
refl 10900
law 11545
subst 11298 10900 17 11544 11546
subst 11297 17 10900 11547 11129
subst 11137 17 10897 11294 11548
subst 10909 10912 4612 11134 11549
* 1 3079
* 117 239
* 5 11552
* 1 11553
* 239 380
* 117 11555
* 5 11556
* 1 11557
* 5 4641
* 1 11559
* 5 132
* 1 11561
* 132 239
* 5 11563
* 1 11564
* 132 11555
* 5 11566
* 1 11567
* 132 380
* 5 11569
* 1 11570
+ 11568 11571
+ 11565 11572
+ 11562 11573
+ 11560 11574
+ 11558 11575
+ 11554 11576
+ 11551 11577
= 1 10908
+ 11558 11560
+ 11554 11580
+ 11551 11581
+ 11574 11582
* 17 11555
* 5 11584
* 380 342
* 239 11586
* 17 11587
* 5 11588
+ 11589 4622
+ 11585 11590
+ 4619 11591
* 5 4206
* 17 11569
* 5 11594
* 132 11586
* 17 11596
* 5 11597
* 132 342
* 17 11599
* 5 11600
+ 11598 11601
+ 11595 11602
+ 11593 11603
+ 11592 11604
= 11605 1
+ 11560 11573
+ 11558 11607
+ 11554 11608
+ 11551 11609
+ 11562 11610
+ 11601 11591
+ 11598 11612
+ 11595 11613
+ 11593 11614
+ 4619 11615
= 11616 1
+ 11562 11609
+ 11551 11618
+ 4619 11614
+ 11593 11620
+ 11593 1
= 11621 11622
= 11620 1
+ 11562 11608
+ 11554 11625
+ 4619 11613
+ 11595 11627
+ 11595 1
= 11628 11629
= 11627 1
+ 11562 11607
+ 11558 11632
+ 4619 11612
+ 11598 11634
+ 11598 1
= 11635 11636
+ 11601 1
+ 4619 11638
+ 4619 1
+ 11601 11640
= 11639 11641
+ 4642 8
+ 5 4644
= 11643 11644
all 11645
spec 34 11562 2338
spec 11646 11560 11647
spec 11642 11573 11648
refl 11633
law 11650
subst 11637 11632 11575 11649 11651
+ 4619 11636
+ 11598 11640
= 11653 11654
spec 11646 11558 11647
spec 11655 11607 11656
subst 11631 11633 11576 11652 11657
refl 11626
law 11659
subst 11630 11625 11576 11658 11660
+ 4619 11629
+ 11595 11640
= 11662 11663
spec 11646 11554 11647
spec 11664 11608 11665
subst 11624 11626 11577 11661 11666
refl 11619
law 11668
subst 11623 11618 11577 11667 11669
+ 4619 11622
+ 11593 11640
= 11671 11672
spec 11646 11551 11647
spec 11673 11609 11674
subst 11617 11619 11578 11670 11675
+ 11573 11582
+ 11562 11677
+ 11591 11604
+ 4619 11679
= 11680 11640
= 11679 1
+ 11560 11572
+ 11558 11683
+ 11554 11684
+ 11551 11685
+ 11565 11686
+ 11601 11590
+ 11598 11688
+ 11595 11689
+ 11593 11690
+ 11585 11691
= 11692 1
+ 11565 11685
+ 11551 11694
+ 11585 11690
+ 11593 11696
= 11697 11622
= 11696 1
+ 11565 11684
+ 11554 11700
+ 11585 11689
+ 11595 11702
= 11703 11629
= 11702 1
+ 11565 11683
+ 11558 11706
+ 11585 11688
+ 11598 11708
= 11709 11636
+ 11585 11638
+ 11585 1
+ 11601 11712
= 11711 11713
* 117 11586
* 17 11715
+ 11716 8
+ 11716 1
+ 5 11718
= 11717 11719
all 11720
spec 34 11565 2338
spec 11721 11560 11722
spec 11714 11572 11723
refl 11707
law 11725
subst 11710 11706 11607 11724 11726
+ 11585 11636
+ 11598 11712
= 11728 11729
spec 11721 11558 11722
spec 11730 11683 11731
subst 11705 11707 11608 11727 11732
refl 11701
law 11734
subst 11704 11700 11608 11733 11735
+ 11585 11629
+ 11595 11712
= 11737 11738
spec 11721 11554 11722
spec 11739 11684 11740
subst 11699 11701 11609 11736 11741
refl 11695
law 11743
subst 11698 11694 11609 11742 11744
+ 11585 11622
+ 11593 11712
= 11746 11747
spec 11721 11551 11722
spec 11748 11685 11749
subst 11693 11695 11610 11745 11750
+ 11572 11582
+ 11565 11752
+ 11590 11604
+ 11585 11754
= 11755 11712
= 11754 1
+ 11560 11571
+ 11558 11758
+ 11554 11759
+ 11551 11760
+ 11568 11761
+ 11601 4622
+ 11598 11763
+ 11595 11764
+ 11593 11765
+ 11589 11766
= 11767 1
+ 11568 11760
+ 11551 11769
+ 11589 11765
+ 11593 11771
= 11772 11622
= 11771 1
+ 11568 11759
+ 11554 11775
+ 11589 11764
+ 11595 11777
= 11778 11629
= 11777 1
+ 11568 11758
+ 11558 11781
+ 11589 11763
+ 11598 11783
= 11784 11636
+ 11589 11638
+ 11589 1
+ 11601 11787
= 11786 11788
* 342 303
* 380 11790
* 117 11791
* 17 11792
+ 11793 8
+ 11793 1
+ 5 11795
= 11794 11796
all 11797
spec 34 11568 2338
spec 11798 11560 11799
spec 11789 11571 11800
refl 11782
law 11802
subst 11785 11781 11683 11801 11803
+ 11589 11636
+ 11598 11787
= 11805 11806
spec 11798 11558 11799
spec 11807 11758 11808
subst 11780 11782 11684 11804 11809
refl 11776
law 11811
subst 11779 11775 11684 11810 11812
+ 11589 11629
+ 11595 11787
= 11814 11815
spec 11798 11554 11799
spec 11816 11759 11817
subst 11774 11776 11685 11813 11818
refl 11770
law 11820
subst 11773 11769 11685 11819 11821
+ 11589 11622
+ 11593 11787
= 11823 11824
spec 11798 11551 11799
spec 11825 11760 11826
subst 11768 11770 11686 11822 11827
+ 11571 11582
+ 11568 11829
+ 4622 11604
+ 11589 11831
= 11832 11787
= 11831 1
+ 11571 11581
+ 11551 11835
+ 4622 11603
+ 11593 11837
= 11838 11622
= 11837 1
+ 11571 11580
+ 11554 11841
+ 4622 11602
+ 11595 11843
= 11844 11629
= 11843 1
+ 11571 11560
+ 11558 11847
+ 4622 11601
+ 11598 11849
= 11850 11636
+ 4622 1
+ 1 4622
= 11852 11853
spec 15 11571 2338
spec 11854 11560 11855
refl 11848
law 11857
subst 11851 11847 11758 11856 11858
+ 4622 11636
+ 11598 11852
= 11860 11861
* 117 4629
* 17 11863
+ 11864 8
+ 11864 1
+ 5 11866
= 11865 11867
all 11868
spec 34 11571 2338
spec 11869 11558 11870
spec 11862 11560 11871
subst 11846 11848 11759 11859 11872
refl 11842
law 11874
subst 11845 11841 11759 11873 11875
+ 4622 11629
+ 11595 11852
= 11877 11878
spec 11869 11554 11870
spec 11879 11580 11880
subst 11840 11842 11760 11876 11881
refl 11836
law 11883
subst 11839 11835 11760 11882 11884
+ 4622 11622
+ 11593 11852
= 11886 11887
spec 11869 11551 11870
spec 11888 11581 11889
subst 11834 11836 11761 11885 11890
refl 11830
law 11892
subst 11833 11829 11761 11891 11893
+ 11590 1
+ 11589 11852
= 11895 11896
+ 11793 5
+ 11898 1
= 11899 11794
all 11900
spec 23 11568 2338
spec 11901 11571 11902
spec 11897 11582 11903
subst 11757 11830 11762 11894 11904
subst 11757 11762 11686 11828 11905
refl 11753
law 11907
subst 11756 11752 11686 11906 11908
+ 11591 1
+ 11585 11895
= 11910 11911
+ 11716 5
+ 11913 1
= 11914 11717
all 11915
spec 23 11565 2338
spec 11916 11572 11917
spec 11912 11582 11918
subst 11682 11753 11687 11909 11919
subst 11682 11687 11610 11751 11920
refl 11678
law 11922
subst 11681 11677 11610 11921 11923
+ 11592 1
+ 4619 11910
= 11925 11926
+ 4642 5
+ 11928 1
= 11929 11643
all 11930
spec 23 11562 2338
spec 11931 11573 11932
spec 11927 11582 11933
subst 11606 11678 11611 11924 11934
subst 11606 11611 11578 11676 11935
+ 11574 10901
+ 11592 10907
= 11938 11925
= 10907 1
+ 11551 11560
* 10766 11941
+ 11593 11601
* 10660 11943
= 11944 1
+ 11554 11558
+ 11941 11946
+ 11595 11598
+ 11943 11948
= 11949 1
+ 11560 11946
+ 11551 11951
+ 11601 11948
+ 11593 11953
= 11954 11622
= 11953 1
+ 11560 11558
+ 11554 11957
+ 11601 11598
+ 11595 11959
= 11960 11629
+ 1 11601
= 11638 11962
spec 15 11560 2338
spec 11963 11558 11964
refl 11958
law 11966
subst 11961 11957 11580 11965 11967
+ 11601 11629
+ 11595 11638
= 11969 11970
* 239 303
* 117 11972
* 17 11973
+ 11974 8
+ 11974 1
+ 5 11976
= 11975 11977
all 11978
spec 34 11560 2338
spec 11979 11554 11980
spec 11971 11558 11981
subst 11956 11958 11581 11968 11982
refl 11952
law 11984
subst 11955 11951 11581 11983 11985
+ 11943 1
+ 11593 11638
= 11987 11988
* 17 11552
+ 11990 5
+ 11991 1
+ 11990 8
= 11992 11993
all 11994
spec 23 11551 2338
spec 11995 11560 11996
spec 11989 11946 11997
subst 11950 11952 11582 11986 11998
* 51 11941
* 239 11941
+ 12000 12001
* 51 11943
* 380 11943
+ 12003 12004
= 12005 1
+ 11941 12001
+ 11943 12004
= 12008 11987
= 12004 1
* 239 11551
* 239 11560
+ 12011 12012
* 380 11593
* 380 11601
+ 12014 12015
= 12016 1
+ 11554 12012
+ 11595 12015
= 12019 11629
= 12015 1
* 239 11559
* 1 12022
* 380 11600
* 5 12024
= 12025 59
= 12024 1
* 239 4641
* 5 12028
* 380 11599
* 17 12030
= 12031 70
= 12030 1
* 11552 380
* 11569 1
* 132 4662
= 12035 12036
* 4716 1
* 239 59
= 12038 12039
all 12040
spec 86 117 2338
spec 12041 239 12042
spec 12037 380 12043
* 239 117
* 12045 380
* 380 132
* 12047 342
= 12048 7065
spec 4679 117 4680
refl 12046
law 12051
subst 12049 12045 11552 12050 12052
= 1 12048
* 12047 1
* 380 3437
= 12055 12056
spec 4693 117 4694
spec 12057 380 12058
subst 12054 12046 12028 12059 12052
subst 12033 12046 12034 12053 12060
subst 12033 12034 11556 12044 12061
refl 12029
law 12063
subst 12032 12028 11556 12062 12064
* 4703 4641
spec 4708 4641 4714
* 4716 4641
* 4718 11599
* 1 11599
= 12069 12070
refl 12068
law 12072
subst 12071 4716 4703 4722 12073
= 1 12069
spec 4729 4641 4730
subst 12075 12068 12022 12076 12073
subst 12027 12068 12066 12074 12077
subst 12027 12066 12029 12067 12078
subst 12027 12029 11557 12065 12079
refl 12023
law 12081
subst 12026 12022 11557 12080 12082
* 1 239
* 12084 11559
* 7237 1
* 5 4662
= 12086 12087
spec 86 1 2338
spec 85 239 12089
spec 12088 11559 12090
* 7611 11559
* 7244 11600
* 1 11600
= 12093 12094
spec 4679 1 4680
refl 12092
law 12097
subst 12095 7611 12084 12096 12098
= 1 12093
* 7244 1
* 380 59
= 12101 12102
spec 4693 1 4694
spec 12103 11559 12104
subst 12100 12092 12012 12105 12098
subst 12021 12092 12085 12099 12106
subst 12021 12085 12023 12091 12107
subst 12021 12023 11558 12083 12108
refl 12018
law 12110
subst 12020 12012 11558 12109 12111
+ 1 12015
= 12016 12113
= 12014 1
* 239 3079
* 1 12116
* 380 4206
* 5 12118
= 12119 59
= 12118 1
* 5 12045
* 17 12047
= 12123 70
refl 12122
law 12125
subst 12124 12045 11552 12050 12126
* 4703 117
spec 4708 117 4714
* 4716 117
* 4718 132
= 12131 3513
refl 12130
law 12133
subst 12132 4716 4703 4722 12134
= 1 12131
spec 4729 117 4730
subst 12136 12130 12116 12137 12134
subst 12121 12130 12128 12135 12138
subst 12121 12128 12122 12129 12139
subst 12121 12122 11553 12127 12140
refl 12117
law 12142
subst 12120 12116 11553 12141 12143
* 12084 3079
spec 12088 3079 12090
* 7611 3079
* 7244 4206
* 1 4206
= 12148 12149
refl 12147
law 12151
subst 12150 7611 12084 12096 12152
= 1 12148
spec 12103 3079 12104
subst 12154 12147 12011 12155 12152
subst 12115 12147 12145 12153 12156
subst 12115 12145 12117 12146 12157
subst 12115 12117 11554 12144 12158
refl 12013
law 12160
subst 12114 12011 11554 12159 12161
subst 12017 12018 11946 12112 12162
* 380 11622
+ 12014 4662
= 12164 12165
spec 4869 11551 4870
spec 12166 11560 12167
subst 12010 12013 11946 12163 12168
refl 12007
law 12170
subst 12009 12001 11946 12169 12171
+ 1 12004
= 12005 12173
= 12003 1
* 51 11551
* 51 11560
+ 12176 12177
* 51 11593
* 51 11601
+ 12179 12180
= 12181 1
+ 11551 12177
+ 11593 12180
= 12184 11622
spec 56 11560 2338
refl 12183
law 12187
subst 12185 12177 11560 12186 12188
+ 1 12180
= 12181 12190
spec 56 11551 2338
refl 12178
law 12193
subst 12191 12176 11551 12192 12194
subst 12182 12183 11941 12189 12195
* 51 11622
+ 12179 55
= 12197 12198
* 51 8
+ 243 55
= 12200 12201
all 12202
spec 74 51 2338
spec 12203 11551 12204
spec 12199 11560 12205
subst 12175 12178 11941 12196 12206
refl 12002
law 12208
subst 12174 12000 11941 12207 12209
subst 12006 12007 11947 12172 12210
spec 11085 11941 11086
subst 11945 12002 11947 12211 12212
subst 11945 11947 11582 11999 12213
* 10766 10900
* 10660 10906
= 12216 11083
= 10906 1
* 1 7237
+ 64 12219
* 12220 117
* 4912 132
= 12222 1
* 64 117
* 12219 117
+ 12224 12225
* 2392 132
* 4648 132
+ 12227 12228
= 12229 1
+ 11551 12225
+ 11593 12228
= 12232 11622
= 12228 1
* 7237 117
* 1 12235
* 4647 132
* 5 12237
= 12238 59
= 12237 1
* 5 4674
* 342 132
* 17 12242
= 12243 70
spec 7214 117 7215
refl 12241
law 12246
subst 12244 4674 4641 12245 12247
spec 7241 117 7242
subst 12240 12241 11559 12248 12249
refl 12236
law 12251
subst 12239 12235 11559 12250 12252
* 4648 1
* 5 7239
= 12254 12255
spec 85 7237 12089
spec 12256 117 12257
subst 12234 12236 11560 12253 12258
refl 12231
law 12260
subst 12233 12225 11560 12259 12261
+ 1 12228
= 12229 12263
* 2392 1
* 5 70
= 12265 12266
spec 85 5 12089
spec 12267 117 12268
refl 12226
law 12270
subst 12264 12224 11551 12269 12271
subst 12230 12231 11941 12262 12272
* 4912 1
+ 12265 12254
= 12274 12275
+ 2347 5
* 12277 1
+ 4963 59
= 12278 12279
all 12280
spec 80 64 2338
spec 12281 12219 12282
spec 12276 117 12283
subst 12223 12226 11941 12273 12284
= 10906 3513
= 4613 1
+ 5 7237
* 12288 1
= 4987 1
+ 59 12086
= 4992 1
+ 64 12086
+ 2392 1
= 4996 12294
= 4991 1
* 5 4678
= 5000 1
* 64 380
spec 12267 380 12268
= 5005 7065
= 70 3068
spec 66 5 2338
spec 12302 1 12303
refl 2099
law 12305
subst 12301 59 64 12304 12306
= 1 5005
spec 4712 1 4713
spec 84 380 12309
subst 12308 2099 12297 12310 12306
subst 12298 2099 12299 12307 12311
subst 12298 12299 12219 12300 12312
= 5020 70
spec 7214 1 7215
refl 12087
law 12316
subst 12314 4662 4678 12315 12317
spec 7241 1 7242
subst 12296 12087 12297 12318 12319
subst 12296 12297 12219 12313 12320
refl 12293
law 12322
subst 12295 12086 12219 12321 12323
+ 1 4991
= 4992 12325
refl 12291
law 12327
subst 12326 59 64 12304 12328
subst 12292 12293 12220 12324 12329
* 4986 1
+ 70 7239
= 12331 12332
spec 4259 7237 4260
spec 12333 1 12334
subst 12290 12291 12220 12330 12335
= 4613 64
= 4612 1
* 10660 5
= 5051 1
+ 243 7244
= 5054 1
+ 5 7244
= 5057 25
refl 12343
law 12345
subst 12344 7244 7237 7249 12346
= 5054 7894
refl 12341
law 12349
subst 12348 243 5 3193 12350
subst 12342 12343 12288 12347 12351
spec 11119 5 11120
subst 12340 12341 12288 12352 12353
= 4612 3068
refl 382
law 12356
subst 12355 381 10660 10757 12357
subst 12338 12339 12288 12354 12358
refl 10899
law 12360
subst 12337 382 12288 12359 12361
subst 12287 12289 12220 12336 12362
subst 12286 10899 12220 12363 11546
subst 12218 12221 11941 12285 12364
refl 12215
law 12366
subst 12217 10900 11941 12365 12367
* 1 10906
= 10907 12369
refl 10901
law 12371
subst 12370 301 10766 10814 12372
subst 11940 12215 11942 12368 12373
subst 11940 11942 11582 12214 12374
refl 11937
law 12376
subst 11939 10901 11582 12375 12377
+ 1 10907
= 10908 12379
= 10905 1
+ 11562 11565
* 10660 12382
+ 4619 11585
* 4848 12384
= 12385 1
+ 12382 11572
+ 12384 1
+ 4619 11712
= 12388 12389
spec 11931 11565 11932
spec 12390 11572 12391
* 51 12382
* 380 12382
+ 12393 12394
* 51 12384
* 342 12384
+ 12396 12397
= 12398 1
+ 12382 12394
+ 12384 12397
= 12401 12388
= 12397 1
+ 11571 11568
spec 11854 11568 11855
* 380 11562
* 380 11565
+ 12406 12407
* 342 4619
* 342 11585
+ 12409 12410
= 12411 1
+ 11571 12407
+ 4622 12410
= 12414 11852
= 12410 1
* 380 11564
* 1 12417
* 342 11584
* 5 12419
= 12420 59
= 12419 1
* 380 11563
* 5 12423
* 342 11555
* 17 12425
= 12426 70
= 12425 1
* 380 239
* 132 12429
* 342 380
* 239 12431
= 12432 7611
spec 7214 239 7215
refl 12430
law 12435
subst 12433 12429 11555 12434 12436
* 11569 239
* 4620 1
* 239 4831
= 12439 12440
all 12103
spec 86 132 2338
spec 12442 380 12443
spec 12441 239 12444
* 12047 239
* 4934 380
= 12447 4678
spec 7214 132 7215
refl 12446
law 12450
subst 12448 12047 11569 12449 12451
= 1 12447
* 4934 1
* 342 7611
= 12454 12455
spec 7227 132 7228
spec 12456 239 12457
subst 12453 12446 12423 12458 12451
subst 12428 12446 12438 12452 12459
subst 12428 12438 12430 12445 12460
subst 12428 12430 11566 12437 12461
refl 12424
law 12463
subst 12427 12423 11566 12462 12464
* 7237 11563
spec 7241 11563 7242
* 7244 11563
* 4742 11555
* 1 11555
= 12469 12470
refl 12468
law 12472
subst 12471 7244 7237 7249 12473
= 1 12469
spec 7256 11563 7257
subst 12475 12468 12417 12476 12473
subst 12422 12468 12466 12474 12477
subst 12422 12466 12424 12467 12478
subst 12422 12424 11567 12465 12479
refl 12418
law 12481
subst 12421 12417 11567 12480 12482
* 4678 11564
* 4754 1
* 5 4831
= 12485 12486
spec 85 380 12089
spec 12487 11564 12488
* 4662 11564
* 4689 11584
* 1 11584
= 12491 12492
refl 12490
law 12494
subst 12493 4662 4678 12315 12495
= 1 12491
spec 7227 1 7228
spec 4692 11564 12498
subst 12497 12490 12407 12499 12495
subst 12416 12490 12484 12496 12500
subst 12416 12484 12418 12489 12501
subst 12416 12418 11568 12483 12502
refl 12413
law 12504
subst 12415 12407 11568 12503 12505
+ 1 12410
= 12411 12507
= 12409 1
* 380 11561
* 1 12510
* 342 4618
* 5 12512
= 12513 59
= 12512 1
* 5 12047
= 4935 70
refl 12516
law 12518
subst 12517 12047 11569 12449 12519
* 7237 132
spec 7241 132 7242
* 7244 132
* 4742 239
= 12524 12084
refl 12523
law 12526
subst 12525 7244 7237 7249 12527
= 1 12524
spec 7256 132 7257
subst 12529 12523 12510 12530 12527
subst 12515 12523 12521 12528 12531
subst 12515 12521 12516 12522 12532
subst 12515 12516 11570 12520 12533
refl 12511
law 12535
subst 12514 12510 11570 12534 12536
* 4678 11561
spec 12487 11561 12488
* 4662 11561
* 4689 4618
* 1 4618
= 12541 12542
refl 12540
law 12544
subst 12543 4662 4678 12315 12545
= 1 12541
spec 4692 11561 12498
subst 12547 12540 12406 12548 12545
subst 12509 12540 12538 12546 12549
subst 12509 12538 12511 12539 12550
subst 12509 12511 11571 12537 12551
refl 12408
law 12553
subst 12508 12406 11571 12552 12554
subst 12412 12413 12404 12506 12555
* 342 11640
+ 12409 4831
= 12557 12558
* 303 8
+ 7098 4747
= 12560 12561
all 12562
spec 74 380 2338
spec 12563 11562 12564
spec 12559 11565 12565
subst 12403 12408 12404 12556 12566
subst 12403 12404 11572 12405 12567
refl 12400
law 12569
subst 12402 12394 11572 12568 12570
+ 1 12397
= 12398 12572
= 12396 1
* 51 11562
* 51 11565
+ 12575 12576
* 51 4619
* 51 11585
+ 12578 12579
= 12580 1
+ 11562 12576
+ 4619 12579
= 12583 11640
spec 56 11565 2338
refl 12582
law 12586
subst 12584 12576 11565 12585 12587
+ 1 12579
= 12580 12589
spec 56 11562 2338
refl 12577
law 12592
subst 12590 12575 11562 12591 12593
subst 12581 12582 12382 12588 12594
* 51 11640
+ 12578 55
= 12596 12597
spec 12203 11562 12204
spec 12598 11565 12599
subst 12574 12577 12382 12595 12600
refl 12395
law 12602
subst 12573 12393 12382 12601 12603
subst 12399 12400 12387 12571 12604
spec 11119 12382 11120
subst 12386 12395 12387 12605 12606
subst 12386 12387 11574 12392 12607
* 10660 10897
* 4848 10904
= 12610 11117
= 10904 1
* 1 4703
+ 64 12613
* 12614 132
+ 2392 7014
* 12616 239
= 12617 1
* 64 132
* 12613 132
+ 12619 12620
* 7014 239
+ 4917 12622
= 12623 1
+ 11562 12620
+ 4619 12622
= 12626 11640
= 12622 1
* 4703 132
* 1 12629
* 4705 239
* 5 12631
= 12632 59
= 12631 1
* 239 132
* 5 12635
* 17 12429
= 12637 70
spec 4679 132 4680
refl 12636
law 12640
subst 12638 12635 11563 12639 12641
spec 4708 132 4714
subst 12634 12636 11564 12642 12643
refl 12630
law 12645
subst 12633 12629 11564 12644 12646
* 7014 1
* 5 4706
= 12648 12649
spec 85 4703 12089
spec 12650 132 12651
subst 12628 12630 11565 12647 12652
refl 12625
law 12654
subst 12627 12620 11565 12653 12655
+ 1 12622
= 12623 12657
spec 12267 132 12268
refl 12621
law 12660
subst 12658 12619 11562 12659 12661
subst 12624 12625 12382 12656 12662
* 12616 1
+ 12265 12648
= 12664 12665
spec 12281 12613 12282
spec 12666 132 12667
subst 12618 12621 12382 12663 12668
= 10904 12084
= 10903 1
+ 1 12084
* 5 12672
* 17 12288
= 12674 1
* 5 12084
+ 59 12676
* 17 7237
+ 69 12678
= 12679 1
+ 64 12676
+ 2392 12678
= 12682 12294
= 12678 1
* 64 239
spec 12267 239 12268
= 4603 4678
refl 1544
law 12688
subst 12687 59 64 12304 12689
= 1 4603
spec 84 239 12309
subst 12691 1544 12676 12692 12689
subst 12684 1544 12685 12690 12693
subst 12684 12685 12613 12686 12694
refl 12681
law 12696
subst 12683 12676 12613 12695 12697
+ 1 12678
= 12679 12699
refl 12677
law 12701
subst 12700 59 64 12304 12702
subst 12680 12681 12614 12698 12703
spec 4244 1 4245
spec 72 12084 12705
subst 12675 12677 12614 12704 12706
= 10903 70
= 382 1
* 10766 1
= 12339 1
+ 55 7611
= 12341 1
+ 1 7611
= 12343 8
refl 12714
law 12716
subst 12715 7611 12084 12096 12717
= 12341 7890
refl 12712
law 12720
subst 12719 55 1 3141 12721
subst 12713 12714 12672 12718 12722
spec 11085 1 11086
subst 12711 12712 12672 12723 12724
= 382 64
refl 10255
law 12727
subst 12726 301 10766 10814 12728
subst 12709 12710 12672 12725 12729
refl 10896
law 12731
subst 12708 10255 12672 12730 12732
subst 12671 12673 12614 12707 12733
subst 12670 10896 12614 12734 11293
subst 12612 12615 12382 12669 12735
refl 12609
law 12737
subst 12611 10897 12382 12736 12738
* 1 10904
= 10905 12740
refl 10898
law 12742
subst 12741 381 10660 10757 12743
subst 12381 12609 12383 12739 12744
subst 12381 12383 11574 12608 12745
refl 10902
law 12747
subst 12380 10898 11574 12746 12748
subst 10909 11937 11583 12378 12749
subst 10909 11583 11578 11936 12750
subst 11579 10902 11578 12751 12748
* 5 11555
* 1 12753
+ 12754 12219
+ 12613 12755
+ 64 12756
* 12757 7633
* 17 11586
* 5 12759
+ 12760 4648
+ 7014 12761
+ 2392 12762
* 12763 7669
= 12764 1
+ 11551 11562
+ 12766 11609
+ 11593 4619
+ 12768 11614
= 12769 1
+ 12768 1
= 12771 11672
spec 11995 11562 11996
spec 12772 11609 12773
subst 12770 11619 11578 11670 12774
* 64 7633
* 12756 7633
+ 12776 12777
* 2392 7669
* 12762 7669
+ 12779 12780
= 12781 1
+ 12766 12777
+ 12768 12780
= 12784 12771
= 12780 1
+ 11554 11565
+ 12787 11684
+ 11595 11585
+ 12789 11689
= 12790 1
+ 12789 1
= 12792 11738
* 117 4620
* 17 12794
+ 12795 5
+ 12796 1
+ 12795 8
= 12797 12798
all 12799
spec 23 11554 2338
spec 12800 11565 12801
spec 12793 11684 12802
subst 12791 11701 11609 11736 12803
* 12613 7633
* 12755 7633
+ 12805 12806
* 7014 7669
* 12761 7669
+ 12808 12809
= 12810 1
+ 12787 12806
+ 12789 12809
= 12813 12792
= 12809 1
+ 11558 11568
+ 12816 11758
+ 11598 11589
+ 12818 11763
= 12819 1
+ 12818 1
= 12821 11806
* 239 11790
* 117 12823
* 17 12824
+ 12825 5
+ 12826 1
+ 12825 8
= 12827 12828
all 12829
spec 23 11558 2338
spec 12830 11568 12831
spec 12822 11758 12832
subst 12820 11782 11684 11804 12833
* 12754 7633
* 12219 7633
+ 12835 12836
* 12760 7669
* 4648 7669
+ 12838 12839
= 12840 1
+ 12816 12836
+ 12818 12839
= 12843 12821
= 12839 1
* 12219 132
+ 12225 12846
+ 12228 4918
= 12848 1
+ 11560 12846
+ 11601 4918
= 12851 11638
= 4918 1
* 1 12521
= 4929 59
= 4928 1
subst 12856 12516 11570 12520 12522
refl 12854
law 12858
subst 12855 12521 11570 12857 12859
spec 12256 132 12257
subst 12853 12854 11571 12860 12861
refl 12850
law 12863
subst 12852 12846 11571 12862 12864
+ 1 4918
= 12848 12866
refl 12847
law 12868
subst 12867 12225 11560 12259 12869
subst 12849 12850 11758 12865 12870
* 4648 133
+ 12228 12254
= 12872 12873
* 4651 8
* 4651 5
+ 12876 4952
= 12875 12877
all 12878
spec 74 12219 2338
spec 12879 117 12880
spec 12874 132 12881
subst 12845 12847 11758 12871 12882
refl 12842
law 12884
subst 12844 12836 11758 12883 12885
+ 1 12839
= 12840 12887
= 12838 1
* 12754 117
* 12754 132
+ 12890 12891
* 12760 132
* 12760 239
+ 12893 12894
= 12895 1
+ 11558 12891
+ 11598 12894
= 12898 11636
= 12894 1
* 12753 132
* 1 12901
* 12759 239
* 5 12903
= 12904 59
= 12903 1
* 11555 132
* 5 12907
* 11586 239
* 17 12909
= 12910 70
= 12909 1
* 239 11569
* 380 4620
= 12914 1
* 11563 380
* 11555 1
* 239 4662
= 12917 12918
spec 12442 239 12443
spec 12919 380 12920
* 12635 380
* 12429 342
= 12923 7065
refl 12922
law 12925
subst 12924 12635 11563 12639 12926
= 1 12923
* 12429 1
* 380 7611
= 12929 12930
spec 4693 132 4694
spec 12931 380 12932
subst 12928 12922 12913 12933 12926
subst 12915 12922 12916 12927 12934
subst 12915 12916 11566 12921 12935
* 239 12047
* 380 4934
= 12938 4662
refl 12937
law 12940
subst 12939 12047 11569 12449 12941
* 11586 1
* 380 4831
= 12943 12944
spec 4693 380 4694
spec 12945 132 12946
subst 12912 12937 12913 12942 12947
subst 12912 12913 11566 12936 12948
refl 12908
law 12950
subst 12911 12907 11566 12949 12951
* 12759 1
* 17 12943
= 12953 12954
spec 4712 11555 4713
spec 12955 132 12956
subst 12906 12908 11567 12952 12957
refl 12902
law 12959
subst 12905 12901 11567 12958 12960
* 12760 1
* 5 12953
= 12962 12963
spec 85 12753 12089
spec 12964 132 12965
subst 12900 12902 11568 12961 12966
refl 12897
law 12968
subst 12899 12891 11568 12967 12969
+ 1 12894
= 12895 12971
= 12893 1
* 12753 117
* 1 12974
* 12759 132
* 5 12976
= 12977 59
= 12976 1
* 11555 117
* 5 12980
* 11586 132
* 17 12982
= 12983 70
= 12982 1
* 239 4674
* 380 12242
= 12987 4662
refl 12986
law 12989
subst 12988 4674 4641 12245 12990
spec 12945 117 12946
subst 12985 12986 12028 12991 12992
subst 12985 12028 11556 12062 12993
refl 12981
law 12995
subst 12984 12980 11556 12994 12996
spec 12955 117 12956
subst 12979 12981 11557 12997 12998
refl 12975
law 13000
subst 12978 12974 11557 12999 13001
spec 12964 117 12965
subst 12973 12975 11558 13002 13003
refl 12892
law 13005
subst 12972 12890 11558 13004 13006
subst 12896 12897 12816 12970 13007
* 12760 133
+ 12893 12962
= 13009 13010
* 117 11790
* 17 13012
* 13013 8
* 13013 5
* 13013 1
+ 13015 13016
= 13014 13017
all 13018
spec 74 12754 2338
spec 13019 117 13020
spec 13011 132 13021
subst 12889 12892 12816 13008 13022
refl 12837
law 13024
subst 12888 12835 12816 13023 13025
subst 12841 12842 12817 12886 13026
* 12761 1
+ 12962 12254
= 13028 13029
+ 13013 5
* 13031 1
+ 13016 59
= 13032 13033
all 13034
spec 80 12754 2338
spec 13035 12219 13036
spec 13030 7633 13037
subst 12815 12837 12817 13027 13038
subst 12815 12817 11684 12834 13039
refl 12812
law 13041
subst 12814 12806 11684 13040 13042
+ 1 12809
= 12810 13044
= 12808 1
* 12613 117
+ 13047 12620
* 7014 132
+ 13049 12622
= 13050 1
+ 11554 12620
+ 11595 12622
= 13053 11629
refl 13052
law 13055
subst 13054 12620 11565 12653 13056
= 13050 12657
= 13049 1
* 1 12128
* 4705 132
* 5 13061
= 13062 59
= 13061 1
subst 13064 12122 11553 12127 12129
refl 13060
law 13066
subst 13063 12128 11553 13065 13067
spec 12650 117 12651
subst 13059 13060 11554 13068 13069
refl 13048
law 13071
subst 13058 13047 11554 13070 13072
subst 13051 13052 12787 13057 13073
* 7014 133
+ 13049 12648
= 13075 13076
* 7022 8
* 7022 5
* 7022 1
+ 13079 13080
= 13078 13081
all 13082
spec 74 12613 2338
spec 13083 117 13084
spec 13077 132 13085
subst 13046 13048 12787 13074 13086
refl 12807
law 13088
subst 13045 12805 12787 13087 13089
subst 12811 12812 12788 13043 13090
* 12762 1
+ 12648 13028
= 13092 13093
+ 7022 5
* 13095 1
+ 13080 59
= 13096 13097
all 13098
spec 80 12613 2338
spec 13099 12755 13100
spec 13094 7633 13101
subst 12786 12807 12788 13091 13102
subst 12786 12788 11609 12804 13103
refl 12783
law 13105
subst 12785 12777 11609 13104 13106
+ 1 12780
= 12781 13108
= 12779 1
+ 12224 12619
+ 12227 4917
= 13112 1
+ 11551 12619
+ 11593 4917
= 13115 11622
refl 13114
law 13117
subst 13116 12619 11562 12659 13118
+ 1 4917
= 13112 13120
refl 13111
law 13122
subst 13121 12224 11551 12269 13123
subst 13113 13114 12766 13119 13124
* 2392 133
+ 12227 12265
= 13126 13127
* 2347 8
* 2347 5
+ 13130 4963
= 13129 13131
all 13132
spec 74 64 2338
spec 13133 117 13134
spec 13128 132 13135
subst 13110 13111 12766 13125 13136
refl 12778
law 13138
subst 13109 12776 12766 13137 13139
subst 12782 12783 12767 13107 13140
* 12763 1
+ 12265 13092
= 13142 13143
spec 12281 12756 12282
spec 13144 7633 13145
subst 12765 12778 12767 13141 13146
subst 12765 12767 11578 12775 13147
* 12757 238
* 12763 1691
= 13150 13142
= 2155 6087
spec 15 132 2338
spec 13152 117 13153
refl 13149
law 13155
subst 13151 238 7633 13154 13156
* 1 1691
= 10894 13158
= 10893 1
* 12288 12672
* 4986 12288
= 13162 1
+ 12614 12755
+ 12616 1
+ 7014 1
+ 2392 13166
= 13165 13167
+ 12277 1
+ 2347 8
= 13169 13170
all 13171
spec 23 64 2338
spec 13172 12613 13173
spec 13168 12755 13174
* 7237 12672
+ 12673 13176
* 4647 12288
+ 12674 13178
= 13179 1
+ 12614 13176
+ 12616 13178
= 13182 13165
= 13178 1
+ 12219 12754
+ 4648 1
+ 1 4648
= 13186 13187
spec 15 12219 2338
spec 13188 12754 13189
* 7237 12084
+ 12086 13191
* 4647 7237
+ 4991 13193
= 13194 1
+ 12219 13191
+ 4648 13193
= 13197 13186
= 13193 1
* 5 12470
* 5 11586
* 17 13201
= 13202 1
* 64 11555
spec 12267 11555 12268
* 59 11555
* 69 11586
* 1 11586
= 13207 13208
refl 13206
law 13210
subst 13209 59 64 12304 13211
= 1 13207
spec 84 11555 12309
subst 13213 13206 13200 13214 13211
subst 13203 13206 13204 13212 13215
subst 13203 13204 12754 13205 13216
* 380 12084
* 5 13218
* 342 7237
* 17 13220
= 13221 70
= 13220 1
* 1 12429
* 5 12431
= 13225 59
refl 13224
law 13227
subst 13226 12429 11555 12434 13228
* 4678 239
spec 12487 239 12488
* 4662 239
* 4689 380
= 13233 4678
refl 13232
law 13235
subst 13234 4662 4678 12315 13236
= 1 13233
spec 4692 239 12498
subst 13238 13232 13218 13239 13236
subst 13223 13232 13230 13237 13240
subst 13223 13230 13224 13231 13241
subst 13223 13224 12470 13229 13242
refl 13219
law 13244
subst 13222 13218 12470 13243 13245
spec 7241 12084 7242
subst 13199 13219 13200 13246 13247
subst 13199 13200 12754 13217 13248
refl 13196
law 13250
subst 13198 13191 12754 13249 13251
+ 1 13193
= 13194 13253
refl 13192
law 13255
subst 13254 12086 12219 12321 13256
subst 13195 13196 13185 13252 13257
* 4647 8
+ 4991 7239
= 13259 13260
* 4650 8
* 4650 5
+ 13263 4943
= 13262 13264
all 13265
spec 74 7237 2338
spec 13266 1 13267
spec 13261 12084 13268
subst 13184 13192 13185 13258 13269
subst 13184 13185 12755 13190 13270
refl 13181
law 13272
subst 13183 13176 12755 13271 13273
+ 1 13178
= 13179 13275
refl 13177
law 13277
subst 13276 12673 12614 12707 13278
subst 13180 13181 13164 13274 13279
spec 12333 12672 12334
subst 13163 13177 13164 13280 13281
subst 13163 13164 12757 13175 13282
* 12288 10255
* 4986 382
= 13285 12331
refl 13284
law 13287
subst 13286 10255 12672 12730 13288
* 1 382
= 10893 13290
refl 10256
law 13292
subst 13291 382 12288 12359 13293
subst 13160 13284 13161 13289 13294
subst 13160 13161 12757 13283 13295
refl 10257
law 13297
subst 13159 10256 12757 13296 13298
subst 10895 13149 12758 13157 13299
subst 10895 12758 11578 13148 13300
subst 10895 11578 10902 12752 13301
subst 10895 10902 4612 11550 13302
mp 10258 10892 13303
mp 10254 2338 13304
intro 13305
gen 13306
mp 4481 4482 13307
intro 13308
dne 13309
mp 10222 2338 13310
intro 13311
gen 13312
mp 4481 4482 13313
intro 13314
dne 13315
mp 10189 2338 13316
intro 13317
gen 13318
mp 4481 4482 13319
intro 13320
dne 13321
intro 13322
intro 13323
intro 13324
gen 13325
gen 13326
gen 13327
gen 13328
gen 13329
mp 1729 10164 13330
intro 13331
mp 1216 2338 2338
intro 13333
intro 13334
mp 1218 2338 13335
intro 13336
dne 13337
spec 1111 117 2338
mp 1039 13339 2338
intro 13340
mp 1113 13338 13341
= 9790 117
= 9791 132
* 3510 342
= 13345 239
* 12635 303
= 13347 380
* 12429 332
= 13349 1
= 1 342
= 5257 1127
imp 13352 89
all 13353
imp 13354 89
+ 1132 332
= 17 13356
imp 13357 89
all 13358
imp 13359 89
imp 13360 89
imp 13355 13361
imp 13362 89
imp 13363 89
imp 1123 13364
imp 13365 89
imp 13366 89
imp 257 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 13372 89
all 13373
imp 13374 89
= 5399 3877
imp 13376 89
all 13377
imp 13378 89
+ 3882 258
= 17 13380
imp 13381 89
all 13382
imp 13383 89
imp 13384 89
imp 13379 13385
imp 13386 89
imp 13387 89
imp 3875 13388
imp 13389 89
imp 13390 89
imp 257 13391
imp 13392 89
imp 13393 89
all 13394
imp 13395 89
imp 13396 89
all 13397
imp 13398 89
= 379 3877
imp 13400 89
all 13401
imp 13402 89
+ 3882 117
= 17 13404
imp 13405 89
all 13406
imp 13407 89
imp 13408 89
imp 13403 13409
imp 13410 89
imp 13411 89
imp 3875 13412
imp 13413 89
imp 13414 89
imp 257 13415
imp 13416 89
imp 13417 89
all 13418
imp 13419 89
imp 13420 89
all 13421
imp 13422 89
= 342 1
imp 13423 13424
imp 13399 13425
= 379 6257
imp 13427 89
all 13428
imp 13429 89
+ 6262 117
= 17 13431
imp 13432 89
all 13433
imp 13434 89
imp 13435 89
imp 13430 13436
imp 13437 89
imp 13438 89
imp 6255 13439
imp 13440 89
imp 13441 89
imp 257 13442
imp 13443 89
imp 13444 89
all 13445
imp 13446 89
imp 13447 89
all 13448
imp 13449 89
imp 13450 109
imp 6400 13451
all 13452
spec 1446 258 2338
spec 13453 380 13454
spec 13426 17 13455
mp 13375 13456 2338
mp 1152 13457 2338
refl 380
law 13459
subst 13351 380 17 13458 13460
* 12084 332
= 13462 117
= 1 380
= 3857 1164
imp 13465 89
all 13466
imp 13467 89
+ 1169 303
= 17 13469
imp 13470 89
all 13471
imp 13472 89
imp 13473 89
imp 13468 13474
imp 13475 89
imp 13476 89
imp 1160 13477
imp 13478 89
imp 13479 89
imp 257 13480
imp 13481 89
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
all 13486
imp 13487 89
= 379 1127
imp 13489 89
all 13490
imp 13491 89
+ 1132 117
= 17 13493
imp 13494 89
all 13495
imp 13496 89
imp 13497 89
imp 13492 13498
imp 13499 89
imp 13500 89
imp 1123 13501
imp 13502 89
imp 13503 89
imp 257 13504
imp 13505 89
imp 13506 89
all 13507
imp 13508 89
imp 13509 89
all 13510
imp 13511 89
= 380 1
imp 13512 13513
imp 13375 13514
imp 13423 109
imp 6306 13516
all 13517
spec 1446 332 2338
spec 13518 239 13519
spec 13515 5 13520
mp 13488 13521 2338
mp 1189 13522 2338
refl 239
law 13524
subst 13464 239 5 13523 13525
* 70 332
= 13527 117
= 1102 1518
imp 13529 89
all 13530
imp 13531 89
+ 1523 342
= 17 13533
imp 13534 89
all 13535
imp 13536 89
imp 13537 89
imp 13532 13538
imp 13539 89
imp 13540 89
imp 1515 13541
imp 13542 89
imp 13543 89
imp 257 13544
imp 13545 89
imp 13546 89
all 13547
imp 13548 89
imp 13549 89
all 13550
imp 13551 89
= 3857 1483
imp 13553 89
all 13554
imp 13555 89
+ 1488 303
= 17 13557
imp 13558 89
all 13559
imp 13560 89
imp 13561 89
imp 13556 13562
imp 13563 89
imp 13564 89
imp 1480 13565
imp 13566 89
imp 13567 89
imp 257 13568
imp 13569 89
imp 13570 89
all 13571
imp 13572 89
imp 13573 89
all 13574
imp 13575 89
= 239 1
imp 6199 13577
imp 13576 13578
imp 6143 109
imp 1189 13580
all 13581
spec 1446 342 2338
spec 13582 132 13583
spec 13579 1 13584
mp 13552 13585 2338
imp 739 297
all 13587
all 13588
s 2088
= 341 13590
imp 13591 89
all 13592
imp 13593 89
* 1 13590
+ 13595 132
= 17 13596
imp 13597 89
all 13598
imp 13599 89
imp 13600 89
imp 13594 13601
imp 13602 89
imp 13603 89
imp 13589 13604
imp 13605 89
imp 13606 89
imp 257 13607
imp 13608 89
imp 13609 89
all 13610
imp 13611 89
imp 13612 89
all 13613
imp 13614 89
+ 332 342
= 1114 13616
= 3447 4878
= 132 303
imp 13618 13619
= 6087 13
= 239 5
imp 13621 13622
all 13623
spec 46 117 2338
spec 13624 342 13625
spec 13620 332 13626
+ 258 132
= 13628 1
+ 258 303
= 1 13630
refl 13616
law 13632
subst 13631 13616 258 2338 13633
subst 13629 258 13616 13634 2338
mp 13617 13627 13635
subst 13615 117 342 13636 2338
mp 4533 13586 13637
subst 3377 132 1 13638 3404
subst 13528 1 132 13639 2338
subst 13463 5 239 13526 13640
subst 13350 17 380 13461 13641
intro 13642
mp 1191 2338 2338
intro 13644
intro 13645
mp 1193 2338 13646
intro 13647
dne 13648
mp 1191 13643 13649
intro 13650
mp 408 2338 2338
intro 13652
intro 13653
mp 1193 2338 13654
intro 13655
dne 13656
mp 408 13651 13657
intro 13658
mp 1194 2338 2338
intro 13660
intro 13661
mp 1196 2338 13662
intro 13663
dne 13664
mp 1194 13659 13665
intro 13666
mp 1189 2338 2338
intro 13668
intro 13669
mp 1196 2338 13670
intro 13671
dne 13672
mp 1189 13667 13673
intro 13674
mp 1197 2338 2338
intro 13676
intro 13677
mp 1199 2338 13678
intro 13679
dne 13680
mp 1197 13675 13681
intro 13682
mp 1152 2338 2338
intro 13684
intro 13685
mp 1199 2338 13686
intro 13687
dne 13688
mp 1152 13683 13689
intro 13690
mp 1200 2338 2338
intro 13692
intro 13693
mp 1202 2338 13694
intro 13695
dne 13696
mp 1200 13691 13697
intro 13698
mp 1115 2338 2338
intro 13700
intro 13701
mp 1202 2338 13702
intro 13703
dne 13704
mp 1115 13699 13705
intro 13706
mp 1203 13707 2338
mp 13348 2338 13708
intro 13709
gen 13710
mp 1205 2338 13711
intro 13712
dne 13713
mp 13346 2338 13714
intro 13715
gen 13716
mp 1208 2338 13717
intro 13718
dne 13719
mp 13344 2338 13720
intro 13721
gen 13722
mp 1211 2338 13723
intro 13724
dne 13725
mp 13343 2338 13726
intro 13727
gen 13728
mp 1214 13342 13729
intro 13730
dne 13731
intro 13732
intro 13733
intro 13734
intro 13735
intro 13736
gen 13737
gen 13738
gen 13739
gen 13740
gen 13741
gen 13742
gen 13743
mp 1459 13332 13744
intro 13745
= 341 10073
imp 13747 89
all 13748
imp 13749 89
+ 10078 132
= 17 13751
imp 13752 89
all 13753
imp 13754 89
imp 13755 89
imp 13750 13756
imp 13757 89
imp 13758 89
imp 10071 13759
imp 13760 89
imp 13761 89
imp 257 13762
imp 13763 89
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
all 13768
imp 13769 89
imp 10098 109
imp 13770 13771
all 13772
all 13773
imp 1446 13774
all 13775
imp 1346 109
imp 1287 13777
all 13778
all 13779
ind 1446
spec 1348 5 2338
mp 1287 13782 2338
subst 9180 51 1 10059 13783
intro 13784
intro 13785
gen 13786
gen 13787
mp 13780 13781 13788
= 17 532
imp 13790 89
imp 408 13791
imp 13792 89
imp 13793 89
all 13794
= 174 304
imp 13796 89
all 13797
imp 13798 89
imp 13799 297
all 13800
all 13801
* 3691 5
s 13803
= 379 13804
imp 13805 89
all 13806
imp 13807 89
* 1 13804
+ 13809 117
= 17 13810
imp 13811 89
all 13812
imp 13813 89
imp 13814 89
imp 13808 13815
imp 13816 89
imp 13817 89
imp 13802 13818
imp 13819 89
imp 13820 89
imp 257 13821
imp 13822 89
imp 13823 89
all 13824
imp 13825 89
imp 13826 89
all 13827
imp 13828 89
= 5 794
imp 13830 89
imp 4562 13831
imp 13832 89
imp 13833 89
all 13834
imp 13835 89
imp 13829 13836
spec 1417 17 2338
spec 13837 5 13838
mp 13770 13839 2338
= 17 794
imp 13841 89
imp 4562 13842
imp 13843 89
imp 13844 89
all 13845
= 341 13804
imp 13847 89
all 13848
imp 13849 89
+ 13809 132
= 17 13851
imp 13852 89
all 13853
imp 13854 89
imp 13855 89
imp 13850 13856
imp 13857 89
imp 13858 89
imp 13802 13859
imp 13860 89
imp 13861 89
imp 257 13862
imp 13863 89
imp 13864 89
all 13865
imp 13866 89
imp 13867 89
all 13868
imp 13869 89
= 174 1048
imp 13871 89
all 13872
imp 13873 89
imp 13874 297
all 13875
all 13876
* 3780 5
s 13878
= 379 13879
imp 13880 89
all 13881
imp 13882 89
* 1 13879
+ 13884 117
= 17 13885
imp 13886 89
all 13887
imp 13888 89
imp 13889 89
imp 13883 13890
imp 13891 89
imp 13892 89
imp 13877 13893
imp 13894 89
imp 13895 89
imp 257 13896
imp 13897 89
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
all 13902
imp 13903 89
= 5 10255
imp 13905 89
imp 4479 13906
imp 13907 89
imp 13908 89
all 13909
imp 13910 89
imp 13904 13911
spec 1417 117 2338
spec 13912 5 13913
mp 13870 13914 2338
= 10911 1
mp 13841 2338 2338
intro 13917
intro 13918
mp 13843 2338 13919
intro 13920
dne 13921
subst 4303 17 794 13922 4371
= 10911 10255
imp 4479 9180
imp 331 13925
imp 5549 109
imp 1825 13927
all 13928
spec 13929 5 2338
spec 13926 1 13930
= 117 791
imp 13932 89
imp 370 13933
mp 370 2338 2338
intro 13935
intro 13936
mp 13934 2338 13937
intro 13938
dne 13939
mp 370 13931 13940
mp 4562 2338 2338
intro 13942
intro 13943
mp 13843 2338 13944
intro 13945
dne 13946
mp 4562 13941 13947
refl 791
law 13949
subst 13924 5 1 13948 13950
subst 13916 794 17 13923 13951
mp 13932 2338 2338
intro 13953
intro 13954
mp 13934 2338 13955
intro 13956
dne 13957
subst 7741 791 17 13952 13958
mp 8816 2338 13959
intro 13960
gen 13961
mp 13846 13915 13962
intro 13963
dne 13964
mp 37 2338 13965
intro 13966
gen 13967
mp 13795 13840 13968
intro 13969
dne 13970
intro 13971
intro 13972
gen 13973
gen 13974
intro 13975
gen 13976
mp 13776 13789 13977
mp 1447 13746 13978
intro 13979
imp 13795 89
= 117 794
imp 13982 89
imp 4562 13983
imp 13984 89
imp 13985 89
all 13986
imp 13987 89
s 10911
= 7 13989
imp 13990 89
all 13991
imp 13992 89
* 1 13989
+ 13994 5
= 117 13995
imp 13996 89
all 13997
imp 13998 89
imp 13999 89
imp 13993 14000
imp 14001 89
imp 14002 89
all 14003
= 239 270
imp 14005 89
all 14006
imp 14007 89
imp 14008 89
imp 268 14009
imp 14010 89
imp 14011 89
all 14012
imp 14013 89
all 14014
spec 564 5 2338
spec 14015 1 14016
spec 562 117 14017
= 132 10255
imp 14019 89
imp 4479 14020
imp 14021 89
imp 14022 89
all 14023
imp 14024 89
spec 14023 1 2338
= 132 250
imp 14027 89
all 14028
imp 14029 89
imp 14030 89
imp 248 14031
imp 14032 89
= 380 270
imp 14034 89
all 14035
imp 14036 89
imp 14037 89
imp 268 14038
imp 14039 89
= 380 289
imp 14041 89
all 14042
imp 14043 89
imp 14044 89
imp 287 14045
imp 14046 89
imp 14040 14047
imp 374 14048
all 14049
all 14050
= 174 383
imp 14052 89
all 14053
imp 14054 89
+ 388 17
= 132 14056
imp 14057 89
all 14058
imp 14059 89
imp 14060 89
imp 14055 14061
imp 14062 89
imp 14063 89
imp 14051 14064
imp 14065 89
imp 14066 89
imp 14033 14067
imp 14068 89
imp 14069 89
all 14070
imp 14071 89
spec 4560 17 2338
s 3013
= 242 14074
imp 14075 89
all 14076
imp 14077 89
* 1 14074
+ 14079 51
= 117 14080
imp 14081 89
all 14082
imp 14083 89
imp 14084 89
imp 14078 14085
imp 14086 89
* 281 132
s 14088
= 280 14089
imp 14090 89
all 14091
imp 14092 89
* 1 14089
+ 14094 278
= 239 14095
imp 14096 89
all 14097
imp 14098 89
imp 14099 89
imp 14093 14100
imp 14101 89
imp 967 14102
imp 1377 14103
all 14104
all 14105
imp 14106 14003
imp 14107 89
imp 14108 89
imp 14087 14109
imp 14110 89
spec 14070 5 2338
mp 14087 2338 2338
= 7 612
imp 14114 89
all 14115
imp 14116 89
* 1 612
+ 14118 5
= 380 14119
imp 14120 89
all 14121
imp 14122 89
imp 14123 89
imp 14117 14124
imp 14125 89
+ 13590 1
* 7973 239
s 14128
= 14127 14129
imp 14130 89
all 14131
imp 14132 89
* 1 14129
+ 14134 2088
= 380 14135
imp 14136 89
all 14137
imp 14138 89
imp 14139 89
imp 14133 14140
imp 14141 89
imp 14126 14142
imp 3934 14143
* 281 380
s 14145
= 280 14146
imp 14147 89
all 14148
imp 14149 89
* 1 14146
+ 14151 278
= 342 14152
imp 14153 89
all 14154
imp 14155 89
imp 14156 89
imp 14150 14157
imp 14158 89
imp 754 14159
imp 13874 14160
all 14161
spec 14162 5 2338
spec 14144 1 14163
= 7359 343
imp 14165 89
all 14166
imp 14167 89
= 4877 5
imp 14169 89
all 14170
imp 14171 89
= 379 5
imp 14173 89
all 14174
imp 14175 89
imp 14172 14176
imp 4136 14177
imp 113 8825
imp 8207 14179
all 14180
spec 130 6 2338
spec 14181 380 14182
spec 14178 381 14183
mp 1377 14184 2338
spec 107 380 2338
mp 14168 14185 14186
mp 10068 14164 14187
mp 967 14188 2338
intro 14189
intro 14190
gen 14191
gen 14192
mp 14106 2338 14193
mp 14002 14194 2338
intro 14195
mp 14108 14113 14196
intro 14197
mp 14111 14112 14198
intro 14199
mp 14072 14073 14200
intro 14201
mp 4562 2338 14202
+ 1382 1
* 1648 17
s 14205
= 14204 14206
imp 14207 89
all 14208
imp 14209 89
* 1 14206
+ 14211 1381
= 117 14212
imp 14213 89
all 14214
imp 14215 89
imp 14216 89
imp 14210 14217
imp 14218 89
= 341 14206
imp 14220 89
all 14221
imp 14222 89
+ 14211 132
= 117 14224
imp 14225 89
all 14226
imp 14227 89
imp 14228 89
imp 14223 14229
imp 14230 89
* 3691 117
s 14232
= 302 14233
imp 14234 89
all 14235
imp 14236 89
* 1 14233
+ 14238 239
= 132 14239
imp 14240 89
all 14241
imp 14242 89
imp 14243 89
imp 14237 14244
imp 14245 89
= 7 14233
imp 14247 89
all 14248
imp 14249 89
+ 14238 5
= 132 14251
imp 14252 89
all 14253
imp 14254 89
imp 14255 89
imp 14250 14256
imp 14257 89
imp 14258 7741
imp 14246 14259
* 3780 132
s 14261
= 174 14262
imp 14263 89
all 14264
imp 14265 89
* 1 14262
+ 14267 17
= 239 14268
imp 14269 89
all 14270
imp 14271 89
imp 14272 89
imp 14266 14273
imp 14274 89
= 7 14262
imp 14276 89
all 14277
imp 14278 89
+ 14267 5
= 239 14280
imp 14281 89
all 14282
imp 14283 89
imp 14284 89
imp 14279 14285
imp 14286 89
imp 14287 109
imp 14275 14288
all 14289
= 174 612
imp 14291 89
all 14292
imp 14293 89
+ 14118 17
= 380 14295
imp 14296 89
all 14297
imp 14298 89
imp 14299 89
imp 14294 14300
imp 14301 89
imp 14126 109
imp 14302 14303
all 14304
all 14305
= 342 690
imp 14307 89
all 14308
imp 14309 89
imp 14310 89
imp 688 14311
imp 14312 89
= 342 840
imp 14314 89
all 14315
imp 14316 89
imp 14317 89
imp 839 14318
imp 14319 89
imp 14320 109
imp 14313 14321
all 14322
all 14323
all 14324
spec 853 17 2338
spec 14325 5 14326
spec 14306 340 14327
spec 14290 117 14328
spec 14260 794 14329
mp 14231 14330 2338
= 302 301
imp 14332 89
all 14333
imp 14334 89
= 2779 381
imp 14336 89
all 14337
imp 14338 89
s 10914
= 7 14340
imp 14341 89
all 14342
imp 14343 89
* 1 14340
+ 14345 5
= 132 14346
imp 14347 89
all 14348
imp 14349 89
imp 14350 89
imp 14344 14351
imp 14352 89
+ 383 1
= 14354 14233
imp 14355 89
all 14356
imp 14357 89
+ 14238 382
= 132 14359
imp 14360 89
all 14361
imp 14362 89
imp 14363 89
imp 14358 14364
imp 14365 89
imp 14353 14366
imp 14339 14367
imp 10068 14103
all 14369
spec 14370 132 2338
spec 14368 1 14371
spec 97 340 2338
mp 14335 14372 14373
mp 14002 14374 2338
mp 14219 14331 14375
mp 13982 14203 14376
intro 14377
mp 13985 14026 14378
intro 14379
mp 14025 2338 14380
intro 14381
gen 14382
mp 14004 14018 14383
intro 14384
dne 14385
intro 14386
mp 1361 2338 2338
intro 14388
intro 14389
mp 1363 2338 14390
intro 14391
dne 14392
mp 1361 14387 14393
intro 14394
mp 999 2338 2338
intro 14396
intro 14397
mp 1363 2338 14398
intro 14399
dne 14400
mp 999 14395 14401
intro 14402
mp 1364 2338 2338
intro 14404
intro 14405
mp 1366 2338 14406
intro 14407
dne 14408
mp 1364 14403 14409
intro 14410
mp 257 2338 2338
intro 14412
intro 14413
mp 1366 2338 14414
intro 14415
dne 14416
mp 257 14411 14417
intro 14418
mp 1367 14419 2338
mp 13988 2338 14420
intro 14421
gen 14422
mp 1369 2338 14423
intro 14424
dne 14425
mp 13981 2338 14426
intro 14427
gen 14428
mp 1372 2338 14429
intro 14430
dne 14431
intro 14432
gen 14433
gen 14434
mp 1418 13980 14435
intro 14436
= 5 51
= 17 51
= 341 14074
imp 14440 89
all 14441
imp 14442 89
+ 14079 132
= 117 14444
imp 14445 89
all 14446
imp 14447 89
imp 14448 89
imp 14443 14449
imp 14450 89
= 7 14074
imp 14452 89
all 14453
imp 14454 89
+ 14079 5
= 117 14456
imp 14457 89
all 14458
imp 14459 89
imp 14460 89
imp 14455 14461
imp 14462 89
imp 14463 8820
imp 14451 14464
s 3015
= 174 14466
imp 14467 89
all 14468
imp 14469 89
* 1 14466
+ 14471 17
= 132 14472
imp 14473 89
all 14474
imp 14475 89
imp 14476 89
imp 14470 14477
imp 14478 89
= 7 14466
imp 14480 89
all 14481
imp 14482 89
+ 14471 5
= 132 14484
imp 14485 89
all 14486
imp 14487 89
imp 14488 89
imp 14483 14489
imp 14490 89
imp 14491 109
imp 14479 14492
all 14493
= 380 690
imp 14495 89
all 14496
imp 14497 89
imp 14498 89
imp 688 14499
imp 14500 89
= 380 840
imp 14502 89
all 14503
imp 14504 89
imp 14505 89
imp 839 14506
imp 14507 89
imp 14508 109
imp 14501 14509
all 14510
all 14511
all 14512
spec 853 5 2338
spec 14513 1 14514
spec 851 0 14515
spec 14494 17 14516
spec 14465 51 14517
mp 1334 14518 2338
mp 257 14519 2338
intro 14520
mp 1334 2338 2338
intro 14522
intro 14523
mp 1336 2338 14524
intro 14525
dne 14526
mp 1334 14521 14527
intro 14528
mp 448 2338 2338
intro 14530
intro 14531
mp 1336 2338 14532
intro 14533
dne 14534
mp 448 14529 14535
intro 14536
mp 1337 2338 2338
intro 14538
intro 14539
mp 1339 2338 14540
intro 14541
dne 14542
mp 1337 14537 14543
intro 14544
mp 1339 2338 14414
intro 14546
dne 14547
mp 257 14545 14548
intro 14549
mp 1340 14550 2338
mp 14439 2338 14551
intro 14552
gen 14553
mp 1342 2338 14554
intro 14555
dne 14556
mp 14438 2338 14557
intro 14558
gen 14559
mp 1345 2338 14560
intro 14561
dne 14562
intro 14563
gen 14564
mp 1349 14437 14565
intro 14566
imp 209 89
spec 785 1 2338
spec 784 5 14569
mp 14568 14570 2338
mp 191 2338 14571
intro 14572
dne 14573
intro 14574
gen 14575
gen 14576
mp 1322 14567 14577
intro 14578
imp 445 1236
= 2 17
imp 14581 89
all 14582
imp 14583 89
= 1238 239
imp 331 1296
imp 14586 89
imp 14587 89
imp 14585 14588
imp 14589 89
imp 14590 89
all 14591
imp 14592 89
imp 14593 89
all 14594
imp 14595 89
imp 14596 89
all 14597
imp 14598 89
imp 14599 89
all 14600
imp 14601 89
imp 14584 14602
imp 14603 89
imp 14580 14604
imp 14605 89
* 55 51
= 14607 1
= 7641 5
+ 0 17
= 14610 17
= 14607 5
= 379 0
imp 14613 89
all 14614
imp 14615 89
imp 14616 1236
= 2 117
imp 14618 89
all 14619
imp 14620 89
= 1238 380
imp 1075 1296
imp 14623 89
imp 14624 89
imp 14622 14625
imp 14626 89
imp 14627 89
all 14628
imp 14629 89
imp 14630 89
all 14631
imp 14632 89
imp 14633 89
all 14634
imp 14635 89
imp 14636 89
all 14637
imp 14638 89
imp 14621 14639
imp 14640 89
imp 14617 14641
imp 14642 89
imp 14612 14643
imp 1407 14644
imp 460 14645
imp 1442 14646
imp 14611 14647
= 1238 117
= 341 0
imp 14650 89
all 14651
imp 14652 89
imp 14653 1236
= 2 132
imp 14655 89
all 14656
imp 14657 89
= 1238 342
imp 1801 1296
imp 14660 89
imp 14661 89
imp 14659 14662
imp 14663 89
imp 14664 89
all 14665
imp 14666 89
imp 14667 89
all 14668
imp 14669 89
imp 14670 89
all 14671
imp 14672 89
imp 14673 89
all 14674
imp 14675 89
imp 14658 14676
imp 14677 89
imp 14654 14678
imp 14679 89
imp 1289 14680
imp 408 14681
imp 1287 14682
imp 9531 14683
imp 14649 14684
all 14685
= 7635 132
= 302 0
imp 14688 89
all 14689
imp 14690 89
imp 14691 1236
= 2 239
imp 14693 89
all 14694
imp 14695 89
= 1238 303
imp 1508 1296
imp 14698 89
imp 14699 89
imp 14697 14700
imp 14701 89
imp 14702 89
all 14703
imp 14704 89
imp 14705 89
all 14706
imp 14707 89
imp 14708 89
all 14709
imp 14710 89
imp 14711 89
all 14712
imp 14713 89
imp 14696 14714
imp 14715 89
imp 14692 14716
imp 14717 89
imp 1289 14718
imp 4562 14719
imp 1287 14720
imp 1263 14721
imp 14687 14722
all 14723
all 14724
= 2779 0
imp 14726 89
all 14727
imp 14728 89
imp 14729 1236
= 2 380
imp 14731 89
all 14732
imp 14733 89
= 1238 332
imp 3669 1296
imp 14736 89
imp 14737 89
imp 14735 14738
imp 14739 89
imp 14740 89
all 14741
imp 14742 89
imp 14743 89
all 14744
imp 14745 89
imp 14746 89
all 14747
imp 14748 89
imp 14749 89
all 14750
imp 14751 89
imp 14734 14752
imp 14753 89
imp 14730 14754
imp 14755 89
imp 1289 14756
imp 408 14757
imp 1287 14758
imp 331 14759
imp 14585 14760
all 14761
all 14762
all 14763
= 1102 0
imp 14765 89
all 14766
imp 14767 89
imp 14768 1107
= 2 342
imp 14770 89
all 14771
imp 14772 89
= 1238 258
imp 1287 1195
imp 14775 89
imp 14776 89
imp 1152 14777
imp 14778 89
imp 14779 89
imp 14774 14780
imp 14781 89
imp 14782 89
all 14783
imp 14784 89
imp 14785 89
all 14786
imp 14787 89
imp 14788 89
all 14789
imp 14790 89
imp 14791 89
all 14792
imp 14793 89
imp 14773 14794
imp 14795 89
imp 14769 14796
imp 14797 89
imp 1101 14798
imp 408 14799
imp 1287 14800
imp 1075 14801
imp 14622 14802
all 14803
all 14804
all 14805
all 14806
spec 9737 0 9738
spec 14807 51 14808
spec 14764 5 14809
spec 14725 1 14810
spec 14686 51 14811
spec 14648 1 14812
spec 3 5 2338
mp 14609 14813 14814
mp 992 14815 2338
mp 460 14816 2338
mp 992 14817 2338
* 243 51
= 14819 1
= 14819 52
refl 14607
law 14822
subst 14821 55 1 3141 14823
subst 14820 52 1 3083 14824
mp 14608 14818 14825
mp 14606 2338 14826
intro 14827
gen 14828
mp 1035 9462 14829
intro 14830
dne 14831
gen 14832
mp 1318 14579 14833
intro 14834
spec 186 380 2338
= 7359 5
imp 14837 89
all 14838
imp 14839 89
= 3857 5
imp 14841 89
all 14842
imp 14843 89
imp 14840 14844
imp 8847 14845
= 5257 17
imp 14847 89
all 14848
imp 14849 89
= 5257 5
imp 14851 89
all 14852
imp 14853 89
imp 113 14854
imp 14850 14855
all 14856
spec 130 381 2338
spec 14857 239 14858
spec 14846 380 14859
mp 1106 14860 2338
mp 1113 14861 13341
mp 9661 14836 14862
intro 14863
dne 14864
intro 14865
mp 1108 2338 14866
+ 303 380
= 14868 332
imp 5549 2599
imp 14870 89
imp 14871 89
imp 2596 14872
imp 14873 89
imp 14874 89
imp 3669 14875
imp 14876 89
imp 14877 89
imp 14869 14878
imp 14879 89
imp 14880 89
all 14881
imp 14882 89
imp 14883 89
all 14884
imp 14885 89
imp 14886 89
all 14887
imp 14888 89
spec 1213 117 2338
+ 342 239
= 14891 303
= 1102 1483
imp 14893 89
all 14894
imp 14895 89
+ 1488 342
= 17 14897
imp 14898 89
all 14899
imp 14900 89
imp 14901 89
imp 14896 14902
imp 14903 89
imp 14904 89
imp 1480 14905
imp 14906 89
imp 14907 89
imp 257 14908
imp 14909 89
imp 14910 89
all 14911
imp 14912 89
imp 14913 89
all 14914
imp 14915 89
imp 11174 89
imp 4479 14917
imp 14918 89
imp 14919 89
imp 1543 14920
imp 14921 89
imp 14922 89
imp 14916 14923
imp 14924 89
imp 14925 89
imp 14892 14926
imp 14927 89
imp 14928 89
all 14929
imp 14930 89
imp 14931 89
all 14932
imp 14933 89
spec 14887 17 2338
= 8540 342
= 2779 1518
imp 14937 89
all 14938
imp 14939 89
+ 1523 380
= 17 14941
imp 14942 89
all 14943
imp 14944 89
imp 14945 89
imp 14940 14946
imp 14947 89
imp 14948 89
imp 1515 14949
imp 14950 89
imp 14951 89
imp 257 14952
imp 14953 89
imp 14954 89
all 14955
imp 14956 89
imp 14957 89
all 14958
imp 14959 89
imp 11166 89
imp 4562 14961
imp 14962 89
imp 14963 89
imp 1075 14964
imp 14965 89
imp 14966 89
imp 14960 14967
imp 14968 89
imp 14969 89
imp 14936 14970
imp 14971 89
imp 14972 89
all 14973
imp 14974 89
spec 14932 5 2338
spec 14973 1 2338
mp 1039 2338 2338
mp 1075 2338 2338
mp 1099 2338 2338
mp 1101 13652 2338
intro 14981
mp 1622 14980 14982
intro 14983
mp 1739 14979 14984
intro 14985
mp 1742 14978 14986
intro 14987
mp 1745 14977 14988
intro 14989
mp 14975 14976 14990
intro 14991
mp 14934 14935 14992
intro 14993
mp 14889 14890 14994
intro 14995
intro 14996
mp 1216 14867 14997
intro 14998
intro 14999
intro 15000
intro 15001
intro 15002
intro 15003
gen 15004
gen 15005
gen 15006
gen 15007
gen 15008
gen 15009
gen 15010
mp 1231 14835 15011
intro 15012
imp 1373 89
all 15014
imp 15015 89
imp 1036 15016
all 15017
imp 1346 89
all 15019
imp 15020 89
ind 1036
spec 15019 51 2338
mp 460 15023 2338
intro 15024
mp 15021 15022 15025
imp 10098 89
all 15027
imp 15028 89
spec 15027 58 2338
s 3601
+ 15031 1
= 15032 10073
imp 15033 89
all 15034
imp 15035 89
+ 10078 3601
= 17 15037
imp 15038 89
all 15039
imp 15040 89
imp 15041 89
imp 15036 15042
imp 15043 89
imp 15044 89
imp 10071 15045
imp 15046 89
imp 15047 89
imp 257 15048
imp 15049 89
imp 15050 89
all 15051
imp 15052 89
imp 15053 89
all 15054
imp 15055 89
imp 1407 15056
spec 1032 5 2338
spec 15057 1 15058
mp 992 15059 2338
mp 1030 15030 15060
intro 15061
mp 15029 2338 15062
intro 15063
gen 15064
mp 1035 2338 15065
intro 15066
dne 15067
intro 15068
gen 15069
mp 15018 15026 15070
mp 1037 15013 15071
intro 15072
* 301 132
s 15074
+ 15075 1
= 15076 10073
imp 15077 89
all 15078
imp 15079 89
+ 10078 15074
= 17 15081
imp 15082 89
all 15083
imp 15084 89
imp 15085 89
imp 15080 15086
imp 15087 89
imp 15088 89
imp 10071 15089
imp 15090 89
imp 15091 89
imp 257 15092
imp 15093 89
imp 15094 89
all 15095
imp 15096 89
imp 15097 89
all 15098
imp 15099 89
* 381 239
s 15101
+ 15102 1
= 15103 13804
imp 15104 89
all 15105
imp 15106 89
+ 13809 15101
= 17 15108
imp 15109 89
all 15110
imp 15111 89
imp 15112 89
imp 15107 15113
imp 15114 89
imp 15115 89
imp 13802 15116
imp 15117 89
imp 15118 89
imp 257 15119
imp 15120 89
imp 15121 89
all 15122
imp 15123 89
imp 15124 89
all 15125
imp 15126 89
= 7 609
imp 15128 89
all 15129
imp 15130 89
* 1 609
+ 15132 5
= 380 15133
imp 15134 89
all 15135
imp 15136 89
imp 15137 89
imp 15131 15138
imp 15139 89
imp 15140 277
imp 13799 15141
all 15142
all 15143
imp 15144 89
imp 15115 15145
imp 15146 89
imp 15147 89
all 15148
imp 15149 89
imp 15150 89
all 15151
imp 754 277
imp 13874 15153
all 15154
all 15155
imp 15156 89
imp 13892 15157
imp 15158 89
imp 15159 89
all 15160
imp 15161 89
imp 15162 89
all 15163
imp 15164 89
* 378 17
= 332 913
imp 15167 89
all 15168
imp 15169 89
imp 15170 89
imp 911 15171
imp 15172 89
imp 15173 277
imp 905 15174
all 15175
all 15176
imp 15177 89
imp 901 15178
imp 15179 89
imp 15180 89
all 15181
imp 15182 89
imp 15183 89
all 15184
imp 15185 89
all 15186
all 15187
spec 936 5 2338
spec 15188 1 15189
spec 934 378 15190
spec 15165 15166 15191
* 343 380
s 15193
+ 15194 1
= 15195 13879
imp 15196 89
all 15197
imp 15198 89
+ 13884 15193
= 17 15200
imp 15201 89
all 15202
imp 15203 89
imp 15204 89
imp 15199 15205
imp 15206 89
imp 15207 89
imp 13877 15208
imp 15209 89
imp 15210 89
imp 257 15211
imp 15212 89
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
* 304 342
s 15220
+ 15221 1
= 15222 8722
imp 15223 89
all 15224
imp 15225 89
+ 8727 15220
= 17 15227
imp 15228 89
all 15229
imp 15230 89
imp 15231 89
imp 15226 15232
imp 15233 89
imp 15234 89
imp 8720 15235
imp 15236 89
imp 15237 89
imp 257 15238
imp 15239 89
imp 15240 89
all 15241
imp 15242 89
imp 15243 89
all 15244
imp 15245 89
= 117 250
imp 15247 89
all 15248
imp 15249 89
imp 15250 89
imp 248 15251
imp 15252 89
= 239 289
imp 15254 89
all 15255
imp 15256 89
imp 15257 89
imp 287 15258
imp 15259 89
imp 14011 15260
imp 13874 15261
all 15262
all 15263
= 117 15200
imp 15265 89
all 15266
imp 15267 89
imp 15268 89
imp 15199 15269
imp 15270 89
imp 15271 89
imp 15264 15272
imp 15273 89
imp 15274 89
imp 15253 15275
imp 15276 89
imp 15277 89
all 15278
imp 15279 89
spec 15244 5 2338
spec 15278 1 2338
= 242 14466
imp 15283 89
all 15284
imp 15285 89
+ 14471 51
= 132 15287
imp 15288 89
all 15289
imp 15290 89
imp 15291 89
imp 15286 15292
imp 15293 89
= 461 381
imp 15295 89
all 15296
imp 15297 89
= 461 343
imp 15299 89
all 15300
imp 15301 89
* 51 132
s 15303
= 7 15304
imp 15305 89
all 15306
imp 15307 89
* 1 15304
+ 15309 5
= 239 15310
imp 15311 89
all 15312
imp 15313 89
imp 15314 89
imp 15308 15315
imp 15316 89
imp 15317 14463
imp 15302 15318
spec 15143 0 2338
spec 15319 51 15320
spec 465 239 2338
mp 15298 15321 15322
mp 15294 15323 2338
mp 257 2338 15324
= 5 342
imp 15326 89
* 281 239
s 15328
= 280 15329
imp 15330 89
all 15331
imp 15332 89
* 1 15329
+ 15334 278
= 380 15335
imp 15336 89
all 15337
imp 15338 89
imp 15339 89
imp 15333 15340
imp 15341 89
= 8703 304
imp 15343 89
all 15344
imp 15345 89
= 7974 1048
imp 15347 89
all 15348
imp 15349 89
* 7973 380
s 15351
= 7 15352
imp 15353 89
all 15354
imp 15355 89
* 1 15352
+ 15357 5
= 342 15358
imp 15359 89
all 15360
imp 15361 89
imp 15362 89
imp 15356 15363
imp 15364 89
* 7973 132
s 15366
= 7 15367
imp 15368 89
all 15369
imp 15370 89
* 1 15367
+ 15372 5
= 239 15373
imp 15374 89
all 15375
imp 15376 89
imp 15377 89
imp 15371 15378
imp 15379 89
imp 15365 15380
imp 15350 15381
imp 920 15140
imp 8717 15383
all 15384
spec 15385 6 2338
spec 15382 58 15386
= 7974 6
imp 15388 89
all 15389
imp 15390 89
imp 14176 15391
spec 180 6 2338
spec 15392 342 15393
mp 374 15394 2338
mp 15346 15387 15395
= 379 332
imp 15397 89
all 15398
imp 15399 89
* 378 380
s 15401
= 7 15402
imp 15403 89
all 15404
imp 15405 89
* 1 15402
+ 15407 5
= 342 15408
imp 15409 89
all 15410
imp 15411 89
imp 15412 89
imp 15406 15413
imp 15414 89
= 14127 15352
imp 15416 89
all 15417
imp 15418 89
+ 15357 2088
= 342 15420
imp 15421 89
all 15422
imp 15423 89
imp 15424 89
imp 15419 15425
imp 15426 89
imp 15415 15427
imp 15400 15428
* 281 342
s 15430
= 280 15431
imp 15432 89
all 15433
imp 15434 89
* 1 15431
+ 15436 278
= 303 15437
imp 15438 89
all 15439
imp 15440 89
imp 15441 89
imp 15435 15442
imp 15443 89
imp 920 15444
imp 262 15445
all 15446
spec 15447 5 2338
spec 15429 1 15448
mp 374 15449 2338
all 15385
imp 1922 953
all 15452
all 15453
= 379 1048
imp 15455 89
all 15456
imp 15457 89
imp 847 15415
imp 15458 15459
imp 15454 15460
* 173 332
s 15462
= 7 15463
imp 15464 89
all 15465
imp 15466 89
* 1 15463
+ 15468 5
= 258 15469
imp 15470 89
all 15471
imp 15472 89
imp 15473 89
imp 15467 15474
imp 15475 89
imp 15476 920
imp 1588 15477
all 15478
all 15479
imp 15140 920
imp 8717 15481
imp 15480 15482
all 15483
* 173 258
s 15485
= 7 15486
imp 15487 89
all 15488
imp 15489 89
* 1 15486
+ 15491 5
= 1040 15492
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 15490 15497
imp 15498 89
imp 15499 952
imp 739 15500
all 15501
all 15502
imp 754 952
imp 960 15504
imp 15503 15505
all 15506
all 15507
* 173 1040
s 15509
= 7 15510
imp 15511 89
all 15512
imp 15513 89
* 1 15510
+ 15515 5
= 1161 15516
imp 15517 89
all 15518
imp 15519 89
imp 15520 89
imp 15514 15521
imp 15522 89
= 258 747
imp 15524 89
all 15525
imp 15526 89
imp 15527 89
imp 745 15528
imp 15529 89
imp 15523 15530
imp 739 15531
all 15532
all 15533
= 303 866
imp 15535 89
all 15536
imp 15537 89
imp 15538 89
imp 864 15539
imp 15540 89
imp 15541 15476
imp 960 15542
imp 15534 15543
all 15544
all 15545
all 15546
* 173 1161
s 15548
= 7 15549
imp 15550 89
all 15551
imp 15552 89
* 1 15549
+ 15554 5
= 1124 15555
imp 15556 89
all 15557
imp 15558 89
imp 15559 89
imp 15553 15560
imp 15561 89
imp 15562 754
imp 739 15563
all 15564
all 15565
imp 967 15499
imp 960 15567
imp 15566 15568
all 15569
all 15570
all 15571
all 15572
= 1153 945
imp 15574 89
all 15575
imp 15576 89
imp 15577 89
imp 943 15578
imp 15579 89
imp 15580 754
imp 739 15581
all 15582
all 15583
= 1161 747
imp 15585 89
all 15586
imp 15587 89
imp 15588 89
imp 745 15589
imp 15590 89
imp 967 15591
imp 960 15592
imp 15584 15593
all 15594
all 15595
all 15596
all 15597
all 15598
spec 976 239 2338
spec 15599 132 15600
spec 15573 117 15601
spec 15547 17 15602
spec 15508 343 15603
spec 15484 5 15604
spec 15461 1 15605
mp 15451 15606 2338
mp 13799 15607 2338
mp 277 15608 2338
mp 15140 15450 15609
mp 15342 15396 15610
intro 15611
= 25 303
imp 15613 89
all 15614
imp 15615 89
imp 9180 89
imp 15617 14176
imp 126 15618
spec 215 5 2338
spec 15619 342 15620
= 379 6
imp 15622 89
all 15623
imp 15624 89
imp 15625 126
spec 497 5 2338
spec 15626 342 15627
mp 13799 15628 2338
mp 15616 15621 15629
mp 15327 15630 2338
mp 374 15612 15631
mp 296 2338 15632
intro 15633
* 6 17
s 15635
+ 15636 1
s 6
* 15638 132
s 15639
= 15637 15640
imp 15641 89
all 15642
imp 15643 89
* 1 15640
+ 15645 15635
= 239 15646
imp 15647 89
all 15648
imp 15649 89
imp 15650 89
imp 15644 15651
imp 15652 89
subst 4375 5 342 2338 4406
+ 1050 1
* 1926 132
s 15656
= 15655 15657
imp 15658 89
all 15659
imp 15660 89
* 1 15657
+ 15662 1049
= 239 15663
imp 15664 89
all 15665
imp 15666 89
imp 15667 89
imp 15661 15668
imp 15669 89
= 7 10259
imp 15671 89
all 15672
imp 15673 89
* 1 10259
+ 15675 5
= 132 15676
imp 15677 89
all 15678
imp 15679 89
imp 15680 89
imp 15674 15681
imp 15682 89
= 1102 10259
imp 15684 89
all 15685
imp 15686 89
+ 15675 342
= 132 15688
imp 15689 89
all 15690
imp 15691 89
imp 15692 89
imp 15687 15693
imp 15694 89
= 3857 10285
imp 15696 89
all 15697
imp 15698 89
* 1 10285
+ 15700 303
= 239 15701
imp 15702 89
all 15703
imp 15704 89
imp 15705 89
imp 15699 15706
imp 15707 89
= 7 10285
imp 15709 89
all 15710
imp 15711 89
+ 15700 5
= 239 15713
imp 15714 89
all 15715
imp 15716 89
imp 15717 89
imp 15712 15718
imp 15719 89
imp 15720 13424
imp 15708 15721
= 174 5091
imp 15723 89
all 15724
imp 15725 89
* 1 5091
+ 15727 17
= 380 15728
imp 15729 89
all 15730
imp 15731 89
imp 15732 89
imp 15726 15733
imp 15734 89
= 7 5091
imp 15736 89
all 15737
imp 15738 89
+ 15727 5
= 380 15740
imp 15741 89
all 15742
imp 15743 89
imp 15744 89
imp 15739 15745
imp 15746 89
imp 15747 109
imp 15735 15748
all 15749
= 174 15402
imp 15751 89
all 15752
imp 15753 89
+ 15407 17
= 342 15755
imp 15756 89
all 15757
imp 15758 89
imp 15759 89
imp 15754 15760
imp 15761 89
imp 15415 109
imp 15762 15763
all 15764
all 15765
= 303 690
imp 15767 89
all 15768
imp 15769 89
imp 15770 89
imp 688 15771
imp 15772 89
= 303 840
imp 15774 89
all 15775
imp 15776 89
imp 15777 89
imp 839 15778
imp 15779 89
imp 15780 109
imp 15773 15781
all 15782
all 15783
all 15784
spec 853 117 2338
spec 15785 17 15786
spec 15766 342 15787
spec 15750 380 15788
spec 15722 1 15789
* 304 239
s 15791
= 1102 15792
imp 15793 89
all 15794
imp 15795 89
* 1 15792
+ 15797 342
= 380 15798
imp 15799 89
all 15800
imp 15801 89
imp 15802 89
imp 15796 15803
imp 15804 89
= 3857 304
imp 15806 89
all 15807
imp 15808 89
= 5257 1048
imp 15810 89
all 15811
imp 15812 89
* 1048 380
s 15814
= 7 15815
imp 15816 89
all 15817
imp 15818 89
* 1 15815
+ 15820 5
= 342 15821
imp 15822 89
all 15823
imp 15824 89
imp 15825 89
imp 15819 15826
imp 15827 89
imp 15828 15720
imp 15813 15829
spec 15385 342 2338
spec 15830 380 15831
spec 97 343 2338
mp 15809 15832 15833
mp 15805 15834 2338
mp 15695 15790 15835
= 174 653
imp 15837 89
all 15838
imp 15839 89
* 1 653
+ 15841 17
= 239 15842
imp 15843 89
all 15844
imp 15845 89
imp 15846 89
imp 15840 15847
imp 15848 89
subst 15849 5 342 2338 2338
mp 15683 15836 15850
subst 15670 380 1 15851 2338
subst 15653 342 5 15654 15852
mp 296 2338 15853
intro 15854
mp 15327 15634 15855
intro 15856
dne 15857
intro 15858
intro 15859
gen 15860
gen 15861
mp 13802 2338 15862
mp 15115 15863 2338
intro 15864
mp 15118 15325 15865
intro 15866
mp 15121 15282 15867
intro 15868
mp 15280 15281 15869
intro 15870
intro 15871
mp 15144 2338 2338
intro 15873
intro 15874
mp 15146 2338 15875
intro 15876
dne 15877
mp 15144 15872 15878
intro 15879
mp 15115 2338 2338
intro 15881
intro 15882
mp 15146 2338 15883
intro 15884
dne 15885
mp 15115 15880 15886
intro 15887
mp 15147 15888 2338
mp 15246 2338 15889
intro 15890
gen 15891
mp 15149 2338 15892
intro 15893
dne 15894
mp 15219 2338 15895
intro 15896
gen 15897
mp 15152 15192 15898
intro 15899
dne 15900
intro 15901
mp 901 2338 2338
intro 15903
intro 15904
mp 982 2338 15905
intro 15906
dne 15907
mp 901 15902 15908
intro 15909
mp 980 2338 2338
intro 15911
intro 15912
mp 982 2338 15913
intro 15914
dne 15915
mp 980 15910 15916
intro 15917
mp 983 2338 2338
intro 15919
intro 15920
mp 985 2338 15921
intro 15922
dne 15923
mp 983 15918 15924
intro 15925
mp 985 2338 14414
intro 15927
dne 15928
mp 257 15926 15929
intro 15930
mp 986 15931 2338
mp 15127 2338 15932
intro 15933
gen 15934
mp 988 2338 15935
intro 15936
dne 15937
mp 15100 2338 15938
intro 15939
gen 15940
mp 991 2338 15941
intro 15942
dne 15943
intro 15944
gen 15945
gen 15946
mp 1033 15073 15947
intro 15948
* 378 342
s 15950
= 7 15951
imp 15952 89
all 15953
imp 15954 89
* 1 15951
+ 15956 5
= 303 15957
imp 15958 89
all 15959
imp 15960 89
imp 15961 89
imp 15955 15962
imp 15963 89
imp 15964 89
all 15965
imp 952 89
all 15967
imp 15968 89
= 258 270
imp 15970 89
all 15971
imp 15972 89
imp 15973 89
imp 268 15974
imp 15975 89
imp 15976 89
all 15977
imp 15978 89
all 15979
spec 564 380 2338
spec 15980 239 15981
spec 15969 5 15982
= 174 15951
imp 15984 89
all 15985
imp 15986 89
+ 15956 17
= 303 15988
imp 15989 89
all 15990
imp 15991 89
imp 15992 89
imp 15987 15993
imp 15994 89
* 340 303
s 15996
= 7 15997
imp 15998 89
all 15999
imp 16000 89
* 1 15997
+ 16002 5
= 332 16003
imp 16004 89
all 16005
imp 16006 89
imp 16007 89
imp 16001 16008
imp 16009 89
* 340 380
s 16011
= 174 16012
imp 16013 89
all 16014
imp 16015 89
* 1 16012
+ 16017 17
= 342 16018
imp 16019 89
all 16020
imp 16021 89
imp 16022 89
imp 16016 16023
imp 16024 89
= 7 16012
imp 16026 89
all 16027
imp 16028 89
+ 16017 5
= 342 16030
imp 16031 89
all 16032
imp 16033 89
imp 16034 89
imp 16029 16035
imp 16036 89
imp 16037 109
imp 16025 16038
* 301 342
s 16040
= 174 16041
imp 16042 89
all 16043
imp 16044 89
* 1 16041
+ 16046 17
= 303 16047
imp 16048 89
all 16049
imp 16050 89
imp 16051 89
imp 16045 16052
imp 16053 89
= 7 16041
imp 16055 89
all 16056
imp 16057 89
+ 16046 5
= 303 16059
imp 16060 89
all 16061
imp 16062 89
imp 16063 89
imp 16058 16064
imp 16065 89
imp 16066 109
imp 16054 16067
all 16068
* 378 303
s 16070
= 174 16071
imp 16072 89
all 16073
imp 16074 89
* 1 16071
+ 16076 17
= 332 16077
imp 16078 89
all 16079
imp 16080 89
imp 16081 89
imp 16075 16082
imp 16083 89
= 7 16071
imp 16085 89
all 16086
imp 16087 89
+ 16076 5
= 332 16089
imp 16090 89
all 16091
imp 16092 89
imp 16093 89
imp 16088 16094
imp 16095 89
imp 16096 109
imp 16084 16097
all 16098
all 16099
= 258 690
imp 16101 89
all 16102
imp 16103 89
imp 16104 89
imp 688 16105
imp 16106 89
= 258 840
imp 16108 89
all 16109
imp 16110 89
imp 16111 89
imp 839 16112
imp 16113 89
imp 16114 109
imp 16107 16115
all 16116
all 16117
all 16118
spec 853 239 2338
spec 16119 132 16120
spec 16100 17 16121
spec 16069 1 16122
spec 16039 5 16123
imp 16010 16037
imp 1582 16125
imp 905 15477
all 16127
spec 16128 17 2338
spec 16126 1 16129
mp 1916 16130 2338
mp 15964 16131 2338
mp 14126 16124 16132
mp 14302 16133 2338
subst 16010 1 5 16134 2338
mp 15995 2338 16135
intro 16136
gen 16137
mp 15966 15983 16138
intro 16139
dne 16140
intro 16141
intro 16142
intro 16143
gen 16144
gen 16145
gen 16146
gen 16147
gen 16148
gen 16149
gen 16150
mp 977 15949 16151
intro 16152
imp 592 513
imp 474 16154
all 16155
+ 239 17
+ 16157 1
= 16158 5
imp 16159 89
all 16160
imp 16161 89
imp 16162 89
imp 16156 16163
imp 16164 89
imp 16165 89
imp 474 16166
imp 16167 89
imp 16168 89
all 16169
+ 1776 1
= 16171 5
imp 16172 89
all 16173
imp 16174 89
imp 16175 89
imp 516 16176
imp 16177 89
imp 16178 89
imp 474 16179
imp 16180 89
imp 16181 89
all 16182
imp 16183 89
spec 526 118 2338
spec 16184 5 16185
imp 952 277
imp 1377 16187
all 16188
all 16189
imp 16190 89
imp 1430 16191
imp 16192 89
imp 16193 89
all 16194
imp 16195 89
imp 16196 89
all 16197
imp 16198 89
imp 920 873
imp 905 16200
all 16201
all 16202
imp 16203 89
all 16204
imp 4450 513
imp 474 16206
all 16207
= 1109 5
imp 16209 89
all 16210
imp 16211 89
imp 952 873
imp 1377 16213
all 16214
all 16215
imp 16216 89
all 16217
imp 16218 89
imp 16212 16219
imp 16208 16220
imp 474 16221
imp 15476 873
imp 739 16223
all 16224
all 16225
imp 16226 89
all 16227
imp 16228 89
imp 14840 16229
imp 516 16230
imp 474 16231
all 16232
= 1040 747
imp 16234 89
all 16235
imp 16236 89
imp 16237 89
imp 745 16238
imp 16239 89
imp 16240 873
imp 739 16241
all 16242
all 16243
imp 16244 89
all 16245
imp 16246 89
imp 14172 16247
imp 516 16248
imp 474 16249
all 16250
all 16251
spec 886 132 2338
spec 16252 117 16253
spec 16233 17 16254
spec 16222 1 16255
mp 474 16256 2338
mp 16156 16257 2338
= 2155 16157
imp 16259 89
all 16260
imp 16261 89
= 1109 1776
imp 16263 89
all 16264
imp 16265 89
imp 16175 16212
imp 16266 16267
= 7359 17
imp 16269 89
all 16270
imp 16271 89
imp 113 14840
imp 16272 16273
all 16274
spec 130 132 2338
spec 16275 3378 16276
spec 16268 1 16277
= 3378 3378
spec 16260 5 2338
refl 3378
law 16281
mp 16279 16280 16282
intro 16283
mp 16262 16278 16284
mp 16162 16285 2338
mp 4387 16258 16286
imp 15476 277
imp 374 16288
all 16289
all 16290
imp 16291 89
imp 9519 16292
imp 16293 89
imp 16294 89
all 16295
imp 16296 89
imp 16297 89
all 16298
imp 16299 89
= 341 15031
imp 16301 89
all 16302
imp 16303 89
* 1 15031
+ 16305 132
= 5 16306
imp 16307 89
all 16308
imp 16309 89
imp 16310 89
imp 16304 16311
imp 16312 89
= 132 15133
imp 16314 89
all 16315
imp 16316 89
imp 16317 89
imp 15131 16318
imp 16319 89
= 117 15133
imp 16321 89
all 16322
imp 16323 89
imp 16324 89
imp 15131 16325
imp 16326 89
imp 16320 16327
imp 1377 16328
all 16329
all 16330
imp 16331 89
imp 16313 16332
imp 16333 89
imp 16334 89
all 16335
imp 4450 644
imp 474 16337
all 16338
imp 3394 725
imp 474 16340
all 16341
s 4484
= 174 16343
imp 16344 89
all 16345
imp 16346 89
* 1 16343
+ 16348 17
= 5 16349
imp 16350 89
all 16351
imp 16352 89
imp 16353 89
imp 16347 16354
imp 16355 89
= 239 747
imp 16357 89
all 16358
imp 16359 89
imp 16360 89
imp 745 16361
imp 16362 89
imp 16363 761
imp 374 16364
all 16365
all 16366
imp 16367 89
imp 16356 16368
imp 16369 89
imp 16370 89
all 16371
imp 16372 89
imp 509 16373
imp 16342 16374
imp 721 16375
imp 509 596
imp 474 16377
all 16378
= 5 14295
imp 16380 89
all 16381
imp 16382 89
imp 16383 89
imp 14294 16384
imp 16385 89
= 380 913
imp 16387 89
all 16388
imp 16389 89
imp 16390 89
imp 911 16391
imp 16392 89
= 117 913
imp 16394 89
all 16395
imp 16396 89
imp 16397 89
imp 911 16398
imp 16399 89
imp 16393 16400
imp 739 16401
all 16402
all 16403
imp 16404 89
imp 16386 16405
imp 16406 89
imp 16407 89
all 16408
imp 16409 89
imp 592 16410
imp 16379 16411
imp 588 16412
all 16413
spec 777 1 2338
spec 776 5 16415
spec 16414 117 16416
spec 16376 17 16417
mp 470 16418 2338
mp 16339 16419 2338
= 16171 17
imp 16421 89
all 16422
imp 16423 89
= 118 1776
imp 16425 89
all 16426
imp 16427 89
= 133 4036
imp 16429 89
all 16430
imp 16431 89
+ 4036 1
= 16433 5
imp 16434 89
all 16435
imp 16436 89
imp 16437 858
imp 16432 16438
imp 113 4387
imp 3234 16440
all 16441
spec 130 17 2338
spec 16442 16157 16443
spec 16439 5 16444
+ 17 239
= 16446 16157
spec 16426 239 2338
spec 3097 239 3098
mp 16447 16448 16449
intro 16450
mp 16428 16445 16451
mp 16424 16452 2338
mp 122 16420 16453
= 2779 345
imp 16455 89
all 16456
imp 16457 89
+ 350 380
= 17 16459
imp 16460 89
all 16461
imp 16462 89
imp 16463 89
imp 16458 16464
imp 16465 89
imp 15499 277
imp 336 16467
all 16468
all 16469
imp 16470 89
imp 16466 16471
imp 16472 89
imp 16473 89
all 16474
imp 16475 89
imp 16476 89
all 16477
imp 16478 89
spec 16477 1 2338
imp 952 16327
imp 1377 16481
all 16482
all 16483
imp 16484 89
imp 16313 16485
imp 16486 89
spec 16295 17 2338
mp 16313 2338 2338
= 239 15408
imp 16490 89
all 16491
imp 16492 89
imp 16493 89
imp 15406 16494
imp 16495 89
= 132 15408
imp 16497 89
all 16498
imp 16499 89
imp 16500 89
imp 15406 16501
imp 16502 89
imp 16496 16503
imp 4136 16504
= 239 913
imp 16506 89
all 16507
imp 16508 89
imp 16509 89
imp 911 16510
imp 16511 89
imp 16393 16512
imp 336 16513
all 16514
spec 16515 5 2338
spec 16505 1 16516
mp 1377 16517 2338
* 378 332
s 16519
= 7 16520
imp 16521 89
all 16522
imp 16523 89
* 1 16520
+ 16525 5
= 258 16526
imp 16527 89
all 16528
imp 16529 89
imp 16530 89
imp 16524 16531
imp 16532 89
imp 16533 16496
imp 4136 16534
imp 15499 16393
imp 336 16536
all 16537
spec 16538 5 2338
spec 16535 1 16539
mp 1377 16540 2338
mp 952 16541 2338
mp 16320 16518 16542
intro 16543
intro 16544
gen 16545
gen 16546
mp 16484 16489 16547
intro 16548
mp 16487 16488 16549
intro 16550
mp 16297 16480 16551
intro 16552
intro 16553
mp 16331 2338 2338
intro 16555
intro 16556
mp 16333 2338 16557
intro 16558
dne 16559
mp 16331 16554 16560
intro 16561
intro 16489
intro 16563
mp 16333 2338 16564
intro 16565
dne 16566
mp 16313 16562 16567
intro 16568
mp 16334 16569 2338
mp 16479 2338 16570
intro 16571
gen 16572
mp 16336 16454 16573
intro 16574
dne 16575
mp 16300 2338 16576
intro 16577
gen 16578
mp 16205 16287 16579
intro 16580
dne 16581
intro 16582
mp 16162 2338 2338
intro 16584
intro 16585
mp 16164 2338 16586
intro 16587
dne 16588
mp 16162 16583 16589
intro 16590
mp 16156 2338 2338
intro 16592
intro 16593
mp 16164 2338 16594
intro 16595
dne 16596
mp 16156 16591 16597
intro 16598
mp 16165 2338 2338
intro 16600
intro 16601
mp 16167 2338 16602
intro 16603
dne 16604
mp 16165 16599 16605
intro 16606
mp 474 2338 2338
intro 16608
intro 16609
mp 16167 2338 16610
intro 16611
dne 16612
mp 474 16607 16613
intro 16614
mp 16168 16615 2338
mp 16199 2338 16616
intro 16617
gen 16618
mp 16170 16186 16619
intro 16620
dne 16621
gen 16622
gen 16623
gen 16624
gen 16625
mp 937 16153 16626
intro 16627
= 174 132
imp 16629 89
all 16630
imp 16631 89
imp 920 16327
imp 16632 16633
all 16634
all 16635
imp 16636 89
all 16637
imp 16638 89
imp 509 16639
all 16640
spec 16640 5 2338
spec 97 5 2338
mp 9471 16642 16643
intro 16644
= 174 340
imp 16646 89
all 16647
imp 16648 89
imp 16649 16633
all 16650
all 16651
imp 16652 89
all 16653
imp 16654 89
imp 651 16655
imp 16640 16656
all 16657
imp 445 874
all 16659
all 16660
imp 16661 89
all 16662
imp 16663 89
imp 14584 16664
ind 16640
= 0 270
imp 16667 89
all 16668
imp 16669 89
imp 16670 89
imp 268 16671
imp 16672 89
imp 15140 16673
imp 445 16674
all 16675
all 16676
spec 16662 0 2338
spec 186 5 2338
imp 102 14176
imp 14616 16680
spec 14181 0 14182
spec 16681 5 16682
mp 445 16683 2338
spec 102 5 2338
mp 14584 16684 16685
mp 9466 16679 16686
intro 16687
dne 16688
intro 16689
intro 16690
gen 16691
gen 16692
mp 16677 16678 16693
intro 16694
intro 16695
mp 16665 16666 16696
mp 509 2338 2338
= 174 301
imp 16699 89
all 16700
imp 16701 89
imp 952 761
imp 16702 16703
all 16704
all 16705
imp 16706 89
all 16707
imp 16708 89
imp 15415 89
all 16710
imp 920 89
all 16712
imp 16713 89
= 332 270
imp 16715 89
all 16716
imp 16717 89
imp 16718 89
imp 268 16719
imp 16720 89
imp 16721 89
all 16722
imp 16723 89
all 16724
spec 564 239 2338
spec 16725 132 16726
spec 16714 5 16727
imp 15476 16400
imp 996 16729
all 16730
all 16731
imp 16732 89
all 16733
imp 16734 89
* 340 239
s 16736
= 174 16737
imp 16738 89
all 16739
imp 16740 89
* 1 16737
+ 16742 17
= 5 16743
imp 16744 89
all 16745
imp 16746 89
imp 16747 89
imp 16741 16748
imp 16749 89
imp 16512 16400
imp 905 16751
all 16752
all 16753
imp 16754 89
imp 16750 16755
imp 16756 89
imp 16757 89
all 16758
= 461 239
imp 16760 89
all 16761
imp 16762 89
= 59 380
imp 16764 89
all 16765
imp 16766 89
imp 4450 16767
imp 474 16768
all 16769
* 301 380
s 16771
= 174 16772
imp 16773 89
all 16774
imp 16775 89
* 1 16772
+ 16777 17
= 5 16778
imp 16779 89
all 16780
imp 16781 89
imp 16782 89
imp 16776 16783
imp 16784 89
= 380 945
imp 16786 89
all 16787
imp 16788 89
imp 16789 89
imp 943 16790
imp 16791 89
= 117 945
imp 16793 89
all 16794
imp 16795 89
imp 16796 89
imp 943 16797
imp 16798 89
imp 16792 16799
imp 1377 16800
all 16801
all 16802
imp 16803 89
imp 16785 16804
imp 16805 89
imp 16806 89
all 16807
imp 16808 89
imp 4450 16809
imp 16770 16810
imp 16763 16811
= 461 380
imp 16813 89
all 16814
imp 16815 89
= 59 342
imp 16817 89
all 16818
imp 16819 89
imp 509 16820
imp 474 16821
all 16822
= 5 15988
imp 16824 89
all 16825
imp 16826 89
imp 16827 89
imp 15987 16828
imp 16829 89
= 342 15469
imp 16831 89
all 16832
imp 16833 89
imp 16834 89
imp 15467 16835
imp 16836 89
= 117 15469
imp 16838 89
all 16839
imp 16840 89
imp 16841 89
imp 15467 16842
imp 16843 89
imp 16837 16844
imp 739 16845
all 16846
all 16847
imp 16848 89
imp 16830 16849
imp 16850 89
imp 16851 89
all 16852
imp 16853 89
imp 3394 16854
imp 16823 16855
imp 16816 16856
all 16857
= 303 747
imp 16859 89
all 16860
imp 16861 89
imp 16862 89
imp 745 16863
imp 16864 89
imp 16865 761
imp 739 16866
all 16867
all 16868
imp 16869 89
imp 735 16870
imp 16871 89
imp 16872 89
all 16873
imp 16874 89
imp 509 16875
imp 728 16876
imp 721 16877
all 16878
all 16879
spec 777 5 2338
spec 16880 117 16881
spec 16858 17 16882
spec 16812 1 16883
mp 588 16884 2338
= 8 342
imp 16886 89
all 16887
imp 16888 89
imp 16889 16767
imp 474 16890
spec 16891 1 2338
mp 474 16892 2338
imp 4387 113
imp 3229 16894
spec 130 1 2338
spec 129 117 16896
spec 16895 239 16897
mp 592 16898 2338
mp 8476 16899 2338
mp 3394 16893 16900
intro 16901
intro 16902
gen 16903
mp 599 16885 16904
= 7359 132
imp 16906 89
all 16907
imp 16908 89
imp 14172 113
imp 15616 16910
spec 129 380 16896
spec 16911 117 16912
* 340 342
s 16914
= 7 16915
imp 16916 89
all 16917
imp 16918 89
* 1 16915
+ 16920 5
= 303 16921
imp 16922 89
all 16923
imp 16924 89
imp 16925 89
imp 16919 16926
imp 16927 89
= 8 303
imp 16929 89
all 16930
imp 16931 89
imp 16928 16932
= 8 332
imp 16934 89
all 16935
imp 16936 89
imp 952 16937
all 16938
= 8 258
imp 16940 89
all 16941
imp 16942 89
imp 15976 16943
all 16944
all 16945
spec 782 380 2338
spec 16946 239 16947
spec 16939 17 16948
spec 16933 1 16949
mp 15415 16950 2338
mp 16889 16913 16951
mp 16909 16952 2338
mp 592 16905 16953
imp 15499 16799
imp 10068 16955
all 16956
all 16957
imp 16958 89
all 16959
imp 16960 89
spec 16959 1 2338
= 5 239
imp 16963 89
= 379 342
imp 16965 89
all 16966
imp 16967 89
= 380 16089
imp 16969 89
all 16970
imp 16971 89
imp 16972 89
imp 16088 16973
imp 16974 89
= 132 16089
imp 16976 89
all 16977
imp 16978 89
imp 16979 89
imp 16088 16980
imp 16981 89
imp 16975 16982
imp 16968 16983
= 239 15469
imp 16985 89
all 16986
imp 16987 89
imp 16988 89
imp 15467 16989
imp 16990 89
imp 16837 16991
imp 374 16992
all 16993
spec 16994 5 2338
spec 16984 1 16995
mp 905 16996 2338
* 378 258
s 16998
= 7 16999
imp 17000 89
all 17001
imp 17002 89
* 1 16999
+ 17004 5
= 1040 17005
imp 17006 89
all 17007
imp 17008 89
imp 17009 89
imp 17003 17010
imp 17011 89
imp 17012 16975
imp 16968 17013
imp 15523 16837
imp 374 17015
all 17016
spec 17017 5 2338
spec 17014 1 17018
mp 905 17019 2338
mp 15476 17020 2338
mp 16512 16997 17021
intro 17022
spec 15619 239 15620
spec 15626 239 15627
mp 996 17025 2338
mp 7456 17024 17026
mp 16964 17027 2338
mp 905 17023 17028
mp 16400 2338 17029
intro 17030
* 6 303
s 17032
= 174 17033
imp 17034 89
all 17035
imp 17036 89
* 1 17033
+ 17038 17
= 132 17039
imp 17040 89
all 17041
imp 17042 89
imp 17043 89
imp 17037 17044
imp 17045 89
subst 4375 5 239 2338 4406
* 381 332
s 17048
= 7 17049
imp 17050 89
all 17051
imp 17052 89
* 1 17049
+ 17054 5
= 258 17055
imp 17056 89
all 17057
imp 17058 89
imp 17059 89
imp 17053 17060
imp 17061 89
* 343 303
s 17063
= 7 17064
imp 17065 89
all 17066
imp 17067 89
* 1 17064
+ 17069 5
= 132 17070
imp 17071 89
all 17072
imp 17073 89
imp 17074 89
imp 17068 17075
imp 17076 89
= 341 17049
imp 17078 89
all 17079
imp 17080 89
+ 17054 132
= 258 17082
imp 17083 89
all 17084
imp 17085 89
imp 17086 89
imp 17081 17087
imp 17088 89
* 343 258
s 17090
= 302 17091
imp 17092 89
all 17093
imp 17094 89
* 1 17091
+ 17096 239
= 1040 17097
imp 17098 89
all 17099
imp 17100 89
imp 17101 89
imp 17095 17102
imp 17103 89
= 7 17091
imp 17105 89
all 17106
imp 17107 89
+ 17096 5
= 1040 17109
imp 17110 89
all 17111
imp 17112 89
imp 17113 89
imp 17108 17114
imp 17115 89
imp 17116 7741
imp 17104 17117
* 304 1040
s 17119
= 174 17120
imp 17121 89
all 17122
imp 17123 89
* 1 17120
+ 17125 17
= 1161 17126
imp 17127 89
all 17128
imp 17129 89
imp 17130 89
imp 17124 17131
imp 17132 89
= 7 17120
imp 17134 89
all 17135
imp 17136 89
+ 17125 5
= 1161 17138
imp 17139 89
all 17140
imp 17141 89
imp 17142 89
imp 17137 17143
imp 17144 89
imp 17145 109
imp 17133 17146
all 17147
* 378 1161
s 17149
= 174 17150
imp 17151 89
all 17152
imp 17153 89
* 1 17150
+ 17155 17
= 1124 17156
imp 17157 89
all 17158
imp 17159 89
imp 17160 89
imp 17154 17161
imp 17162 89
= 7 17150
imp 17164 89
all 17165
imp 17166 89
+ 17155 5
= 1124 17168
imp 17169 89
all 17170
imp 17171 89
imp 17172 89
imp 17167 17173
imp 17174 89
imp 17175 109
imp 17163 17176
all 17177
all 17178
= 1153 690
imp 17180 89
all 17181
imp 17182 89
imp 17183 89
imp 688 17184
imp 17185 89
= 1153 840
imp 17187 89
all 17188
imp 17189 89
imp 17190 89
imp 839 17191
imp 17192 89
imp 17193 109
imp 17186 17194
all 17195
all 17196
all 17197
spec 853 332 2338
spec 17198 303 17199
spec 17179 239 17200
spec 17148 117 17201
spec 17118 1 17202
mp 17089 17203 2338
mp 17062 17204 2338
subst 17077 117 1 17205 2338
intro 17206
* 6 258
s 17208
= 174 17209
imp 17210 89
all 17211
imp 17212 89
* 1 17209
+ 17214 17
= 1040 17215
imp 17216 89
all 17217
imp 17218 89
imp 17219 89
imp 17213 17220
imp 17221 89
subst 13464 239 5 17047 13525
subst 17222 5 239 17223 2338
mp 17062 17207 17224
subst 17046 239 5 17047 17225
mp 16400 2338 17226
intro 17227
mp 16964 17031 17228
intro 17229
dne 17230
intro 17231
intro 17232
gen 17233
gen 17234
mp 16732 16962 17235
intro 17236
intro 17237
mp 16754 2338 2338
intro 17239
intro 17240
mp 16756 2338 17241
intro 17242
dne 17243
mp 16754 17238 17244
intro 17245
mp 16750 2338 2338
intro 17247
intro 17248
mp 16756 2338 17249
intro 17250
dne 17251
mp 16750 17246 17252
intro 17253
mp 16757 17254 2338
mp 16961 2338 17255
intro 17256
gen 17257
mp 16759 16954 17258
intro 17259
dne 17260
mp 16735 2338 17261
intro 17262
gen 17263
mp 16711 16728 17264
intro 17265
dne 17266
mp 16709 2338 17267
intro 17268
gen 17269
mp 16638 16698 17270
intro 17271
dne 17272
intro 17273
= 25 173
imp 17275 89
all 17276
imp 17277 89
imp 191 113
imp 17278 17279
spec 129 198 16896
spec 17280 17 17281
spec 107 1 2338
mp 107 17282 17283
mp 651 17284 2338
mp 509 17274 17285
intro 17286
intro 17287
gen 17288
mp 16658 16697 17289
mp 16641 16645 17290
intro 17291
intro 17292
intro 17293
gen 17294
gen 17295
gen 17296
gen 17297
mp 887 16628 17298
intro 17299
+ 698 5
= 17301 239
imp 17302 89
all 17303
imp 17304 89
imp 17305 89
imp 839 17306
imp 17307 89
+ 698 17
= 17309 239
imp 17310 89
all 17311
imp 17312 89
imp 17313 89
imp 688 17314
imp 17315 89
= 379 16737
imp 17317 89
all 17318
imp 17319 89
* 16737 1
+ 17321 117
= 17322 380
imp 17323 89
all 17324
imp 17325 89
imp 17326 89
imp 17320 17327
imp 17328 89
= 7 16737
imp 17330 89
all 17331
imp 17332 89
+ 17321 5
= 17334 380
imp 17335 89
all 17336
imp 17337 89
imp 17338 89
imp 17333 17339
imp 17340 89
imp 17341 9180
imp 17329 17342
* 16772 1
+ 17344 17
= 17345 342
imp 17346 89
all 17347
imp 17348 89
imp 17349 89
imp 16776 17350
imp 17351 89
= 7 16772
imp 17353 89
all 17354
imp 17355 89
+ 17344 5
= 17357 342
imp 17358 89
all 17359
imp 17360 89
imp 17361 89
imp 17356 17362
imp 17363 89
imp 17364 109
imp 17352 17365
all 17366
= 810 303
imp 17368 89
all 17369
imp 17370 89
imp 17371 89
imp 809 17372
imp 17373 89
= 533 303
imp 17375 89
all 17376
imp 17377 89
imp 17378 89
imp 531 17379
imp 17380 89
imp 17381 109
imp 17374 17382
all 17383
all 17384
spec 829 132 2338
spec 17385 263 17386
spec 17367 5 17387
spec 17343 1 17388
+ 16742 5
= 380 17390
imp 17391 89
all 17392
imp 17393 89
imp 17394 89
imp 17333 17395
imp 17396 89
imp 17397 17341
* 741 1
+ 17399 5
= 17400 342
imp 17401 89
all 17402
imp 17403 89
imp 17404 89
imp 745 17405
imp 17406 89
imp 754 17407
all 17408
= 303 270
imp 17410 89
all 17411
imp 17412 89
imp 17413 89
imp 268 17414
imp 17415 89
= 547 303
imp 17417 89
all 17418
imp 17419 89
imp 17420 89
imp 268 17421
imp 17422 89
imp 17416 17423
all 17424
all 17425
spec 834 132 2338
spec 17426 117 17427
spec 17409 17 17428
spec 17398 5 17429
mp 697 17430 2338
mp 17316 17389 17431
spec 17398 1 17429
mp 847 17433 2338
mp 17308 17432 17434
intro 17435
intro 17436
gen 17437
gen 17438
gen 17439
gen 17440
gen 17441
mp 854 17300 17442
intro 17443
mp 268 2338 2338
intro 17445
intro 17446
mp 276 2338 17447
intro 17448
dne 17449
mp 268 2338 17450
mp 274 2338 2338
intro 17452
intro 17453
mp 276 2338 17454
intro 17455
dne 17456
spec 17311 1 2338
* 656 5
+ 17459 17
= 17460 1
subst 3377 132 270 2338 3404
= 17460 42
= 698 689
spec 66 264 2338
spec 17464 1 17465
refl 547
law 17467
subst 17463 546 269 17466 17468
subst 17461 270 132 17462 17469
mp 548 17458 17470
intro 17471
mp 17313 2338 17472
intro 17473
gen 17474
mp 273 17457 17475
intro 17476
dne 17477
mp 551 17451 17478
intro 17479
intro 17480
gen 17481
gen 17482
gen 17483
gen 17484
mp 835 17444 17485
intro 17486
imp 796 89
all 17488
+ 791 17
= 792 17490
= 3447 3096
imp 17492 9768
spec 13624 17 13625
spec 17493 791 17494
+ 10911 132
= 17496 1
+ 10255 117
+ 10911 117
= 17498 17499
imp 509 9180
imp 126 17501
spec 219 5 2338
spec 17502 1 17503
= 379 301
imp 17505 89
all 17506
imp 17507 89
+ 1381 117
= 17509 380
+ 10255 132
= 17511 380
imp 17512 209
imp 17510 17513
imp 8538 17514
+ 382 132
= 17516 342
+ 11295 239
= 17518 342
imp 17519 209
imp 17517 17520
imp 8646 17521
all 17522
= 2779 304
imp 17524 89
all 17525
imp 17526 89
+ 344 239
= 17528 303
+ 11135 17
= 17530 303
imp 17531 209
imp 17529 17532
imp 17527 17533
all 17534
all 17535
+ 305 117
= 17537 332
* 304 1
+ 17539 17
= 17540 332
imp 17541 209
imp 17538 17542
imp 9024 17543
all 17544
all 17545
all 17546
= 792 258
= 795 258
imp 17549 209
imp 17548 17550
imp 790 17551
all 17552
all 17553
all 17554
all 17555
spec 804 239 2338
spec 17556 132 17557
spec 17547 17 17558
spec 17536 117 17559
spec 17523 1 17560
spec 17515 5 17561
mp 17508 17562 2338
mp 796 17563 2338
mp 793 17564 2338
mp 113 17504 17565
= 17496 380
= 17498 380
imp 17568 509
imp 17567 17569
imp 3701 17570
+ 382 239
= 17572 342
+ 11295 132
= 17574 342
imp 17575 209
imp 17573 17576
imp 3790 17577
all 17578
+ 344 380
= 17580 303
imp 17581 17532
imp 8922 17582
all 17583
all 17584
spec 17547 117 17558
spec 17585 17 17586
spec 17579 5 17587
spec 17571 1 17588
mp 790 17589 2338
mp 793 17590 2338
mp 796 17591 2338
mp 209 17566 17592
subst 4375 5 1 17593 4406
subst 7491 1 5 17594 7564
refl 17490
law 17596
subst 17500 5 1 17595 17597
= 1 17509
refl 795
law 17600
subst 17599 795 239 2338 17601
subst 13513 795 17490 17598 17602
subst 17497 239 17490 17603 2338
mp 17491 17495 17604
mp 8816 2338 17605
intro 17606
gen 17607
mp 17489 2338 17608
intro 17609
dne 17610
mp 37 2338 17611
intro 17612
gen 17613
mp 813 2338 17614
intro 17615
dne 17616
intro 17617
mp 821 2338 2338
intro 17619
intro 17620
mp 823 2338 17621
intro 17622
dne 17623
mp 821 17618 17624
intro 17625
mp 531 2338 2338
intro 17627
intro 17628
mp 823 2338 17629
intro 17630
dne 17631
mp 531 17626 17632
intro 17633
mp 824 17634 2338
intro 17635
mp 814 2338 2338
intro 17637
intro 17638
mp 816 2338 17639
intro 17640
dne 17641
mp 814 17636 17642
intro 17643
mp 809 2338 2338
intro 17645
intro 17646
mp 816 2338 17647
intro 17648
dne 17649
mp 809 17644 17650
intro 17651
mp 817 17652 2338
intro 17653
intro 17654
gen 17655
gen 17656
gen 17657
gen 17658
mp 830 17487 17659
intro 17660
s 17496
+ 17662 1
= 17663 17496
imp 17664 89
all 17665
imp 17666 89
spec 186 792 2338
+ 17509 1
= 17669 17496
imp 17670 89
all 17671
imp 17672 89
= 17663 17509
imp 17674 89
all 17675
imp 17676 89
+ 10914 239
s 17678
+ 17679 1
+ 10910 132
= 17680 17681
imp 17682 89
all 17683
imp 17684 89
+ 17681 1
= 17686 5
imp 17687 89
all 17688
imp 17689 89
= 17680 5
imp 17691 89
all 17692
imp 17693 89
imp 17690 17694
imp 17685 17695
* 343 132
+ 17697 380
s 17698
+ 17699 1
= 17700 17
imp 17701 89
all 17702
imp 17703 89
= 17700 5
imp 17705 89
all 17706
imp 17707 89
imp 113 17708
imp 17704 17709
all 17710
s 792
spec 130 17712 2338
spec 17711 795 17713
spec 17696 792 17714
+ 10911 301
+ 17716 1
= 17717 17509
imp 17718 89
all 17719
imp 17720 89
= 17663 17716
imp 17722 89
all 17723
imp 17724 89
+ 10914 381
= 17680 17726
imp 17727 89
all 17728
imp 17729 89
+ 17726 1
= 17731 5
imp 17732 89
all 17733
imp 17734 89
imp 17735 17694
imp 17730 17736
+ 791 340
spec 17711 17738 17713
spec 17737 795 17739
+ 10911 340
+ 17741 1
= 17742 17716
imp 17743 89
all 17744
imp 17745 89
= 17663 17741
imp 17747 89
all 17748
imp 17749 89
+ 10914 301
= 17680 17751
imp 17752 89
all 17753
imp 17754 89
+ 17751 1
= 17756 5
imp 17757 89
all 17758
imp 17759 89
imp 17760 17694
imp 17755 17761
+ 791 378
spec 17711 17763 17713
spec 17762 17738 17764
= 17712 17763
= 17662 1
imp 17767 17694
spec 115 17712 2338
spec 17768 17763 17769
= 1 17741
addS 791 117
law 17772
refl 17763
law 17774
subst 17771 17763 17712 17773 17775
mp 17766 17770 17776
mp 17750 17765 17777
+ 10911 1
= 17779 10911
imp 17780 89
all 17781
imp 17782 89
+ 10914 1
= 17784 10914
imp 17785 89
all 17786
imp 17787 89
+ 10914 5
= 17756 17789
imp 17790 89
all 17791
imp 17792 89
imp 4445 17793
imp 17788 17794
+ 17697 1
= 17796 17697
imp 17797 89
all 17798
imp 17799 89
+ 17697 17
+ 17801 1
+ 17697 5
= 17802 17803
imp 17804 89
all 17805
imp 17806 89
imp 113 17807
imp 17800 17808
all 17809
+ 15791 1
= 17811 117
imp 17812 89
all 17813
imp 17814 89
+ 15791 17
+ 17816 1
= 17817 140
imp 17818 89
all 17819
imp 17820 89
imp 113 17821
imp 17815 17822
all 17823
all 17824
spec 149 791 2338
spec 17825 791 17826
spec 17810 378 17827
spec 17795 340 17828
spec 97 791 2338
mp 17783 17829 17830
mp 790 17831 2338
mp 17746 17778 17832
mp 17725 17740 17833
+ 1381 1
= 17835 17509
imp 17836 89
all 17837
imp 17838 89
= 17717 1381
imp 17840 89
all 17841
imp 17842 89
= 17731 10910
imp 17844 89
all 17845
imp 17846 89
+ 10910 1
= 17848 5
imp 17849 89
all 17850
imp 17851 89
imp 17852 17735
imp 17847 17853
+ 17697 343
+ 17855 1
= 17856 17
imp 17857 89
all 17858
imp 17859 89
= 17856 5
imp 17861 89
all 17862
imp 17863 89
imp 113 17864
imp 17860 17865
all 17866
spec 130 17738 2338
spec 17867 794 17868
spec 17854 795 17869
* 301 173
+ 17871 1
= 17872 1381
imp 17873 89
all 17874
imp 17875 89
= 17717 17871
imp 17877 89
all 17878
imp 17879 89
* 381 378
= 17731 17881
imp 17882 89
all 17883
imp 17884 89
+ 17881 1
= 17886 5
imp 17887 89
all 17888
imp 17889 89
imp 17890 17735
imp 17885 17891
* 340 6
spec 17867 17893 17868
spec 17892 794 17894
= 17738 17893
= 17716 1
imp 17897 17735
spec 115 17738 2338
spec 17898 17893 17899
= 1 17871
mulS 340 5
law 17902
refl 17893
law 17904
subst 17901 17893 17738 17903 17905
mp 17896 17900 17906
mp 17880 17895 17907
= 17886 382
imp 17909 89
all 17910
imp 17911 89
imp 14176 17912
imp 14339 17913
= 1102 343
imp 17915 89
all 17916
imp 17917 89
+ 4612 1
= 17919 344
imp 17920 89
all 17921
imp 17922 89
imp 113 17923
imp 17918 17924
all 17925
* 304 17
+ 17927 1
= 17928 153
imp 17929 89
all 17930
imp 17931 89
imp 113 17932
imp 3861 17933
all 17934
all 17935
spec 162 340 2338
spec 17936 340 17937
spec 17926 6 17938
spec 17914 1 17939
mp 14335 17940 14373
mp 191 17941 2338
mp 17876 17908 17942
mp 17843 17870 17943
= 795 795
spec 17837 17 2338
mp 17945 17946 17601
intro 17947
mp 17839 17944 17948
mp 17721 17834 17949
mp 17677 17715 17950
= 795 792
= 17509 1
imp 17953 17690
spec 115 795 2338
spec 17954 792 17955
= 1 17496
refl 792
law 17958
subst 17957 792 239 2338 17959
subst 17953 239 792 17960 2338
mp 17952 17956 17961
mp 17673 17951 17962
mp 17667 17668 17963
intro 17964
mp 191 17965 14571
intro 17966
dne 17967
intro 17968
intro 17969
intro 17970
gen 17971
gen 17972
gen 17973
gen 17974
gen 17975
gen 17976
mp 805 17661 17977
intro 17978
imp 7491 89
spec 215 1 2338
spec 214 5 17981
mp 209 17982 3291
imp 9180 126
spec 115 5 2338
spec 17984 1 17985
subst 7491 1 5 2338 7564
mp 109 17986 17987
mp 113 2338 17988
intro 17989
mp 17980 17983 17990
intro 17991
gen 17992
gen 17993
mp 786 17979 17994
intro 17995
+ 5 269
= 17997 132
spec 3227 269 2338
* 5 656
+ 17 18000
= 18001 1
= 25 42
spec 15 5 2338
spec 18003 269 18004
subst 18002 270 132 17462 18005
mp 17998 17999 18006
intro 18007
mp 3229 2338 18008
intro 18009
gen 18010
mp 273 17457 18011
intro 18012
dne 18013
intro 18014
gen 18015
gen 18016
gen 18017
gen 18018
mp 783 17996 18019
intro 18020
* 6 239
s 18022
* 18023 1
* 16737 17
s 18025
= 18024 18026
imp 18027 89
all 18028
imp 18029 89
imp 9299 18030
all 18031
imp 18032 89
all 18033
imp 209 596
imp 474 18035
all 18036
* 6 380
s 18038
* 18039 1
* 15402 17
s 18041
= 18040 18042
imp 18043 89
all 18044
imp 18045 89
imp 651 18046
all 18047
imp 18048 89
all 18049
imp 18050 89
imp 18037 18051
imp 588 18052
spec 670 17 2338
spec 18053 5 18054
mp 721 18055 2338
mp 728 18056 2338
+ 16742 117
= 5 18058
imp 18059 89
all 18060
imp 18061 89
imp 18062 89
imp 17320 18063
imp 18064 89
imp 920 16400
imp 905 18066
all 18067
all 18068
imp 18069 89
imp 18065 18070
imp 18071 89
imp 18072 89
all 18073
imp 18074 89
s 17459
* 655 239
+ 18077 17
* 18076 18078
+ 239 18079
= 18080 690
imp 18081 89
all 18082
imp 18083 89
imp 18084 89
imp 688 18085
imp 18086 89
* 16772 117
s 18088
* 16771 342
+ 18090 132
* 18089 18091
+ 342 18092
= 18093 747
imp 18094 89
all 18095
imp 18096 89
imp 18097 89
imp 745 18098
imp 18099 89
imp 754 18100
imp 739 18101
all 18102
all 18103
imp 18104 89
imp 18087 18105
imp 18106 89
s 546
* 263 132
+ 18109 5
* 18108 18110
+ 132 18111
spec 18073 18112 2338
= 25 655
imp 18114 89
all 18115
imp 18116 89
imp 126 15625
spec 180 5 2338
spec 18118 263 18119
= 133 655
imp 18121 89
all 18122
imp 18123 89
imp 4387 126
imp 8445 18125
= 133 17
imp 18127 89
all 18128
imp 18129 89
imp 113 858
imp 18130 18131
all 18132
spec 130 5 2338
spec 18133 117 18134
spec 18126 263 18135
mp 8212 18136 2338
+ 15303 1
= 18138 655
imp 18139 89
all 18140
imp 18141 89
= 133 15303
imp 18143 89
all 18144
imp 18145 89
* 51 239
= 2155 18147
imp 18148 89
all 18149
imp 18150 89
+ 18147 1
= 18152 5
imp 18153 89
all 18154
imp 18155 89
imp 18156 4387
imp 18151 18157
= 1109 17
imp 18159 89
all 18160
imp 18161 89
imp 113 16212
imp 18162 18163
all 18164
spec 130 117 2338
spec 18165 3015 18166
spec 18158 263 18167
= 117 3015
spec 7742 3015 7743
= 1 15303
spec 56 117 2338
refl 3015
law 18173
subst 18171 3015 117 18172 18174
mp 18169 18170 18175
mp 18146 18168 18176
= 18152 791
imp 18178 89
all 18179
imp 18180 89
imp 4387 18181
imp 10118 18182
= 461 301
imp 18184 89
all 18185
imp 18186 89
+ 3013 1
= 18188 1381
imp 18189 89
all 18190
imp 18191 89
imp 113 18192
imp 18187 18193
all 18194
= 18188 153
imp 18196 89
all 18197
imp 18198 89
imp 113 18199
imp 721 18200
all 18201
all 18202
spec 162 51 2338
spec 18203 173 18204
spec 18195 117 18205
spec 18183 117 18206
mp 10114 18207 10127
spec 97 117 2338
mp 9135 18208 18209
mp 18142 18177 18210
mp 18124 18137 18211
mp 18117 18120 18212
mp 688 2338 18213
* 1 18110
+ 18215 132
* 18216 264
+ 18217 5
= 18112 18218
spec 18082 18216 2338
s 698
* 18221 18078
+ 239 18222
* 1 18078
+ 18224 239
* 18225 656
+ 18226 17
= 18223 18227
s 17321
* 16736 380
+ 18230 5
* 18229 18231
+ 380 18232
* 1 18231
+ 18234 380
* 18235 16737
+ 18236 5
= 18233 18237
all 18238
s 17344
* 16771 17
+ 18241 5
* 18240 18242
+ 17 18243
* 1 18242
+ 18245 17
* 18246 16772
+ 18247 5
= 18244 18248
all 18249
all 18250
spec 683 263 2338
spec 18251 132 18252
spec 18239 5 18253
spec 18228 1 18254
mp 18219 18220 18255
intro 18256
mp 18084 18214 18257
intro 18258
mp 18087 2338 18259
= 17399 18092
imp 18261 89
all 18262
imp 18263 89
* 15951 1
= 18265 5
imp 18266 89
all 18267
imp 18268 89
= 7332 15988
imp 18270 89
all 18271
imp 18272 89
imp 18273 89
imp 15987 18274
imp 18275 89
imp 18269 18276
imp 15995 18277
+ 18230 117
* 18026 18279
= 174 15997
imp 18281 89
all 18282
imp 18283 89
+ 16002 17
= 332 18285
imp 18286 89
all 18287
imp 18288 89
imp 18289 89
imp 18284 18290
imp 18291 89
* 15997 1
= 18293 5
imp 18294 89
all 18295
imp 18296 89
+ 332 5
= 18298 18285
imp 18299 89
all 18300
imp 18301 89
imp 18302 89
imp 18284 18303
imp 18304 89
imp 18297 18305
imp 18292 18306
all 18307
= 174 16520
imp 18309 89
all 18310
imp 18311 89
+ 16525 17
= 258 18313
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
imp 18312 18318
imp 18319 89
* 16520 1
= 18321 5
imp 18322 89
all 18323
imp 18324 89
+ 258 5
= 18326 18313
imp 18327 89
all 18328
imp 18329 89
imp 18330 89
imp 18312 18331
imp 18332 89
imp 18325 18333
imp 18320 18334
all 18335
all 18336
= 1040 690
imp 18338 89
all 18339
imp 18340 89
imp 18341 89
imp 688 18342
imp 18343 89
+ 1040 5
= 18345 690
imp 18346 89
all 18347
imp 18348 89
imp 18349 89
imp 688 18350
imp 18351 89
imp 702 18352
imp 18344 18353
all 18354
all 18355
all 18356
spec 716 380 2338
spec 18357 239 18358
spec 18337 5 18359
spec 18308 1 18360
spec 18278 18280 18361
mp 754 18362 2338
= 17399 18089
imp 18364 89
all 18365
imp 18366 89
* 381 342
s 18368
* 18369 132
s 18370
= 18265 18371
imp 18372 89
all 18373
imp 18374 89
* 18371 5
= 18265 18376
imp 18377 89
all 18378
imp 18379 89
imp 18375 18380
= 18293 17
imp 18382 89
all 18383
imp 18384 89
= 18293 69
imp 18386 89
all 18387
imp 18388 89
imp 18385 18389
all 18390
spec 494 18023 2338
spec 18391 18026 18392
spec 18381 18279 18393
= 7 380
imp 18395 89
all 18396
imp 18397 89
* 6 342
s 18399
* 18400 1
= 18401 18371
imp 18402 89
all 18403
imp 18404 89
imp 18398 18405
spec 18406 5 2338
mp 739 18407 2338
mp 18367 18394 18408
mp 18264 18363 18409
intro 18410
intro 18411
gen 18412
gen 18413
mp 18104 18260 18414
intro 18415
mp 18107 18113 18416
intro 18417
mp 18075 2338 18418
intro 18419
gen 18420
mp 18034 18057 18421
intro 18422
dne 18423
intro 18424
intro 18425
intro 18426
gen 18427
gen 18428
gen 18429
gen 18430
mp 778 18021 18431
intro 18432
mp 688 2338 2338
intro 18434
intro 18435
mp 696 2338 18436
intro 18437
dne 18438
mp 688 2338 18439
mp 694 2338 2338
intro 18441
intro 18442
mp 696 2338 18443
intro 18444
dne 18445
+ 380 17
= 18447 18058
imp 18448 89
all 18449
imp 18450 89
= 17321 17
imp 18452 89
all 18453
+ 16777 132
= 1472 18455
imp 18456 89
all 18457
imp 18458 89
* 8 16737
+ 18460 117
= 18447 18461
spec 18457 8 2338
* 18 16772
+ 18464 132
= 3096 18465
* 5 16737
+ 18467 117
subst 13351 380 18468 2338 13460
* 17 16772
+ 18470 132
+ 18471 1
= 18472 18465
* 16772 5
= 1 18474
refl 17321
law 18476
subst 18475 17321 17 2338 18477
subst 4303 17 17321 18478 4371
+ 18471 18474
= 18480 1
* 1 11563
+ 4703 117
+ 11564 18483
+ 5 18484
+ 12084 18485
+ 18482 18486
+ 1 18487
= 1 18465
= 18465 1
+ 11564 4703
+ 5 18491
+ 12084 18492
+ 18482 18493
+ 1 18494
+ 18495 117
+ 11584 4705
+ 17 18497
+ 7237 18498
+ 12753 18499
+ 5 18500
+ 18501 132
= 18502 1
+ 18494 117
+ 1 18504
+ 18500 132
+ 5 18506
= 18507 8
= 18506 1
+ 18493 117
+ 18482 18510
+ 18499 132
+ 12753 18512
+ 12753 1
= 18513 18514
= 18512 1
+ 18492 117
+ 12084 18517
+ 18498 132
+ 7237 18519
+ 7237 1
= 18520 18521
= 18519 1
+ 18491 117
+ 5 18524
+ 18497 132
+ 17 18526
= 18527 25
+ 18497 1
+ 4705 1
+ 11584 18530
= 18529 18531
+ 11715 5
+ 18533 1
+ 11715 8
= 18534 18535
all 18536
spec 23 11564 2338
spec 18537 4703 18538
spec 18532 117 18539
refl 18525
law 18541
subst 18528 18524 18484 18540 18542
+ 18498 1
+ 17 18529
= 18544 18545
spec 4214 18491 4215
spec 18546 117 18547
subst 18523 18525 18485 18543 18548
refl 18518
law 18550
subst 18522 18517 18485 18549 18551
+ 18499 1
+ 7237 18544
= 18553 18554
+ 4647 5
+ 18556 1
+ 4647 8
= 18557 18558
all 18559
spec 23 12084 2338
spec 18560 18492 18561
spec 18555 117 18562
subst 18516 18518 18486 18552 18563
refl 18511
law 18565
subst 18515 18510 18486 18564 18566
+ 18500 1
+ 12753 18553
= 18568 18569
+ 12759 5
+ 18571 1
+ 12759 8
= 18572 18573
all 18574
spec 23 18482 2338
spec 18575 18493 18576
spec 18570 117 18577
subst 18509 18511 18487 18567 18578
refl 18505
law 18580
subst 18508 18504 18487 18579 18581
+ 18501 1
+ 5 18568
= 18583 18584
spec 22 18494 3564
spec 18585 117 18586
subst 18503 18505 18488 18582 18587
= 18465 3447
= 18464 1
+ 11563 239
+ 51 18591
* 13 18592
+ 11555 380
+ 51 18594
* 4199 18595
= 18596 1
+ 18482 12084
+ 1 18598
+ 18599 18492
+ 12753 7237
+ 5 18601
+ 18602 18498
= 18603 1
+ 18598 18492
+ 1 18605
+ 18601 18498
+ 5 18607
= 18608 8
+ 18601 1
+ 12753 18521
= 18610 18611
spec 18575 12084 18576
spec 18612 18492 18613
refl 18606
law 18615
subst 18609 18605 18494 18614 18616
+ 18602 1
+ 5 18610
= 18618 18619
spec 22 18598 3564
spec 18620 18492 18621
subst 18604 18606 18495 18617 18622
* 1 18592
* 5 18592
+ 18624 18625
* 5 18595
* 17 18595
+ 18627 18628
= 18629 1
+ 18599 18625
+ 18602 18628
= 18632 18618
= 18628 1
* 5 18591
+ 3078 18635
* 17 18594
+ 3422 18637
= 18638 1
+ 5 18635
+ 17 18637
= 18641 25
+ 11555 1
* 17 18643
+ 11584 70
= 18644 18645
spec 4244 11563 4245
spec 18646 239 18647
refl 18640
law 18649
subst 18642 18635 18491 18648 18650
+ 1 18637
= 18638 18652
refl 18636
law 18654
subst 18653 3078 5 4234 18655
subst 18639 18640 18492 18651 18656
spec 4240 18591 4246
subst 18634 18636 18492 18657 18658
refl 18631
law 18660
subst 18633 18625 18492 18659 18661
+ 1 18628
= 18629 18663
= 18627 1
* 1 18591
+ 52 18666
* 5 18594
+ 3078 18668
= 18669 1
+ 1 18666
+ 5 18668
= 18672 8
* 5 18643
+ 12753 59
= 18674 18675
spec 73 11563 3090
spec 18676 239 18677
refl 18671
law 18679
subst 18673 18666 18598 18678 18680
+ 1 18668
= 18669 18682
refl 18667
law 18684
subst 18683 52 1 3083 18685
subst 18670 18671 18599 18681 18686
spec 3089 18591 3091
subst 18665 18667 18599 18687 18688
refl 18626
law 18690
subst 18664 18624 18599 18689 18691
subst 18630 18631 18600 18662 18692
* 4199 1
+ 59 70
= 18694 18695
spec 79 5 3523
spec 18696 18592 18697
subst 18597 18626 18600 18693 18698
subst 18597 18600 18495 18623 18699
* 13 16737
* 4199 16772
= 18702 18694
= 16772 1
+ 18591 51
+ 18594 51
= 18706 1
+ 11563 10766
+ 11555 461
+ 51 18643
= 18709 18710
+ 11586 8
+ 11586 1
+ 5 18713
= 18712 18714
all 18715
spec 34 11563 2338
spec 18716 51 18717
spec 18711 239 18718
+ 11563 2375
+ 11555 10672
= 18721 18643
refl 18720
law 18723
subst 18722 2375 10766 10797 18724
+ 18594 1
+ 11555 1109
= 18726 18727
+ 11586 5
+ 18729 1
= 18730 18712
all 18731
spec 23 11563 2338
spec 18732 239 18733
spec 18728 51 18734
subst 18707 18720 18708 18725 18735
subst 18707 18708 18592 18719 18736
s 18591
= 1 18706
+ 18591 0
s 18740
+ 18594 0
s 18742
= 18743 198
add0 18591
law 18745
refl 18741
law 18747
subst 18744 18740 18591 18746 18748
addS 18591 0
law 18750
subst 18707 18741 18738 18749 18751
refl 18705
law 18753
subst 18739 18705 18738 18752 18754
= 16772 198
= 16771 1
* 3419 239
* 10766 380
= 18759 1
+ 239 11563
spec 10795 11563 10796
+ 18147 11563
+ 7352 11555
+ 1 11555
= 18764 18765
spec 56 239 2338
refl 18763
law 18768
subst 18766 18147 239 18767 18769
= 12710 12712
spec 3038 132 3039
spec 18771 239 18772
subst 18760 18763 18761 18770 18773
subst 18760 18761 18591 18762 18774
= 16771 4678
= 301 1
spec 13152 51 13153
= 1 2375
= 2375 1
= 10801 198
add0 132
law 18782
refl 3454
law 18784
subst 18781 3453 132 18783 18785
addS 132 0
law 18787
subst 18780 3454 340 18786 18788
refl 2357
law 18790
subst 18779 2357 340 18789 18791
subst 18777 2357 3419 18778 18792
refl 16736
law 18794
subst 18776 340 3419 18793 18795
subst 18757 18758 18591 18775 18796
refl 16737
law 18798
subst 18756 16736 18591 18797 18799
subst 18704 18738 18705 18755 18800
subst 18704 18705 18592 18737 18801
refl 18701
law 18803
subst 18703 16737 18592 18802 18804
= 18464 16777
spec 18003 1 18004
refl 18460
law 18808
subst 18806 8 13 18807 18809
subst 18590 18701 18593 18805 18810
subst 18590 18593 18495 18700 18811
refl 18461
law 18813
subst 18589 18460 18495 18812 18814
subst 18490 18496 18488 18588 18815
subst 18489 18461 18488 18816 18814
+ 18485 18599
+ 4705 132
+ 11584 18819
+ 17 18820
+ 18821 18602
= 18822 1
+ 12084 18484
+ 18482 18824
+ 1 18825
+ 5 18826
+ 7237 18820
+ 12753 18828
+ 5 18829
+ 17 18830
= 18831 1
+ 5 18825
+ 1 18833
+ 17 18829
+ 5 18835
= 18836 8
= 18835 1
+ 5 18824
+ 18482 18839
+ 17 18828
+ 12753 18841
= 18842 18514
+ 17 18521
+ 7237 25
= 18844 18845
+ 5 118
= 4212 18847
all 18848
spec 34 5 2338
spec 18849 12084 18850
spec 18846 18484 18851
refl 18840
law 18853
subst 18843 18839 18486 18852 18854
+ 17 18514
+ 12753 25
= 18856 18857
spec 18849 18482 18850
spec 18858 18824 18859
subst 18838 18840 18487 18855 18860
refl 18834
law 18862
subst 18837 18833 18487 18861 18863
spec 18849 1 18850
spec 32 18825 18865
subst 18832 18834 18488 18864 18866
+ 18484 18599
+ 5 18868
+ 18820 18602
+ 17 18870
= 18871 25
= 18870 1
+ 12084 18483
+ 18482 18874
+ 1 18875
+ 11564 18876
+ 7237 18819
+ 12753 18878
+ 5 18879
+ 11584 18880
= 18881 1
+ 11564 18875
+ 1 18883
+ 11584 18879
+ 5 18885
= 18886 8
= 18885 1
+ 11564 18874
+ 18482 18889
+ 11584 18878
+ 12753 18891
= 18892 18514
+ 11584 18521
+ 11584 1
+ 7237 18895
= 18894 18896
+ 11715 1
+ 5 18898
= 18535 18899
all 18900
spec 34 11564 2338
spec 18901 12084 18902
spec 18897 18483 18903
refl 18890
law 18905
subst 18893 18889 18824 18904 18906
+ 11584 18514
+ 12753 18895
= 18908 18909
spec 18901 18482 18902
spec 18910 18874 18911
subst 18888 18890 18825 18907 18912
refl 18884
law 18914
subst 18887 18883 18825 18913 18915
+ 11584 8
+ 5 18895
= 18917 18918
spec 18901 1 18902
spec 18919 18875 18920
subst 18882 18884 18826 18916 18921
+ 18483 18599
+ 11564 18923
+ 18819 18602
+ 11584 18925
= 18926 18895
= 18925 1
+ 12084 117
+ 18482 18929
+ 1 18930
+ 4703 18931
+ 7237 132
+ 12753 18933
+ 5 18934
+ 4705 18935
= 18936 1
+ 4703 18930
+ 1 18938
+ 4705 18934
+ 5 18940
= 18941 8
= 18940 1
+ 4703 18929
+ 18482 18944
+ 4705 18933
+ 12753 18946
= 18947 18514
+ 4705 18521
+ 7237 18530
= 18949 18950
+ 7021 8
+ 5 11029
= 18952 18953
all 18954
spec 34 4703 2338
spec 18955 12084 18956
spec 18951 117 18957
refl 18945
law 18959
subst 18948 18944 18874 18958 18960
+ 4705 18514
+ 12753 18530
= 18962 18963
spec 18955 18482 18956
spec 18964 18929 18965
subst 18943 18945 18875 18961 18966
refl 18939
law 18968
subst 18942 18938 18875 18967 18969
+ 4705 8
+ 5 18530
= 18971 18972
spec 18955 1 18956
spec 18973 18930 18974
subst 18937 18939 18876 18970 18975
+ 117 18599
+ 4703 18977
+ 132 18602
+ 4705 18979
= 18980 18530
= 18979 1
+ 117 18598
+ 1 18983
+ 132 18601
+ 5 18985
= 18986 8
= 18985 1
+ 117 12084
+ 18482 18989
+ 132 7237
+ 12753 18991
= 18992 18514
spec 3448 12084 3449
refl 18990
law 18995
subst 18993 18989 18929 18994 18996
+ 132 18514
+ 12753 133
= 18998 18999
+ 239 8
+ 5 2155
= 19001 19002
all 19003
spec 34 117 2338
spec 19004 18482 19005
spec 19000 12084 19006
subst 18988 18990 18930 18997 19007
refl 18984
law 19009
subst 18987 18983 18930 19008 19010
spec 19004 1 19005
spec 3495 18598 19012
subst 18982 18984 18931 19011 19013
refl 18978
law 19015
subst 18981 18977 18931 19014 19016
+ 18819 1
+ 4705 133
= 19018 19019
+ 7021 5
+ 19021 1
= 19022 18952
all 19023
spec 23 4703 2338
spec 19024 117 19025
spec 19020 18599 19026
subst 18928 18978 18932 19017 19027
subst 18928 18932 18876 18976 19028
refl 18924
law 19030
subst 18927 18923 18876 19029 19031
+ 18820 1
+ 11584 19018
= 19033 19034
spec 18537 18483 18538
spec 19035 18599 19036
subst 18873 18924 18877 19032 19037
subst 18873 18877 18826 18922 19038
refl 18869
law 19040
subst 18872 18868 18826 19039 19041
+ 18821 1
+ 17 19033
= 19043 19044
spec 4214 18484 4215
spec 19045 18599 19046
subst 18823 18869 18827 19042 19047
subst 18823 18827 18488 18867 19048
+ 18485 17321
+ 18821 18474
= 19051 19043
= 18474 1
* 18592 1
* 18595 5
= 19055 1
* 18591 1
+ 55 19057
* 18594 5
+ 243 19059
= 19060 1
+ 1 19057
+ 5 19059
= 19063 8
= 19059 1
* 11563 1
+ 19066 7611
* 11555 5
+ 19068 7244
= 19069 1
+ 18482 7611
+ 12753 7244
= 19072 18514
refl 19071
law 19074
subst 19073 7611 12084 12096 19075
= 19069 7890
= 19068 1
* 132 12084
* 239 7237
= 19080 1
* 3513 239
* 4703 1
* 5 7611
= 19083 19084
spec 85 132 12089
spec 19085 239 19086
* 3437 239
* 4716 380
= 19089 4678
= 7611 12084
spec 66 132 2338
spec 19091 1 19092
refl 19088
law 19094
subst 19090 3437 3513 19093 19095
= 1 19089
spec 12442 1 12443
spec 12040 239 19098
subst 19097 19088 19079 19099 19095
subst 19081 19088 19082 19096 19100
subst 19081 19082 18482 19087 19101
* 132 7611
* 239 7244
= 19104 7611
refl 19103
law 19106
subst 19105 7611 12084 12096 19107
spec 12919 1 12920
subst 19078 19103 19079 19108 19109
subst 19078 19079 18482 19102 19110
refl 19067
law 19112
subst 19077 19066 18482 19111 19113
subst 19070 19071 18598 19076 19114
* 18594 1
+ 12917 4662
= 19116 19117
* 18729 1
+ 12943 59
= 19119 19120
all 19121
spec 80 11563 2338
spec 19122 239 19123
spec 19118 1 19124
subst 19065 19067 18598 19115 19125
refl 19062
law 19127
subst 19064 19057 18598 19126 19128
+ 1 19059
= 19060 19130
refl 19058
law 19132
subst 19131 55 1 3141 19133
subst 19061 19062 18599 19129 19134
* 18595 1
+ 55 19116
= 19136 19137
spec 3038 18591 3039
spec 19138 1 19139
subst 19056 19058 18599 19135 19140
= 18474 64
subst 19142 16737 18592 18802 18477
subst 19053 19054 18599 19141 19143
refl 19050
law 19145
subst 19052 17321 18599 19144 19146
+ 1 18474
= 18480 19148
= 18471 1
= 18471 3447
= 18470 1
= 18470 70
refl 18467
law 19154
subst 19153 16737 18592 18802 19155
subst 19152 18625 18492 18659 19156
refl 18468
law 19158
subst 19151 18467 18492 19157 19159
subst 19150 18517 18485 18549 19160
+ 18468 17321
refl 19162
law 19163
subst 19149 18468 18485 19161 19164
subst 18481 19050 18818 19147 19165
subst 18481 18818 18488 19049 19166
subst 18481 18488 18461 18817 19167
subst 18473 17321 17 18479 19168
subst 18466 18468 380 18469 19169
mp 18462 18463 19170
intro 19171
mp 18459 2338 19172
intro 19173
gen 19174
mp 18454 2338 19175
intro 19176
dne 19177
mp 18451 2338 19178
intro 19179
gen 19180
mp 693 18446 19181
intro 19182
dne 19183
mp 707 18440 19184
intro 19185
intro 19186
intro 19187
gen 19188
gen 19189
gen 19190
gen 19191
gen 19192
mp 717 18433 19193
intro 19194
+ 3510 17
* 888 19196
+ 117 19197
= 19198 1
* 1 2347
* 117 117
* 17 19201
* 1 19202
+ 5 3409
+ 19203 19204
+ 19200 19205
+ 11551 19206
+ 64 19207
* 5 19196
+ 19209 117
* 19210 340
+ 19211 17
= 1 19212
= 19212 1
+ 19203 3409
+ 19200 19215
+ 11551 19216
+ 64 19217
+ 19218 5
* 5 2359
* 132 132
* 117 19221
* 5 19222
+ 117 2359
+ 19223 19224
+ 19220 19225
+ 11593 19226
+ 2392 19227
+ 19228 17
= 19229 1
+ 19217 5
+ 64 19231
+ 19227 17
+ 2392 19233
= 19234 12294
= 19233 1
+ 19216 5
+ 11551 19237
+ 19226 17
+ 11593 19239
= 19240 11622
= 19239 1
+ 19215 5
+ 19200 19243
+ 19225 17
+ 19220 19245
+ 19220 1
= 19246 19247
= 19245 1
+ 3409 5
+ 19203 19250
+ 19224 17
+ 19223 19252
+ 19223 1
= 19253 19254
= 19252 1
+ 5 2347
+ 17 19257
+ 117 25
+ 17 118
= 19259 19260
spec 3496 5 3497
spec 19261 2347 19262
+ 17 12277
+ 2359 17
+ 117 19265
= 19266 118
+ 2359 1
= 19268 3426
spec 15 2347 2338
spec 19269 5 19270
refl 19264
law 19272
subst 19267 12277 19257 19271 19273
+ 19224 1
+ 117 19268
= 19275 19276
spec 11056 2347 11057
spec 19277 5 19278
subst 19256 19264 19258 19274 19279
subst 19256 19258 19204 19263 19280
refl 19251
law 19282
subst 19255 19250 19204 19281 19283
+ 19225 1
+ 19223 19275
= 19285 19286
* 239 239
* 132 19288
* 17 19289
+ 19290 5
+ 19291 1
+ 19290 8
= 19292 19293
all 19294
spec 23 19203 2338
spec 19295 3409 19296
spec 19287 5 19297
subst 19249 19251 19205 19284 19298
refl 19244
law 19300
subst 19248 19243 19205 19299 19301
+ 19226 1
+ 19220 19285
= 19303 19304
* 17 11563
+ 19306 5
+ 19307 1
+ 19306 8
= 19308 19309
all 19310
spec 23 19200 2338
spec 19311 19215 19312
spec 19305 5 19313
subst 19242 19244 19206 19302 19314
refl 19238
law 19316
subst 19241 19237 19206 19315 19317
+ 19227 1
+ 11593 19303
= 19319 19320
spec 11995 19216 11996
spec 19321 5 19322
subst 19236 19238 19207 19318 19323
refl 19232
law 19325
subst 19235 19231 19207 19324 19326
+ 19228 1
+ 2392 19319
= 19328 19329
spec 13172 19217 13173
spec 19330 5 19331
subst 19230 19232 19208 19327 19332
= 19212 42
= 19211 1
+ 19200 17
+ 64 19336
* 19337 3074
+ 19220 117
+ 2392 19339
* 19340 3419
= 19341 1
+ 64 11551
+ 19343 19216
+ 2392 11593
+ 19345 1
+ 2392 11622
= 19346 19347
spec 13172 11551 13173
spec 19348 19216 19349
* 64 3074
* 19336 3074
+ 19351 19352
* 2392 3419
* 19339 3419
+ 19354 19355
= 19356 1
+ 19343 19352
+ 19345 19355
= 19359 19346
= 19355 1
+ 19200 19203
+ 19362 3409
+ 19220 19223
+ 19364 1
+ 19220 19254
= 19365 19366
spec 19311 19203 19312
spec 19367 3409 19368
* 19200 3074
+ 19370 3418
* 19220 3419
+ 19372 3420
= 19373 1
+ 19362 3418
+ 19364 3420
= 19376 19365
refl 19375
law 19378
subst 19377 3418 3409 3444 19379
= 19373 4228
= 19372 1
* 19200 51
* 19200 117
+ 19383 19384
* 19220 51
* 19220 132
+ 19386 19387
= 19388 1
+ 19200 19384
+ 19220 19387
= 19391 19247
= 19387 1
* 2347 117
* 1 19394
* 2359 132
* 5 19396
= 19397 59
* 117 3437
= 4976 19399
spec 4668 117 4669
spec 19400 117 19401
refl 19395
law 19403
subst 19398 19394 19202 19402 19404
* 19220 1
* 5 4976
= 19406 19407
spec 85 2347 12089
spec 19408 117 19409
subst 19393 19395 19203 19405 19410
refl 19390
law 19412
subst 19392 19384 19203 19411 19413
+ 1 19387
= 19388 19415
spec 53 19200 2338
refl 19385
law 19418
subst 19416 19383 19200 19417 19419
subst 19389 19390 19362 19414 19420
* 19220 461
+ 19386 19406
= 19422 19423
* 19306 8
* 19306 5
* 19306 1
+ 19426 19427
= 19425 19428
all 19429
spec 74 19200 2338
spec 19430 51 19431
spec 19424 117 19432
subst 19382 19385 19362 19421 19433
refl 19371
law 19435
subst 19381 19370 19362 19434 19436
subst 19374 19375 19363 19380 19437
* 19339 1
+ 19406 483
= 19439 19440
* 19307 1
+ 19427 59
= 19442 19443
all 19444
spec 80 19200 2338
spec 19445 17 19446
spec 19441 3074 19447
subst 19361 19371 19363 19438 19448
subst 19361 19363 19216 19369 19449
refl 19358
law 19451
subst 19360 19352 19216 19450 19452
+ 1 19355
= 19356 19454
= 19354 1
* 64 51
+ 19457 12224
* 2392 51
+ 19459 12227
= 19460 1
+ 64 12224
+ 2392 12227
= 19463 12294
refl 19462
law 19465
subst 19464 12224 11551 12269 19466
+ 1 12227
= 19460 19468
spec 53 64 2338
refl 19458
law 19471
subst 19469 19457 64 19470 19472
subst 19461 19462 19343 19467 19473
* 2392 461
+ 19459 12265
= 19475 19476
spec 13133 51 13134
spec 19477 117 19478
subst 19456 19458 19343 19474 19479
refl 19353
law 19481
subst 19455 19351 19343 19480 19482
subst 19357 19358 19344 19453 19483
* 19340 1
+ 12265 19439
= 19485 19486
spec 12281 19336 12282
spec 19487 3074 19488
subst 19342 19353 19344 19484 19489
subst 19342 19344 19218 19350 19490
* 19337 378
* 19340 340
= 19493 19485
refl 19492
law 19495
subst 19494 378 3074 3467 19496
= 19211 3751
= 19210 1
+ 64 19200
+ 19500 17
+ 2392 19220
+ 19502 1
+ 2392 19247
= 19503 19504
spec 13172 19200 13173
spec 19505 17 19506
= 19210 3096
= 19209 1
* 1 19257
* 5 25
+ 2392 59
= 19511 19512
spec 73 5 3090
spec 19513 2347 19514
= 19209 59
= 19196 1
= 19196 42
refl 673
law 19519
subst 19518 577 2347 3516 19520
subst 19517 12277 19257 19271 19521
refl 676
law 19523
subst 19516 673 19257 19522 19524
subst 19509 19510 19500 19515 19525
refl 677
law 19527
subst 19508 676 19500 19526 19528
subst 19499 19501 19337 19507 19529
refl 678
law 19531
subst 19498 677 19337 19530 19532
subst 19335 19492 19338 19497 19533
subst 19335 19338 19218 19491 19534
refl 679
law 19536
subst 19334 678 19218 19535 19537
subst 19214 19219 19208 19333 19538
subst 19213 679 19208 19539 19537
+ 19203 19257
+ 19200 19541
+ 11551 19542
+ 64 19543
+ 17 19544
+ 17 2359
+ 19223 19546
+ 19220 19547
+ 11593 19548
+ 2392 19549
+ 117 19550
= 19551 1
+ 17 19543
+ 64 19553
+ 117 19549
+ 2392 19555
= 19556 12294
= 19555 1
+ 17 19542
+ 11551 19559
+ 117 19548
+ 11593 19561
= 19562 11622
= 19561 1
+ 17 19541
+ 19200 19565
+ 117 19547
+ 19220 19567
= 19568 19247
= 19567 1
+ 19203 19258
+ 117 19546
+ 19223 19572
= 19573 19254
refl 19571
law 19575
subst 19574 19258 19204 19263 19576
+ 117 19254
+ 19223 118
= 19578 19579
spec 3496 19203 3497
spec 19580 19257 19581
subst 19570 19571 19205 19577 19582
refl 19566
law 19584
subst 19569 19565 19205 19583 19585
+ 117 19247
+ 19220 118
= 19587 19588
spec 3496 19200 3497
spec 19589 19541 19590
subst 19564 19566 19206 19586 19591
refl 19560
law 19593
subst 19563 19559 19206 19592 19594
+ 117 11622
+ 11593 118
= 19596 19597
spec 3496 11551 3497
spec 19598 19542 19599
subst 19558 19560 19207 19595 19600
refl 19554
law 19602
subst 19557 19553 19207 19601 19603
+ 117 12294
+ 2392 118
= 19605 19606
spec 3496 64 3497
spec 19607 19543 19608
subst 19552 19554 19208 19604 19609
= 19198 118
= 19197 1
+ 1 3043
+ 51 19613
* 19614 19257
+ 5 11561
+ 51 19616
* 19617 19546
= 19618 1
+ 11551 19362
+ 64 19620
+ 19257 19621
+ 11593 19364
+ 2392 19623
+ 19546 19624
= 19625 1
+ 19203 2347
+ 19200 19627
+ 11551 19628
+ 64 19629
+ 5 19630
+ 19223 2359
+ 19220 19632
+ 11593 19633
+ 2392 19634
+ 17 19635
= 19636 1
+ 5 19629
+ 64 19638
+ 17 19634
+ 2392 19640
= 19641 12294
= 19640 1
+ 5 19628
+ 11551 19644
+ 17 19633
+ 11593 19646
= 19647 11622
= 19646 1
+ 5 19627
+ 19200 19650
+ 17 19632
+ 19220 19652
= 19653 19247
+ 17 19254
+ 19223 25
= 19655 19656
spec 18849 19203 18850
spec 19657 2347 19658
refl 19651
law 19660
subst 19654 19650 19541 19659 19661
+ 17 19247
+ 19220 25
= 19663 19664
spec 18849 19200 18850
spec 19665 19627 19666
subst 19649 19651 19542 19662 19667
refl 19645
law 19669
subst 19648 19644 19542 19668 19670
+ 17 11622
+ 11593 25
= 19672 19673
spec 18849 11551 18850
spec 19674 19628 19675
subst 19643 19645 19543 19671 19676
refl 19639
law 19678
subst 19642 19638 19543 19677 19679
+ 17 12294
+ 2392 25
= 19681 19682
spec 18849 64 18850
spec 19683 19629 19684
subst 19637 19639 19544 19680 19685
+ 2347 19621
+ 5 19687
+ 2359 19624
+ 17 19689
= 19690 25
= 19689 1
+ 2347 19620
+ 64 19693
+ 2359 19623
+ 2392 19695
= 19696 12294
= 19695 1
+ 2347 19362
+ 11551 19699
+ 2359 19364
+ 11593 19701
= 19702 11622
= 19701 1
+ 2347 19203
+ 19200 19705
+ 2359 19223
+ 19220 19707
= 19708 19247
spec 19269 19203 19270
refl 19706
law 19711
subst 19709 19705 19627 19710 19712
+ 2359 19247
+ 19220 19268
= 19714 19715
+ 11563 8
+ 11563 1
+ 5 19718
= 19717 19719
all 19720
spec 34 2347 2338
spec 19721 19200 19722
spec 19716 19203 19723
subst 19704 19706 19628 19713 19724
refl 19700
law 19726
subst 19703 19699 19628 19725 19727
+ 2359 11622
+ 11593 19268
= 19729 19730
spec 19721 11551 19722
spec 19731 19362 19732
subst 19698 19700 19629 19728 19733
refl 19694
law 19735
subst 19697 19693 19629 19734 19736
+ 2359 12294
+ 2392 19268
= 19738 19739
spec 19721 64 19722
spec 19740 19620 19741
subst 19692 19694 19630 19737 19742
refl 19688
law 19744
subst 19691 19687 19630 19743 19745
+ 19546 1
+ 17 19268
= 19747 19748
spec 4214 2347 4215
spec 19749 19621 19750
subst 19626 19688 19631 19746 19751
subst 19626 19631 19544 19686 19752
* 51 19257
* 19613 19257
+ 19754 19755
* 51 19546
* 19616 19546
+ 19757 19758
= 19759 1
+ 19257 19755
+ 19546 19758
= 19762 19747
= 19758 1
+ 11551 19203
+ 19500 19765
+ 11593 19223
+ 19502 19767
= 19768 1
+ 19200 19765
+ 64 19770
+ 19220 19767
+ 2392 19772
= 19773 12294
+ 19220 11622
+ 11593 19247
= 19775 19776
+ 19306 1
+ 5 19778
= 19309 19779
all 19780
spec 34 19200 2338
spec 19781 11551 19782
spec 19777 19203 19783
refl 19771
law 19785
subst 19774 19770 19620 19784 19786
spec 19505 19765 19506
subst 19769 19771 19621 19787 19788
* 3043 19257
+ 19510 19790
* 5 19546
* 11561 19546
+ 19792 19793
= 19794 1
+ 19500 19790
+ 19502 19793
= 19797 19503
= 19793 1
* 3043 5
* 3043 2347
+ 19800 19801
* 11561 17
* 11561 2359
+ 19803 19804
= 19805 1
+ 11551 19801
+ 11593 19804
= 19808 11622
= 19804 1
* 117 2347
* 1 19811
* 132 2359
* 5 19813
= 19814 59
= 19813 1
* 577 117
* 3510 132
= 19818 3513
refl 19817
law 19820
subst 19819 577 2347 3516 19821
= 1 19818
* 3510 1
* 132 483
= 19824 19825
spec 12041 17 12042
spec 19826 117 19827
subst 19823 19817 19811 19828 19821
subst 19816 19817 19394 19822 19829
subst 19816 19394 19202 19402 19830
refl 19812
law 19832
subst 19815 19811 19202 19831 19833
* 11561 1
* 5 3437
= 19835 19836
spec 85 117 12089
spec 19837 2347 19838
subst 19810 19812 19203 19834 19839
refl 19807
law 19841
subst 19809 19801 19203 19840 19842
+ 1 19804
= 19805 19844
= 19803 1
* 1 153
* 5 151
= 19848 59
spec 3514 5 3515
refl 19847
law 19851
subst 19849 153 3079 19850 19852
spec 19837 5 19838
subst 19846 19847 11551 19853 19854
refl 19802
law 19856
subst 19845 19800 11551 19855 19857
subst 19806 19807 19765 19843 19858
* 11561 25
+ 19803 19835
= 19860 19861
* 4618 8
* 4618 5
* 4618 1
+ 19864 19865
= 19863 19866
all 19867
spec 74 3043 2338
spec 19868 5 19869
spec 19862 2347 19870
subst 19799 19802 19765 19859 19871
refl 19796
law 19873
subst 19798 19790 19765 19872 19874
+ 1 19793
= 19794 19876
refl 19791
law 19878
subst 19877 19510 19500 19515 19879
subst 19795 19796 19766 19875 19880
* 19616 1
+ 59 19835
= 19882 19883
spec 79 3043 3523
spec 19884 19257 19885
subst 19764 19791 19766 19881 19886
subst 19764 19766 19621 19789 19887
refl 19761
law 19889
subst 19763 19755 19621 19888 19890
+ 1 19758
= 19759 19892
= 19757 1
* 51 2347
+ 243 19895
* 51 2359
+ 3013 19897
= 19898 1
+ 5 19895
+ 17 19897
= 19901 25
spec 56 2347 2338
refl 19900
law 19904
subst 19902 19895 2347 19903 19905
+ 1 19897
= 19898 19907
refl 19896
law 19909
subst 19908 243 5 3193 19910
subst 19899 19900 19257 19906 19911
* 51 25
+ 3013 55
= 19913 19914
spec 12203 5 12204
spec 19915 2347 19916
subst 19894 19896 19257 19912 19917
refl 19756
law 19919
subst 19893 19754 19257 19918 19920
subst 19760 19761 19622 19891 19921
* 19617 1
+ 55 19882
= 19923 19924
spec 3038 19613 3039
spec 19925 19257 19926
subst 19619 19756 19622 19922 19927
subst 19619 19622 19544 19753 19928
* 19614 673
* 19617 19196
= 19931 19923
refl 19930
law 19933
subst 19932 673 19257 19522 19934
* 1 19196
= 19197 19936
= 888 1
+ 19613 51
+ 19616 51
= 19940 1
+ 51 3043
+ 1 19942
spec 3552 3043 3554
+ 3043 51
+ 1 19945
+ 11561 51
+ 5 19947
= 19948 8
+ 11561 1
+ 1 11561
= 19950 19951
spec 15 3043 2338
spec 19952 51 19953
refl 19946
law 19955
subst 19949 19945 19942 19954 19956
+ 19616 1
+ 5 19950
= 19958 19959
spec 22 3043 3564
spec 19960 51 19961
subst 19941 19946 19943 19957 19962
subst 19941 19943 19614 19944 19963
s 19613
= 1 19940
+ 19613 0
s 19967
+ 19616 0
s 19969
= 19970 198
add0 19613
law 19972
refl 19968
law 19974
subst 19971 19967 19613 19973 19975
addS 19613 0
law 19977
subst 19941 19968 19965 19976 19978
refl 19939
law 19980
subst 19966 19939 19965 19979 19981
= 888 198
= 791 1
* 3419 5
= 19985 1
+ 243 3436
= 19987 1
+ 1 483
+ 5 3436
= 19990 8
spec 3514 1 3515
refl 19989
law 19993
subst 19991 483 3043 19992 19994
+ 1 3436
= 19987 19996
refl 3147
law 19998
subst 19997 55 1 3141 19999
subst 19988 19989 19613 19995 20000
* 3419 1
+ 55 3437
= 20002 20003
spec 3038 117 3039
spec 20004 1 20005
subst 19986 3147 19613 20001 20006
= 791 64
refl 532
law 20009
subst 20008 378 3074 3467 20010
subst 19984 3146 19613 20007 20011
refl 672
law 20013
subst 19983 532 19613 20012 20014
subst 19938 19965 19939 19982 20015
subst 19938 19939 19614 19964 20016
refl 674
law 20018
subst 19937 672 19614 20017 20019
subst 19612 19930 19615 19935 20020
subst 19612 19615 19544 19929 20021
refl 675
law 20023
subst 19611 674 19544 20022 20024
subst 19199 19545 19208 19610 20025
subst 19199 19208 679 19540 20026
gen 20027
gen 20028
gen 20029
gen 20030
mp 684 19195 20031
intro 20032
imp 651 18030
all 20034
imp 20035 89
all 20036
imp 20037 89
imp 209 20038
all 20039
spec 20039 1 2338
spec 97 1 2338
mp 97 20041 20042
intro 20043
imp 531 18030
all 20045
imp 20046 89
all 20047
imp 20048 89
imp 607 20049
imp 20039 20050
all 20051
imp 1235 662
all 20053
imp 20054 89
all 20055
imp 20056 89
imp 102 20057
ind 20039
* 6 117
s 20060
* 20061 1
* 264 0
s 20063
= 20062 20064
imp 20065 89
all 20066
imp 20067 89
imp 1235 20068
all 20069
spec 20055 0 2338
spec 186 1 2338
imp 102 191
imp 445 20073
imp 113 14176
imp 1736 20075
all 20076
spec 130 198 2338
spec 20077 0 20078
spec 20074 1 20079
mp 1235 20080 2338
mp 102 20081 7967
mp 185 20072 20082
intro 20083
dne 20084
intro 20085
gen 20086
mp 20070 20071 20087
intro 20088
intro 20089
mp 20058 20059 20090
spec 17280 5 17281
mp 107 20092 17283
mp 607 20093 2338
mp 209 2338 20094
* 16772 17
s 20096
= 18040 20097
imp 20098 89
all 20099
imp 20100 89
imp 9336 20101
all 20102
imp 20103 89
all 20104
imp 20105 89
* 612 5
= 20107 18229
imp 20108 89
all 20109
imp 20110 89
imp 20111 89
all 20112
* 741 5
= 20114 18240
imp 20115 89
all 20116
imp 20117 89
imp 20118 89
all 20119
imp 20120 89
imp 9299 20121
imp 9135 20122
imp 16770 20123
imp 16763 20124
imp 3394 16820
imp 474 20126
all 20127
* 907 5
s 18265
= 20129 20130
imp 20131 89
all 20132
imp 20133 89
imp 20134 89
all 20135
imp 20136 89
imp 607 20137
imp 3229 20138
imp 20128 20139
imp 16816 20140
all 20141
= 461 342
imp 20143 89
all 20144
imp 20145 89
= 59 303
imp 20147 89
all 20148
imp 20149 89
imp 592 20150
imp 474 20151
all 20152
* 939 5
* 16071 1
s 20155
= 20154 20156
imp 20157 89
all 20158
imp 20159 89
imp 20160 89
all 20161
imp 20162 89
imp 607 20163
imp 603 20164
imp 20153 20165
imp 20146 20166
all 20167
all 20168
spec 628 117 2338
spec 20169 17 20170
spec 20142 17 20171
spec 20125 5 20172
mp 588 20173 2338
mp 599 20174 2338
spec 97 17 2338
mp 9079 20175 20176
mp 960 20177 2338
= 7 301
imp 20179 89
all 20180
imp 20181 89
* 18369 17
s 20183
= 18401 20184
imp 20185 89
all 20186
imp 20187 89
imp 20182 20188
all 20189
imp 20190 89
all 20191
imp 20192 89
= 7 381
imp 20194 89
all 20195
imp 20196 89
* 17033 1
* 17064 17
s 20199
= 20198 20200
imp 20201 89
all 20202
imp 20203 89
imp 20197 20204
all 20205
imp 20206 89
all 20207
imp 20208 89
* 132 20184
+ 20210 17
* 18369 20211
s 20212
= 18401 20213
imp 20214 89
all 20215
imp 20216 89
imp 20182 20217
all 20218
* 17 18229
+ 20220 1
spec 20207 20221 2338
* 939 1
= 20223 5
imp 20224 89
all 20225
imp 20226 89
s 18474
* 18089 20228
* 117 20228
+ 20230 5
* 16772 20231
s 20232
= 1 20213
* 18369 1
s 20235
* 132 20236
+ 20237 1
* 18369 20238
s 20239
* 18371 20236
= 20240 20241
* 17064 1
s 20243
* 5 20244
+ 20245 1
* 17064 20246
s 20247
* 17064 5
s 20249
* 20250 20244
= 20248 20251
all 20252
spec 639 16772 2338
spec 20253 117 20254
spec 20242 5 20255
refl 20233
law 20257
subst 20234 20233 20229 20256 20258
imp 8433 89
* 18371 20184
= 18401 20261
imp 20262 89
all 20263
imp 20264 89
* 17064 239
s 20266
= 20223 20267
imp 20268 89
all 20269
imp 20270 89
* 20267 5
= 20223 20272
imp 20273 89
all 20274
imp 20275 89
imp 20271 20276
= 18321 17
imp 20278 89
all 20279
imp 20280 89
= 18321 69
imp 20282 89
all 20283
imp 20284 89
imp 20281 20285
all 20286
* 198 380
s 20288
spec 494 20289 2338
spec 20287 18089 20290
spec 20277 20228 20291
= 7 239
imp 20293 89
all 20294
imp 20295 89
= 20198 20267
imp 20297 89
all 20298
imp 20299 89
imp 18398 20300
spec 20301 1 2338
spec 214 132 17981
spec 497 1 2338
spec 496 132 20304
mp 20182 20305 2338
mp 4450 20303 20306
mp 20260 20307 2338
mp 20296 20302 20308
mp 18405 20292 20309
mp 20265 2338 20310
intro 20311
* 17064 117
s 20313
* 20267 20314
= 20198 20315
imp 20316 89
all 20317
imp 20318 89
subst 7491 1 132 2338 7564
* 381 303
s 20321
* 20322 1
= 20323 5
imp 20324 89
all 20325
imp 20326 89
* 20228 18089
= 1 20261
* 18371 1
* 1 18371
= 20330 20331
spec 66 18089 2338
spec 20332 20228 20333
refl 20229
law 20335
subst 20329 20229 20328 20334 20336
* 16041 1
= 20338 20184
imp 20339 89
all 20340
imp 20341 89
= 20323 20314
imp 20343 89
all 20344
imp 20345 89
* 20314 5
= 20323 20347
imp 20348 89
all 20349
imp 20350 89
imp 20346 20351
* 343 332
s 20353
* 20354 1
= 20355 17
imp 20356 89
all 20357
imp 20358 89
= 20355 69
imp 20360 89
all 20361
imp 20362 89
imp 20359 20363
all 20364
spec 494 16012 2338
spec 20365 20228 20366
spec 20352 18089 20367
* 16012 17
= 20369 20228
spec 20340 17 2338
mp 20370 20371 2338
intro 20372
mp 20342 20368 20373
subst 20327 20328 20229 20337 20374
subst 20319 132 1 20320 20375
mp 20265 2338 20376
intro 20377
mp 20260 20312 20378
intro 20379
dne 20380
subst 20227 20229 20233 20259 20381
intro 20382
gen 20383
mp 20219 20222 20384
intro 20385
mp 20209 2338 20386
intro 20387
gen 20388
mp 20110 2338 20389
intro 20390
dne 20391
mp 20193 2338 20392
intro 20393
gen 20394
mp 20113 20178 20395
intro 20396
dne 20397
mp 20106 2338 20398
intro 20399
gen 20400
mp 20037 20095 20401
intro 20402
dne 20403
intro 20404
intro 20405
gen 20406
mp 20052 20091 20407
mp 20040 20044 20408
intro 20409
intro 20410
gen 20411
gen 20412
mp 671 20033 20413
intro 20414
s 153
* 17 20416
+ 20417 5
* 117 20418
s 20419
= 20420 1
* 17 17
* 5 20422
* 1 20423
+ 3068 2392
+ 20424 20425
+ 51 20426
s 577
* 20428 20416
= 1 20429
= 20429 1
+ 51 2392
+ 51 3068
* 20432 20433
+ 51 2347
+ 51 3079
* 20435 20436
= 20437 1
+ 20424 2392
+ 20433 20439
* 5 19202
+ 20441 2347
+ 20436 20442
= 20443 1
+ 3068 20439
+ 51 20445
+ 3079 20442
+ 51 20447
= 20448 461
+ 20441 1
+ 3079 20450
+ 20441 3415
= 20451 20452
+ 4206 8
+ 5 4209
= 20454 20455
all 20456
spec 34 3068 2338
spec 20457 20424 20458
spec 20453 2392 20459
refl 20446
law 20461
subst 20449 20445 20426 20460 20462
+ 20436 1
+ 51 3415
= 20464 20465
spec 6082 3068 6083
spec 20466 20439 20467
subst 20444 20446 20427 20463 20468
* 51 20433
* 2392 20433
+ 20470 20471
* 51 20436
* 2347 20436
+ 20473 20474
= 20475 1
+ 20433 20471
+ 20436 20474
= 20478 20464
= 20474 1
+ 2392 20424
spec 3172 20424 3173
* 2392 3068
+ 19459 20483
* 2347 51
* 2347 3079
+ 20485 20486
= 20487 1
+ 2392 20483
+ 2347 20486
= 20490 3170
= 20486 1
* 1 20422
* 5 20493
* 5 19201
* 17 20495
= 20496 1
* 64 20422
spec 12267 20422 12268
* 59 20422
* 69 19201
* 1 19201
= 20501 20502
refl 20500
law 20504
subst 20503 59 64 12304 20505
= 1 20501
spec 84 20422 12309
subst 20507 20500 20494 20508 20505
subst 20497 20500 20498 20506 20509
subst 20497 20498 20424 20499 20510
* 17 3068
* 5 20512
* 117 3079
* 17 20514
= 20515 70
= 20514 1
* 3068 17
* 3079 1
* 5 483
= 20519 20520
spec 85 17 12089
spec 20521 17 20522
* 70 17
* 153 117
= 20525 3043
refl 20524
law 20527
subst 20526 70 3068 3135 20528
= 1 20525
spec 4668 1 4669
spec 4711 17 20531
subst 20530 20524 20512 20532 20528
subst 20517 20524 20518 20529 20533
subst 20517 20518 20493 20523 20534
refl 20513
law 20536
subst 20516 20512 20493 20535 20537
spec 4965 3068 4966
subst 20492 20513 20494 20538 20539
subst 20492 20494 20424 20511 20540
refl 20489
law 20542
subst 20491 20483 20424 20541 20543
+ 1 20486
= 20487 20545
spec 53 2392 2338
refl 20484
law 20548
subst 20546 19459 2392 20547 20549
subst 20488 20489 20481 20544 20550
* 2347 461
+ 20485 4963
= 20552 20553
* 2359 8
* 2359 5
+ 20556 4976
= 20555 20557
all 20558
spec 74 2392 2338
spec 20559 51 20560
spec 20554 3068 20561
subst 20480 20484 20481 20551 20562
subst 20480 20481 20439 20482 20563
refl 20477
law 20565
subst 20479 20471 20439 20564 20566
+ 1 20474
= 20475 20568
= 20473 1
* 51 51
* 51 3068
+ 20571 20572
* 51 3079
+ 20571 20574
= 20575 1
+ 51 20572
+ 51 20574
= 20578 461
spec 56 3068 2338
refl 20577
law 20581
subst 20579 20572 3068 20580 20582
+ 1 20574
= 20575 20584
spec 56 51 2338
refl 20573
law 20587
subst 20585 20571 51 20586 20588
subst 20576 20577 20433 20583 20589
* 51 461
+ 20571 55
= 20591 20592
spec 12203 51 12204
spec 20593 3068 20594
subst 20570 20573 20433 20590 20595
refl 20472
law 20597
subst 20569 20470 20433 20596 20598
subst 20476 20477 20440 20567 20599
* 20435 1
+ 55 4963
= 20601 20602
spec 3038 2392 3039
spec 20603 20433 20604
subst 20438 20472 20440 20600 20605
subst 20438 20440 20427 20469 20606
* 20432 630
* 20435 20416
= 20609 20601
= 20416 1
+ 3068 51
= 3415 3081
spec 15 3068 2338
spec 20613 51 20614
s 3068
+ 3079 51
= 1 20617
= 20617 1
+ 3068 0
s 20620
+ 3079 0
s 20622
= 20623 198
add0 3068
law 20625
refl 20621
law 20627
subst 20624 20620 3068 20626 20628
addS 3068 0
law 20630
subst 20619 20621 20616 20629 20631
refl 20612
law 20633
subst 20618 20612 20616 20632 20634
= 20416 198
refl 630
law 20637
subst 20636 70 3068 3135 20638
subst 20611 20616 20612 20635 20639
subst 20611 20612 20433 20615 20640
refl 20608
law 20642
subst 20610 630 20433 20641 20643
* 1 20416
= 20429 20645
= 20428 1
+ 2392 51
spec 3172 51 3173
s 2392
+ 2347 51
= 1 20651
= 20651 1
+ 2392 0
s 20654
+ 2347 0
s 20656
= 20657 198
add0 2392
law 20659
refl 20655
law 20661
subst 20658 20654 2392 20660 20662
addS 2392 0
law 20664
subst 20653 20655 20650 20663 20665
refl 20648
law 20667
subst 20652 20648 20650 20666 20668
= 20428 198
refl 635
law 20671
subst 20670 69 2392 3187 20672
subst 20647 20650 20648 20669 20673
subst 20647 20648 20432 20649 20674
refl 636
law 20676
subst 20646 635 20432 20675 20677
subst 20431 20608 20434 20644 20678
subst 20431 20434 20427 20607 20679
subst 20430 636 20427 20680 20677
+ 20426 51
+ 3079 2347
+ 20441 20683
+ 20684 51
= 20685 1
+ 51 20425
+ 20424 20687
+ 20441 461
+ 51 20450
= 20689 20690
* 17 19222
+ 20692 8
+ 20692 1
+ 5 20694
= 20693 20695
all 20696
spec 34 20424 2338
spec 20697 51 20698
spec 20691 20425 20699
+ 20425 51
+ 20424 20701
+ 20683 51
+ 20441 20703
= 20704 20450
= 20703 1
+ 3068 20432
+ 3079 461
= 20708 20465
spec 20457 51 20458
spec 20709 2392 20710
+ 3068 20648
+ 3079 20651
= 20713 3415
refl 20712
law 20715
subst 20714 20648 20432 20649 20716
+ 20683 1
+ 3079 3170
= 20718 20719
+ 4206 5
+ 20721 1
= 20722 20454
all 20723
spec 23 3068 2338
spec 20724 2392 20725
spec 20720 51 20726
subst 20706 20712 20707 20717 20727
subst 20706 20707 20687 20711 20728
refl 20702
law 20730
subst 20705 20701 20687 20729 20731
+ 20684 1
+ 20441 20718
= 20733 20734
+ 20692 5
+ 20736 1
= 20737 20693
all 20738
spec 23 20424 2338
spec 20739 20425 20740
spec 20735 51 20741
subst 20686 20702 20688 20732 20742
subst 20686 20688 20427 20700 20743
s 20426
= 1 20685
+ 20426 0
s 20747
+ 20684 0
s 20749
= 20750 198
add0 20426
law 20752
refl 20748
law 20754
subst 20751 20747 20426 20753 20755
addS 20426 0
law 20757
subst 20686 20748 20745 20756 20758
refl 20682
law 20760
subst 20746 20682 20745 20759 20761
= 20420 198
= 20419 1
* 1 2392
+ 20765 5
+ 1 20766
* 17 20767
* 5 2347
+ 20769 17
+ 5 20770
* 117 20771
= 20772 1
* 17 20766
+ 70 20774
* 117 20770
+ 153 20776
= 20777 1
+ 3068 20774
+ 3079 20776
= 20780 3415
= 20776 1
* 17 20765
+ 20783 69
* 117 20769
+ 20785 577
= 20786 1
+ 20424 69
+ 20441 577
= 20789 20450
refl 20788
law 20791
subst 20790 69 2392 3187 20792
= 20786 3191
= 20785 1
* 17 2392
* 1 20796
* 5 19811
= 20798 59
= 19811 1
* 2392 17
spec 4965 17 4966
* 69 17
= 19817 3043
refl 20803
law 20805
subst 20804 69 2392 3187 20806
= 1 19817
spec 5014 17 5015
subst 20808 20803 20796 20809 20806
subst 20800 20803 20801 20807 20810
subst 20800 20801 20423 20802 20811
refl 20797
law 20813
subst 20799 20796 20423 20812 20814
* 3068 2392
spec 20521 2392 20522
* 70 2392
* 153 2347
= 20819 19200
refl 20818
law 20821
subst 20820 70 3068 3135 20822
= 1 20819
spec 4711 2392 20531
subst 20824 20818 20783 20825 20822
subst 20795 20818 20816 20823 20826
subst 20795 20816 20797 20817 20827
subst 20795 20797 20424 20815 20828
refl 20784
law 20830
subst 20794 20783 20424 20829 20831
subst 20787 20788 20439 20793 20832
+ 20769 1
* 117 20834
+ 20785 483
= 20835 20836
spec 3440 20765 3441
spec 20837 5 20838
subst 20782 20784 20439 20833 20839
refl 20779
law 20841
subst 20781 20774 20439 20840 20842
+ 1 20776
= 20777 20844
refl 20775
law 20846
subst 20845 70 3068 3135 20847
subst 20778 20779 20445 20843 20848
spec 3440 1 3441
spec 4243 20766 20850
subst 20773 20775 20445 20849 20851
subst 20773 20445 20426 20460 20852
= 20419 483
= 20418 1
+ 20766 1
+ 20770 5
= 20857 1
+ 20765 13
+ 20769 8
+ 5 20834
= 20860 20861
* 17 2359
+ 20863 8
+ 20863 1
+ 5 20865
= 20864 20866
all 20867
spec 34 20765 2338
spec 20868 1 20869
spec 20862 5 20870
+ 20765 8
+ 20769 18
= 20873 20834
refl 20872
law 20875
subst 20874 8 13 18807 20876
+ 20770 1
+ 20769 25
= 20878 20879
+ 20863 5
+ 20881 1
= 20882 20864
all 20883
spec 23 20765 2338
spec 20884 5 20885
spec 20880 1 20886
subst 20858 20872 20859 20877 20887
subst 20858 20859 20767 20871 20888
= 20418 13
= 20417 1
* 5 20433
* 17 20436
= 20893 1
+ 5 20765
spec 18003 20765 18004
* 5 3068
+ 3078 20897
* 17 3079
+ 3422 20899
= 20900 1
+ 5 20897
+ 17 20899
= 20903 25
= 20899 1
* 64 17
spec 12267 17 12268
* 59 17
* 69 117
= 20909 3043
refl 20908
law 20911
subst 20910 59 64 12304 20912
= 1 20909
spec 84 17 12309
subst 20914 20908 20897 20915 20912
subst 20905 20908 20906 20913 20916
subst 20905 20906 20765 20907 20917
refl 20902
law 20919
subst 20904 20897 20765 20918 20920
+ 1 20899
= 20900 20922
refl 20898
law 20924
subst 20923 3078 5 4234 20925
subst 20901 20902 20895 20921 20926
spec 4240 3068 4246
subst 20894 20898 20895 20927 20928
subst 20894 20895 20766 20896 20929
= 20417 70
refl 631
law 20932
subst 20931 630 20433 20641 20933
subst 20891 20892 20766 20930 20934
refl 632
law 20936
subst 20890 631 20766 20935 20937
subst 20855 20856 20767 20889 20938
refl 633
law 20940
subst 20854 632 20767 20939 20941
subst 20764 20768 20426 20853 20942
refl 634
law 20944
subst 20763 633 20426 20943 20945
subst 20421 20745 20682 20762 20946
subst 20421 20682 20427 20744 20947
subst 20421 20427 636 20681 20948
gen 20949
gen 20950
gen 20951
mp 640 20415 20952
intro 20953
* 15402 5
* 16012 1
s 20956
= 20955 20957
imp 20958 89
all 20959
imp 20960 89
imp 20961 89
all 20962
imp 20963 89
= 58 239
imp 20965 89
all 20966
spec 16769 198 2338
spec 465 1 2338
mp 465 20968 20969
imp 858 191
imp 16632 20971
spec 20077 17 20078
spec 20972 117 20973
+ 198 5
= 20975 17
spec 649 5 2338
+ 6 17
= 20978 1
+ 51 13
+ 173 5
= 1 20981
= 20981 1
+ 3072 5
= 20984 1
+ 51 18
= 20986 461
refl 3551
law 20988
subst 20987 8 13 18807 20989
+ 3072 1
+ 51 25
= 20991 20992
spec 6082 5 6083
spec 20993 1 20994
subst 20985 3551 20980 20990 20995
= 20981 13
= 173 1
+ 5 51
spec 18003 51 18004
= 1 2393
= 2393 1
s 3320
= 3103 198
refl 21003
law 21005
subst 21004 3320 5 9746 21006
addS 5 0
law 21008
subst 21002 21003 6 21007 21009
refl 20999
law 21011
subst 21001 20999 6 21010 21012
subst 20998 20999 3034 21000 21013
refl 7
law 21015
subst 20997 6 3034 21014 21016
subst 20983 6080 20980 20996 21017
subst 20982 7 20980 21018 21016
+ 461 5
spec 6082 1 6083
spec 6081 5 21021
= 20978 42
= 6 1
+ 1 51
spec 15 1 2338
spec 14 51 21026
= 1 20999
= 20999 1
s 3312
= 21003 198
refl 21030
law 21032
subst 21031 3312 1 3327 21033
addS 1 0
law 21035
subst 21029 21030 198 21034 21036
refl 21025
law 21038
subst 21028 21025 198 21037 21039
subst 21024 21025 461 21027 21040
refl 20975
law 21042
subst 21023 198 461 21041 21043
subst 20979 21020 20980 21022 21044
subst 20979 20980 7 21019 21045
subst 20979 7 17 2338 21046
mp 20976 20977 21047
intro 21048
mp 651 20974 21049
mp 1775 21050 2338
mp 9299 20970 21051
* 16915 5
s 20338
= 21053 21054
imp 21055 89
all 21056
imp 21057 89
imp 21058 89
all 21059
imp 21060 89
* 15402 1
* 15401 15401
* 15401 21063
s 21064
= 21062 21065
imp 21066 89
all 21067
= 461 15401
imp 21069 89
all 21070
imp 21071 89
spec 575 608 2338
spec 10124 239 10125
mp 10114 21074 10127
mp 16816 21075 2338
mp 21072 21073 21076
* 301 303
s 21078
* 21079 5
s 20323
= 21080 21081
imp 21082 89
all 21083
imp 21084 89
imp 21085 89
all 21086
imp 21087 89
* 340 16914
* 3373 21089
+ 21090 5
* 16915 21091
= 21092 21054
imp 21093 89
all 21094
imp 21095 89
* 378 15401
* 2088 21097
+ 21098 1
spec 21086 21099 2338
* 15402 21099
* 16012 21098
s 21102
= 21101 21103
spec 21094 21098 2338
= 21092 1
* 15402 21098
+ 21107 21062
* 16915 21090
+ 21109 21053
= 21110 1
+ 21107 21065
* 16914 16914
* 16914 21113
s 21114
+ 21109 21115
= 21116 1
* 740 21098
s 21118
+ 21107 21119
* 15950 21090
s 21121
+ 21109 21122
= 21123 1
+ 15402 740
* 21125 21098
s 21126
+ 16915 15950
* 21128 21090
s 21129
* 1 21090
s 21131
= 21130 21132
= 1 16041
= 16041 1
+ 378 173
* 21136 380
s 21137
+ 340 378
* 21139 342
s 21140
= 21141 1
+ 15401 740
s 21143
= 1 21128
+ 16915 1
+ 16914 1
s 21147
= 21146 21148
spec 11 15401 2338
spec 21149 740 21150
refl 21125
law 21152
subst 21145 21125 21144 21151 21153
= 21141 198
* 21139 1
+ 794 532
= 21156 21157
+ 301 5
* 21159 1
+ 10255 59
= 21160 21161
all 21162
spec 80 378 2338
spec 21163 173 21164
spec 21158 380 21165
refl 21138
law 21167
subst 21155 21137 21143 21166 21168
subst 21142 21144 21125 21154 21169
s 7065
= 16041 21171
s 1460
= 1 21139
addS 378 17
law 21175
refl 21136
law 21177
subst 21174 21136 21173 21176 21178
= 301 198
+ 340 117
= 1 21181
refl 1460
law 21183
subst 21182 1460 132 2338 21184
refl 340
law 21186
subst 21180 132 1460 21185 21187
subst 18777 21173 21136 21179 21188
refl 16012
law 21190
subst 21172 340 21136 21189 21191
subst 21135 21138 21125 21170 21192
subst 21134 16012 21125 21193 21191
refl 21127
law 21195
subst 21133 21125 16012 21194 21196
+ 21107 21118
s 21198
+ 21109 21121
s 21200
= 21201 198
= 1 21129
* 21128 1
* 16915 1
* 15950 1
+ 21205 21206
= 21204 21207
+ 21079 5
* 21209 1
* 21079 1
+ 21211 59
= 21210 21212
all 21213
spec 80 15402 2338
spec 21214 740 21215
spec 21208 21098 21216
refl 21126
law 21218
subst 21203 21126 21198 21217 21219
refl 21199
law 21221
subst 21202 21198 21126 21220 21222
addS 21107 21118
law 21224
subst 21124 21199 21127 21223 21225
subst 21124 21127 21103 21197 21226
+ 21109 198
= 21116 21228
= 1 21121
= 21121 1
* 173 2088
* 380 21097
* 21232 21233
* 342 21089
* 1 21235
= 21236 21114
* 378 3373
= 1 21238
= 21238 1
* 378 278
* 340 15166
= 21242 794
refl 21241
law 21244
subst 21243 278 380 2338 21245
+ 20769 3079
+ 2392 21247
+ 5 21248
= 1 21242
= 21242 1
* 3074 3168
* 3419 3409
= 21253 1
+ 3168 21247
+ 3409 1
+ 17 3170
= 21256 21257
spec 4214 2392 4215
spec 21258 21247 21259
* 51 3168
* 117 3168
+ 21261 21262
* 51 3409
* 132 3409
+ 21264 21265
= 21266 1
+ 3168 21262
+ 3409 21265
= 21269 21256
= 21265 1
+ 3079 20769
= 4209 4232
spec 15 3079 2338
spec 21273 20769 21274
* 117 2392
+ 153 21276
* 132 2347
+ 151 21278
= 21279 1
+ 3079 21276
+ 4206 21278
= 21282 4209
= 21278 1
* 5 577
* 17 3510
= 21286 70
refl 21285
law 21288
subst 21287 577 2347 3516 21289
* 3079 17
* 4206 1
* 17 3437
= 21292 21293
spec 4712 117 4713
spec 21294 17 21295
* 153 17
* 151 117
= 21298 3043
refl 21297
law 21300
subst 21299 153 3079 19850 21301
= 1 21298
* 151 1
* 132 70
= 21304 21305
spec 12041 5 12042
spec 21306 17 21307
subst 21303 21297 21276 21308 21301
subst 21284 21297 21291 21302 21309
subst 21284 21291 21285 21296 21310
subst 21284 21285 20769 21290 21311
refl 21281
law 21313
subst 21283 21276 20769 21312 21314
+ 1 21278
= 21279 21316
refl 21277
law 21318
subst 21317 153 3079 19850 21319
subst 21280 21281 21272 21315 21320
* 132 25
+ 151 3437
= 21322 21323
* 239 8
+ 4716 7611
= 21325 21326
all 21327
spec 74 117 2338
spec 21328 5 21329
spec 21324 2392 21330
subst 21271 21277 21272 21321 21331
subst 21271 21272 21247 21275 21332
refl 21268
law 21334
subst 21270 21262 21247 21333 21335
+ 1 21265
= 21266 21337
= 21264 1
* 51 2392
+ 243 21340
+ 3013 19895
= 21342 1
+ 5 21340
+ 17 19895
= 21345 25
spec 56 2392 2338
refl 21344
law 21348
subst 21346 21340 2392 21347 21349
+ 1 19895
= 21342 21351
refl 21341
law 21353
subst 21352 243 5 3193 21354
subst 21343 21344 3168 21350 21355
spec 19915 2392 19916
subst 21339 21341 3168 21356 21357
refl 21263
law 21359
subst 21338 21261 3168 21358 21360
subst 21267 21268 21255 21336 21361
spec 20004 3168 20005
subst 21254 21263 21255 21362 21363
subst 21254 21255 21249 21260 21364
* 3074 278
* 3419 15166
= 21367 20002
= 15166 1
= 15166 3068
refl 278
law 21371
subst 21370 173 3072 3118 21372
subst 21369 3178 3168 3199 21373
refl 21366
law 21375
subst 21368 278 3168 21374 21376
* 1 15166
= 21242 21378
subst 21379 378 3074 3467 21245
subst 21251 21366 21252 21377 21380
subst 21251 21252 21249 21365 21381
subst 21250 21241 21249 21382 21245
* 3072 4204
* 3074 4207
= 21385 1
+ 2392 20769
+ 4204 21387
+ 2347 20863
+ 4207 21389
= 21390 1
+ 3079 21387
+ 5 21392
+ 4206 21389
+ 17 21394
= 21395 25
= 21394 1
+ 2392 21272
+ 4206 20863
+ 2347 21399
= 21400 3170
refl 21398
law 21402
subst 21401 21272 21247 21275 21403
+ 4206 3170
+ 2347 4209
= 21405 21406
+ 11552 8
+ 11552 1
+ 5 21409
= 21408 21410
all 21411
spec 34 3079 2338
spec 21412 2392 21413
spec 21407 20769 21414
subst 21397 21398 21248 21404 21415
refl 21393
law 21417
subst 21396 21392 21248 21416 21418
spec 4211 21387 4216
subst 21391 21393 21249 21419 21420
* 51 4204
* 17 4204
+ 21422 21423
* 51 4207
* 117 4207
+ 21425 21426
= 21427 1
+ 4204 21423
+ 4207 21426
= 21430 4208
= 21426 1
+ 69 20899
* 117 4206
+ 577 21434
= 21435 1
+ 2392 20899
+ 2347 21434
= 21438 3170
= 21434 1
* 2392 117
spec 4965 117 4966
* 577 132
= 21443 3513
refl 20909
law 21445
subst 21444 69 2392 3187 21446
= 1 21443
spec 5014 117 5015
subst 21448 20909 20899 21449 21446
subst 21440 20909 21441 21447 21450
subst 21440 21441 20769 21442 21451
refl 21437
law 21453
subst 21439 20899 20769 21452 21454
+ 1 21434
= 21435 21456
refl 21433
law 21458
subst 21457 69 2392 3187 21459
subst 21436 21437 21387 21455 21460
* 117 25
+ 577 483
= 21462 21463
spec 3440 5 3441
spec 21464 3079 21465
subst 21432 21433 21387 21461 21466
refl 21429
law 21468
subst 21431 21423 21387 21467 21469
+ 1 21426
= 21427 21471
= 21425 1
+ 243 20574
* 51 4206
+ 3013 21475
= 21476 1
+ 5 20574
+ 17 21475
= 21479 25
spec 56 3079 2338
refl 21478
law 21482
subst 21480 20574 3079 21481 21483
+ 1 21475
= 21476 21485
refl 21474
law 21487
subst 21486 243 5 3193 21488
subst 21477 21478 4204 21484 21489
spec 19915 3079 19916
subst 21473 21474 4204 21490 21491
refl 21424
law 21493
subst 21472 21422 4204 21492 21494
subst 21428 21429 21388 21470 21495
spec 3148 4204 3149
subst 21386 21424 21388 21496 21497
subst 21386 21388 21249 21421 21498
* 3072 2088
* 3074 3373
= 21501 3146
= 3373 1
* 3419 17
= 21504 1
+ 3013 151
= 21506 1
+ 17 151
= 21508 25
refl 3131
law 21510
subst 21509 153 3079 19850 21511
+ 1 151
= 21506 21513
refl 3128
law 21515
subst 21514 243 5 3193 21516
subst 21507 3131 4204 21512 21517
spec 20004 5 20005
subst 21505 3128 4204 21518 21519
= 3373 3068
refl 2088
law 21522
subst 21521 378 3074 3467 21523
subst 21503 3125 4204 21520 21524
refl 21500
law 21526
subst 21502 2088 4204 21525 21527
* 1 3373
= 21238 21529
refl 21232
law 21531
subst 21530 173 3072 3118 21532
subst 21240 21500 21384 21528 21533
subst 21240 21384 21249 21499 21534
subst 21240 21249 21241 21383 21535
subst 21240 21241 15401 21246 21536
subst 21239 21232 15401 21537 21532
* 16914 1
= 21539 21114
= 1 21235
= 21235 1
* 380 378
* 21543 15401
* 342 340
* 21545 16914
* 1 16914
= 21546 21547
spec 7214 378 7215
refl 21544
law 21550
subst 21548 21543 15401 21549 21551
= 1 21546
* 21545 1
* 342 794
= 21554 21555
spec 7227 378 7228
spec 21556 15401 21557
subst 21553 21544 21233 21558 21551
subst 21542 21544 21063 21552 21559
refl 21233
law 21561
subst 21541 21233 21063 21560 21562
refl 21064
law 21564
subst 21540 21063 21233 21563 21565
subst 21237 15401 21232 21538 21566
* 3373 1
* 15950 21568
* 21238 4831
= 21569 21570
* 15996 59
* 791 4747
= 21572 21573
all 21574
* 10911 59
* 1381 70
= 21576 21577
all 21578
all 21579
spec 583 173 2338
spec 21580 380 21581
spec 21575 2088 21582
spec 21571 21097 21583
subst 21231 21234 21064 21567 21584
refl 21118
law 21586
subst 21230 21118 21064 21585 21587
refl 21112
law 21589
subst 21229 21064 21118 21588 21590
subst 21117 21120 21103 21227 21591
+ 21109 1
= 21110 21593
refl 21108
law 21595
subst 21594 21062 21065 2338 21596
subst 21111 21112 21103 21592 21597
+ 21090 1
* 16915 21599
+ 21109 21205
= 21600 21601
* 21079 8
+ 21080 21211
= 21603 21604
all 21605
spec 74 15402 2338
spec 21606 21098 21607
spec 21602 1 21608
subst 21106 21108 21103 21598 21609
mp 21104 21105 21610
intro 21611
mp 21096 21100 21612
intro 21613
mp 21088 2338 21614
intro 21615
gen 21616
mp 21068 21077 21617
intro 21618
dne 21619
mp 21061 2338 21620
intro 21621
gen 21622
mp 20967 21052 21623
intro 21624
dne 21625
mp 20964 2338 21626
intro 21627
gen 21628
mp 606 2338 21629
intro 21630
dne 21631
intro 21632
intro 21633
intro 21634
intro 21635
gen 21636
gen 21637
gen 21638
gen 21639
mp 629 20954 21640
intro 21641
* 3510 69
= 21643 1
* 117 83
* 117 69
* 132 21646
= 21647 1
* 117 12266
* 151 153
= 1 21650
spec 21306 70 21307
refl 579
law 21653
subst 21651 579 21649 21652 21654
= 21647 3437
= 21646 1
* 17 153
= 1 21658
= 21658 1
= 21658 70
refl 12266
law 21662
subst 21661 70 3068 3135 21663
subst 21660 20897 20765 20918 21664
subst 21659 12266 20765 21665 21663
* 17 64
= 21276 1
* 1 69
= 21285 59
refl 21669
law 21671
subst 21670 69 2392 3187 21672
* 3068 5
spec 20521 5 20522
* 70 5
= 21297 3068
refl 21676
law 21678
subst 21677 70 3068 3135 21679
= 1 21297
spec 4711 5 20531
subst 21681 21676 21667 21682 21679
subst 21668 21676 21674 21680 21683
subst 21668 21674 21669 21675 21684
subst 21668 21669 20765 21673 21685
= 21646 483
refl 83
law 21688
subst 21687 59 64 12304 21689
subst 21657 21667 20765 21686 21690
subst 21657 20765 12266 21666 21691
refl 21645
law 21693
subst 21656 83 12266 21692 21694
subst 21648 21649 579 21655 21695
spec 19826 59 19827
subst 21644 21645 579 21696 21697
gen 21698
gen 21699
gen 21700
gen 21701
mp 584 21642 21702
intro 21703
spec 566 1 2338
mp 474 21705 2338
* 17 20422
s 21707
= 1408 21708
imp 21709 89
all 21710
imp 21711 89
s 59
* 6 21713
= 21714 570
spec 21710 21713 2338
s 64
* 198 21717
* 1 1
* 1 21719
s 21720
= 21718 21721
subst 4375 5 198 2338 4406
* 6 5
s 21724
* 15638 21725
= 21726 1
+ 21719 21720
+ 21719 21728
+ 21719 21729
+ 1 21730
+ 1 21731
+ 1 21732
+ 51 21733
+ 51 21734
* 198 198
* 198 21736
s 21737
* 6 6
* 6 21739
s 21740
= 1 21741
= 21741 1
+ 21734 51
+ 568 569
+ 568 21745
+ 568 21746
+ 5 21747
+ 5 21748
+ 5 21749
+ 51 21750
+ 21751 51
= 21752 1
+ 21733 51
+ 51 21754
+ 21750 51
+ 51 21756
= 21757 461
= 21756 1
+ 51 21732
+ 1 21760
spec 3552 21732 3554
+ 21732 51
+ 1 21763
+ 21749 51
+ 5 21765
= 21766 8
= 21765 1
+ 51 21731
+ 1 21769
spec 3552 21731 3554
+ 21731 51
+ 1 21772
+ 21748 51
+ 5 21774
= 21775 8
= 21774 1
+ 51 21730
+ 1 21778
spec 3552 21730 3554
+ 21730 51
+ 1 21781
+ 21747 51
+ 5 21783
= 21784 8
= 21783 1
+ 51 21729
+ 21719 21787
+ 568 461
+ 568 1
+ 51 21790
= 21789 21791
+ 20422 8
+ 20422 1
+ 5 21794
= 21793 21795
all 21796
spec 34 21719 2338
spec 21797 51 21798
spec 21792 21729 21799
+ 21729 51
+ 21719 21801
+ 21746 51
+ 568 21803
= 21804 21790
= 21803 1
+ 51 21728
+ 21719 21807
spec 21792 21728 21799
+ 21728 51
+ 21719 21810
+ 21745 51
+ 568 21812
= 21813 21790
= 21812 1
+ 51 21720
+ 21719 21816
spec 21792 21720 21799
+ 21720 51
+ 21719 21819
+ 569 51
+ 568 21821
= 21822 21790
+ 569 1
+ 1 569
= 21824 21825
spec 15 21720 2338
spec 21826 51 21827
refl 21820
law 21829
subst 21823 21819 21816 21828 21830
+ 21745 1
+ 568 21824
= 21832 21833
+ 20422 5
+ 21835 1
= 21836 21793
all 21837
spec 23 21719 2338
spec 21838 21720 21839
spec 21834 51 21840
subst 21815 21820 21817 21831 21841
subst 21815 21817 21807 21818 21842
refl 21811
law 21844
subst 21814 21810 21807 21843 21845
+ 21746 1
+ 568 21832
= 21847 21848
spec 21838 21728 21839
spec 21849 51 21850
subst 21806 21811 21808 21846 21851
subst 21806 21808 21787 21809 21852
refl 21802
law 21854
subst 21805 21801 21787 21853 21855
+ 21747 1
+ 568 21847
= 21857 21858
spec 21838 21729 21839
spec 21859 51 21860
subst 21786 21802 21788 21856 21861
subst 21786 21788 21778 21800 21862
refl 21782
law 21864
subst 21785 21781 21778 21863 21865
+ 21748 1
+ 5 21857
= 21867 21868
spec 22 21730 3564
spec 21869 51 21870
subst 21777 21782 21779 21866 21871
subst 21777 21779 21769 21780 21872
refl 21773
law 21874
subst 21776 21772 21769 21873 21875
+ 21749 1
+ 5 21867
= 21877 21878
spec 22 21731 3564
spec 21879 51 21880
subst 21768 21773 21770 21876 21881
subst 21768 21770 21760 21771 21882
refl 21764
law 21884
subst 21767 21763 21760 21883 21885
+ 21750 1
+ 5 21877
= 21887 21888
spec 22 21732 3564
spec 21889 51 21890
subst 21759 21764 21761 21886 21891
subst 21759 21761 21734 21762 21892
refl 21755
law 21894
subst 21758 21754 21734 21893 21895
+ 21751 1
+ 51 21887
= 21897 21898
spec 6082 21733 6083
spec 21899 51 21900
subst 21753 21755 21735 21896 21901
s 21734
= 1 21752
+ 21734 0
s 21905
+ 21751 0
s 21907
= 21908 198
add0 21734
law 21910
refl 21906
law 21912
subst 21909 21905 21734 21911 21913
addS 21734 0
law 21915
subst 21753 21906 21903 21914 21916
refl 21744
law 21918
subst 21904 21744 21903 21917 21919
= 21741 198
= 21740 1
+ 1 21719
+ 1 21923
+ 51 21924
* 461 21925
+ 5 568
+ 5 21927
+ 51 21928
* 3034 21929
= 21930 1
+ 1 21729
+ 21925 21932
+ 5 21746
+ 21929 21934
= 21935 1
+ 21924 21932
+ 51 21937
+ 21928 21934
+ 51 21939
= 21940 461
= 21939 1
+ 21923 21932
+ 1 21943
+ 21927 21934
+ 5 21945
= 21946 8
= 21945 1
+ 21719 21932
+ 1 21949
+ 568 21934
+ 5 21951
= 21952 8
+ 568 8
+ 5 21790
= 21954 21955
spec 21797 1 21798
spec 21956 21729 21957
refl 21950
law 21959
subst 21953 21949 21731 21958 21960
+ 21927 1
= 21962 21955
spec 22 21719 3564
spec 21963 21932 21964
subst 21948 21950 21732 21961 21965
refl 21944
law 21967
subst 21947 21943 21732 21966 21968
+ 21928 1
+ 5 21962
= 21970 21971
spec 22 21923 3564
spec 21972 21932 21973
subst 21942 21944 21733 21969 21974
refl 21938
law 21976
subst 21941 21937 21733 21975 21977
+ 21929 1
+ 51 21970
= 21979 21980
spec 6082 21924 6083
spec 21981 21932 21982
subst 21936 21938 21734 21978 21983
* 51 21925
* 1 21925
+ 21985 21986
* 51 21929
* 5 21929
+ 21988 21989
= 21990 1
+ 21925 21986
+ 21929 21989
= 21993 21979
= 21989 1
* 1 21924
+ 52 21996
* 5 21928
+ 3078 21998
= 21999 1
+ 1 21996
+ 5 21998
= 22002 8
= 21998 1
* 1 21923
+ 21719 22005
* 5 21927
+ 568 22007
= 22008 21790
* 5 8
+ 568 59
= 22010 22011
spec 73 1 3090
spec 22012 21719 22013
refl 22006
law 22015
subst 22009 22005 21728 22014 22016
spec 22012 21923 22013
subst 22004 22006 21729 22017 22018
refl 22001
law 22020
subst 22003 21996 21729 22019 22021
+ 1 21998
= 21999 22023
refl 21997
law 22025
subst 22024 52 1 3083 22026
subst 22000 22001 21932 22022 22027
spec 3089 21924 3091
subst 21995 21997 21932 22028 22029
refl 21992
law 22031
subst 21994 21986 21932 22030 22032
+ 1 21989
= 21990 22034
= 21988 1
* 51 21924
+ 20571 22037
* 51 21928
+ 20571 22039
= 22040 1
+ 51 22037
+ 51 22039
= 22043 461
= 22039 1
* 51 21923
+ 55 22046
* 51 21927
+ 243 22048
= 22049 1
+ 1 22046
+ 5 22048
= 22052 8
= 22048 1
* 51 21719
+ 55 22055
* 51 568
+ 243 22057
= 22058 1
+ 1 22055
+ 5 22057
= 22061 8
spec 56 21719 2338
refl 22060
law 22064
subst 22062 22055 21719 22063 22065
+ 1 22057
= 22058 22067
refl 22056
law 22069
subst 22068 55 1 3141 22070
subst 22059 22060 21923 22066 22071
spec 12203 1 12204
spec 12202 21719 22073
subst 22054 22056 21923 22072 22074
refl 22051
law 22076
subst 22053 22046 21923 22075 22077
+ 1 22048
= 22049 22079
refl 22047
law 22081
subst 22080 55 1 3141 22082
subst 22050 22051 21924 22078 22083
spec 12202 21923 22073
subst 22045 22047 21924 22084 22085
refl 22042
law 22087
subst 22044 22037 21924 22086 22088
+ 1 22039
= 22040 22090
refl 22038
law 22092
subst 22091 20571 51 20586 22093
subst 22041 22042 21925 22089 22094
spec 20593 21924 20594
subst 22036 22038 21925 22095 22096
refl 21987
law 22098
subst 22035 21985 21925 22097 22099
subst 21991 21992 21933 22033 22100
spec 3038 1 3039
spec 3037 21925 22102
subst 21931 21987 21933 22101 22103
subst 21931 21933 21734 21984 22104
* 461 21736
* 3034 21739
= 22107 3035
= 21739 1
* 461 461
* 3034 3034
= 22111 1
+ 461 21923
spec 6081 21923 21021
* 1 461
+ 20591 22115
* 51 3034
* 5 3034
+ 22117 22118
= 22119 1
+ 461 22115
+ 3034 22118
= 22122 6080
= 22118 1
+ 52 21719
+ 3078 568
+ 1 568
= 22126 22127
refl 22125
law 22129
subst 22128 52 1 3083 22130
spec 3089 1 3091
subst 22124 22125 21923 22131 22132
refl 22121
law 22134
subst 22123 22115 21923 22133 22135
+ 1 22118
= 22119 22137
= 22117 1
+ 20571 243
= 22140 1
+ 51 55
+ 51 243
= 22143 461
refl 22142
law 22145
subst 22144 55 1 3141 22146
+ 1 243
= 22140 22148
refl 20592
law 22150
subst 22149 20571 51 20586 22151
subst 22141 22142 461 22147 22152
spec 20593 1 20594
subst 22139 20592 461 22153 22154
refl 22116
law 22156
subst 22138 20591 461 22155 22157
subst 22120 22121 22113 22136 22158
spec 3037 461 22102
subst 22112 22116 22113 22159 22160
subst 22112 22113 21925 22114 22161
* 461 198
* 3034 6
= 22164 3035
refl 22163
law 22166
subst 22165 198 461 21041 22167
* 1 6
= 21739 22169
refl 21736
law 22171
subst 22170 198 461 21041 22172
subst 22109 22163 22110 22168 22173
subst 22109 22110 21925 22162 22174
refl 22106
law 22176
subst 22108 21736 21925 22175 22177
* 1 21739
= 21740 22179
refl 21737
law 22181
subst 22180 198 461 21041 22182
subst 21922 22106 21926 22178 22183
subst 21922 21926 21734 22105 22184
refl 21738
law 22186
subst 21921 21737 21734 22185 22187
subst 21743 21903 21744 21920 22188
subst 21743 21744 21735 21902 22189
subst 21742 21738 21735 22190 22187
+ 51 461
+ 51 21923
* 22192 22193
+ 51 3034
+ 51 21927
* 22195 22196
= 22197 1
+ 1 21932
+ 51 22199
+ 22193 22200
+ 5 21934
+ 51 22202
+ 22196 22203
= 22204 1
+ 21923 22200
+ 51 22206
+ 21927 22203
+ 51 22208
= 22209 461
= 22208 1
+ 21719 22200
+ 1 22212
+ 568 22203
+ 5 22214
= 22215 8
= 22214 1
+ 21719 22199
+ 51 22218
+ 568 22202
+ 51 22220
= 22221 461
= 22220 1
spec 21956 21932 21957
subst 22223 21950 21732 21961 22224
refl 22219
law 22226
subst 22222 22218 21732 22225 22227
spec 21792 22199 21799
subst 22217 22219 21760 22228 22229
refl 22213
law 22231
subst 22216 22212 21760 22230 22232
spec 21963 22200 21964
subst 22211 22213 21761 22233 22234
subst 22211 21761 21734 21762 22235
refl 22207
law 22237
subst 22210 22206 21734 22236 22238
+ 22196 1
+ 51 21962
= 22240 22241
spec 6082 21923 6083
spec 22242 22200 22243
subst 22205 22207 21735 22239 22244
* 51 22193
* 461 22193
+ 22246 22247
* 51 22196
* 3034 22196
+ 22249 22250
= 22251 1
+ 22193 22247
+ 22196 22250
= 22254 22240
= 22250 1
+ 1 21728
+ 22193 22257
+ 5 21745
+ 22196 22259
= 22260 1
+ 21923 22257
+ 51 22262
+ 21927 22259
+ 51 22264
= 22265 461
= 22264 1
+ 21719 22257
+ 1 22268
+ 568 22259
+ 5 22270
= 22271 8
spec 21956 21728 21957
refl 22269
law 22274
subst 22272 22268 21932 22273 22275
spec 21963 22257 21964
subst 22267 22269 22199 22276 22277
refl 22263
law 22279
subst 22266 22262 22199 22278 22280
spec 22242 22257 22243
subst 22261 22263 22200 22281 22282
* 1 22193
+ 22246 22284
* 5 22196
+ 22249 22286
= 22287 1
+ 22193 22284
+ 22196 22286
= 22290 22240
= 22286 1
+ 52 22005
+ 3078 22007
= 22294 1
+ 1 22005
+ 5 22007
= 22297 8
refl 22296
law 22299
subst 22298 22005 21728 22014 22300
+ 1 22007
= 22294 22302
refl 22293
law 22304
subst 22303 52 1 3083 22305
subst 22295 22296 22257 22301 22306
spec 3089 21923 3091
subst 22292 22293 22257 22307 22308
refl 22289
law 22310
subst 22291 22284 22257 22309 22311
+ 1 22286
= 22287 22313
= 22249 1
+ 20571 22046
+ 20571 22048
= 22317 1
+ 51 22046
+ 51 22048
= 22320 461
refl 22319
law 22322
subst 22321 22046 21923 22075 22323
= 22317 22079
refl 22316
law 22326
subst 22325 20571 51 20586 22327
subst 22318 22319 22193 22324 22328
spec 20593 21923 20594
subst 22315 22316 22193 22329 22330
refl 22285
law 22332
subst 22314 22246 22193 22331 22333
subst 22288 22289 22258 22312 22334
spec 3037 22193 22102
subst 22256 22285 22258 22335 22336
subst 22256 22258 22200 22283 22337
refl 22253
law 22339
subst 22255 22247 22200 22338 22340
+ 1 22250
= 22251 22342
refl 22248
law 22344
subst 22343 22246 22193 22331 22345
subst 22252 22253 22201 22341 22346
* 22195 1
+ 55 3035
= 22348 22349
spec 3038 461 3039
spec 22350 22193 22351
subst 22198 22248 22201 22347 22352
subst 22198 22201 21735 22245 22353
* 198 1
s 22355
* 22192 22356
* 22195 21725
= 22358 22348
= 21725 1
+ 21923 51
+ 21927 51
= 22362 1
+ 51 21719
+ 1 22364
spec 3552 21719 3554
+ 21719 51
+ 1 22367
+ 568 51
+ 5 22369
= 22370 8
= 21790 22127
spec 15 21719 2338
spec 22372 51 22373
refl 22368
law 22375
subst 22371 22367 22364 22374 22376
spec 21963 51 21964
subst 22363 22368 22365 22377 22378
subst 22363 22365 22193 22366 22379
s 21923
= 1 22362
+ 21923 0
s 22383
+ 21927 0
s 22385
= 22386 198
add0 21923
law 22388
refl 22384
law 22390
subst 22387 22383 21923 22389 22391
addS 21923 0
law 22393
subst 22363 22384 22381 22392 22394
refl 22361
law 22396
subst 22382 22361 22381 22395 22397
= 21725 198
= 21724 1
* 461 1
* 3034 5
= 22402 1
+ 55 21719
+ 243 568
= 22405 22127
refl 22404
law 22407
subst 22406 55 1 3141 22408
spec 3037 1 22102
subst 22403 22404 21923 22409 22410
= 21724 64
refl 22355
law 22413
subst 22412 198 461 21041 22414
subst 22400 22401 21923 22411 22415
refl 22356
law 22417
subst 22399 22355 21923 22416 22418
subst 22360 22381 22361 22398 22419
subst 22360 22361 22193 22380 22420
refl 22357
law 22422
subst 22359 22356 22193 22421 22423
* 1 21725
= 21726 22425
s 198
= 15638 1
+ 461 51
+ 3034 51
= 22430 1
+ 51 21025
+ 51 20999
= 22433 461
refl 22432
law 22435
subst 22434 21025 461 21027 22436
spec 6081 51 21021
subst 22431 22432 22192 22437 22438
s 461
= 1 22430
+ 461 0
s 22442
+ 3034 0
s 22444
= 22445 198
add0 461
law 22447
refl 22443
law 22449
subst 22446 22442 461 22448 22450
addS 461 0
law 22452
subst 22431 22443 22440 22451 22453
refl 22429
law 22455
subst 22441 22429 22440 22454 22456
= 15638 198
refl 22427
law 22459
subst 22458 198 461 21041 22460
subst 22428 22440 22429 22457 22461
subst 22428 22429 22192 22439 22462
* 22427 22356
refl 22464
law 22465
subst 22426 22427 22192 22463 22466
subst 21727 22357 22194 22424 22467
subst 21727 22194 21735 22354 22468
subst 21727 21735 21738 22191 22469
subst 21722 198 5 21723 22470
mp 21715 21716 22471
intro 22472
mp 21712 2338 22473
intro 22474
gen 22475
mp 201 21706 22476
intro 22477
dne 22478
intro 22479
gen 22480
mp 576 21704 22481
intro 22482
spec 4499 1 4500
mp 474 22484 2338
mp 4497 22485 8156
intro 22486
mp 197 8168 22487
intro 22488
gen 22489
mp 567 22483 22490
intro 22491
imp 554 89
all 22493
= 17301 17
imp 22495 89
all 22496
imp 22497 89
imp 22498 89
imp 839 22499
imp 22500 89
imp 22501 89
all 22502
imp 22503 89
* 198 5
spec 544 22505 2338
spec 22504 17 22506
imp 847 89
all 22508
imp 22509 89
spec 22508 1 2338
imp 17308 847
* 609 1
+ 22513 5
= 22514 380
imp 22515 89
all 22516
imp 22517 89
imp 22518 89
imp 15131 22519
imp 22520 89
imp 22521 15140
all 22522
= 547 342
imp 22524 89
all 22525
imp 22526 89
imp 22527 89
imp 268 22528
imp 22529 89
= 342 270
imp 22531 89
all 22532
imp 22533 89
imp 22534 89
imp 268 22535
imp 22536 89
imp 22530 22537
all 22538
all 22539
spec 558 117 2338
spec 22540 17 22541
spec 22523 5 22542
spec 22512 1 22543
mp 554 22544 2338
mp 277 22511 22545
intro 22546
mp 22510 2338 22547
intro 22548
gen 22549
mp 22494 22507 22550
intro 22551
dne 22552
gen 22553
gen 22554
gen 22555
mp 565 22492 22556
intro 22557
mp 553 2338 17447
intro 22559
dne 22560
mp 268 2338 22561
mp 551 2338 2338
intro 22563
intro 22564
mp 553 2338 22565
intro 22566
dne 22567
spec 692 1 2338
= 1 17460
subst 22570 547 132 2338 17468
subst 13577 547 270 17469 22571
mp 271 22569 22572
intro 22573
mp 694 2338 22574
intro 22575
gen 22576
mp 550 22568 22577
intro 22578
dne 22579
mp 274 22562 22580
intro 22581
intro 22582
gen 22583
gen 22584
gen 22585
gen 22586
mp 559 22558 22587
intro 22588
= 533 173
imp 22590 89
all 22591
imp 22592 89
imp 22593 89
imp 531 22594
imp 22595 89
imp 22596 89
all 22597
imp 22598 89
imp 543 22599
all 22600
= 7 173
imp 22602 89
all 22603
imp 22604 89
+ 1408 5
= 22606 0
imp 22607 89
all 22608
imp 22609 89
imp 22610 89
imp 22605 22611
imp 22612 89
imp 22613 89
all 22614
imp 22615 89
ind 543
+ 58 0
= 22618 0
imp 22619 89
all 22620
imp 22621 89
imp 22622 89
imp 465 22623
imp 22624 89
spec 22614 0 2338
mp 465 2338 20969
* 198 0
+ 22628 0
= 22629 0
spec 22620 0 2338
* 6 0
+ 22632 0
= 22633 1
mul0 198
law 22635
add0 22628
law 22637
subst 22634 22628 0 22636 22638
mp 22630 22631 22639
intro 22640
mp 22622 22627 22641
intro 22642
mp 22625 22626 22643
intro 22644
mp 22616 22617 22645
+ 794 5
= 22647 378
imp 22648 89
all 22649
imp 22650 89
imp 22651 89
imp 9336 22652
imp 22653 89
imp 22654 89
all 22655
imp 22656 89
mp 537 2338 2338
intro 22658
intro 22659
mp 539 2338 22660
intro 22661
dne 22662
+ 10255 5
= 22664 340
imp 22665 89
all 22666
imp 22667 89
imp 22668 89
imp 20182 22669
imp 22670 89
imp 22671 89
all 22672
imp 22673 89
= 6 378
imp 22675 89
= 8703 340
imp 22677 89
all 22678
imp 22679 89
+ 794 173
= 22681 378
imp 22682 89
all 22683
imp 22684 89
imp 22685 89
imp 22680 22686
imp 22687 89
spec 22672 6 2338
imp 20998 89
imp 22690 8773
imp 14176 22691
spec 215 6 2338
spec 22692 378 22693
mp 16649 22694 2338
mp 22676 22695 2338
mp 22680 2338 22696
+ 532 6
= 22698 173
spec 22683 1 2338
+ 791 173
= 22701 1
s 533
s 17490
= 22704 198
refl 22703
law 22706
subst 22705 533 17 2338 22707
addS 532 5
law 22709
subst 22702 22703 173 22708 22710
mp 22699 22700 22711
intro 22712
mp 22685 22697 22713
intro 22714
mp 22688 22689 22715
intro 22716
mp 22674 2338 22717
intro 22718
+ 794 0
= 22720 378
imp 22721 89
all 22722
imp 22723 89
imp 22724 89
imp 10118 22725
imp 22726 89
spec 22672 0 2338
spec 465 117 2338
mp 10118 2338 22729
* 378 198
+ 22731 0
= 22732 173
spec 22722 198 2338
+ 17893 0
= 22735 1
+ 532 378
= 17738 1
+ 64 1
+ 64 173
= 22739 22740
= 1 340
= 1 173
refl 6
law 22744
subst 22743 6 378 2338 22745
refl 378
law 22747
subst 22742 378 6 22746 22748
+ 58 6
refl 22750
law 22751
subst 22741 6 378 22749 22752
subst 22738 22698 173 22711 22753
mulS 378 1
law 22755
add0 22731
law 22757
subst 22736 22731 22737 22756 22758
subst 22736 22737 173 22754 22759
mp 22733 22734 22760
intro 22761
mp 22724 22730 22762
intro 22763
mp 22727 22728 22764
intro 22765
mp 22674 2338 22766
intro 22767
mp 22676 22719 22768
intro 22769
dne 22770
mp 22674 2338 22771
intro 22772
gen 22773
mp 536 22663 22774
intro 22775
dne 22776
intro 22777
mp 539 2338 17629
intro 22779
dne 22780
mp 531 22778 22781
mp 22657 2338 22782
intro 22783
gen 22784
mp 542 2338 22785
intro 22786
dne 22787
intro 22788
gen 22789
mp 22601 22646 22790
gen 22791
mp 545 22589 22792
intro 22793
imp 8778 513
imp 474 22795
all 22796
imp 22797 517
imp 22798 89
imp 22799 89
imp 474 22800
imp 22801 89
imp 22802 89
all 22803
imp 22804 89
imp 525 22805
all 22806
imp 2050 513
imp 474 22808
all 22809
imp 22810 205
imp 22811 89
imp 22812 89
imp 474 22813
imp 22814 89
imp 22815 89
all 22816
imp 22817 89
ind 525
= 59 173
imp 22820 89
all 22821
imp 22822 89
imp 2050 22823
imp 474 22824
all 22825
imp 107 89
imp 22826 22827
imp 22828 89
imp 22829 89
imp 465 22830
imp 22831 89
spec 22816 198 2338
= 461 0
imp 22834 89
all 22835
imp 22836 89
spec 186 0 2338
imp 113 474
imp 470 22839
all 22840
spec 130 51 2338
spec 22841 1 22842
spec 22840 0 22843
mp 474 22844 2338
mp 2050 22845 2338
mp 22837 22838 22846
intro 22847
dne 22848
intro 22849
intro 22850
gen 22851
mp 22826 2338 22852
mp 107 22853 17283
intro 22854
mp 22829 22627 22855
intro 22856
mp 22832 22833 22857
intro 22858
mp 22818 22819 22859
= 8 340
imp 22861 89
all 22862
imp 22863 89
imp 22864 513
imp 474 22865
all 22866
imp 858 89
imp 22867 22868
imp 22869 89
imp 22870 89
imp 474 22871
imp 22872 89
imp 22873 89
all 22874
imp 22875 89
* 5 173
= 461 22877
imp 22878 89
all 22879
imp 22880 89
= 59 3348
imp 22882 89
all 22883
imp 22884 89
imp 8778 22885
imp 474 22886
all 22887
= 118 22877
imp 22889 89
all 22890
imp 22891 89
imp 22892 89
imp 22888 22893
imp 22894 89
imp 22895 89
imp 22881 22896
imp 22897 89
spec 22874 22169 2338
= 461 173
imp 22900 89
all 22901
imp 22902 89
spec 481 1 2338
spec 480 6 22904
mp 474 22905 2338
spec 465 5 2338
mp 22903 22906 22907
mp 22881 2338 22908
imp 22743 89
= 70 117
imp 22911 89
all 22912
imp 22913 89
= 70 153
imp 22915 89
all 22916
imp 22917 89
imp 22914 22918
spec 494 1 2338
spec 493 5 22920
spec 22919 173 22921
imp 592 644
imp 474 22923
spec 22924 1 2338
mp 474 22925 2338
spec 496 17 20304
spec 214 173 17981
mp 8778 22928 2338
mp 22910 22929 2338
mp 531 22927 22930
mp 509 22926 22931
mp 513 22922 22932
mp 22885 2338 22933
intro 22934
= 64 22877
spec 22883 5 2338
= 3068 3348
subst 7491 1 173 2338 7564
= 532 7489
spec 66 173 2338
spec 22940 5 22941
subst 22938 173 1 22939 22942
mp 22936 22937 22943
intro 22944
mp 22885 2338 22945
intro 22946
mp 22910 22935 22947
intro 22948
dne 22949
intro 22950
intro 22951
gen 22952
mp 22888 2338 22953
= 8 22877
imp 22955 89
all 22956
imp 22957 89
spec 16442 1 16443
spec 18132 22169 22959
mp 126 22960 2338
spec 504 1 2338
spec 503 6 22962
mp 22903 22963 22907
mp 22958 22961 22964
mp 22892 22954 22965
intro 22966
mp 22895 22909 22967
intro 22968
mp 22898 22899 22969
intro 22970
intro 22971
mp 126 2338 2338
intro 22973
intro 22974
mp 518 2338 22975
intro 22976
dne 22977
mp 126 22972 22978
intro 22979
mp 516 2338 2338
intro 22981
intro 22982
mp 518 2338 22983
intro 22984
dne 22985
mp 516 22980 22986
intro 22987
mp 519 2338 2338
intro 22989
intro 22990
mp 521 2338 22991
intro 22992
dne 22993
mp 519 22988 22994
intro 22995
mp 521 2338 16610
intro 22997
dne 22998
mp 474 22996 22999
intro 23000
mp 522 23001 2338
mp 22876 2338 23002
intro 23003
gen 23004
mp 524 2338 23005
intro 23006
dne 23007
intro 23008
gen 23009
mp 22807 22860 23010
gen 23011
mp 527 22794 23012
intro 23013
+ 3422 1
= 23015 69
imp 23016 89
all 23017
imp 23018 89
= 25 3422
imp 23020 89
all 23021
imp 23022 89
= 118 3424
imp 23024 89
all 23025
imp 23026 89
+ 3424 1
= 23028 5
imp 23029 89
all 23030
imp 23031 89
imp 23032 126
imp 23027 23033
spec 18133 3078 18134
spec 23034 59 23035
= 5 3078
spec 17984 3078 17985
= 1 3422
refl 3078
law 23040
subst 23039 3078 5 4234 23041
mp 23037 23038 23042
mp 23023 23036 23043
= 23028 153
imp 23045 89
all 23046
imp 23047 89
imp 474 23048
imp 9079 23049
= 152 3436
imp 23051 89
all 23052
imp 23053 89
imp 113 23054
imp 9135 23055
all 23056
= 2155 117
imp 23058 89
all 23059
imp 23060 89
= 7790 153
imp 23062 89
all 23063
imp 23064 89
imp 113 23065
imp 23061 23066
all 23067
all 23068
spec 162 5 2338
spec 23069 5 23070
spec 23057 51 23071
spec 23050 1 23072
mp 9471 23073 16643
mp 474 23074 2338
mp 23019 23044 23075
intro 23076
gen 23077
gen 23078
mp 505 23014 23079
intro 23080
+ 2393 1
= 23082 20999
imp 23083 89
all 23084
imp 23085 89
= 7640 18
imp 23087 89
all 23088
imp 23089 89
imp 23090 18130
all 23091
spec 171 5 2338
spec 23092 1 23093
spec 169 51 23094
= 174 20999
imp 23096 89
all 23097
imp 23098 89
= 23082 173
imp 23100 89
all 23101
imp 23102 89
+ 2341 1
= 23104 378
imp 23105 89
all 23106
imp 23107 89
= 23104 5
imp 23109 89
all 23110
imp 23111 89
imp 14176 23112
imp 23108 23113
+ 2357 1
= 23115 17
imp 23116 89
all 23117
imp 23118 89
= 23115 5
imp 23120 89
all 23121
imp 23122 89
imp 113 23123
imp 23119 23124
all 23125
spec 130 20999 2338
spec 23126 6 23127
spec 23114 21025 23128
= 20999 6
imp 21002 23112
spec 115 20999 2338
spec 23131 6 23132
subst 22743 6 3034 21014 22745
subst 21002 3034 6 23134 21000
mp 23130 23133 23135
mp 23103 23129 23136
= 7 20999
imp 23138 89
all 23139
imp 23140 89
= 379 173
imp 23142 89
all 23143
imp 23144 89
imp 191 14176
imp 23145 23146
spec 14181 198 14182
spec 23147 21025 23148
mp 178 23149 2338
= 198 21025
imp 21024 191
spec 115 198 2338
spec 23152 21025 23153
subst 21028 21025 461 21027 21039
subst 21024 461 21025 23155 21041
mp 23151 23154 23156
mp 23141 23150 23157
mp 23099 23137 23158
mp 23086 23095 23159
intro 23160
gen 23161
gen 23162
mp 498 23081 23163
intro 23164
= 3437 577
imp 23166 89
all 23167
imp 23168 89
* 117 64
= 23170 69
spec 23167 64 2338
* 132 2392
= 23173 1
* 483 5
* 3436 17
= 23176 3068
refl 23175
law 23178
subst 23177 483 17 2338 23179
= 1 23176
spec 12041 1 12042
spec 4667 5 23182
subst 23181 23175 23170 23183 23179
subst 23174 23175 69 23180 23184
mp 23171 23172 23185
intro 23186
mp 23169 2338 23187
intro 23188
gen 23189
mp 486 2338 23190
intro 23191
dne 23192
intro 23193
gen 23194
gen 23195
gen 23196
mp 495 23165 23197
intro 23198
+ 20571 1
= 23200 69
imp 23201 89
all 23202
imp 23203 89
= 461 20571
imp 23205 89
all 23206
imp 23207 89
= 23200 5
imp 23209 89
all 23210
imp 23211 89
imp 23212 474
imp 23208 23213
spec 22841 20571 22842
spec 23214 59 23215
= 51 20571
= 51 1
imp 23218 474
spec 115 51 2338
spec 23219 20571 23220
= 1 20571
refl 20571
law 23223
subst 23222 20571 51 20586 23224
mp 23217 23221 23225
mp 23208 23216 23226
= 23200 153
imp 23228 89
all 23229
imp 23230 89
imp 474 23231
imp 721 23232
= 18188 3436
imp 23234 89
all 23235
imp 23236 89
imp 113 23237
imp 588 23238
all 23239
spec 18203 5 18204
spec 23240 51 23241
spec 23233 1 23242
mp 470 23243 2338
mp 474 23244 2338
mp 23204 23227 23245
intro 23246
intro 23247
gen 23248
gen 23249
mp 482 23199 23250
intro 23251
imp 102 465
spec 180 0 2338
spec 23253 1 23254
mp 102 23255 7967
gen 23256
mp 466 23252 23257
intro 23258
= 51 250
imp 23260 89
all 23261
imp 23262 89
imp 23263 89
imp 248 23264
imp 23265 89
= 51 270
imp 23267 89
all 23268
imp 23269 89
imp 23270 89
imp 268 23271
imp 23272 89
= 51 289
imp 23274 89
all 23275
imp 23276 89
imp 23277 89
imp 287 23278
imp 23279 89
imp 23273 23280
imp 445 23281
all 23282
all 23283
imp 23266 89
imp 23284 23285
imp 23286 89
imp 23287 89
imp 23266 23288
imp 23289 89
imp 23290 89
all 23291
imp 23292 89
spec 458 51 2338
s 20571
= 242 23295
imp 23296 89
all 23297
imp 23298 89
* 1 23295
+ 23300 51
= 51 23301
imp 23302 89
all 23303
imp 23304 89
imp 23305 89
imp 23299 23306
imp 23307 89
* 173 51
s 23309
= 7 23310
imp 23311 89
all 23312
imp 23313 89
* 1 23310
+ 23315 5
= 51 23316
imp 23317 89
all 23318
imp 23319 89
imp 23320 89
imp 23314 23321
imp 23322 89
* 281 51
s 23324
= 280 23325
imp 23326 89
all 23327
imp 23328 89
* 1 23325
+ 23330 278
= 51 23331
imp 23332 89
all 23333
imp 23334 89
imp 23335 89
imp 23329 23336
imp 23337 89
imp 23323 23338
imp 445 23339
all 23340
all 23341
imp 23308 89
imp 23342 23343
imp 23344 89
imp 23345 89
imp 23308 23346
imp 23347 89
spec 23291 51 2338
+ 241 0
= 23350 23295
spec 23297 0 2338
= 23350 1
= 1 23295
= 23295 1
= 23295 198
refl 23295
law 23357
subst 23356 20571 51 20586 23358
subst 23355 241 3009 3060 23359
subst 23354 23295 3009 23360 23358
+ 3009 0
add0 3009
law 23363
= 23350 3312
refl 23350
law 23366
subst 23365 241 3009 3060 23367
subst 23353 23362 3009 23364 23368
subst 23353 3009 23295 23361 23369
mp 23351 23352 23370
intro 23371
mp 23299 2338 23372
* 0 23295
+ 23374 51
= 51 23375
spec 23303 0 2338
= 1 23375
= 23375 1
+ 0 51
spec 3 51 2338
= 23375 21025
= 23374 1
* 0 3009
spec 49 3009 2338
= 23374 48
refl 23374
law 23387
subst 23386 23295 3009 23360 23388
subst 23383 23384 0 23385 23389
refl 23375
law 23391
subst 23382 23374 0 23390 23392
subst 23379 23380 51 23381 23393
subst 23378 23375 51 23394 23392
mp 23376 23377 23395
intro 23396
mp 23305 23373 23397
intro 23398
mp 23308 2338 23399
mp 23342 2338 16693
mp 23308 23401 23399
intro 23402
mp 23345 23400 23403
intro 23404
mp 23348 23349 23405
intro 23406
mp 23293 23294 23407
intro 23408
mp 460 23259 23409
intro 23410
mp 237 2338 3333
spec 14181 1 14182
spec 20076 5 23413
mp 191 23414 2338
mp 209 23415 2338
mp 9466 16679 23416
intro 23417
dne 23418
intro 23419
mp 435 23412 23420
intro 23421
intro 23422
gen 23423
gen 23424
mp 441 23411 23425
intro 23426
imp 122 89
= 226 225
* 117 198
= 225 23430
imp 23431 8818
imp 1775 23432
= 23430 226
= 117 5
imp 23434 23435
imp 18130 23436
all 23437
spec 231 5 2338
spec 23438 17 23439
spec 23433 1 23440
imp 22868 592
spec 211 17 2338
spec 23442 5 23443
mp 23428 23444 2338
mp 603 23441 23445
* 117 6
= 1 23447
refl 225
law 23449
subst 23448 225 226 2338 23450
mp 23429 23446 23451
subst 4375 5 17 23452 4406
mp 37 2338 23453
intro 23454
= 23430 225
imp 23456 8816
imp 137 23457
* 132 198
= 23459 226
= 132 5
imp 23460 23461
imp 3234 23462
all 23463
spec 231 17 2338
spec 23464 5 23465
spec 23458 1 23466
mp 122 23467 2338
mp 227 23468 2338
mp 37 2338 23469
intro 23470
mp 23428 23455 23471
intro 23472
dne 23473
intro 23474
gen 23475
gen 23476
gen 23477
mp 235 23427 23478
intro 23479
= 22169 0
= 132 133
= 1 3453
refl 3104
law 23484
subst 23483 3104 117 3457 23485
subst 23482 0 1 8156 23486
subst 7741 118 17 2338 23487
intro 23488
= 22739 0
= 12294 0
imp 23491 196
spec 223 64 2338
spec 23492 1 23493
= 3163 1
= 1 22877
mulS 1 5
law 23497
refl 22169
law 23499
subst 23496 22169 22739 23498 23500
subst 23495 22169 0 2338 23501
mp 23490 23494 23502
mp 196 23489 23503
intro 23504
+ 23447 22169
+ 23447 0
= 23506 23507
+ 1 22877
= 23509 3312
= 22877 0
imp 23510 23511
+ 1 3348
= 23513 13
= 3348 5
imp 23514 23515
all 23516
spec 46 22169 2338
spec 23517 0 23518
spec 23512 23447 23519
* 132 173
+ 23521 22877
= 23522 1
* 118 6
* 3378 173
= 23525 1
* 17 6
* 117 173
= 23528 1
+ 23521 0
= 1 23530
add0 23447
law 23532
refl 23507
law 23534
subst 23531 23507 23447 23533 23535
= 1 23521
refl 23447
law 23538
subst 23537 23447 23527 2338 23539
subst 23529 23447 23507 23536 23540
= 23525 2089
refl 23524
law 23543
subst 23542 118 17 2338 23544
subst 23526 23527 23507 23541 23545
+ 3079 117
+ 64 23547
+ 1 23548
= 1 23525
* 3096 3034
* 3484 3072
= 23552 1
+ 1 64
+ 23554 23547
+ 3168 1
+ 5 12294
= 23556 23557
spec 22 64 3564
spec 23558 23547 23559
* 1 3034
* 117 3034
+ 23561 23562
* 5 3072
* 132 3072
+ 23564 23565
= 23566 1
+ 23554 23562
+ 3168 23565
= 23569 23556
= 23565 1
+ 117 3079
spec 3448 3079 3449
+ 3424 153
* 132 51
+ 23575 151
= 23576 1
+ 117 153
+ 132 151
= 23579 133
refl 23578
law 23581
subst 23580 153 3079 19850 23582
= 23576 21513
spec 53 117 2338
refl 23574
law 23586
subst 23584 3424 117 23585 23587
subst 23577 23578 23572 23583 23588
* 132 461
+ 23575 3437
= 23590 23591
spec 21328 51 21329
spec 23592 5 23593
subst 23571 23574 23572 23589 23594
subst 23571 23572 23547 23573 23595
refl 23568
law 23597
subst 23570 23562 23547 23596 23598
+ 1 23565
= 23566 23600
= 23564 1
+ 52 64
+ 3078 2392
+ 1 2392
= 23604 23605
refl 23603
law 23607
subst 23606 52 1 3083 23608
spec 3089 5 3091
subst 23602 23603 23554 23609 23610
refl 23563
law 23612
subst 23601 23561 23554 23611 23613
subst 23567 23568 23555 23599 23614
spec 3522 3034 3524
subst 23553 23563 23555 23615 23616
subst 23553 23555 23549 23560 23617
* 3096 6
* 3484 173
= 23620 3520
refl 23619
law 23622
subst 23621 6 3034 21014 23623
subst 23542 118 3096 3588 23544
subst 23526 23619 23551 23624 23625
subst 23526 23551 23549 23618 23626
subst 23550 23524 23549 23627 23544
+ 23547 23554
+ 4206 132
+ 23630 3168
= 23631 1
+ 64 117
+ 1 23633
+ 3079 23634
+ 2392 132
+ 5 23636
+ 4206 23637
= 23638 1
+ 3079 23633
+ 1 23640
+ 4206 23636
+ 5 23642
= 23643 8
+ 4206 12294
+ 2392 4209
= 23645 23646
spec 21412 64 21413
spec 23647 117 23648
refl 23641
law 23650
subst 23644 23640 23548 23649 23651
spec 21412 1 21413
spec 20456 23633 23653
subst 23639 23641 23549 23652 23654
+ 117 23554
+ 3079 23656
+ 132 3168
+ 4206 23658
= 23659 4209
= 23658 1
+ 117 64
+ 1 23662
+ 132 2392
+ 5 23664
= 23665 8
spec 3448 64 3449
refl 23663
law 23668
subst 23666 23662 23633 23667 23669
spec 3495 64 19012
subst 23661 23663 23634 23670 23671
refl 23657
law 23673
subst 23660 23656 23634 23672 23674
+ 23630 1
+ 4206 133
= 23676 23677
+ 11552 5
+ 23679 1
= 23680 21408
all 23681
spec 23 3079 2338
spec 23682 117 23683
spec 23678 23554 23684
subst 23632 23657 23635 23675 23685
subst 23632 23635 23549 23655 23686
+ 23547 22169
+ 23630 22877
= 23689 23676
= 22877 1
= 22877 59
subst 23692 6 3034 21014 23500
subst 23691 23561 23554 23611 23693
refl 23688
law 23695
subst 23690 22169 23554 23694 23696
= 23522 23509
= 23521 1
= 23521 3437
subst 23700 6 3034 21014 23539
subst 23699 23562 23547 23596 23701
refl 23506
law 23703
subst 23698 23447 23547 23702 23704
subst 23523 23688 23629 23697 23705
subst 23523 23629 23549 23687 23706
subst 23523 23549 23524 23628 23707
subst 23523 23524 23507 23546 23708
mp 23508 23520 23709
mp 23481 23505 23710
mp 8816 2338 23711
intro 23712
gen 23713
mp 121 2338 23714
intro 23715
dne 23716
intro 23717
intro 23718
gen 23719
gen 23720
gen 23721
mp 232 23480 23722
intro 23723
+ 5 198
= 23725 0
= 198 0
imp 23726 23727
imp 222 23728
all 23729
= 3312 0
imp 23731 236
ind 222
mp 23732 23733 3333
= 9 0
nz 8
law 23736
s 18
= 23738 1
+ 17 6
= 1 23740
addS 5 1
law 23742
refl 23725
law 23744
subst 23741 23725 9 23743 23745
subst 23739 23725 0 2338 23746
mp 23735 23737 23747
intro 23748
dne 23749
intro 23750
intro 23751
gen 23752
mp 23730 23734 23753
gen 23754
mp 224 23724 23755
intro 23756
spec 15619 1 15620
mp 113 23758 2338
mp 192 23759 2338
mp 191 23414 23760
mp 209 23761 2338
mp 9466 16679 23762
intro 23763
dne 23764
intro 23765
intro 23766
gen 23767
gen 23768
mp 220 23757 23769
intro 23770
spec 1768 1 2338
= 8835 1
= 1 138
refl 140
law 23775
subst 23774 140 17 2338 23776
subst 4303 17 140 23777 4371
= 8835 133
+ 117 198
+ 132 6
= 1 23781
= 23781 1
+ 117 461
+ 132 3034
= 23785 1
+ 51 118
+ 51 3378
= 23788 461
refl 23787
law 23790
subst 23789 118 3096 3588 23791
+ 132 461
+ 51 133
= 23793 23794
spec 19004 51 19005
spec 23795 1 23796
subst 23786 23787 3482 23792 23797
= 23781 133
refl 23780
law 23800
subst 23799 198 461 21041 23801
subst 23783 23784 3482 23798 23802
subst 23782 23780 3482 23803 23801
+ 3074 1
+ 3419 5
= 23806 1
+ 3419 1
= 23808 23794
spec 6082 117 6083
spec 23809 1 23810
subst 23807 23787 3482 23792 23811
= 8835 13
refl 379
law 23814
subst 23813 378 3074 3467 23815
subst 23773 23805 3482 23812 23816
subst 23773 3482 23780 23804 23817
subst 23779 198 5 21723 23818
subst 23773 140 17 23778 23819
mp 1733 23772 23820
intro 23821
mp 1770 2338 23822
intro 23823
gen 23824
mp 201 8169 23825
intro 23826
dne 23827
mp 1736 2338 23828
intro 23829
= 117 118
= 1 3104
refl 3102
law 23833
subst 23832 3102 17 3108 23834
subst 23831 0 1 8156 23835
subst 8820 25 5 2338 23836
mp 37 2338 23837
intro 23838
dne 23839
mp 1736 2338 23840
intro 23841
mp 197 23830 23842
intro 23843
dne 23844
mp 1736 2338 23845
intro 23846
gen 23847
mp 112 2338 23848
intro 23849
dne 23850
intro 23851
intro 23852
gen 23853
gen 23854
mp 216 23771 23855
intro 23856
imp 1319 8712
all 23858
imp 211 23859
all 23860
imp 102 89
imp 23862 2050
all 23863
ind 211
mp 102 2338 7967
intro 23866
dne 23867
intro 23868
gen 23869
mp 23864 23865 23870
spec 180 1 2338
spec 179 17 23872
spec 23442 1 2338
= 341 6
imp 23875 89
all 23876
imp 23877 89
imp 858 23878
spec 180 17 2338
spec 23879 1 23880
mp 126 23881 2338
subst 8825 198 5 21723 23882
mp 1736 2338 23883
intro 23884
mp 517 23874 23885
mp 509 23873 23886
subst 22864 198 5 21723 23887
mp 7983 2338 23888
intro 23889
gen 23890
mp 201 8169 23891
intro 23892
dne 23893
mp 8712 2338 23894
intro 23895
spec 102 6 2338
subst 8778 0 1 8156 23897
mp 8712 2338 23898
intro 23899
mp 197 23896 23900
intro 23901
dne 23902
intro 23903
gen 23904
intro 23905
gen 23906
mp 23861 23871 23907
mp 212 23857 23908
intro 23909
imp 23727 89
= 6 198
imp 23912 89
all 23913
imp 23914 89
imp 23911 23915
imp 203 23916
all 23917
imp 236 89
= 0 198
imp 23920 89
all 23921
imp 23922 89
imp 23919 23923
ind 203
mp 236 2338 3332
intro 23926
dne 23927
intro 23928
mp 23924 23925 23929
= 198 198
spec 23913 1 2338
refl 198
law 23933
mp 23931 23932 23934
intro 23935
intro 23936
intro 23937
gen 23938
mp 23918 23930 23939
mp 204 23910 23940
intro 23941
spec 115 1 2338
spec 114 5 23943
subst 4375 5 1 2338 4406
mp 7491 23944 23945
mp 209 23415 23946
mp 9466 16679 23947
intro 23948
intro 23949
gen 23950
gen 23951
mp 195 23942 23952
intro 23953
nz 1
law 23955
= 23725 3320
+ 1 6
= 23958 3312
= 6 0
imp 23959 23960
+ 1 173
= 23962 13
= 173 5
imp 23963 23964
all 23965
spec 46 198 2338
spec 23966 0 23967
spec 23961 5 23968
= 23740 1
= 1 3102
refl 3320
law 23972
subst 23971 3320 5 9746 23973
subst 20983 5 3320 23974 2338
+ 17 3034
= 23976 1
+ 17 461
= 23978 20992
spec 18849 51 18850
spec 23979 1 23980
subst 23977 3551 20980 20990 23981
= 23740 25
subst 23983 198 461 21041 23745
subst 23970 3550 20980 23982 23984
subst 23970 20980 7 21019 23985
subst 23970 7 3320 23975 23986
mp 23957 23969 23987
mp 23727 23956 23988
mp 89 2338 23989
intro 23990
gen 23991
mp 184 2338 23992
intro 23993
dne 23994
intro 23995
gen 23996
mp 187 23954 23997
intro 23998
spec 23143 1 2338
+ 378 5
= 24001 198
= 1 140
refl 25
law 24004
subst 24003 25 5 2338 24005
subst 4375 5 25 24006 4406
= 24001 1
+ 51 42
s 25
s 140
= 1 24011
= 24011 1
+ 42 51
+ 5 117
+ 24015 51
= 24016 1
+ 1 3072
spec 3552 17 3554
+ 1 2393
+ 5 2341
= 24021 8
refl 24020
law 24023
subst 24022 2393 3072 3099 24024
+ 24015 1
= 24026 18847
spec 22 17 3564
spec 24027 51 24028
subst 24017 24020 24018 24025 24029
subst 24017 24018 24009 24019 24030
s 42
= 1 24016
+ 42 0
s 24034
+ 24015 0
s 24036
= 24037 198
add0 42
law 24039
refl 24035
law 24041
subst 24038 24034 42 24040 24042
addS 42 0
law 24044
subst 24017 24035 24032 24043 24045
refl 24014
law 24047
subst 24033 24014 24032 24046 24048
= 24011 198
spec 3097 1 3098
refl 24010
law 24052
subst 24050 25 42 24051 24053
subst 24013 24032 24014 24049 24054
subst 24013 24014 24009 24031 24055
subst 24012 24010 24009 24056 24053
+ 3074 5
= 24058 1
+ 51 140
= 24060 461
refl 20992
law 24062
subst 24061 25 42 24051 24063
= 23805 23787
spec 6082 17 6083
spec 24065 1 24066
subst 24059 20992 24009 24064 24067
= 24001 13
refl 174
law 24070
subst 24069 173 3072 3118 24071
subst 24008 20991 24009 24068 24072
subst 24008 24009 24010 24057 24073
subst 24002 25 5 24007 24074
mp 175 24000 24075
intro 24076
mp 23145 2338 24077
intro 24078
gen 24079
mp 112 2338 24080
intro 24081
dne 24082
intro 24083
gen 24084
gen 24085
mp 181 23999 24086
intro 24087
spec 135 1 2338
+ 118 5
= 24090 18
= 7640 118
= 3378 117
imp 24092 24093
= 16158 8
= 16157 5
imp 24095 24096
all 24097
spec 40 118 2338
spec 24098 17 24099
spec 24094 5 24100
+ 3378 17
= 24102 1
+ 1 24015
+ 138 5
= 1 24105
= 24105 1
+ 17 132
+ 24108 5
= 24109 1
+ 5 3096
spec 32 117 18865
+ 17 3378
= 24113 25
refl 18847
law 24115
subst 24114 118 3096 3588 24116
+ 24108 1
+ 17 133
= 24118 24119
spec 4214 117 4215
spec 24120 1 24121
subst 24110 18847 24111 24117 24122
subst 24110 24111 24104 24112 24123
= 24105 13
spec 3448 5 3449
refl 164
law 24127
subst 24125 140 24015 24126 24128
subst 24107 24026 24104 24124 24129
subst 24106 164 24104 24130 24128
+ 3096 5
+ 3484 17
= 24133 1
+ 1 140
+ 5 138
= 24136 8
refl 24135
law 24138
subst 24137 140 24015 24126 24139
spec 3563 5 3565
subst 24134 24135 24104 24140 24141
= 24102 42
refl 24090
law 24144
subst 24143 118 3096 3588 24145
subst 24103 24132 24104 24142 24146
subst 24103 24104 164 24131 24147
subst 24103 164 18 2338 24148
mp 24091 24101 24149
mp 119 24089 24150
intro 24151
mp 137 2338 24152
intro 24153
gen 24154
mp 167 2338 24155
intro 24156
dne 24157
intro 24158
gen 24159
gen 24160
gen 24161
mp 172 24088 24162
intro 24163
+ 12045 1
= 24165 151
imp 24166 89
all 24167
imp 24168 89
+ 12047 1
= 24170 12045
imp 24171 89
all 24172
imp 24173 89
+ 3079 3437
+ 12045 24175
= 24176 151
spec 24172 24175 2338
+ 4206 64
+ 12047 24179
= 24180 3043
= 1 18447
refl 703
law 24183
subst 24182 703 132 2338 24184
subst 3377 132 703 24185 3404
* 18447 5
+ 4206 24187
+ 12047 24188
* 18447 1
= 24189 24190
subst 3379 118 17 2338 3401
subst 4303 17 118 24192 4371
= 24189 1
+ 3079 11552
+ 12084 24195
+ 64 24196
* 703 118
* 18447 3378
= 1 24199
= 24199 1
+ 5 239
* 24202 3096
+ 17 380
* 24204 3484
= 24205 1
+ 64 3079
+ 12084 11552
+ 24207 24208
+ 2392 4206
+ 7237 11569
+ 24210 24211
= 24212 1
+ 3079 24208
+ 64 24214
+ 4206 24211
+ 2392 24216
= 24217 12294
+ 4206 18521
+ 7237 4209
= 24219 24220
spec 21412 12084 21413
spec 24221 11552 24222
refl 24215
law 24224
subst 24218 24214 24196 24223 24225
+ 24210 1
= 24227 23646
spec 13172 3079 13173
spec 24228 24208 24229
subst 24213 24215 24197 24226 24230
* 5 3096
* 239 3096
+ 24232 24233
* 17 3484
* 380 3484
+ 24235 24236
= 24237 1
+ 24207 24233
+ 24210 24236
= 24240 24227
= 24236 1
+ 7611 12045
+ 7244 12047
= 24244 1
+ 12084 12045
+ 7237 12047
= 24247 18521
refl 24246
law 24249
subst 24248 12045 11552 12050 24250
+ 1 12047
= 24244 24252
refl 24243
law 24254
subst 24253 7611 12084 12096 24255
subst 24245 24246 24208 24251 24256
* 380 8
+ 7244 4662
= 24258 24259
spec 4869 1 4870
spec 24260 117 24261
subst 24242 24243 24208 24257 24262
refl 24239
law 24264
subst 24241 24233 24208 24263 24265
+ 1 24236
= 24237 24267
= 24235 1
+ 59 3079
+ 69 4206
= 24271 4232
refl 24270
law 24273
subst 24272 59 64 12304 24274
spec 72 117 12705
subst 24269 24270 24207 24275 24276
refl 24234
law 24278
subst 24268 24232 24207 24277 24279
subst 24238 24239 24209 24266 24280
* 24204 1
+ 70 4662
= 24282 24283
spec 4259 239 4260
spec 24284 3096 24285
subst 24206 24234 24209 24281 24286
subst 24206 24209 24197 24231 24287
* 24202 118
* 24204 3378
= 24290 24282
refl 24289
law 24292
subst 24291 118 3096 3588 24293
* 1 3378
= 24199 24295
spec 10795 5 10796
refl 24198
law 24298
subst 24296 703 24202 24297 24299
subst 24201 24289 24203 24294 24300
subst 24201 24203 24197 24288 24301
subst 24200 24198 24197 24302 24299
+ 12084 3079
+ 64 24304
+ 11552 24305
+ 7237 4206
+ 2392 24307
+ 11569 24308
= 24309 1
+ 11552 24304
+ 64 24311
+ 11569 24307
+ 2392 24313
= 24314 12294
= 24313 1
+ 11552 3079
+ 12084 24317
+ 11569 4206
+ 7237 24319
= 24320 18521
+ 11569 1
+ 1 11569
= 24322 24323
spec 15 11552 2338
spec 24324 3079 24325
refl 24318
law 24327
subst 24321 24317 24195 24326 24328
+ 11569 18521
+ 7237 24322
= 24330 24331
+ 4620 8
+ 4620 1
+ 5 24334
= 24333 24335
all 24336
spec 34 11552 2338
spec 24337 12084 24338
spec 24332 3079 24339
subst 24316 24318 24196 24329 24340
refl 24312
law 24342
subst 24315 24311 24196 24341 24343
+ 11569 12294
+ 2392 24322
= 24345 24346
spec 24337 64 24338
spec 24347 24304 24348
subst 24310 24312 24197 24344 24349
* 703 1
+ 3079 24351
+ 11552 24352
+ 11569 24188
= 24354 24322
= 24188 1
+ 64 12084
+ 3079 24357
+ 2392 7237
+ 4206 24359
= 24360 1
+ 3079 12084
+ 64 24362
+ 4206 7237
+ 2392 24364
= 24365 12294
spec 21273 12084 21274
refl 24363
law 24368
subst 24366 24362 24304 24367 24369
spec 23647 12084 23648
subst 24361 24363 24305 24370 24371
= 24188 4209
= 24187 1
* 24202 1
* 24204 5
= 24376 1
+ 59 7611
+ 69 7244
= 24379 1
+ 64 7611
+ 2392 7244
= 24382 12294
refl 24381
law 24384
subst 24383 7611 12084 12096 24385
= 24379 7890
refl 24378
law 24388
subst 24387 59 64 12304 24389
subst 24380 24381 24357 24386 24390
spec 24284 1 24285
subst 24377 24378 24357 24391 24392
= 24187 64
refl 24351
law 24395
subst 24394 703 24202 24297 24396
subst 24374 24375 24357 24393 24397
refl 24352
law 24399
subst 24373 24351 24357 24398 24400
subst 24356 24358 24305 24372 24401
refl 24353
law 24403
subst 24355 24352 24305 24402 24404
+ 1 24188
= 24189 24406
+ 12045 24352
refl 24408
law 24409
subst 24407 12045 11552 12050 24410
subst 24194 24353 24306 24405 24411
subst 24194 24306 24197 24350 24412
subst 24194 24197 24198 24303 24413
subst 24191 118 17 24193 24414
subst 24181 703 132 24186 24415
mp 24177 24178 24416
intro 24417
mp 24174 2338 24418
intro 24419
gen 24420
mp 121 2338 24421
intro 24422
dne 24423
mp 24169 2338 24424
intro 24425
gen 24426
mp 136 2338 24427
intro 24428
dne 24429
intro 24430
intro 24431
gen 24432
gen 24433
gen 24434
gen 24435
mp 163 24164 24436
intro 24437
+ 1038 1
= 24439 138
imp 24440 89
all 24441
imp 24442 89
+ 8540 1
= 24444 1038
imp 24445 89
all 24446
imp 24447 89
+ 1038 8
= 24449 138
spec 24446 8 2338
+ 8540 18
= 24452 3096
+ 18447 1
= 24452 24454
= 24452 1
+ 117 239
+ 5 24457
+ 1 24458
+ 703 118
+ 18447 3378
= 1 24461
= 24461 1
+ 24202 3096
+ 24204 3484
= 24465 1
+ 1 24457
+ 5 24467
spec 32 24457 18865
+ 239 3096
+ 5 24470
+ 380 3484
+ 17 24472
= 24473 25
= 24472 1
+ 1 1038
+ 5 8540
= 24477 8
spec 10795 117 10796
refl 24476
law 24480
subst 24478 1038 24457 24479 24481
spec 10668 1 10669
spec 6022 117 24483
subst 24475 24476 24467 24482 24484
refl 24471
law 24486
subst 24474 24470 24467 24485 24487
+ 24204 1
+ 17 1109
= 24489 24490
spec 4214 239 4215
spec 24491 3096 24492
subst 24466 24471 24468 24488 24493
subst 24466 24468 24459 24469 24494
+ 24202 118
+ 24204 3378
= 24497 24489
refl 24496
law 24499
subst 24498 118 3096 3588 24500
+ 1 3378
= 24461 24502
refl 24460
law 24504
subst 24503 703 24202 24297 24505
subst 24463 24496 24464 24501 24506
subst 24463 24464 24459 24495 24507
subst 24462 24460 24459 24508 24505
+ 24457 13
+ 132 380
+ 24511 4199
= 24512 1
+ 1 24202
+ 117 24514
+ 5 24204
+ 132 24516
= 24517 1
+ 117 24202
+ 1 24519
+ 132 24204
+ 5 24521
= 24522 8
+ 132 25
= 24524 24119
spec 19004 5 19005
spec 24525 239 24526
refl 24520
law 24528
subst 24523 24519 24458 24527 24529
spec 3495 24202 19012
subst 24518 24520 24459 24530 24531
+ 239 13
+ 117 24533
+ 380 4199
+ 132 24535
= 24536 133
= 24535 1
+ 1 703
+ 5 18447
= 24540 8
refl 24539
law 24542
subst 24541 703 24202 24297 24543
spec 6022 5 24483
subst 24538 24539 24514 24544 24545
refl 24534
law 24547
subst 24537 24533 24514 24546 24548
+ 24511 1
+ 132 1109
= 24550 24551
= 7651 19001
all 24553
spec 23 117 2338
spec 24554 239 24555
spec 24552 13 24556
subst 24513 24534 24515 24549 24557
subst 24513 24515 24459 24532 24558
+ 24457 8
+ 24511 18
= 24561 24550
refl 24560
law 24563
subst 24562 8 13 18807 24564
+ 1 18
= 24452 24566
refl 24449
law 24568
subst 24567 1038 24457 24479 24569
subst 24456 24560 24510 24565 24570
subst 24456 24510 24459 24559 24571
subst 24456 24459 24460 24509 24572
subst 24455 118 17 24193 24573
subst 24453 703 132 24186 24574
mp 24450 24451 24575
intro 24576
mp 24448 2338 24577
intro 24578
gen 24579
mp 121 2338 24580
intro 24581
dne 24582
mp 24443 2338 24583
intro 24584
gen 24585
mp 136 2338 24586
intro 24587
dne 24588
intro 24589
intro 24590
gen 24591
gen 24592
gen 24593
gen 24594
mp 150 24438 24595
intro 24596
= 3493 17
spec 23059 8 2338
+ 239 18
= 24600 1
= 24600 13
= 1 16157
subst 24603 3378 117 2338 16282
subst 8433 117 3378 24604 8435
+ 1 3484
+ 16157 5
= 1 24607
= 24607 1
+ 16446 5
= 24610 1
+ 5 3447
spec 32 132 18865
+ 17 703
= 24614 25
spec 13152 1 13153
refl 3494
law 24617
subst 24615 133 3447 24616 24618
+ 16446 1
+ 17 2155
= 24620 24621
spec 4214 132 4215
spec 24622 1 24623
subst 24611 3494 24612 24619 24624
subst 24611 24612 24606 24613 24625
= 24607 13
spec 13152 5 13153
refl 7640
law 24629
subst 24627 3378 3484 24628 24630
subst 24609 3562 24606 24626 24631
subst 24608 7640 24606 24632 24630
+ 132 13
+ 239 4199
= 24635 1
+ 5 16157
= 24637 8
refl 24502
law 24639
subst 24638 3378 3484 24628 24640
spec 6023 1 6024
spec 19003 5 24642
subst 24636 24502 24606 24641 24643
= 24600 2155
refl 3493
law 24646
subst 24645 8 13 18807 24647
subst 24601 24634 24606 24644 24648
subst 24601 24606 7640 24633 24649
subst 24602 3378 117 24605 24650
subst 24601 118 17 24193 24651
mp 24598 24599 24652
intro 24653
mp 23061 2338 24654
intro 24655
gen 24656
mp 121 2338 24657
intro 24658
dne 24659
mp 18130 2338 24660
intro 24661
gen 24662
mp 121 2338 24663
intro 24664
dne 24665
intro 24666
intro 24667
gen 24668
gen 24669
gen 24670
mp 131 24597 24671
intro 24672
spec 111 0 2338
= 3102 1
subst 24675 5 1 2338 9746
mp 3321 24674 24676
intro 24677
intro 24678
gen 24679
gen 24680
mp 116 24673 24681
intro 24682
= 21025 198
spec 105 51 2338
= 1 6
subst 24686 198 461 21041 23934
subst 21029 461 198 24687 21027
mp 24684 24685 24688
intro 24689
gen 24690
mp 108 24683 24691
intro 24692
spec 100 1 2338
spec 3 1 2338
mp 3 24694 24695
intro 24696
gen 24697
mp 103 24693 24698
intro 24699
= 3312 1
spec 95 0 2338
mp 24701 24702 3327
intro 24703
gen 24704
mp 98 24700 24705
intro 24706
= 7581 0
spec 90 0 2338
mul0 1
law 24710
mp 24708 24709 24711
intro 24712
gen 24713
mp 93 24707 24714
intro 24715
* 69 198
* 17 226
= 24717 24718
imp 84 24719
all 24720
* 5 7581
= 409 24722
ind 84
* 69 0
= 24725 1
* 5 0
* 17 0
= 24728 70
= 1 24727
refl 7581
law 24731
subst 24730 7581 0 24711 24732
refl 24727
law 24734
subst 24729 0 7581 24733 24735
= 1 24728
mul0 5
law 24738
subst 24737 24727 0 24739 24735
subst 4497 24727 24722 24736 24740
mul0 59
law 24742
subst 24726 0 24722 24741 24743
mp 24723 24724 24744
* 577 6
= 24746 1
+ 82 69
* 577 5
+ 24749 577
= 24750 1
+ 83 69
+ 21646 577
= 24753 1
+ 59 5
* 17 24755
+ 69 17
* 117 24757
= 24758 483
= 1 23527
mulS 5 1
law 24761
refl 226
law 24763
subst 24760 226 24755 24762 24764
refl 24756
law 24766
subst 24759 24755 226 24765 24767
= 1 24758
+ 69 1
* 117 24770
+ 21646 483
= 24771 24772
spec 3440 59 3441
spec 24773 5 24774
subst 24769 24756 24752 24775 24767
subst 24754 24756 24718 24768 24776
= 24750 3191
refl 24748
law 24779
subst 24778 82 83 2338 24780
subst 24751 24752 24718 24777 24781
mulS 69 1
law 24783
subst 24747 24748 24718 24782 24784
intro 24785
gen 24786
mp 24721 24745 24787
gen 24788
gen 24789
mp 87 24716 24790
intro 24791
* 3258 5
= 24793 1
* 1 18
* 5 3258
= 24796 1
+ 3068 64
+ 3079 2392
= 24799 1
+ 70 64
+ 153 2392
= 24802 3354
spec 66 1 2338
spec 65 5 24804
refl 24801
law 24806
subst 24803 64 59 24805 24807
= 24799 23605
spec 65 17 24804
refl 24798
law 24811
subst 24809 3068 70 24810 24812
subst 24800 24801 77 24808 24813
* 5 118
+ 3079 59
= 24815 24816
spec 73 17 3090
spec 24817 5 24818
subst 24797 24798 77 24814 24819
* 3258 1
* 1 3258
= 24821 24822
spec 66 18 2338
spec 24823 1 24824
subst 24794 24795 77 24820 24825
gen 24826
gen 24827
gen 24828
mp 81 24792 24829
intro 24830
* 17 23725
+ 69 225
= 24832 24833
imp 72 24834
all 24835
* 5 3312
+ 59 24727
= 24837 24838
ind 72
* 17 3320
= 24841 1
= 69 1
+ 59 0
+ 69 0
= 24845 24770
refl 24844
law 24847
subst 24846 0 24727 24740 24848
= 1 24845
add0 59
law 24851
subst 24850 24844 59 24852 24848
subst 24843 24844 24838 24849 24853
= 24841 70
refl 24837
law 24856
subst 24855 3312 1 3327 24857
subst 24842 59 24838 24854 24858
mp 24839 24840 24859
* 117 23740
= 24861 1
* 17 9
* 117 23738
= 24864 1
+ 68 17
* 117 18
+ 24867 117
= 24868 1
+ 71 17
+ 577 153
+ 24871 117
= 24872 1
+ 70 17
+ 69 24874
+ 153 117
+ 577 24876
+ 577 1
= 24877 24878
mulS 17 1
law 24880
subst 23448 225 24874 24881 23450
refl 24875
law 24883
subst 24879 24874 225 24882 24884
+ 24871 1
+ 577 3354
= 24886 24887
+ 3510 5
+ 24889 1
+ 3510 8
= 24890 24891
all 24892
spec 23 69 2338
spec 24893 70 24894
spec 24888 17 24895
subst 24873 24875 24833 24885 24896
= 24868 3096
refl 24866
law 24899
subst 24898 68 71 2338 24900
subst 24869 24870 24833 24897 24901
mulS 17 8
law 24903
subst 24865 24866 24833 24902 24904
= 24861 483
refl 24832
law 24907
subst 24906 23725 9 23743 24908
subst 24862 24863 24833 24905 24909
intro 24910
gen 24911
mp 24836 24860 24912
gen 24913
gen 24914
mp 75 24831 24915
intro 24916
= 226 22505
imp 65 24918
all 24919
= 7581 48
ind 65
= 24727 1
subst 24923 0 48 4414 24711
mp 24921 24922 24924
= 23527 1
= 24757 1
+ 64 5
= 1 15635
spec 62 1 2338
spec 61 5 24930
refl 22505
law 24932
subst 24929 22505 24928 24931 24933
= 24757 42
refl 24755
law 24936
subst 24935 59 64 2338 24937
subst 24927 24928 22505 24934 24938
subst 24926 24755 22505 24939 24762
intro 24940
gen 24941
mp 24920 24925 24942
gen 24943
mp 67 24917 24944
intro 24945
* 6 198
+ 226 198
= 24947 24948
imp 61 24949
all 24950
+ 7581 0
= 22628 24952
ind 61
= 22632 1
+ 24727 0
= 1 24956
add0 7581
law 24958
refl 24952
law 24960
subst 24957 24952 7581 24959 24961
subst 4497 7581 24952 24962 24733
subst 24955 0 24952 24963 22636
mp 24953 24954 24964
* 173 6
= 24966 1
+ 278 173
= 24968 1
+ 60 6
+ 69 5
+ 24971 173
= 24972 1
+ 60 5
s 24974
+ 24971 17
s 24976
= 24977 1
+ 24755 1
s 24979
+ 24757 5
s 24981
= 24982 1
+ 24755 198
+ 24757 6
= 24985 23958
refl 24984
law 24987
subst 24986 24755 226 24765 24988
= 1 24985
addS 24755 1
law 24991
subst 24990 24984 24980 24992 24988
subst 24983 24984 24948 24989 24993
= 24977 198
+ 24971 1
+ 24770 5
= 24996 24997
+ 673 1
+ 24878 5
= 24999 25000
all 25001
spec 29 59 2338
spec 25002 1 25003
spec 24998 5 25004
refl 24975
law 25006
subst 24995 24974 24979 25005 25007
subst 24978 24980 24948 24994 25008
addS 60 5
law 25010
subst 24973 24975 24948 25009 25011
= 24968 23962
subst 25013 58 60 2338 22752
subst 24969 24970 24948 25012 25014
mulS 6 1
law 25016
subst 24967 22750 24948 25015 25017
intro 25018
gen 25019
mp 24951 24965 25020
gen 25021
mp 63 24946 25022
intro 25023
* 51 198
= 25025 198
imp 56 25026
all 25027
* 51 0
= 25029 0
ind 56
mul0 51
law 25032
mp 25030 25031 25033
* 51 6
= 25035 1
+ 55 51
+ 243 51
= 25038 1
+ 55 0
s 25040
+ 243 0
s 25042
= 25043 1
s 55
= 244 198
refl 25045
law 25047
subst 25046 55 1 2338 25048
= 25043 198
add0 55
law 25051
refl 25041
law 25053
subst 25050 25040 55 25052 25054
subst 25044 25045 198 25049 25055
addS 55 0
law 25057
subst 25039 25041 198 25056 25058
mulS 51 1
law 25060
subst 25036 25037 198 25059 25061
intro 25062
gen 25063
mp 25028 25034 25064
mp 57 25024 25065
intro 25066
= 3078 1
+ 7581 1
+ 24727 5
= 25070 1
= 25070 13
refl 25069
law 25073
subst 25072 7581 0 24711 25074
subst 25071 2 1 24695 25075
mulS 1 0
law 25077
subst 25068 25069 1 25076 25078
gen 25079
mp 54 25067 25080
intro 25081
* 0 198
= 25083 0
imp 49 25084
all 25085
* 0 0
= 25087 0
ind 49
mul0 0
law 25090
mp 25088 25089 25091
* 0 6
= 25093 1
+ 48 0
+ 4373 0
= 25096 1
add0 48
law 25098
subst 25097 48 0 2338 25099
mulS 0 1
law 25101
subst 25094 25095 0 25100 25102
intro 25103
gen 25104
mp 25086 25092 25105
mp 50 25082 25106
intro 25107
= 118 25
imp 25109 8816
= 133 8
imp 25111 23461
all 25112
spec 40 17 2338
spec 25113 5 25114
spec 25110 1 25115
= 24015 1
spec 14 5 21026
subst 25117 13 8 25118 2338
subst 3257 42 8 25119 24051
mp 36 25116 25120
intro 25121
gen 25122
gen 25123
gen 25124
mp 47 25108 25125
intro 25126
+ 17 198
= 25128 23725
imp 25129 37
imp 38 25130
all 25131
= 3320 3312
imp 25133 109
ind 38
subst 24675 3312 1 3327 2338
subst 9180 3320 1 25136 23974
intro 25137
mp 25134 25135 25138
= 24010 9
inj 25 8
law 25141
+ 117 6
= 25143 1
subst 25144 23725 9 23743 2338
= 1 25143
addS 17 1
law 25147
refl 25128
law 25149
subst 25146 25128 24010 25148 25150
subst 24013 25128 9 25145 25151
mp 25140 25142 25152
mp 36 2338 25153
intro 25154
intro 25155
gen 25156
mp 25132 25139 25157
gen 25158
gen 25159
mp 41 25127 25160
intro 25161
+ 117 18
= 25163 1
+ 3258 5
= 25165 1
+ 4199 1
+ 4201 1
= 25168 19260
spec 4214 17 4215
spec 25169 1 25170
= 25165 13
refl 19
law 25173
subst 25172 18 4199 4272 25174
subst 25166 25167 31 25171 25175
= 1 25165
+ 3258 1
= 25178 19259
spec 11056 5 11057
spec 25179 1 25180
subst 25177 19 20 25181 25174
subst 25164 19 31 25176 25182
gen 25183
gen 25184
gen 25185
mp 35 25162 25186
intro 25187
+ 17 13
+ 140 17
= 1 25190
spec 11056 1 11057
spec 4213 5 25192
refl 26
law 25194
subst 25191 26 25189 25193 25195
= 25163 118
refl 20
law 25198
subst 25197 8 13 18807 25199
subst 25164 25189 26 25196 25200
subst 25166 20 26 25201 25181
gen 25202
gen 25203
gen 25204
mp 30 25188 25205
intro 25206
+ 18 198
+ 17 23725
= 25208 25209
imp 21 25210
all 25211
+ 8 0
+ 5 3312
= 25213 25214
ind 21
+ 18 0
= 25217 1
= 18 25
= 1 3320
refl 3312
law 25221
subst 25220 3312 1 3327 25222
subst 25219 1 3312 25223 9346
add0 8
law 25225
subst 25218 8 25214 25224 25226
mp 25215 25216 25227
+ 3258 6
= 25229 1
s 19
s 25165
= 25232 1
s 20
s 25163
= 25235 1
+ 17 9
+ 117 23738
= 25238 118
refl 25237
law 25240
subst 25239 9 23725 23746 25241
= 1 25238
addS 17 8
law 25244
subst 25243 25237 25234 25245 25241
subst 25236 25237 25209 25242 25246
= 25232 198
refl 25231
law 25249
subst 25248 19 20 2338 25250
subst 25233 25234 25209 25247 25251
addS 18 1
law 25253
subst 25230 25231 25209 25252 25254
intro 25255
gen 25256
mp 25212 25228 25257
gen 25258
gen 25259
mp 24 25207 25260
intro 25261
= 23725 20975
imp 14 25263
all 25264
= 3312 2
ind 14
= 1 7641
refl 2
law 25269
subst 25268 2 1 24695 25270
subst 3321 1 2 25271 3327
mp 25266 25267 25272
s 13
= 1 20978
spec 11 1 2338
spec 10 5 25276
subst 25275 20975 25274 25277 21043
= 23738 198
refl 9
law 25280
subst 25279 8 13 2338 25281
subst 23739 25274 20975 25278 25282
subst 23970 9 20975 25283 23743
intro 25284
gen 25285
mp 25265 25273 25286
gen 25287
mp 16 25262 25288
intro 25289
+ 6 198
s 23725
= 25291 25292
imp 10 25293
all 25294
+ 198 0
= 25296 21030
ind 10
+ 6 0
= 25299 1
subst 23912 1 3312 25223 23934
add0 198
law 25302
subst 25300 198 21030 25301 25303
mp 25297 25298 25304
+ 173 6
= 25306 1
s 7
s 20981
= 25309 1
s 9
s 23738
= 25312 198
refl 25311
law 25314
subst 25313 9 23725 23746 25315
= 25309 198
refl 25308
law 25318
subst 25317 7 9 2338 25319
subst 25310 25311 25292 25316 25320
addS 6 1
law 25322
subst 25307 25308 25292 25321 25323
intro 25324
gen 25325
mp 25295 25305 25326
gen 25327
mp 12 25290 25328
intro 25329
+ 0 198
= 25331 198
imp 3 25332
all 25333
+ 0 0
= 25335 0
ind 3
mp 25336 25337 9409
+ 0 6
= 25339 1
s 2
s 7641
= 25342 198
refl 25341
law 25344
subst 25343 2 1 2338 25345
addS 0 1
law 25347
subst 25340 25341 198 25346 25348
intro 25349
gen 25350
mp 25334 25338 25351
mp 4 25330 25352"
open GosperWitnessPA.Peanis.ReplayBlock
theorem goalOk : allowed GosperWitnessPA.Peanis.Theory.pa target := by decide +kernel
noncomputable def part0 := take GosperWitnessPA.Peanis.Theory.pa (start certificate) 24
theorem result0 : part0.passed := by decide +kernel
noncomputable def part1 := take GosperWitnessPA.Peanis.Theory.pa part0.rest 12
theorem result1 : part1.passed := by decide +kernel
noncomputable def part2 := take GosperWitnessPA.Peanis.Theory.pa part1.rest 11
theorem result2 : part2.passed := by decide +kernel
noncomputable def part3 := take GosperWitnessPA.Peanis.Theory.pa part2.rest 2
theorem result3 : part3.passed := by decide +kernel
noncomputable def part4 := take GosperWitnessPA.Peanis.Theory.pa part3.rest 2
theorem result4 : part4.passed := by decide +kernel
noncomputable def part5 := take GosperWitnessPA.Peanis.Theory.pa part4.rest 2
theorem result5 : part5.passed := by decide +kernel
noncomputable def part6 := take GosperWitnessPA.Peanis.Theory.pa part5.rest 5
theorem result6 : part6.passed := by decide +kernel
noncomputable def part7 := take GosperWitnessPA.Peanis.Theory.pa part6.rest 6
theorem result7 : part7.passed := by decide +kernel
noncomputable def part8 := take GosperWitnessPA.Peanis.Theory.pa part7.rest 8
theorem result8 : part8.passed := by decide +kernel
noncomputable def part9 := take GosperWitnessPA.Peanis.Theory.pa part8.rest 1
theorem result9 : part9.passed := by decide +kernel
noncomputable def part10 := take GosperWitnessPA.Peanis.Theory.pa part9.rest 1
theorem result10 : part10.passed := by decide +kernel
noncomputable def part11 := take GosperWitnessPA.Peanis.Theory.pa part10.rest 8
theorem result11 : part11.passed := by decide +kernel
noncomputable def part12 := take GosperWitnessPA.Peanis.Theory.pa part11.rest 1
theorem result12 : part12.passed := by decide +kernel
noncomputable def part13 := take GosperWitnessPA.Peanis.Theory.pa part12.rest 3
theorem result13 : part13.passed := by decide +kernel
theorem bodyOk : done GosperWitnessPA.Peanis.Theory.pa target part13.rest := by decide +kernel
theorem verified : GosperWitnessPA.Peanis.accept GosperWitnessPA.Peanis.Theory.pa target certificate := 
  finish GosperWitnessPA.Peanis.Theory.pa target certificate goalOk
    (link GosperWitnessPA.Peanis.Theory.pa target (start certificate) 24 result0
    (link GosperWitnessPA.Peanis.Theory.pa target part0.rest 12 result1
    (link GosperWitnessPA.Peanis.Theory.pa target part1.rest 11 result2
    (link GosperWitnessPA.Peanis.Theory.pa target part2.rest 2 result3
    (link GosperWitnessPA.Peanis.Theory.pa target part3.rest 2 result4
    (link GosperWitnessPA.Peanis.Theory.pa target part4.rest 2 result5
    (link GosperWitnessPA.Peanis.Theory.pa target part5.rest 5 result6
    (link GosperWitnessPA.Peanis.Theory.pa target part6.rest 6 result7
    (link GosperWitnessPA.Peanis.Theory.pa target part7.rest 8 result8
    (link GosperWitnessPA.Peanis.Theory.pa target part8.rest 1 result9
    (link GosperWitnessPA.Peanis.Theory.pa target part9.rest 1 result10
    (link GosperWitnessPA.Peanis.Theory.pa target part10.rest 8 result11
    (link GosperWitnessPA.Peanis.Theory.pa target part11.rest 1 result12
    (link GosperWitnessPA.Peanis.Theory.pa target part12.rest 3 result13 bodyOk))))))))))))))
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((((∀ n2 : Nat, ((((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0) → False)) → False) → (n1 = 0)) → ((((∀ n2 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n0) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n8) + n10) = n2) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, ((((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n10 : Nat, ((n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))) → False)) → False) → False)) → False))))) → (((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n4 * n5) * n1) = n3) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((∀ n2 : Nat, ((((n0 + (Nat.succ 0)) * n2) = n1) → False)) → False)))) :=
  GosperWitnessPA.Peanis.export_negative verified GosperWitnessPA.Peanis.emptyEnv

theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, ((((∃ n2 : Nat, (((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) + n2) = n0)) → (n1 = 0)) ∧ ((∃ n2 : Nat, ((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 + n2) = ((Nat.succ (Nat.succ 0)) * n0)) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = ((Nat.succ (Nat.succ 0)) * n0))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n3) + n8) = (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ ((Nat.succ (Nat.succ 0)) * n0)) * n7))) + n3)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n0)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n4) + n8) = (Nat.succ ((Nat.succ n0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n0) * n7))) + n4)))))))) ∧ ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ (Nat.succ 0)) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + (Nat.succ 0))))) ∧ ((∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n8) + n10) = n2)) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) → ((∃ n10 : Nat, (((Nat.succ ((Nat.succ n8) * n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n10 : Nat, (n6 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + ((Nat.succ n8) * n9))))))))) ∧ ((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n2) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n2) * n7))) + n5)))))))) ∧ (((n4 * n5) * n1) = n3))))))))))) → (∃ n2 : Nat, (((n0 + (Nat.succ 0)) * n2) = n1))))) :=
  GosperWitnessPA.Peanis.export_correct verified GosperWitnessPA.Peanis.emptyEnv em

#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end GosperWitnessReplay

-- Peanlib's external checks, appended verbatim after the released emitter.
-- These conclusions use only the accepted PA certificate and the definitions
-- and theorems in its standalone Lean source.
namespace GosperWitnessReplay
open GosperWitnessPA.Peanis

theorem paProof :
    target.scoped 0 0 ∧ target.firstOrder ∧ Derives .pa [] target :=
  (accept_iff (m := .pa) (p := target)).mp ⟨certificate, verified⟩

theorem paSound (ρ : Env) : Holds ρ target :=
  accept_sound verified ρ

theorem paConsistent : ¬ Derives .pa [] .bot :=
  consistent .pa

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent

open Lean in
run_cmd do
  for n in [``verified, ``paProof, ``paSound, ``paConsistent] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"

end GosperWitnessReplay
