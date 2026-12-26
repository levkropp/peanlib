-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact ZsqrtdScalarReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace ZsqrtdScalarPA.Peanis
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

end ZsqrtdScalarPA.Peanis



namespace ZsqrtdScalarPA.Peanis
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

end ZsqrtdScalarPA.Peanis



namespace ZsqrtdScalarPA.Peanis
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

end ZsqrtdScalarPA.Peanis



namespace ZsqrtdScalarPA.Peanis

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

end ZsqrtdScalarPA.Peanis



namespace ZsqrtdScalarPA.Peanis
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

end ZsqrtdScalarPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace ZsqrtdScalarPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``ZsqrtdScalarPA.Peanis.Term.var
  | "z" => some ``ZsqrtdScalarPA.Peanis.Term.zero
  | "s" => some ``ZsqrtdScalarPA.Peanis.Term.succ
  | "+" => some ``ZsqrtdScalarPA.Peanis.Term.add
  | "*" => some ``ZsqrtdScalarPA.Peanis.Term.mul
  | "bot" => some ``ZsqrtdScalarPA.Peanis.Form.bot
  | "=" => some ``ZsqrtdScalarPA.Peanis.Form.eq
  | "in" => some ``ZsqrtdScalarPA.Peanis.Form.mem
  | "imp" => some ``ZsqrtdScalarPA.Peanis.Form.imp
  | "all" => some ``ZsqrtdScalarPA.Peanis.Form.allN
  | "allS" => some ``ZsqrtdScalarPA.Peanis.Form.allS
  | "refl" => some ``ZsqrtdScalarPA.Peanis.Law.refl
  | "inj" => some ``ZsqrtdScalarPA.Peanis.Law.injective
  | "nz" => some ``ZsqrtdScalarPA.Peanis.Law.nonzero
  | "add0" => some ``ZsqrtdScalarPA.Peanis.Law.addZero
  | "addS" => some ``ZsqrtdScalarPA.Peanis.Law.addSucc
  | "mul0" => some ``ZsqrtdScalarPA.Peanis.Law.mulZero
  | "mulS" => some ``ZsqrtdScalarPA.Peanis.Law.mulSucc
  | "?" => some ``ZsqrtdScalarPA.Peanis.Proof.hole
  | "hyp" => some ``ZsqrtdScalarPA.Peanis.Proof.hyp
  | "law" => some ``ZsqrtdScalarPA.Peanis.Proof.law
  | "intro" => some ``ZsqrtdScalarPA.Peanis.Proof.intro
  | "mp" => some ``ZsqrtdScalarPA.Peanis.Proof.app
  | "dne" => some ``ZsqrtdScalarPA.Peanis.Proof.dne
  | "gen" => some ``ZsqrtdScalarPA.Peanis.Proof.genN
  | "genS" => some ``ZsqrtdScalarPA.Peanis.Proof.genS
  | "spec" => some ``ZsqrtdScalarPA.Peanis.Proof.specN
  | "specS" => some ``ZsqrtdScalarPA.Peanis.Proof.specS
  | "subst" => some ``ZsqrtdScalarPA.Peanis.Proof.subst
  | "ind" => some ``ZsqrtdScalarPA.Peanis.Proof.ind
  | "comp" => some ``ZsqrtdScalarPA.Peanis.Proof.comp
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

elab "zsqrtd_scalar_pa_table% " table:str : term => readTable constructorName table.getString

end ZsqrtdScalarPA.Peanis.Export



namespace ZsqrtdScalarPA.PeanisMeta.Direct
open ZsqrtdScalarPA.Peanis Lean
set_option maxRecDepth 16384
set_option genInjectivity false

-- Only data constructors are recognized, never arbitrary computation/evaluation.
inductive Tag where
  | termVar | termZero | termSucc | termAdd | termMul
  | formBot | formEq | formMem | formImp | formAllN | formAllS
  | lawRefl | lawInjective | lawNonzero | lawAddZero | lawAddSucc | lawMulZero | lawMulSucc
  | proofHole | proofHyp | proofLaw | proofIntro | proofApp | proofDne | proofGenN | proofGenS
  | proofSpecN | proofSpecS | proofSubst | proofInd | proofComp
  deriving DecidableEq, Repr
def tagOf (n : Name) : Option Tag :=
  [(``Term.var,.termVar),(``Term.zero,.termZero),(``Term.succ,.termSucc),(``Term.add,.termAdd),(``Term.mul,.termMul),
    (``Form.bot,.formBot),(``Form.eq,.formEq),(``Form.mem,.formMem),(``Form.imp,.formImp),(``Form.allN,.formAllN),(``Form.allS,.formAllS),
    (``Law.refl,.lawRefl),(``Law.injective,.lawInjective),(``Law.nonzero,.lawNonzero),(``Law.addZero,.lawAddZero),(``Law.addSucc,.lawAddSucc),(``Law.mulZero,.lawMulZero),(``Law.mulSucc,.lawMulSucc),
    (``Proof.hole,.proofHole),(``Proof.hyp,.proofHyp),(``Proof.law,.proofLaw),(``Proof.intro,.proofIntro),(``Proof.app,.proofApp),(``Proof.dne,.proofDne),(``Proof.genN,.proofGenN),(``Proof.genS,.proofGenS),(``Proof.specN,.proofSpecN),(``Proof.specS,.proofSpecS),(``Proof.subst,.proofSubst),(``Proof.ind,.proofInd),(``Proof.comp,.proofComp)]
    |>.findSome? fun (k,t) => if k == n then some t else none

def arity : Tag → Nat
  | .termZero | .formBot | .proofHole | .proofHyp => 0
  | .termVar | .termSucc | .formAllN | .formAllS | .lawRefl | .lawNonzero
  | .lawAddZero | .lawMulZero | .proofLaw | .proofIntro | .proofDne | .proofGenN
  | .proofGenS | .proofInd | .proofComp => 1
  | .termAdd | .termMul | .formEq | .formMem | .formImp | .lawInjective
  | .lawAddSucc | .lawMulSucc => 2
  | .proofApp | .proofSpecN | .proofSpecS => 3
  | .proofSubst => 5

inductive Value where
  | nat (n : Nat)
  | term (t : ZsqrtdScalarPA.Peanis.Term)
  | form (p : Form)
  | law (l : Law)
  | proof (d : Proof)
  | pending (t : Tag) (args : List Value)

def construct : Tag → List Value → Option Value
  | .termVar,[.nat n] => some (.term (.var n))
  | .termZero,[] => some (.term .zero)
  | .termSucc,[.term a] => some (.term (.succ a))
  | .termAdd,[.term a,.term b] => some (.term (.add a b))
  | .termMul,[.term a,.term b] => some (.term (.mul a b))
  | .formBot,[] => some (.form .bot)
  | .formEq,[.term a,.term b] => some (.form (.eq a b))
  | .formMem,[.term a,.nat i] => some (.form (.mem a i))
  | .formImp,[.form a,.form b] => some (.form (.imp a b))
  | .formAllN,[.form p] => some (.form (.allN p))
  | .formAllS,[.form p] => some (.form (.allS p))
  | .lawRefl,[.term a] => some (.law (.refl a))
  | .lawInjective,[.term a,.term b] => some (.law (.injective a b))
  | .lawNonzero,[.term a] => some (.law (.nonzero a))
  | .lawAddZero,[.term a] => some (.law (.addZero a))
  | .lawAddSucc,[.term a,.term b] => some (.law (.addSucc a b))
  | .lawMulZero,[.term a] => some (.law (.mulZero a))
  | .lawMulSucc,[.term a,.term b] => some (.law (.mulSucc a b))
  | .proofHole,[] => some (.proof .hole)
  | .proofHyp,[] => some (.proof .hyp)
  | .proofLaw,[.law l] => some (.proof (.law l))
  | .proofIntro,[.proof d] => some (.proof (.intro d))
  | .proofApp,[.form a,.proof f,.proof x] => some (.proof (.app a f x))
  | .proofDne,[.proof d] => some (.proof (.dne d))
  | .proofGenN,[.proof d] => some (.proof (.genN d))
  | .proofGenS,[.proof d] => some (.proof (.genS d))
  | .proofSpecN,[.form p,.term t,.proof d] => some (.proof (.specN p t d))
  | .proofSpecS,[.form p,.nat i,.proof d] => some (.proof (.specS p i d))
  | .proofSubst,[.form p,.term a,.term b,.proof e,.proof d] => some (.proof (.subst p a b e d))
  | .proofInd,[.form p] => some (.proof (.ind p))
  | .proofComp,[.form p] => some (.proof (.comp p))
  | _,_ => none

def makeConst (t : Tag) : Option Value :=
  if arity t == 0 then construct t [] else some (.pending t [])

def apply : Value → Value → Option Value
  | .pending t as,a =>
    let args := as ++ [a]
    if args.length < arity t then some (.pending t args)
    else if args.length == arity t then construct t args else none
  | _,_ => none


abbrev DecodeM := StateM (Std.HashMap Expr (Option Value))

def decodeExpr : Expr → DecodeM (Option Value)
  | e => do
    let cache ← get
    if let some v := cache[e]? then return v
    let v ← match _he : e with
      | .const n us => pure (if us.isEmpty then (tagOf n).bind makeConst else none)
      | .app f a =>
        let fv ← decodeExpr f
        let av ← decodeExpr a
        pure (do apply (← fv) (← av))
      | .lit (.natVal n) => pure (some (.nat n))
      | _ => pure none
    modify (·.insert e v)
    return v
termination_by e => sizeOf e
decreasing_by
  all_goals
    simp_wf
    change _ < sizeOf e
    rw [_he]
    simp
    omega

def decode (e : Expr) : Option Value := (decodeExpr e).run' {}

def c (n : Name) (us : List Level := []) : Expr := .const n us
def a (n : Name) (xs : Array Expr) (us : List Level := []) : Expr := mkAppN (c n us) xs
def pa : Expr := c ``Theory.pa
def qNil : Expr := a ``List.nil #[c ``Form] [.zero]
def reflTrue : Expr := a ``Eq.refl #[c ``Bool,c ``Bool.true] [.succ .zero]
def deriveType (g p : Expr) : Expr := a ``Derives #[pa,g,p]

-- The emitter is an untrusted proof-term producer. Only the stock kernel
-- declaration gate below grants theorem acceptance.
abbrev M := StateT (Std.HashMap Expr Expr) Option

def intern (e : Expr) : M Expr := do
  let s ← get
  match s[e]? with
  | some old => return old
  | none => set (s.insert e e); return e

def cM (n : Name) (us : List Level := []) : M Expr := intern (.const n us)
def aM (n : Name) (xs : Array Expr) (us : List Level := []) : M Expr := do
  let f ← cM n us
  xs.foldlM (fun f x => intern (.app f x)) f
def natM (n : Nat) : M Expr := intern (.lit (.natVal n))

def termM : ZsqrtdScalarPA.Peanis.Term → M Expr
  | .var n => do aM ``ZsqrtdScalarPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``ZsqrtdScalarPA.Peanis.Term.zero
  | .succ x => do aM ``ZsqrtdScalarPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``ZsqrtdScalarPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``ZsqrtdScalarPA.Peanis.Term.mul #[← termM x,← termM y]
def formM : Form → M Expr
  | .bot => cM ``Form.bot
  | .eq x y => do aM ``Form.eq #[← termM x,← termM y]
  | .mem x i => do aM ``Form.mem #[← termM x,← natM i]
  | .imp p q => do aM ``Form.imp #[← formM p,← formM q]
  | .allN p => do aM ``Form.allN #[← formM p]
  | .allS p => do aM ``Form.allS #[← formM p]
def lawM : Law → M Expr
  | .refl t => do aM ``Law.refl #[← termM t]
  | .injective x y => do aM ``Law.injective #[← termM x,← termM y]
  | .nonzero t => do aM ``Law.nonzero #[← termM t]
  | .addZero t => do aM ``Law.addZero #[← termM t]
  | .addSucc x y => do aM ``Law.addSucc #[← termM x,← termM y]
  | .mulZero t => do aM ``Law.mulZero #[← termM t]
  | .mulSucc x y => do aM ``Law.mulSucc #[← termM x,← termM y]

/-- Reify every certificate constructor exactly, using the same shared
expression representation as the direct emitter. -/
def proofM : Proof → M Expr
  | .hole => cM ``Proof.hole
  | .hyp => cM ``Proof.hyp
  | .law l => do aM ``Proof.law #[← lawM l]
  | .intro d => do aM ``Proof.intro #[← proofM d]
  | .app q f x => do aM ``Proof.app #[← formM q,← proofM f,← proofM x]
  | .dne d => do aM ``Proof.dne #[← proofM d]
  | .genN d => do aM ``Proof.genN #[← proofM d]
  | .genS d => do aM ``Proof.genS #[← proofM d]
  | .specN p t d => do aM ``Proof.specN #[← formM p,← termM t,← proofM d]
  | .specS p i d => do aM ``Proof.specS #[← formM p,← natM i,← proofM d]
  | .subst p a b e d => do aM ``Proof.subst #[← formM p,← termM a,← termM b,← proofM e,← proofM d]
  | .ind p => do aM ``Proof.ind #[← formM p]
  | .comp p => do aM ``Proof.comp #[← formM p]

def reifyInputs (p : Form) (d : Proof) : Option (Expr × Expr) := do
  let act : M (Expr × Expr) := do
    let pe ← formM p
    let de ← proofM d
    return (pe,de)
  let (pair,_) ← act.run {}
  return pair
/-- Keep exact contexts and all tail expressions shared. Membership traversal
never reconstructs lists or formula quotation. -/
structure Ctx where
  forms : List Form
  cells : List (Form × Expr × Expr)
  expr : Expr

def nilM : M Ctx := do
  let e ← aM ``List.nil #[← cM ``Form] [.zero]
  return ⟨[],[],e⟩
def consM (p : Form) (pe : Expr) (g : Ctx) : M Ctx := do
  let e ← aM ``List.cons #[← cM ``Form,pe,g.expr] [.zero]
  return ⟨p::g.forms,(p,pe,g.expr)::g.cells,e⟩
def ctxM : List Form → M Ctx
  | [] => nilM
  | p::ps => do consM p (← formM p) (← ctxM ps)

def memberM (p : Form) (pe : Expr) : List (Form × Expr × Expr) → M Expr
  | [] => failure
  | (q,qe,tail)::qs => do
    if p == q then
      aM ``List.Mem.head #[← cM ``Form,pe,tail] [.zero]
    else
      aM ``List.Mem.tail #[← cM ``Form,pe,qe,tail,← memberM p pe qs] [.zero]

def emitM (g : Ctx) (p : Form) (pe : Expr) :
    Proof → M Expr
  | .hole => failure
  | .hyp => do aM ``Derives.hyp #[pa,g.expr,pe,← memberM p pe g.cells]
  | .law l => do
    if p == l.claim then aM ``Derives.law #[pa,g.expr,← lawM l] else failure
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let re ← formM r
      let h ← emitM (← consM q qe g) r re d
      aM ``Derives.intro #[pa,qe,g.expr,re,reflTrue,h]
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else do
      let qe ← formM q
      let hf ← emitM g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let hx ← emitM g q qe x
      aM ``Derives.app #[pa,qe,g.expr,pe,reflTrue,hf,hx]
  | .dne d => do
    let q := p.neg.neg
    let h ← emitM g q (← formM q) d
    aM ``Derives.dne #[pa,g.expr,pe,h]
  | .genN d => do
    let .allN q := p | failure
    let qg := g.forms.map Form.upN
    let qe ← formM q
    let h ← emitM (← ctxM qg) q qe d
    aM ``Derives.genN #[pa,qe,g.expr,h]
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else do
      let qe ← formM q
      let h ← emitM g (.allN q) (← aM ``Form.allN #[qe]) d
      aM ``Derives.specN #[pa,qe,g.expr,← termM t,reflTrue,h]
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else do
      let eq := Form.eq x y
      let src := q.atN x
      let h₁ ← emitM g eq (← aM ``Form.eq #[← termM x,← termM y]) e
      let h₂ ← emitM g src (← formM src) d
      aM ``Derives.subst #[pa,g.expr,← termM x,← termM y,← formM q,reflTrue,h₁,h₂]
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      aM ``Derives.ind #[pa,g.expr,← formM q,reflTrue,reflTrue]
    else failure
  | .comp _ => failure

def run (p : Form) (d : Proof) : Option ((Expr × Expr) × Nat) := do
  let action : M (Expr × Expr) := do
    let pe ← formM p
    let g ← nilM
    let pr ← emitM g p pe d
    return (deriveType g.expr pe,pr)
  let (res,cache) ← action.run {}
  return (res,cache.size)

def readDataDef (env : Environment) (n ty : Name) : Except String (Expr × Value) := do
  let some (.defnInfo d) := env.find? n | throw s!"missing data definition {n}"
  if !d.levelParams.isEmpty || d.type != .const ty [] || d.safety != .safe then
    throw s!"not a safe monomorphic data definition {n}"
  let some v := decode d.value | throw s!"unsupported constructor data {n}"
  return (d.value,v)

/-- Build a closed direct PA proof for precisely the actual elaborated target
definition. Stock Kernel.isDefEq compares emitter type to actual target,
then official addDecl checks emitted proof value. The zero-axiom audit is
separate. No compiled Boolean result is used as a proof. -/
def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := readDataDef env target ``Form | throwError "direct verifier: malformed target data"
  let .ok (rawCert,.proof d) := readDataDef env cert ``Proof | throwError "direct verifier: malformed proof data"
  let some (targetData,certData) := reifyInputs p d | throwError "direct verifier: could not reify exact inputs"
  unless targetData == rawTarget && certData == rawCert do
    throwError "direct verifier: data roundtrip mismatch"
  let some ((ty,value),_) := run p d | throwError "direct verifier: no PA derivation"
  let expected := deriveType qNil (.const target [])
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "direct verifier: exact target type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "direct verifier: unexpected proof axiom"

end ZsqrtdScalarPA.PeanisMeta.Direct

open ZsqrtdScalarPA.Peanis Lean
namespace ZsqrtdScalarPA.PeanisMeta.Checked
open ZsqrtdScalarPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (ZsqrtdScalarPA.Peanis.decHyp p g) h

theorem lawOk (g : List Form) (l : Law) : check .pa g l.claim (.law l) = true := by
  unfold check
  exact decide_eq_true rfl

theorem introOk (g : List Form) (q p : Form) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa (q :: g) p d = true) :
    check .pa g (.imp q p) (.intro d) = true := both hq h

theorem appOk (g : List Form) (q p : Form) (f x : Proof)
    (hq : Theory.pa.permits q = true) (hf : check .pa g (.imp q p) f = true)
    (hx : check .pa g q x = true) :
    check .pa g p (.app q f x) = true := both (both hq hf) hx

theorem dneOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa g p.neg.neg d = true) : check .pa g p (.dne d) = true := h

theorem genOk (g : List Form) (p : Form) (d : Proof)
    (h : check .pa (g.map Form.upN) p d = true) : check .pa g (.allN p) (.genN d) = true := h

theorem specOk (g : List Form) (q : Form) (t : ZsqrtdScalarPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : ZsqrtdScalarPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end ZsqrtdScalarPA.PeanisMeta.Checked

namespace ZsqrtdScalarPA.PeanisMeta.Checked
open ZsqrtdScalarPA.Peanis Lean Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

/-- The certificate-specific checker proof producer. Returns the exact
constructor certificate alongside a proof of check pa g p cert = true. -/
def emit (g : Ctx) (p : Form) (pe : Expr) : Proof → M (Expr × Expr)
  | .hole => failure
  | .hyp => do
    let d ← cM ``Proof.hyp
    let h ← aM ``hypOk #[g.expr,pe,← memberM p pe g.cells]
    pure (d,h)
  | .law l => do
    if p != l.claim then failure else
      let le ← lawM l
      pure (← aM ``Proof.law #[le],← aM ``lawOk #[g.expr,le])
  | .intro d => do
    let .imp q r := p | failure
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let re ← formM r
      let (de,h) ← emit (← consM q qe g) r re d
      pure (← aM ``Proof.intro #[de],← aM ``introOk #[g.expr,qe,re,de,reflTrue,h])
  | .app q f x => do
    if !(Theory.pa.permits q) then failure else
      let qe ← formM q
      let (fe,hf) ← emit g (.imp q p) (← aM ``Form.imp #[qe,pe]) f
      let (xe,hx) ← emit g q qe x
      pure (← aM ``Proof.app #[qe,fe,xe],← aM ``appOk #[g.expr,qe,pe,fe,xe,reflTrue,hf,hx])
  | .dne d => do
    let q := p.neg.neg
    let (de,h) ← emit g q (← formM q) d
    pure (← aM ``Proof.dne #[de],← aM ``dneOk #[g.expr,pe,de,h])
  | .genN d => do
    let .allN q := p | failure
    let qe ← formM q
    let (de,h) ← emit (← ctxM (g.forms.map Form.upN)) q qe d
    pure (← aM ``Proof.genN #[de],← aM ``genOk #[g.expr,qe,de,h])
  | .genS _ => failure
  | .specN q t d => do
    if !(Theory.pa.permits q) || p != q.atN t then failure else
      let qe ← formM q
      let te ← termM t
      let (de,h) ← emit g (.allN q) (← aM ``Form.allN #[qe]) d
      pure (← aM ``Proof.specN #[qe,te,de],← aM ``specOk #[g.expr,qe,te,de,reflTrue,h])
  | .specS .. => failure
  | .subst q x y e d => do
    if !(Theory.pa.permits q) || p != q.atN y then failure else
      let qe ← formM q
      let xe ← termM x
      let ye ← termM y
      let (ee,he) ← emit g (.eq x y) (← aM ``Form.eq #[xe,ye]) e
      let src := q.atN x
      let (de,hd) ← emit g src (← formM src) d
      pure (← aM ``Proof.subst #[qe,xe,ye,ee,de],← aM ``substOk #[g.expr,qe,xe,ye,ee,de,reflTrue,he,hd])
  | .ind q => do
    if Theory.pa.permits q && q.arith && p == q.inductionAx then
      let qe ← formM q
      pure (← aM ``Proof.ind #[qe],← aM ``indOk #[g.expr,qe,reflTrue,reflTrue])
    else failure
  | .comp _ => failure

def checkedType (p d : Expr) : Expr :=
  a ``Eq #[c ``Bool, a ``accept #[pa,p,d],c ``Bool.true] [.succ .zero]

def run (p : Form) (d : Proof) : Option ((Expr × Expr × Expr) × Nat) := do
  if !(p.scoped 0 0) || !(Theory.pa.permits p) then failure else
    let action : M (Expr × Expr × Expr) := do
      let pe ← formM p
      let (de,h) ← emit (← nilM) p pe d
      return (pe,de,← aM ``acceptOk #[pe,de,reflTrue,reflTrue,h])
    let (res,cache) ← action.run {}
    return (res,cache.size)

def install (target cert theoremName : Name) : Elab.Command.CommandElabM Unit := do
  let env ← getEnv
  let .ok (rawTarget,.form p) := Direct.readDataDef env target ``Form | throwError "malformed target data"
  let .ok (rawCert,.proof d) := Direct.readDataDef env cert ``Proof | throwError "malformed cert data"
  let some ((te,de,value),_) := run p d | throwError "no certificate-specific proof"
  unless te == rawTarget && de == rawCert do throwError "exact constructor-data mismatch"
  let expected := checkedType (.const target []) (.const cert [])
  let ty := checkedType te de
  let .ok true := Kernel.isDefEq env {} ty expected | throwError "certificate-specific type mismatch"
  Elab.Command.liftCoreM <| addDecl (.thmDecl {name:=theoremName,levelParams:=[],type:=expected,value:=value})
  unless (← collectAxioms theoremName).isEmpty do throwError "unexpected proof axiom"
end ZsqrtdScalarPA.PeanisMeta.Checked



namespace ZsqrtdScalarReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : ZsqrtdScalarPA.Peanis.Form :=
  zsqrtd_scalar_pa_table% "v n3
v n2
* 0 1
z
= 2 3
v n1
v n0
* 5 6
= 7 3
v n9
* 9 0
v n8
* 11 1
+ 10 12
v n6
+ 13 14
* 11 0
* 9 1
+ 16 17
v n7
+ 18 19
= 15 20
* 9 5
* 11 6
+ 22 23
v n4
+ 24 25
* 11 5
* 9 6
+ 27 28
v n5
+ 29 30
= 26 31
bot
imp 32 33
imp 21 34
imp 35 33
imp 36 33
imp 8 37
imp 38 33
imp 39 33
imp 4 40
imp 41 33
imp 42 33
all 43
imp 44 33
imp 45 33
all 46
imp 47 33
imp 48 33
all 49
imp 50 33
imp 51 33
all 52
imp 53 33
* 19 5
* 14 6
+ 55 56
+ 57 25
* 14 5
* 19 6
+ 59 60
+ 61 30
= 58 62
imp 63 33
imp 8 64
imp 65 33
imp 66 33
all 67
imp 68 33
imp 69 33
all 70
imp 71 33
+ 57 1
+ 61 0
= 73 74
imp 75 33
imp 8 76
imp 77 33
imp 78 33
all 79
imp 80 33
imp 81 33
all 82
imp 83 33
imp 84 33
imp 72 85
imp 86 33
imp 54 87
imp 87 54
imp 89 33
imp 88 90
imp 91 33
all 92
all 93
all 94
all 95
all 96
all 97
* 19 0
* 14 1
+ 99 100
+ 101 25
* 14 0
* 19 1
+ 103 104
+ 105 30
= 102 106
+ 57 3
+ 61 3
= 108 109
imp 110 33
imp 107 111
imp 112 33
imp 113 33
imp 8 114
imp 115 33
imp 116 33
imp 4 117
imp 118 33
imp 119 33
all 120
imp 121 33
imp 122 33
all 123
imp 124 33
imp 125 33
all 126
imp 127 33
imp 128 33
all 129
imp 130 33
* 30 5
* 25 6
+ 132 133
+ 134 1
* 25 5
* 30 6
+ 136 137
+ 138 0
= 135 139
imp 140 33
imp 8 141
imp 142 33
imp 143 33
all 144
imp 145 33
imp 146 33
all 147
imp 148 33
imp 131 149
imp 149 131
imp 151 33
imp 150 152
imp 153 33
all 154
all 155
all 156
all 157
* 9 11
= 159 3
+ 9 11
= 161 3
imp 162 33
* 9 19
* 11 14
+ 164 165
+ 166 18
* 11 19
* 9 14
+ 168 169
+ 170 13
= 167 171
* 9 30
* 11 25
+ 173 174
+ 175 29
* 11 30
* 9 25
+ 177 178
+ 179 24
= 176 180
+ 19 1
+ 14 0
= 182 183
+ 30 6
+ 25 5
= 185 186
imp 187 33
imp 184 188
imp 189 33
imp 181 190
imp 172 191
imp 163 192
imp 160 193
all 194
all 195
all 196
all 197
all 198
all 199
all 200
all 201
all 202
all 203
= 7 0
imp 205 33
all 206
imp 207 33
= 7 1
imp 209 33
all 210
imp 211 33
= 7 25
imp 213 33
all 214
imp 215 33
imp 208 212
imp 216 217
all 218
imp 219 33
imp 212 220
imp 221 33
imp 222 33
imp 208 223
imp 224 33
= 6 3
= 1 3
= 5 3
imp 228 33
imp 227 229
imp 230 33
imp 226 231
imp 231 226
imp 233 33
imp 232 234
imp 235 33
imp 225 236
all 237
all 238
all 239
s 3
+ 241 6
= 242 5
imp 243 33
all 244
imp 245 33
imp 231 33
imp 246 247
imp 247 246
imp 249 33
imp 248 250
imp 251 33
imp 225 252
all 253
all 254
all 255
* 0 6
= 257 30
imp 258 33
all 259
imp 260 33
= 257 25
imp 262 33
all 263
imp 264 33
= 7 14
imp 266 33
all 267
imp 268 33
= 7 30
imp 270 33
all 271
imp 272 33
imp 273 216
imp 269 274
all 275
imp 276 33
imp 265 277
imp 278 33
imp 279 33
imp 261 280
imp 281 33
= 242 0
imp 283 33
all 284
imp 285 33
* 1 5
= 287 25
* 1 6
= 289 0
= 6 241
imp 212 291
imp 208 292
all 293
imp 290 294
imp 288 295
imp 286 296
imp 282 297
all 298
all 299
all 300
all 301
all 302
imp 294 33
imp 290 304
imp 305 33
imp 306 33
imp 288 307
imp 308 33
imp 309 33
all 310
imp 311 33
imp 312 33
all 313
imp 314 33
imp 246 315
imp 225 316
all 317
all 318
all 319
v n11
v n10
* 321 322
= 323 3
* 321 19
* 322 14
+ 325 326
v n13
* 328 9
v n12
* 330 11
+ 329 331
* 332 30
* 330 9
* 328 11
+ 334 335
* 336 25
+ 333 337
+ 327 338
+ 339 1
* 322 19
* 321 14
+ 341 342
* 336 30
* 332 25
+ 344 345
+ 343 346
+ 347 0
= 340 348
* 321 30
* 322 25
+ 350 351
+ 352 166
+ 353 6
* 322 30
* 321 25
+ 355 356
+ 357 170
+ 358 5
= 354 359
+ 30 25
= 7 361
imp 362 33
all 363
imp 364 33
+ 0 1
= 7 366
imp 367 33
all 368
imp 369 33
imp 370 291
imp 365 371
all 372
+ 328 330
= 7 374
imp 375 33
all 376
imp 377 33
+ 321 322
= 7 379
imp 380 33
all 381
imp 382 33
imp 383 291
imp 378 384
all 385
imp 373 386
imp 360 387
imp 349 388
imp 8 389
imp 4 390
imp 160 391
imp 324 392
all 393
all 394
all 395
all 396
all 397
all 398
all 399
all 400
all 401
all 402
all 403
all 404
all 405
all 406
imp 407 33
imp 320 408
imp 409 33
imp 410 33
imp 303 411
imp 412 33
imp 413 33
imp 256 414
imp 415 33
imp 416 33
imp 240 417
imp 418 33
imp 419 33
imp 204 420
imp 421 33
imp 422 33
imp 158 423
imp 424 33
imp 425 33
imp 98 426
imp 427 33"
noncomputable def certificate : ZsqrtdScalarPA.Peanis.Proof :=
  zsqrtd_scalar_pa_table% "z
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
= 59 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 55 5
imp 94 89
all 95
imp 96 89
all 97
= 59 0
imp 99 89
all 100
imp 101 89
all 102
= 8 5
imp 104 89
all 105
imp 106 89
all 107
= 2 5
imp 109 89
all 110
imp 111 89
all 112
= 5 1
= 25 5
imp 115 89
all 116
imp 117 89
imp 114 118
all 119
all 120
v n3
+ 122 1
= 123 17
imp 124 89
all 125
imp 126 89
= 123 5
imp 128 89
all 129
imp 130 89
imp 118 131
imp 127 132
all 133
all 134
all 135
v n4
+ 137 1
= 138 122
imp 139 89
all 140
imp 141 89
* 137 17
+ 143 1
* 122 5
= 144 145
imp 146 89
all 147
imp 148 89
imp 118 149
imp 142 150
all 151
all 152
all 153
all 154
+ 122 5
+ 156 1
= 157 18
imp 158 89
all 159
imp 160 89
imp 161 127
all 162
all 163
all 164
s 17
+ 166 1
= 167 6
imp 168 89
all 169
imp 170 89
imp 118 171
all 172
all 173
= 7 5
imp 175 89
all 176
imp 177 89
imp 178 89
all 179
= 167 5
imp 181 89
all 182
imp 183 89
imp 114 89
imp 184 185
all 186
all 187
= 1 0
imp 189 89
s 1
= 5 191
imp 192 89
all 193
imp 194 89
imp 190 195
all 196
imp 118 89
= 8 17
imp 199 89
all 200
imp 201 89
imp 198 202
all 203
all 204
imp 185 184
imp 118 206
all 207
all 208
imp 202 114
imp 118 210
all 211
all 212
= 8 0
imp 214 189
all 215
all 216
* 17 191
* 5 191
= 218 219
imp 220 37
imp 127 221
all 222
all 223
all 224
all 221
all 226
all 227
* 122 17
= 229 0
v n9
* 231 122
v n8
* 233 17
+ 232 234
v n6
+ 235 236
* 233 122
* 231 17
+ 238 239
v n7
+ 240 241
= 237 242
* 231 5
* 233 1
+ 244 245
+ 246 137
* 233 5
* 231 1
+ 248 249
v n5
+ 250 251
= 247 252
imp 253 89
imp 243 254
imp 255 89
imp 256 89
imp 99 257
imp 258 89
imp 259 89
imp 230 260
imp 261 89
imp 262 89
all 263
imp 264 89
imp 265 89
all 266
imp 267 89
imp 268 89
all 269
imp 270 89
imp 271 89
all 272
imp 273 89
* 241 5
* 236 1
+ 275 276
+ 277 137
* 236 5
* 241 1
+ 279 280
+ 281 251
= 278 282
imp 283 89
imp 99 284
imp 285 89
imp 286 89
all 287
imp 288 89
imp 289 89
all 290
imp 291 89
+ 277 17
+ 281 122
= 293 294
imp 295 89
imp 99 296
imp 297 89
imp 298 89
all 299
imp 300 89
imp 301 89
all 302
imp 303 89
imp 304 89
imp 292 305
imp 306 89
imp 274 307
imp 307 274
imp 309 89
imp 308 310
imp 311 89
all 312
all 313
all 314
all 315
all 316
all 317
* 241 122
* 236 17
+ 319 320
+ 321 137
* 236 122
* 241 17
+ 323 324
+ 325 251
= 322 326
+ 277 0
+ 281 0
= 328 329
imp 330 89
imp 327 331
imp 332 89
imp 333 89
imp 99 334
imp 335 89
imp 336 89
imp 230 337
imp 338 89
imp 339 89
all 340
imp 341 89
imp 342 89
all 343
imp 344 89
imp 345 89
all 346
imp 347 89
imp 348 89
all 349
imp 350 89
* 251 5
* 137 1
+ 352 353
+ 354 17
* 137 5
* 251 1
+ 356 357
+ 358 122
= 355 359
imp 360 89
imp 99 361
imp 362 89
imp 363 89
all 364
imp 365 89
imp 366 89
all 367
imp 368 89
imp 351 369
imp 369 351
imp 371 89
imp 370 372
imp 373 89
all 374
all 375
all 376
all 377
+ 51 1
= 379 17
imp 380 89
all 381
imp 382 89
= 379 5
imp 384 89
all 385
imp 386 89
= 379 69
imp 388 89
all 389
imp 390 89
imp 387 391
imp 383 392
all 393
all 394
= 5 0
imp 396 89
imp 397 189
imp 99 398
all 399
all 400
* 251 137
= 402 0
+ 251 137
= 404 0
imp 405 89
* 251 122
+ 407 143
+ 408 358
* 137 122
* 251 17
+ 410 411
+ 412 354
= 409 413
= 123 18
imp 414 415
imp 406 416
imp 403 417
all 418
all 419
all 420
all 421
all 422
all 423
* 231 233
= 425 0
+ 231 233
= 427 0
imp 428 89
* 231 241
* 233 236
+ 430 431
+ 432 240
* 233 241
* 231 236
+ 434 435
+ 436 235
= 433 437
* 231 251
* 233 137
+ 439 440
+ 441 250
* 233 251
* 231 137
+ 443 444
+ 445 246
= 442 446
+ 241 17
+ 236 122
= 448 449
+ 251 1
+ 137 5
= 451 452
imp 453 89
imp 450 454
imp 455 89
imp 447 456
imp 438 457
imp 429 458
imp 426 459
all 460
all 461
all 462
all 463
all 464
all 465
all 466
all 467
all 468
all 469
= 48 5
imp 471 89
all 472
imp 473 89
imp 474 189
all 475
= 25 69
imp 477 89
all 478
imp 479 89
imp 387 480
all 481
all 482
= 70 5
imp 484 89
all 485
imp 486 89
imp 190 118
imp 487 488
all 489
all 490
= 59 17
imp 492 89
all 493
imp 494 89
imp 495 114
imp 487 496
all 497
all 498
= 70 137
imp 500 89
all 501
imp 502 89
= 70 122
imp 504 89
all 505
imp 506 89
= 59 251
imp 508 89
all 509
imp 510 89
= 59 137
imp 512 89
all 513
imp 514 89
= 59 122
imp 516 89
all 517
imp 518 89
imp 515 519
imp 511 520
all 521
imp 522 89
imp 507 523
imp 524 89
imp 525 89
imp 503 526
imp 527 89
imp 515 495
imp 511 529
all 530
imp 531 89
imp 519 532
imp 533 89
imp 534 89
imp 515 535
imp 536 89
imp 537 114
imp 528 538
all 539
all 540
all 541
all 542
imp 495 495
imp 102 544
all 545
imp 546 89
imp 92 547
imp 548 89
imp 549 89
imp 102 550
imp 551 89
all 552
imp 519 495
imp 515 554
all 555
imp 556 89
imp 495 557
imp 558 89
imp 559 89
imp 519 560
imp 561 89
= 17 0
imp 563 397
imp 564 89
imp 189 565
imp 565 189
imp 567 89
imp 566 568
imp 569 89
imp 562 570
all 571
all 572
all 573
imp 565 89
imp 387 575
imp 575 387
imp 577 89
imp 576 578
imp 579 89
imp 562 580
all 581
all 582
all 583
= 59 51
imp 585 89
all 586
imp 587 89
= 1 51
imp 588 589
all 590
imp 563 89
* 229 1
= 593 145
imp 594 89
all 595
imp 596 89
imp 597 487
imp 592 598
all 599
all 600
all 601
imp 487 597
all 603
all 604
all 605
* 122 1
= 607 251
imp 608 89
all 609
imp 610 89
= 607 137
imp 612 89
all 613
imp 614 89
= 59 236
imp 616 89
all 617
imp 618 89
imp 511 515
imp 619 620
all 621
imp 622 89
imp 615 623
imp 624 89
imp 625 89
imp 611 626
imp 627 89
= 379 122
imp 629 89
all 630
imp 631 89
= 69 137
imp 495 589
imp 519 634
all 635
imp 504 636
imp 633 637
imp 632 638
imp 628 639
all 640
all 641
all 642
all 643
all 644
imp 636 89
imp 504 646
imp 647 89
imp 648 89
imp 633 649
imp 650 89
imp 651 89
all 652
imp 653 89
imp 654 89
all 655
imp 656 89
imp 387 657
imp 562 658
all 659
all 660
all 661
imp 214 89
all 663
imp 664 89
imp 665 189
all 666
= 607 17
imp 668 89
all 669
imp 670 89
= 607 18
imp 672 89
all 673
imp 674 89
= 607 5
imp 676 89
all 677
imp 678 89
imp 675 679
imp 671 680
all 681
all 682
all 683
= 357 137
imp 685 89
all 686
imp 687 89
= 357 122
imp 689 89
all 690
imp 691 89
imp 692 89
imp 688 693
imp 694 89
= 357 18
imp 696 89
all 697
imp 698 89
imp 415 699
imp 99 700
imp 695 701
all 702
all 703
all 704
all 705
all 706
imp 679 675
imp 671 708
all 709
all 710
all 711
= 357 17
imp 713 89
all 714
imp 715 89
= 357 5
imp 717 89
all 718
imp 719 89
imp 720 89
imp 716 721
imp 722 89
+ 137 17
= 357 724
imp 725 89
all 726
imp 727 89
= 357 156
imp 729 89
all 730
imp 731 89
imp 732 89
imp 728 733
imp 734 89
imp 723 735
imp 695 736
all 737
all 738
all 739
all 740
all 741
= 607 69
imp 743 89
all 744
imp 745 89
imp 671 746
all 747
all 748
all 749
+ 143 145
= 357 751
imp 752 89
all 753
imp 754 89
+ 229 356
= 357 756
imp 757 89
all 758
imp 759 89
imp 760 89
imp 755 761
imp 762 89
imp 695 763
all 764
all 765
all 766
all 767
all 768
imp 679 89
imp 671 770
imp 771 89
imp 675 772
imp 99 773
all 774
all 775
all 776
imp 723 763
all 778
all 779
all 780
all 781
all 782
v n11
v n10
* 784 785
= 786 0
* 784 241
* 785 236
+ 788 789
v n13
* 791 231
v n12
* 793 233
+ 792 794
* 795 251
* 793 231
* 791 233
+ 797 798
* 799 137
+ 796 800
+ 790 801
+ 802 17
* 785 241
* 784 236
+ 804 805
* 799 251
* 795 137
+ 807 808
+ 806 809
+ 810 122
= 803 811
* 784 251
* 785 137
+ 813 814
+ 815 432
+ 816 1
* 785 251
* 784 137
+ 818 819
+ 820 436
+ 821 5
= 817 822
= 59 404
imp 824 89
all 825
imp 826 89
+ 122 17
= 59 828
imp 829 89
all 830
imp 831 89
imp 832 589
imp 827 833
all 834
+ 791 793
= 59 836
imp 837 89
all 838
imp 839 89
+ 784 785
= 59 841
imp 842 89
all 843
imp 844 89
imp 845 589
imp 840 846
all 847
imp 835 848
imp 823 849
imp 812 850
imp 99 851
imp 230 852
imp 426 853
imp 787 854
all 855
all 856
all 857
all 858
all 859
all 860
all 861
all 862
all 863
all 864
all 865
all 866
all 867
all 868
imp 869 89
imp 662 870
imp 871 89
imp 872 89
imp 645 873
imp 874 89
imp 875 89
imp 584 876
imp 877 89
imp 878 89
imp 574 879
imp 880 89
imp 881 89
imp 470 882
imp 883 89
imp 884 89
imp 378 885
imp 886 89
hyp
mp 318 888 888
mp 378 888 888
mp 470 888 888
mp 574 888 888
mp 584 888 888
mp 645 888 888
mp 662 888 888
mp 869 895 888
intro 896
mp 872 894 897
intro 898
mp 875 893 899
intro 900
mp 878 892 901
intro 902
mp 881 891 903
intro 904
mp 884 890 905
intro 906
mp 887 889 907
intro 908
intro 909
+ 236 251
= 59 911
imp 912 89
all 913
imp 914 89
+ 137 122
= 59 916
imp 917 89
all 918
imp 919 89
imp 920 589
imp 915 921
spec 922 1 888
+ 794 788
v n14
* 925 785
+ 926 792
* 927 236
* 791 785
* 925 231
+ 929 930
* 931 251
+ 928 932
+ 924 933
+ 934 122
* 784 233
* 793 241
+ 936 937
* 931 236
* 927 251
+ 939 940
+ 938 941
+ 942 137
= 935 943
= 410 0
v n15
* 946 784
+ 947 926
* 948 241
* 925 784
* 946 785
+ 950 951
* 952 236
+ 949 953
+ 795 954
= 59 955
imp 956 89
all 957
imp 958 89
* 952 241
* 948 236
+ 960 961
+ 799 962
= 59 963
imp 964 89
all 965
imp 966 89
imp 967 89
imp 959 968
imp 969 89
v n16
* 971 793
+ 972 947
* 973 233
* 946 793
* 971 784
+ 975 976
* 977 241
+ 974 978
+ 927 979
= 70 980
imp 981 89
all 982
imp 983 89
* 977 233
* 973 241
+ 985 986
+ 931 987
= 70 988
imp 989 89
all 990
imp 991 89
imp 992 89
imp 984 993
imp 994 89
= 357 0
+ 955 1
+ 963 251
= 997 998
+ 236 5
= 70 1000
imp 1001 89
all 1002
imp 1003 89
imp 999 1004
imp 996 1005
imp 995 1006
v n17
* 1008 791
+ 1009 972
* 1010 231
* 971 791
* 1008 793
+ 1012 1013
* 1014 233
+ 1011 1015
+ 948 1016
= 607 1017
imp 1018 89
all 1019
imp 1020 89
* 1014 231
* 1010 233
+ 1022 1023
+ 952 1024
= 607 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1021 1030
imp 1031 89
+ 980 1
+ 988 5
= 1033 1034
imp 1035 675
imp 99 1036
imp 1032 1037
all 1038
v n18
* 1040 925
+ 1041 1009
* 1042 785
* 1008 925
* 1040 791
+ 1044 1045
* 1046 231
+ 1043 1047
+ 973 1048
= 353 1049
imp 1050 89
all 1051
imp 1052 89
= 353 122
imp 1054 89
all 1055
imp 1056 89
imp 1057 89
imp 1053 1058
imp 1059 89
+ 1017 1
= 1061 18
= 353 18
imp 1063 89
all 1064
imp 1065 89
imp 1062 1066
imp 99 1067
imp 1060 1068
all 1069
all 1070
spec 706 1 888
spec 705 934 1072
spec 1071 942 1073
spec 1039 137 1074
spec 1007 122 1075
= 59 954
imp 1077 89
all 1078
imp 1079 89
= 59 962
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
imp 1080 1085
imp 1086 89
= 59 795
imp 1088 89
all 1089
imp 1090 89
= 59 799
imp 1092 89
all 1093
imp 1094 89
imp 1095 89
imp 1091 1096
imp 1097 89
= 70 927
imp 1099 89
all 1100
imp 1101 89
= 70 931
imp 1103 89
all 1104
imp 1105 89
imp 1106 89
imp 1102 1107
imp 1108 89
= 70 979
imp 1110 89
all 1111
imp 1112 89
imp 487 89
imp 1113 1114
imp 1115 89
+ 931 5
= 70 1117
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
imp 984 1122
imp 1123 89
imp 1116 1124
imp 1109 1125
= 607 948
imp 1127 89
all 1128
imp 1129 89
= 607 952
imp 1131 89
all 1132
imp 1133 89
imp 1134 89
imp 1130 1135
imp 1136 89
+ 948 17
= 607 1138
imp 1139 89
all 1140
imp 1141 89
+ 952 5
= 607 1143
imp 1144 89
all 1145
imp 1146 89
imp 1147 89
imp 1142 1148
imp 1149 89
imp 772 1150
imp 1137 1151
all 1152
= 353 973
imp 1154 89
all 1155
imp 1156 89
imp 1157 1058
imp 1158 89
= 353 17
imp 1160 89
all 1161
imp 1162 89
= 353 5
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
imp 1163 1168
imp 1169 89
+ 973 17
= 353 1171
imp 1172 89
all 1173
imp 1174 89
= 353 156
imp 1176 89
all 1177
imp 1178 89
imp 1179 89
imp 1175 1180
imp 1181 89
imp 1170 1182
imp 1159 1183
all 1184
all 1185
spec 741 1 888
spec 740 924 1187
spec 1186 938 1188
spec 1153 933 1189
spec 1126 941 1190
= 59 791
imp 1192 89
all 1193
imp 1194 89
= 59 793
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1195 1200
imp 1201 89
= 70 925
imp 1203 89
all 1204
imp 1205 89
= 70 791
imp 1207 89
all 1208
imp 1209 89
imp 1210 89
imp 1206 1211
imp 1212 89
* 791 5
+ 926 1214
= 70 1215
imp 1216 89
all 1217
imp 1218 89
* 925 5
+ 929 1220
= 70 1221
imp 1222 89
all 1223
imp 1224 89
imp 1225 89
imp 1219 1226
imp 1227 89
imp 1213 1228
= 607 946
imp 1230 89
all 1231
imp 1232 89
= 607 925
imp 1234 89
all 1235
imp 1236 89
imp 1237 89
imp 1233 1238
imp 1239 89
* 946 17
+ 1241 1220
= 607 1242
imp 1243 89
all 1244
imp 1245 89
* 925 17
* 946 5
+ 1247 1248
= 607 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
imp 1246 1254
imp 1255 89
imp 1240 1256
all 1257
= 353 971
imp 1259 89
all 1260
imp 1261 89
imp 1262 1058
imp 1263 89
* 971 17
+ 1265 145
= 353 1266
imp 1267 89
all 1268
imp 1269 89
* 971 5
+ 229 1271
= 353 1272
imp 1273 89
all 1274
imp 1275 89
imp 1276 89
imp 1270 1277
imp 1278 89
imp 1264 1279
all 1280
all 1281
spec 768 1 888
spec 767 793 1283
spec 1282 784 1284
spec 1258 233 1285
spec 1229 241 1286
* 793 784
= 1288 0
* 791 1
= 1290 0
+ 925 5
= 70 1292
imp 1293 89
all 1294
imp 1295 89
imp 1206 1114
imp 1297 89
imp 1296 1298
imp 1291 1299
spec 776 1 888
spec 775 793 1301
spec 1300 784 1302
mp 1289 1303 888
mp 840 1304 888
mp 1202 1287 1305
mp 1098 1191 1306
= 59 948
imp 1308 89
all 1309
imp 1310 89
= 59 952
imp 1312 89
all 1313
imp 1314 89
imp 1315 89
imp 1311 1316
imp 1317 89
= 70 973
imp 1319 89
all 1320
imp 1321 89
= 70 977
imp 1323 89
all 1324
imp 1325 89
imp 1326 89
imp 1322 1327
imp 1328 89
* 977 5
+ 974 1330
= 70 1331
imp 1332 89
all 1333
imp 1334 89
* 973 5
+ 985 1336
= 70 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1329 1344
= 607 1010
imp 1346 89
all 1347
imp 1348 89
= 607 1014
imp 1350 89
all 1351
imp 1352 89
imp 1353 89
imp 1349 1354
imp 1355 89
* 1010 17
* 1014 5
+ 1357 1358
= 607 1359
imp 1360 89
all 1361
imp 1362 89
* 1014 17
* 1010 5
+ 1364 1365
= 607 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1363 1371
imp 1372 89
imp 1356 1373
all 1374
= 353 1042
imp 1376 89
all 1377
imp 1378 89
imp 1379 1058
imp 1380 89
* 1042 17
+ 1382 145
= 353 1383
imp 1384 89
all 1385
imp 1386 89
* 1042 5
+ 229 1388
= 353 1389
imp 1390 89
all 1391
imp 1392 89
imp 1393 89
imp 1387 1394
imp 1395 89
imp 1381 1396
all 1397
all 1398
spec 767 927 1283
spec 1399 931 1400
spec 1375 236 1401
spec 1345 251 1402
= 59 784
imp 1404 89
all 1405
imp 1406 89
= 59 785
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1407 1412
imp 1413 89
= 70 793
imp 1415 89
all 1416
imp 1417 89
imp 1418 1114
imp 1419 89
+ 972 1248
= 70 1421
imp 1422 89
all 1423
imp 1424 89
+ 975 1271
= 70 1426
imp 1427 89
all 1428
imp 1429 89
imp 1430 89
imp 1425 1431
imp 1432 89
imp 1420 1433
* 1008 17
+ 1435 1271
= 607 1436
imp 1437 89
all 1438
imp 1439 89
* 1008 5
+ 1265 1441
= 607 1442
imp 1443 89
all 1444
imp 1445 89
imp 1446 89
imp 1440 1447
imp 1448 89
imp 772 1449
all 1450
* 1040 17
+ 1452 145
= 353 1453
imp 1454 89
all 1455
imp 1456 89
* 1040 5
+ 229 1458
= 353 1459
imp 1460 89
all 1461
imp 1462 89
imp 1463 89
imp 1457 1464
imp 1465 89
imp 1170 1466
all 1467
all 1468
spec 782 1 888
spec 781 925 1470
spec 1469 791 1471
spec 1451 785 1472
spec 1434 231 1473
* 785 231
= 1475 0
* 784 1
= 1477 0
+ 793 5
= 70 1479
imp 1480 89
all 1481
imp 1482 89
imp 1483 1420
imp 1478 1484
spec 775 785 1301
spec 1485 231 1486
mp 1476 1487 888
mp 845 1488 888
mp 1414 1474 1489
mp 1318 1403 1490
mp 1087 1307 1491
mp 970 1076 1492
mp 945 1493 888
mp 944 1494 888
mp 827 923 1495
* 793 236
+ 1497 813
* 785 233
+ 1499 430
+ 1498 1500
+ 1501 5
* 793 251
+ 805 1503
+ 425 804
+ 1504 1505
+ 1506 17
= 1502 1507
= 69 0
* 791 241
+ 1510 1497
* 784 231
+ 1512 1499
+ 1511 1513
= 59 1514
imp 1515 89
all 1516
imp 1517 89
* 791 236
+ 937 1519
+ 1475 936
+ 1520 1521
= 59 1522
imp 1523 89
all 1524
imp 1525 89
imp 1526 89
imp 1518 1527
imp 1528 89
* 925 233
+ 1530 1510
* 793 785
+ 1532 1512
+ 1531 1533
= 70 1534
imp 1535 89
all 1536
imp 1537 89
* 925 241
+ 798 1539
+ 786 797
+ 1540 1541
= 70 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1538 1547
imp 1548 89
= 607 0
+ 1514 1
+ 1522 122
= 1551 1552
= 70 452
imp 1554 89
all 1555
imp 1556 89
imp 1553 1557
imp 1550 1558
imp 1549 1559
* 946 231
+ 1561 1530
* 791 784
+ 1563 1532
+ 1562 1564
= 607 1565
imp 1566 89
all 1567
imp 1568 89
* 946 233
+ 930 1570
+ 1288 929
+ 1571 1572
= 607 1573
imp 1574 89
all 1575
imp 1576 89
imp 1577 89
imp 1569 1578
imp 1579 89
+ 1534 1
+ 1542 5
= 1581 1582
imp 1583 675
imp 99 1584
imp 1580 1585
all 1586
* 971 785
+ 1588 1561
* 925 793
+ 1590 1563
+ 1589 1591
= 353 1592
imp 1593 89
all 1594
imp 1595 89
imp 1596 1058
imp 1597 89
+ 1565 1
= 1599 18
imp 1600 1066
imp 99 1601
imp 1598 1602
all 1603
all 1604
spec 705 1501 1072
spec 1605 1506 1606
spec 1587 17 1607
spec 1560 5 1608
= 59 1513
imp 1610 89
all 1611
imp 1612 89
= 59 1521
imp 1614 89
all 1615
imp 1616 89
imp 1617 89
imp 1613 1618
imp 1619 89
= 59 1511
imp 1621 89
all 1622
imp 1623 89
= 59 1520
imp 1625 89
all 1626
imp 1627 89
imp 1628 89
imp 1624 1629
imp 1630 89
= 70 1531
imp 1632 89
all 1633
imp 1634 89
= 70 1540
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1635 1640
imp 1641 89
= 70 1533
imp 1643 89
all 1644
imp 1645 89
imp 1646 1114
imp 1647 89
+ 1540 5
= 70 1649
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
imp 1538 1654
imp 1655 89
imp 1648 1656
imp 1642 1657
= 607 1562
imp 1659 89
all 1660
imp 1661 89
= 607 1571
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
imp 1662 1667
imp 1668 89
+ 1562 17
= 607 1670
imp 1671 89
all 1672
imp 1673 89
+ 1571 5
= 607 1675
imp 1676 89
all 1677
imp 1678 89
imp 1679 89
imp 1674 1680
imp 1681 89
imp 772 1682
imp 1669 1683
all 1684
= 353 1589
imp 1686 89
all 1687
imp 1688 89
imp 1689 1058
imp 1690 89
+ 1589 17
= 353 1692
imp 1693 89
all 1694
imp 1695 89
imp 1696 1180
imp 1697 89
imp 1170 1698
imp 1691 1699
all 1700
all 1701
spec 740 1498 1187
spec 1702 1504 1703
spec 1685 1500 1704
spec 1658 1505 1705
+ 1530 1214
= 70 1707
imp 1708 89
all 1709
imp 1710 89
+ 798 1220
= 70 1712
imp 1713 89
all 1714
imp 1715 89
imp 1716 89
imp 1711 1717
imp 1718 89
imp 1213 1719
spec 1258 236 1285
spec 1720 251 1721
mp 1202 1722 1305
mp 1631 1706 1723
= 70 784
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
imp 1418 1729
imp 1730 89
* 784 5
+ 1532 1732
= 70 1733
imp 1734 89
all 1735
imp 1736 89
* 793 5
+ 786 1738
= 70 1739
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
imp 1737 1744
imp 1745 89
imp 1731 1746
= 607 791
imp 1748 89
all 1749
imp 1750 89
= 607 793
imp 1752 89
all 1753
imp 1754 89
imp 1755 89
imp 1751 1756
imp 1757 89
* 791 17
+ 1759 1738
= 607 1760
imp 1761 89
all 1762
imp 1763 89
* 793 17
+ 1765 1214
= 607 1766
imp 1767 89
all 1768
imp 1769 89
imp 1770 89
imp 1764 1771
imp 1772 89
imp 1758 1773
all 1774
= 353 925
imp 1776 89
all 1777
imp 1778 89
imp 1779 1058
imp 1780 89
+ 1247 145
= 353 1782
imp 1783 89
all 1784
imp 1785 89
+ 229 1220
= 353 1787
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
imp 1786 1792
imp 1793 89
imp 1781 1794
all 1795
all 1796
spec 767 785 1283
spec 1797 231 1798
spec 1775 233 1799
spec 1747 241 1800
mp 1414 1801 1489
mp 1620 1724 1802
mp 1529 1609 1803
mp 1509 1804 888
mp 1508 1805 888
mp 832 1496 1806
intro 1807
intro 1808
gen 1809
intro 1810
intro 1811
intro 1812
intro 1813
intro 1814
intro 1815
intro 1816
gen 1817
gen 1818
gen 1819
gen 1820
gen 1821
gen 1822
gen 1823
gen 1824
gen 1825
gen 1826
gen 1827
gen 1828
gen 1829
gen 1830
mp 869 910 1831
intro 1832
= 357 145
imp 1834 89
all 1835
imp 1836 89
= 357 143
imp 1838 89
all 1839
imp 1840 89
= 276 407
imp 1842 89
all 1843
imp 1844 89
= 276 5
imp 1846 89
all 1847
imp 1848 89
+ 407 5
= 276 1850
imp 1851 89
all 1852
imp 1853 89
imp 1849 1854
imp 1845 1855
= 280 17
imp 1857 89
all 1858
imp 1859 89
= 280 5
imp 1861 89
all 1862
imp 1863 89
= 280 18
imp 1865 89
all 1866
imp 1867 89
imp 1864 1868
imp 1860 1869
all 1870
spec 711 137 888
spec 1871 145 1872
spec 1856 70 1873
* 5 122
= 1 143
* 1 137
= 353 1877
spec 66 122 888
spec 1878 5 1879
refl 145
law 1881
subst 1876 145 1875 1880 1882
= 276 122
imp 1884 89
all 1885
imp 1886 89
= 276 145
imp 1888 89
all 1889
imp 1890 89
imp 1887 1891
= 280 69
imp 1893 89
all 1894
imp 1895 89
imp 1860 1896
all 1897
spec 749 137 888
spec 1898 5 1899
spec 1892 122 1900
mp 716 1901 888
subst 1849 1875 145 1883 1902
mp 1841 1874 1903
* 1 17
= 1 145
* 1 122
= 607 1907
spec 66 17 888
spec 1908 1 1909
refl 70
law 1911
subst 1906 70 1905 1910 1912
= 276 17
imp 1914 89
all 1915
imp 1916 89
= 276 69
imp 1918 89
all 1919
imp 1920 89
imp 1917 1921
spec 1898 1 1899
spec 1922 17 1923
mp 720 1924 888
subst 1849 1905 70 1913 1925
mp 1837 1904 1926
mp 755 888 1927
= 357 356
imp 1929 89
all 1930
imp 1931 89
= 357 229
imp 1933 89
all 1934
imp 1935 89
= 276 410
imp 1937 89
all 1938
imp 1939 89
+ 410 5
= 276 1941
imp 1942 89
all 1943
imp 1944 89
imp 1849 1945
imp 1940 1946
spec 1871 69 1872
spec 1947 607 1948
* 5 17
= 1 229
spec 1908 5 1909
refl 69
law 1953
subst 1951 69 1950 1952 1954
spec 1892 17 1900
mp 716 1956 888
subst 1849 1950 69 1955 1957
mp 1936 1949 1958
= 1 356
spec 1878 1 1879
refl 607
law 1962
subst 1960 607 1907 1961 1963
spec 1922 122 1923
mp 720 1965 888
subst 1849 1907 607 1964 1966
mp 1932 1959 1967
mp 760 1928 1968
intro 1969
intro 1970
mp 720 888 888
intro 1972
intro 1973
mp 722 888 1974
intro 1975
dne 1976
mp 720 1971 1977
intro 1978
mp 716 888 888
intro 1980
intro 1981
mp 722 888 1982
intro 1983
dne 1984
mp 716 1979 1985
intro 1986
mp 723 1987 888
intro 1988
gen 1989
gen 1990
gen 1991
gen 1992
gen 1993
mp 783 1833 1994
intro 1995
= 1 17
= 17 25
= 1 5
refl 1
law 2000
subst 1999 1 0 888 2001
+ 17 0
= 1 2003
+ 5 0
add0 5
law 2006
refl 2005
law 2008
subst 2004 2005 5 2007 2009
subst 1998 0 1 2002 2010
refl 5
law 2012
subst 1997 5 8 2011 2013
subst 1167 8 5 2014 888
mp 671 888 2015
spec 102 17 888
subst 1167 0 1 2002 2017
mp 679 2016 2018
intro 2019
intro 2020
mp 397 888 888
mp 189 2021 2022
mp 772 888 2023
intro 2024
subst 1997 5 0 888 2013
subst 1167 0 5 2026 2017
mp 671 888 2027
= 5 13
+ 0 5
= 1 2030
spec 3 1 888
refl 2
law 2033
subst 2031 2 1 2032 2034
subst 2029 0 5 2026 2035
subst 1999 1 8 2036 2001
subst 1167 8 1 2037 888
mp 679 2028 2038
intro 2039
mp 772 888 2040
intro 2041
mp 397 2025 2042
intro 2043
dne 2044
intro 2045
= 70 0
imp 592 189
imp 2047 2048
spec 400 5 888
spec 2049 1 2050
mp 99 2051 888
mp 398 2046 2052
intro 2053
intro 2054
gen 2055
gen 2056
gen 2057
mp 777 1996 2058
intro 2059
= 276 251
imp 2061 89
all 2062
imp 2063 89
= 276 352
imp 2065 89
all 2066
imp 2067 89
imp 2064 2068
spec 1898 122 1899
spec 2069 5 2070
mp 688 2071 888
mp 1841 1874 2072
= 276 137
imp 2074 89
all 2075
imp 2076 89
= 276 356
imp 2078 89
all 2079
imp 2080 89
imp 2077 2081
spec 1898 17 1899
spec 2082 1 2083
mp 692 2084 888
mp 1837 2073 2085
mp 755 888 2086
spec 2082 5 2083
mp 692 2088 888
mp 1936 1949 2089
spec 2069 1 2070
mp 688 2091 888
mp 1932 2090 2092
mp 760 2087 2093
intro 2094
intro 2095
mp 692 888 888
intro 2097
intro 2098
mp 694 888 2099
intro 2100
dne 2101
mp 692 2096 2102
intro 2103
mp 688 888 888
intro 2105
intro 2106
mp 694 888 2107
intro 2108
dne 2109
mp 688 2104 2110
intro 2111
mp 695 2112 888
intro 2113
gen 2114
gen 2115
gen 2116
gen 2117
gen 2118
mp 769 2060 2119
intro 2120
= 353 229
imp 2122 89
all 2123
imp 2124 89
* 122 64
= 2126 69
spec 2123 64 888
* 137 1950
= 2129 1
* 607 5
* 356 17
= 2132 1905
refl 2131
law 2134
subst 2133 607 17 888 2135
= 1 2132
* 356 1
* 137 59
= 2138 2139
* 352 1
* 251 59
= 2141 2142
all 2143
spec 86 122 888
spec 2144 1 2145
spec 2140 5 2146
subst 2137 2131 2126 2147 2135
subst 2130 2131 69 2136 2148
mp 2127 2128 2149
intro 2150
mp 2125 888 2151
intro 2152
gen 2153
mp 670 888 2154
intro 2155
dne 2156
intro 2157
gen 2158
gen 2159
gen 2160
mp 750 2121 2161
intro 2162
+ 251 5
= 276 2164
imp 2165 89
all 2166
imp 2167 89
imp 1849 2168
imp 2064 2169
spec 1871 122 1872
spec 2170 5 2171
mp 688 2172 888
mp 716 2173 888
mp 728 888 2174
= 276 452
imp 2176 89
all 2177
imp 2178 89
imp 1849 2179
imp 2077 2180
spec 1871 17 1872
spec 2181 1 2182
mp 692 2183 888
mp 720 2184 888
mp 732 2175 2185
intro 2186
intro 2187
mp 720 2188 1977
intro 2189
mp 716 2190 1985
intro 2191
mp 723 2192 888
intro 2193
mp 692 2194 2102
intro 2195
mp 688 2196 2110
intro 2197
mp 695 2198 888
intro 2199
intro 2200
gen 2201
gen 2202
gen 2203
gen 2204
gen 2205
mp 742 2163 2206
intro 2207
= 353 828
imp 2209 89
all 2210
imp 2211 89
= 357 916
imp 2213 89
all 2214
imp 2215 89
* 137 8
= 2217 828
spec 2214 8 888
* 251 18
= 2220 1
+ 356 353
+ 411 352
= 2223 1
+ 122 353
+ 137 352
= 2226 138
refl 2225
law 2228
subst 2227 353 17 888 2229
+ 1 352
= 2223 2231
refl 2222
law 2233
subst 2232 356 122 888 2234
subst 2224 2225 828 2230 2235
* 251 25
+ 411 357
= 2237 2238
* 236 8
+ 279 276
= 2240 2241
all 2242
spec 74 137 888
spec 2243 5 2244
spec 2239 1 2245
subst 2221 2222 828 2236 2246
mp 2218 2219 2247
intro 2248
mp 2216 888 2249
intro 2250
gen 2251
mp 1162 888 2252
intro 2253
dne 2254
mp 2212 888 2255
intro 2256
gen 2257
mp 670 888 2258
intro 2259
dne 2260
intro 2261
intro 2262
gen 2263
gen 2264
gen 2265
mp 712 2208 2266
intro 2267
= 276 156
imp 2269 89
all 2270
imp 2271 89
= 357 828
imp 2273 89
all 2274
imp 2275 89
imp 2179 1849
imp 2077 2277
imp 1868 1864
imp 1860 2279
all 2280
spec 683 137 888
spec 2281 17 2282
spec 2278 5 2283
mp 692 2284 888
= 137 1
= 1 452
= 138 137
add0 122
law 2289
subst 2288 0 1 2002 2290
refl 123
law 2292
subst 2287 123 122 2291 2293
subst 2286 123 18 888 2294
subst 1849 122 18 2295 888
mp 2276 2285 2296
subst 1849 5 2005 2010 2297
subst 2272 0 1 2002 2298
intro 2299
mp 189 2300 2022
mp 699 888 2301
intro 2302
+ 5 17
= 276 2304
imp 2305 89
all 2306
imp 2307 89
= 357 452
imp 2309 89
all 2310
imp 2311 89
imp 2168 1849
imp 2064 2313
spec 2281 122 2282
spec 2314 1 2315
mp 688 2316 888
= 122 1
subst 2287 123 18 888 2293
= 1 828
= 123 122
add0 17
law 2322
subst 2321 0 5 2026 2323
refl 18
law 2325
subst 2320 18 17 2324 2326
subst 2318 18 123 2319 2327
subst 1849 17 123 2328 888
mp 2312 2317 2329
subst 1849 1 2 2035 2330
subst 2308 0 5 2026 2331
mp 699 888 2332
intro 2333
mp 397 2303 2334
intro 2335
dne 2336
intro 2337
mp 398 2338 2052
intro 2339
mp 692 2340 2102
intro 2341
mp 688 2342 2110
intro 2343
mp 695 2344 888
intro 2345
intro 2346
intro 2347
gen 2348
gen 2349
gen 2350
gen 2351
gen 2352
mp 707 2268 2353
intro 2354
+ 916 1
= 2356 137
imp 2357 89
all 2358
imp 2359 89
= 1 122
refl 17
law 2362
subst 2361 17 0 888 2363
spec 102 137 888
subst 1849 0 17 2364 2365
intro 2366
= 123 0
imp 2368 89
all 2369
imp 2370 89
spec 666 17 888
+ 122 137
+ 2373 1
+ 0 137
= 2374 2375
imp 2376 89
all 2377
imp 2378 89
+ 452 1
= 2380 2030
imp 2381 89
all 2382
imp 2383 89
= 138 0
imp 2385 89
all 2386
imp 2387 89
imp 2384 2388
+ 2164 1
= 2390 18
imp 2391 89
all 2392
imp 2393 89
= 451 17
imp 2395 89
all 2396
imp 2397 89
imp 2394 2398
all 2399
spec 164 17 888
spec 2400 0 2401
spec 2389 122 2402
= 2356 2375
imp 2404 89
all 2405
imp 2406 89
= 2374 916
imp 2408 89
all 2409
imp 2410 89
+ 137 251
+ 2412 1
= 2413 404
imp 2414 89
all 2415
imp 2416 89
+ 404 1
= 2418 5
imp 2419 89
all 2420
imp 2421 89
= 2413 5
imp 2423 89
all 2424
imp 2425 89
imp 2422 2426
imp 2417 2427
+ 0 122
+ 251 236
+ 2430 1
= 2431 17
imp 2432 89
all 2433
imp 2434 89
= 2431 5
imp 2436 89
all 2437
imp 2438 89
imp 118 2439
imp 2435 2440
all 2441
+ 17 122
spec 135 2443 888
spec 2442 828 2444
spec 2428 2429 2445
= 2443 828
= 2373 1
imp 2448 2426
spec 120 2443 888
spec 2449 828 2450
= 1 916
+ 1 137
= 138 2453
spec 15 122 888
spec 2454 17 2455
refl 828
law 2457
subst 2452 828 2443 2456 2458
mp 2447 2451 2459
mp 2411 2446 2460
= 138 2375
imp 2462 89
all 2463
imp 2464 89
= 2418 251
imp 2466 89
all 2467
imp 2468 89
= 451 5
imp 2470 89
all 2471
imp 2472 89
imp 2473 2422
imp 2469 2474
+ 911 1
= 2476 17
imp 2477 89
all 2478
imp 2479 89
= 2476 5
imp 2481 89
all 2482
imp 2483 89
imp 118 2484
imp 2480 2485
all 2486
spec 135 828 888
spec 2487 122 2488
spec 2475 2429 2489
mp 2360 2490 888
= 122 2429
imp 2286 2473
spec 120 122 888
spec 2493 2429 2494
= 1 2375
spec 3 122 888
refl 2429
law 2498
subst 2496 2429 122 2497 2499
mp 2492 2495 2500
mp 2465 2491 2501
mp 2407 2461 2502
mp 2379 2403 2503
mp 2371 2372 2504
mp 563 2367 2505
intro 2506
+ 352 1
= 2508 137
imp 2509 89
all 2510
imp 2511 89
= 2356 352
imp 2513 89
all 2514
imp 2515 89
= 2418 320
imp 2517 89
all 2518
imp 2519 89
+ 320 1
= 2521 5
imp 2522 89
all 2523
imp 2524 89
imp 2525 2422
imp 2520 2526
spec 2487 353 2488
spec 2527 122 2528
= 828 353
= 916 1
imp 2531 2422
spec 120 828 888
spec 2532 353 2533
= 1 352
refl 353
law 2536
subst 2535 353 828 888 2537
mp 2530 2534 2538
mp 2516 2529 2539
+ 411 1
= 2541 137
imp 2542 89
all 2543
imp 2544 89
= 2508 411
imp 2546 89
all 2547
imp 2548 89
= 2521 323
imp 2550 89
all 2551
imp 2552 89
+ 323 1
= 2554 5
imp 2555 89
all 2556
imp 2557 89
imp 2558 2525
imp 2553 2559
+ 319 1
= 2561 17
imp 2562 89
all 2563
imp 2564 89
= 2561 5
imp 2566 89
all 2567
imp 2568 89
imp 118 2569
imp 2565 2570
all 2571
spec 135 353 888
spec 2572 356 2573
spec 2560 122 2574
= 451 251
imp 2576 89
all 2577
imp 2578 89
+ 236 1
= 2580 236
imp 2581 89
all 2582
imp 2583 89
= 2521 279
imp 2585 89
all 2586
imp 2587 89
imp 118 2588
imp 2584 2589
+ 241 1
= 2591 241
imp 2592 89
all 2593
imp 2594 89
+ 324 1
= 2596 275
imp 2597 89
all 2598
imp 2599 89
imp 118 2600
imp 2595 2601
all 2602
+ 233 1
= 2604 122
imp 2605 89
all 2606
imp 2607 89
+ 234 1
= 2609 145
imp 2610 89
all 2611
imp 2612 89
imp 118 2613
imp 2608 2614
all 2615
all 2616
spec 154 137 888
spec 2617 137 2618
spec 2603 1 2619
spec 2590 5 2620
spec 107 137 888
mp 2579 2621 2622
imp 131 89
= 8 122
imp 2625 89
all 2626
imp 2627 89
imp 2624 2628
spec 204 5 888
spec 2629 1 2630
mp 198 2631 888
mp 202 2623 2632
mp 2549 2575 2633
= 356 122
= 411 1
imp 2636 2558
spec 120 356 888
spec 2637 122 2638
mp 2635 2639 888
mp 2545 2634 2640
mp 2512 2540 2641
mp 2360 2507 2642
mp 692 888 2643
intro 2644
spec 2075 1 888
+ 137 357
= 2647 916
+ 1 279
= 2649 2453
= 279 137
imp 2650 2651
+ 1 324
= 2653 13
= 324 5
imp 2654 2655
all 2656
spec 46 357 888
spec 2657 122 2658
spec 2652 137 2659
+ 251 279
= 2661 1
+ 323 279
= 2663 1
* 236 156
= 2665 1
= 2665 276
refl 2237
law 2668
subst 2667 25 5 888 2669
subst 2666 352 916 888 2670
= 1 2665
* 236 123
+ 323 276
= 2673 2674
* 241 8
+ 275 280
= 2676 2677
all 2678
spec 74 251 888
spec 2679 17 2680
spec 2675 1 2681
subst 2672 2237 2238 2682 2669
subst 2664 2237 916 2671 2683
= 2661 2649
= 1 323
refl 411
law 2687
subst 2686 411 137 888 2688
refl 2647
law 2690
subst 2685 137 411 2689 2691
subst 2662 2238 916 2684 2692
mp 2648 2660 2693
mp 689 2646 2694
intro 2695
mp 2077 888 2696
intro 2697
gen 2698
mp 117 888 2699
intro 2700
dne 2701
mp 692 888 2702
intro 2703
mp 198 2645 2704
intro 2705
dne 2706
mp 692 888 2707
intro 2708
gen 2709
mp 2211 888 2710
intro 2711
dne 2712
mp 1163 888 2713
intro 2714
gen 2715
mp 670 888 2716
intro 2717
dne 2718
intro 2719
intro 2720
gen 2721
gen 2722
gen 2723
mp 684 2355 2724
intro 2725
spec 212 1 888
spec 211 0 2727
mp 665 2728 888
spec 112 1 888
mp 112 2729 2730
intro 2731
gen 2732
mp 667 2726 2733
intro 2734
mp 519 888 888
intro 2736
intro 2737
mp 561 888 2738
intro 2739
dne 2740
= 145 251
imp 612 646
imp 2743 89
imp 2744 89
imp 2742 2745
imp 2746 89
imp 2747 89
all 2748
imp 2749 89
imp 2750 89
all 2751
imp 2752 89
mp 525 888 888
intro 2754
intro 2755
mp 527 888 2756
intro 2757
dne 2758
mp 507 888 888
intro 2760
intro 2761
mp 524 2759 2762
intro 2763
dne 2764
= 356 236
= 353 251
imp 2767 646
imp 2768 89
imp 2769 89
imp 2766 2770
imp 2771 89
imp 2772 89
all 2773
imp 2774 89
imp 2775 89
all 2776
imp 2777 89
= 229 251
imp 515 634
all 2780
imp 2781 89
imp 612 2782
imp 2783 89
imp 2784 89
imp 2779 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
spec 2776 5 888
spec 2788 1 888
mp 633 888 888
mp 504 888 888
= 353 236
imp 2795 89
all 2796
imp 2797 89
imp 2767 89
all 2799
imp 2800 89
= 59 241
imp 2802 89
all 2803
imp 2804 89
imp 619 511
imp 2805 2806
all 2807
imp 2808 89
imp 2801 2809
imp 2810 89
imp 2811 89
imp 2798 2812
imp 2813 89
= 379 137
imp 2815 89
all 2816
imp 2817 89
imp 612 2781
imp 2779 2819
imp 2818 2820
imp 2814 2821
= 357 241
imp 2823 89
all 2824
imp 2825 89
= 357 236
imp 2827 89
all 2828
imp 2829 89
= 59 233
imp 2831 89
all 2832
imp 2833 89
imp 2805 619
imp 2834 2835
all 2836
imp 2837 89
imp 2830 2838
imp 2839 89
imp 2840 89
imp 2826 2841
imp 2842 89
= 379 251
imp 2844 89
all 2845
imp 2846 89
imp 2767 636
imp 2766 2848
imp 2847 2849
imp 2843 2850
all 2851
= 607 233
imp 2853 89
all 2854
imp 2855 89
= 607 241
imp 2857 89
all 2858
imp 2859 89
= 59 231
imp 2861 89
all 2862
imp 2863 89
imp 2834 515
imp 2864 2865
all 2866
imp 2867 89
imp 2860 2868
imp 2869 89
imp 2870 89
imp 2856 2871
imp 2872 89
= 69 241
= 70 236
imp 2875 636
imp 2874 2876
imp 632 2877
imp 2873 2878
all 2879
all 2880
= 607 231
imp 2882 89
all 2883
imp 2884 89
imp 1411 620
all 2886
imp 2887 89
imp 615 2888
imp 2889 89
imp 2890 89
imp 2885 2891
imp 2892 89
= 69 233
imp 2894 637
imp 632 2895
imp 2893 2896
all 2897
all 2898
all 2899
spec 644 137 888
spec 2900 122 2901
spec 2881 17 2902
spec 2852 5 2903
spec 2822 1 2904
mp 628 2905 888
mp 632 2906 888
mp 633 2907 888
mp 504 2908 888
mp 636 2794 2909
intro 2910
mp 648 2793 2911
intro 2912
mp 651 2792 2913
intro 2914
mp 2790 2791 2915
intro 2916
mp 2778 888 2917
intro 2918
gen 2919
mp 506 2765 2920
intro 2921
dne 2922
mp 2753 888 2923
intro 2924
gen 2925
mp 518 2741 2926
intro 2927
dne 2928
intro 2929
intro 2930
gen 2931
gen 2932
gen 2933
mp 662 2735 2934
intro 2935
spec 590 1 888
* 137 51
= 2138 2938
imp 2939 89
all 2940
imp 2941 89
= 122 0
imp 2943 89
= 137 0
imp 2945 89
* 411 1
= 2947 352
imp 2948 89
all 2949
imp 2950 89
imp 2951 487
imp 2946 2952
= 251 0
imp 2954 89
* 320 1
= 2956 279
imp 2957 89
all 2958
imp 2959 89
imp 2960 487
imp 2955 2961
all 2962
spec 601 122 888
spec 2963 1 2964
spec 2953 51 2965
= 0 122
= 0 1
imp 2968 89
imp 387 2969
spec 187 0 888
spec 2970 122 2971
mp 2818 2972 888
= 1 137
refl 122
law 2975
subst 2974 122 0 888 2976
mp 2967 2973 2977
intro 2978
mp 2944 2966 2979
= 2947 5
imp 2981 89
all 2982
imp 2983 89
* 122 51
= 1 2938
spec 53 122 888
refl 2985
law 2988
subst 2986 2985 122 2987 2989
= 2138 251
imp 2991 89
all 2992
imp 2993 89
= 2138 236
imp 2995 89
all 2996
imp 2997 89
mp 2811 888 888
intro 2999
intro 3000
mp 2813 888 3001
intro 3002
dne 3003
mp 2808 888 888
intro 3005
intro 3006
mp 2810 3004 3007
intro 3008
dne 3009
spec 2807 607 3010
imp 487 2951
imp 487 2960
all 3013
spec 605 122 888
spec 3014 1 3015
spec 3012 17 3016
mp 519 3017 888
subst 2984 229 251 888 3018
mp 2998 3011 3019
spec 3012 5 3016
mp 495 3021 888
subst 2984 145 137 888 3022
mp 2994 3020 3023
subst 2984 122 2985 2990 3024
mp 2942 2980 3025
mp 588 2937 3026
intro 3027
intro 3028
gen 3029
intro 3030
intro 3031
intro 3032
intro 3033
gen 3034
gen 3035
gen 3036
gen 3037
gen 3038
mp 645 2936 3039
intro 3040
* 410 1
= 3042 143
imp 3043 89
all 3044
imp 3045 89
spec 3044 1 888
* 410 5
= 3048 1
* 122 70
* 137 145
= 3051 353
refl 3050
law 3053
subst 3052 70 5 888 3054
* 17 122
* 1 3056
= 1 3051
= 3051 1
* 122 1905
* 137 1875
= 3061 1
* 1 229
* 5 410
= 3064 59
spec 1878 17 1879
refl 3063
law 3067
subst 3065 229 3056 3066 3068
* 1907 17
* 5 137
* 3071 1
* 5 353
= 3072 3073
spec 86 1 888
spec 85 122 3075
spec 3074 17 3076
* 607 17
* 356 122
= 3079 1907
refl 3078
law 3081
subst 3080 607 1907 1961 3082
= 1 3079
spec 2140 17 2146
subst 3084 3078 3060 3085 3082
subst 3062 3078 3070 3083 3086
subst 3062 3070 3063 3077 3087
subst 3062 3063 3057 3069 3088
subst 3052 70 1905 1910 3054
subst 3059 3060 3057 3089 3090
subst 3058 3050 3057 3091 3054
* 3056 1
* 122 137
* 3094 5
= 3095 1
* 17 1907
* 122 3071
= 3098 1
* 1905 122
* 1875 1
* 5 607
= 3101 3102
spec 85 17 3075
spec 3103 122 3104
* 70 122
* 145 137
= 3107 1877
refl 3106
law 3109
subst 3108 70 1905 1910 3110
= 1 3107
* 145 1
* 122 59
= 3113 3114
all 2140
spec 86 17 888
spec 3116 1 3117
spec 3115 122 3118
subst 3112 3106 3097 3119 3110
subst 3099 3106 3100 3111 3120
subst 3099 3100 3057 3105 3121
* 17 607
* 122 356
= 3124 607
refl 3123
law 3126
subst 3125 607 1907 1961 3127
* 3094 1
* 122 353
= 3129 3130
spec 3116 122 3117
spec 3131 1 3132
subst 3096 3123 3097 3128 3133
subst 3096 3097 3057 3122 3134
= 3048 64
refl 593
law 3137
subst 3136 229 3056 3066 3138
subst 3049 3093 3057 3135 3139
subst 3049 3057 3050 3092 3140
subst 3049 3050 145 3055 3141
mp 594 3047 3142
intro 3143
mp 3046 888 3144
intro 3145
gen 3146
mp 486 888 3147
intro 3148
dne 3149
intro 3150
gen 3151
gen 3152
gen 3153
mp 606 3041 3154
intro 3155
spec 669 1 888
= 137 191
imp 3158 89
all 3159
spec 196 122 888
mp 2944 3161 888
= 145 17
* 145 191
= 3164 218
* 143 191
* 122 191
= 3166 3167
= 143 122
imp 3168 3169
* 407 191
= 3171 219
= 407 5
imp 3172 3173
all 3174
spec 227 145 888
spec 3175 17 3176
spec 3170 1 3177
* 143 1
= 3179 607
* 143 251
= 3181 1
* 17 137
* 402 17
= 3184 1
* 1 251
= 357 3186
spec 66 137 888
spec 3187 17 3188
subst 3185 143 3183 3189 888
* 5 3094
= 1 3184
* 137 251
* 3193 17
= 3194 1
* 17 251
* 137 3196
= 3197 1
* 1875 137
* 3183 1
* 17 353
= 3200 3201
all 3115
spec 86 5 888
spec 3203 122 3204
spec 3202 137 3205
= 3181 3186
refl 3107
law 3208
subst 3207 145 1875 1880 3209
= 1 3181
* 137 70
= 3179 3212
spec 2144 5 2145
spec 3213 137 3214
subst 3211 3107 3098 3215 3209
subst 3198 3107 3199 3210 3216
subst 3198 3199 3191 3206 3217
* 137 411
= 3219 353
spec 3187 5 3188
refl 3124
law 3222
subst 3220 356 3071 3221 3223
* 3193 1
* 137 357
= 3225 3226
spec 2144 137 2145
spec 3227 5 3228
subst 3195 3124 3098 3224 3229
subst 3195 3098 3191 3218 3230
= 3184 1905
spec 3187 122 3188
refl 3048
law 3234
subst 3232 410 3094 3233 3235
subst 3185 3095 3191 3231 3236
subst 3192 3048 3191 3237 3235
subst 3182 3199 3191 3206 3210
subst 3182 3191 3048 3238 3239
subst 3182 3048 3183 3190 3240
subst 3180 137 191 888 3241
mp 3165 3178 3242
mp 3163 888 3243
intro 3244
gen 3245
mp 3160 3162 3246
intro 3247
dne 3248
mp 484 3157 3249
intro 3250
mp 671 888 3251
intro 3252
gen 3253
mp 596 888 3254
intro 3255
dne 3256
intro 3257
intro 3258
gen 3259
gen 3260
gen 3261
mp 602 3156 3262
intro 3263
spec 498 1 888
spec 497 51 3265
mp 588 3266 888
spec 97 1 888
mp 97 3267 3268
intro 3269
gen 3270
mp 591 3264 3271
intro 3272
spec 2970 1 2971
mp 387 3274 888
imp 2943 592
imp 3276 89
imp 189 3277
imp 3277 189
imp 3279 89
imp 3278 3280
imp 3281 89
imp 537 3282
imp 619 554
all 3284
imp 3285 89
imp 495 3286
imp 3287 89
imp 3288 89
imp 511 3289
imp 3290 89
imp 2945 397
imp 3292 89
imp 189 3293
imp 3293 189
imp 3295 89
imp 3294 3296
imp 3297 89
imp 3291 3298
all 3299
spec 573 17 888
spec 3300 5 3301
spec 3283 1 3302
mp 562 3303 888
mp 567 888 888
intro 3305
intro 3306
mp 569 3304 3307
intro 3308
dne 3309
mp 565 3310 888
subst 1999 1 0 3311 2001
mp 2968 3275 3312
intro 3313
intro 3314
mp 576 888 3315
imp 2969 387
imp 112 3317
spec 208 0 888
spec 3318 1 3319
mp 112 3320 2730
mp 566 888 888
intro 3322
intro 3323
mp 569 3304 3324
intro 3325
dne 3326
mp 189 3327 888
mp 565 888 3328
intro 3329
refl 0
law 3331
subst 189 0 1 888 3332
mp 189 3330 3333
intro 3334
mp 2969 3321 3335
intro 3336
mp 577 3316 3337
intro 3338
intro 3339
gen 3340
gen 3341
gen 3342
mp 584 3273 3343
intro 3344
= 48 122
imp 3346 89
all 3347
imp 3348 89
spec 475 17 888
subst 515 1 0 888 2741
mp 3349 3350 3351
mp 563 888 3352
= 48 17
imp 3354 89
all 3355
imp 3356 89
spec 475 5 888
mp 559 888 888
intro 3359
intro 3360
mp 561 888 3361
intro 3362
dne 3363
mp 495 888 888
intro 3365
intro 3366
mp 558 3364 3367
intro 3368
dne 3369
subst 519 1 0 888 3370
mp 3357 3358 3371
mp 396 3353 3372
intro 3373
intro 3374
mp 566 888 3375
imp 49 89
all 3377
imp 3378 89
imp 102 102
imp 102 3380
all 3381
imp 3382 89
imp 3379 3383
imp 3384 89
imp 3385 89
imp 3379 3386
imp 3387 89
imp 102 495
imp 102 3389
all 3390
imp 3391 89
imp 102 3392
imp 3393 89
imp 3394 89
imp 102 3395
imp 3396 89
imp 2047 89
all 3398
imp 3399 89
imp 102 519
imp 102 3401
all 3402
imp 3403 89
imp 3400 3404
imp 3405 89
imp 3406 89
imp 3400 3407
imp 3408 89
imp 3397 114
imp 3409 3410
all 3411
imp 102 520
all 3413
imp 3414 89
imp 507 3415
imp 3416 89
imp 3417 89
imp 3400 3418
imp 3419 89
imp 102 529
all 3421
imp 3422 89
imp 519 3423
imp 3424 89
imp 3425 89
imp 102 3426
imp 3427 89
imp 3428 114
imp 3420 3429
all 3430
all 3431
spec 542 0 888
spec 3432 0 3433
spec 3412 1 3434
spec 3411 0 3435
imp 495 519
imp 102 3437
all 3438
imp 3439 89
imp 487 3440
imp 3441 89
imp 3442 89
imp 3400 3443
imp 3444 89
imp 495 520
all 3446
imp 3447 89
imp 507 3448
imp 3449 89
imp 3450 89
imp 487 3451
imp 3452 89
subst 3453 17 0 888 888
subst 3445 5 0 888 3454
mp 3397 3436 3455
spec 552 0 888
mp 3388 3456 3457
intro 3458
mp 396 888 888
intro 3460
intro 3461
mp 564 888 3462
intro 3463
dne 3464
mp 396 3459 3465
intro 3466
mp 563 888 888
intro 3468
intro 3469
mp 564 888 3470
intro 3471
dne 3472
mp 563 3467 3473
intro 3474
mp 565 3475 888
intro 3476
mp 567 3376 3477
intro 3478
intro 3479
gen 3480
gen 3481
gen 3482
mp 574 3345 3483
intro 3484
spec 102 1 888
mp 102 888 3486
spec 92 1 888
mp 92 888 3488
intro 888
intro 3490
gen 3491
mp 546 3489 3492
intro 3493
mp 549 3487 3494
intro 3495
gen 3496
mp 553 3485 3497
intro 3498
= 17 1
imp 519 3500
imp 679 3501
spec 498 5 888
spec 3502 1 3503
mp 534 888 888
intro 3505
intro 3506
mp 536 888 3507
intro 3508
dne 3509
mp 531 888 888
intro 3511
intro 3512
mp 533 3510 3513
intro 3514
dne 3515
spec 530 5 3516
mp 503 888 888
intro 3518
intro 3519
mp 527 888 3520
intro 3521
dne 3522
mp 503 3517 3523
mp 507 3524 2765
mp 487 3504 3525
mp 522 888 888
intro 3527
intro 3528
mp 524 2759 3529
intro 3530
dne 3531
spec 521 1 3532
mp 515 888 888
intro 3534
intro 3535
mp 536 888 3536
intro 3537
dne 3538
mp 515 3533 3539
mp 533 3510 2738
intro 3541
dne 3542
mp 519 3540 3543
mp 495 3526 3544
intro 3545
intro 3546
gen 3547
gen 3548
gen 3549
gen 3550
mp 543 3499 3551
intro 3552
imp 2628 3500
imp 131 3554
spec 212 5 888
spec 3555 1 3556
imp 190 131
imp 679 3558
spec 490 5 888
spec 3559 1 3560
mp 487 3561 888
mp 190 3562 888
mp 118 3557 3563
spec 490 1 888
spec 489 5 3565
mp 495 3566 888
mp 397 3567 888
mp 202 3564 3568
mp 114 888 3569
intro 3570
subst 114 0 5 2026 888
intro 3572
subst 519 1 0 888 888
mp 3357 3358 3574
mp 396 3573 3575
subst 1999 1 5 3576 2001
mp 114 888 3577
intro 3578
mp 190 3571 3579
intro 3580
dne 3581
mp 114 888 3582
intro 3583
subst 3500 0 1 2002 888
intro 3585
spec 475 1 888
subst 495 5 0 888 888
mp 474 3587 3588
mp 189 3586 3589
mp 114 888 3590
intro 3591
mp 397 3584 3592
intro 3593
dne 3594
intro 3595
intro 3596
gen 3597
gen 3598
mp 499 3553 3599
intro 3600
+ 145 1
= 3602 17
imp 3603 89
all 3604
imp 3605 89
= 123 145
imp 3607 89
all 3608
imp 3609 89
= 138 143
imp 3611 89
all 3612
imp 3613 89
= 144 5
imp 3615 89
all 3616
imp 3617 89
= 138 5
imp 3619 89
all 3620
imp 3621 89
imp 3618 3622
imp 3614 3623
imp 118 2473
imp 2398 3625
all 3626
spec 135 17 888
spec 3627 70 3628
spec 3624 5 3629
= 138 356
imp 3631 89
all 3632
imp 3633 89
imp 387 3634
spec 482 17 888
spec 3635 1 3636
mp 189 888 3333
intro 3638
mp 2969 3321 3639
mp 387 3637 3640
mp 3610 3630 3641
= 145 1
imp 3643 3618
spec 120 70 888
spec 3644 5 3645
mp 484 3646 888
mp 3606 3642 3647
intro 3648
* 17 0
mul0 17
law 3651
= 145 607
subst 3653 1 0 888 1912
subst 3643 3650 0 3652 3654
subst 1906 70 5 888 1912
subst 3500 70 0 3655 3656
mp 396 888 3657
intro 3658
mp 190 3649 3659
mp 127 888 3660
intro 3661
gen 3662
mp 486 888 3663
intro 3664
dne 3665
intro 3666
intro 3667
gen 3668
gen 3669
mp 491 3601 3670
intro 3671
* 17 51
+ 3673 1
= 3674 69
imp 3675 89
all 3676
imp 3677 89
= 25 3673
imp 3679 89
all 3680
imp 3681 89
= 123 2985
imp 3683 89
all 3684
imp 3685 89
+ 2985 1
= 3687 5
imp 3688 89
all 3689
imp 3690 89
imp 3691 131
imp 3686 3692
= 138 17
imp 3694 89
all 3695
imp 3696 89
imp 118 3622
imp 3697 3698
all 3699
* 5 51
spec 135 5 888
spec 3700 3701 3702
spec 3693 59 3703
= 5 3701
imp 3500 131
spec 120 5 888
spec 3706 3701 3707
= 1 3673
spec 53 5 888
refl 3701
law 3711
subst 3709 3701 5 3710 3712
mp 3705 3708 3713
mp 3682 3704 3714
= 25 17
imp 3716 89
all 3717
imp 3718 89
imp 2321 89
all 3720
imp 3721 89
= 3687 145
imp 3723 89
all 3724
imp 3725 89
imp 387 3726
imp 3722 3727
imp 2288 89
all 3729
imp 3730 89
= 144 356
imp 3732 89
all 3733
imp 3734 89
imp 118 3735
imp 3731 3736
all 3737
= 451 122
imp 3739 89
all 3740
imp 3741 89
= 2541 145
imp 3743 89
all 3744
imp 3745 89
imp 118 3746
imp 3742 3747
all 3748
all 3749
spec 154 5 888
spec 3750 5 3751
spec 3738 51 3752
spec 3728 1 3753
spec 107 5 888
mp 3719 3754 3755
mp 387 3756 888
mp 3678 3715 3757
intro 3758
gen 3759
gen 3760
mp 483 3672 3761
intro 3762
spec 49 1 888
* 0 5
= 1 3765
refl 48
law 3767
subst 3766 48 5 888 3768
subst 3500 48 0 3764 3769
mp 396 888 3770
intro 3771
gen 3772
mp 473 888 3773
intro 3774
dne 3775
intro 3776
gen 3777
mp 476 3763 3778
intro 3779
+ 785 231
= 3781 0
imp 3782 89
* 785 1
+ 444 3784
+ 1500 3785
+ 814 249
+ 1505 3787
= 3786 3788
+ 241 137
= 2604 3790
imp 3789 3791
imp 3783 3792
imp 1476 3793
= 841 0
imp 3795 89
* 785 5
+ 3797 1477
+ 1513 3798
+ 1732 3784
+ 1521 3800
= 3799 3801
+ 231 1
+ 233 5
= 3803 3804
imp 3802 3805
imp 3796 3806
imp 787 3807
all 3808
+ 793 784
= 3810 0
imp 3811 89
* 784 17
+ 1532 3813
* 793 1
+ 1732 3815
+ 3814 3816
+ 786 1765
+ 1738 1477
+ 3818 3819
= 3817 3820
+ 785 1
= 3822 18
imp 3821 3823
imp 3812 3824
imp 1289 3825
all 3826
all 3827
* 791 793
= 3829 0
= 836 0
imp 3831 89
* 791 122
+ 3833 1765
+ 1738 1290
+ 3834 3835
* 793 122
+ 3837 1759
+ 1214 3815
+ 3838 3839
= 3836 3840
imp 3841 415
imp 3832 3842
imp 3830 3843
all 3844
all 3845
all 3846
* 925 137
= 3848 0
+ 925 137
= 3850 0
imp 3851 89
* 925 122
+ 3853 143
* 925 1
+ 356 3855
+ 3854 3856
+ 410 1247
+ 1220 353
+ 3858 3859
= 3857 3860
imp 3861 415
imp 3852 3862
imp 3849 3863
all 3864
all 3865
all 3866
all 3867
spec 423 231 888
spec 3868 233 3869
spec 3847 241 3870
spec 3828 236 3871
spec 3809 122 3872
spec 3794 17 3873
mp 426 3874 888
mp 429 3875 888
mp 438 3876 888
mp 450 888 3877
+ 789 439
+ 239 3784
+ 3879 3880
+ 435 818
* 785 17
+ 3883 249
+ 3882 3884
= 3881 3885
+ 251 17
= 2580 3887
imp 3886 3888
imp 3783 3889
imp 1476 3890
+ 790 3798
+ 806 3800
= 3892 3893
= 2591 1000
imp 3894 3895
imp 3796 3896
imp 787 3897
all 3898
+ 794 3813
+ 3900 3816
+ 936 1765
+ 3902 3819
= 3901 3903
= 2604 18
imp 3904 3905
imp 3812 3906
imp 1289 3907
all 3908
all 3909
spec 3847 251 3870
spec 3910 137 3911
spec 3899 5 3912
spec 3891 1 3913
mp 426 3914 888
mp 429 3915 888
mp 447 3916 888
mp 453 3878 3917
intro 3918
intro 3919
intro 3920
intro 3921
intro 3922
gen 3923
gen 3924
gen 3925
gen 3926
gen 3927
gen 3928
gen 3929
gen 3930
gen 3931
gen 3932
mp 470 3780 3933
intro 3934
imp 2955 2945
= 236 191
imp 3937 89
all 3938
spec 196 251 888
+ 1 251
= 3941 0
= 1 236
refl 251
law 3944
subst 3943 251 0 888 3945
= 2 0
= 1 251
refl 137
law 3949
subst 3948 137 0 888 3950
add0 0
law 3952
subst 3947 0 137 3951 3953
subst 3942 0 251 3946 3954
mp 405 888 3955
intro 3956
mp 2955 3940 3957
= 452 828
* 452 191
* 828 191
= 3960 3961
* 3887 191
* 916 191
= 3963 3964
= 3887 916
imp 3965 3966
* 449 191
= 3968 219
= 449 5
imp 3969 3970
all 3971
spec 227 452 888
spec 3972 828 3973
spec 3967 1 3974
* 3887 1
* 916 1
= 3976 3977
* 3887 241
= 3979 1
* 236 137
+ 3981 407
+ 411 279
+ 3982 3983
* 828 236
* 241 251
+ 3986 3981
+ 3987 325
= 3988 1
+ 402 323
+ 320 352
+ 3990 3991
* 241 137
+ 3186 3993
+ 319 1905
+ 3994 3995
* 916 241
= 3996 3997
* 0 251
+ 3999 3993
* 0 17
+ 319 4001
+ 4000 4002
= 4003 1
* 17 236
* 122 236
+ 4005 4006
= 1 3997
= 3997 1
* 2443 236
* 2373 1
+ 607 353
= 4011 4012
* 452 1
+ 353 59
= 4014 4015
all 4016
spec 80 17 888
spec 4017 122 4018
spec 4013 236 4019
* 1 241
= 3997 4021
refl 3985
law 4023
subst 4022 828 2443 2456 4024
subst 4009 4010 4007 4020 4025
subst 4008 3985 4007 4026 4024
+ 4006 4005
* 137 241
+ 4029 1
+ 1 4029
= 4030 4031
spec 15 4006 888
spec 4032 4005 4033
+ 320 3765
+ 4006 4035
+ 4029 4002
= 4037 4030
= 4002 1
+ 4005 0
add0 4005
law 4041
+ 4005 3765
* 122 241
+ 4044 4001
+ 4044 1
= 4045 4046
spec 49 5 888
refl 4043
law 4049
subst 4047 3765 0 4048 4050
+ 1 4001
= 4002 4052
= 280 4021
spec 66 236 888
spec 4054 17 4055
refl 4035
law 4057
subst 4053 320 4005 4056 4058
subst 4039 4043 4040 4051 4059
subst 4039 4040 4005 4042 4060
refl 4036
law 4062
subst 4038 4035 4005 4061 4063
+ 1 4002
= 4003 4065
* 0 137
+ 4067 323
= 4000 1
+ 0 4006
spec 3 4006 888
+ 0 323
+ 0 3993
= 4073 2
spec 4054 122 4055
refl 4072
law 4076
subst 4074 323 4006 4075 4077
+ 1 3993
= 4000 4079
spec 49 137 888
refl 4068
law 4082
subst 4080 4067 0 4081 4083
subst 4069 4072 4070 4078 4084
subst 4069 4070 4006 4071 4085
+ 4068 4035
refl 4087
law 4088
subst 4066 4068 4006 4086 4089
subst 4004 4036 4028 4064 4090
subst 4004 4028 4007 4034 4091
subst 4004 4007 3985 4027 4092
subst 3998 0 251 3946 4093
subst 3989 3992 3985 4094 888
+ 3986 1877
+ 1907 324
+ 4096 4097
= 3979 4098
* 5 236
* 137 236
+ 4100 4101
* 0 122
+ 3981 4103
+ 4001 279
+ 4104 4105
+ 3986 4067
+ 4103 324
+ 4107 4108
= 1 4109
= 4109 1
+ 4101 4100
* 251 241
+ 4113 1
+ 1 4113
= 4114 4115
spec 15 4101 888
spec 4116 4100 4117
+ 4101 4105
+ 4113 4108
= 4120 4114
= 4108 1
+ 0 4100
spec 3 4100 888
+ 0 279
+ 0 324
= 4126 2
spec 4054 5 4055
refl 4125
law 4129
subst 4127 279 4100 4128 4130
= 4108 2653
spec 49 17 888
refl 4105
law 4134
subst 4132 4001 0 4133 4135
subst 4122 4125 4123 4131 4136
subst 4122 4123 4100 4124 4137
refl 4119
law 4139
subst 4121 4105 4100 4138 4140
+ 1 4108
= 4109 4142
= 4107 1
+ 4101 0
add0 4101
law 4146
+ 4101 4103
+ 4113 4067
= 4149 4114
spec 49 122 888
refl 4148
law 4152
subst 4150 4103 0 4151 4153
+ 1 4067
= 4107 4155
spec 4054 137 4055
refl 4104
law 4158
subst 4156 3981 4101 4157 4159
subst 4144 4148 4145 4154 4160
subst 4144 4145 4101 4147 4161
refl 4106
law 4163
subst 4143 4104 4101 4162 4164
subst 4111 4119 4112 4141 4165
subst 4111 4112 4102 4118 4166
subst 4110 4106 4102 4167 4164
+ 5 137
* 4169 236
+ 17 251
* 4171 1
+ 70 357
= 4172 4173
* 156 1
+ 607 59
= 4175 4176
all 4177
spec 80 5 888
spec 4178 137 4179
spec 4174 236 4180
= 3979 4021
= 451 3941
spec 15 137 888
spec 4183 5 4184
* 452 236
refl 4186
law 4187
subst 4182 452 4169 4185 4188
subst 3980 4170 4102 4181 4189
subst 3980 4102 4106 4168 4190
subst 4099 0 251 3946 4191
subst 3980 3984 3985 4095 4192
subst 3978 236 191 888 4193
mp 3962 3975 4194
mp 3959 888 4195
intro 4196
gen 4197
mp 3939 3958 4198
intro 4199
dne 4200
intro 4201
mp 2955 888 888
mp 2945 4202 4203
mp 415 888 4204
intro 4205
= 251 191
imp 4207 89
all 4208
spec 196 137 888
= 2580 0
+ 1 0
= 4212 0
subst 4213 0 251 3946 3953
subst 4211 0 137 3951 4214
mp 405 888 4215
intro 4216
mp 2946 4210 4217
* 3887 236
= 4219 1
* 828 251
* 236 251
+ 4222 3993
+ 4223 321
= 4224 1
+ 3186 3981
+ 323 1905
+ 4226 4227
* 916 236
= 4228 4229
= 1 241
refl 236
law 4232
subst 4231 236 0 888 4233
+ 3999 3981
+ 323 4001
+ 4235 4236
= 4237 1
* 122 251
+ 3196 4239
= 1 4229
= 4229 1
* 2443 251
spec 4013 251 4019
* 1 236
= 4229 4245
refl 4221
law 4247
subst 4246 828 2443 2456 4248
subst 4242 4243 4240 4244 4249
subst 4241 4221 4240 4250 4248
+ 4239 3196
+ 4101 1
+ 1 4101
= 4253 4254
spec 15 4239 888
spec 4255 3196 4256
+ 411 3765
+ 4239 4258
+ 4101 4236
= 4260 4253
= 4236 1
+ 3196 0
add0 3196
law 4264
+ 3196 3765
+ 4006 4001
+ 4006 1
= 4267 4268
refl 4266
law 4270
subst 4269 3765 0 4048 4271
= 4236 4052
= 276 4245
spec 66 251 888
spec 4274 17 4275
refl 4258
law 4277
subst 4273 411 3196 4276 4278
subst 4262 4266 4263 4272 4279
subst 4262 4263 3196 4265 4280
refl 4259
law 4282
subst 4261 4258 3196 4281 4283
+ 1 4236
= 4237 4285
+ 4067 407
= 4235 1
+ 0 4239
spec 3 4239 888
+ 0 407
+ 0 3981
= 4292 2
spec 4274 122 4275
refl 4291
law 4295
subst 4293 407 4239 4294 4296
+ 1 3981
= 4235 4298
refl 4287
law 4300
subst 4299 4067 0 4081 4301
subst 4288 4291 4289 4297 4302
subst 4288 4289 4239 4290 4303
+ 4287 4258
refl 4305
law 4306
subst 4286 4287 4239 4304 4307
subst 4238 4259 4252 4284 4308
subst 4238 4252 4240 4257 4309
subst 4238 4240 4221 4251 4310
subst 4230 0 236 4234 4311
= 1 3988
refl 3984
law 4314
subst 4313 3984 3992 888 4315
subst 4225 3984 4221 4312 4316
+ 4222 1877
+ 1907 320
+ 4318 4319
= 4219 4320
* 5 251
+ 4322 3193
+ 402 4103
+ 4001 352
+ 4324 4325
+ 4222 4067
+ 4103 320
+ 4327 4328
= 1 4329
= 4329 1
+ 3193 4322
* 251 236
+ 4333 1
+ 1 4333
= 4334 4335
spec 15 3193 888
spec 4336 4322 4337
+ 3193 4325
+ 4333 4328
= 4340 4334
= 4328 1
+ 0 4322
spec 3 4322 888
+ 0 352
+ 0 320
= 4346 2
spec 4274 5 4275
refl 4345
law 4349
subst 4347 352 4322 4348 4350
+ 1 320
= 4328 4352
refl 4325
law 4354
subst 4353 4001 0 4133 4355
subst 4342 4345 4343 4351 4356
subst 4342 4343 4322 4344 4357
refl 4339
law 4359
subst 4341 4325 4322 4358 4360
+ 1 4328
= 4329 4362
= 4327 1
+ 3193 0
add0 3193
law 4366
+ 3193 4103
+ 4333 4067
= 4369 4334
refl 4368
law 4371
subst 4370 4103 0 4151 4372
= 4327 4155
spec 4274 137 4275
refl 4324
law 4376
subst 4374 402 3193 4375 4377
subst 4364 4368 4365 4373 4378
subst 4364 4365 3193 4367 4379
refl 4326
law 4381
subst 4363 4324 3193 4380 4382
subst 4331 4339 4332 4361 4383
subst 4331 4332 4323 4338 4384
subst 4330 4326 4323 4385 4382
* 4169 251
spec 4174 251 4180
= 4219 4245
* 452 251
refl 4390
law 4391
subst 4389 452 4169 4185 4392
subst 4220 4387 4323 4388 4393
subst 4220 4323 4326 4386 4394
subst 4321 0 236 4234 4395
subst 4220 3992 4221 4317 4396
subst 3978 251 191 888 4397
mp 3962 3975 4398
mp 3959 888 4399
intro 4400
gen 4401
mp 4209 4218 4402
intro 4403
dne 4404
mp 415 888 4405
intro 4406
mp 2955 4206 4407
intro 4408
dne 4409
intro 4410
= 276 0
= 236 0
imp 4413 89
imp 4414 189
imp 4412 4415
spec 400 251 888
spec 4416 137 4417
mp 403 4418 888
mp 3936 4411 4419
intro 4420
intro 4421
intro 4422
gen 4423
gen 4424
gen 4425
gen 4426
gen 4427
gen 4428
mp 424 3935 4429
intro 4430
= 0 59
spec 2970 59 2971
= 379 145
imp 4434 89
all 4435
imp 4436 89
imp 387 4437
imp 632 4438
spec 394 5 888
spec 4439 1 4440
= 0 5
imp 4442 89
= 2 17
imp 4444 89
all 4445
imp 4446 89
spec 3318 5 3319
spec 112 5 888
mp 4447 4448 4449
subst 189 0 5 888 3332
mp 396 888 4451
intro 4452
mp 4443 4450 4453
mp 383 4441 4454
mp 387 4455 3640
mp 391 4433 4456
= 1 69
refl 59
law 4459
subst 4458 59 0 888 4460
mp 4432 4457 4461
intro 4462
dne 4463
mp 189 888 4464
intro 4465
dne 3461
mp 189 888 4467
intro 4468
mp 397 4466 4469
intro 4470
dne 4471
intro 4472
intro 4473
gen 4474
gen 4475
mp 401 4431 4476
intro 4477
* 51 51
+ 4479 1
= 4480 69
imp 4481 89
all 4482
imp 4483 89
= 379 4479
imp 4485 89
all 4486
imp 4487 89
= 4480 5
imp 4489 89
all 4490
imp 4491 89
imp 4492 387
imp 4488 4493
imp 118 387
imp 383 4495
all 4496
spec 135 51 888
spec 4497 4479 4498
spec 4494 59 4499
= 51 4479
= 51 1
imp 4502 387
spec 120 51 888
spec 4503 4479 4504
= 1 4479
spec 56 51 888
refl 4479
law 4508
subst 4506 4479 51 4507 4509
mp 4501 4505 4510
mp 4488 4500 4511
= 4480 145
imp 4513 89
all 4514
imp 4515 89
imp 387 4516
imp 632 4517
* 51 17
+ 4519 1
= 4520 356
imp 4521 89
all 4522
imp 4523 89
imp 118 4524
imp 2818 4525
all 4526
= 4520 145
imp 4528 89
all 4529
imp 4530 89
imp 118 4531
imp 632 4532
all 4533
all 4534
spec 154 51 888
spec 4535 5 4536
spec 4527 51 4537
spec 4518 1 4538
mp 383 4539 888
mp 387 4540 888
mp 4484 4512 4541
intro 4542
intro 4543
gen 4544
gen 4545
mp 395 4478 4546
intro 4547
+ 354 0
+ 358 0
= 4549 4550
imp 4551 89
imp 99 4552
imp 4553 89
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 369 4561
imp 4562 89
imp 351 4563
imp 4563 351
imp 4565 89
imp 4564 4566
+ 238 324
+ 4568 251
+ 319 234
+ 4570 236
= 4569 4571
+ 248 280
+ 4573 137
+ 275 245
+ 4575 0
= 4574 4576
imp 4577 89
imp 4572 4578
imp 4579 89
imp 4580 89
imp 99 4581
imp 4582 89
imp 4583 89
imp 230 4584
imp 4585 89
imp 4586 89
all 4587
imp 4588 89
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
all 4593
imp 4594 89
imp 4595 89
all 4596
imp 4597 89
+ 279 357
+ 4599 122
+ 352 276
+ 4601 137
= 4600 4602
imp 4603 89
imp 99 4604
imp 4605 89
imp 4606 89
all 4607
imp 4608 89
imp 4609 89
all 4610
imp 4611 89
+ 4599 17
+ 4601 0
= 4613 4614
imp 4615 89
imp 99 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4624 89
imp 4612 4625
imp 4626 89
imp 4598 4627
imp 4627 4598
imp 4629 89
imp 4628 4630
imp 4631 89
* 785 122
+ 4633 239
+ 4634 236
+ 232 3883
+ 4636 233
= 4635 4637
+ 3797 249
+ 4639 137
+ 244 3784
+ 4641 251
= 4640 4642
imp 4643 89
imp 4638 4644
imp 4645 89
imp 4646 89
imp 99 4647
imp 4648 89
imp 4649 89
imp 230 4650
imp 4651 89
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
+ 4575 236
= 4574 4665
imp 4666 89
imp 99 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
+ 4573 17
+ 4575 122
= 4676 4677
imp 4678 89
imp 99 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4675 4688
imp 4689 89
imp 4664 4690
imp 4690 4664
imp 4692 89
imp 4691 4693
imp 4694 89
all 4695
all 4696
* 784 122
+ 4698 3883
+ 4699 236
+ 4633 3813
+ 4701 241
= 4700 4702
+ 3800 137
+ 3798 251
= 4704 4705
imp 4706 89
imp 4703 4707
imp 4708 89
imp 4709 89
imp 99 4710
imp 4711 89
imp 4712 89
imp 230 4713
imp 4714 89
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 89
all 4725
imp 4726 89
imp 99 254
imp 4728 89
imp 4729 89
all 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
+ 246 17
+ 250 122
= 4736 4737
imp 4738 89
imp 99 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4735 4748
imp 4749 89
imp 4727 4750
imp 4750 4727
imp 4752 89
imp 4751 4753
imp 4754 89
all 4755
all 4756
all 4757
+ 3837 234
+ 4759 236
+ 238 1765
+ 4761 241
= 4760 4762
+ 1738 245
+ 4764 137
+ 248 3815
+ 4766 251
= 4765 4767
imp 4768 89
imp 4763 4769
imp 4770 89
imp 4771 89
imp 99 4772
imp 4773 89
imp 4774 89
imp 230 4775
imp 4776 89
imp 4777 89
all 4778
imp 4779 89
imp 4780 89
all 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
+ 3797 276
+ 4790 137
+ 279 3784
+ 4792 251
= 4791 4793
imp 4794 89
imp 99 4795
imp 4796 89
imp 4797 89
all 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
+ 4790 17
+ 4792 122
= 4804 4805
imp 4806 89
imp 99 4807
imp 4808 89
imp 4809 89
all 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
imp 4803 4816
imp 4817 89
imp 4789 4818
imp 4818 4789
imp 4820 89
imp 4819 4821
imp 4822 89
all 4823
all 4824
all 4825
all 4826
spec 317 122 888
spec 4827 17 4828
spec 4758 5 4829
spec 4697 1 4830
spec 313 0 4831
spec 4632 0 4832
mp 4564 888 888
intro 4834
intro 4835
mp 4567 4833 4836
intro 4837
dne 4838
mp 351 4839 888
mp 369 888 888
intro 4841
intro 4842
mp 4562 4840 4843
intro 4844
dne 4845
intro 4846
mp 370 888 4847
mp 4565 888 888
intro 4849
intro 4850
mp 4567 4833 4851
intro 4852
dne 4853
* 137 0
+ 4855 607
+ 4856 0
* 122 0
+ 4858 353
+ 4859 0
= 4857 4860
imp 4861 89
imp 49 4862
imp 4863 89
imp 4864 89
all 4865
imp 4866 89
spec 4558 0 888
* 0 0
= 4869 0
+ 4858 3650
+ 4871 0
+ 3650 4858
+ 4873 0
= 4872 4874
imp 4875 89
imp 4870 4876
imp 4877 89
spec 4865 0 888
mul0 0
law 4880
mp 4870 888 4881
+ 4855 4858
+ 4883 0
= 4884 1
+ 4858 4855
+ 4886 0
= 1 4887
= 4887 1
+ 0 0
= 4887 4212
= 4886 1
+ 0 4858
+ 0 4855
= 4894 2
mul0 122
law 4896
refl 4893
law 4898
subst 4895 4858 0 4897 4899
+ 1 4855
= 4886 4901
refl 4873
law 4903
subst 4902 3650 0 3652 4904
subst 4892 4893 4890 4900 4905
subst 4892 4890 0 3953 4906
refl 4874
law 4908
subst 4891 4873 0 4907 4909
subst 4889 4890 0 3953 4910
subst 4888 4874 0 4911 4909
= 4884 4212
= 4883 1
+ 0 3650
= 4893 2
refl 4915
law 4917
subst 4916 3650 0 3652 4918
+ 1 4858
= 4883 4920
refl 4871
law 4922
subst 4921 4858 0 4897 4923
subst 4914 4915 4890 4919 4924
subst 4914 4890 0 3953 4925
refl 4872
law 4927
subst 4913 4871 0 4926 4928
subst 4885 4890 0 3953 4929
subst 4885 0 4874 4912 4930
mp 4875 4882 4931
intro 4932
mp 4878 4879 4933
intro 4934
mp 4867 4868 4935
intro 4936
mp 4560 4841 4937
intro 4938
mp 4563 4854 4939
intro 4940
mp 371 4848 4941
intro 4942
gen 4943
gen 4944
gen 4945
gen 4946
mp 378 4548 4947
intro 4948
+ 4573 251
= 4950 4665
imp 4951 89
imp 99 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
+ 4573 122
+ 4575 137
= 4961 4962
imp 4963 89
imp 99 4964
imp 4965 89
imp 4966 89
all 4967
imp 4968 89
imp 4969 89
all 4970
imp 4971 89
imp 4972 89
imp 4960 4973
imp 4974 89
+ 246 236
+ 250 241
= 4976 4977
imp 4978 89
imp 99 4979
imp 4980 89
imp 4981 89
all 4982
imp 4983 89
imp 4984 89
all 4985
imp 4986 89
imp 4735 89
imp 4987 4988
imp 4989 89
+ 4639 241
+ 4641 233
= 4991 4992
imp 4993 89
imp 99 4994
imp 4995 89
imp 4996 89
all 4997
imp 4998 89
imp 4999 89
all 5000
imp 5001 89
+ 4639 251
+ 4641 236
= 5003 5004
imp 5005 89
imp 99 5006
imp 5007 89
imp 5008 89
all 5009
imp 5010 89
imp 5011 89
all 5012
imp 5013 89
imp 5014 89
imp 5002 5015
imp 5016 89
+ 3800 233
+ 3798 231
= 5018 5019
imp 5020 89
imp 99 5021
imp 5022 89
imp 5023 89
all 5024
imp 5025 89
imp 5026 89
all 5027
imp 5028 89
+ 3800 236
+ 3798 241
= 5030 5031
imp 5032 89
imp 99 5033
imp 5034 89
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
all 5039
imp 5040 89
imp 5041 89
imp 5029 5042
imp 5043 89
= 353 0
+ 3787 241
+ 3785 233
= 5046 5047
imp 5048 89
imp 5045 5049
imp 5050 89
imp 5051 89
all 5052
imp 5053 89
spec 5027 122 888
imp 243 89
imp 230 5056
imp 5057 89
spec 5052 17 888
mp 230 888 888
mp 243 5060 888
intro 5061
mp 5058 5059 5062
intro 5063
mp 5054 5055 5064
intro 5065
mp 5029 888 5066
+ 3884 251
+ 3880 236
= 5068 5069
imp 5070 89
imp 2047 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
spec 5039 5 888
spec 5074 1 888
mp 99 888 888
mp 253 5079 888
intro 5080
mp 4729 5078 5081
intro 5082
mp 5076 5077 5083
intro 5084
mp 5041 5067 5085
intro 5086
intro 5087
mp 253 888 888
intro 5089
intro 5090
mp 255 888 5091
intro 5092
dne 5093
mp 253 5088 5094
intro 5095
mp 243 888 888
intro 5097
intro 5098
mp 255 888 5099
intro 5100
dne 5101
mp 243 5096 5102
intro 5103
mp 256 888 888
intro 5105
intro 5106
mp 258 888 5107
intro 5108
dne 5109
mp 256 5104 5110
intro 5111
intro 5079
intro 5113
mp 258 888 5114
intro 5115
dne 5116
mp 99 5112 5117
intro 5118
mp 259 888 888
intro 5120
intro 5121
mp 261 888 5122
intro 5123
dne 5124
mp 259 5119 5125
intro 5126
intro 5060
intro 5128
mp 261 888 5129
intro 5130
dne 5131
mp 230 5127 5132
intro 5133
mp 262 5134 888
mp 5044 888 5135
intro 5136
gen 5137
mp 264 888 5138
intro 5139
dne 5140
mp 5017 888 5141
intro 5142
gen 5143
mp 267 888 5144
intro 5145
dne 5146
mp 4990 888 5147
intro 5148
gen 5149
mp 270 888 5150
intro 5151
dne 5152
mp 4975 888 5153
intro 5154
gen 5155
mp 273 888 5156
intro 5157
dne 5158
intro 5159
mp 308 888 5160
+ 4634 241
= 5162 4637
imp 5163 5006
imp 5164 89
imp 5165 89
imp 99 5166
imp 5167 89
imp 5168 89
imp 230 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
+ 4699 233
+ 4701 231
= 5184 5185
imp 5186 5033
imp 5187 89
imp 5188 89
imp 99 5189
imp 5190 89
imp 5191 89
imp 230 5192
imp 5193 89
imp 5194 89
all 5195
imp 5196 89
imp 5197 89
all 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
+ 3837 3813
+ 5207 231
+ 4698 1765
+ 5209 785
= 5208 5210
+ 3819 241
+ 3816 233
= 5212 5213
imp 5214 89
imp 5211 5215
imp 5216 89
imp 5217 89
imp 99 5218
imp 5219 89
imp 5220 89
imp 230 5221
imp 5222 89
imp 5223 89
all 5224
imp 5225 89
imp 5226 89
all 5227
imp 5228 89
imp 5229 89
all 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
+ 3834 785
+ 3838 784
= 5236 5237
+ 3839 233
+ 3835 231
= 5239 5240
imp 5241 89
imp 5238 5242
imp 5243 89
imp 5244 89
imp 99 5245
imp 5246 89
imp 5247 89
imp 230 5248
imp 5249 89
imp 5250 89
all 5251
imp 5252 89
imp 5253 89
all 5254
imp 5255 89
imp 5256 89
all 5257
imp 5258 89
imp 5259 89
all 5260
imp 5261 89
= 320 0
+ 1497 3813
+ 5264 231
+ 805 1765
+ 5266 785
= 5265 5267
imp 5268 5215
imp 5269 89
imp 5270 89
imp 99 5271
imp 5272 89
imp 5273 89
imp 5263 5274
imp 5275 89
imp 5276 89
all 5277
imp 5278 89
imp 5279 89
all 5280
imp 5281 89
imp 5282 89
all 5283
imp 5284 89
spec 5260 122 888
+ 815 233
+ 820 231
= 5287 5288
imp 5289 5033
imp 5290 89
imp 5291 89
imp 99 5292
imp 5293 89
imp 5294 89
imp 403 5295
imp 5296 89
imp 5297 89
all 5298
imp 5299 89
imp 5300 89
all 5301
imp 5302 89
spec 5283 17 888
+ 814 232
+ 5305 241
+ 444 4633
+ 5307 233
= 5306 5308
imp 5309 5071
imp 5310 89
imp 5311 89
imp 2047 5312
imp 5313 89
imp 5314 89
imp 945 5315
imp 5316 89
imp 5317 89
all 5318
imp 5319 89
spec 5301 5 888
spec 5318 1 888
mp 253 5097 888
intro 5323
mp 256 5079 5324
intro 5325
mp 259 5060 5326
intro 5327
mp 262 5322 5328
intro 5329
mp 5320 5321 5330
intro 5331
mp 5303 5304 5332
intro 5333
mp 5285 5286 5334
intro 5335
intro 5336
mp 4728 888 5091
intro 5338
dne 5339
mp 253 5337 5340
intro 5341
mp 4728 888 5114
intro 5343
dne 5344
mp 99 5342 5345
intro 5346
mp 4729 5347 888
mp 5262 888 5348
intro 5349
gen 5350
mp 4731 888 5351
intro 5352
dne 5353
mp 5235 888 5354
intro 5355
gen 5356
mp 4734 888 5357
intro 5358
dne 5359
intro 5360
mp 283 888 888
intro 5362
intro 5363
mp 285 888 5364
intro 5365
dne 5366
mp 283 5361 5367
intro 5368
mp 285 888 5114
intro 5370
dne 5371
mp 99 5369 5372
intro 5373
mp 286 5374 888
mp 5206 888 5375
intro 5376
gen 5377
mp 288 888 5378
intro 5379
dne 5380
mp 5183 888 5381
intro 5382
gen 5383
mp 291 888 5384
intro 5385
dne 5386
intro 5387
mp 304 888 888
intro 5389
intro 5390
mp 306 888 5391
intro 5392
dne 5393
mp 304 5388 5394
intro 5395
mp 292 888 888
intro 5397
intro 5398
mp 306 888 5399
intro 5400
dne 5401
mp 292 5396 5402
intro 5403
mp 307 5404 888
intro 5405
mp 309 5161 5406
intro 5407
gen 5408
gen 5409
gen 5410
gen 5411
gen 5412
gen 5413
mp 318 4949 5414
intro 5415
imp 127 89
= 219 218
= 25 122
imp 5419 89
all 5420
imp 5421 89
= 123 137
imp 5423 89
all 5424
imp 5425 89
= 218 3167
= 17 122
imp 5427 5428
imp 5426 5429
= 3167 219
= 122 5
imp 5431 5432
imp 3697 5433
all 5434
spec 224 5 888
spec 5435 17 5436
spec 5430 1 5437
imp 3622 89
= 8 137
imp 5440 89
all 5441
imp 5442 89
imp 5439 5443
spec 204 17 888
spec 5444 5 5445
mp 5417 5446 888
mp 5422 5438 5447
* 122 6
= 1 5449
refl 218
law 5451
subst 5450 218 219 888 5452
mp 5418 5448 5453
subst 1997 5 17 5454 2013
mp 37 888 5455
intro 5456
= 3167 218
= 122 17
imp 5458 5459
imp 142 5460
* 137 191
= 5462 219
= 137 5
imp 5463 5464
imp 2398 5465
all 5466
spec 224 17 888
spec 5467 5 5468
spec 5461 1 5469
mp 127 5470 888
mp 220 5471 888
mp 37 888 5472
intro 5473
mp 5417 5457 5474
intro 5475
dne 5476
intro 5477
gen 5478
gen 5479
gen 5480
mp 228 5416 5481
intro 5482
* 1 6
= 5484 0
= 137 138
+ 137 0
= 1 5487
+ 122 0
refl 5489
law 5490
subst 5488 5489 122 2290 5491
subst 5486 0 1 2002 5492
subst 2286 123 17 888 5493
intro 5494
+ 64 1
= 5496 0
+ 1950 1
= 5498 0
imp 5499 189
spec 216 64 888
spec 5500 1 5501
+ 1950 5
= 5503 1
* 5 166
= 1 5505
mulS 1 5
law 5507
refl 5484
law 5509
subst 5506 5484 5496 5508 5510
subst 5504 5484 0 888 5511
mp 5497 5502 5512
mp 189 5495 5513
intro 5514
+ 5449 5484
+ 5449 0
= 5516 5517
+ 1 5505
= 5519 4212
= 5505 0
imp 5520 5521
s 122
* 17 5523
+ 1 5524
= 5525 13
= 5524 5
imp 5526 5527
all 5528
spec 46 5484 888
spec 5529 0 5530
spec 5522 5449 5531
* 137 166
+ 5533 5505
= 5534 1
* 123 6
* 452 166
= 5537 1
* 17 6
* 122 166
= 5540 1
+ 5533 0
= 1 5542
add0 5449
law 5544
refl 5517
law 5546
subst 5543 5517 5449 5545 5547
= 1 5533
refl 5449
law 5550
subst 5549 5449 5539 888 5551
subst 5541 5449 5517 5548 5552
* 1 166
= 5537 5554
refl 5536
law 5556
subst 5555 123 17 888 5557
subst 5538 5539 5517 5553 5558
+ 1875 122
+ 64 5560
+ 1 5561
= 1 5537
+ 1 122
+ 51 5
* 5564 5565
+ 51 17
* 4169 5567
= 5568 1
+ 1 64
+ 5570 5560
+ 5 1950
+ 5572 1
+ 5 5498
= 5573 5574
spec 23 1 888
spec 22 64 5576
spec 5575 5560 5577
* 1 5565
* 122 5565
+ 5579 5580
* 5 5567
* 137 5567
+ 5582 5583
= 5584 1
+ 5570 5580
+ 5572 5583
= 5587 5573
= 5583 1
+ 122 1875
spec 2454 1875 2455
+ 2985 145
+ 2938 143
= 5593 1
+ 122 145
+ 137 143
= 5596 138
refl 5595
law 5598
subst 5597 145 1875 1880 5599
+ 1 143
= 5593 5601
refl 5592
law 5603
subst 5602 2985 122 2987 5604
subst 5594 5595 5590 5600 5605
* 137 379
+ 2938 353
= 5607 5608
* 251 8
+ 352 357
= 5610 5611
all 5612
spec 74 122 888
spec 5613 51 5614
spec 5609 5 5615
subst 5589 5592 5590 5606 5616
subst 5589 5590 5560 5591 5617
refl 5586
law 5619
subst 5588 5580 5560 5618 5620
+ 1 5583
= 5584 5622
= 5582 1
+ 52 64
+ 3701 1950
+ 1 1950
= 5626 5627
spec 53 1 888
refl 5625
law 5630
subst 5628 52 1 5629 5631
* 5 379
+ 3701 59
= 5633 5634
spec 74 1 888
spec 73 51 5636
spec 5635 5 5637
subst 5624 5625 5570 5632 5638
refl 5581
law 5640
subst 5623 5579 5570 5639 5641
subst 5585 5586 5571 5621 5642
* 4169 1
+ 59 353
= 5644 5645
spec 80 1 888
spec 79 122 5647
spec 5646 5565 5648
subst 5569 5581 5571 5643 5649
subst 5569 5571 5562 5578 5650
* 5564 6
* 4169 166
= 5653 5644
= 166 1
+ 5 51
= 25 42
spec 15 5 888
spec 5657 51 5658
+ 17 51
= 1 5660
= 5660 1
s 2005
s 2003
= 5664 191
refl 5663
law 5666
subst 5665 2005 5 2007 5667
addS 5 0
law 5669
subst 5662 5663 6 5668 5670
refl 5656
law 5672
subst 5661 5656 6 5671 5673
subst 5655 5656 5565 5659 5674
refl 5652
law 5676
subst 5654 6 5565 5675 5677
spec 2454 1 2455
subst 5555 123 5564 5679 5557
subst 5538 5652 5566 5678 5680
subst 5538 5566 5562 5651 5681
subst 5563 5536 5562 5682 5557
+ 5560 5570
+ 3183 137
+ 5685 5572
= 5686 1
+ 64 122
+ 1 5688
+ 1875 5689
+ 1950 137
+ 5 5691
+ 3183 5692
= 5693 1
+ 1875 5688
+ 1 5695
+ 3183 5691
+ 5 5697
= 5698 8
+ 3183 5498
+ 3183 1
+ 1950 5701
= 5700 5702
+ 4239 8
+ 4239 1
+ 5 5705
= 5704 5706
all 5707
spec 34 1875 888
spec 5708 64 5709
spec 5703 122 5710
refl 5696
law 5712
subst 5699 5695 5561 5711 5713
+ 3183 8
+ 5 5701
= 5715 5716
spec 5708 1 5709
spec 5717 5688 5718
subst 5694 5696 5562 5714 5719
+ 122 5570
+ 1875 5721
+ 137 5572
+ 3183 5723
= 5724 5701
= 5723 1
+ 122 64
+ 1 5727
+ 137 1950
+ 5 5729
= 5730 8
spec 2454 64 2455
refl 5728
law 5733
subst 5731 5727 5688 5732 5734
+ 137 8
+ 5 138
= 5736 5737
+ 251 8
+ 5 451
= 5739 5740
all 5741
spec 34 122 888
spec 5742 1 5743
spec 5738 64 5744
subst 5726 5728 5689 5735 5745
refl 5722
law 5747
subst 5725 5721 5689 5746 5748
+ 5685 1
+ 3183 138
= 5750 5751
+ 4239 5
+ 5753 1
= 5754 5704
all 5755
spec 23 1875 888
spec 5756 122 5757
spec 5752 5570 5758
subst 5687 5722 5690 5749 5759
subst 5687 5690 5562 5720 5760
+ 5560 5484
+ 5685 5505
= 5763 5750
= 5505 1
= 5505 59
subst 5766 6 5565 5675 5510
subst 5765 5579 5570 5639 5767
refl 5762
law 5769
subst 5764 5484 5570 5768 5770
= 5534 5519
= 5533 1
= 5533 353
subst 5774 6 5565 5675 5551
subst 5773 5580 5560 5618 5775
refl 5516
law 5777
subst 5772 5449 5560 5776 5778
subst 5535 5762 5684 5771 5779
subst 5535 5684 5562 5761 5780
subst 5535 5562 5536 5683 5781
subst 5535 5536 5517 5559 5782
mp 5518 5532 5783
mp 5485 5515 5784
mp 5459 888 5785
intro 5786
gen 5787
mp 126 888 5788
intro 5789
dne 5790
intro 5791
intro 5792
gen 5793
gen 5794
gen 5795
mp 225 5483 5796
intro 5797
+ 5 191
= 5799 0
= 191 0
imp 5800 5801
imp 215 5802
all 5803
= 0 0
imp 4213 5805
ind 215
intro 3332
mp 5806 5807 5808
= 9 0
nz 8
law 5811
s 18
= 5813 1
+ 17 6
= 1 5815
addS 5 1
law 5817
refl 5799
law 5819
subst 5816 5799 9 5818 5820
subst 5814 5799 0 888 5821
mp 5810 5812 5822
intro 5823
dne 5824
intro 5825
intro 5826
gen 5827
mp 5804 5809 5828
gen 5829
mp 217 5798 5830
intro 5831
= 167 17
imp 5833 89
all 5834
imp 5835 89
spec 179 5 888
+ 5523 1
= 5838 17
imp 5839 89
all 5840
imp 5841 89
= 5838 5
imp 5843 89
all 5844
imp 5845 89
imp 118 5846
imp 5842 5847
s 137
+ 5849 1
= 5850 17
imp 5851 89
all 5852
imp 5853 89
= 5850 5
imp 5855 89
all 5856
imp 5857 89
imp 118 5858
imp 5854 5859
all 5860
spec 135 6 888
spec 5861 1 5862
spec 5848 5 5863
imp 3500 89
imp 5865 5846
imp 131 5866
spec 208 5 888
spec 5867 1 5868
mp 118 5869 888
mp 185 5870 888
mp 184 5864 5871
mp 202 5872 888
mp 5836 5837 5873
intro 5874
dne 5875
intro 5876
intro 5877
gen 5878
gen 5879
mp 213 5832 5880
intro 5881
spec 196 1 888
mp 190 5883 888
= 5850 122
imp 5885 89
all 5886
imp 5887 89
spec 5886 1 888
+ 5849 5
= 5890 1
= 1 724
refl 156
law 5893
subst 5892 156 17 888 5894
subst 2361 17 156 5895 2363
= 5890 138
subst 1997 5 191 888 2013
+ 51 5564
+ 122 191
+ 137 6
= 1 5901
= 5901 1
+ 122 379
+ 137 5565
= 5905 1
+ 51 123
+ 51 452
= 5908 379
refl 5907
law 5910
subst 5909 123 5564 5679 5911
+ 137 379
+ 51 138
= 5913 5914
spec 5742 51 5743
spec 5915 1 5916
subst 5906 5907 5899 5912 5917
= 5901 138
= 6 1
+ 1 51
spec 15 1 888
spec 14 51 5922
= 1 5656
= 5656 1
s 4212
= 5663 191
add0 1
law 5928
refl 5926
law 5930
subst 5927 4212 1 5929 5931
addS 1 0
law 5933
subst 5925 5926 191 5932 5934
refl 5921
law 5936
subst 5924 5921 191 5935 5937
subst 5920 5921 379 5923 5938
refl 5900
law 5940
subst 5919 191 379 5939 5941
subst 5903 5904 5899 5918 5942
subst 5902 5900 5899 5943 5941
+ 51 122
+ 5945 1
+ 51 137
+ 5947 5
= 5948 1
+ 5947 1
= 5950 5914
+ 5565 1
+ 51 8
= 5952 5953
all 5954
spec 23 51 888
spec 5955 122 5956
spec 5951 1 5957
subst 5949 5907 5899 5912 5958
= 5890 13
= 5849 1
+ 122 51
spec 2454 51 2455
+ 137 51
= 1 5964
= 5964 1
s 5489
s 5487
= 5968 191
refl 5967
law 5970
subst 5969 5489 122 2290 5971
addS 122 0
law 5973
subst 5966 5967 5523 5972 5974
refl 5962
law 5976
subst 5965 5962 5523 5975 5977
subst 5961 5962 5945 5963 5978
refl 5838
law 5980
subst 5960 5523 5945 5979 5981
subst 5891 5946 5899 5959 5982
subst 5891 5899 5900 5944 5983
subst 5897 191 5 5898 5984
subst 5891 156 17 5896 5985
mp 5839 5889 5986
intro 5987
mp 5888 888 5988
intro 5989
gen 5990
mp 194 5884 5991
intro 5992
dne 5993
mp 5842 888 5994
intro 5995
= 122 123
= 1 5489
refl 2003
law 5999
subst 5998 2003 17 2323 6000
subst 5997 0 1 2002 6001
subst 2318 25 5 888 6002
mp 37 888 6003
intro 6004
dne 6005
mp 5842 888 6006
intro 6007
mp 190 5996 6008
intro 6009
dne 6010
mp 5842 888 6011
intro 6012
gen 6013
mp 117 888 6014
intro 6015
dne 6016
intro 6017
intro 6018
gen 6019
gen 6020
mp 209 5882 6021
intro 6022
imp 184 89
= 8 166
imp 6025 89
all 6026
imp 6027 89
imp 6024 6028
all 6029
imp 204 6030
all 6031
imp 112 89
imp 6033 665
all 6034
ind 204
mp 112 888 2730
intro 6037
dne 6038
intro 6039
gen 6040
mp 6035 6036 6041
= 25 5523
imp 6043 89
all 6044
imp 6045 89
= 8 5849
imp 6047 89
all 6048
imp 6049 89
spec 173 1 888
spec 172 17 6051
spec 5444 1 888
= 5850 6
imp 6054 89
all 6055
imp 6056 89
imp 3622 6057
spec 173 17 888
spec 6058 1 6059
mp 131 6060 888
subst 5858 191 5 5898 6061
mp 5842 888 6062
intro 6063
mp 2624 6053 6064
mp 2628 6052 6065
subst 6050 191 5 5898 6066
mp 6046 888 6067
intro 6068
gen 6069
mp 194 5884 6070
intro 6071
dne 6072
mp 6028 888 6073
intro 6074
= 8 5523
imp 6076 89
all 6077
imp 6078 89
spec 112 6 888
subst 6079 0 1 2002 6080
mp 6028 888 6081
intro 6082
mp 190 6075 6083
intro 6084
dne 6085
intro 6086
gen 6087
intro 6088
gen 6089
mp 6032 6042 6090
mp 205 6023 6091
intro 6092
imp 5801 89
= 6 191
imp 6095 89
all 6096
imp 6097 89
imp 6094 6098
imp 196 6099
all 6100
imp 5805 89
= 0 191
imp 6103 89
all 6104
imp 6105 89
imp 6102 6106
ind 196
mp 5805 888 3332
intro 6109
dne 6110
intro 6111
mp 6107 6108 6112
= 191 191
spec 6096 1 888
refl 191
law 6116
mp 6114 6115 6117
intro 6118
intro 6119
intro 6120
gen 6121
mp 6101 6113 6122
mp 197 6093 6123
intro 6124
mp 184 5864 888
spec 120 1 888
spec 119 5 6127
subst 1997 5 1 888 2013
mp 1999 6128 6129
mp 202 6126 6130
mp 5836 5837 6131
intro 6132
intro 6133
gen 6134
gen 6135
mp 188 6125 6136
intro 6137
nz 1
law 6139
= 5799 2005
+ 1 6
= 6142 4212
= 6 0
imp 6143 6144
+ 1 166
= 6146 13
= 166 5
imp 6147 6148
all 6149
spec 46 191 888
spec 6150 0 6151
spec 6145 5 6152
= 5815 1
+ 166 5
= 6155 1
subst 6156 5 2005 2010 888
+ 51 13
= 1 6155
+ 5567 5
= 6160 1
+ 51 18
= 6162 379
spec 5657 1 5658
refl 5953
law 6165
subst 6163 8 13 6164 6166
+ 5567 1
+ 51 25
= 6168 6169
spec 5955 5 5956
spec 6170 1 6171
subst 6161 5953 6158 6167 6172
= 6155 13
refl 7
law 6175
subst 6174 6 5565 5675 6176
subst 6156 5952 6158 6173 6177
subst 6159 7 6158 6178 6176
+ 5 379
+ 17 5565
= 6181 1
+ 17 379
= 6183 6169
+ 122 8
+ 5 123
= 6185 6186
all 6187
spec 34 5 888
spec 6188 51 6189
spec 6184 1 6190
subst 6182 5953 6158 6167 6191
= 5815 25
subst 6193 191 379 5939 5820
subst 6154 6180 6158 6192 6194
subst 6154 6158 7 6179 6195
subst 6154 7 2005 6157 6196
mp 6141 6153 6197
mp 5801 6140 6198
mp 89 888 6199
intro 6200
gen 6201
mp 177 888 6202
intro 6203
dne 6204
intro 6205
gen 6206
mp 180 6138 6207
intro 6208
= 5838 166
imp 6210 89
all 6211
imp 6212 89
spec 6211 1 888
+ 5523 5
= 6215 191
= 1 156
refl 25
law 6218
subst 6217 25 5 888 6219
subst 1997 5 25 6220 2013
= 6215 1
+ 51 42
s 25
s 156
= 1 6225
= 6225 1
+ 42 51
+ 5 122
+ 6229 51
= 6230 1
+ 1 5567
= 6180 5953
spec 34 1 888
spec 33 51 6234
spec 6233 17 6235
+ 1 5660
+ 5 5962
= 6238 8
= 123 5564
spec 15 17 888
spec 6240 51 6241
refl 6237
law 6243
subst 6239 5660 5567 6242 6244
+ 6229 1
= 6246 6186
spec 22 17 5576
spec 6247 51 6248
subst 6231 6237 6232 6245 6249
subst 6231 6232 6223 6236 6250
s 42
= 1 6230
+ 42 0
s 6254
+ 6229 0
s 6256
= 6257 191
add0 42
law 6259
refl 6255
law 6261
subst 6258 6254 42 6260 6262
addS 42 0
law 6264
subst 6231 6255 6252 6263 6265
refl 6228
law 6267
subst 6253 6228 6252 6266 6268
= 6225 191
spec 6240 1 6241
refl 6224
law 6272
subst 6270 25 42 6271 6273
subst 6227 6252 6228 6269 6274
subst 6227 6228 6223 6251 6275
subst 6226 6224 6223 6276 6273
+ 5945 5
= 6278 1
+ 51 156
= 6280 379
refl 6169
law 6282
subst 6281 25 42 6271 6283
= 5946 5907
spec 5955 17 5956
spec 6285 1 6286
subst 6279 6169 6223 6284 6287
= 6215 13
= 5523 1
= 1 5962
= 5962 1
= 5967 191
refl 5664
law 6294
subst 6293 2003 17 2323 6295
addS 17 0
law 6297
subst 6292 5664 166 6296 6298
refl 5660
law 6300
subst 6291 5660 166 6299 6301
subst 6290 5660 5567 6242 6302
refl 167
law 6304
subst 6289 166 5567 6303 6305
subst 6222 6168 6223 6288 6306
subst 6222 6223 6224 6277 6307
subst 6216 25 5 6221 6308
mp 168 6214 6309
intro 6310
mp 6213 888 6311
intro 6312
gen 6313
mp 117 888 6314
intro 6315
dne 6316
intro 6317
gen 6318
gen 6319
mp 174 6209 6320
intro 6321
spec 140 1 888
+ 123 5
= 6324 18
= 2380 123
= 452 122
imp 6326 6327
+ 3887 1
= 6329 8
= 3887 5
imp 6330 6331
all 6332
spec 40 123 888
spec 6333 17 6334
spec 6328 5 6335
+ 452 17
= 6337 1
+ 1 6229
+ 724 5
= 1 6340
= 6340 1
+ 17 137
+ 6343 5
= 6344 1
+ 5 5564
spec 6188 1 6189
spec 32 122 6347
+ 17 452
= 6349 25
refl 6186
law 6351
subst 6350 123 5564 5679 6352
+ 6343 1
+ 17 138
= 6354 6355
= 157 6185
all 6357
spec 23 5 888
spec 6358 122 6359
spec 6356 1 6360
subst 6345 6186 6346 6353 6361
subst 6345 6346 6339 6348 6362
= 6340 13
spec 2454 5 2455
refl 157
law 6366
subst 6364 156 6229 6365 6367
subst 6342 6246 6339 6363 6368
subst 6341 157 6339 6369 6367
+ 5564 5
+ 4169 17
= 6372 1
+ 1 156
+ 5 724
= 6375 8
refl 6374
law 6377
subst 6376 156 6229 6365 6378
+ 4169 1
= 6380 5737
spec 22 122 5576
spec 6381 5 6382
subst 6373 6374 6339 6379 6383
= 6337 42
refl 6324
law 6386
subst 6385 123 5564 5679 6387
subst 6338 6371 6339 6384 6388
subst 6338 6339 157 6370 6389
subst 6338 157 18 888 6390
mp 6325 6336 6391
mp 124 6323 6392
intro 6393
mp 142 888 6394
intro 6395
gen 6396
mp 160 888 6397
intro 6398
dne 6399
intro 6400
gen 6401
gen 6402
gen 6403
mp 165 6322 6404
intro 6405
+ 407 1
= 6407 143
imp 6408 89
all 6409
imp 6410 89
+ 3981 1
= 6412 407
imp 6413 89
all 6414
imp 6415 89
+ 1875 353
+ 407 6417
= 6418 143
spec 6414 6417 888
+ 3183 64
+ 3981 6421
= 6422 1907
+ 236 17
= 1 6424
refl 2164
law 6426
subst 6425 2164 137 888 6427
subst 3948 137 2164 6428 3950
* 6424 5
+ 3183 6430
+ 3981 6431
* 6424 1
= 6432 6433
subst 2287 123 17 888 2293
subst 2361 17 123 6435 2363
= 6432 1
+ 1875 4239
+ 3186 6438
+ 64 6439
* 2164 123
* 6424 452
= 1 6442
= 6442 1
+ 5 251
* 6445 5564
+ 17 236
* 6447 4169
= 6448 1
+ 64 1875
+ 3186 4239
+ 6450 6451
+ 1950 3183
+ 6453 4102
= 6454 1
+ 1875 6451
+ 64 6456
+ 3183 4102
+ 1950 6458
= 6459 5498
+ 4100 1
+ 3183 6461
+ 4100 5701
= 6462 6463
spec 5708 3186 5709
spec 6464 4239 6465
refl 6457
law 6467
subst 6460 6456 6439 6466 6468
+ 6453 1
= 6470 5702
+ 3056 5
+ 6472 1
+ 3056 8
= 6473 6474
all 6475
spec 23 64 888
spec 6476 1875 6477
spec 6471 6451 6478
subst 6455 6457 6440 6469 6479
* 5 5564
* 251 5564
+ 6481 6482
* 17 4169
* 236 4169
+ 6484 6485
= 6486 1
+ 6450 6482
+ 6453 6485
= 6489 6470
= 6485 1
+ 357 407
+ 279 3981
= 6493 1
+ 3186 407
+ 4100 3981
= 6496 6461
refl 6495
law 6498
subst 6497 407 4239 4294 6499
= 6493 4298
spec 4274 1 4275
refl 6492
law 6503
subst 6501 357 3186 6502 6504
subst 6494 6495 6451 6500 6505
spec 2679 1 2680
spec 2242 122 6507
subst 6491 6492 6451 6506 6508
refl 6488
law 6510
subst 6490 6482 6451 6509 6511
+ 1 6485
= 6486 6513
= 6484 1
+ 59 1875
+ 69 3183
+ 1 3183
= 6517 6518
= 70 1905
spec 66 5 888
spec 6520 1 6521
refl 6516
law 6523
subst 6519 59 64 6522 6524
* 122 8
+ 145 607
= 6526 6527
all 6528
spec 74 5 888
spec 6529 1 6530
spec 72 122 6531
subst 6515 6516 6450 6525 6532
refl 6483
law 6534
subst 6514 6481 6450 6533 6535
subst 6487 6488 6452 6512 6536
* 6447 1
+ 70 276
= 6538 6539
spec 4178 251 4179
spec 6540 5564 6541
subst 6449 6483 6452 6537 6542
subst 6449 6452 6440 6480 6543
* 6445 123
* 6447 452
= 6546 6538
refl 6545
law 6548
subst 6547 123 5564 5679 6549
* 1 452
= 6442 6551
+ 1 236
= 2580 6553
spec 15 251 888
spec 6554 5 6555
refl 6441
law 6557
subst 6552 2164 6445 6556 6558
subst 6444 6545 6446 6550 6559
subst 6444 6446 6440 6544 6560
subst 6443 6441 6440 6561 6558
+ 3186 1875
+ 64 6563
+ 4239 6564
+ 4100 3183
+ 1950 6566
+ 4101 6567
= 6568 1
+ 4239 6563
+ 64 6570
+ 4101 6566
+ 1950 6572
= 6573 5498
= 6572 1
+ 4239 1875
+ 3186 6576
+ 4101 3183
+ 4100 6578
= 6579 6461
spec 4255 1875 4256
refl 6577
law 6582
subst 6580 6576 6438 6581 6583
+ 4101 6461
+ 4100 4253
= 6585 6586
+ 4113 8
+ 5 4114
= 6588 6589
all 6590
spec 34 4239 888
spec 6591 3186 6592
spec 6587 1875 6593
subst 6575 6577 6439 6584 6594
refl 6571
law 6596
subst 6574 6570 6439 6595 6597
+ 4101 5498
+ 1950 4253
= 6599 6600
spec 6591 64 6592
spec 6601 6563 6602
subst 6569 6571 6440 6598 6603
* 2164 1
+ 1875 6605
+ 4239 6606
+ 4101 6431
= 6608 4253
= 6431 1
+ 64 3186
+ 1875 6611
+ 1950 4100
+ 3183 6613
= 6614 1
+ 1875 3186
+ 64 6616
+ 3183 4100
+ 1950 6618
= 6619 5498
= 5701 6518
spec 15 1875 888
spec 6621 3186 6622
refl 6617
law 6624
subst 6620 6616 6563 6623 6625
spec 5703 3186 5710
subst 6615 6617 6564 6626 6627
= 6431 5701
= 6430 1
* 6445 1
* 6447 5
= 6632 1
+ 59 357
+ 69 279
= 6635 1
+ 64 357
+ 1950 279
= 6638 5498
refl 6637
law 6640
subst 6639 357 3186 6502 6641
= 6635 2649
refl 6634
law 6644
subst 6643 59 64 6522 6645
subst 6636 6637 6611 6642 6646
spec 6540 1 6541
subst 6633 6634 6611 6647 6648
= 6430 64
refl 6605
law 6651
subst 6650 2164 6445 6556 6652
subst 6630 6631 6611 6649 6653
refl 6606
law 6655
subst 6629 6605 6611 6654 6656
subst 6610 6612 6564 6628 6657
refl 6607
law 6659
subst 6609 6606 6564 6658 6660
+ 1 6431
= 6432 6662
+ 407 6606
refl 6664
law 6665
subst 6663 407 4239 4294 6666
subst 6437 6607 6565 6661 6667
subst 6437 6565 6440 6604 6668
subst 6437 6440 6441 6562 6669
subst 6434 123 17 6436 6670
subst 6423 2164 137 6429 6671
mp 6419 6420 6672
intro 6673
mp 6416 888 6674
intro 6675
gen 6676
mp 126 888 6677
intro 6678
dne 6679
mp 6411 888 6680
intro 6681
gen 6682
mp 141 888 6683
intro 6684
dne 6685
intro 6686
intro 6687
gen 6688
gen 6689
gen 6690
gen 6691
mp 155 6406 6692
intro 6693
= 5736 17
spec 3740 8 888
+ 251 18
= 6697 1
= 6697 13
= 1 3887
refl 452
law 6701
subst 6700 452 122 888 6702
subst 2974 122 452 6703 2976
+ 1 4169
+ 3887 5
= 1 6706
= 6706 1
+ 4171 5
= 6709 1
+ 5 2453
spec 32 137 6347
+ 17 2164
= 6713 25
spec 4183 1 4184
refl 5737
law 6716
subst 6714 138 2453 6715 6717
+ 4171 1
+ 17 451
= 6719 6720
spec 6358 137 6359
spec 6721 1 6722
subst 6710 5737 6711 6718 6723
subst 6710 6711 6705 6712 6724
= 6706 13
refl 2380
law 6727
subst 6726 452 4169 4185 6728
subst 6708 6380 6705 6725 6729
subst 6707 2380 6705 6730 6728
+ 137 13
+ 251 2304
= 6733 1
+ 1 452
+ 5 3887
= 6736 8
refl 6735
law 6738
subst 6737 452 4169 4185 6739
+ 236 8
+ 5 2580
= 6741 6742
all 6743
spec 34 137 888
spec 6744 1 6745
spec 5741 5 6746
subst 6734 6735 6705 6740 6747
= 6697 451
refl 5736
law 6750
subst 6749 8 13 6164 6751
subst 6698 6732 6705 6748 6752
subst 6698 6705 2380 6731 6753
subst 6699 452 122 6704 6754
subst 6698 123 17 6436 6755
mp 6695 6696 6756
intro 6757
mp 3742 888 6758
intro 6759
gen 6760
mp 126 888 6761
intro 6762
dne 6763
mp 3697 888 6764
intro 6765
gen 6766
mp 126 888 6767
intro 6768
dne 6769
intro 6770
intro 6771
gen 6772
gen 6773
gen 6774
mp 136 6694 6775
intro 6776
= 2005 1
spec 116 0 888
= 2003 1
subst 6780 5 1 888 2007
mp 6778 6779 6781
intro 6782
intro 6783
gen 6784
gen 6785
mp 121 6777 6786
intro 6787
spec 110 1 888
mp 3 6789 2032
intro 6790
gen 6791
mp 113 6788 6792
intro 6793
= 4212 1
spec 105 0 888
mp 6795 6796 5929
intro 6797
gen 6798
mp 108 6794 6799
intro 6800
* 1 0
= 6802 0
spec 100 0 888
mul0 1
law 6805
mp 6803 6804 6806
intro 6807
gen 6808
mp 103 6801 6809
intro 6810
spec 95 1 888
spec 56 1 888
mp 56 6812 6813
intro 6814
gen 6815
mp 98 6811 6816
intro 6817
spec 90 51 888
mp 53 6819 5629
intro 6820
gen 6821
mp 93 6818 6822
intro 6823
* 69 191
* 17 219
= 6825 6826
imp 84 6827
all 6828
* 59 0
* 5 6802
= 6830 6831
ind 84
* 69 0
= 6834 1
* 5 0
= 3650 70
= 1 6836
refl 6802
law 6839
subst 6838 6802 0 6806 6840
refl 6836
law 6842
subst 6837 0 6802 6841 6843
= 1 3650
mul0 5
law 6846
subst 6845 6836 0 6847 6843
subst 2968 6836 6831 6844 6848
mul0 59
law 6850
subst 6835 0 6831 6849 6851
mp 6832 6833 6852
* 229 6
= 6854 1
+ 82 69
* 229 5
+ 6857 229
= 6858 1
+ 83 69
* 122 69
+ 6861 229
= 6862 1
+ 59 5
* 17 6864
+ 69 17
* 122 6866
= 6867 607
= 1 5539
mulS 5 1
law 6870
refl 219
law 6872
subst 6869 219 6864 6871 6873
refl 6865
law 6875
subst 6868 6864 219 6874 6876
= 1 6867
+ 69 1
* 122 6879
+ 6861 607
= 6880 6881
= 2217 2222
all 6883
spec 74 17 888
spec 6884 59 6885
spec 6882 5 6886
subst 6878 6865 6860 6887 6876
subst 6863 6865 6826 6877 6888
+ 1 229
= 6858 6890
refl 6856
law 6892
subst 6891 82 83 888 6893
subst 6859 6860 6826 6889 6894
mulS 69 1
law 6896
subst 6855 6856 6826 6895 6897
intro 6898
gen 6899
mp 6829 6853 6900
gen 6901
gen 6902
mp 87 6824 6903
intro 6904
* 828 5
= 6906 1
* 1 18
* 5 828
= 6909 1
+ 1905 64
+ 1875 1950
= 6912 1
+ 70 64
+ 145 1950
= 6915 3602
spec 66 1 888
spec 65 5 6917
refl 6914
law 6919
subst 6916 64 59 6918 6920
= 6912 5627
spec 65 17 6917
refl 6911
law 6924
subst 6922 1905 70 6923 6925
subst 6913 6914 77 6921 6926
* 5 123
+ 1875 59
= 6928 6929
spec 73 17 5636
spec 6930 5 6931
subst 6910 6911 77 6927 6932
* 828 1
* 1 828
= 6934 6935
spec 66 18 888
spec 6936 1 6937
subst 6907 6908 77 6933 6938
gen 6939
gen 6940
gen 6941
mp 81 6905 6942
intro 6943
* 17 5799
+ 69 218
= 6945 6946
imp 72 6947
all 6948
* 5 4212
+ 59 6836
= 6950 6951
ind 72
* 17 2005
= 6954 1
= 69 1
+ 59 0
+ 69 0
= 6958 6879
refl 6957
law 6960
subst 6959 0 6836 6848 6961
= 1 6958
add0 59
law 6964
subst 6963 6957 59 6965 6961
subst 6956 6957 6951 6962 6966
= 6954 70
refl 6950
law 6969
subst 6968 4212 1 5929 6970
subst 6955 59 6951 6967 6971
mp 6952 6953 6972
* 122 5815
= 6974 1
* 17 9
* 122 5813
= 6977 1
+ 68 17
* 122 18
+ 6980 122
= 6981 1
+ 71 17
+ 229 145
+ 6984 122
= 6985 1
+ 70 17
+ 69 6987
+ 145 122
+ 229 6989
+ 229 1
= 6990 6991
mulS 17 1
law 6993
subst 5450 218 6987 6994 5452
refl 6988
law 6996
subst 6992 6987 218 6995 6997
+ 6984 1
+ 229 3602
= 6999 7000
+ 1941 1
+ 410 8
= 7002 7003
all 7004
spec 23 69 888
spec 7005 70 7006
spec 7001 17 7007
subst 6986 6988 6946 6998 7008
= 6981 5564
refl 6979
law 7011
subst 7010 68 71 888 7012
subst 6982 6983 6946 7009 7013
mulS 17 8
law 7015
subst 6978 6979 6946 7014 7016
= 6974 607
refl 6945
law 7019
subst 7018 5799 9 5818 7020
subst 6975 6976 6946 7017 7021
intro 7022
gen 7023
mp 6949 6973 7024
gen 7025
gen 7026
mp 75 6944 7027
intro 7028
* 191 5
= 219 7030
imp 65 7031
all 7032
= 6802 48
ind 65
= 6836 1
subst 3766 48 0 3764 3768
subst 7036 0 48 7037 6806
mp 7034 7035 7038
= 5539 1
= 6866 1
+ 64 5
* 6 17
= 1 7043
spec 62 1 888
spec 61 5 7045
refl 7030
law 7047
subst 7044 7030 7042 7046 7048
= 6866 42
refl 6864
law 7051
subst 7050 59 64 888 7052
subst 7041 7042 7030 7049 7053
subst 7040 6864 7030 7054 6871
intro 7055
gen 7056
mp 7033 7039 7057
gen 7058
mp 67 7029 7059
intro 7060
* 6 191
+ 219 191
= 7062 7063
imp 61 7064
all 7065
* 191 0
+ 6802 0
= 7067 7068
ind 61
* 6 0
= 7071 1
+ 6836 0
= 1 7073
add0 6802
law 7075
refl 7068
law 7077
subst 7074 7068 6802 7076 7078
subst 2968 6802 7068 7079 6841
mul0 191
law 7081
subst 7072 0 7068 7080 7082
mp 7069 7070 7083
* 166 6
= 7085 1
+ 58 6
* 166 5
+ 7088 166
= 7089 1
+ 60 6
+ 69 5
+ 7092 166
= 7093 1
+ 60 5
s 7095
+ 7092 17
s 7097
= 7098 1
+ 6864 1
s 7100
+ 6866 5
s 7102
= 7103 1
+ 6864 191
+ 6866 6
= 7106 6142
refl 7105
law 7108
subst 7107 6864 219 6874 7109
= 1 7106
addS 6864 1
law 7112
subst 7111 7105 7101 7113 7109
subst 7104 7105 7063 7110 7114
= 7098 191
+ 7092 1
+ 6879 5
= 7117 7118
+ 229 5
+ 7120 1
+ 6991 5
= 7121 7122
all 7123
spec 29 59 888
spec 7124 1 7125
spec 7119 5 7126
refl 7096
law 7128
subst 7116 7095 7100 7127 7129
subst 7099 7101 7063 7115 7130
addS 60 5
law 7132
subst 7094 7096 7063 7131 7133
= 7089 6146
refl 7087
law 7136
subst 7135 58 60 888 7137
subst 7090 7091 7063 7134 7138
mulS 6 1
law 7140
subst 7086 7087 7063 7139 7141
intro 7142
gen 7143
mp 7066 7084 7144
gen 7145
mp 63 7061 7146
intro 7147
* 51 191
= 7149 191
imp 56 7150
all 7151
* 51 0
= 7153 0
ind 56
mul0 51
law 7156
mp 7154 7155 7157
* 51 6
= 7159 1
+ 55 51
* 51 5
+ 7162 51
= 7163 1
+ 55 0
s 7165
+ 7162 0
s 7167
= 7168 1
s 55
s 7162
= 7171 191
refl 7170
law 7173
subst 7172 55 1 888 7174
= 7168 191
add0 55
law 7177
refl 7166
law 7179
subst 7176 7165 55 7178 7180
subst 7169 7170 191 7175 7181
addS 55 0
law 7183
subst 7164 7166 191 7182 7184
mulS 51 1
law 7186
subst 7160 7161 191 7185 7187
intro 7188
gen 7189
mp 7152 7158 7190
mp 57 7148 7191
intro 7192
= 3701 1
+ 6802 1
+ 6836 5
= 7196 1
= 7196 13
refl 7195
law 7199
subst 7198 6802 0 6806 7200
subst 7197 2 1 2032 7201
mulS 1 0
law 7203
subst 7194 7195 1 7202 7204
gen 7205
mp 54 7193 7206
intro 7207
* 0 191
= 7209 0
imp 49 7210
all 7211
ind 49
mp 4870 7213 4881
* 0 6
= 7215 1
+ 48 0
+ 3765 0
= 7218 1
add0 48
law 7220
subst 7219 48 0 888 7221
mulS 0 1
law 7223
subst 7216 7217 0 7222 7224
intro 7225
gen 7226
mp 7212 7214 7227
mp 50 7208 7228
intro 7229
= 123 25
imp 7231 5459
= 138 8
imp 7233 5464
all 7234
spec 40 17 888
spec 7235 5 7236
spec 7232 1 7237
= 156 1
= 6229 1
spec 14 5 5922
subst 7240 13 8 7241 888
subst 7239 42 8 7242 6271
mp 36 7238 7243
intro 7244
gen 7245
gen 7246
gen 7247
mp 47 7230 7248
intro 7249
+ 17 191
= 7251 5799
imp 7252 37
imp 38 7253
all 7254
= 2005 4212
imp 7256 114
ind 38
subst 6780 4212 1 5929 888
subst 3500 2005 1 7259 2010
intro 7260
mp 7257 7258 7261
= 6224 9
inj 25 8
law 7264
+ 122 6
= 7266 1
subst 7267 5799 9 5818 888
= 1 7266
addS 17 1
law 7270
refl 7251
law 7272
subst 7269 7251 6224 7271 7273
subst 6227 7251 9 7268 7274
mp 7263 7265 7275
mp 36 888 7276
intro 7277
intro 7278
gen 7279
mp 7255 7262 7280
gen 7281
gen 7282
mp 41 7250 7283
intro 7284
+ 122 18
= 7286 1
+ 828 5
= 7288 1
+ 2304 1
+ 2443 1
+ 17 123
= 7291 7292
spec 6358 17 6359
spec 7293 1 7294
= 7288 13
spec 6240 5 6241
refl 19
law 7298
subst 7296 18 2304 7297 7299
subst 7289 7290 31 7295 7300
= 1 7288
+ 828 1
+ 122 25
= 7303 7304
= 2380 5736
all 7306
spec 23 17 888
spec 7307 5 7308
spec 7305 1 7309
subst 7302 19 20 7310 7299
subst 7287 19 31 7301 7311
gen 7312
gen 7313
gen 7314
mp 35 7285 7315
intro 7316
+ 17 13
+ 156 17
= 1 7319
spec 7307 1 7308
spec 6357 5 7321
refl 26
law 7323
subst 7320 26 7318 7322 7324
= 7286 123
refl 20
law 7327
subst 7326 8 13 6164 7328
subst 7287 7318 26 7325 7329
subst 7289 20 26 7330 7310
gen 7331
gen 7332
gen 7333
mp 30 7317 7334
intro 7335
+ 18 191
+ 17 5799
= 7337 7338
imp 21 7339
all 7340
+ 8 0
+ 5 4212
= 7342 7343
ind 21
+ 18 0
= 7346 1
= 18 25
= 1 2005
refl 4212
law 7350
subst 7349 4212 1 5929 7351
refl 8
law 7353
subst 7348 1 4212 7352 7354
add0 8
law 7356
subst 7347 8 7343 7355 7357
mp 7344 7345 7358
+ 828 6
= 7360 1
s 19
s 7288
= 7363 1
s 20
s 7286
= 7366 1
+ 17 9
+ 122 5813
= 7369 123
refl 7368
law 7371
subst 7370 9 5799 5821 7372
= 1 7369
addS 17 8
law 7375
subst 7374 7368 7365 7376 7372
subst 7367 7368 7338 7373 7377
= 7363 191
refl 7362
law 7380
subst 7379 19 20 888 7381
subst 7364 7365 7338 7378 7382
addS 18 1
law 7384
subst 7361 7362 7338 7383 7385
intro 7386
gen 7387
mp 7341 7359 7388
gen 7389
gen 7390
mp 24 7336 7391
intro 7392
+ 191 5
= 5799 7394
imp 14 7395
all 7396
= 4212 2
ind 14
subst 6778 1 2 2035 5929
mp 7398 7399 7400
s 13
+ 6 17
= 1 7403
spec 11 1 888
spec 10 5 7405
refl 7394
law 7407
subst 7404 7394 7402 7406 7408
= 5813 191
refl 9
law 7411
subst 7410 8 13 888 7412
subst 5814 7402 7394 7409 7413
subst 6154 9 7394 7414 5818
intro 7415
gen 7416
mp 7397 7401 7417
gen 7418
mp 16 7393 7419
intro 7420
+ 6 191
s 5799
= 7422 7423
imp 10 7424
all 7425
+ 191 0
= 7427 5926
ind 10
+ 6 0
= 7430 1
subst 6095 1 4212 7352 6117
add0 191
law 7433
subst 7431 191 5926 7432 7434
mp 7428 7429 7435
+ 166 6
= 7437 1
s 7
s 6155
= 7440 1
s 9
s 5813
= 7443 191
refl 7442
law 7445
subst 7444 9 5799 5821 7446
= 7440 191
refl 7439
law 7449
subst 7448 7 9 888 7450
subst 7441 7442 7423 7447 7451
addS 6 1
law 7453
subst 7438 7439 7423 7452 7454
intro 7455
gen 7456
mp 7426 7436 7457
gen 7458
mp 12 7421 7459
intro 7460
+ 0 191
= 7462 191
imp 3 7463
all 7464
= 4890 0
ind 3
mp 7466 7467 3953
+ 0 6
= 7469 1
s 2
s 2030
= 7472 191
refl 7471
law 7474
subst 7473 2 1 888 7475
addS 0 1
law 7477
subst 7470 7471 191 7476 7478
intro 7479
gen 7480
mp 7465 7468 7481
mp 4 7461 7482"
run_cmd ZsqrtdScalarPA.PeanisMeta.Checked.install ``target ``certificate `ZsqrtdScalarReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ ZsqrtdScalarPA.Peanis.Derives .pa [] target :=
  (ZsqrtdScalarPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : ZsqrtdScalarPA.Peanis.Env) : ZsqrtdScalarPA.Peanis.Holds ρ target :=
  ZsqrtdScalarPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ ZsqrtdScalarPA.Peanis.Derives .pa [] .bot := ZsqrtdScalarPA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n6 * n7) = 0) → (((((n8 * n9) = 0) → (((((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2)) → (((((n0 * n8) + (n1 * n9)) + n5) = (((n1 * n8) + (n0 * n9)) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((∀ n6 : Nat, (((∀ n7 : Nat, (((((n6 * n7) = 0) → (((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n6 * n7) = 0) → (((((n0 * n6) + (n1 * n7)) + n5) = (((n1 * n6) + (n0 * n7)) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → ((((((∀ n6 : Nat, (((∀ n7 : Nat, (((((n6 * n7) = 0) → (((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n6 * n7) = 0) → (((((n0 * n6) + (n1 * n7)) + n5) = (((n1 * n6) + (n0 * n7)) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n6 * n7) = 0) → (((((n8 * n9) = 0) → (((((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2)) → (((((n0 * n8) + (n1 * n9)) + n5) = (((n1 * n8) + (n0 * n9)) + n4)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n4 * n5) = 0) → (((((n6 * n7) = 0) → (((((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2)) → (((((n0 * n6) + (n1 * n7)) + 0) = (((n1 * n6) + (n0 * n7)) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((((n4 * n5) = 0) → (((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2)) → False)) → False) → False)) → False) → False)) → False)) → ((((∀ n4 : Nat, (((∀ n5 : Nat, (((((n4 * n5) = 0) → (((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2)) → False)) → False) → False)) → False) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n4 * n5) = 0) → (((((n6 * n7) = 0) → (((((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2)) → (((((n0 * n6) + (n1 * n7)) + 0) = (((n1 * n6) + (n0 * n7)) + 0)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → ((((n0 + n1) = 0) → False) → (((((n0 * n2) + (n1 * n3)) + ((n1 * n6) + (n0 * n7))) = (((n1 * n2) + (n0 * n3)) + ((n0 * n6) + (n1 * n7)))) → (((((n0 * n4) + (n1 * n5)) + ((n1 * n8) + (n0 * n9))) = (((n1 * n4) + (n0 * n5)) + ((n0 * n8) + (n1 * n9)))) → ((((n2 + n7) = (n3 + n6)) → (((n4 + n9) = (n5 + n8)) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → ((((n2 = 0) → (((n0 = 0) → ((n1 = 0) → False)) → False)) → (((((n0 = 0) → ((n1 = 0) → False)) → False) → (n2 = 0)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((((n0 = 0) → ((n1 = 0) → False)) → False) → False)) → ((((((n0 = 0) → ((n1 = 0) → False)) → False) → False) → ((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False)) → False)) → False))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((((∀ n5 : Nat, (((n2 * n5) = n0) → False)) → False) → (((((∀ n5 : Nat, (((n2 * n5) = n1) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n0) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n1) → False)) → False) → ((∀ n6 : Nat, (((n5 * n6) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n2) → False)) → False) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((n3 * n4) = n0) → False)) → False) → (((∀ n4 : Nat, (((n3 * n4) = n1) → False)) → False) → ((∀ n4 : Nat, (((n3 * n4) = n2) → False)) → False)))) → False)) → False) → False)) → False) → (((∀ n3 : Nat, ((((Nat.succ 0) + n3) = n2) → False)) → False) → ((∀ n3 : Nat, (((∀ n4 : Nat, (((((n2 * n3) = n0) → (((((n2 * n4) = n1) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((n5 * n6) = n3) → False)) → False) → (((∀ n6 : Nat, (((n5 * n6) = n4) → False)) → False) → (n5 = (Nat.succ 0))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) + n11) = ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) + n10)) → ((((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) + n13) = ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) + n12)) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (n10 + n11)) → False)) → False) → (((∀ n15 : Nat, (((n14 * n15) = (n12 + n13)) → False)) → False) → (n14 = (Nat.succ 0))))) → (∀ n14 : Nat, (((∀ n15 : Nat, (((n14 * n15) = (n2 + n3)) → False)) → False) → (((∀ n15 : Nat, (((n14 * n15) = (n4 + n5)) → False)) → False) → (n14 = (Nat.succ 0)))))))))))))))))))))))))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) :=
  ZsqrtdScalarPA.Peanis.export_negative verified ZsqrtdScalarPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n6 * n7) = 0) ∧ (((n8 * n9) = 0) ∧ (((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2)) ∧ ((((n0 * n8) + (n1 * n9)) + n5) = (((n1 * n8) + (n0 * n9)) + n4))))))))) → ((∃ n6 : Nat, (∃ n7 : Nat, (((n6 * n7) = 0) ∧ ((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n6 * n7) = 0) ∧ ((((n0 * n6) + (n1 * n7)) + n5) = (((n1 * n6) + (n0 * n7)) + n4))))))) ∧ (((∃ n6 : Nat, (∃ n7 : Nat, (((n6 * n7) = 0) ∧ ((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2))))) ∧ (∃ n6 : Nat, (∃ n7 : Nat, (((n6 * n7) = 0) ∧ ((((n0 * n6) + (n1 * n7)) + n5) = (((n1 * n6) + (n0 * n7)) + n4)))))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n6 * n7) = 0) ∧ (((n8 * n9) = 0) ∧ (((((n0 * n6) + (n1 * n7)) + n3) = (((n1 * n6) + (n0 * n7)) + n2)) ∧ ((((n0 * n8) + (n1 * n9)) + n5) = (((n1 * n8) + (n0 * n9)) + n4))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n4 * n5) = 0) ∧ (((n6 * n7) = 0) ∧ (((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2)) ∧ ((((n0 * n6) + (n1 * n7)) + 0) = (((n1 * n6) + (n0 * n7)) + 0))))))))) → (∃ n4 : Nat, (∃ n5 : Nat, (((n4 * n5) = 0) ∧ ((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2)))))) ∧ ((∃ n4 : Nat, (∃ n5 : Nat, (((n4 * n5) = 0) ∧ ((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2))))) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n4 * n5) = 0) ∧ (((n6 * n7) = 0) ∧ (((((n0 * n4) + (n1 * n5)) + n3) = (((n1 * n4) + (n0 * n5)) + n2)) ∧ ((((n0 * n6) + (n1 * n7)) + 0) = (((n1 * n6) + (n0 * n7)) + 0))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((n0 * n1) = 0) → ((((n0 + n1) = 0) → False) → (((((n0 * n2) + (n1 * n3)) + ((n1 * n6) + (n0 * n7))) = (((n1 * n2) + (n0 * n3)) + ((n0 * n6) + (n1 * n7)))) → (((((n0 * n4) + (n1 * n5)) + ((n1 * n8) + (n0 * n9))) = (((n1 * n4) + (n0 * n5)) + ((n0 * n8) + (n1 * n9)))) → (((n2 + n7) = (n3 + n6)) ∧ ((n4 + n9) = (n5 + n8))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (((n2 = 0) → ((n0 = 0) ∧ (n1 = 0))) ∧ (((n0 = 0) ∧ (n1 = 0)) → (n2 = 0))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → (((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (((n0 = 0) ∧ (n1 = 0)) → False)) ∧ ((((n0 = 0) ∧ (n1 = 0)) → False) → (∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∃ n5 : Nat, ((n2 * n5) = n0)) ∧ ((∃ n5 : Nat, ((n2 * n5) = n1)) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n0)) → ((∃ n6 : Nat, ((n5 * n6) = n1)) → (∃ n6 : Nat, ((n5 * n6) = n2))))))) → ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n2)) → (((n2 * n3) = n0) → (((n2 * n4) = n1) → (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∃ n3 : Nat, ((n2 * n3) = n0)) ∧ ((∃ n3 : Nat, ((n2 * n3) = n1)) ∧ (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 * n4) = n0)) → ((∃ n4 : Nat, ((n3 * n4) = n1)) → (∃ n4 : Nat, ((n3 * n4) = n2))))))) → ((∃ n3 : Nat, (((Nat.succ 0) + n3) = n2)) → (∃ n3 : Nat, (∃ n4 : Nat, (((n2 * n3) = n0) ∧ (((n2 * n4) = n1) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, ((n5 * n6) = n3)) → ((∃ n6 : Nat, ((n5 * n6) = n4)) → (n5 = (Nat.succ 0)))))))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (∀ n13 : Nat, (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((n10 * n11) = 0) → (((n12 * n13) = 0) → ((((((n2 * n6) + (n3 * n7)) + ((((n0 * n4) + (n1 * n5)) * n8) + (((n1 * n4) + (n0 * n5)) * n9))) + n11) = ((((n3 * n6) + (n2 * n7)) + ((((n1 * n4) + (n0 * n5)) * n8) + (((n0 * n4) + (n1 * n5)) * n9))) + n10)) → ((((((n2 * n8) + (n3 * n9)) + ((n4 * n6) + (n5 * n7))) + n13) = ((((n3 * n8) + (n2 * n9)) + ((n5 * n6) + (n4 * n7))) + n12)) → ((∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (n10 + n11))) → ((∃ n15 : Nat, ((n14 * n15) = (n12 + n13))) → (n14 = (Nat.succ 0))))) → (∀ n14 : Nat, ((∃ n15 : Nat, ((n14 * n15) = (n2 + n3))) → ((∃ n15 : Nat, ((n14 * n15) = (n4 + n5))) → (n14 = (Nat.succ 0))))))))))))))))))))))))))))))))) :=
  ZsqrtdScalarPA.Peanis.export_correct verified ZsqrtdScalarPA.Peanis.emptyEnv em

#print axioms verified
#print axioms paProof
#print axioms paSound
#print axioms paConsistent
#print axioms exportedNegative
#print axioms exported
open Lean in
run_cmd do
  for n in [ ``verified, ``paProof, ``paSound, ``paConsistent, ``exportedNegative, ``exported] do
    let deps ← collectAxioms n
    unless deps.isEmpty do throwError "unexpected axioms {deps}"
end ZsqrtdScalarReplay
