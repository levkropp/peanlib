-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact GaussianNormReplay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace GaussianNormPA.Peanis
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

end GaussianNormPA.Peanis



namespace GaussianNormPA.Peanis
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

end GaussianNormPA.Peanis



namespace GaussianNormPA.Peanis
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

end GaussianNormPA.Peanis



namespace GaussianNormPA.Peanis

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

end GaussianNormPA.Peanis



namespace GaussianNormPA.Peanis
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

end GaussianNormPA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace GaussianNormPA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``GaussianNormPA.Peanis.Term.var
  | "z" => some ``GaussianNormPA.Peanis.Term.zero
  | "s" => some ``GaussianNormPA.Peanis.Term.succ
  | "+" => some ``GaussianNormPA.Peanis.Term.add
  | "*" => some ``GaussianNormPA.Peanis.Term.mul
  | "bot" => some ``GaussianNormPA.Peanis.Form.bot
  | "=" => some ``GaussianNormPA.Peanis.Form.eq
  | "in" => some ``GaussianNormPA.Peanis.Form.mem
  | "imp" => some ``GaussianNormPA.Peanis.Form.imp
  | "all" => some ``GaussianNormPA.Peanis.Form.allN
  | "allS" => some ``GaussianNormPA.Peanis.Form.allS
  | "refl" => some ``GaussianNormPA.Peanis.Law.refl
  | "inj" => some ``GaussianNormPA.Peanis.Law.injective
  | "nz" => some ``GaussianNormPA.Peanis.Law.nonzero
  | "add0" => some ``GaussianNormPA.Peanis.Law.addZero
  | "addS" => some ``GaussianNormPA.Peanis.Law.addSucc
  | "mul0" => some ``GaussianNormPA.Peanis.Law.mulZero
  | "mulS" => some ``GaussianNormPA.Peanis.Law.mulSucc
  | "?" => some ``GaussianNormPA.Peanis.Proof.hole
  | "hyp" => some ``GaussianNormPA.Peanis.Proof.hyp
  | "law" => some ``GaussianNormPA.Peanis.Proof.law
  | "intro" => some ``GaussianNormPA.Peanis.Proof.intro
  | "mp" => some ``GaussianNormPA.Peanis.Proof.app
  | "dne" => some ``GaussianNormPA.Peanis.Proof.dne
  | "gen" => some ``GaussianNormPA.Peanis.Proof.genN
  | "genS" => some ``GaussianNormPA.Peanis.Proof.genS
  | "spec" => some ``GaussianNormPA.Peanis.Proof.specN
  | "specS" => some ``GaussianNormPA.Peanis.Proof.specS
  | "subst" => some ``GaussianNormPA.Peanis.Proof.subst
  | "ind" => some ``GaussianNormPA.Peanis.Proof.ind
  | "comp" => some ``GaussianNormPA.Peanis.Proof.comp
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

elab "gaussian_norm_pa_table% " table:str : term => readTable constructorName table.getString

end GaussianNormPA.Peanis.Export



namespace GaussianNormPA.PeanisMeta.Direct
open GaussianNormPA.Peanis Lean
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
  | term (t : GaussianNormPA.Peanis.Term)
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

def termM : GaussianNormPA.Peanis.Term → M Expr
  | .var n => do aM ``GaussianNormPA.Peanis.Term.var #[← natM n]
  | .zero => cM ``GaussianNormPA.Peanis.Term.zero
  | .succ x => do aM ``GaussianNormPA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``GaussianNormPA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``GaussianNormPA.Peanis.Term.mul #[← termM x,← termM y]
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

end GaussianNormPA.PeanisMeta.Direct

open GaussianNormPA.Peanis Lean
namespace GaussianNormPA.PeanisMeta.Checked
open GaussianNormPA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (GaussianNormPA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : GaussianNormPA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : GaussianNormPA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end GaussianNormPA.PeanisMeta.Checked

namespace GaussianNormPA.PeanisMeta.Checked
open GaussianNormPA.Peanis Lean Direct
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
end GaussianNormPA.PeanisMeta.Checked



namespace GaussianNormReplay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : GaussianNormPA.Peanis.Form :=
  gaussian_norm_pa_table% "v n3
* 0 0
v n2
* 2 2
+ 1 3
v n0
+ 4 5
v n1
= 6 7
* 7 5
z
= 9 10
bot
imp 11 12
imp 8 13
imp 14 12
= 5 10
= 7 4
= 7 10
= 0 10
= 2 10
imp 20 12
imp 19 21
imp 22 12
imp 18 23
imp 23 18
imp 25 12
imp 24 26
imp 27 12
s 10
+ 29 5
= 30 2
imp 31 12
all 32
imp 33 12
imp 23 12
imp 34 35
imp 35 34
imp 37 12
imp 36 38
imp 39 12
imp 40 12
imp 28 41
imp 42 12
imp 43 12
imp 17 44
imp 45 12
imp 46 12
imp 16 47
imp 48 12
imp 15 49
all 50
all 51
all 52
all 53"
noncomputable def certificate : GaussianNormPA.Peanis.Proof :=
  gaussian_norm_pa_table% "z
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
* 51 1
= 52 1
all 53
* 6 1
* 5 1
+ 56 1
= 55 57
all 58
all 59
* 1 5
= 56 61
all 62
all 63
* 17 8
* 17 5
* 17 1
+ 66 67
= 65 68
all 69
all 70
all 71
* 18 1
+ 67 56
= 73 74
all 75
all 76
all 77
= 2 5
bot
imp 79 80
all 81
imp 82 80
all 83
= 5 1
= 25 5
imp 86 80
all 87
imp 88 80
imp 85 89
all 90
all 91
v n3
+ 93 1
= 94 17
imp 95 80
all 96
imp 97 80
= 94 5
imp 99 80
all 100
imp 101 80
imp 89 102
imp 98 103
all 104
all 105
all 106
v n4
+ 108 1
= 109 93
imp 110 80
all 111
imp 112 80
* 108 17
+ 114 1
* 93 5
= 115 116
imp 117 80
all 118
imp 119 80
imp 89 120
imp 113 121
all 122
all 123
all 124
all 125
= 7 5
imp 127 80
all 128
imp 129 80
imp 130 80
all 131
s 17
+ 133 1
= 134 5
imp 135 80
all 136
imp 137 80
imp 85 80
imp 138 139
all 140
all 141
= 1 0
imp 143 80
s 1
= 5 145
imp 146 80
all 147
imp 148 80
imp 144 149
all 150
imp 139 138
imp 89 152
all 153
all 154
+ 51 1
= 156 17
imp 157 80
all 158
imp 159 80
= 156 5
imp 161 80
all 162
imp 163 80
= 156 66
imp 165 80
all 166
imp 167 80
imp 164 168
imp 160 169
all 170
all 171
* 93 93
* 17 17
+ 173 174
+ 175 1
= 176 5
= 56 0
imp 178 80
imp 177 179
imp 180 80
imp 181 143
all 182
all 183
all 184
all 185
= 5 175
imp 181 187
all 188
all 189
all 190
all 191
= 5 0
= 93 0
= 17 0
imp 195 80
imp 194 196
imp 197 80
imp 193 198
imp 198 193
imp 200 80
imp 199 201
imp 202 80
imp 181 203
all 204
all 205
all 206
all 207
imp 198 80
imp 160 209
imp 209 160
imp 211 80
imp 210 212
imp 213 80
imp 181 214
all 215
all 216
all 217
all 218
imp 214 80
imp 203 220
imp 221 80
imp 222 80
imp 187 223
imp 224 80
hyp
* 108 108
+ 227 173
+ 228 1
= 229 17
= 67 0
imp 231 80
imp 230 232
imp 233 80
imp 234 143
v n5
* 236 236
+ 237 227
+ 238 1
= 239 5
imp 240 179
imp 241 80
imp 242 143
all 243
v n6
* 245 245
+ 246 174
+ 247 1
= 248 5
imp 249 179
imp 250 80
imp 251 143
all 252
all 253
spec 185 93 226
spec 254 17 255
spec 244 5 256
spec 235 1 257
mp 181 258 226
mp 143 226 259
= 17 228
imp 234 261
= 5 238
imp 242 263
all 264
= 5 247
imp 251 266
all 267
all 268
spec 191 93 226
spec 269 17 270
spec 265 5 271
spec 262 1 272
mp 181 273 226
mp 187 226 274
= 108 0
imp 194 80
imp 276 277
imp 278 80
imp 195 279
imp 279 195
imp 281 80
imp 280 282
imp 283 80
imp 234 284
= 236 0
imp 276 80
imp 286 287
imp 288 80
imp 193 289
imp 289 193
imp 291 80
imp 290 292
imp 293 80
imp 242 294
all 295
= 245 0
imp 297 196
imp 298 80
imp 193 299
imp 299 193
imp 301 80
imp 300 302
imp 303 80
imp 251 304
all 305
all 306
spec 207 93 226
spec 307 17 308
spec 296 5 309
spec 285 1 310
mp 181 311 226
mp 203 226 312
= 156 93
imp 314 80
all 315
imp 316 80
imp 279 80
imp 317 318
imp 318 317
imp 320 80
imp 319 321
imp 322 80
imp 234 323
imp 289 80
imp 160 325
imp 325 160
imp 327 80
imp 326 328
imp 329 80
imp 242 330
all 331
imp 299 80
imp 160 333
imp 333 160
imp 335 80
imp 334 336
imp 337 80
imp 251 338
all 339
all 340
spec 218 93 226
spec 341 17 342
spec 332 5 343
spec 324 1 344
mp 181 345 226
mp 214 313 346
intro 347
mp 222 275 348
intro 349
mp 225 260 350
intro 351
intro 352
gen 353
gen 354
gen 355
gen 356
intro 357
= 0 5
= 0 1
imp 360 80
imp 164 361
spec 141 0 226
spec 362 5 363
mp 160 364 226
= 1 17
= 17 1
* 1 1
+ 368 173
= 369 0
= 1 108
refl 93
law 372
subst 371 93 0 226 373
* 0 0
+ 375 368
= 376 0
= 1 93
refl 17
law 379
subst 378 17 0 226 380
+ 375 375
= 382 1
+ 0 0
add0 0
law 385
+ 0 375
= 387 2
mul0 0
law 389
refl 387
law 391
subst 388 375 0 390 392
+ 1 375
= 382 394
refl 382
law 396
subst 395 375 0 390 397
subst 383 387 384 393 398
subst 383 384 0 386 399
subst 377 0 17 381 400
subst 370 0 93 374 401
subst 367 175 0 402 274
intro 403
mp 195 226 226
intro 405
intro 406
mp 197 226 407
intro 408
dne 409
mp 195 404 410
intro 411
mp 194 226 226
intro 413
intro 414
mp 197 226 415
intro 416
dne 417
mp 194 412 418
intro 419
mp 198 420 226
refl 5
law 422
subst 366 5 0 421 423
mp 359 365 424
intro 425
intro 426
mp 210 226 427
imp 359 80
= 2 17
imp 430 80
all 431
imp 432 80
imp 361 164
imp 83 434
spec 154 0 226
spec 435 5 436
spec 83 5 226
mp 433 437 438
= 175 0
= 156 0
imp 441 80
all 442
imp 443 80
spec 131 0 226
+ 227 1
= 446 0
imp 447 80
all 448
imp 449 80
= 156 227
imp 451 80
all 452
imp 453 80
= 156 237
imp 455 80
all 456
imp 457 80
+ 237 1
= 459 5
imp 460 80
all 461
imp 462 80
imp 463 164
imp 458 464
imp 89 164
imp 160 466
all 467
spec 106 51 226
spec 468 173 469
spec 465 0 470
= 156 108
imp 472 80
all 473
imp 474 80
= 156 236
imp 476 80
all 477
imp 478 80
* 236 5
= 156 480
imp 481 80
all 482
imp 483 80
imp 164 484
imp 479 485
spec 171 93 226
spec 486 93 487
= 0 93
imp 489 80
= 2 108
imp 491 80
all 492
imp 493 80
spec 435 93 436
spec 83 93 226
mp 494 495 496
refl 0
law 498
subst 143 0 93 226 499
mp 194 226 500
intro 501
mp 490 497 502
mp 475 488 503
mp 475 504 503
mp 454 471 505
= 229 0
imp 507 80
all 508
imp 509 80
= 446 228
imp 511 80
all 512
imp 513 80
= 459 238
imp 515 80
all 516
imp 517 80
imp 240 80
all 519
imp 520 80
imp 521 463
imp 518 522
+ 246 1
= 524 17
imp 525 80
all 526
imp 527 80
= 524 5
imp 529 80
all 530
imp 531 80
imp 89 532
imp 528 533
all 534
spec 106 173 226
spec 535 175 536
spec 523 0 537
= 175 175
spec 512 174 226
refl 175
law 541
mp 539 540 542
intro 543
mp 514 538 544
= 228 1
imp 546 521
spec 91 175 226
spec 547 0 548
mp 440 549 226
mp 510 545 550
mp 450 506 551
mp 444 445 552
intro 553
dne 554
mp 194 226 555
+ 173 1
= 557 0
imp 558 80
all 559
imp 560 80
= 156 173
imp 562 80
all 563
imp 564 80
= 446 5
imp 566 80
all 567
imp 568 80
imp 569 164
imp 454 570
spec 468 174 469
spec 571 0 572
* 108 5
= 156 574
imp 575 80
all 576
imp 577 80
imp 164 578
imp 475 579
spec 171 17 226
spec 580 17 581
= 0 17
imp 583 80
= 2 93
imp 585 80
all 586
imp 587 80
spec 435 17 436
spec 83 17 226
mp 588 589 590
subst 143 0 17 226 499
mp 195 226 592
intro 593
mp 584 591 594
mp 317 582 595
mp 317 596 595
mp 565 573 597
= 557 228
imp 599 80
all 600
imp 601 80
= 446 238
imp 603 80
all 604
imp 605 80
imp 521 569
imp 606 607
= 459 17
imp 609 80
all 610
imp 611 80
imp 89 463
imp 612 613
all 614
spec 106 174 226
spec 615 175 616
spec 608 0 617
+ 174 173
= 619 175
spec 600 173 226
= 1 228
+ 1 227
= 446 623
spec 15 173 226
spec 624 174 625
subst 622 175 619 626 542
mp 620 621 627
intro 628
mp 602 618 629
mp 510 630 550
mp 561 598 631
mp 444 445 632
intro 633
dne 634
mp 195 556 635
intro 636
intro 637
subst 366 5 175 274 423
subst 546 5 0 226 639
mp 440 638 640
mp 198 226 641
intro 642
subst 143 0 5 226 499
mp 193 643 644
intro 645
mp 429 439 646
intro 647
mp 211 428 648
intro 649
intro 650
gen 651
gen 652
gen 653
gen 654
mp 219 358 655
intro 656
intro 641
mp 199 226 658
intro 421
mp 200 659 660
intro 661
intro 662
gen 663
gen 664
gen 665
gen 666
mp 208 657 667
intro 668
= 229 228
= 1 5
refl 1
law 672
subst 671 1 0 259 673
+ 228 0
= 675 1
+ 619 0
add0 619
law 678
+ 1 0
= 675 680
+ 175 0
refl 682
law 683
subst 681 175 619 626 684
subst 676 677 619 679 685
subst 676 619 175 627 686
subst 670 0 1 674 687
+ 228 5
= 1 689
refl 176
law 691
subst 690 176 5 226 692
subst 367 176 175 688 693
intro 694
mp 178 226 226
intro 696
intro 697
mp 180 226 698
intro 699
dne 700
mp 178 695 701
intro 702
mp 177 226 226
intro 704
intro 705
mp 180 226 706
intro 707
dne 708
mp 177 703 709
intro 710
mp 181 711 226
intro 712
gen 713
gen 714
gen 715
gen 716
mp 192 669 717
intro 718
= 0 56
spec 362 56 363
= 156 116
imp 722 80
all 723
imp 724 80
imp 164 725
imp 317 726
spec 171 5 226
spec 727 1 728
= 8 17
imp 730 80
all 731
imp 732 80
spec 468 1 469
spec 467 5 734
spec 435 1 436
spec 83 1 226
mp 83 736 737
subst 143 0 1 226 499
mp 143 226 739
intro 740
mp 361 738 741
mp 164 735 742
+ 1 175
= 744 5
spec 731 175 226
+ 5 228
= 747 1
+ 1 619
= 689 1
+ 619 1
+ 173 227
+ 752 5
= 753 1
+ 1 173
+ 174 755
+ 173 8
+ 5 557
= 757 758
+ 227 8
+ 5 446
= 760 761
all 762
spec 34 174 226
spec 763 1 764
spec 759 173 765
+ 174 557
+ 227 5
+ 173 768
= 769 557
spec 624 1 625
refl 767
law 772
subst 770 557 755 771 773
+ 752 1
+ 173 446
= 775 776
+ 768 1
= 778 760
all 779
spec 23 174 226
spec 780 173 781
spec 777 1 782
subst 754 767 756 774 783
subst 754 756 749 766 784
= 689 13
subst 786 175 619 626 692
subst 750 751 749 785 787
subst 690 176 749 788 692
= 747 8
refl 744
law 791
subst 790 175 619 626 792
subst 748 749 176 789 793
subst 748 176 5 226 794
mp 745 746 795
intro 796
mp 733 743 797
mp 160 729 798
mp 164 799 742
mp 168 721 800
= 1 66
refl 56
law 803
subst 802 56 0 226 804
mp 720 801 805
intro 806
dne 807
intro 808
mp 178 809 701
intro 810
mp 177 811 709
intro 812
mp 181 813 226
intro 814
gen 815
gen 816
gen 817
gen 818
mp 186 719 819
intro 820
* 51 51
+ 822 1
= 823 66
imp 824 80
all 825
imp 826 80
= 156 822
imp 828 80
all 829
imp 830 80
= 823 5
imp 832 80
all 833
imp 834 80
imp 835 164
imp 831 836
spec 468 822 469
spec 837 56 838
= 51 822
= 51 1
imp 841 164
spec 91 51 226
spec 842 822 843
= 1 822
spec 53 51 226
refl 822
law 847
subst 845 822 51 846 848
mp 840 844 849
mp 831 839 850
= 823 116
imp 852 80
all 853
imp 854 80
imp 164 855
imp 317 856
* 51 17
+ 858 1
= 859 574
imp 860 80
all 861
imp 862 80
imp 89 863
imp 475 864
all 865
= 859 116
imp 867 80
all 868
imp 869 80
imp 89 870
imp 317 871
all 872
all 873
spec 125 51 226
spec 874 5 875
spec 866 51 876
spec 857 1 877
mp 160 878 226
mp 164 879 226
mp 827 851 880
intro 881
intro 882
gen 883
gen 884
mp 172 821 885
intro 886
s 93
+ 888 1
= 889 17
imp 890 80
all 891
imp 892 80
spec 150 1 226
mp 144 894 226
s 108
+ 896 1
= 897 93
imp 898 80
all 899
imp 900 80
spec 899 1 226
+ 896 5
= 903 1
+ 93 5
+ 108 17
= 1 906
refl 905
law 908
subst 907 905 17 226 909
subst 378 17 905 910 380
= 903 109
subst 366 5 145 226 423
+ 1 93
+ 51 914
+ 93 145
+ 108 6
= 1 917
= 917 1
+ 93 156
+ 51 5
+ 108 921
= 922 1
+ 51 94
+ 108 5
+ 51 925
= 926 156
+ 1 108
= 109 928
spec 15 93 226
spec 929 1 930
refl 924
law 932
subst 927 94 914 931 933
+ 108 156
+ 51 109
= 935 936
+ 236 8
+ 236 1
+ 5 939
= 938 940
all 941
spec 34 93 226
spec 942 51 943
spec 937 1 944
subst 923 924 915 934 945
= 917 109
= 6 1
+ 1 51
spec 15 1 226
spec 14 51 950
+ 5 51
= 1 952
= 952 1
s 680
+ 5 0
s 956
= 957 145
add0 1
law 959
refl 955
law 961
subst 958 680 1 960 962
addS 1 0
law 964
subst 954 955 145 963 965
refl 949
law 967
subst 953 949 145 966 968
subst 948 949 156 951 969
refl 916
law 971
subst 947 145 156 970 972
subst 919 920 915 946 973
subst 918 916 915 974 972
+ 51 93
+ 976 1
+ 51 108
+ 978 5
= 979 1
+ 978 1
= 981 936
+ 921 1
+ 51 8
= 983 984
all 985
spec 23 51 226
spec 986 93 987
spec 982 1 988
subst 980 924 915 934 989
= 903 13
= 896 1
+ 93 51
spec 929 51 930
+ 108 51
= 1 995
= 995 1
+ 93 0
s 998
+ 108 0
s 1000
= 1001 145
add0 93
law 1003
refl 999
law 1005
subst 1002 998 93 1004 1006
addS 93 0
law 1008
subst 997 999 888 1007 1009
refl 993
law 1011
subst 996 993 888 1010 1012
subst 992 993 976 994 1013
refl 889
law 1015
subst 991 888 976 1014 1016
subst 904 977 915 990 1017
subst 904 915 916 975 1018
subst 912 145 5 913 1019
subst 904 905 17 911 1020
mp 890 902 1021
intro 1022
mp 901 226 1023
intro 1024
gen 1025
mp 148 895 1026
intro 1027
dne 1028
mp 893 226 1029
intro 1030
= 93 1
= 93 94
subst 671 1 0 226 673
= 1 998
+ 17 0
add0 17
law 1037
refl 1036
law 1039
subst 1035 1036 17 1038 1040
subst 1033 0 1 1034 1041
subst 1032 25 5 226 1042
mp 37 226 1043
intro 1044
dne 1045
mp 893 226 1046
intro 1047
mp 144 1031 1048
intro 1049
dne 1050
mp 893 226 1051
intro 1052
gen 1053
mp 88 226 1054
intro 1055
dne 1056
intro 1057
intro 1058
gen 1059
gen 1060
mp 155 887 1061
intro 1062
= 145 0
imp 1064 80
= 6 145
imp 1066 80
all 1067
imp 1068 80
imp 1065 1069
imp 150 1070
all 1071
= 0 0
imp 1073 80
= 0 145
imp 1075 80
all 1076
imp 1077 80
imp 1074 1078
ind 150
mp 1073 226 499
intro 1081
dne 1082
intro 1083
mp 1079 1080 1084
= 145 145
spec 1067 1 226
refl 145
law 1088
mp 1086 1087 1089
intro 1090
intro 1091
intro 1092
gen 1093
mp 1072 1085 1094
mp 151 1063 1095
intro 1096
= 134 17
imp 1098 80
all 1099
imp 1100 80
spec 131 5 226
= 889 5
imp 1103 80
all 1104
imp 1105 80
imp 89 1106
imp 893 1107
= 897 17
imp 1109 80
all 1110
imp 1111 80
= 897 5
imp 1113 80
all 1114
imp 1115 80
imp 89 1116
imp 1112 1117
all 1118
spec 106 6 226
spec 1119 1 1120
spec 1108 5 1121
mp 138 1122 226
spec 91 1 226
spec 90 5 1124
subst 366 5 1 226 423
mp 671 1125 1126
mp 733 1123 1127
mp 1101 1102 1128
intro 1129
intro 1130
gen 1131
gen 1132
mp 142 1097 1133
intro 1134
nz 1
law 1136
+ 5 145
= 1138 956
+ 1 6
= 1140 680
= 6 0
imp 1141 1142
+ 1 133
= 1144 13
= 133 5
imp 1145 1146
all 1147
spec 46 145 226
spec 1148 0 1149
spec 1143 5 1150
+ 17 6
= 1152 1
+ 133 5
= 1154 1
= 1 1036
add0 5
law 1157
refl 956
law 1159
subst 1156 956 5 1158 1160
subst 1155 5 956 1161 226
+ 51 13
= 1 1154
+ 51 17
+ 1165 5
= 1166 1
+ 51 18
= 1168 156
= 25 42
spec 15 5 226
spec 1170 1 1171
refl 984
law 1173
subst 1169 8 13 1172 1174
+ 1165 1
+ 51 25
= 1176 1177
spec 986 5 987
spec 1178 1 1179
subst 1167 984 1163 1175 1180
= 1154 13
= 133 1
spec 1170 51 1171
+ 17 51
= 1 1185
= 1185 1
s 1036
= 1188 145
refl 957
law 1190
subst 1189 956 5 1158 1191
addS 5 0
law 1193
subst 1187 957 6 1192 1194
refl 952
law 1196
subst 1186 952 6 1195 1197
subst 1183 952 921 1184 1198
refl 7
law 1200
subst 1182 6 921 1199 1201
subst 1155 983 1163 1181 1202
subst 1164 7 1163 1203 1201
+ 5 156
+ 17 921
= 1206 1
+ 17 156
= 1208 1177
+ 93 8
+ 5 94
= 1210 1211
all 1212
spec 34 5 226
spec 1213 51 1214
spec 1209 1 1215
subst 1207 984 1163 1175 1216
= 1152 25
refl 1138
law 1219
subst 1218 145 156 970 1220
subst 1153 1205 1163 1217 1221
subst 1153 1163 7 1204 1222
subst 1153 7 956 1162 1223
mp 1139 1151 1224
mp 1064 1137 1225
mp 80 226 1226
intro 1227
gen 1228
mp 129 226 1229
intro 1230
dne 1231
intro 1232
gen 1233
mp 132 1135 1234
intro 1235
* 236 93
+ 1237 1
= 1238 114
imp 1239 80
all 1240
imp 1241 80
* 245 108
+ 1243 1
= 1244 1237
imp 1245 80
all 1246
imp 1247 80
* 5 93
* 108 1
+ 1249 1250
+ 1237 1251
= 1252 114
spec 1246 1251 226
* 17 108
+ 1255 61
+ 1243 1256
* 1 93
= 1257 1258
+ 236 5
= 1 236
+ 245 17
= 1 1262
refl 1260
law 1264
subst 1263 1260 108 226 1265
refl 108
law 1267
subst 1261 108 1260 1266 1268
* 1262 5
+ 1255 1270
+ 1243 1271
* 1262 1
= 1272 1273
= 1 925
refl 94
law 1276
subst 1275 94 17 226 1277
subst 378 17 94 1278 380
= 1272 1
* 1 236
* 93 236
+ 1249 1282
+ 1281 1283
+ 61 1284
* 1260 94
* 1262 925
= 1 1287
= 1287 1
+ 5 236
* 1290 914
+ 17 245
+ 5 108
* 1292 1293
= 1294 1
+ 61 1249
+ 1281 1282
+ 1296 1297
* 5 17
+ 1299 1255
* 5 245
* 108 245
+ 1301 1302
+ 1300 1303
= 1304 1
+ 1249 1297
+ 61 1306
+ 1255 1303
+ 1299 1308
+ 1299 1
= 1309 1310
+ 1301 1
+ 1255 1312
+ 1255 1
+ 1301 1314
= 1313 1315
+ 1282 8
+ 1282 1
+ 5 1318
= 1317 1319
all 1320
spec 34 1249 226
spec 1321 1281 1322
spec 1316 1282 1323
refl 1307
law 1325
subst 1311 1306 1284 1324 1326
+ 1300 1
+ 1299 1314
= 1328 1329
* 17 93
+ 1331 5
+ 1332 1
+ 1331 8
= 1333 1334
all 1335
spec 23 61 226
spec 1336 1249 1337
spec 1330 1297 1338
subst 1305 1307 1285 1327 1339
* 5 914
* 236 914
+ 1341 1342
* 17 1293
* 245 1293
+ 1344 1345
= 1346 1
+ 1296 1342
+ 1300 1345
= 1349 1328
= 1345 1
* 236 1
+ 1352 1237
* 245 5
+ 1354 1243
= 1355 1
+ 1281 1237
+ 1301 1243
= 1358 1312
* 245 1
* 1 245
= 1360 1361
spec 63 236 226
spec 1362 93 1363
refl 1357
law 1365
subst 1359 1237 1282 1364 1366
+ 1 1243
= 1355 1368
spec 1362 1 1363
refl 1353
law 1371
subst 1369 1352 1281 1370 1372
subst 1356 1357 1297 1367 1373
* 245 8
+ 1354 1360
= 1375 1376
v n7
* 1378 8
* 1378 5
* 1378 1
+ 1380 1381
= 1379 1382
all 1383
spec 71 236 226
spec 1384 1 1385
spec 1377 93 1386
subst 1351 1353 1297 1374 1387
refl 1348
law 1389
subst 1350 1342 1297 1388 1390
+ 1 1345
= 1346 1392
= 1344 1
+ 56 1249
+ 66 1255
+ 1 1255
= 1396 1397
* 1 17
= 67 1399
spec 63 5 226
spec 1400 1 1401
refl 1395
law 1403
subst 1398 56 61 1402 1404
* 93 8
* 93 1
+ 116 1407
= 1406 1408
all 1409
spec 71 5 226
spec 1410 1 1411
spec 69 93 1412
subst 1394 1395 1296 1405 1413
refl 1343
law 1415
subst 1393 1341 1296 1414 1416
subst 1347 1348 1298 1391 1417
* 1292 1
+ 67 1360
= 1419 1420
* 905 1
+ 1407 56
= 1422 1423
all 1424
spec 77 5 226
spec 1425 236 1426
spec 1421 914 1427
subst 1295 1343 1298 1418 1428
subst 1295 1298 1285 1340 1429
* 1290 94
* 1292 925
= 1432 1419
refl 1431
law 1434
subst 1433 94 914 931 1435
* 1 925
= 1287 1437
+ 245 1
+ 1 245
= 1439 1440
spec 15 236 226
spec 1441 5 1442
refl 1286
law 1444
subst 1438 1260 1290 1443 1445
subst 1289 1431 1291 1436 1446
subst 1289 1291 1285 1430 1447
subst 1288 1286 1285 1448 1445
+ 1281 1249
+ 61 1450
+ 1282 1451
+ 1301 1255
+ 1299 1453
+ 1302 1454
= 1455 1
+ 1282 1450
+ 61 1457
+ 1302 1453
+ 1299 1459
= 1460 1310
= 1459 1
+ 1282 1249
+ 1281 1463
+ 1302 1255
+ 1301 1465
= 1466 1312
+ 1302 1
+ 1 1302
= 1468 1469
spec 15 1282 226
spec 1470 1249 1471
refl 1464
law 1473
subst 1467 1463 1283 1472 1474
+ 1302 1312
+ 1301 1468
= 1476 1477
* 236 1378
+ 1479 8
+ 1479 1
+ 5 1481
= 1480 1482
all 1483
spec 34 1282 226
spec 1484 1281 1485
spec 1478 1249 1486
subst 1462 1464 1284 1475 1487
refl 1458
law 1489
subst 1461 1457 1284 1488 1490
+ 1302 1310
+ 1299 1468
= 1492 1493
spec 1484 61 1485
spec 1494 1450 1495
subst 1456 1458 1285 1491 1496
* 1260 1
+ 1249 1498
+ 1282 1499
+ 1302 1271
= 1501 1468
= 1271 1
+ 61 1281
+ 1249 1504
+ 1299 1301
+ 1255 1506
= 1507 1
+ 1249 1281
+ 61 1509
+ 1255 1301
+ 1299 1511
= 1512 1310
= 1314 1397
spec 15 1249 226
spec 1514 1281 1515
refl 1510
law 1517
subst 1513 1509 1450 1516 1518
+ 1255 1310
= 1520 1329
spec 1321 61 1322
spec 1521 1281 1522
subst 1508 1510 1451 1519 1523
= 1271 1314
= 1270 1
* 1290 1
* 1292 5
= 1528 1
+ 56 1352
+ 66 1354
= 1531 1
+ 61 1352
+ 1299 1354
= 1534 1310
refl 1533
law 1536
subst 1535 1352 1281 1370 1537
+ 1 1354
= 1531 1539
refl 1530
law 1541
subst 1540 56 61 1402 1542
subst 1532 1533 1504 1538 1543
spec 1421 1 1427
subst 1529 1530 1504 1544 1545
= 1270 61
refl 1498
law 1548
subst 1547 1260 1290 1443 1549
subst 1526 1527 1504 1546 1550
refl 1499
law 1552
subst 1525 1498 1504 1551 1553
subst 1503 1505 1451 1524 1554
refl 1500
law 1556
subst 1502 1499 1451 1555 1557
+ 1 1271
= 1272 1559
+ 1237 1499
refl 1561
law 1562
subst 1560 1237 1282 1364 1563
subst 1280 1500 1452 1558 1564
subst 1280 1452 1285 1497 1565
subst 1280 1285 1286 1449 1566
subst 1274 94 17 1279 1567
subst 1259 1260 108 1269 1568
mp 1253 1254 1569
intro 1570
mp 1248 226 1571
intro 1572
gen 1573
mp 97 226 1574
intro 1575
dne 1576
mp 1242 226 1577
intro 1578
gen 1579
mp 112 226 1580
intro 1581
dne 1582
intro 1583
intro 1584
gen 1585
gen 1586
gen 1587
gen 1588
mp 126 1236 1589
intro 1590
= 109 17
imp 1592 80
all 1593
imp 1594 80
= 939 93
imp 1596 80
all 1597
imp 1598 80
+ 108 8
= 1600 17
spec 1597 8 226
+ 236 18
= 1603 1
= 1603 13
+ 236 17
= 1 1606
refl 925
law 1608
subst 1607 925 93 226 1609
subst 371 93 925 1610 373
+ 1 1293
+ 925 1
+ 1606 5
= 1 1614
= 1614 1
+ 1293 1
+ 17 236
+ 1618 5
= 1619 1
+ 5 928
spec 1213 1 1214
spec 32 108 1622
+ 5 109
+ 17 1260
= 1625 25
+ 1 236
= 939 1627
spec 15 108 226
spec 1628 1 1629
refl 1624
law 1631
subst 1626 109 928 1630 1632
+ 1618 1
+ 17 939
= 1634 1635
+ 905 1
= 1637 1210
all 1638
spec 23 5 226
spec 1639 108 1640
spec 1636 1 1641
subst 1620 1624 1621 1633 1642
subst 1620 1621 1612 1623 1643
= 1614 13
spec 1628 5 1629
refl 1613
law 1647
subst 1645 925 1293 1646 1648
subst 1616 1617 1612 1644 1649
subst 1615 1613 1612 1650 1648
+ 108 13
+ 5 17
+ 236 1653
= 1654 1
+ 1 925
+ 5 1606
= 1657 8
refl 1656
law 1659
subst 1658 925 1293 1646 1660
+ 245 8
+ 5 1439
= 1662 1663
all 1664
spec 34 108 226
spec 1665 1 1666
spec 941 5 1667
subst 1655 1656 1612 1661 1668
= 1603 939
refl 1600
law 1671
subst 1670 8 13 1172 1672
subst 1604 1652 1612 1669 1673
subst 1604 1612 1613 1651 1674
subst 1605 925 93 1611 1675
subst 1604 94 17 1279 1676
mp 1601 1602 1677
intro 1678
mp 1599 226 1679
intro 1680
gen 1681
mp 97 226 1682
intro 1683
dne 1684
mp 1595 226 1685
intro 1686
gen 1687
mp 97 226 1688
intro 1689
dne 1690
intro 1691
intro 1692
gen 1693
gen 1694
gen 1695
mp 107 1591 1696
intro 1697
= 956 1
spec 87 0 226
= 1036 1
subst 1701 5 1 226 1158
mp 1699 1700 1702
intro 1703
intro 1704
gen 1705
gen 1706
mp 92 1698 1707
intro 1708
spec 81 1 226
spec 3 1 226
mp 3 1710 1711
intro 1712
gen 1713
mp 84 1709 1714
intro 1715
+ 93 17
* 1717 5
= 1718 1
* 1 18
* 5 1717
= 1721 1
+ 1399 61
+ 1249 1299
= 1724 1
+ 67 61
+ 116 1299
+ 116 1
= 1727 1728
spec 63 1 226
spec 62 5 1730
refl 1726
law 1732
subst 1729 61 56 1731 1733
+ 1 1299
= 1724 1735
spec 62 17 1730
refl 1723
law 1738
subst 1736 1399 67 1737 1739
subst 1725 1726 74 1734 1740
* 5 94
+ 1249 56
= 1742 1743
spec 71 1 226
spec 70 17 1745
spec 1744 5 1746
subst 1722 1723 74 1741 1747
* 1717 1
* 1 1717
= 1749 1750
spec 63 18 226
spec 1751 1 1752
subst 1719 1720 74 1748 1753
gen 1754
gen 1755
gen 1756
mp 78 1716 1757
intro 1758
* 17 1138
* 17 145
+ 66 1761
= 1760 1762
imp 69 1763
all 1764
* 5 680
* 5 0
+ 56 1767
= 1766 1768
ind 69
* 17 956
= 1771 1
= 66 1
+ 56 0
+ 66 0
+ 66 1
= 1775 1776
* 17 0
= 1 1778
mul0 5
law 1780
refl 1767
law 1782
subst 1779 1767 0 1781 1783
refl 1774
law 1785
subst 1777 0 1767 1784 1786
= 1 1775
add0 56
law 1789
subst 1788 1774 56 1790 1786
subst 1773 1774 1768 1787 1791
= 1771 67
refl 1766
law 1794
subst 1793 680 1 960 1795
subst 1772 56 1768 1792 1796
mp 1769 1770 1797
* 93 1152
= 1799 1
* 17 9
s 18
* 93 1802
= 1803 1
+ 65 17
* 93 18
+ 1806 93
= 1807 1
+ 68 17
* 93 17
+ 1810 116
+ 1811 93
= 1812 1
+ 67 17
+ 66 1814
+ 116 93
+ 1810 1816
+ 1810 1
= 1817 1818
* 93 6
= 1 1820
mulS 17 1
law 1822
refl 1761
law 1824
subst 1821 1761 1814 1823 1825
refl 1815
law 1827
subst 1819 1814 1761 1826 1828
+ 1811 1
+ 1810 1728
= 1830 1831
* 108 93
+ 1833 5
+ 1834 1
+ 1833 8
= 1835 1836
all 1837
spec 23 66 226
spec 1838 67 1839
spec 1832 17 1840
subst 1813 1815 1762 1829 1841
= 1807 914
refl 1805
law 1844
subst 1843 65 68 226 1845
subst 1808 1809 1762 1842 1846
mulS 17 8
law 1848
subst 1804 1805 1762 1847 1849
= 1799 1407
addS 5 1
law 1852
refl 1760
law 1854
subst 1851 1138 9 1853 1855
subst 1800 1801 1762 1850 1856
intro 1857
gen 1858
mp 1765 1798 1859
gen 1860
gen 1861
mp 72 1759 1862
intro 1863
* 5 145
* 145 5
= 1865 1866
imp 62 1867
all 1868
* 1 0
= 1870 48
ind 62
= 1767 1
* 0 5
= 1 1874
spec 49 1 226
refl 48
law 1877
subst 1875 48 0 1876 1878
mul0 1
law 1880
subst 1873 0 48 1879 1881
mp 1871 1872 1882
* 17 6
= 1884 1
+ 56 5
+ 66 17
= 1887 1
+ 61 5
* 6 17
= 1 1890
spec 59 1 226
spec 58 5 1892
refl 1866
law 1894
subst 1891 1866 1889 1893 1895
= 1887 42
refl 1886
law 1898
subst 1897 56 61 226 1899
subst 1888 1889 1866 1896 1900
mulS 5 1
law 1902
subst 1885 1886 1866 1901 1903
intro 1904
gen 1905
mp 1869 1883 1906
gen 1907
mp 64 1864 1908
intro 1909
* 6 145
+ 1865 145
= 1911 1912
imp 58 1913
all 1914
* 145 0
+ 1870 0
= 1916 1917
ind 58
* 6 0
= 1920 1
+ 1767 0
= 1 1922
add0 1870
law 1924
refl 1917
law 1926
subst 1923 1917 1870 1925 1927
= 1 1767
refl 1870
law 1930
subst 1929 1870 0 1881 1931
subst 360 1870 1917 1928 1932
mul0 145
law 1934
subst 1921 0 1917 1933 1935
mp 1918 1919 1936
* 133 6
= 1938 1
+ 55 6
* 133 5
+ 1941 133
= 1942 1
+ 57 6
+ 66 5
+ 1945 133
= 1946 1
+ 57 5
s 1948
+ 1945 17
s 1950
= 1951 1
+ 1886 1
s 1953
+ 1887 5
s 1955
= 1956 1
+ 1886 145
+ 1887 6
= 1959 1140
= 1 1884
refl 1865
law 1962
subst 1961 1865 1886 1903 1963
refl 1958
law 1965
subst 1960 1886 1865 1964 1966
= 1 1959
addS 1886 1
law 1969
subst 1968 1958 1954 1970 1966
subst 1957 1958 1912 1967 1971
= 1951 145
+ 1945 1
+ 1776 5
= 1974 1975
+ 1810 5
+ 1977 1
+ 1818 5
= 1978 1979
all 1980
spec 29 56 226
spec 1981 1 1982
spec 1976 5 1983
refl 1949
law 1985
subst 1973 1948 1953 1984 1986
subst 1952 1954 1912 1972 1987
addS 57 5
law 1989
subst 1947 1949 1912 1988 1990
= 1942 1144
refl 1940
law 1993
subst 1992 55 57 226 1994
subst 1943 1944 1912 1991 1995
mulS 6 1
law 1997
subst 1939 1940 1912 1996 1998
intro 1999
gen 2000
mp 1915 1937 2001
gen 2002
mp 60 1910 2003
intro 2004
* 51 145
= 2006 145
imp 53 2007
all 2008
* 51 0
= 2010 0
ind 53
mul0 51
law 2013
mp 2011 2012 2014
* 51 6
= 2016 1
+ 52 51
* 51 5
+ 2019 51
= 2020 1
+ 52 0
s 2022
+ 2019 0
s 2024
= 2025 1
s 52
s 2019
= 2028 145
refl 2027
law 2030
subst 2029 52 1 226 2031
= 2025 145
add0 52
law 2034
refl 2023
law 2036
subst 2033 2022 52 2035 2037
subst 2026 2027 145 2032 2038
addS 52 0
law 2040
subst 2021 2023 145 2039 2041
mulS 51 1
law 2043
subst 2017 2018 145 2042 2044
intro 2045
gen 2046
mp 2009 2015 2047
mp 54 2005 2048
intro 2049
* 0 145
= 2051 0
imp 49 2052
all 2053
= 375 0
ind 49
mp 2055 2056 390
* 0 6
= 2058 1
+ 48 0
+ 1874 0
= 2061 1
add0 48
law 2063
subst 2062 48 0 226 2064
mulS 0 1
law 2066
subst 2059 2060 0 2065 2067
intro 2068
gen 2069
mp 2054 2057 2070
mp 50 2050 2071
intro 2072
= 94 25
= 93 17
imp 2074 2075
= 109 8
= 108 5
imp 2077 2078
all 2079
spec 40 17 226
spec 2080 5 2081
spec 2076 1 2082
= 905 1
+ 5 93
= 2085 1
spec 14 5 950
subst 2086 13 8 2087 226
= 94 914
spec 15 17 226
spec 2089 1 2090
subst 2084 42 8 2088 2091
mp 36 2083 2092
intro 2093
gen 2094
gen 2095
gen 2096
mp 47 2073 2097
intro 2098
+ 17 145
= 2100 1138
imp 2101 37
imp 38 2102
all 2103
= 956 680
imp 2105 85
ind 38
subst 1701 680 1 960 226
subst 367 956 1 2108 1161
intro 2109
mp 2106 2107 2110
s 25
= 2112 9
inj 25 8
law 2114
s 905
= 2116 1
+ 93 6
= 2118 1
subst 2119 1138 9 1853 226
= 1 2118
addS 17 1
law 2122
refl 2100
law 2124
subst 2121 2100 2112 2123 2125
subst 2117 2100 9 2120 2126
mp 2113 2115 2127
mp 36 226 2128
intro 2129
intro 2130
gen 2131
mp 2104 2111 2132
gen 2133
gen 2134
mp 41 2099 2135
intro 2136
+ 93 18
= 2138 1
+ 1717 5
= 2140 1
+ 1653 1
+ 17 93
+ 2143 1
+ 17 94
= 2144 2145
spec 1639 17 1640
spec 2146 1 2147
= 2140 13
spec 2089 5 2090
refl 19
law 2151
subst 2149 18 1653 2150 2152
subst 2141 2142 31 2148 2153
= 1 2140
+ 1717 1
+ 93 25
= 2156 2157
= 1613 1600
all 2159
spec 23 17 226
spec 2160 5 2161
spec 2158 1 2162
subst 2155 19 20 2163 2152
subst 2139 19 31 2154 2164
gen 2165
gen 2166
gen 2167
mp 35 2137 2168
intro 2169
+ 17 13
+ 905 17
= 1 2172
spec 2160 1 2161
spec 1638 5 2174
refl 26
law 2176
subst 2173 26 2171 2175 2177
= 2138 94
refl 20
law 2180
subst 2179 8 13 1172 2181
subst 2139 2171 26 2178 2182
subst 2141 20 26 2183 2163
gen 2184
gen 2185
gen 2186
mp 30 2170 2187
intro 2188
+ 18 145
+ 17 1138
= 2190 2191
imp 21 2192
all 2193
+ 8 0
+ 5 680
= 2195 2196
ind 21
+ 18 0
= 2199 1
= 18 25
= 1 956
refl 680
law 2203
subst 2202 680 1 960 2204
refl 8
law 2206
subst 2201 1 680 2205 2207
add0 8
law 2209
subst 2200 8 2196 2208 2210
mp 2197 2198 2211
+ 1717 6
= 2213 1
s 19
s 2140
= 2216 1
s 20
s 2138
= 2219 1
+ 17 9
+ 93 1802
= 2222 94
= 1 1152
subst 2224 1138 9 1853 1220
refl 2221
law 2226
subst 2223 9 1138 2225 2227
= 1 2222
addS 17 8
law 2230
subst 2229 2221 2218 2231 2227
subst 2220 2221 2191 2228 2232
= 2216 145
refl 2215
law 2235
subst 2234 19 20 226 2236
subst 2217 2218 2191 2233 2237
addS 18 1
law 2239
subst 2214 2215 2191 2238 2240
intro 2241
gen 2242
mp 2194 2212 2243
gen 2244
gen 2245
mp 24 2189 2246
intro 2247
+ 145 5
= 1138 2249
imp 14 2250
all 2251
= 680 2
ind 14
+ 0 5
= 1 2255
refl 2
law 2257
subst 2256 2 1 1711 2258
subst 1699 1 2 2259 960
mp 2253 2254 2260
= 1802 1
s 13
+ 6 17
= 1 2264
spec 11 1 226
spec 10 5 2266
refl 2249
law 2268
subst 2265 2249 2263 2267 2269
= 1802 145
refl 9
law 2272
subst 2271 8 13 226 2273
subst 2262 2263 2249 2270 2274
subst 1153 9 2249 2275 1853
intro 2276
gen 2277
mp 2252 2261 2278
gen 2279
mp 16 2248 2280
intro 2281
+ 6 145
s 1138
= 2283 2284
imp 10 2285
all 2286
+ 145 0
= 2288 955
ind 10
+ 6 0
= 2291 1
subst 1066 1 680 2205 1089
add0 145
law 2294
subst 2292 145 955 2293 2295
mp 2289 2290 2296
+ 133 6
= 2298 1
s 7
s 1154
= 2301 1
s 9
s 1802
= 2304 145
refl 2303
law 2306
subst 2305 9 1138 2225 2307
= 2301 145
refl 2300
law 2310
subst 2309 7 9 226 2311
subst 2302 2303 2284 2308 2312
addS 6 1
law 2314
subst 2299 2300 2284 2313 2315
intro 2316
gen 2317
mp 2287 2297 2318
gen 2319
mp 12 2282 2320
intro 2321
+ 0 145
= 2323 145
imp 3 2324
all 2325
= 384 0
ind 3
mp 2327 2328 386
+ 0 6
= 2330 1
s 2
s 2255
= 2333 145
refl 2332
law 2335
subst 2334 2 1 226 2336
addS 0 1
law 2338
subst 2331 2332 145 2337 2339
intro 2340
gen 2341
mp 2326 2329 2342
mp 4 2322 2343"
run_cmd GaussianNormPA.PeanisMeta.Checked.install ``target ``certificate `GaussianNormReplay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ GaussianNormPA.Peanis.Derives .pa [] target :=
  (GaussianNormPA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : GaussianNormPA.Peanis.Env) : GaussianNormPA.Peanis.Holds ρ target :=
  GaussianNormPA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ GaussianNormPA.Peanis.Derives .pa [] .bot := GaussianNormPA.Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((((((n0 * n0) + (n1 * n1)) + n3) = n2) → (((n2 * n3) = 0) → False)) → False) → (((n3 = 0) → ((((n2 = ((n0 * n0) + (n1 * n1))) → (((((((n2 = 0) → (((n0 = 0) → ((n1 = 0) → False)) → False)) → (((((n0 = 0) → ((n1 = 0) → False)) → False) → (n2 = 0)) → False)) → False) → ((((((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False) → ((((n0 = 0) → ((n1 = 0) → False)) → False) → False)) → ((((((n0 = 0) → ((n1 = 0) → False)) → False) → False) → ((∀ n4 : Nat, ((((Nat.succ 0) + n4) = n2) → False)) → False)) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))) :=
  GaussianNormPA.Peanis.export_negative verified GaussianNormPA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((((n0 * n0) + (n1 * n1)) + n3) = n2) ∧ ((n2 * n3) = 0)) → ((n3 = 0) ∧ ((n2 = ((n0 * n0) + (n1 * n1))) ∧ ((((n2 = 0) → ((n0 = 0) ∧ (n1 = 0))) ∧ (((n0 = 0) ∧ (n1 = 0)) → (n2 = 0))) ∧ (((∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)) → (((n0 = 0) ∧ (n1 = 0)) → False)) ∧ ((((n0 = 0) ∧ (n1 = 0)) → False) → (∃ n4 : Nat, (((Nat.succ 0) + n4) = n2)))))))))))) :=
  GaussianNormPA.Peanis.export_correct verified GaussianNormPA.Peanis.emptyEnv em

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
end GaussianNormReplay
