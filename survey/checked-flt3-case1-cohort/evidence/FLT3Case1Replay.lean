-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FLT3Case1Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FLT3Case1PA.Peanis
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

end FLT3Case1PA.Peanis



namespace FLT3Case1PA.Peanis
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

end FLT3Case1PA.Peanis



namespace FLT3Case1PA.Peanis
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

end FLT3Case1PA.Peanis



namespace FLT3Case1PA.Peanis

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

end FLT3Case1PA.Peanis



namespace FLT3Case1PA.Peanis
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

end FLT3Case1PA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FLT3Case1PA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FLT3Case1PA.Peanis.Term.var
  | "z" => some ``FLT3Case1PA.Peanis.Term.zero
  | "s" => some ``FLT3Case1PA.Peanis.Term.succ
  | "+" => some ``FLT3Case1PA.Peanis.Term.add
  | "*" => some ``FLT3Case1PA.Peanis.Term.mul
  | "bot" => some ``FLT3Case1PA.Peanis.Form.bot
  | "=" => some ``FLT3Case1PA.Peanis.Form.eq
  | "in" => some ``FLT3Case1PA.Peanis.Form.mem
  | "imp" => some ``FLT3Case1PA.Peanis.Form.imp
  | "all" => some ``FLT3Case1PA.Peanis.Form.allN
  | "allS" => some ``FLT3Case1PA.Peanis.Form.allS
  | "refl" => some ``FLT3Case1PA.Peanis.Law.refl
  | "inj" => some ``FLT3Case1PA.Peanis.Law.injective
  | "nz" => some ``FLT3Case1PA.Peanis.Law.nonzero
  | "add0" => some ``FLT3Case1PA.Peanis.Law.addZero
  | "addS" => some ``FLT3Case1PA.Peanis.Law.addSucc
  | "mul0" => some ``FLT3Case1PA.Peanis.Law.mulZero
  | "mulS" => some ``FLT3Case1PA.Peanis.Law.mulSucc
  | "?" => some ``FLT3Case1PA.Peanis.Proof.hole
  | "hyp" => some ``FLT3Case1PA.Peanis.Proof.hyp
  | "law" => some ``FLT3Case1PA.Peanis.Proof.law
  | "intro" => some ``FLT3Case1PA.Peanis.Proof.intro
  | "mp" => some ``FLT3Case1PA.Peanis.Proof.app
  | "dne" => some ``FLT3Case1PA.Peanis.Proof.dne
  | "gen" => some ``FLT3Case1PA.Peanis.Proof.genN
  | "genS" => some ``FLT3Case1PA.Peanis.Proof.genS
  | "spec" => some ``FLT3Case1PA.Peanis.Proof.specN
  | "specS" => some ``FLT3Case1PA.Peanis.Proof.specS
  | "subst" => some ``FLT3Case1PA.Peanis.Proof.subst
  | "ind" => some ``FLT3Case1PA.Peanis.Proof.ind
  | "comp" => some ``FLT3Case1PA.Peanis.Proof.comp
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

elab "flt3_case1_pa_table% " table:str : term => readTable constructorName table.getString

end FLT3Case1PA.Peanis.Export



namespace FLT3Case1PA.PeanisMeta.Direct
open FLT3Case1PA.Peanis Lean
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
  | term (t : FLT3Case1PA.Peanis.Term)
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

def termM : FLT3Case1PA.Peanis.Term → M Expr
  | .var n => do aM ``FLT3Case1PA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FLT3Case1PA.Peanis.Term.zero
  | .succ x => do aM ``FLT3Case1PA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FLT3Case1PA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FLT3Case1PA.Peanis.Term.mul #[← termM x,← termM y]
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

end FLT3Case1PA.PeanisMeta.Direct

open FLT3Case1PA.Peanis Lean
namespace FLT3Case1PA.PeanisMeta.Checked
open FLT3Case1PA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FLT3Case1PA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FLT3Case1PA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FLT3Case1PA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FLT3Case1PA.PeanisMeta.Checked

namespace FLT3Case1PA.PeanisMeta.Checked
open FLT3Case1PA.Peanis Lean Direct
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
end FLT3Case1PA.PeanisMeta.Checked



namespace FLT3Case1Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FLT3Case1PA.Peanis.Form :=
  flt3_case1_pa_table% "z
s 0
s 1
s 2
v n0
* 3 4
v n1
= 5 6
bot
imp 7 8
all 9
imp 10 8
imp 11 8
v n2
* 13 13
* 14 13
s 3
s 16
s 17
s 18
s 19
s 20
* 21 6
+ 15 22
* 21 4
+ 1 24
= 23 25
imp 26 8
all 27
imp 28 8
imp 29 8
all 30
imp 31 8
imp 32 8
+ 20 24
= 23 34
imp 35 8
all 36
imp 37 8
imp 38 8
all 39
imp 40 8
imp 33 41
imp 12 42
all 43
* 6 4
= 45 0
+ 13 6
= 5 47
imp 48 8
all 49
imp 50 8
imp 51 8
v n3
* 53 53
+ 54 14
* 55 53
* 13 53
* 53 13
+ 57 58
* 59 13
+ 56 60
+ 61 22
* 59 53
* 55 13
+ 63 64
+ 65 1
+ 66 24
= 62 67
imp 68 8
all 69
imp 70 8
imp 71 8
all 72
imp 73 8
imp 74 8
+ 65 20
+ 76 24
= 62 77
imp 78 8
all 79
imp 80 8
imp 81 8
all 82
imp 83 8
imp 75 84
imp 52 85
imp 46 86
all 87
all 88
v n5
v n4
* 90 91
= 92 0
= 58 0
v n6
+ 95 90
+ 91 53
* 96 97
* 98 47
= 5 99
imp 100 8
all 101
imp 102 8
imp 103 8
* 90 90
* 91 91
+ 105 106
* 107 90
* 91 90
+ 109 92
* 110 91
+ 108 111
+ 112 61
* 4 6
+ 114 45
* 115 6
* 6 6
* 4 4
+ 117 118
* 119 4
+ 116 120
+ 113 121
* 110 90
* 107 91
+ 123 124
+ 125 65
* 119 6
* 115 4
+ 127 128
+ 126 129
= 122 130
imp 131 8
imp 104 132
imp 46 133
imp 94 134
imp 93 135
all 136
all 137
all 138
all 139
all 140
all 141
imp 142 8
imp 89 143
imp 144 8
imp 145 8
imp 44 146
imp 147 8"
noncomputable def certificate : FLT3Case1PA.Peanis.Proof :=
  flt3_case1_pa_table% "z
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
+ 51 1
= 221 5
imp 222 89
all 223
imp 224 89
imp 225 202
all 226
= 221 6
imp 228 89
all 229
imp 230 89
all 231
s 117
= 7 233
imp 234 89
all 235
imp 236 89
* 233 1
+ 238 5
= 239 17
imp 240 89
all 241
imp 242 89
imp 243 89
imp 237 244
imp 245 89
imp 246 89
all 247
imp 248 89
all 249
all 250
= 7 117
imp 252 89
all 253
imp 254 89
+ 69 1
= 256 117
imp 257 89
imp 255 258
imp 259 89
imp 260 89
all 261
imp 262 89
imp 263 89
all 264
imp 265 89
imp 225 266
all 267
all 268
imp 178 113
all 270
all 271
s 51
s 273
= 7 274
imp 275 89
all 276
imp 277 89
= 1 51
imp 279 89
= 1 273
imp 280 281
imp 197 282
imp 278 283
all 284
* 8 8
* 286 8
* 5 5
* 288 5
* 288 1
* 274 290
+ 289 291
* 1 1
* 5 293
* 274 294
+ 292 295
* 293 1
+ 296 297
= 287 298
all 299
all 300
* 274 1
* 302 302
* 303 302
s 274
s 305
s 306
s 307
s 308
s 309
* 274 297
* 310 311
= 304 312
all 313
* 274 5
* 315 315
* 316 1
* 274 317
* 310 291
= 318 319
all 320
all 321
* 315 293
* 274 323
* 310 294
= 324 325
all 326
all 327
* 310 117
* 310 17
+ 329 330
* 310 5
+ 331 332
+ 333 1
+ 117 17
+ 335 5
* 310 336
+ 1 337
= 334 338
all 339
all 340
all 341
all 342
+ 315 1
* 344 344
* 345 344
* 274 289
+ 347 291
+ 348 294
* 310 349
+ 297 350
= 346 351
all 352
all 353
= 302 5
imp 355 89
all 356
imp 357 89
imp 358 89
* 17 17
* 360 17
+ 361 332
* 310 1
+ 51 363
= 362 364
imp 365 89
all 366
imp 367 89
imp 368 89
all 369
imp 370 89
imp 371 89
+ 309 363
= 362 373
imp 374 89
all 375
imp 376 89
imp 377 89
all 378
imp 379 89
imp 372 380
imp 359 381
all 382
= 221 17
imp 384 89
all 385
imp 386 89
= 221 69
imp 388 89
all 389
imp 390 89
imp 225 391
imp 387 392
all 393
all 394
= 5 0
imp 396 89
imp 397 196
imp 88 398
all 399
all 400
v n5
* 402 5
+ 132 403
* 402 1
+ 117 405
= 404 406
imp 407 89
all 408
imp 409 89
imp 410 89
all 411
imp 412 89
+ 117 403
+ 17 405
= 414 415
imp 416 89
all 417
imp 418 89
imp 419 89
all 420
imp 421 89
= 404 415
imp 423 89
all 424
imp 425 89
imp 426 89
all 427
imp 428 89
imp 422 429
imp 413 430
all 431
all 432
all 433
all 434
* 132 5
+ 117 436
* 132 1
+ 17 438
= 437 439
imp 440 89
all 441
imp 442 89
imp 443 89
all 444
imp 445 89
+ 17 436
+ 117 438
= 447 448
imp 449 89
all 450
imp 451 89
imp 452 89
all 453
imp 454 89
imp 446 455
all 456
all 457
all 458
+ 17 69
+ 0 70
= 460 461
imp 462 89
all 463
imp 464 89
imp 465 89
all 466
imp 467 89
all 468
+ 138 403
+ 335 405
= 470 471
imp 472 89
all 473
imp 474 89
imp 475 89
all 476
imp 477 89
imp 413 478
all 479
all 480
all 481
all 482
= 302 18
imp 484 89
all 485
imp 486 89
imp 487 89
* 117 117
+ 489 360
* 490 117
* 17 117
* 117 17
+ 492 493
* 494 17
+ 491 495
+ 496 332
* 494 117
* 490 17
+ 498 499
+ 500 51
+ 501 363
= 497 502
imp 503 89
all 504
imp 505 89
imp 506 89
all 507
imp 508 89
imp 509 89
+ 500 309
+ 511 363
= 497 512
imp 513 89
all 514
imp 515 89
imp 516 89
all 517
imp 518 89
imp 510 519
imp 488 520
imp 88 521
all 522
all 523
* 117 1
= 525 17
imp 526 89
all 527
imp 528 89
= 525 69
imp 530 89
all 531
imp 532 89
imp 529 533
all 534
all 535
all 536
* 493 5
= 302 538
imp 539 89
all 540
imp 541 89
imp 542 89
= 302 117
imp 544 89
all 545
imp 546 89
imp 547 89
= 302 17
imp 549 89
all 550
imp 551 89
imp 552 89
imp 359 89
imp 553 554
imp 555 89
imp 556 89
imp 548 557
imp 558 89
imp 543 559
all 560
all 561
all 562
= 25 69
imp 564 89
all 565
imp 566 89
imp 225 567
all 568
all 569
= 70 5
imp 571 89
all 572
imp 573 89
imp 197 113
imp 574 575
all 576
all 577
= 8 0
imp 579 89
all 580
imp 581 89
imp 582 196
all 583
= 525 18
imp 585 89
all 586
imp 587 89
= 525 5
imp 589 89
all 590
imp 591 89
imp 588 592
imp 529 593
all 594
all 595
all 596
imp 588 529
imp 592 598
all 599
all 600
all 601
+ 17 153
+ 0 525
= 603 604
imp 605 89
all 606
imp 607 89
imp 608 89
all 609
imp 610 89
imp 611 574
all 612
all 613
+ 17 132
+ 615 403
+ 17 117
+ 617 405
= 616 618
imp 619 89
all 620
imp 621 89
imp 622 89
all 623
imp 624 89
imp 625 413
all 626
all 627
all 628
all 629
imp 413 625
all 631
all 632
all 633
all 634
imp 574 611
all 636
all 637
+ 335 438
= 437 639
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 592
imp 592 646
imp 648 89
imp 647 649
imp 650 89
all 651
all 652
all 653
+ 617 1
= 655 5
imp 656 89
all 657
imp 658 89
imp 191 659
imp 446 660
all 661
all 662
all 663
= 7 17
imp 665 89
all 666
imp 667 89
imp 205 668
all 669
all 670
+ 5 117
= 174 672
imp 673 89
all 674
imp 675 89
imp 676 113
imp 446 677
all 678
all 679
all 680
= 174 117
imp 682 89
all 683
imp 684 89
imp 255 109
imp 685 686
imp 446 687
all 688
all 689
all 690
+ 309 309
+ 692 332
= 693 373
imp 694 89
all 695
imp 696 89
imp 697 89
all 698
imp 699 89
imp 700 89
v n6
* 702 5
+ 402 703
* 702 1
+ 132 705
= 704 706
imp 707 89
all 708
imp 709 89
imp 710 89
all 711
imp 712 89
+ 117 703
+ 17 705
= 714 715
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
+ 402 117
+ 723 703
+ 138 705
= 724 725
imp 726 89
all 727
imp 728 89
imp 729 89
all 730
imp 731 89
imp 722 732
imp 713 733
all 734
all 735
all 736
all 737
all 738
v n10
+ 740 332
v n9
+ 742 132
+ 743 363
= 741 744
imp 745 89
all 746
imp 747 89
imp 748 89
all 749
imp 750 89
v n8
+ 752 332
v n7
+ 754 117
+ 755 363
= 753 756
imp 757 89
all 758
imp 759 89
imp 760 89
all 761
imp 762 89
+ 702 332
+ 402 17
+ 765 363
= 764 766
imp 767 89
all 768
imp 769 89
imp 770 89
all 771
imp 772 89
+ 752 702
+ 774 117
+ 754 402
+ 776 132
= 775 777
+ 132 117
+ 779 332
+ 17 363
= 780 781
imp 782 89
all 783
imp 784 89
imp 785 89
all 786
imp 787 89
imp 778 788
imp 773 789
imp 763 790
imp 751 791
all 792
all 793
all 794
all 795
all 796
all 797
all 798
all 799
all 800
= 693 364
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
+ 309 51
+ 810 332
= 811 373
imp 812 89
all 813
imp 814 89
imp 815 89
all 816
imp 817 89
imp 818 89
= 811 364
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 826 89
+ 51 309
+ 828 332
= 829 373
imp 830 89
all 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
= 829 364
imp 838 89
all 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
+ 51 51
+ 846 332
= 847 373
imp 848 89
all 849
imp 850 89
imp 851 89
all 852
imp 853 89
imp 854 89
= 847 364
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
* 402 132
= 864 0
= 493 0
+ 702 402
* 867 779
* 868 18
= 302 869
imp 870 89
all 871
imp 872 89
imp 873 89
* 402 402
* 132 132
+ 875 876
* 877 402
* 132 402
+ 879 864
* 880 132
+ 878 881
+ 882 496
+ 64 59
* 884 5
+ 288 293
* 886 1
+ 885 887
+ 883 888
* 880 402
* 877 132
+ 890 891
+ 892 500
* 886 5
* 884 1
+ 894 895
+ 893 896
= 889 897
imp 898 89
imp 874 899
imp 88 900
imp 866 901
imp 865 902
all 903
all 904
all 905
all 906
all 907
all 908
imp 909 89
imp 524 910
imp 911 89
hyp
mp 383 913 913
mp 524 913 913
mp 909 915 913
intro 916
mp 912 914 917
intro 918
intro 919
= 302 867
imp 921 89
all 922
imp 923 89
imp 924 89
= 302 779
imp 926 89
all 927
imp 928 89
imp 929 89
imp 488 89
imp 930 931
imp 932 89
imp 933 89
imp 925 934
imp 935 89
* 754 754
* 702 702
+ 937 938
* 939 754
* 702 754
* 754 702
+ 941 942
* 943 702
+ 940 944
+ 945 332
* 943 754
* 939 702
+ 947 948
+ 949 51
+ 950 363
= 946 951
imp 952 89
all 953
imp 954 89
imp 955 89
all 956
imp 957 89
imp 958 89
+ 949 309
+ 960 363
= 946 961
imp 962 89
all 963
imp 964 89
imp 965 89
all 966
imp 967 89
imp 959 968
+ 882 332
+ 892 51
+ 971 363
= 970 972
imp 973 89
all 974
imp 975 89
imp 976 89
all 977
imp 978 89
imp 979 89
+ 892 309
+ 981 363
= 970 982
imp 983 89
all 984
imp 985 89
imp 986 89
all 987
imp 988 89
imp 980 989
* 752 752
+ 991 937
* 992 752
* 754 752
* 752 754
+ 994 995
* 996 754
+ 993 997
+ 998 332
* 996 752
* 992 754
+ 1000 1001
+ 1002 309
+ 1003 363
= 999 1004
imp 1005 89
all 1006
imp 1007 89
imp 1008 89
all 1009
imp 1010 89
+ 938 875
* 1012 702
* 402 702
* 702 402
+ 1014 1015
* 1016 402
+ 1013 1017
+ 1018 332
* 1016 702
* 1012 402
+ 1020 1021
+ 1022 309
+ 1023 363
= 1019 1024
imp 1025 89
all 1026
imp 1027 89
imp 1028 89
all 1029
imp 1030 89
+ 876 489
* 1032 132
* 117 132
* 132 117
+ 1034 1035
* 1036 117
+ 1033 1037
+ 1038 332
* 1036 132
* 1032 117
+ 1040 1041
+ 1042 17
+ 1043 363
= 1039 1044
imp 1045 89
all 1046
imp 1047 89
imp 1048 89
all 1049
imp 1050 89
+ 1018 1038
* 5 17
+ 1053 69
* 1054 17
+ 360 288
* 1056 5
+ 1055 1057
+ 1052 1058
+ 1022 1042
* 1056 17
* 1054 5
+ 1061 1062
+ 1060 1063
= 1059 1064
= 693 781
imp 1066 89
all 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1065 1072
imp 1051 1073
imp 1031 1074
imp 1011 1075
* 742 742
+ 1077 991
* 1078 742
* 752 742
* 742 752
+ 1080 1081
* 1082 752
+ 1079 1083
+ 1084 332
* 1082 742
* 1078 752
+ 1086 1087
+ 1088 309
+ 1089 363
= 1085 1090
imp 1091 89
all 1092
imp 1093 89
imp 1094 89
all 1095
imp 1096 89
+ 949 117
+ 1098 363
= 946 1099
imp 1100 89
all 1101
imp 1102 89
imp 1103 89
all 1104
imp 1105 89
+ 892 17
+ 1107 363
= 970 1108
imp 1109 89
all 1110
imp 1111 89
imp 1112 89
all 1113
imp 1114 89
+ 945 882
+ 1116 500
+ 949 892
+ 1118 496
= 1117 1119
+ 309 117
+ 1121 332
= 1122 781
imp 1123 89
all 1124
imp 1125 89
imp 1126 89
all 1127
imp 1128 89
imp 1120 1129
imp 1115 1130
imp 1106 1131
imp 1097 1132
all 1133
* 740 740
+ 1135 1077
* 1136 740
* 742 740
* 740 742
+ 1138 1139
* 1140 742
+ 1137 1141
+ 1142 332
* 1140 740
* 1136 742
+ 1144 1145
+ 1146 132
+ 1147 363
= 1143 1148
imp 1149 89
all 1150
imp 1151 89
imp 1152 89
all 1153
imp 1154 89
+ 1002 117
+ 1156 363
= 999 1157
imp 1158 89
all 1159
imp 1160 89
imp 1161 89
all 1162
imp 1163 89
+ 1022 17
+ 1165 363
= 1019 1166
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
+ 998 1018
+ 1174 1042
+ 1002 1022
+ 1176 1038
= 1175 1177
imp 1178 788
imp 1173 1179
imp 1164 1180
imp 1155 1181
all 1182
all 1183
v n11
* 1185 1185
+ 1186 1135
* 1187 1185
* 740 1185
* 1185 740
+ 1189 1190
* 1191 740
+ 1188 1192
+ 1193 332
* 1191 1185
* 1187 740
+ 1195 1196
+ 1197 132
+ 1198 363
= 1194 1199
imp 1200 89
all 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
+ 1088 117
+ 1207 363
= 1085 1208
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
= 946 766
imp 1216 89
all 1217
imp 1218 89
imp 1219 89
all 1220
imp 1221 89
+ 1084 945
+ 1223 117
+ 1088 949
+ 1225 882
= 1224 1226
imp 1227 788
imp 1222 1228
imp 1215 1229
imp 1206 1230
all 1231
all 1232
all 1233
v n12
* 1235 1235
+ 1236 1186
* 1237 1235
* 1185 1235
* 1235 1185
+ 1239 1240
* 1241 1185
+ 1238 1242
+ 1243 332
* 1241 1235
* 1237 1185
+ 1245 1246
+ 1247 132
+ 1248 363
= 1244 1249
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
+ 1146 117
+ 1257 363
= 1143 1258
imp 1259 89
all 1260
imp 1261 89
imp 1262 89
all 1263
imp 1264 89
+ 1142 998
+ 1266 117
+ 1146 1002
+ 1268 132
= 1267 1269
imp 1270 788
imp 773 1271
imp 1265 1272
imp 1256 1273
all 1274
all 1275
all 1276
all 1277
v n13
* 1279 1279
+ 1280 1236
* 1281 1279
* 1235 1279
* 1279 1235
+ 1283 1284
* 1285 1235
+ 1282 1286
+ 1287 332
* 1285 1279
* 1281 1235
+ 1289 1290
+ 1291 132
+ 1292 363
= 1288 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
all 1298
imp 1299 89
= 1194 756
imp 1301 89
all 1302
imp 1303 89
imp 1304 89
all 1305
imp 1306 89
+ 1193 1084
+ 1308 117
+ 1197 402
+ 1310 132
= 1309 1311
imp 1312 788
imp 773 1313
imp 1307 1314
imp 1300 1315
all 1316
all 1317
all 1318
all 1319
all 1320
v n14
* 1322 1322
+ 1323 1280
* 1324 1322
* 1279 1322
* 1322 1279
+ 1326 1327
* 1328 1279
+ 1325 1329
+ 1330 332
* 1328 1322
* 1324 1279
+ 1332 1333
+ 1334 132
+ 1335 363
= 1331 1336
imp 1337 89
all 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
+ 1243 702
+ 1344 117
+ 1247 402
+ 1346 132
= 1345 1347
imp 1348 788
imp 773 1349
imp 763 1350
imp 1343 1351
all 1352
all 1353
all 1354
all 1355
all 1356
all 1357
v n15
* 1359 1359
+ 1360 1323
* 1361 1359
* 1322 1359
* 1359 1322
+ 1363 1364
* 1365 1322
+ 1362 1366
+ 1367 332
= 1368 744
imp 1369 89
all 1370
imp 1371 89
imp 1372 89
all 1373
imp 1374 89
+ 1287 702
+ 1376 117
= 1377 777
imp 1378 788
imp 773 1379
imp 763 1380
imp 1375 1381
all 1382
all 1383
all 1384
all 1385
all 1386
all 1387
all 1388
spec 800 882 913
spec 1389 892 1390
spec 1358 496 1391
spec 1321 500 1392
spec 1278 896 1393
spec 1234 888 1394
spec 1184 309 1395
spec 1134 309 1396
spec 1076 309 1397
mp 968 1398 913
mp 989 1399 913
mp 519 1400 913
mp 898 1401 913
mp 700 913 1402
intro 1403
mp 510 913 913
mp 519 1404 1405
mp 89 913 1406
intro 1407
spec 1076 51 1397
mp 968 1409 913
mp 989 1410 913
mp 509 1411 913
mp 898 1412 913
mp 808 913 1413
mp 89 913 1414
intro 1415
mp 510 1408 1416
intro 1417
dne 1418
intro 1419
= 70 0
= 302 140
imp 1422 89
all 1423
imp 1424 89
imp 1425 89
+ 876 360
* 1427 132
* 17 132
+ 1429 151
* 1430 17
+ 1428 1431
+ 1432 332
* 1430 132
* 1427 17
+ 1434 1435
+ 1436 51
+ 1437 363
= 1433 1438
imp 1439 89
all 1440
imp 1441 89
imp 1442 89
all 1443
imp 1444 89
imp 1445 89
+ 1436 309
+ 1447 363
= 1433 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1446 1455
imp 1426 1456
imp 1421 1457
spec 523 5 913
spec 1458 1 1459
mp 88 1460 913
mp 488 1461 913
mp 520 1420 1462
intro 1463
mp 980 913 913
mp 989 1464 1465
mp 89 913 1466
intro 1467
+ 1022 51
+ 1469 363
= 1019 1470
imp 1471 89
all 1472
imp 1473 89
imp 1474 89
all 1475
imp 1476 89
= 811 781
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1065 1484
imp 1051 1485
imp 1477 1486
imp 1011 1487
spec 1134 51 1396
spec 1488 309 1489
mp 968 1490 913
mp 979 1491 913
mp 519 1492 913
mp 898 1493 913
mp 818 913 1494
intro 1495
mp 519 1496 1405
mp 89 913 1497
intro 1498
spec 1488 51 1489
mp 968 1500 913
mp 979 1501 913
mp 509 1502 913
mp 898 1503 913
mp 826 913 1504
mp 89 913 1505
intro 1506
mp 510 1499 1507
intro 1508
dne 1509
intro 1510
mp 520 1511 1462
mp 89 913 1512
intro 1513
mp 980 1468 1514
intro 1515
dne 1516
intro 1517
= 438 0
+ 402 5
= 302 1520
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
+ 938 360
* 1526 702
* 17 702
* 702 17
+ 1528 1529
* 1530 17
+ 1527 1531
+ 1532 332
* 1530 702
* 1526 17
+ 1534 1535
+ 1536 51
+ 1537 363
= 1533 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
all 1543
imp 1544 89
imp 1545 89
+ 1536 309
+ 1547 363
= 1533 1548
imp 1549 89
all 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1546 1555
imp 1525 1556
imp 1519 1557
spec 523 117 913
spec 1558 17 1559
mp 866 1560 913
mp 930 1561 913
mp 990 1518 1562
intro 1563
mp 959 913 913
mp 968 1564 1565
mp 89 913 1566
intro 1567
+ 1002 51
+ 1569 363
= 999 1570
imp 1571 89
all 1572
imp 1573 89
imp 1574 89
all 1575
imp 1576 89
= 829 781
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1065 1584
imp 1051 1585
imp 1031 1586
imp 1577 1587
+ 1088 51
+ 1589 363
= 1085 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
all 1595
imp 1596 89
+ 51 117
+ 1598 332
= 1599 781
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1120 1606
imp 1115 1607
imp 1106 1608
imp 1597 1609
all 1610
spec 1184 51 1395
spec 1611 309 1612
spec 1588 309 1613
mp 958 1614 913
mp 989 1615 913
mp 519 1616 913
mp 898 1617 913
mp 836 913 1618
intro 1619
mp 519 1620 1405
mp 89 913 1621
intro 1622
spec 1588 51 1613
mp 958 1624 913
mp 989 1625 913
mp 509 1626 913
mp 898 1627 913
mp 844 913 1628
mp 89 913 1629
intro 1630
mp 510 1623 1631
intro 1632
dne 1633
intro 1634
mp 520 1635 1462
intro 1636
mp 989 1637 1465
mp 89 913 1638
intro 1639
= 847 781
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1065 1647
imp 1051 1648
imp 1477 1649
imp 1577 1650
spec 1611 51 1612
spec 1651 309 1652
mp 958 1653 913
mp 979 1654 913
mp 519 1655 913
mp 898 1656 913
mp 854 913 1657
intro 1658
mp 519 1659 1405
mp 89 913 1660
intro 1661
spec 1651 51 1652
mp 958 1663 913
mp 979 1664 913
mp 509 1665 913
mp 898 1666 913
mp 862 913 1667
mp 89 913 1668
intro 1669
mp 510 1662 1670
intro 1671
dne 1672
intro 1673
mp 520 1674 1462
mp 89 913 1675
intro 1676
mp 980 1640 1677
intro 1678
dne 1679
intro 1680
mp 990 1681 1562
mp 89 913 1682
intro 1683
mp 959 1568 1684
intro 1685
dne 1686
intro 1687
= 705 0
+ 754 5
= 302 1690
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
+ 991 360
* 1696 752
* 17 752
* 752 17
+ 1698 1699
* 1700 17
+ 1697 1701
+ 1702 332
* 1700 752
* 1696 17
+ 1704 1705
+ 1706 51
+ 1707 363
= 1703 1708
imp 1709 89
all 1710
imp 1711 89
imp 1712 89
all 1713
imp 1714 89
imp 1715 89
+ 1706 309
+ 1717 363
= 1703 1718
imp 1719 89
all 1720
imp 1721 89
imp 1722 89
all 1723
imp 1724 89
imp 1716 1725
imp 1695 1726
imp 1689 1727
spec 523 402 913
spec 1728 132 1729
mp 865 1730 913
mp 925 1731 913
mp 969 1688 1732
intro 1733
mp 488 913 913
intro 1735
intro 1736
mp 932 913 1737
intro 1738
dne 1739
mp 488 1734 1740
intro 1741
mp 930 913 913
intro 1743
intro 1744
mp 932 913 1745
intro 1746
dne 1747
mp 930 1742 1748
intro 1749
mp 933 913 913
intro 1751
intro 1752
mp 935 913 1753
intro 1754
dne 1755
mp 933 1750 1756
intro 1757
mp 925 913 913
intro 1759
intro 1760
mp 935 913 1761
intro 1762
dne 1763
mp 925 1758 1764
intro 1765
+ 754 702
+ 402 132
* 1767 1768
* 1769 5
= 302 1770
imp 1771 89
all 1772
imp 1773 89
imp 1774 89
= 302 1767
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
= 302 1768
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
imp 1785 554
imp 1786 89
imp 1787 89
imp 1780 1788
imp 1789 89
imp 1775 1790
+ 752 754
* 1792 17
* 1793 5
= 302 1794
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
= 302 1792
imp 1800 89
all 1801
imp 1802 89
imp 1803 89
imp 1804 557
imp 1805 89
imp 1799 1806
all 1807
spec 562 1768 913
spec 1808 335 1809
spec 1791 8 1810
mp 874 1811 913
mp 936 1766 1812
intro 1813
intro 1814
intro 1815
intro 1816
intro 1817
gen 1818
gen 1819
gen 1820
gen 1821
gen 1822
gen 1823
mp 909 920 1824
intro 1825
= 51 273
+ 273 1
= 1828 273
imp 1829 89
all 1830
imp 1831 89
= 1828 5
imp 1833 89
all 1834
imp 1835 89
= 51 1
imp 1837 89
imp 1836 1838
spec 194 51 913
spec 1839 273 1840
+ 273 0
= 1842 273
spec 1830 0 913
= 1842 1
= 1 846
= 846 1
+ 51 0
s 1848
= 1849 198
add0 51
law 1851
refl 1849
law 1853
subst 1850 1848 51 1852 1854
addS 51 0
law 1856
subst 1847 1849 273 1855 1857
refl 846
law 1859
subst 1846 846 273 1858 1860
refl 273
law 1862
subst 281 273 846 1861 1863
+ 846 0
add0 846
law 1866
+ 1 0
= 1842 1868
refl 1842
law 1870
subst 1869 273 846 1861 1871
subst 1845 1865 846 1867 1872
subst 1845 846 273 1864 1873
mp 1843 1844 1874
intro 1875
mp 1832 1841 1876
= 1828 310
imp 1878 89
all 1879
imp 1880 89
+ 274 1
= 1882 310
imp 1883 89
all 1884
imp 1885 89
+ 273 332
= 1887 364
imp 1888 89
all 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
= 1887 781
imp 1895 89
all 1896
imp 1897 89
imp 1898 89
all 1899
imp 1900 89
= 7 310
imp 1902 89
all 1903
imp 1904 89
= 273 1
imp 1905 1906
imp 1886 1907
imp 1901 1908
+ 117 332
= 1910 781
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
all 1915
imp 1916 89
= 174 310
imp 1918 89
all 1919
imp 1920 89
imp 1905 109
imp 1921 1922
imp 1917 1923
all 1924
spec 690 310 913
spec 1925 273 1926
spec 1909 51 1927
+ 846 363
= 1887 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
imp 1647 1901
imp 1936 1937
+ 117 363
= 1887 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 1917 1901
imp 1946 1947
all 1948
+ 132 332
= 1950 1939
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
= 1950 781
imp 1958 89
all 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1917 1964
imp 1957 1965
all 1966
all 1967
spec 434 310 913
spec 1968 273 1969
spec 1949 846 1970
spec 1938 51 1971
+ 273 363
= 847 1973
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
+ 17 332
= 1981 1929
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
all 1986
imp 1987 89
imp 1647 1988
= 1981 1939
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1917 1996
all 1997
spec 458 310 913
spec 1998 846 1999
spec 1989 273 2000
* 310 0
+ 846 2002
= 2003 1973
imp 2004 89
all 2005
imp 2006 89
spec 1978 0 913
+ 273 2002
= 2003 2009
spec 2005 0 913
= 2003 1
= 1 2009
= 2009 1
+ 846 1
= 2003 2015
= 2002 1
+ 51 846
+ 51 2018
+ 51 2019
+ 51 2020
+ 51 2021
+ 51 2022
+ 51 2023
* 2024 0
mul0 2024
law 2026
* 1 0
= 2002 2028
= 310 1
+ 2023 51
= 2031 1
+ 2022 51
+ 51 2033
= 2034 221
= 2033 1
+ 2021 51
+ 51 2037
= 2038 221
= 2037 1
+ 2020 51
+ 51 2041
= 2042 221
= 2041 1
+ 2019 51
+ 51 2045
= 2046 221
= 2045 1
+ 2018 51
+ 51 2049
= 2050 221
= 2049 1
+ 846 51
+ 51 2053
= 2054 221
+ 51 221
= 2015 2056
+ 51 5
+ 2058 1
+ 51 8
= 2059 2060
all 2061
spec 23 51 913
spec 2062 51 2063
spec 2057 51 2064
refl 2054
law 2066
subst 2055 2053 2018 2065 2067
+ 2018 1
+ 51 2015
= 2069 2070
spec 2062 846 2063
spec 2071 51 2072
subst 2052 2054 2019 2068 2073
refl 2050
law 2075
subst 2051 2049 2019 2074 2076
+ 2019 1
+ 51 2069
= 2078 2079
spec 2062 2018 2063
spec 2080 51 2081
subst 2048 2050 2020 2077 2082
refl 2046
law 2084
subst 2047 2045 2020 2083 2085
+ 2020 1
+ 51 2078
= 2087 2088
spec 2062 2019 2063
spec 2089 51 2090
subst 2044 2046 2021 2086 2091
refl 2042
law 2093
subst 2043 2041 2021 2092 2094
+ 2021 1
+ 51 2087
= 2096 2097
spec 2062 2020 2063
spec 2098 51 2099
subst 2040 2042 2022 2095 2100
refl 2038
law 2102
subst 2039 2037 2022 2101 2103
+ 2022 1
+ 51 2096
= 2105 2106
spec 2062 2021 2063
spec 2107 51 2108
subst 2036 2038 2023 2104 2109
refl 2034
law 2111
subst 2035 2033 2023 2110 2112
+ 2023 1
+ 51 2105
= 2114 2115
spec 2062 2022 2063
spec 2116 51 2117
subst 2032 2034 2024 2113 2118
s 2023
= 1 2031
+ 2023 0
s 2122
= 2123 198
add0 2023
law 2125
refl 2123
law 2127
subst 2124 2122 2023 2126 2128
addS 2023 0
law 2130
subst 2032 2123 2120 2129 2131
refl 2031
law 2133
subst 2121 2031 2120 2132 2134
= 310 198
= 309 1
s 2022
= 1 2033
+ 2022 0
s 2140
= 2141 198
add0 2022
law 2143
refl 2141
law 2145
subst 2142 2140 2022 2144 2146
addS 2022 0
law 2148
subst 2036 2141 2138 2147 2149
refl 2033
law 2151
subst 2139 2033 2138 2150 2152
= 309 198
= 308 1
s 2021
= 1 2037
+ 2021 0
s 2158
= 2159 198
add0 2021
law 2161
refl 2159
law 2163
subst 2160 2158 2021 2162 2164
addS 2021 0
law 2166
subst 2040 2159 2156 2165 2167
refl 2037
law 2169
subst 2157 2037 2156 2168 2170
= 308 198
= 307 1
s 2020
= 1 2041
+ 2020 0
s 2176
= 2177 198
add0 2020
law 2179
refl 2177
law 2181
subst 2178 2176 2020 2180 2182
addS 2020 0
law 2184
subst 2044 2177 2174 2183 2185
refl 2041
law 2187
subst 2175 2041 2174 2186 2188
= 307 198
= 306 1
s 2019
= 1 2045
+ 2019 0
s 2194
= 2195 198
add0 2019
law 2197
refl 2195
law 2199
subst 2196 2194 2019 2198 2200
addS 2019 0
law 2202
subst 2048 2195 2192 2201 2203
refl 2045
law 2205
subst 2193 2045 2192 2204 2206
= 306 198
= 305 1
s 2018
= 1 2049
+ 2018 0
s 2212
= 2213 198
add0 2018
law 2215
refl 2213
law 2217
subst 2214 2212 2018 2216 2218
addS 2018 0
law 2220
subst 2052 2213 2210 2219 2221
refl 2049
law 2223
subst 2211 2049 2210 2222 2224
= 305 198
= 274 1
s 846
= 1 2053
= 2053 1
s 1865
= 2231 198
refl 2231
law 2233
subst 2232 1865 846 1867 2234
addS 846 0
law 2236
subst 2230 2231 2228 2235 2237
refl 2053
law 2239
subst 2229 2053 2228 2238 2240
= 274 198
refl 274
law 2243
subst 2242 273 846 1861 2244
subst 2227 2228 2053 2241 2245
subst 2227 2053 2018 2065 2246
refl 305
law 2248
subst 2226 274 2018 2247 2249
subst 2209 2210 2049 2225 2250
subst 2209 2049 2019 2074 2251
refl 306
law 2253
subst 2208 305 2019 2252 2254
subst 2191 2192 2045 2207 2255
subst 2191 2045 2020 2083 2256
refl 307
law 2258
subst 2190 306 2020 2257 2259
subst 2173 2174 2041 2189 2260
subst 2173 2041 2021 2092 2261
refl 308
law 2263
subst 2172 307 2021 2262 2264
subst 2155 2156 2037 2171 2265
subst 2155 2037 2022 2101 2266
refl 309
law 2268
subst 2154 308 2022 2267 2269
subst 2137 2138 2033 2153 2270
subst 2137 2033 2023 2110 2271
refl 310
law 2273
subst 2136 309 2023 2272 2274
subst 2030 2120 2031 2135 2275
subst 2030 2031 2024 2119 2276
refl 2002
law 2278
subst 2029 310 2024 2277 2279
subst 2017 2025 0 2027 2280
refl 2003
law 2282
subst 2016 2002 0 2281 2283
+ 1 2002
= 2009 2285
refl 2009
law 2287
subst 2286 273 846 1861 2288
subst 2014 2003 1865 2284 2289
subst 2014 1865 846 1867 2290
subst 2013 2009 846 2291 2288
subst 2012 1865 846 1867 2284
subst 2012 846 2009 2292 2293
mp 2010 2011 2294
intro 2295
mp 2007 2008 2296
intro 2297
mp 1980 2001 2298
mp 1936 1972 2299
mp 862 2300 913
mp 1894 1928 2301
+ 274 307
= 2303 310
spec 1884 307 913
= 2303 1
= 1 310
subst 2307 310 2024 2277 2274
+ 2018 2021
= 2309 1
+ 846 2021
+ 51 2311
= 2312 221
spec 2057 2021 2064
refl 2312
law 2315
subst 2313 2311 2023 2314 2316
spec 2071 2021 2072
subst 2310 2312 2024 2317 2318
+ 2018 307
= 2320 2069
refl 2320
law 2322
subst 2321 307 2021 2262 2323
+ 1 307
= 2303 2325
refl 2303
law 2327
subst 2326 274 2018 2247 2328
subst 2306 2320 2309 2324 2329
subst 2306 2309 2024 2319 2330
subst 2306 2024 310 2308 2331
mp 2304 2305 2332
intro 2333
mp 1886 2302 2334
+ 273 308
= 2336 310
spec 1879 308 913
= 2336 1
+ 846 2022
spec 2057 2022 2064
+ 846 308
= 2342 2015
refl 2342
law 2344
subst 2343 308 2022 2267 2345
+ 1 308
= 2336 2347
refl 2336
law 2349
subst 2348 273 846 1861 2350
subst 2339 2342 2340 2346 2351
subst 2339 2340 2024 2341 2352
subst 2339 2024 310 2308 2353
mp 2337 2338 2354
intro 2355
mp 1881 2335 2356
subst 281 273 51 2357 1863
mp 1827 1877 2358
intro 2359
mp 863 1826 2360
intro 2361
= 273 309
= 1882 309
imp 2364 89
all 2365
imp 2366 89
= 1882 5
imp 2368 89
all 2369
imp 2370 89
imp 1906 89
imp 2371 2372
spec 194 273 913
spec 2373 309 2374
+ 274 306
= 2376 309
spec 2365 306 913
= 2376 1
= 1 309
subst 2380 309 2023 2272 2269
+ 2018 2020
= 2382 1
+ 846 2020
+ 51 2384
= 2385 221
spec 2057 2020 2064
refl 2385
law 2388
subst 2386 2384 2022 2387 2389
spec 2071 2020 2072
subst 2383 2385 2023 2390 2391
+ 2018 306
= 2393 2069
refl 2393
law 2395
subst 2394 306 2020 2257 2396
+ 1 306
= 2376 2398
refl 2376
law 2400
subst 2399 274 2018 2247 2401
subst 2379 2393 2382 2397 2402
subst 2379 2382 2023 2392 2403
subst 2379 2023 309 2381 2404
mp 2377 2378 2405
intro 2406
mp 2367 2375 2407
+ 310 1
= 2409 310
imp 2410 89
all 2411
imp 2412 89
= 1887 373
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
all 2418
imp 2419 89
spec 1909 309 1927
spec 1938 309 1971
mp 1936 2422 2299
mp 854 2423 913
mp 2420 2421 2424
mp 1886 2425 2334
+ 310 0
= 2427 310
spec 2411 0 913
= 2427 1
+ 2024 0
add0 2024
law 2432
= 2427 1868
refl 2427
law 2435
subst 2434 310 2024 2277 2436
subst 2430 2431 2024 2433 2437
subst 2430 2024 310 2308 2438
mp 2428 2429 2439
intro 2440
mp 2413 2426 2441
mp 2363 2408 2442
intro 2443
mp 855 2362 2444
intro 2445
= 0 51
= 221 51
imp 2448 89
all 2449
imp 2450 89
= 0 1
imp 2452 89
imp 225 2453
spec 194 0 913
spec 2454 51 2455
= 1848 51
spec 2449 0 913
mp 2457 2458 1852
intro 2459
mp 2451 2456 2460
= 221 310
imp 2462 89
all 2463
imp 2464 89
+ 0 332
= 2466 364
imp 2467 89
all 2468
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
= 2466 781
imp 2474 89
all 2475
imp 2476 89
imp 2477 89
all 2478
imp 2479 89
imp 1905 2452
imp 2465 2481
imp 2480 2482
spec 1925 0 1926
spec 2483 51 2484
+ 828 363
= 2466 2486
imp 2487 89
all 2488
imp 2489 89
imp 2490 89
all 2491
imp 2492 89
imp 1584 2480
imp 2493 2494
= 2466 1939
imp 2496 89
all 2497
imp 2498 89
imp 2499 89
all 2500
imp 2501 89
imp 1917 2480
imp 2502 2503
all 2504
spec 1968 0 1969
spec 2505 828 2506
spec 2495 51 2507
+ 0 363
= 829 2509
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
= 1981 2486
imp 2517 89
all 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 1584 2523
spec 1998 828 1999
spec 2524 0 2525
+ 828 2002
= 2527 2509
imp 2528 89
all 2529
imp 2530 89
spec 2514 0 913
* 310 51
+ 0 2533
= 2527 2534
spec 2529 51 913
= 2527 1
= 1 2534
= 2534 1
+ 0 2024
spec 3 2024 913
= 2534 2
= 2533 1
* 2024 51
= 2544 1
* 51 51
* 2023 51
+ 2546 2547
= 2548 1
+ 51 2547
= 2550 221
= 2547 1
* 2022 51
+ 2546 2553
= 2554 1
+ 51 2553
= 2556 221
= 2553 1
* 2021 51
+ 2546 2559
= 2560 1
+ 51 2559
= 2562 221
= 2559 1
* 2020 51
+ 2546 2565
= 2566 1
+ 51 2565
= 2568 221
= 2565 1
* 2019 51
+ 2546 2571
= 2572 1
+ 51 2571
= 2574 221
= 2571 1
* 2018 51
+ 2546 2577
= 2578 1
+ 51 2577
= 2580 221
= 2577 1
* 846 51
+ 2546 2583
= 2584 1
+ 51 2583
= 2586 221
= 2583 1
+ 2546 2546
= 2589 1
+ 51 2546
= 2591 221
spec 56 51 913
refl 2591
law 2594
subst 2592 2546 51 2593 2595
+ 1 2546
= 2589 2597
refl 2589
law 2599
subst 2598 2546 51 2593 2600
subst 2590 2591 846 2596 2601
* 846 1
+ 55 55
= 2603 2604
* 2058 1
+ 55 59
= 2606 2607
all 2608
spec 80 51 913
spec 2609 51 2610
spec 2605 51 2611
subst 2588 2589 846 2602 2612
refl 2586
law 2614
subst 2587 2583 846 2613 2615
+ 1 2583
= 2584 2617
refl 2584
law 2619
subst 2618 2546 51 2593 2620
subst 2585 2586 2018 2616 2621
* 2018 1
+ 55 2603
= 2623 2624
spec 2609 846 2610
spec 2625 51 2626
subst 2582 2584 2018 2622 2627
refl 2580
law 2629
subst 2581 2577 2018 2628 2630
+ 1 2577
= 2578 2632
refl 2578
law 2634
subst 2633 2546 51 2593 2635
subst 2579 2580 2019 2631 2636
* 2019 1
+ 55 2623
= 2638 2639
spec 2609 2018 2610
spec 2640 51 2641
subst 2576 2578 2019 2637 2642
refl 2574
law 2644
subst 2575 2571 2019 2643 2645
+ 1 2571
= 2572 2647
refl 2572
law 2649
subst 2648 2546 51 2593 2650
subst 2573 2574 2020 2646 2651
* 2020 1
+ 55 2638
= 2653 2654
spec 2609 2019 2610
spec 2655 51 2656
subst 2570 2572 2020 2652 2657
refl 2568
law 2659
subst 2569 2565 2020 2658 2660
+ 1 2565
= 2566 2662
refl 2566
law 2664
subst 2663 2546 51 2593 2665
subst 2567 2568 2021 2661 2666
* 2021 1
+ 55 2653
= 2668 2669
spec 2609 2020 2610
spec 2670 51 2671
subst 2564 2566 2021 2667 2672
refl 2562
law 2674
subst 2563 2559 2021 2673 2675
+ 1 2559
= 2560 2677
refl 2560
law 2679
subst 2678 2546 51 2593 2680
subst 2561 2562 2022 2676 2681
* 2022 1
+ 55 2668
= 2683 2684
spec 2609 2021 2610
spec 2685 51 2686
subst 2558 2560 2022 2682 2687
refl 2556
law 2689
subst 2557 2553 2022 2688 2690
+ 1 2553
= 2554 2692
refl 2554
law 2694
subst 2693 2546 51 2593 2695
subst 2555 2556 2023 2691 2696
* 2023 1
+ 55 2683
= 2698 2699
spec 2609 2022 2610
spec 2700 51 2701
subst 2552 2554 2023 2697 2702
refl 2550
law 2704
subst 2551 2547 2023 2703 2705
+ 1 2547
= 2548 2707
refl 2548
law 2709
subst 2708 2546 51 2593 2710
subst 2549 2550 2024 2706 2711
* 2024 1
+ 55 2698
= 2713 2714
spec 2609 2023 2610
spec 2715 51 2716
subst 2545 2548 2024 2712 2717
= 2533 52
refl 2533
law 2720
subst 2719 310 2024 2277 2721
subst 2543 2544 2024 2718 2722
refl 2534
law 2724
subst 2542 2533 2024 2723 2725
subst 2539 2540 2024 2541 2726
subst 2538 2534 2024 2727 2725
+ 2024 2002
+ 2024 1
= 2729 2730
refl 2729
law 2732
subst 2731 2002 0 2281 2733
= 2527 2285
= 828 221
refl 828
law 2737
subst 2736 309 2023 2272 2738
refl 2527
law 2740
subst 2735 828 2024 2739 2741
subst 2537 2729 2431 2734 2742
subst 2537 2431 2024 2433 2743
subst 2537 2024 2534 2728 2744
mp 2535 2536 2745
intro 2746
mp 2531 2532 2747
intro 2748
mp 2516 2526 2749
mp 2493 2508 2750
mp 844 2751 913
mp 2473 2485 2752
= 828 310
spec 2463 309 913
= 828 1
subst 2756 2024 310 2308 2739
mp 2754 2755 2757
intro 2758
mp 2465 2753 2759
mp 1881 2760 2356
mp 2447 2461 2761
intro 2762
mp 845 2446 2763
intro 2764
= 0 309
= 221 309
imp 2767 89
all 2768
imp 2769 89
spec 2454 309 2455
+ 51 308
= 2772 309
spec 2768 308 913
= 2772 1
= 2772 221
refl 2772
law 2777
subst 2776 308 2022 2267 2778
subst 2775 2023 309 2381 2779
mp 2773 2774 2780
intro 2781
mp 2770 2771 2782
= 2466 373
imp 2784 89
all 2785
imp 2786 89
imp 2787 89
all 2788
imp 2789 89
spec 2483 309 2484
spec 2495 309 2507
mp 2493 2792 2750
mp 836 2793 913
mp 2790 2791 2794
mp 2465 2795 2759
mp 2413 2796 2441
mp 2766 2783 2797
intro 2798
mp 837 2765 2799
intro 2800
+ 810 363
= 2466 2802
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 1484 2480
imp 2809 2810
spec 2505 810 2506
spec 2811 51 2812
= 811 2509
imp 2814 89
all 2815
imp 2816 89
imp 2817 89
all 2818
imp 2819 89
= 1981 2802
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 1484 2827
spec 1998 810 1999
spec 2828 0 2829
+ 810 2002
= 2831 2509
imp 2832 89
all 2833
imp 2834 89
spec 2818 0 913
= 2831 2534
spec 2833 51 913
= 2831 1
= 2831 2285
= 810 1
+ 1 51
= 810 2842
refl 810
law 2844
subst 2843 309 2023 2272 2845
subst 2841 2031 2024 2119 2846
refl 2831
law 2848
subst 2840 810 2024 2847 2849
subst 2839 2729 2431 2734 2850
subst 2839 2431 2024 2433 2851
subst 2839 2024 2534 2728 2852
mp 2837 2838 2853
intro 2854
mp 2835 2836 2855
intro 2856
mp 2820 2830 2857
mp 2809 2813 2858
mp 826 2859 913
mp 2473 2485 2860
mp 2465 2861 2759
mp 1881 2862 2356
mp 2447 2461 2863
intro 2864
mp 827 2801 2865
intro 2866
spec 2811 309 2812
mp 2809 2868 2858
mp 818 2869 913
mp 2790 2791 2870
mp 2465 2871 2759
mp 2413 2872 2441
mp 2766 2783 2873
intro 2874
mp 819 2867 2875
intro 2876
= 51 308
= 1828 308
imp 2879 89
all 2880
imp 2881 89
spec 1839 308 1840
+ 273 306
= 2884 308
spec 2880 306 913
= 2884 1
= 1 308
subst 2888 308 2022 2267 2264
+ 846 306
= 2890 2015
refl 2890
law 2892
subst 2891 306 2020 2257 2893
= 2884 2398
refl 2884
law 2896
subst 2895 273 846 1861 2897
subst 2887 2890 2384 2894 2898
subst 2887 2384 2022 2387 2899
subst 2887 2022 308 2889 2900
mp 2885 2886 2901
intro 2902
mp 2882 2883 2903
+ 309 1
= 2905 310
imp 2906 89
all 2907
imp 2908 89
+ 308 332
= 2910 364
imp 2911 89
all 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
= 2910 781
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 1905 2155
imp 2909 2925
imp 2924 2926
spec 1925 308 1926
spec 2927 51 2928
+ 692 363
= 2910 2930
imp 2931 89
all 2932
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 1072 2924
imp 2937 2938
= 2910 1939
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 1917 2924
imp 2946 2947
all 2948
spec 1968 308 1969
spec 2949 692 2950
spec 2939 51 2951
+ 308 363
= 693 2953
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
= 1981 2930
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 1072 2967
spec 1998 692 1999
spec 2968 308 2969
+ 692 2002
= 2971 2953
imp 2972 89
all 2973
imp 2974 89
spec 2958 0 913
+ 308 2533
= 2971 2977
spec 2973 51 913
= 2971 1
+ 51 2024
+ 51 2981
+ 51 2982
+ 51 2983
+ 51 2984
+ 51 2985
+ 51 2986
= 1 2977
= 2977 1
+ 2022 2024
= 2990 1
+ 2021 2024
+ 51 2992
= 2993 221
= 2992 1
+ 2020 2024
+ 51 2996
= 2997 221
= 2996 1
+ 2019 2024
+ 51 3000
= 3001 221
= 3000 1
+ 2018 2024
+ 51 3004
= 3005 221
= 3004 1
+ 846 2024
+ 51 3008
= 3009 221
spec 2057 2024 2064
refl 3009
law 3012
subst 3010 3008 2982 3011 3013
spec 2071 2024 2072
subst 3007 3009 2983 3014 3015
refl 3005
law 3017
subst 3006 3004 2983 3016 3018
spec 2080 2024 2081
subst 3003 3005 2984 3019 3020
refl 3001
law 3022
subst 3002 3000 2984 3021 3023
spec 2089 2024 2090
subst 2999 3001 2985 3024 3025
refl 2997
law 3027
subst 2998 2996 2985 3026 3028
spec 2098 2024 2099
subst 2995 2997 2986 3029 3030
refl 2993
law 3032
subst 2994 2992 2986 3031 3033
spec 2107 2024 2108
subst 2991 2993 2987 3034 3035
+ 2022 2533
= 3037 2105
refl 3037
law 3039
subst 3038 2533 2024 2723 3040
+ 1 2533
= 2977 3042
refl 2977
law 3044
subst 3043 308 2022 2267 3045
subst 2989 3037 2990 3041 3046
subst 2989 2990 2987 3036 3047
subst 2988 2977 2987 3048 3045
+ 2987 0
add0 2987
law 3051
+ 2987 2002
+ 2987 1
= 3053 3054
refl 3053
law 3056
subst 3055 2002 0 2281 3057
= 2971 2285
= 692 1
+ 2023 2023
= 3061 1
+ 2022 2023
+ 51 3063
= 3064 221
= 3063 1
+ 2021 2023
+ 51 3067
= 3068 221
= 3067 1
+ 2020 2023
+ 51 3071
= 3072 221
= 3071 1
+ 2019 2023
+ 51 3075
= 3076 221
= 3075 1
+ 2018 2023
+ 51 3079
= 3080 221
= 3079 1
+ 846 2023
+ 51 3083
= 3084 221
spec 2057 2023 2064
refl 3084
law 3087
subst 3085 3083 2981 3086 3088
spec 2071 2023 2072
subst 3082 3084 2982 3089 3090
refl 3080
law 3092
subst 3081 3079 2982 3091 3093
spec 2080 2023 2081
subst 3078 3080 2983 3094 3095
refl 3076
law 3097
subst 3077 3075 2983 3096 3098
spec 2089 2023 2090
subst 3074 3076 2984 3099 3100
refl 3072
law 3102
subst 3073 3071 2984 3101 3103
spec 2098 2023 2099
subst 3070 3072 2985 3104 3105
refl 3068
law 3107
subst 3069 3067 2985 3106 3108
spec 2107 2023 2108
subst 3066 3068 2986 3109 3110
refl 3064
law 3112
subst 3065 3063 2986 3111 3113
spec 2116 2023 2117
subst 3062 3064 2987 3114 3115
+ 2023 309
= 3117 2114
refl 3117
law 3119
subst 3118 309 2023 2272 3120
+ 1 309
= 692 3122
refl 692
law 3124
subst 3123 309 2023 2272 3125
subst 3060 3117 3061 3121 3126
subst 3060 3061 2987 3116 3127
refl 2971
law 3129
subst 3059 692 2987 3128 3130
subst 2980 3053 3050 3058 3131
subst 2980 3050 2987 3052 3132
subst 2980 2987 2977 3049 3133
mp 2978 2979 3134
intro 3135
mp 2975 2976 3136
intro 3137
mp 2960 2970 3138
mp 2937 2952 3139
mp 808 3140 913
mp 2917 2929 3141
= 810 310
spec 2907 51 913
subst 2841 2024 310 2308 2847
mp 3143 3144 3145
intro 3146
mp 2909 3142 3147
mp 1881 3148 2356
subst 2888 308 51 3149 2264
mp 2878 2904 3150
intro 3151
mp 809 2877 3152
intro 3153
+ 742 754
+ 3155 402
+ 3156 779
+ 3157 332
+ 3156 17
+ 3159 363
= 3158 3160
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
+ 17 1768
+ 3168 332
+ 617 363
= 3169 3170
imp 3171 89
all 3172
imp 3173 89
imp 3174 89
all 3175
imp 3176 89
+ 1768 332
= 3178 1939
imp 3179 89
all 3180
imp 3181 89
imp 3182 89
all 3183
imp 3184 89
imp 3177 3185
+ 776 117
+ 17 867
+ 3188 332
= 3189 3170
imp 3190 89
all 3191
imp 3192 89
imp 3193 89
all 3194
imp 3195 89
+ 867 332
= 3197 1939
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3196 3204
all 3205
+ 615 332
= 3207 3170
imp 3208 89
all 3209
imp 3210 89
imp 3211 89
all 3212
imp 3213 89
imp 3214 1957
all 3215
all 3216
spec 629 310 913
spec 3217 18 3218
spec 3206 1 3219
spec 3186 3187 3220
+ 740 752
+ 3222 702
+ 3223 1768
+ 3224 332
= 3225 781
imp 3226 89
all 3227
imp 3228 89
imp 3229 89
all 3230
imp 3231 89
+ 776 118
+ 3187 1
+ 132 5
+ 774 3235
= 3236 1
+ 402 754
+ 117 3238
+ 1 3239
+ 774 132
+ 3241 5
= 1 3242
= 3242 1
+ 3239 1
+ 702 752
+ 132 3246
+ 3247 5
= 3248 1
+ 1 3238
+ 117 3250
+ 132 8
+ 5 133
= 3252 3253
+ 402 8
+ 402 1
+ 5 3256
= 3255 3257
all 3258
spec 34 117 913
spec 3259 1 3260
spec 3254 3238 3261
+ 3238 1
+ 117 3263
+ 3246 5
+ 132 3265
= 3266 133
= 3265 1
+ 1 754
+ 402 3269
+ 702 8
+ 702 1
+ 5 3272
= 3271 3273
+ 754 8
+ 754 1
+ 5 3276
= 3275 3277
all 3278
spec 34 402 913
spec 3279 1 3280
spec 3274 754 3281
+ 402 3276
+ 752 5
+ 702 3284
= 3285 3272
+ 752 1
+ 1 752
= 3287 3288
spec 15 754 913
spec 3289 1 3290
refl 3283
law 3292
subst 3286 3276 3269 3291 3293
+ 3246 1
+ 702 3287
= 3295 3296
+ 1690 1
= 3298 3275
all 3299
spec 23 402 913
spec 3300 754 3301
spec 3297 1 3302
subst 3268 3283 3270 3294 3303
subst 3268 3270 3250 3282 3304
refl 3264
law 3306
subst 3267 3263 3250 3305 3307
+ 3247 1
+ 132 3295
= 3309 3310
+ 1520 1
= 3312 3255
all 3313
spec 23 117 913
spec 3314 3238 3315
spec 3311 1 3316
subst 3249 3264 3251 3308 3317
subst 3249 3251 3240 3262 3318
= 3242 13
= 3241 1
+ 3238 117
+ 3246 132
= 3323 1
+ 117 754
+ 402 3325
+ 702 133
+ 132 3272
= 3327 3328
spec 3279 117 3280
spec 3329 754 3330
+ 402 755
+ 752 132
+ 702 3333
= 3334 3272
spec 3289 117 3290
refl 3332
law 3337
subst 3335 755 3325 3336 3338
spec 3297 117 3302
subst 3324 3332 3326 3339 3340
subst 3324 3326 3239 3331 3341
+ 1 132
= 3241 3343
spec 3289 402 3290
refl 3187
law 3346
subst 3344 776 3238 3345 3347
subst 3321 3322 3239 3342 3348
refl 3234
law 3350
subst 3320 3187 3239 3349 3351
subst 3244 3245 3240 3319 3352
subst 3243 3234 3240 3353 3351
+ 1 117
+ 3238 3355
+ 5 132
+ 3246 3357
= 3358 1
+ 1 3325
+ 402 3360
+ 132 752
+ 5 3362
+ 702 3363
= 3364 1
+ 1 3326
+ 702 3362
+ 5 3367
= 3368 8
refl 3366
law 3370
subst 3369 3326 3239 3331 3371
spec 3274 3325 3281
subst 3365 3366 3240 3372 3373
+ 754 3355
+ 402 3375
+ 752 3357
+ 702 3377
= 3378 3272
= 3377 1
+ 1 755
+ 5 3333
= 3382 8
refl 3381
law 3384
subst 3383 755 3325 3336 3385
+ 752 8
+ 5 3287
= 3387 3388
+ 742 8
+ 742 1
+ 5 3391
= 3390 3392
all 3393
spec 34 754 913
spec 3394 1 3395
spec 3389 117 3396
subst 3380 3381 3360 3386 3397
refl 3376
law 3399
subst 3379 3375 3360 3398 3400
spec 3297 3355 3302
subst 3359 3376 3361 3401 3402
subst 3359 3361 3240 3374 3403
+ 3238 118
+ 3246 3235
= 3406 3295
= 133 3343
spec 15 117 913
spec 3408 1 3409
refl 3405
law 3411
subst 3407 118 3355 3410 3412
+ 1 3235
= 3236 3414
refl 3233
law 3416
subst 3415 776 3238 3345 3417
subst 3237 3405 3356 3413 3418
subst 3237 3356 3240 3404 3419
subst 3237 3240 3234 3354 3420
+ 702 117
+ 3222 3422
+ 3423 363
= 1981 3424
imp 3425 89
all 3426
imp 3427 89
imp 3428 89
all 3429
imp 3430 89
+ 754 17
+ 3432 1520
+ 3433 117
+ 3187 18
+ 752 117
+ 702 17
+ 3436 3437
+ 3438 132
= 3439 1
+ 17 3239
+ 5 3441
+ 3241 335
= 1 3443
= 3443 1
+ 5 17
+ 3239 3446
+ 3247 617
= 3448 1
+ 17 3238
+ 5 3450
+ 117 3451
+ 117 3246
+ 17 3453
+ 132 3454
= 3455 1
+ 117 3450
+ 5 3457
+ 132 3453
+ 17 3459
= 3460 25
+ 132 118
+ 117 133
= 3462 3463
spec 3259 17 3260
spec 3464 3238 3465
refl 3458
law 3467
subst 3461 3457 3441 3466 3468
+ 132 25
+ 17 133
= 3470 3471
spec 3259 5 3260
spec 3472 3450 3473
subst 3456 3458 3442 3469 3474
+ 3238 3446
+ 117 3476
+ 3246 617
+ 132 3478
= 3479 133
= 3478 1
+ 17 754
+ 5 3482
+ 402 3483
+ 117 752
+ 17 3485
+ 702 3486
= 3487 1
+ 402 3482
+ 5 3489
+ 702 3485
+ 17 3491
= 3492 25
+ 702 118
+ 117 3272
= 3494 3495
spec 3279 17 3280
spec 3496 754 3497
refl 3490
law 3499
subst 3493 3489 3450 3498 3500
+ 702 25
+ 17 3272
= 3502 3503
spec 3279 5 3280
spec 3504 3482 3505
subst 3488 3490 3451 3501 3506
+ 754 3446
+ 402 3508
+ 752 617
+ 702 3510
= 3511 3272
= 3510 1
+ 5 3432
+ 17 3436
= 3515 25
spec 3289 17 3290
refl 3514
law 3518
subst 3516 3432 3482 3517 3519
+ 752 25
+ 17 3287
= 3521 3522
spec 3394 5 3395
spec 3523 17 3524
subst 3513 3514 3483 3520 3525
refl 3509
law 3527
subst 3512 3508 3483 3526 3528
spec 3297 3446 3302
subst 3481 3509 3484 3529 3530
subst 3481 3484 3451 3507 3531
refl 3477
law 3533
subst 3480 3476 3451 3532 3534
spec 3311 3446 3316
subst 3449 3477 3452 3535 3536
subst 3449 3452 3442 3475 3537
+ 3239 18
+ 3247 335
= 3540 3309
= 118 3355
spec 15 17 913
spec 3542 5 3543
refl 3539
law 3545
subst 3541 18 3446 3544 3546
+ 1 335
= 3443 3548
refl 3435
law 3550
subst 3549 3187 3239 3349 3551
subst 3445 3539 3447 3547 3552
subst 3445 3447 3442 3538 3553
subst 3444 3435 3442 3554 3551
+ 3451 117
+ 3454 132
= 3557 1
+ 3450 117
+ 5 3559
+ 3453 132
+ 17 3561
= 3562 25
= 3561 1
+ 17 3322
+ 117 3323
= 3566 118
refl 3565
law 3568
subst 3567 3322 3239 3342 3569
+ 3453 1
+ 117 3295
= 3571 3572
+ 3235 1
= 3574 3252
all 3575
spec 23 17 913
spec 3576 3238 3577
spec 3573 117 3578
subst 3564 3565 3441 3570 3579
refl 3560
law 3581
subst 3563 3559 3441 3580 3582
+ 3454 1
+ 17 3571
= 3584 3585
+ 117 8
= 164 3587
all 3588
spec 23 5 913
spec 3589 3450 3590
spec 3586 117 3591
subst 3558 3560 3442 3583 3592
= 3439 3343
= 3438 1
+ 5 402
+ 3482 3596
+ 17 702
+ 3485 3598
= 3599 1
+ 5 3238
+ 17 3601
+ 117 25
+ 17 118
= 3603 3604
all 3254
spec 34 17 913
spec 3606 5 3607
spec 3605 3238 3608
+ 754 3596
+ 17 3610
+ 752 3598
+ 117 3612
= 3613 118
= 3612 1
+ 5 776
+ 17 774
= 3617 25
refl 3616
law 3619
subst 3618 776 3238 3345 3620
spec 3523 402 3524
subst 3615 3616 3601 3621 3622
refl 3611
law 3624
subst 3614 3610 3601 3623 3625
+ 3485 1
+ 117 3287
= 3627 3628
spec 3576 754 3577
spec 3629 3596 3630
subst 3600 3611 3602 3626 3631
subst 3600 3602 3451 3609 3632
+ 3482 1520
+ 3485 3437
= 3635 3627
+ 1 702
= 3272 3637
spec 15 402 913
spec 3638 5 3639
refl 3634
law 3641
subst 3636 1520 3596 3640 3642
+ 1 3437
= 3438 3644
refl 3433
law 3646
subst 3645 3432 3482 3517 3647
subst 3595 3634 3597 3643 3648
subst 3595 3597 3451 3633 3649
refl 3434
law 3651
subst 3594 3433 3451 3650 3652
subst 3440 3556 3442 3593 3653
subst 3440 3442 3435 3555 3654
+ 3222 402
+ 3656 332
+ 3155 765
+ 3658 363
= 3657 3659
imp 3660 89
all 3661
imp 3662 89
imp 3663 89
all 3664
imp 3665 89
+ 743 755
+ 3667 402
+ 3668 332
+ 3656 363
= 3669 3670
imp 3671 89
all 3672
imp 3673 89
imp 3674 89
all 3675
imp 3676 89
+ 740 402
+ 3678 3333
+ 3679 702
+ 3680 332
+ 1185 742
+ 3682 702
+ 3683 363
= 3681 3684
imp 3685 89
all 3686
imp 3687 89
imp 3688 89
all 3689
imp 3690 89
+ 3683 332
= 3692 781
imp 3693 89
all 3694
imp 3695 89
imp 3696 89
all 3697
imp 3698 89
= 3681 781
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3699 3706
imp 3691 3707
+ 1185 702
+ 742 402
+ 3709 3710
+ 3711 754
+ 3712 332
= 3713 1939
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
= 3713 781
imp 3721 89
all 3722
imp 3723 89
imp 3724 89
all 3725
imp 3726 89
imp 1917 3727
imp 3720 3728
all 3729
spec 1968 3434 1969
spec 3730 775 3731
spec 3708 3233 3732
+ 3668 363
= 3657 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
all 3739
imp 3740 89
= 1981 3684
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3699 3748
spec 1998 775 1999
spec 3749 3434 3750
+ 3222 332
+ 3667 363
= 3752 3753
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
+ 3682 332
+ 3679 363
= 3761 3762
imp 3763 89
all 3764
imp 3765 89
imp 3766 89
all 3767
imp 3768 89
+ 3682 17
+ 3770 332
+ 3679 17
+ 3772 363
= 3771 3773
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3769 3780
+ 1235 740
+ 3782 332
= 3783 1939
imp 3784 89
all 3785
imp 3786 89
imp 3787 89
all 3788
imp 3789 89
+ 3782 17
+ 3791 332
+ 335 363
= 3792 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3790 3800
all 3801
+ 138 332
= 3803 3793
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 1957 3810
all 3811
all 3812
spec 482 310 913
spec 3813 774 3814
spec 3802 3433 3815
spec 3781 117 3816
+ 1185 332
+ 3678 363
= 3818 3819
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
all 3824
imp 3825 89
+ 742 332
= 3827 781
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
+ 3678 17
+ 3835 363
= 3761 3836
imp 3837 89
all 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3834 3843
imp 3826 3844
+ 1235 332
+ 3709 363
= 3846 3847
imp 3848 89
all 3849
imp 3850 89
imp 3851 89
all 3852
imp 3853 89
+ 1235 117
+ 3855 332
+ 3709 17
+ 3857 363
= 3856 3858
imp 3859 89
all 3860
imp 3861 89
imp 3862 89
all 3863
imp 3864 89
imp 1917 3865
imp 3854 3866
all 3867
+ 1279 332
+ 132 363
= 3869 3870
imp 3871 89
all 3872
imp 3873 89
imp 3874 89
all 3875
imp 3876 89
+ 1279 117
+ 3878 332
+ 138 363
= 3879 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
all 3885
imp 3886 89
imp 1917 3887
imp 3877 3888
all 3889
all 3890
+ 402 332
= 3892 3870
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
+ 723 332
= 3900 3880
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 1917 3907
imp 3899 3908
all 3909
all 3910
all 3911
spec 738 310 913
spec 3912 752 3913
spec 3891 3432 3914
spec 3868 702 3915
spec 3845 1520 3916
mp 751 3917 913
mp 763 3918 913
mp 3760 3817 3919
mp 3741 3751 3920
mp 3677 3733 3921
+ 3155 132
= 1 3923
refl 775
law 3925
subst 3924 775 777 913 3926
+ 754 332
+ 3422 363
= 3928 3929
imp 3930 89
all 3931
imp 3932 89
imp 3933 89
all 3934
imp 3935 89
+ 3482 332
+ 17 3422
+ 3938 363
= 3937 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 89
all 3944
imp 3945 89
imp 3936 3946
= 753 1939
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
+ 17 752
+ 3955 332
= 3956 3170
imp 3957 89
all 3958
imp 3959 89
imp 3960 89
all 3961
imp 3962 89
imp 3954 3963
all 3964
imp 1957 3214
all 3966
all 3967
spec 634 310 913
spec 3968 132 3969
spec 3965 118 3970
spec 3947 776 3971
mp 773 3972 913
subst 3431 777 775 3927 3973
subst 3699 3233 3233 3417 3974
mp 3666 3922 3975
subst 3431 3434 3435 3655 3976
subst 3232 3233 3234 3421 3977
mp 3167 3221 3978
intro 3979
intro 3980
intro 3981
intro 3982
gen 3983
gen 3984
gen 3985
gen 3986
gen 3987
gen 3988
gen 3989
gen 3990
gen 3991
mp 801 3154 3992
intro 3993
+ 779 703
= 3995 725
imp 3996 89
all 3997
imp 3998 89
imp 3999 89
all 4000
imp 4001 89
+ 779 705
= 724 4003
imp 4004 89
all 4005
imp 4006 89
imp 4007 89
all 4008
imp 4009 89
+ 702 132
* 754 5
+ 4011 4012
* 754 1
+ 1768 4014
= 4013 4015
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
+ 1768 4012
+ 17 4014
= 4023 4024
imp 4025 89
all 4026
imp 4027 89
imp 4028 89
all 4029
imp 4030 89
= 4013 4024
imp 4032 89
all 4033
imp 4034 89
imp 4035 89
all 4036
imp 4037 89
imp 4031 4038
imp 4022 4039
* 752 5
+ 776 4041
* 752 1
+ 117 4043
= 4042 4044
imp 4045 89
all 4046
imp 4047 89
imp 4048 89
all 4049
imp 4050 89
+ 117 4041
+ 17 4043
= 4052 4053
imp 4054 89
all 4055
imp 4056 89
imp 4057 89
all 4058
imp 4059 89
= 4042 4053
imp 4061 89
all 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4060 4067
imp 4051 4068
all 4069
* 742 5
+ 132 4071
* 742 1
+ 117 4073
= 4072 4074
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
+ 117 4071
+ 17 4073
= 4082 4083
imp 4084 89
all 4085
imp 4086 89
imp 4087 89
all 4088
imp 4089 89
= 4072 4083
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4090 4097
imp 4081 4098
all 4099
all 4100
spec 434 132 913
spec 4101 140 4102
spec 4070 18 4103
spec 4040 25 4104
+ 702 4012
+ 402 4014
= 4106 4107
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
+ 3437 4012
+ 765 4014
= 4115 4116
imp 4117 89
all 4118
imp 4119 89
imp 4120 89
all 4121
imp 4122 89
imp 4114 4123
+ 754 4041
= 4125 4044
imp 4126 89
all 4127
imp 4128 89
imp 4129 89
all 4130
imp 4131 89
+ 3432 4041
+ 335 4043
= 4133 4134
imp 4135 89
all 4136
imp 4137 89
imp 4138 89
all 4139
imp 4140 89
imp 4132 4141
all 4142
+ 138 4071
+ 335 4073
= 4144 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
all 4150
imp 4151 89
imp 4081 4152
all 4153
all 4154
spec 482 132 913
spec 4155 117 4156
spec 4143 17 4157
spec 4124 5 4158
mp 713 4159 913
mp 4010 4105 4160
+ 132 4012
+ 117 4014
= 4162 4163
imp 4164 89
all 4165
imp 4166 89
imp 4167 89
all 4168
imp 4169 89
+ 615 4012
+ 617 4014
= 4171 4172
imp 4173 89
all 4174
imp 4175 89
imp 4176 89
all 4177
imp 4178 89
imp 4170 4179
+ 402 4041
= 4181 4044
imp 4182 89
all 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
+ 17 402
+ 4189 4041
+ 617 4043
= 4190 4191
imp 4192 89
all 4193
imp 4194 89
imp 4195 89
all 4196
imp 4197 89
imp 4188 4198
all 4199
+ 615 4071
+ 617 4073
= 4201 4202
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4081 4209
all 4210
all 4211
spec 634 132 913
spec 4212 5 4213
spec 4200 1 4214
spec 4180 17 4215
mp 722 4216 913
mp 4002 4161 4217
intro 4218
intro 4219
gen 4220
gen 4221
gen 4222
gen 4223
gen 4224
mp 739 3994 4225
intro 4226
= 308 309
= 2905 309
imp 4229 89
all 4230
imp 4231 89
= 2905 5
imp 4233 89
all 4234
imp 4235 89
imp 2155 89
imp 4236 4237
spec 194 308 913
spec 4238 309 4239
+ 309 0
= 4241 309
spec 4230 0 913
= 4241 1
= 4241 1868
refl 4241
law 4246
subst 4245 309 2023 2272 4247
subst 4244 2122 2023 2126 4248
subst 4244 2023 309 2381 4249
mp 4242 4243 4250
intro 4251
mp 4232 4240 4252
= 2910 373
imp 4254 89
all 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
spec 2927 309 2928
spec 2939 309 2951
mp 2937 4262 3139
mp 700 4263 913
mp 4260 4261 4264
mp 2909 4265 3147
mp 2413 4266 2441
mp 4228 4253 4267
intro 4268
mp 701 4227 4269
intro 4270
= 8 117
imp 4272 89
all 4273
imp 4274 89
= 17 1
imp 4275 4276
imp 126 4277
spec 219 5 913
spec 4278 1 4279
+ 233 1
= 4281 3357
imp 4282 89
all 4283
imp 4284 89
imp 4285 126
imp 429 4286
= 174 3596
imp 4288 89
all 4289
imp 4290 89
imp 4291 113
imp 722 4292
all 4293
spec 680 17 913
spec 4294 5 4295
spec 4287 1 4296
mp 446 4297 913
= 118 672
imp 4299 89
all 4300
imp 4301 89
= 4281 132
imp 4303 89
all 4304
imp 4305 89
= 133 5
imp 4307 89
all 4308
imp 4309 89
= 4281 5
imp 4311 89
all 4312
imp 4313 89
imp 4310 4314
imp 4306 4315
s 132
+ 4317 1
= 4318 17
imp 4319 89
all 4320
imp 4321 89
= 4318 5
imp 4323 89
all 4324
imp 4325 89
imp 113 4326
imp 4322 4327
all 4328
spec 130 6 913
spec 4329 17 4330
spec 4316 42 4331
mp 685 4332 913
= 25 42
spec 4300 1 913
spec 3542 1 3543
mp 4334 4335 4336
intro 4337
mp 4302 4333 4338
mp 676 4298 4339
mp 113 4280 4340
= 7 617
imp 4342 89
all 4343
imp 4344 89
= 174 3357
imp 4346 89
all 4347
imp 4348 89
imp 4349 113
imp 422 4350
spec 4294 1 4295
spec 4351 5 4352
+ 17 403
+ 132 405
= 4354 4355
imp 4356 89
all 4357
imp 4358 89
imp 4359 89
all 4360
imp 4361 89
imp 429 4362
+ 17 703
+ 117 705
= 4364 4365
imp 4366 89
all 4367
imp 4368 89
imp 4369 89
all 4370
imp 4371 89
imp 722 4372
all 4373
spec 458 17 913
spec 4374 5 4375
spec 4363 1 4376
mp 446 4377 913
mp 455 4353 4378
= 118 617
imp 4380 89
all 4381
imp 4382 89
= 174 132
imp 4384 89
all 4385
imp 4386 89
imp 4310 191
imp 4387 4388
= 4281 17
imp 4390 89
all 4391
imp 4392 89
imp 113 4314
imp 4393 4394
all 4395
spec 130 198 913
spec 4396 17 4397
spec 4389 3446 4398
mp 255 4399 913
= 18 3446
spec 4381 5 913
mp 4401 4402 3544
intro 4403
mp 4383 4400 4404
mp 4345 4379 4405
mp 209 4341 4406
intro 4407
intro 4408
intro 4409
gen 4410
gen 4411
gen 4412
mp 691 4271 4413
intro 4414
= 174 17
imp 4416 89
all 4417
imp 4418 89
spec 186 5 913
+ 672 1
= 4421 17
imp 4422 89
all 4423
imp 4424 89
= 4281 615
imp 4426 89
all 4427
imp 4428 89
+ 615 1
= 4430 5
imp 4431 89
all 4432
imp 4433 89
imp 4434 4314
imp 4429 4435
spec 4329 42 4330
spec 4436 5 4437
mp 676 4438 913
imp 191 4434
imp 422 4440
+ 4189 1
= 4442 5
imp 4443 89
all 4444
imp 4445 89
imp 191 4446
imp 722 4447
all 4448
spec 663 17 913
spec 4449 1 4450
spec 4441 5 4451
mp 455 4452 4378
imp 126 89
imp 4454 255
spec 670 5 913
spec 4455 1 4456
mp 205 4457 913
mp 668 4453 4458
mp 4425 4439 4459
mp 4419 4420 4460
intro 4461
dne 4462
intro 4463
intro 4464
gen 4465
gen 4466
gen 4467
mp 681 4415 4468
intro 4469
= 1 5
imp 4471 89
spec 215 1 913
spec 214 5 4473
imp 4454 4275
spec 211 5 913
spec 4475 1 4476
mp 205 4477 913
mp 209 4474 4478
imp 4276 126
spec 115 5 913
spec 4480 1 4481
refl 1
law 4483
subst 4471 1 5 913 4484
mp 109 4482 4485
mp 113 913 4486
intro 4487
mp 4472 4479 4488
intro 4489
gen 4490
gen 4491
mp 671 4470 4492
intro 4493
= 25 173
imp 4495 89
all 4496
imp 4497 89
= 118 233
imp 4499 89
all 4500
imp 4501 89
imp 4314 126
imp 4502 4503
= 133 17
imp 4505 89
all 4506
imp 4507 89
imp 113 4310
imp 4508 4509
all 4510
spec 130 5 913
spec 4511 6 4512
spec 4504 1 4513
spec 107 5 913
mp 4498 4514 4515
mp 191 4516 913
+ 117 132
+ 4518 1
= 4519 17
imp 4520 89
all 4521
imp 4522 89
= 164 17
imp 4524 89
all 4525
imp 4526 89
= 4519 140
imp 4528 89
all 4529
imp 4530 89
+ 132 402
+ 4532 1
= 4533 138
imp 4534 89
all 4535
imp 4536 89
= 139 5
imp 4538 89
all 4539
imp 4540 89
= 4533 5
imp 4542 89
all 4543
imp 4544 89
imp 4541 4545
imp 4537 4546
+ 402 702
+ 4548 1
= 4549 17
imp 4550 89
all 4551
imp 4552 89
= 4549 5
imp 4554 89
all 4555
imp 4556 89
imp 113 4557
imp 4553 4558
all 4559
spec 130 617 913
spec 4560 25 4561
spec 4547 5 4562
= 118 117
imp 4564 89
all 4565
imp 4566 89
= 133 132
imp 4568 89
all 4569
imp 4570 89
= 3256 5
imp 4572 89
all 4573
imp 4574 89
= 4533 3235
imp 4576 89
all 4577
imp 4578 89
imp 4575 4579
imp 4571 4580
= 3256 402
imp 4582 89
all 4583
imp 4584 89
+ 765 1
= 4586 1520
imp 4587 89
all 4588
imp 4589 89
imp 113 4590
imp 4585 4591
all 4592
= 3272 117
imp 4594 89
all 4595
imp 4596 89
+ 3437 1
= 4598 140
imp 4599 89
all 4600
imp 4601 89
imp 113 4602
imp 4597 4603
all 4604
all 4605
spec 149 17 913
spec 4606 17 4607
spec 4593 117 4608
spec 4581 1 4609
spec 97 17 913
mp 4567 4610 4611
= 438 5
imp 4613 89
all 4614
imp 4615 89
= 405 5
imp 4617 89
all 4618
imp 4619 89
imp 197 4575
imp 4620 4621
spec 577 117 913
spec 4622 1 4623
+ 138 405
= 404 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
all 4630
imp 4631 89
imp 4632 4616
imp 4616 4632
imp 4634 89
imp 4633 4635
+ 765 705
= 704 4637
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 4620
imp 4620 4644
imp 4646 89
imp 4645 4647
imp 4648 89
+ 117 4012
+ 335 4014
= 4650 4651
imp 4652 89
all 4653
imp 4654 89
imp 4655 89
all 4656
imp 4657 89
= 705 5
imp 4659 89
all 4660
imp 4661 89
imp 4658 4662
imp 4662 4658
imp 4664 89
imp 4663 4665
imp 4666 89
all 4667
spec 653 117 913
spec 4668 17 4669
spec 4649 1 4670
mp 4633 913 913
intro 4672
intro 4673
mp 4636 4671 4674
intro 4675
dne 4676
= 704 715
imp 4678 89
all 4679
imp 4680 89
imp 4681 89
all 4682
imp 4683 89
= 1 140
refl 25
law 4686
subst 4685 25 5 913 4687
subst 4684 5 25 4688 913
mp 4632 4677 4689
mp 4616 4624 4690
mp 197 4691 913
mp 4310 4612 4692
mp 4531 4563 4693
= 140 1
imp 4695 4541
spec 115 25 913
spec 4696 5 4697
mp 110 4698 913
mp 4527 4694 4699
intro 4700
= 117 1
imp 4702 89
imp 4326 4703
spec 194 17 913
spec 4704 5 4705
mp 4393 4706 913
+ 17 0
+ 117 0
= 4709 1
= 4709 118
subst 4471 1 0 913 4484
refl 4708
law 4713
subst 4711 0 1 4712 4714
subst 4710 25 5 913 4715
= 1 4709
add0 17
law 4718
subst 4717 4708 17 4719 4714
subst 4702 4708 5 4716 4720
mp 37 4707 4721
intro 4722
mp 197 4701 4723
mp 4523 913 4724
intro 4725
gen 4726
mp 112 4517 4727
intro 4728
dne 4729
intro 4730
intro 4731
gen 4732
gen 4733
gen 4734
mp 664 4494 4735
intro 4736
+ 0 438
= 447 4738
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
+ 0 405
= 4354 4746
imp 4747 89
all 4748
imp 4749 89
imp 4750 89
all 4751
imp 4752 89
imp 4753 4616
spec 613 17 913
spec 4754 1 4755
+ 335 436
+ 4709 438
= 4757 4758
imp 4759 89
all 4760
imp 4761 89
imp 4762 89
all 4763
imp 4764 89
+ 617 403
+ 4708 405
= 4766 4767
imp 4768 89
all 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
= 414 4746
imp 4775 89
all 4776
imp 4777 89
imp 4778 89
all 4779
imp 4780 89
imp 4774 4781
+ 615 703
+ 617 705
= 4783 4784
imp 4785 89
all 4786
imp 4787 89
imp 4788 89
all 4789
imp 4790 89
+ 132 703
= 4792 4365
imp 4793 89
all 4794
imp 4795 89
imp 4796 89
all 4797
imp 4798 89
imp 4791 4799
all 4800
imp 4179 4170
all 4802
all 4803
spec 629 17 913
spec 4804 1 4805
spec 4801 0 4806
spec 4782 5 4807
+ 779 403
= 4809 415
imp 4810 89
all 4811
imp 4812 89
imp 4813 89
all 4814
imp 4815 89
+ 5 0
= 1 4708
add0 5
law 4819
refl 4817
law 4821
subst 4818 4817 5 4820 4822
refl 8
law 4824
spec 4363 8 4376
mp 646 4826 913
subst 4362 8 8 4825 4827
subst 4816 5 4817 4823 4828
mp 4765 4808 4829
mp 4745 4756 4830
intro 4831
mp 647 913 4832
= 4757 448
imp 4834 89
all 4835
imp 4836 89
imp 4837 89
all 4838
imp 4839 89
+ 779 405
= 4354 4841
imp 4842 89
all 4843
imp 4844 89
imp 4845 89
all 4846
imp 4847 89
imp 4816 4848
spec 4374 8 4375
spec 4849 5 4850
+ 132 0
+ 4852 405
= 4354 4853
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
imp 4781 4774
imp 4799 4791
all 4862
all 4180
all 4864
spec 634 17 913
spec 4865 1 4866
spec 4863 0 4867
spec 4861 5 4868
imp 4616 4753
spec 637 17 913
spec 4870 1 4871
mp 592 4872 913
mp 4745 4869 4873
subst 4860 8 8 4825 4874
subst 4816 4817 5 4820 4875
mp 4840 4851 4876
intro 4877
mp 648 4833 4878
intro 4879
gen 4880
gen 4881
gen 4882
mp 654 4737 4883
intro 4884
= 437 4738
imp 4886 89
all 4887
imp 4888 89
imp 4889 89
all 4890
imp 4891 89
* 117 0
+ 17 4893
= 4894 604
imp 4895 89
all 4896
imp 4897 89
spec 4890 0 913
* 17 0
+ 5 4900
= 4901 461
spec 4896 1 913
= 4894 1
= 153 1
* 1 17
+ 0 153
= 1 4907
= 4907 1
+ 0 4906
spec 3 4906 913
= 4907 2
* 1 117
= 525 4913
spec 66 17 913
spec 4914 1 4915
refl 461
law 4917
subst 4912 70 4906 4916 4918
subst 4909 4910 4906 4911 4919
subst 4908 461 4906 4920 4918
subst 4905 4906 461 4921 4916
= 1 153
refl 70
law 4924
subst 4923 70 5 913 4925
subst 4276 70 461 4922 4926
= 4894 25
mul0 17
law 4929
refl 4901
law 4931
subst 4928 4900 0 4930 4932
subst 4904 4817 5 4820 4933
subst 4904 5 461 4927 4934
mp 4902 4903 4935
intro 4936
mp 4898 4899 4937
intro 4938
mp 4892 913 4939
intro 4940
gen 4941
mp 573 913 4942
intro 4943
dne 4944
intro 4945
gen 4946
gen 4947
mp 638 4885 4948
intro 4949
+ 117 402
+ 4951 703
+ 4518 705
= 4952 4953
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
+ 132 702
+ 4961 4012
+ 4532 4014
= 4962 4963
imp 4964 89
all 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
+ 4951 1529
= 4971 4953
imp 4972 89
all 4973
imp 4974 89
spec 4968 5 913
spec 4973 1 913
= 4971 1
+ 17 404
+ 402 1529
+ 117 4980
= 4981 1
+ 17 406
+ 117 4792
= 4984 1
* 1 402
+ 4986 617
+ 4518 703
= 1 4988
= 4988 1
+ 617 4986
* 5 702
+ 4518 4992
= 4993 1
+ 4986 117
+ 17 4995
+ 4992 1
+ 117 4997
+ 4992 118
= 4998 4999
spec 3606 4986 3607
spec 5000 117 5001
+ 117 4986
+ 17 5003
+ 132 4992
+ 117 5005
= 5006 118
spec 3408 4986 3409
refl 5004
law 5009
subst 5007 5003 4995 5008 5010
= 4519 3463
spec 3576 117 3577
spec 5012 4986 5013
subst 4994 5004 4996 5011 5014
subst 4994 4996 4987 5002 5015
= 4988 4519
* 1 702
= 705 5018
spec 66 402 913
spec 5019 1 5020
refl 618
law 5022
subst 5017 405 4986 5021 5023
subst 4990 4991 4987 5016 5024
subst 4989 618 4987 5025 5023
= 4984 118
= 4792 1
= 4792 133
refl 406
law 5030
subst 5029 405 4986 5021 5031
subst 5028 5003 4995 5008 5032
refl 4983
law 5034
subst 5027 406 4995 5033 5035
subst 4985 4996 4987 5002 5036
subst 4985 4987 618 5026 5037
= 4981 118
refl 4979
law 5040
subst 5039 404 406 913 5041
subst 4982 4983 618 5038 5042
* 5 402
+ 5044 615
= 1 4981
+ 5044 132
+ 17 5047
+ 1528 1
+ 117 5049
+ 1528 118
= 5050 5051
spec 3606 5044 3607
spec 5052 132 5053
= 4980 1
+ 132 5044
+ 1 402
= 3256 5057
spec 15 132 913
spec 5058 5044 5059
= 4980 3256
spec 5019 5 5020
refl 404
law 5063
subst 5061 403 5044 5062 5064
subst 5055 5056 5047 5060 5065
subst 5039 404 5047 5066 5041
subst 4982 5048 5045 5054 5067
subst 5046 4979 5045 5068 5041
+ 615 5044
+ 4951 1528
= 5071 1
+ 17 5056
+ 402 1528
+ 117 5074
= 5075 118
refl 5073
law 5077
subst 5076 5056 5047 5060 5078
+ 4951 1
+ 117 3256
= 5080 5081
spec 3576 132 3577
spec 5082 5044 5083
subst 5072 5073 5048 5079 5084
subst 5072 5048 5045 5054 5085
= 4971 5080
refl 616
law 5088
subst 5087 403 5044 5062 5089
subst 4978 5070 5045 5086 5090
subst 4978 5045 4979 5069 5091
subst 4978 4979 618 5043 5092
mp 619 4977 5093
intro 5094
mp 4975 4976 5095
intro 5096
mp 4970 913 5097
intro 5098
gen 5099
mp 409 913 5100
intro 5101
dne 5102
mp 4960 913 5103
intro 5104
gen 5105
mp 412 913 5106
intro 5107
dne 5108
intro 5109
gen 5110
gen 5111
gen 5112
gen 5113
mp 635 4950 5114
intro 5115
= 4980 706
imp 5117 89
all 5118
imp 5119 89
spec 4112 5 913
spec 5118 1 913
= 4979 4983
+ 1 4980
+ 1 4792
= 5124 5125
= 4980 4792
imp 5126 5127
* 754 117
+ 702 5129
+ 1 5130
= 5131 13
= 5130 5
imp 5132 5133
all 5134
spec 46 404 913
spec 5135 406 5136
spec 5128 17 5137
= 1 4984
subst 5139 4983 4987 5037 5035
subst 4990 4987 4983 5140 5025
subst 4978 618 4983 5141 913
= 1 4971
subst 5143 616 5045 5091 5089
subst 4982 5045 616 5144 5068
subst 4982 616 4983 5142 5145
mp 5123 5138 5146
mp 407 5122 5147
intro 5148
mp 5120 5121 5149
intro 5150
mp 4114 913 5151
intro 5152
gen 5153
mp 621 913 5154
intro 5155
dne 5156
mp 713 913 5157
intro 5158
gen 5159
mp 624 913 5160
intro 5161
dne 5162
intro 5163
gen 5164
gen 5165
gen 5166
gen 5167
mp 630 5116 5168
intro 5169
= 438 117
imp 5171 89
all 5172
imp 5173 89
+ 117 151
= 438 5175
imp 5176 89
all 5177
imp 5178 89
= 438 151
imp 5180 89
all 5181
imp 5182 89
= 405 3235
imp 5184 89
all 5185
imp 5186 89
= 405 132
imp 5188 89
all 5189
imp 5190 89
imp 5187 5191
imp 4620 5192
= 705 18
imp 5194 89
all 5195
imp 5196 89
= 705 17
imp 5198 89
all 5199
imp 5200 89
imp 5197 5201
imp 4662 5202
all 5203
spec 601 117 913
spec 5204 17 5205
spec 5193 153 5206
= 153 153
spec 5181 5 913
refl 153
law 5210
mp 5208 5209 5211
intro 5212
mp 5183 5207 5213
= 525 603
spec 5177 1 913
= 436 1
= 1 5175
refl 603
law 5219
subst 5218 603 604 913 5220
+ 0 436
= 1 5222
= 5222 1
+ 0 4913
spec 3 4913 913
= 5222 2
* 1 132
= 438 5228
spec 66 117 913
spec 5229 1 5230
refl 604
law 5232
subst 5227 525 4913 5231 5233
subst 5224 5225 4913 5226 5234
subst 5223 604 4913 5235 5233
subst 5217 4913 604 5236 5231
subst 5217 604 603 5221 5237
mp 5215 5216 5238
intro 5239
mp 5179 5214 5240
mp 5174 913 5241
intro 5242
gen 5243
mp 607 913 5244
intro 5245
dne 5246
mp 529 913 5247
intro 5248
gen 5249
mp 610 913 5250
intro 5251
dne 5252
intro 5253
gen 5254
gen 5255
mp 614 5170 5256
intro 5257
= 525 3446
imp 5259 89
all 5260
imp 5261 89
= 438 17
imp 5263 89
all 5264
imp 5265 89
= 438 18
imp 5267 89
all 5268
imp 5269 89
imp 5270 4616
imp 5266 5271
= 405 17
imp 5273 89
all 5274
imp 5275 89
= 405 18
imp 5277 89
all 5278
imp 5279 89
imp 5280 4620
imp 5276 5281
all 5282
spec 596 17 913
spec 5283 1 5284
spec 5272 5 5285
mp 592 5286 913
spec 15 5 913
spec 4334 1 5288
subst 4616 8 13 5289 913
mp 5262 5287 5290
intro 5291
intro 5292
gen 5293
gen 5294
gen 5295
mp 602 5258 5296
intro 5297
= 438 335
imp 5299 89
all 5300
= 405 117
imp 5302 89
all 5303
imp 5304 89
+ 779 1
= 5306 132
imp 5307 89
all 5308
imp 5309 89
= 17 0
= 1 117
refl 17
law 5313
subst 5312 17 0 913 5314
spec 92 132 913
subst 4662 0 17 5315 5316
intro 5317
= 118 0
imp 5319 89
all 5320
imp 5321 89
spec 583 17 913
+ 0 132
= 4519 5324
imp 5325 89
all 5326
imp 5327 89
+ 0 5
= 3574 5329
imp 5330 89
all 5331
imp 5332 89
= 133 0
imp 5334 89
all 5335
imp 5336 89
imp 5333 5337
= 3312 18
imp 5339 89
all 5340
imp 5341 89
= 3256 17
imp 5343 89
all 5344
imp 5345 89
imp 5342 5346
all 5347
spec 171 17 913
spec 5348 0 5349
spec 5338 117 5350
= 5306 5324
imp 5352 89
all 5353
imp 5354 89
= 4519 779
imp 5356 89
all 5357
imp 5358 89
= 4533 1768
imp 5360 89
all 5361
imp 5362 89
+ 1768 1
= 5364 5
imp 5365 89
all 5366
imp 5367 89
imp 5368 4545
imp 5363 5369
+ 0 117
spec 4560 335 4561
spec 5370 5371 5372
= 617 335
= 4518 1
imp 5375 4545
spec 115 617 913
spec 5376 335 5377
= 1 779
spec 3408 17 3409
refl 335
law 5381
subst 5379 335 617 5380 5382
mp 5374 5378 5383
mp 5359 5373 5384
= 133 5324
imp 5386 89
all 5387
imp 5388 89
= 5364 402
imp 5390 89
all 5391
imp 5392 89
imp 4575 5368
imp 5393 5394
+ 867 1
= 5396 17
imp 5397 89
all 5398
imp 5399 89
= 5396 5
imp 5401 89
all 5402
imp 5403 89
imp 113 5404
imp 5400 5405
all 5406
spec 130 335 913
spec 5407 117 5408
spec 5395 5371 5409
mp 5310 5410 913
= 117 5371
= 132 1
imp 5413 4575
spec 115 117 913
spec 5414 5371 5415
= 1 5324
spec 3 117 913
refl 5371
law 5419
subst 5417 5371 117 5418 5420
mp 5412 5416 5421
mp 5389 5411 5422
mp 5355 5385 5423
mp 5328 5351 5424
mp 5322 5323 5425
mp 5311 5318 5426
intro 5427
+ 403 1
= 5429 132
imp 5430 89
all 5431
imp 5432 89
= 5306 403
imp 5434 89
all 5435
imp 5436 89
= 5364 1529
imp 5438 89
all 5439
imp 5440 89
+ 1529 1
= 5442 5
imp 5443 89
all 5444
imp 5445 89
imp 5446 5368
imp 5441 5447
spec 5407 438 5408
spec 5448 117 5449
= 335 438
= 779 1
imp 5452 5368
spec 115 335 913
spec 5453 438 5454
= 1 403
refl 438
law 5457
subst 5456 438 335 913 5458
mp 5451 5455 5459
mp 5437 5450 5460
* 402 17
+ 5462 1
= 5463 132
imp 5464 89
all 5465
imp 5466 89
= 5429 5462
imp 5468 89
all 5469
imp 5470 89
* 702 117
= 5442 5472
imp 5473 89
all 5474
imp 5475 89
+ 5472 1
= 5477 5
imp 5478 89
all 5479
imp 5480 89
imp 5481 5446
imp 5476 5482
+ 5129 1
= 5484 17
imp 5485 89
all 5486
imp 5487 89
= 5484 5
imp 5489 89
all 5490
imp 5491 89
imp 113 5492
imp 5488 5493
all 5494
spec 130 438 913
spec 5495 436 5496
spec 5483 117 5497
= 3272 702
imp 5499 89
all 5500
imp 5501 89
= 5442 703
imp 5503 89
all 5504
imp 5505 89
imp 113 5506
imp 5502 5507
= 3276 754
imp 5509 89
all 5510
imp 5511 89
* 754 17
+ 5513 1
= 5514 4012
imp 5515 89
all 5516
imp 5517 89
imp 113 5518
imp 5512 5519
all 5520
= 3287 117
imp 5522 89
all 5523
imp 5524 89
+ 1699 1
= 5526 153
imp 5527 89
all 5528
imp 5529 89
imp 113 5530
imp 5525 5531
all 5532
all 5533
spec 162 132 913
spec 5534 132 5535
spec 5521 1 5536
spec 5508 5 5537
spec 97 132 913
mp 4585 5538 5539
mp 209 5540 4478
mp 5471 5498 5541
= 436 117
= 5462 1
imp 5544 5481
spec 115 436 913
spec 5545 117 5546
mp 5543 5547 913
mp 5467 5542 5548
mp 5433 5461 5549
mp 5310 5428 5550
mp 5305 913 5551
intro 5552
= 705 132
imp 5554 89
all 5555
imp 5556 89
spec 5555 1 913
= 4355 779
+ 1 703
= 5560 3343
= 703 132
imp 5561 5562
+ 1 5513
= 5564 13
= 5513 5
imp 5565 5566
all 5567
spec 46 405 913
spec 5568 117 5569
spec 5563 132 5570
= 704 1
+ 5462 405
+ 5472 703
= 5574 1
* 402 25
* 702 140
= 5577 1
= 5577 705
refl 5576
law 5580
subst 5579 25 5 913 5581
subst 5578 403 779 913 5582
= 1 5577
* 702 118
+ 5472 705
= 5585 5586
* 754 8
+ 4012 4014
= 5588 5589
all 5590
spec 74 402 913
spec 5591 17 5592
spec 5587 1 5593
subst 5584 5576 5573 5594 5581
subst 5575 5576 779 5583 5595
= 704 5560
= 1 5472
refl 5462
law 5599
subst 5598 5462 132 913 5600
refl 4355
law 5602
subst 5597 132 5462 5601 5603
subst 5572 5573 779 5596 5604
mp 5559 5571 5605
mp 5302 5558 5606
intro 5607
mp 5557 913 5608
intro 5609
gen 5610
mp 112 913 5611
intro 5612
dne 5613
mp 5305 913 5614
intro 5615
mp 205 5553 5616
intro 5617
dne 5618
mp 5305 913 5619
intro 5620
gen 5621
mp 5301 913 5622
intro 5623
dne 5624
mp 5266 913 5625
intro 5626
gen 5627
mp 528 913 5628
intro 5629
dne 5630
intro 5631
intro 5632
gen 5633
gen 5634
gen 5635
mp 597 5298 5636
intro 5637
spec 219 1 913
spec 218 0 5639
mp 582 5640 913
spec 102 1 913
mp 102 5641 5642
intro 5643
gen 5644
mp 584 5638 5645
intro 5646
+ 153 1
= 5648 17
imp 5649 89
all 5650
imp 5651 89
= 118 153
imp 5653 89
all 5654
imp 5655 89
= 133 151
imp 5657 89
all 5658
imp 5659 89
= 152 5
imp 5661 89
all 5662
imp 5663 89
imp 5664 4310
imp 5660 5665
imp 113 4575
imp 5346 5667
all 5668
spec 130 17 913
spec 5669 70 5670
spec 5666 5 5671
= 133 436
imp 5673 89
all 5674
imp 5675 89
imp 225 5676
spec 569 17 913
spec 5677 1 5678
imp 2453 225
imp 102 5680
spec 215 0 913
spec 5681 1 5682
mp 102 5683 5642
refl 0
law 5685
subst 196 0 1 913 5686
mp 196 913 5687
intro 5688
mp 2453 5684 5689
mp 225 5679 5690
mp 5656 5672 5691
imp 4905 5664
spec 115 70 913
spec 5693 5 5694
mp 571 5695 913
mp 5652 5692 5696
intro 5697
= 153 525
subst 5699 1 0 913 4925
subst 4905 4900 0 4930 5700
subst 4276 70 0 5701 4926
mp 396 913 5702
intro 5703
mp 197 5698 5704
mp 122 913 5705
intro 5706
gen 5707
mp 573 913 5708
intro 5709
dne 5710
intro 5711
intro 5712
gen 5713
gen 5714
mp 578 5647 5715
intro 5716
* 17 51
+ 5718 1
= 5719 69
imp 5720 89
all 5721
imp 5722 89
= 25 5718
imp 5724 89
all 5725
imp 5726 89
* 117 51
= 118 5728
imp 5729 89
all 5730
imp 5731 89
+ 5728 1
= 5733 5
imp 5734 89
all 5735
imp 5736 89
imp 5737 126
imp 5732 5738
* 5 51
spec 4511 5740 4512
spec 5739 59 5741
= 5 5740
spec 4480 5740 4481
= 1 5718
spec 53 5 913
refl 5740
law 5747
subst 5745 5740 5 5746 5748
mp 5743 5744 5749
mp 5727 5742 5750
= 25 17
imp 5752 89
all 5753
imp 5754 89
= 5733 153
imp 5756 89
all 5757
imp 5758 89
imp 225 5759
imp 4567 5760
= 152 436
imp 5762 89
all 5763
imp 5764 89
imp 113 5765
imp 4571 5766
all 5767
= 3256 117
imp 5769 89
all 5770
imp 5771 89
= 5463 153
imp 5773 89
all 5774
imp 5775 89
imp 113 5776
imp 5772 5777
all 5778
all 5779
spec 162 5 913
spec 5780 5 5781
spec 5768 51 5782
spec 5761 1 5783
spec 97 5 913
mp 5755 5784 5785
mp 225 5786 913
mp 5723 5751 5787
intro 5788
gen 5789
gen 5790
mp 570 5717 5791
intro 5792
= 302 493
imp 5794 89
all 5795
imp 5796 89
= 302 1035
imp 5798 89
all 5799
imp 5800 89
* 1035 5
= 302 5802
imp 5803 89
all 5804
imp 5805 89
imp 5801 5806
= 302 69
imp 5808 89
all 5809
imp 5810 89
imp 552 5811
all 5812
spec 536 274 913
spec 5813 69 5814
spec 5807 1 5815
= 302 132
imp 5817 89
all 5818
imp 5819 89
= 302 436
imp 5821 89
all 5822
imp 5823 89
imp 5820 5824
spec 5813 17 5814
spec 5825 5 5826
mp 547 5827 913
mp 5797 5816 5828
mp 542 913 5829
intro 5830
mp 548 913 5831
= 1 493
spec 4914 5 4915
refl 69
law 5835
subst 5833 69 1053 5834 5836
= 302 153
imp 5838 89
all 5839
imp 5840 89
imp 547 5841
spec 5813 5 5814
spec 5842 17 5843
mp 552 5844 913
subst 358 1053 69 5837 5845
mp 5797 5816 5846
mp 542 913 5847
intro 5848
mp 553 913 5849
* 1 69
* 5 493
= 5852 1
* 1 1053
= 1 538
= 538 1
* 1053 1
* 492 5
= 5858 1
* 5 4906
* 5 117
* 17 5861
= 5862 1
* 64 17
* 5 70
= 5857 5865
spec 86 1 913
spec 85 5 5867
spec 5866 17 5868
* 59 17
* 69 117
= 5871 4913
= 70 4906
spec 66 5 913
spec 5873 1 5874
refl 5870
law 5876
subst 5872 59 64 5875 5877
= 1 5871
* 153 1
* 117 59
= 5880 5881
all 5882
spec 86 5 913
spec 5883 1 5884
spec 84 17 5885
subst 5879 5870 5860 5886 5877
subst 5863 5870 5864 5878 5887
subst 5863 5864 5854 5869 5888
* 17 153
= 5890 70
refl 5865
law 5892
subst 5891 70 4906 4916 5893
* 492 1
* 17 525
= 5895 5896
spec 5883 17 5884
spec 5897 1 5898
subst 5859 5865 5860 5894 5899
subst 5859 5860 5854 5889 5900
= 538 64
refl 82
law 5903
subst 5902 69 1053 5834 5904
subst 5856 5857 5854 5901 5905
subst 5855 82 5854 5906 5904
= 5852 59
refl 5851
law 5909
subst 5908 69 1053 5834 5910
subst 5853 5854 82 5907 5911
spec 5813 1 5814
spec 5812 69 5913
mp 358 5914 913
subst 358 5851 82 5912 5915
mp 542 913 5916
intro 5917
mp 359 5850 5918
intro 5919
mp 556 5832 5920
intro 5921
intro 5922
gen 5923
gen 5924
gen 5925
mp 563 5793 5926
intro 5927
= 438 493
imp 5929 89
all 5930
imp 5931 89
* 117 64
= 5933 69
spec 5930 64 913
* 132 1053
= 5936 1
* 525 5
* 436 17
= 5939 4906
refl 5938
law 5941
subst 5940 525 17 913 5942
= 1 5939
* 436 1
* 132 59
= 5945 5946
* 403 1
* 402 59
= 5948 5949
all 5950
spec 86 117 913
spec 5951 1 5952
spec 5947 5 5953
subst 5944 5938 5933 5954 5942
subst 5937 5938 69 5943 5955
mp 5934 5935 5956
intro 5957
mp 5932 913 5958
intro 5959
gen 5960
mp 528 913 5961
intro 5962
dne 5963
intro 5964
gen 5965
gen 5966
gen 5967
mp 537 5928 5968
intro 5969
* 489 117
+ 5971 332
= 5972 364
imp 5973 89
all 5974
imp 5975 89
imp 5976 89
all 5977
imp 5978 89
imp 5979 89
= 5972 373
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5980 5987
* 0 0
+ 876 5989
* 5990 132
* 0 132
* 132 0
+ 5992 5993
* 5994 0
+ 5991 5995
+ 5996 332
= 5997 781
imp 5998 89
all 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
* 0 5
* 5 0
+ 6005 6006
* 6007 5
+ 288 5989
* 6009 0
+ 6008 6010
+ 6011 309
* 0 17
+ 6013 4900
* 6014 17
+ 360 5989
* 6016 0
+ 6015 6017
+ 6018 309
= 1 6019
= 6019 1
+ 0 2023
spec 3 2023 913
+ 0 309
= 6024 2
refl 6024
law 6026
subst 6025 309 2023 2272 6027
= 6019 3122
= 6018 1
+ 0 0
add0 0
law 6032
+ 0 6010
+ 0 6017
= 6035 2
= 6017 1
* 288 0
mul0 288
law 6039
= 6017 2028
= 6016 1
+ 288 0
add0 288
law 6044
+ 360 1
= 6016 6046
mul0 0
law 6048
refl 6009
law 6050
subst 6047 5989 0 6049 6051
subst 6042 6043 288 6045 6052
refl 6010
law 6054
subst 6041 6009 288 6053 6055
subst 6037 6038 0 6040 6056
refl 6034
law 6058
subst 6036 6010 0 6057 6059
+ 1 6017
= 6018 6061
= 6015 1
spec 49 5 913
= 6015 4906
= 6014 1
+ 0 6006
+ 0 4900
= 6068 2
mul0 5
law 6070
refl 6067
law 6072
subst 6069 6006 0 6071 6073
+ 1 4900
= 6014 6075
refl 6007
law 6077
subst 6076 6005 0 6064 6078
subst 6066 6067 6031 6074 6079
subst 6066 6031 0 6033 6080
refl 6008
law 6082
subst 6065 6007 0 6081 6083
subst 6063 6005 0 6064 6084
refl 6011
law 6086
subst 6062 6008 0 6085 6087
subst 6030 6034 6031 6060 6088
subst 6030 6031 0 6033 6089
refl 6012
law 6091
subst 6029 6011 0 6090 6092
subst 6021 6024 6022 6028 6093
subst 6021 6022 2023 6023 6094
subst 6020 6012 2023 6095 6092
subst 2137 2023 6012 6096 2272
= 1981 373
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
all 6102
imp 6103 89
* 6009 5
* 6007 0
+ 6105 6106
= 361 1
* 5 288
* 6016 17
* 6014 0
+ 6110 6111
= 1 6112
= 6112 1
+ 6109 0
add0 6109
law 6116
+ 6109 6106
* 17 360
+ 6119 6111
+ 6119 1
= 6120 6121
= 6111 1
= 6111 2028
refl 6106
law 6125
subst 6124 6007 0 6081 6126
subst 6123 5989 0 6049 6127
refl 6118
law 6129
subst 6122 6106 0 6128 6130
+ 1 6111
= 6112 6132
= 6110 1
* 360 1
* 17 70
= 6135 6136
spec 5883 5 5884
spec 6137 5 6138
= 6110 4906
refl 6105
law 6141
subst 6140 6009 288 6053 6142
subst 6134 289 6109 6139 6143
refl 6107
law 6145
subst 6133 6105 6109 6144 6146
subst 6114 6118 6115 6131 6147
subst 6114 6115 6109 6117 6148
subst 6113 6107 6109 6149 6146
subst 6108 6109 6107 6150 6139
subst 6104 289 6107 6151 913
subst 6004 309 6012 6097 6152
subst 1455 0 1 4712 6153
intro 6154
intro 6155
mp 5980 913 913
mp 5987 6156 6157
mp 520 913 6158
intro 6159
+ 6011 51
+ 6018 51
= 1 6162
= 6162 1
+ 0 51
spec 3 51 913
= 6162 2842
refl 6161
law 6168
subst 6167 6011 0 6090 6169
subst 6164 6165 51 6166 6170
subst 6163 6161 51 6171 6169
= 1981 364
imp 6173 89
all 6174
imp 6175 89
imp 6176 89
all 6177
imp 6178 89
subst 6179 289 6107 6151 913
subst 6004 51 6161 6172 6180
subst 1445 0 1 4712 6181
mp 509 913 6182
intro 6183
dne 6184
intro 6185
mp 520 913 6186
intro 6187
mp 5980 6160 6188
intro 6189
dne 6190
intro 6191
spec 382 5 913
mp 553 6193 913
mp 5988 6192 6194
intro 6195
subst 1426 1 0 913 913
subst 359 4817 5 4820 6197
mp 553 6196 6198
intro 6199
mp 397 913 913
mp 196 6200 6201
mp 520 913 6202
intro 6203
+ 360 489
* 6205 17
+ 493 492
* 6207 117
+ 6206 6208
+ 6209 332
* 6207 17
* 6205 117
+ 6211 6212
+ 6213 51
+ 6214 363
= 6210 6215
imp 6216 89
all 6217
imp 6218 89
imp 6219 89
all 6220
imp 6221 89
= 1 17
refl 5
law 6224
subst 6223 5 0 913 6225
+ 5989 489
* 6227 0
* 0 117
+ 4893 6229
* 6230 117
+ 6228 6231
+ 6232 332
= 6233 781
imp 6234 89
all 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
+ 297 51
+ 2028 48
* 6242 0
+ 5989 293
* 6244 1
+ 6243 6245
+ 6246 51
+ 289 51
= 6248 1
* 1 293
+ 51 6250
+ 6006 6005
* 6252 0
+ 5989 288
* 6254 5
+ 6253 6255
+ 6256 51
= 1 6257
= 6257 1
+ 6250 51
+ 6109 1
+ 1 6109
= 6261 6262
spec 15 6250 913
spec 6263 51 6264
= 6257 2842
= 6256 1
+ 0 6250
spec 3 6250 913
+ 0 6245
+ 0 6255
= 6271 2
= 6255 1
* 5 59
= 290 6274
spec 85 1 5867
spec 6275 1 6276
= 6255 64
= 6254 1
+ 0 293
spec 3 293 913
+ 1 288
= 6254 6282
refl 6244
law 6284
subst 6283 5989 0 6049 6285
subst 6279 6280 293 6281 6286
refl 6245
law 6288
subst 6278 6244 293 6287 6289
subst 6273 297 6250 6277 6290
refl 6270
law 6292
subst 6272 6245 6250 6291 6293
+ 1 6255
= 6256 6295
= 6253 1
= 6253 2028
= 6252 1
+ 0 48
+ 0 6005
= 6301 2
spec 49 1 913
refl 6300
law 6304
subst 6302 48 0 6303 6305
+ 1 6005
= 6252 6307
mul0 1
law 6309
refl 6242
law 6311
subst 6308 2028 0 6310 6312
subst 6299 6300 6031 6306 6313
subst 6299 6031 0 6033 6314
refl 6243
law 6316
subst 6298 6242 0 6315 6317
subst 6297 5989 0 6049 6318
refl 6246
law 6320
subst 6296 6243 0 6319 6321
subst 6267 6270 6268 6294 6322
subst 6267 6268 6250 6269 6323
refl 6247
law 6325
subst 6266 6246 6250 6324 6326
subst 6259 6260 6251 6265 6327
subst 6258 6247 6251 6328 6326
= 6248 2842
refl 6241
law 6331
subst 6330 297 6250 6277 6332
subst 6249 6260 6251 6265 6333
subst 6249 6251 6247 6329 6334
+ 5971 51
+ 6336 363
= 1981 6337
imp 6338 89
all 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
* 6244 0
* 6242 1
+ 6345 6346
* 6254 0
* 6252 5
+ 6348 6349
= 1 6350
= 6350 1
+ 0 6346
+ 0 6349
= 6354 2
= 6349 1
= 6349 64
refl 6346
law 6358
subst 6357 6242 0 6315 6359
subst 6356 48 0 6303 6360
refl 6353
law 6362
subst 6355 6346 0 6361 6363
+ 1 6349
= 6350 6365
= 6348 1
* 293 0
mul0 293
law 6369
= 6348 2028
refl 6345
law 6372
subst 6371 6244 293 6287 6373
subst 6367 6368 0 6370 6374
refl 6347
law 6376
subst 6366 6345 0 6375 6377
subst 6352 6353 6031 6364 6378
subst 6352 6031 0 6033 6379
subst 6351 6347 0 6380 6377
+ 361 51
+ 6382 363
= 811 6383
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
spec 2811 6241 2812
= 1981 2509
imp 6392 89
all 6393
imp 6394 89
imp 6395 89
all 6396
imp 6397 89
= 1 810
subst 6399 810 2024 2847 2845
subst 2030 2024 810 6400 2277
spec 468 310 913
subst 6398 310 810 6401 6402
subst 1484 0 0 5686 6403
mp 2820 2830 6404
mp 2809 6391 6405
+ 6382 332
= 6407 2802
imp 6408 89
all 6409
imp 6410 89
imp 6411 89
all 6412
imp 6413 89
+ 6336 332
= 6415 781
imp 6416 89
all 6417
imp 6418 89
imp 6419 89
all 6420
imp 6421 89
imp 6422 6344
spec 1998 6241 1999
spec 6423 810 6424
+ 5971 17
+ 6426 332
+ 309 17
+ 6428 363
= 6427 6429
imp 6430 89
all 6431
imp 6432 89
imp 6433 89
all 6434
imp 6435 89
imp 5987 6436
* 876 132
+ 6438 332
= 6439 1939
imp 6440 89
all 6441
imp 6442 89
imp 6443 89
all 6444
imp 6445 89
+ 6438 17
+ 6447 332
= 6448 3793
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
all 6453
imp 6454 89
imp 6446 6455
all 6456
spec 3813 297 3814
spec 6457 309 6458
spec 6437 51 6459
mp 380 6460 913
mp 6414 6425 6461
mp 6390 6406 6462
subst 6344 0 6347 6381 6463
subst 6240 6241 6247 6335 6464
subst 6222 0 5 6226 6465
mp 509 913 6466
intro 6467
dne 6468
intro 6469
intro 6470
mp 372 913 913
mp 380 6471 6472
mp 520 913 6473
intro 6474
+ 6213 309
+ 6476 363
= 6210 6477
imp 6478 89
all 6479
imp 6480 89
imp 6481 89
all 6482
imp 6483 89
+ 297 309
+ 6246 309
+ 289 309
= 6487 1
+ 51 6251
+ 51 6489
+ 51 6490
+ 51 6491
+ 51 6492
+ 51 6493
+ 51 6494
+ 6256 309
= 1 6496
= 6496 1
+ 6250 2023
+ 6109 2023
= 6500 1
+ 6250 2022
+ 51 6502
+ 6109 2022
+ 51 6504
= 6505 221
= 6504 1
+ 6250 2021
+ 51 6508
+ 6109 2021
+ 51 6510
= 6511 221
= 6510 1
+ 6250 2020
+ 51 6514
+ 6109 2020
+ 51 6516
= 6517 221
= 6516 1
+ 6250 2019
+ 51 6520
+ 6109 2019
+ 51 6522
= 6523 221
= 6522 1
+ 6250 2018
+ 51 6526
+ 6109 2018
+ 51 6528
= 6529 221
= 6528 1
+ 6250 846
+ 51 6532
+ 6109 846
+ 51 6534
= 6535 221
= 6534 1
+ 51 6260
+ 6109 51
+ 51 6539
= 6540 221
refl 6538
law 6542
subst 6541 6260 6251 6265 6543
+ 6109 221
+ 51 6261
= 6545 6546
+ 6119 8
+ 5 6121
= 6548 6549
all 6550
spec 34 6250 913
spec 6551 51 6552
spec 6547 51 6553
subst 6537 6538 6489 6544 6554
refl 6533
law 6556
subst 6536 6532 6489 6555 6557
spec 6547 846 6553
subst 6531 6533 6490 6558 6559
refl 6527
law 6561
subst 6530 6526 6490 6560 6562
spec 6547 2018 6553
subst 6525 6527 6491 6563 6564
refl 6521
law 6566
subst 6524 6520 6491 6565 6567
spec 6547 2019 6553
subst 6519 6521 6492 6568 6569
refl 6515
law 6571
subst 6518 6514 6492 6570 6572
spec 6547 2020 6553
subst 6513 6515 6493 6573 6574
refl 6509
law 6576
subst 6512 6508 6493 6575 6577
spec 6547 2021 6553
subst 6507 6509 6494 6578 6579
refl 6503
law 6581
subst 6506 6502 6494 6580 6582
spec 6547 2022 6553
subst 6501 6503 6495 6583 6584
+ 6250 309
+ 6109 309
= 6587 6261
refl 6586
law 6589
subst 6588 309 2023 2272 6590
= 6496 3122
refl 6486
law 6593
subst 6592 6246 6250 6324 6594
subst 6498 6586 6499 6591 6595
subst 6498 6499 6495 6585 6596
subst 6497 6486 6495 6597 6594
= 6487 3122
refl 6485
law 6600
subst 6599 297 6250 6277 6601
subst 6488 6586 6499 6591 6602
subst 6488 6499 6495 6585 6603
subst 6488 6495 6486 6598 6604
+ 5971 309
+ 6606 363
= 1981 6607
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
all 6612
imp 6613 89
+ 361 309
+ 6615 363
= 829 6616
imp 6617 89
all 6618
imp 6619 89
imp 6620 89
all 6621
imp 6622 89
spec 2495 6485 2507
= 1 828
subst 6625 828 2024 2739 2738
subst 2030 2024 828 6626 2277
subst 6398 310 828 6627 6402
subst 1584 0 0 5686 6628
mp 2516 2526 6629
mp 2493 6624 6630
+ 6615 332
= 6632 2486
imp 6633 89
all 6634
imp 6635 89
imp 6636 89
all 6637
imp 6638 89
+ 6606 332
= 6640 781
imp 6641 89
all 6642
imp 6643 89
imp 6644 89
all 6645
imp 6646 89
imp 6647 6614
spec 1998 6485 1999
spec 6648 828 6649
+ 51 17
+ 6651 363
= 6427 6652
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
imp 5979 6659
spec 6457 51 6458
spec 6660 309 6661
mp 371 6662 913
mp 6639 6650 6663
mp 6623 6631 6664
subst 6614 0 6347 6381 6665
subst 6240 6485 6486 6605 6666
subst 6484 0 5 6226 6667
intro 6668
mp 520 913 6669
intro 6670
mp 372 6475 6671
intro 6672
dne 6673
intro 6674
spec 382 1 913
mp 359 6676 913
mp 381 6675 6677
intro 6678
spec 3 1 913
= 302 3446
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
subst 6685 5 0 913 913
subst 359 2 1 6680 6686
mp 359 6679 6687
mp 520 913 6688
intro 6689
mp 397 6204 6690
intro 6691
dne 6692
intro 6693
imp 5311 89
imp 6695 196
imp 1421 6696
spec 400 5 913
spec 6697 1 6698
mp 88 6699 913
mp 398 6694 6700
intro 6701
intro 6702
gen 6703
gen 6704
mp 524 5970 6705
intro 6706
+ 723 1529
= 6708 4003
imp 6709 89
all 6710
imp 6711 89
spec 4020 5 913
spec 6710 1 913
= 6708 1
+ 404 17
+ 4980 117
= 6717 1
+ 406 17
+ 4792 117
= 6720 1
= 1 3995
= 3995 1
= 3995 5560
refl 471
law 6725
subst 6724 335 617 5380 6726
subst 6723 618 4991 5024 6727
subst 6723 4991 4987 5016 6728
subst 6722 471 4987 6729 6726
+ 4995 17
+ 4992 132
+ 6732 117
= 6733 1
+ 4986 335
+ 4992 779
= 6736 4997
refl 6735
law 6738
subst 6737 335 617 5380 6739
+ 6732 1
+ 4992 133
= 6741 6742
* 17 754
+ 6744 5
+ 6745 1
+ 6744 8
= 6746 6747
all 6748
spec 23 4986 913
spec 6749 117 6750
spec 6743 17 6751
subst 6734 6735 4987 6740 6752
= 6720 3355
refl 6719
law 6755
subst 6754 406 4995 5033 6756
subst 6721 6731 4987 6753 6757
subst 6721 4987 471 6730 6758
= 6717 3355
refl 6716
law 6761
subst 6760 404 406 913 6762
subst 6718 6719 471 6759 6763
= 1 6717
+ 5047 17
+ 1528 402
+ 6767 117
= 6768 1
+ 5044 138
+ 1528 723
= 6771 5049
spec 5058 17 5059
refl 6770
law 6774
subst 6772 138 615 6773 6775
+ 6767 1
+ 1528 3256
= 6777 6778
* 117 754
+ 6780 5
+ 6781 1
+ 6780 8
= 6782 6783
all 6784
spec 23 5044 913
spec 6785 132 6786
spec 6779 17 6787
subst 6769 6770 5045 6776 6788
subst 6760 404 5047 5066 6762
subst 6718 6766 5045 6789 6790
subst 6765 6716 5045 6791 6762
+ 1 1529
= 6708 6793
refl 470
law 6795
subst 6794 138 615 6773 6796
subst 6715 616 5070 5090 6797
subst 6715 5070 5045 5086 6798
subst 6715 5045 6716 6792 6799
subst 6715 6716 471 6764 6800
mp 472 6714 6801
intro 6802
mp 6712 6713 6803
intro 6804
mp 4022 913 6805
intro 6806
gen 6807
mp 409 913 6808
intro 6809
dne 6810
mp 4010 913 6811
intro 6812
gen 6813
mp 412 913 6814
intro 6815
dne 6816
intro 6817
gen 6818
gen 6819
gen 6820
gen 6821
mp 483 6707 6822
intro 6823
+ 5 6006
+ 0 59
= 6825 6826
imp 6827 89
all 6828
imp 6829 89
spec 466 0 913
+ 1 2028
+ 0 52
= 6832 6833
spec 6828 51 913
= 6825 1
+ 0 5740
= 1 6837
= 6837 1
= 6837 2
spec 53 1 913
refl 6833
law 6842
subst 6840 52 1 6841 6843
subst 6839 2 1 6680 6844
subst 6838 6833 1 6845 6843
add0 1
law 6847
= 6825 8
refl 6832
law 6850
subst 6849 2028 0 6310 6851
subst 6836 1868 1 6848 6852
subst 6836 1 6833 6846 6853
mp 6834 6835 6854
intro 6855
mp 6830 6831 6856
intro 6857
gen 6858
mp 469 6824 6859
intro 6860
= 414 4355
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
all 6866
imp 6867 89
+ 402 705
= 4792 6869
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
spec 6874 1 913
= 439 437
spec 6863 5 913
+ 132 5462
= 1 6880
refl 437
law 6882
subst 6881 437 439 913 6883
mp 6878 6879 6884
intro 6885
mp 6865 6877 6886
intro 6887
mp 6876 913 6888
intro 6889
gen 6890
mp 442 913 6891
intro 6892
dne 6893
mp 6868 913 6894
intro 6895
gen 6896
mp 445 913 6897
intro 6898
dne 6899
intro 6900
gen 6901
gen 6902
gen 6903
mp 459 6861 6904
intro 6905
= 704 4365
imp 6907 89
all 6908
imp 6909 89
imp 6910 89
all 6911
imp 6912 89
+ 132 4014
= 4106 6914
imp 6915 89
all 6916
imp 6917 89
imp 6918 89
all 6919
imp 6920 89
+ 402 4012
= 6922 6914
imp 6923 89
all 6924
imp 6925 89
imp 6926 89
all 6927
+ 402 4043
= 4125 6929
imp 6930 89
all 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
+ 752 4071
+ 702 4073
= 6937 6938
imp 6939 89
all 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
* 752 138
+ 754 6946
= 6947 6929
imp 6948 89
all 6949
imp 6950 89
spec 6943 140 913
* 754 140
+ 702 6953
* 754 25
+ 132 6955
= 6954 6956
spec 6949 25 913
= 6947 1
+ 5130 4012
* 752 132
+ 754 6961
+ 6962 1699
= 6963 1
+ 402 5513
+ 6965 4012
* 752 117
+ 702 6967
+ 6968 1699
= 6969 1
+ 6922 5513
+ 702 1699
+ 6972 6967
= 6973 1
+ 6914 5513
+ 4181 6967
= 6976 1
* 1 754
+ 6744 132
+ 6978 6979
* 752 140
+ 402 6981
= 1 6982
= 6982 1
+ 6978 6744
+ 132 6985
* 5 752
* 117 752
+ 6987 6988
+ 402 6989
= 6990 1
+ 132 6744
+ 6978 6992
+ 402 6988
+ 6987 6994
+ 6987 1
= 6995 6996
spec 5058 6744 5059
refl 6993
law 6999
subst 6997 6992 6979 6998 7000
+ 402 6996
+ 6987 3256
= 7002 7003
all 3274
spec 34 132 913
spec 7005 6978 7006
spec 7004 6744 7007
subst 6991 6993 6980 7001 7008
= 6982 3256
= 6981 1
* 754 42
* 752 672
= 7013 1
+ 4014 5513
+ 4041 6967
= 7016 1
+ 6978 5513
+ 6987 6967
= 7019 6996
* 1 752
= 4043 7021
spec 66 754 913
spec 7022 17 7023
refl 7018
law 7025
subst 7020 5513 6744 7024 7026
+ 1 6967
= 7016 7028
spec 7022 1 7023
refl 7015
law 7031
subst 7029 4014 6978 7030 7032
subst 7017 7018 6985 7027 7033
* 752 8
+ 4041 4043
= 7035 7036
* 742 8
+ 4071 4073
= 7038 7039
all 7040
spec 74 754 913
spec 7041 1 7042
spec 7037 17 7043
subst 7014 7015 6985 7034 7044
= 6981 4043
refl 6955
law 7047
subst 7046 25 42 4336 7048
subst 7011 7012 6985 7045 7049
refl 6956
law 7051
subst 7010 6955 6985 7050 7052
subst 6984 6986 6980 7009 7053
subst 6983 6956 6980 7054 7052
+ 6978 132
+ 7056 6744
+ 6987 402
+ 7058 6988
= 7059 1
+ 7058 1
= 7061 7003
* 17 742
+ 7063 5
+ 7064 1
+ 7063 8
= 7065 7066
all 7067
spec 23 6978 913
spec 7068 132 7069
spec 7062 6744 7070
subst 7060 6993 6980 7001 7071
+ 7056 5513
+ 7058 6967
= 7074 7061
refl 7073
law 7076
subst 7075 5513 6744 7024 7077
= 6976 7028
= 4181 1
+ 132 6978
spec 5058 6978 5059
= 4181 3256
refl 6914
law 7084
subst 7083 4014 6978 7030 7085
subst 7080 7081 7056 7082 7086
refl 6975
law 7088
subst 7079 6914 7056 7087 7089
subst 6977 7073 7057 7078 7090
subst 6977 7057 6980 7072 7091
subst 6977 6980 6956 7055 7092
= 6973 7028
refl 6971
law 7095
subst 7094 6922 6914 913 7096
subst 6974 6975 6956 7093 7097
* 5 754
+ 6744 402
+ 7099 7100
= 1 6973
+ 7099 402
+ 7103 6744
+ 1698 702
+ 7105 6988
= 7106 1
+ 402 6744
+ 7099 7108
+ 702 6988
+ 1698 7110
+ 1698 1
= 7111 7112
spec 3638 6744 3639
refl 7109
law 7115
subst 7113 7108 7100 7114 7116
+ 7105 1
+ 1698 3272
= 7118 7119
* 117 742
+ 7121 5
+ 7122 1
+ 7121 8
= 7123 7124
all 7125
spec 23 7099 913
spec 7126 402 7127
spec 7120 6744 7128
subst 7107 7109 7101 7117 7129
+ 7103 5513
+ 7105 6967
= 7132 7118
refl 7131
law 7134
subst 7133 5513 6744 7024 7135
= 6972 1
+ 402 7099
spec 3638 7099 3639
= 6972 3272
spec 7022 5 7023
refl 6922
law 7142
subst 7140 4012 7099 7141 7143
subst 7137 7138 7103 7139 7144
subst 7094 6922 7103 7145 7096
subst 6974 7131 7104 7136 7146
subst 6974 7104 7101 7130 7147
subst 7102 6971 7101 7148 7096
+ 7100 7099
+ 6988 702
+ 7151 1698
= 7152 1
+ 6744 7103
+ 6988 7112
+ 6988 1
+ 1698 7156
= 7155 7157
* 132 742
+ 7159 8
+ 7159 1
+ 5 7161
= 7160 7162
all 7163
spec 34 6744 913
spec 7164 7099 7165
spec 7158 402 7166
+ 6744 7138
+ 702 1698
+ 6988 7169
= 7170 7156
refl 7168
law 7172
subst 7171 7138 7103 7139 7173
+ 7151 1
+ 6988 3272
= 7175 7176
+ 7159 5
+ 7178 1
= 7179 7160
all 7180
spec 23 6744 913
spec 7181 402 7182
spec 7177 7099 7183
subst 7153 7168 7154 7174 7184
subst 7153 7154 7101 7167 7185
+ 7100 4012
+ 7151 1699
= 7188 7175
refl 7187
law 7190
subst 7189 4012 7099 7141 7191
+ 1 1699
= 6969 7193
= 6968 1
= 6968 3272
refl 6965
law 7197
subst 7196 5513 6744 7024 7198
subst 7195 7108 7100 7114 7199
refl 6966
law 7201
subst 7194 6965 7100 7200 7202
subst 6970 7187 7150 7192 7203
subst 6970 7150 7101 7186 7204
subst 6970 7101 6971 7149 7205
subst 6970 6971 6956 7098 7206
= 6963 7193
refl 6960
law 7209
subst 7208 5130 6965 913 7210
subst 6964 6966 6956 7207 7211
+ 6780 702
+ 7099 7213
= 1 6963
+ 7213 7099
* 132 752
+ 7217 754
+ 7218 1698
= 7219 1
+ 7099 702
+ 6780 7221
+ 7217 7112
+ 7217 1
+ 1698 7224
= 7223 7225
* 402 742
+ 7227 8
+ 7227 1
+ 5 7229
= 7228 7230
all 7231
spec 34 6780 913
spec 7232 7099 7233
spec 7226 702 7234
+ 702 7099
+ 6780 7236
+ 754 1698
+ 7217 7238
= 7239 7224
= 3276 3269
spec 15 702 913
spec 7241 7099 7242
refl 7237
law 7244
subst 7240 7236 7221 7243 7245
+ 7218 1
+ 7217 3276
= 7247 7248
+ 7227 5
+ 7250 1
= 7251 7228
all 7252
spec 23 6780 913
spec 7253 702 7254
spec 7249 7099 7255
subst 7220 7237 7222 7246 7256
subst 7220 7222 7214 7235 7257
+ 7213 4012
+ 7218 1699
= 7260 7247
refl 7259
law 7262
subst 7261 4012 7099 7141 7263
= 6962 1
+ 702 6780
spec 7241 6780 7242
= 6962 3276
spec 7022 117 7023
refl 5130
law 7270
subst 7268 5129 6780 7269 7271
subst 7265 7266 7213 7267 7272
subst 7208 5130 7213 7273 7210
subst 6964 7259 7216 7264 7274
subst 6964 7216 7214 7258 7275
subst 7215 6960 7214 7276 7210
+ 7099 6780
+ 702 7278
+ 1698 7217
+ 754 7280
= 7281 1
+ 7099 7266
+ 754 7217
+ 1698 7284
= 7285 7112
refl 7283
law 7287
subst 7286 7266 7213 7267 7288
+ 754 7112
+ 1698 3276
= 7290 7291
all 3389
spec 34 702 913
spec 7293 7099 7294
spec 7292 6780 7295
subst 7282 7283 7214 7289 7296
= 6947 3276
= 6946 1
* 754 672
* 752 615
= 7301 1
+ 4012 5129
+ 1699 6961
= 7304 1
+ 7099 5129
+ 1698 6961
= 7307 7112
refl 7306
law 7309
subst 7308 5129 6780 7269 7310
+ 1 6961
= 7304 7312
refl 7303
law 7314
subst 7313 4012 7099 7141 7315
subst 7305 7306 7278 7311 7316
* 752 25
+ 1699 4043
= 7318 7319
spec 7041 5 7042
spec 7320 117 7321
subst 7302 7303 7278 7317 7322
= 6946 4043
spec 3408 5 3409
refl 6953
law 7326
subst 7324 140 672 7325 7327
subst 7299 7300 7278 7323 7328
refl 6954
law 7330
subst 7298 6953 7278 7329 7331
subst 6959 7279 7214 7297 7332
subst 6959 7214 6960 7277 7333
subst 6959 6960 6956 7212 7334
mp 6957 6958 7335
intro 7336
mp 6951 6952 7337
intro 7338
mp 6945 913 7339
intro 7340
gen 7341
mp 6925 913 7342
intro 7343
dne 7344
mp 6936 913 7345
intro 7346
gen 7347
mp 6928 913 7348
intro 7349
dne 7350
mp 6921 913 7351
intro 7352
gen 7353
mp 409 913 7354
intro 7355
dne 7356
mp 6913 913 7357
intro 7358
gen 7359
mp 412 913 7360
intro 7361
dne 7362
intro 7363
intro 7364
gen 7365
gen 7366
gen 7367
gen 7368
mp 435 6906 7369
intro 7370
= 0 59
spec 2454 59 2455
= 221 117
imp 7374 89
all 7375
imp 7376 89
= 221 153
imp 7378 89
all 7379
imp 7380 89
imp 225 7381
imp 7377 7382
spec 394 5 913
spec 7383 1 7384
= 0 5
imp 7386 89
= 2 17
imp 7388 89
all 7389
imp 7390 89
spec 5681 5 5682
spec 102 5 913
mp 7391 7392 7393
subst 196 0 5 913 5686
mp 396 913 7395
intro 7396
mp 7387 7394 7397
mp 387 7385 7398
mp 225 7399 5690
mp 391 7373 7400
= 1 69
refl 59
law 7403
subst 7402 59 0 913 7404
mp 7372 7401 7405
intro 7406
dne 7407
mp 196 913 7408
intro 7409
mp 396 913 913
intro 7411
dne 7412
mp 196 913 7413
intro 7414
mp 397 7410 7415
intro 7416
dne 7417
intro 7418
intro 7419
gen 7420
gen 7421
mp 401 7371 7422
intro 7423
+ 2546 1
= 7425 69
imp 7426 89
all 7427
imp 7428 89
= 221 2546
imp 7430 89
all 7431
imp 7432 89
= 7425 5
imp 7434 89
all 7435
imp 7436 89
imp 7437 225
imp 7433 7438
imp 113 225
imp 387 7440
all 7441
spec 130 51 913
spec 7442 2546 7443
spec 7439 59 7444
= 51 2546
imp 1837 225
spec 115 51 913
spec 7447 2546 7448
= 1 2546
refl 2546
law 7451
subst 7450 2546 51 2593 7452
mp 7446 7449 7453
mp 7433 7445 7454
= 7425 153
imp 7456 89
all 7457
imp 7458 89
imp 225 7459
imp 7377 7460
= 221 132
imp 7462 89
all 7463
imp 7464 89
* 51 17
+ 7466 1
= 7467 436
imp 7468 89
all 7469
imp 7470 89
imp 113 7471
imp 7465 7472
all 7473
= 7467 153
imp 7475 89
all 7476
imp 7477 89
imp 113 7478
imp 7377 7479
all 7480
all 7481
spec 162 51 913
spec 7482 5 7483
spec 7474 51 7484
spec 7461 1 7485
mp 387 7486 913
mp 225 7487 913
mp 7429 7455 7488
intro 7489
intro 7490
gen 7491
gen 7492
mp 395 7424 7493
intro 7494
= 344 17
imp 7496 89
imp 278 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
= 221 274
imp 7505 89
all 7506
imp 7507 89
spec 268 1 913
spec 267 274 7509
+ 51 273
= 7511 274
spec 7506 273 913
= 7511 1
= 1 274
subst 7515 274 2018 2247 2244
= 7511 221
refl 7511
law 7518
subst 7517 273 846 1861 7519
subst 7514 2018 274 7516 7520
mp 7512 7513 7521
intro 7522
mp 7508 7510 7523
= 6439 373
imp 7525 89
all 7526
imp 7527 89
imp 7528 89
all 7529
imp 7530 89
+ 315 273
= 7532 17
+ 5971 2002
= 7534 373
imp 7535 89
all 7536
imp 7537 89
spec 7529 0 913
+ 361 2002
* 288 273
* 274 7541
+ 347 7542
* 273 273
* 5 7544
+ 7543 7545
* 310 7546
+ 309 7547
= 7540 7548
spec 7536 7546 913
= 7534 1
= 5971 1
* 7532 7532
* 7553 7532
* 274 17
+ 7555 273
* 7556 7556
* 7557 7556
= 7558 1
* 7544 273
+ 7560 7547
* 274 361
* 360 273
* 274 7563
+ 7562 7564
* 17 7544
+ 7565 7566
* 310 7567
+ 7560 7568
+ 1 7568
= 7569 7570
= 7560 1
* 2019 846
= 7573 1
* 51 846
* 2018 846
+ 7575 7576
= 7577 1
+ 846 7576
= 7579 2015
= 7576 1
+ 846 2019
spec 2057 2019 2064
* 846 846
+ 7575 7584
= 7585 1
+ 846 7584
= 7587 2015
= 7584 1
+ 846 846
spec 2057 846 2064
+ 7575 7575
= 7592 1
+ 846 7575
= 7594 2015
= 7575 1
* 51 221
+ 2546 55
= 7597 7598
* 51 8
* 51 5
+ 7601 55
= 7600 7602
all 7603
spec 74 51 913
spec 7604 51 7605
spec 7599 51 7606
subst 7596 2589 846 2602 7607
refl 7594
law 7609
subst 7595 7575 846 7608 7610
+ 1 7575
= 7592 7612
refl 7592
law 7614
subst 7613 7575 846 7608 7615
subst 7593 7594 7590 7611 7616
spec 2605 846 2611
subst 7589 7592 7590 7617 7618
subst 7589 7590 2019 7591 7619
refl 7587
law 7621
subst 7588 7584 2019 7620 7622
+ 1 7584
= 7585 7624
refl 7585
law 7626
subst 7625 7575 846 7608 7627
subst 7586 7587 7582 7623 7628
spec 2625 846 2626
subst 7581 7585 7582 7629 7630
subst 7581 7582 2021 7583 7631
refl 7579
law 7633
subst 7580 7576 2021 7632 7634
+ 1 7576
= 7577 7636
refl 7577
law 7638
subst 7637 7575 846 7608 7639
subst 7578 7579 2311 7635 7640
spec 2640 846 2641
subst 7574 7577 2311 7641 7642
subst 7574 2311 2023 2314 7643
* 2019 273
= 7645 2638
refl 7645
law 7647
subst 7646 273 846 1861 7648
* 1 273
= 7560 7650
= 7544 1
* 846 273
= 7653 2603
refl 7653
law 7655
subst 7654 273 846 1861 7656
= 7544 7650
refl 7544
law 7659
subst 7658 273 846 1861 7660
subst 7652 7653 7584 7657 7661
subst 7652 7584 2019 7620 7662
refl 7560
law 7664
subst 7651 7544 2019 7663 7665
subst 7572 7645 7573 7649 7666
subst 7572 7573 2023 7644 7667
subst 7572 2023 309 2381 7668
refl 7561
law 7670
subst 7571 7560 309 7669 7671
+ 7555 1
* 7673 7673
* 7674 7673
* 274 6135
+ 7562 7676
* 17 293
+ 7677 7678
* 310 7679
+ 297 7680
= 7675 7681
spec 353 5 913
spec 7682 273 7683
subst 7559 7561 7548 7672 7684
= 297 7558
= 1 7556
refl 7532
law 7688
subst 7687 7532 17 913 7689
subst 5312 17 7532 7690 5314
refl 7554
law 7692
subst 7686 7532 17 7691 7693
subst 7552 7554 7548 7685 7694
= 1 5971
* 489 1
* 117 525
= 7697 7698
all 5947
spec 86 17 913
spec 7700 17 7701
spec 7699 17 7702
refl 361
law 7704
subst 7696 361 6119 7703 7705
+ 6119 0
add0 6119
law 7708
+ 6119 2002
* 117 489
+ 7711 2002
+ 7711 1
= 7712 7713
refl 7710
law 7715
subst 7714 2002 0 2281 7716
= 7534 2285
refl 7540
law 7719
subst 7718 361 6119 7703 7720
subst 7551 7710 7707 7717 7721
subst 7551 7707 6119 7709 7722
subst 7551 6119 361 7706 7723
subst 7551 361 7548 7695 7724
mp 7549 7550 7725
intro 7726
mp 7538 7539 7727
intro 7728
intro 7729
= 7673 117
subst 7731 1 273 913 913
mp 7533 7730 7732
intro 7733
spec 284 1 913
mp 278 7735 913
mp 197 7736 913
mp 280 7737 913
mp 281 7734 7738
mp 7531 913 7739
intro 7740
= 6439 364
imp 7742 89
all 7743
imp 7744 89
imp 7745 89
all 7746
imp 7747 89
+ 315 51
= 7749 17
= 7534 364
imp 7751 89
all 7752
imp 7753 89
spec 7746 0 913
* 288 51
* 274 7756
+ 347 7757
* 5 2546
+ 7758 7759
* 310 7760
+ 51 7761
= 7540 7762
spec 7752 7760 913
* 7749 7749
* 7765 7749
+ 7555 51
* 7767 7767
* 7768 7767
= 7769 1
* 2546 51
+ 7771 7761
* 360 51
* 274 7773
+ 7562 7774
* 17 2546
+ 7775 7776
* 310 7777
+ 7771 7778
+ 1 7778
= 7779 7780
= 7771 1
= 7771 52
refl 7771
law 7784
subst 7783 2546 51 2593 7785
subst 7782 2546 51 2593 7786
refl 7772
law 7788
subst 7781 7771 51 7787 7789
spec 7682 51 7683
subst 7770 7772 7762 7790 7791
= 297 7769
= 1 7767
refl 7749
law 7795
subst 7794 7749 17 913 7796
subst 5312 17 7749 7797 5314
refl 7766
law 7799
subst 7793 7749 17 7798 7800
subst 7552 7766 7762 7792 7801
subst 7551 361 7762 7802 7724
mp 7763 7764 7803
intro 7804
mp 7754 7755 7805
intro 7806
intro 7807
subst 7731 1 51 913 913
mp 7750 7808 7809
mp 7748 913 7810
intro 7811
dne 7812
mp 7531 913 7813
intro 7814
mp 280 7741 7815
intro 7816
dne 7817
mp 7531 913 7818
intro 7819
= 315 17
spec 545 5 913
= 7555 1
+ 315 0
subst 7731 1 0 913 913
+ 5 5
+ 5 7826
+ 7555 0
= 1 7828
= 7828 1
+ 7827 0
add0 7827
law 7832
= 7828 1868
* 2018 5
* 2018 17
= 7836 1
* 846 5
+ 7601 7838
* 846 17
+ 7466 7840
= 7841 1
+ 5 7838
+ 17 7840
= 7844 25
= 7840 1
+ 7601 7601
+ 7466 7466
= 7848 1
+ 5 7601
+ 17 7466
= 7851 25
spec 56 5 913
refl 7850
law 7854
subst 7852 7601 5 7853 7855
+ 1 7466
= 7848 7857
refl 7847
law 7859
subst 7858 7601 5 7853 7860
subst 7849 7850 7826 7856 7861
spec 2605 5 2611
subst 7846 7847 7826 7862 7863
refl 7843
law 7865
subst 7845 7838 7826 7864 7866
+ 1 7840
= 7841 7868
refl 7839
law 7870
subst 7869 7601 5 7853 7871
subst 7842 7843 7827 7867 7872
spec 2625 5 2626
subst 7837 7839 7827 7873 7874
= 7555 4906
refl 315
law 7877
subst 7876 274 2018 2247 7878
subst 7823 7835 7827 7875 7879
refl 7824
law 7881
subst 7834 315 7827 7880 7882
subst 7830 7831 7827 7833 7883
subst 7829 7824 7827 7884 7882
subst 7823 7827 7824 7885 7880
subst 7823 7824 17 7825 7886
mp 7821 7822 7887
intro 7888
mp 547 913 7889
intro 7890
dne 7891
mp 7531 913 7892
intro 7893
mp 197 7820 7894
intro 7895
dne 7896
intro 7897
mp 7496 913 913
intro 7899
intro 7900
mp 7498 913 7901
intro 7902
dne 7903
mp 7496 7898 7904
intro 7905
mp 278 913 913
intro 7907
intro 7908
mp 7498 913 7909
intro 7910
dne 7911
mp 278 7906 7912
intro 7913
mp 7499 7914 913
mp 7531 913 7915
intro 7916
gen 7917
mp 7501 913 7918
intro 7919
dne 7920
mp 5987 913 7921
intro 7922
gen 7923
mp 7504 7524 7924
intro 7925
dne 7926
intro 7927
intro 7928
gen 7929
mp 383 7495 7930
intro 7931
+ 7555 5
* 7933 7933
* 7934 7933
= 7935 1
* 316 315
+ 7937 318
+ 7938 324
+ 7939 297
* 7555 7555
* 7941 7555
* 7941 5
* 274 7943
+ 7942 7944
* 7555 288
* 274 7946
+ 7945 7947
+ 7948 289
= 7949 1
* 310 347
+ 7951 318
+ 7952 324
+ 7953 297
* 310 7562
+ 7955 7944
+ 7956 7947
+ 7957 289
= 7958 1
+ 7951 319
+ 7960 324
+ 7961 297
* 360 5
* 274 7963
* 310 7964
+ 7955 7965
+ 7966 7947
+ 7967 289
= 7968 1
+ 7960 325
+ 7970 297
* 17 288
* 310 7972
+ 7966 7973
+ 7974 1
+ 7562 7964
+ 7976 7972
* 310 7977
+ 1 7978
= 7975 7979
* 274 5971
* 310 7981
* 489 17
* 274 7983
* 310 7984
+ 7982 7985
+ 7986 332
+ 7987 1
+ 7981 7984
+ 7989 5
* 310 7990
+ 1 7991
= 7988 7992
all 7993
* 274 6438
* 310 7995
+ 7996 330
+ 7997 332
+ 7998 1
+ 7995 17
+ 8000 5
* 310 8001
+ 1 8002
= 7999 8003
all 8004
all 8005
spec 342 347 913
spec 8006 291 8007
spec 7994 294 8008
spec 7980 297 8009
+ 7966 1
+ 8011 289
+ 7974 289
= 8012 8013
= 1 7947
* 7555 293
* 274 8016
* 310 7678
= 8017 8018
spec 327 5 913
spec 8019 1 8020
refl 324
law 8022
subst 8015 324 325 8021 8023
refl 7971
law 8025
subst 8014 325 324 8024 8026
subst 7969 7971 351 8010 8027
+ 7955 1
+ 8029 7947
+ 8030 289
= 8031 7968
= 1 7944
* 7941 1
* 274 8034
* 310 7676
= 8035 8036
spec 321 5 913
spec 8037 1 8038
refl 318
law 8040
subst 8033 318 319 8039 8041
refl 7962
law 8043
subst 8032 319 318 8042 8044
subst 7959 7962 351 8028 8045
+ 1 7944
+ 8047 7947
+ 8048 289
= 8049 7958
= 1 7942
spec 313 5 913
refl 7937
law 8053
subst 8051 7937 7951 8052 8054
refl 7954
law 8056
subst 8050 7951 7937 8055 8057
subst 7950 7954 351 8046 8058
+ 7942 8035
+ 8060 8017
+ 8061 297
= 7675 8062
spec 300 315 913
spec 8063 1 8064
subst 7936 7940 351 8059 8065
gen 8066
gen 8067
mp 354 7932 8068
intro 8069
* 310 132
+ 8071 329
+ 8072 330
+ 8073 5
= 8074 1
+ 117 117
+ 117 8076
+ 117 8077
+ 117 8078
+ 117 8079
+ 117 8080
+ 117 8081
+ 117 8082
+ 17 8083
+ 17 8084
+ 17 8085
+ 17 8086
+ 17 8087
+ 17 8088
+ 17 8089
+ 17 8090
+ 17 8091
+ 5 8092
+ 5 8093
+ 5 8094
+ 5 8095
+ 5 8096
+ 5 8097
+ 5 8098
+ 5 8099
+ 5 8100
+ 1 8101
+ 779 17
* 310 8103
+ 5 8104
= 1 8105
= 8105 8
= 8104 1
+ 5 617
* 2024 8109
+ 17 4518
* 2024 8111
= 8112 1
+ 17 8082
+ 17 8114
+ 17 8115
+ 17 8116
+ 17 8117
+ 17 8118
+ 17 8119
+ 17 8120
+ 5 8121
+ 5 8122
+ 5 8123
+ 5 8124
+ 5 8125
+ 5 8126
+ 5 8127
+ 5 8128
+ 8109 8129
+ 132 132
+ 132 8131
+ 132 8132
+ 132 8133
+ 132 8134
+ 132 8135
+ 132 8136
+ 117 8137
+ 117 8138
+ 117 8139
+ 117 8140
+ 117 8141
+ 117 8142
+ 117 8143
+ 117 8144
+ 17 8145
+ 17 8146
+ 17 8147
+ 17 8148
+ 17 8149
+ 17 8150
+ 17 8151
+ 17 8152
+ 8111 8153
= 8154 1
+ 617 8129
+ 5 8156
+ 4518 8153
+ 17 8158
= 8159 25
= 8158 1
+ 5 8091
+ 5 8162
+ 5 8163
+ 5 8164
+ 5 8165
+ 5 8166
+ 5 8167
+ 5 8168
+ 17 8169
+ 132 8137
+ 117 8171
+ 117 8172
+ 117 8173
+ 117 8174
+ 117 8175
+ 117 8176
+ 117 8177
+ 117 8178
+ 17 8179
+ 17 8180
+ 17 8181
+ 17 8182
+ 17 8183
+ 17 8184
+ 17 8185
+ 17 8186
+ 117 8187
= 8188 1
+ 17 8168
+ 5 8190
+ 117 8186
+ 17 8192
= 8193 25
= 8192 1
+ 17 8167
+ 5 8196
+ 117 8185
+ 17 8198
= 8199 25
= 8198 1
+ 17 8166
+ 5 8202
+ 117 8184
+ 17 8204
= 8205 25
= 8204 1
+ 17 8165
+ 5 8208
+ 117 8183
+ 17 8210
= 8211 25
= 8210 1
+ 17 8164
+ 5 8214
+ 117 8182
+ 17 8216
= 8217 25
= 8216 1
+ 17 8163
+ 5 8220
+ 117 8181
+ 17 8222
= 8223 25
= 8222 1
+ 17 8162
+ 5 8226
+ 117 8180
+ 17 8228
= 8229 25
spec 3605 8091 3608
refl 8227
law 8232
subst 8230 8226 8093 8231 8233
spec 3605 8162 3608
subst 8225 8227 8094 8234 8235
refl 8221
law 8237
subst 8224 8220 8094 8236 8238
spec 3605 8163 3608
subst 8219 8221 8095 8239 8240
refl 8215
law 8242
subst 8218 8214 8095 8241 8243
spec 3605 8164 3608
subst 8213 8215 8096 8244 8245
refl 8209
law 8247
subst 8212 8208 8096 8246 8248
spec 3605 8165 3608
subst 8207 8209 8097 8249 8250
refl 8203
law 8252
subst 8206 8202 8097 8251 8253
spec 3605 8166 3608
subst 8201 8203 8098 8254 8255
refl 8197
law 8257
subst 8200 8196 8098 8256 8258
spec 3605 8167 3608
subst 8195 8197 8099 8259 8260
refl 8191
law 8262
subst 8194 8190 8099 8261 8263
spec 3605 8168 3608
subst 8189 8191 8100 8264 8265
+ 117 8129
+ 17 8267
+ 132 8153
+ 117 8269
= 8270 118
= 8269 1
+ 117 8128
+ 5 8273
+ 132 8152
+ 17 8275
= 8276 25
= 8275 1
+ 117 8127
+ 5 8279
+ 132 8151
+ 17 8281
= 8282 25
= 8281 1
+ 117 8126
+ 5 8285
+ 132 8150
+ 17 8287
= 8288 25
= 8287 1
+ 117 8125
+ 5 8291
+ 132 8149
+ 17 8293
= 8294 25
= 8293 1
+ 117 8124
+ 5 8297
+ 132 8148
+ 17 8299
= 8300 25
= 8299 1
+ 117 8123
+ 5 8303
+ 132 8147
+ 17 8305
= 8306 25
= 8305 1
+ 117 8122
+ 5 8309
+ 132 8146
+ 17 8311
= 8312 25
= 8311 1
+ 117 8121
+ 5 8315
+ 132 8145
+ 17 8317
= 8318 25
= 8317 1
+ 117 8120
+ 17 8321
+ 132 8144
+ 117 8323
= 8324 118
= 8323 1
+ 117 8119
+ 17 8327
+ 132 8143
+ 117 8329
= 8330 118
= 8329 1
+ 117 8118
+ 17 8333
+ 132 8142
+ 117 8335
= 8336 118
= 8335 1
+ 117 8117
+ 17 8339
+ 132 8141
+ 117 8341
= 8342 118
= 8341 1
+ 117 8116
+ 17 8345
+ 132 8140
+ 117 8347
= 8348 118
= 8347 1
+ 117 8115
+ 17 8351
+ 132 8139
+ 117 8353
= 8354 118
= 8353 1
+ 117 8114
+ 17 8357
+ 132 8138
+ 117 8359
= 8360 118
spec 3464 8082 3465
refl 8358
law 8363
subst 8361 8357 8084 8362 8364
spec 3464 8114 3465
subst 8356 8358 8085 8365 8366
refl 8352
law 8368
subst 8355 8351 8085 8367 8369
spec 3464 8115 3465
subst 8350 8352 8086 8370 8371
refl 8346
law 8373
subst 8349 8345 8086 8372 8374
spec 3464 8116 3465
subst 8344 8346 8087 8375 8376
refl 8340
law 8378
subst 8343 8339 8087 8377 8379
spec 3464 8117 3465
subst 8338 8340 8088 8380 8381
refl 8334
law 8383
subst 8337 8333 8088 8382 8384
spec 3464 8118 3465
subst 8332 8334 8089 8385 8386
refl 8328
law 8388
subst 8331 8327 8089 8387 8389
spec 3464 8119 3465
subst 8326 8328 8090 8390 8391
refl 8322
law 8393
subst 8325 8321 8090 8392 8394
spec 3464 8120 3465
subst 8320 8322 8091 8395 8396
refl 8316
law 8398
subst 8319 8315 8091 8397 8399
spec 3472 8121 3473
subst 8314 8316 8162 8400 8401
refl 8310
law 8403
subst 8313 8309 8162 8402 8404
spec 3472 8122 3473
subst 8308 8310 8163 8405 8406
refl 8304
law 8408
subst 8307 8303 8163 8407 8409
spec 3472 8123 3473
subst 8302 8304 8164 8410 8411
refl 8298
law 8413
subst 8301 8297 8164 8412 8414
spec 3472 8124 3473
subst 8296 8298 8165 8415 8416
refl 8292
law 8418
subst 8295 8291 8165 8417 8419
spec 3472 8125 3473
subst 8290 8292 8166 8420 8421
refl 8286
law 8423
subst 8289 8285 8166 8422 8424
spec 3472 8126 3473
subst 8284 8286 8167 8425 8426
refl 8280
law 8428
subst 8283 8279 8167 8427 8429
spec 3472 8127 3473
subst 8278 8280 8168 8430 8431
refl 8274
law 8433
subst 8277 8273 8168 8432 8434
spec 3472 8128 3473
subst 8272 8274 8169 8435 8436
refl 8268
law 8438
subst 8271 8267 8169 8437 8439
spec 5012 8129 5013
subst 8161 8268 8170 8440 8441
subst 8161 8170 8100 8266 8442
refl 8157
law 8444
subst 8160 8156 8100 8443 8445
+ 8111 1
+ 17 4519
= 8447 8448
spec 3589 617 3590
spec 8449 8129 8450
subst 8155 8157 8101 8446 8451
* 51 8109
* 2023 8109
+ 8453 8454
* 51 8111
* 2023 8111
+ 8456 8457
= 8458 1
+ 8109 8454
+ 8111 8457
= 8461 8447
= 8457 1
+ 17 8081
+ 17 8464
+ 17 8465
+ 17 8466
+ 17 8467
+ 17 8468
+ 17 8469
+ 5 8470
+ 5 8471
+ 5 8472
+ 5 8473
+ 5 8474
+ 5 8475
+ 5 8476
+ 8109 8477
+ 117 8136
+ 117 8479
+ 117 8480
+ 117 8481
+ 117 8482
+ 117 8483
+ 117 8484
+ 17 8485
+ 17 8486
+ 17 8487
+ 17 8488
+ 17 8489
+ 17 8490
+ 17 8491
+ 8111 8492
= 8493 1
+ 617 8477
+ 5 8495
+ 4518 8492
+ 17 8497
= 8498 25
= 8497 1
+ 5 8120
+ 5 8501
+ 5 8502
+ 5 8503
+ 5 8504
+ 5 8505
+ 5 8506
+ 17 8507
+ 17 8144
+ 17 8509
+ 17 8510
+ 17 8511
+ 17 8512
+ 17 8513
+ 17 8514
+ 117 8515
= 8516 1
+ 17 8506
+ 5 8518
+ 117 8514
+ 17 8520
= 8521 25
= 8520 1
+ 17 8505
+ 5 8524
+ 117 8513
+ 17 8526
= 8527 25
= 8526 1
+ 17 8504
+ 5 8530
+ 117 8512
+ 17 8532
= 8533 25
= 8532 1
+ 17 8503
+ 5 8536
+ 117 8511
+ 17 8538
= 8539 25
= 8538 1
+ 17 8502
+ 5 8542
+ 117 8510
+ 17 8544
= 8545 25
= 8544 1
+ 17 8501
+ 5 8548
+ 117 8509
+ 17 8550
= 8551 25
spec 3605 8120 3608
refl 8549
law 8554
subst 8552 8548 8122 8553 8555
spec 3605 8501 3608
subst 8547 8549 8123 8556 8557
refl 8543
law 8559
subst 8546 8542 8123 8558 8560
spec 3605 8502 3608
subst 8541 8543 8124 8561 8562
refl 8537
law 8564
subst 8540 8536 8124 8563 8565
spec 3605 8503 3608
subst 8535 8537 8125 8566 8567
refl 8531
law 8569
subst 8534 8530 8125 8568 8570
spec 3605 8504 3608
subst 8529 8531 8126 8571 8572
refl 8525
law 8574
subst 8528 8524 8126 8573 8575
spec 3605 8505 3608
subst 8523 8525 8127 8576 8577
refl 8519
law 8579
subst 8522 8518 8127 8578 8580
spec 3605 8506 3608
subst 8517 8519 8128 8581 8582
+ 117 8477
+ 17 8584
+ 132 8492
+ 117 8586
= 8587 118
= 8586 1
+ 117 8476
+ 5 8590
+ 132 8491
+ 17 8592
= 8593 25
= 8592 1
+ 117 8475
+ 5 8596
+ 132 8490
+ 17 8598
= 8599 25
= 8598 1
+ 117 8474
+ 5 8602
+ 132 8489
+ 17 8604
= 8605 25
= 8604 1
+ 117 8473
+ 5 8608
+ 132 8488
+ 17 8610
= 8611 25
= 8610 1
+ 117 8472
+ 5 8614
+ 132 8487
+ 17 8616
= 8617 25
= 8616 1
+ 117 8471
+ 5 8620
+ 132 8486
+ 17 8622
= 8623 25
= 8622 1
+ 117 8470
+ 5 8626
+ 132 8485
+ 17 8628
= 8629 25
= 8628 1
+ 117 8469
+ 17 8632
+ 132 8484
+ 117 8634
= 8635 118
= 8634 1
+ 117 8468
+ 17 8638
+ 132 8483
+ 117 8640
= 8641 118
= 8640 1
+ 117 8467
+ 17 8644
+ 132 8482
+ 117 8646
= 8647 118
= 8646 1
+ 117 8466
+ 17 8650
+ 132 8481
+ 117 8652
= 8653 118
= 8652 1
+ 117 8465
+ 17 8656
+ 132 8480
+ 117 8658
= 8659 118
= 8658 1
+ 117 8464
+ 17 8662
+ 132 8479
+ 117 8664
= 8665 118
spec 3464 8081 3465
refl 8663
law 8668
subst 8666 8662 8114 8667 8669
spec 3464 8464 3465
subst 8661 8663 8115 8670 8671
refl 8657
law 8673
subst 8660 8656 8115 8672 8674
spec 3464 8465 3465
subst 8655 8657 8116 8675 8676
refl 8651
law 8678
subst 8654 8650 8116 8677 8679
spec 3464 8466 3465
subst 8649 8651 8117 8680 8681
refl 8645
law 8683
subst 8648 8644 8117 8682 8684
spec 3464 8467 3465
subst 8643 8645 8118 8685 8686
refl 8639
law 8688
subst 8642 8638 8118 8687 8689
spec 3464 8468 3465
subst 8637 8639 8119 8690 8691
refl 8633
law 8693
subst 8636 8632 8119 8692 8694
spec 3464 8469 3465
subst 8631 8633 8120 8695 8696
refl 8627
law 8698
subst 8630 8626 8120 8697 8699
spec 3472 8470 3473
subst 8625 8627 8501 8700 8701
refl 8621
law 8703
subst 8624 8620 8501 8702 8704
spec 3472 8471 3473
subst 8619 8621 8502 8705 8706
refl 8615
law 8708
subst 8618 8614 8502 8707 8709
spec 3472 8472 3473
subst 8613 8615 8503 8710 8711
refl 8609
law 8713
subst 8612 8608 8503 8712 8714
spec 3472 8473 3473
subst 8607 8609 8504 8715 8716
refl 8603
law 8718
subst 8606 8602 8504 8717 8719
spec 3472 8474 3473
subst 8601 8603 8505 8720 8721
refl 8597
law 8723
subst 8600 8596 8505 8722 8724
spec 3472 8475 3473
subst 8595 8597 8506 8725 8726
refl 8591
law 8728
subst 8594 8590 8506 8727 8729
spec 3472 8476 3473
subst 8589 8591 8507 8730 8731
refl 8585
law 8733
subst 8588 8584 8507 8732 8734
spec 5012 8477 5013
subst 8500 8585 8508 8735 8736
subst 8500 8508 8128 8583 8737
refl 8496
law 8739
subst 8499 8495 8128 8738 8740
spec 8449 8477 8450
subst 8494 8496 8129 8741 8742
* 2022 8109
+ 8453 8744
* 2022 8111
+ 8456 8746
= 8747 1
+ 8109 8744
+ 8111 8746
= 8750 8447
= 8746 1
+ 17 8080
+ 17 8753
+ 17 8754
+ 17 8755
+ 17 8756
+ 17 8757
+ 5 8758
+ 5 8759
+ 5 8760
+ 5 8761
+ 5 8762
+ 5 8763
+ 8109 8764
+ 117 8135
+ 117 8766
+ 117 8767
+ 117 8768
+ 117 8769
+ 117 8770
+ 17 8771
+ 17 8772
+ 17 8773
+ 17 8774
+ 17 8775
+ 17 8776
+ 8111 8777
= 8778 1
+ 617 8764
+ 5 8780
+ 4518 8777
+ 17 8782
= 8783 25
= 8782 1
+ 5 8469
+ 5 8786
+ 5 8787
+ 5 8788
+ 5 8789
+ 5 8790
+ 17 8791
+ 17 8484
+ 17 8793
+ 17 8794
+ 17 8795
+ 17 8796
+ 17 8797
+ 117 8798
= 8799 1
+ 17 8790
+ 5 8801
+ 117 8797
+ 17 8803
= 8804 25
= 8803 1
+ 17 8789
+ 5 8807
+ 117 8796
+ 17 8809
= 8810 25
= 8809 1
+ 17 8788
+ 5 8813
+ 117 8795
+ 17 8815
= 8816 25
= 8815 1
+ 17 8787
+ 5 8819
+ 117 8794
+ 17 8821
= 8822 25
= 8821 1
+ 17 8786
+ 5 8825
+ 117 8793
+ 17 8827
= 8828 25
spec 3605 8469 3608
refl 8826
law 8831
subst 8829 8825 8471 8830 8832
spec 3605 8786 3608
subst 8824 8826 8472 8833 8834
refl 8820
law 8836
subst 8823 8819 8472 8835 8837
spec 3605 8787 3608
subst 8818 8820 8473 8838 8839
refl 8814
law 8841
subst 8817 8813 8473 8840 8842
spec 3605 8788 3608
subst 8812 8814 8474 8843 8844
refl 8808
law 8846
subst 8811 8807 8474 8845 8847
spec 3605 8789 3608
subst 8806 8808 8475 8848 8849
refl 8802
law 8851
subst 8805 8801 8475 8850 8852
spec 3605 8790 3608
subst 8800 8802 8476 8853 8854
+ 117 8764
+ 17 8856
+ 132 8777
+ 117 8858
= 8859 118
= 8858 1
+ 117 8763
+ 5 8862
+ 132 8776
+ 17 8864
= 8865 25
= 8864 1
+ 117 8762
+ 5 8868
+ 132 8775
+ 17 8870
= 8871 25
= 8870 1
+ 117 8761
+ 5 8874
+ 132 8774
+ 17 8876
= 8877 25
= 8876 1
+ 117 8760
+ 5 8880
+ 132 8773
+ 17 8882
= 8883 25
= 8882 1
+ 117 8759
+ 5 8886
+ 132 8772
+ 17 8888
= 8889 25
= 8888 1
+ 117 8758
+ 5 8892
+ 132 8771
+ 17 8894
= 8895 25
= 8894 1
+ 117 8757
+ 17 8898
+ 132 8770
+ 117 8900
= 8901 118
= 8900 1
+ 117 8756
+ 17 8904
+ 132 8769
+ 117 8906
= 8907 118
= 8906 1
+ 117 8755
+ 17 8910
+ 132 8768
+ 117 8912
= 8913 118
= 8912 1
+ 117 8754
+ 17 8916
+ 132 8767
+ 117 8918
= 8919 118
= 8918 1
+ 117 8753
+ 17 8922
+ 132 8766
+ 117 8924
= 8925 118
spec 3464 8080 3465
refl 8923
law 8928
subst 8926 8922 8464 8927 8929
spec 3464 8753 3465
subst 8921 8923 8465 8930 8931
refl 8917
law 8933
subst 8920 8916 8465 8932 8934
spec 3464 8754 3465
subst 8915 8917 8466 8935 8936
refl 8911
law 8938
subst 8914 8910 8466 8937 8939
spec 3464 8755 3465
subst 8909 8911 8467 8940 8941
refl 8905
law 8943
subst 8908 8904 8467 8942 8944
spec 3464 8756 3465
subst 8903 8905 8468 8945 8946
refl 8899
law 8948
subst 8902 8898 8468 8947 8949
spec 3464 8757 3465
subst 8897 8899 8469 8950 8951
refl 8893
law 8953
subst 8896 8892 8469 8952 8954
spec 3472 8758 3473
subst 8891 8893 8786 8955 8956
refl 8887
law 8958
subst 8890 8886 8786 8957 8959
spec 3472 8759 3473
subst 8885 8887 8787 8960 8961
refl 8881
law 8963
subst 8884 8880 8787 8962 8964
spec 3472 8760 3473
subst 8879 8881 8788 8965 8966
refl 8875
law 8968
subst 8878 8874 8788 8967 8969
spec 3472 8761 3473
subst 8873 8875 8789 8970 8971
refl 8869
law 8973
subst 8872 8868 8789 8972 8974
spec 3472 8762 3473
subst 8867 8869 8790 8975 8976
refl 8863
law 8978
subst 8866 8862 8790 8977 8979
spec 3472 8763 3473
subst 8861 8863 8791 8980 8981
refl 8857
law 8983
subst 8860 8856 8791 8982 8984
spec 5012 8764 5013
subst 8785 8857 8792 8985 8986
subst 8785 8792 8476 8855 8987
refl 8781
law 8989
subst 8784 8780 8476 8988 8990
spec 8449 8764 8450
subst 8779 8781 8477 8991 8992
* 2021 8109
+ 8453 8994
* 2021 8111
+ 8456 8996
= 8997 1
+ 8109 8994
+ 8111 8996
= 9000 8447
= 8996 1
+ 17 8079
+ 17 9003
+ 17 9004
+ 17 9005
+ 17 9006
+ 5 9007
+ 5 9008
+ 5 9009
+ 5 9010
+ 5 9011
+ 8109 9012
+ 117 8134
+ 117 9014
+ 117 9015
+ 117 9016
+ 117 9017
+ 17 9018
+ 17 9019
+ 17 9020
+ 17 9021
+ 17 9022
+ 8111 9023
= 9024 1
+ 617 9012
+ 5 9026
+ 4518 9023
+ 17 9028
= 9029 25
= 9028 1
+ 5 8757
+ 5 9032
+ 5 9033
+ 5 9034
+ 5 9035
+ 17 9036
+ 17 8770
+ 17 9038
+ 17 9039
+ 17 9040
+ 17 9041
+ 117 9042
= 9043 1
+ 17 9035
+ 5 9045
+ 117 9041
+ 17 9047
= 9048 25
= 9047 1
+ 17 9034
+ 5 9051
+ 117 9040
+ 17 9053
= 9054 25
= 9053 1
+ 17 9033
+ 5 9057
+ 117 9039
+ 17 9059
= 9060 25
= 9059 1
+ 17 9032
+ 5 9063
+ 117 9038
+ 17 9065
= 9066 25
spec 3605 8757 3608
refl 9064
law 9069
subst 9067 9063 8759 9068 9070
spec 3605 9032 3608
subst 9062 9064 8760 9071 9072
refl 9058
law 9074
subst 9061 9057 8760 9073 9075
spec 3605 9033 3608
subst 9056 9058 8761 9076 9077
refl 9052
law 9079
subst 9055 9051 8761 9078 9080
spec 3605 9034 3608
subst 9050 9052 8762 9081 9082
refl 9046
law 9084
subst 9049 9045 8762 9083 9085
spec 3605 9035 3608
subst 9044 9046 8763 9086 9087
+ 117 9012
+ 17 9089
+ 132 9023
+ 117 9091
= 9092 118
= 9091 1
+ 117 9011
+ 5 9095
+ 132 9022
+ 17 9097
= 9098 25
= 9097 1
+ 117 9010
+ 5 9101
+ 132 9021
+ 17 9103
= 9104 25
= 9103 1
+ 117 9009
+ 5 9107
+ 132 9020
+ 17 9109
= 9110 25
= 9109 1
+ 117 9008
+ 5 9113
+ 132 9019
+ 17 9115
= 9116 25
= 9115 1
+ 117 9007
+ 5 9119
+ 132 9018
+ 17 9121
= 9122 25
= 9121 1
+ 117 9006
+ 17 9125
+ 132 9017
+ 117 9127
= 9128 118
= 9127 1
+ 117 9005
+ 17 9131
+ 132 9016
+ 117 9133
= 9134 118
= 9133 1
+ 117 9004
+ 17 9137
+ 132 9015
+ 117 9139
= 9140 118
= 9139 1
+ 117 9003
+ 17 9143
+ 132 9014
+ 117 9145
= 9146 118
spec 3464 8079 3465
refl 9144
law 9149
subst 9147 9143 8753 9148 9150
spec 3464 9003 3465
subst 9142 9144 8754 9151 9152
refl 9138
law 9154
subst 9141 9137 8754 9153 9155
spec 3464 9004 3465
subst 9136 9138 8755 9156 9157
refl 9132
law 9159
subst 9135 9131 8755 9158 9160
spec 3464 9005 3465
subst 9130 9132 8756 9161 9162
refl 9126
law 9164
subst 9129 9125 8756 9163 9165
spec 3464 9006 3465
subst 9124 9126 8757 9166 9167
refl 9120
law 9169
subst 9123 9119 8757 9168 9170
spec 3472 9007 3473
subst 9118 9120 9032 9171 9172
refl 9114
law 9174
subst 9117 9113 9032 9173 9175
spec 3472 9008 3473
subst 9112 9114 9033 9176 9177
refl 9108
law 9179
subst 9111 9107 9033 9178 9180
spec 3472 9009 3473
subst 9106 9108 9034 9181 9182
refl 9102
law 9184
subst 9105 9101 9034 9183 9185
spec 3472 9010 3473
subst 9100 9102 9035 9186 9187
refl 9096
law 9189
subst 9099 9095 9035 9188 9190
spec 3472 9011 3473
subst 9094 9096 9036 9191 9192
refl 9090
law 9194
subst 9093 9089 9036 9193 9195
spec 5012 9012 5013
subst 9031 9090 9037 9196 9197
subst 9031 9037 8763 9088 9198
refl 9027
law 9200
subst 9030 9026 8763 9199 9201
spec 8449 9012 8450
subst 9025 9027 8764 9202 9203
* 2020 8109
+ 8453 9205
* 2020 8111
+ 8456 9207
= 9208 1
+ 8109 9205
+ 8111 9207
= 9211 8447
= 9207 1
+ 17 8078
+ 17 9214
+ 17 9215
+ 17 9216
+ 5 9217
+ 5 9218
+ 5 9219
+ 5 9220
+ 8109 9221
+ 117 8133
+ 117 9223
+ 117 9224
+ 117 9225
+ 17 9226
+ 17 9227
+ 17 9228
+ 17 9229
+ 8111 9230
= 9231 1
+ 617 9221
+ 5 9233
+ 4518 9230
+ 17 9235
= 9236 25
= 9235 1
+ 5 9006
+ 5 9239
+ 5 9240
+ 5 9241
+ 17 9242
+ 17 9017
+ 17 9244
+ 17 9245
+ 17 9246
+ 117 9247
= 9248 1
+ 17 9241
+ 5 9250
+ 117 9246
+ 17 9252
= 9253 25
= 9252 1
+ 17 9240
+ 5 9256
+ 117 9245
+ 17 9258
= 9259 25
= 9258 1
+ 17 9239
+ 5 9262
+ 117 9244
+ 17 9264
= 9265 25
spec 3605 9006 3608
refl 9263
law 9268
subst 9266 9262 9008 9267 9269
spec 3605 9239 3608
subst 9261 9263 9009 9270 9271
refl 9257
law 9273
subst 9260 9256 9009 9272 9274
spec 3605 9240 3608
subst 9255 9257 9010 9275 9276
refl 9251
law 9278
subst 9254 9250 9010 9277 9279
spec 3605 9241 3608
subst 9249 9251 9011 9280 9281
+ 117 9221
+ 17 9283
+ 132 9230
+ 117 9285
= 9286 118
= 9285 1
+ 117 9220
+ 5 9289
+ 132 9229
+ 17 9291
= 9292 25
= 9291 1
+ 117 9219
+ 5 9295
+ 132 9228
+ 17 9297
= 9298 25
= 9297 1
+ 117 9218
+ 5 9301
+ 132 9227
+ 17 9303
= 9304 25
= 9303 1
+ 117 9217
+ 5 9307
+ 132 9226
+ 17 9309
= 9310 25
= 9309 1
+ 117 9216
+ 17 9313
+ 132 9225
+ 117 9315
= 9316 118
= 9315 1
+ 117 9215
+ 17 9319
+ 132 9224
+ 117 9321
= 9322 118
= 9321 1
+ 117 9214
+ 17 9325
+ 132 9223
+ 117 9327
= 9328 118
spec 3464 8078 3465
refl 9326
law 9331
subst 9329 9325 9003 9330 9332
spec 3464 9214 3465
subst 9324 9326 9004 9333 9334
refl 9320
law 9336
subst 9323 9319 9004 9335 9337
spec 3464 9215 3465
subst 9318 9320 9005 9338 9339
refl 9314
law 9341
subst 9317 9313 9005 9340 9342
spec 3464 9216 3465
subst 9312 9314 9006 9343 9344
refl 9308
law 9346
subst 9311 9307 9006 9345 9347
spec 3472 9217 3473
subst 9306 9308 9239 9348 9349
refl 9302
law 9351
subst 9305 9301 9239 9350 9352
spec 3472 9218 3473
subst 9300 9302 9240 9353 9354
refl 9296
law 9356
subst 9299 9295 9240 9355 9357
spec 3472 9219 3473
subst 9294 9296 9241 9358 9359
refl 9290
law 9361
subst 9293 9289 9241 9360 9362
spec 3472 9220 3473
subst 9288 9290 9242 9363 9364
refl 9284
law 9366
subst 9287 9283 9242 9365 9367
spec 5012 9221 5013
subst 9238 9284 9243 9368 9369
subst 9238 9243 9011 9282 9370
refl 9234
law 9372
subst 9237 9233 9011 9371 9373
spec 8449 9221 8450
subst 9232 9234 9012 9374 9375
* 2019 8109
+ 8453 9377
* 2019 8111
+ 8456 9379
= 9380 1
+ 8109 9377
+ 8111 9379
= 9383 8447
= 9379 1
+ 17 8077
+ 17 9386
+ 17 9387
+ 5 9388
+ 5 9389
+ 5 9390
+ 8109 9391
+ 117 8132
+ 117 9393
+ 117 9394
+ 17 9395
+ 17 9396
+ 17 9397
+ 8111 9398
= 9399 1
+ 617 9391
+ 5 9401
+ 4518 9398
+ 17 9403
= 9404 25
= 9403 1
+ 5 9216
+ 5 9407
+ 5 9408
+ 17 9409
+ 17 9225
+ 17 9411
+ 17 9412
+ 117 9413
= 9414 1
+ 17 9408
+ 5 9416
+ 117 9412
+ 17 9418
= 9419 25
= 9418 1
+ 17 9407
+ 5 9422
+ 117 9411
+ 17 9424
= 9425 25
spec 3605 9216 3608
refl 9423
law 9428
subst 9426 9422 9218 9427 9429
spec 3605 9407 3608
subst 9421 9423 9219 9430 9431
refl 9417
law 9433
subst 9420 9416 9219 9432 9434
spec 3605 9408 3608
subst 9415 9417 9220 9435 9436
+ 117 9391
+ 17 9438
+ 132 9398
+ 117 9440
= 9441 118
= 9440 1
+ 117 9390
+ 5 9444
+ 132 9397
+ 17 9446
= 9447 25
= 9446 1
+ 117 9389
+ 5 9450
+ 132 9396
+ 17 9452
= 9453 25
= 9452 1
+ 117 9388
+ 5 9456
+ 132 9395
+ 17 9458
= 9459 25
= 9458 1
+ 117 9387
+ 17 9462
+ 132 9394
+ 117 9464
= 9465 118
= 9464 1
+ 117 9386
+ 17 9468
+ 132 9393
+ 117 9470
= 9471 118
spec 3464 8077 3465
refl 9469
law 9474
subst 9472 9468 9214 9473 9475
spec 3464 9386 3465
subst 9467 9469 9215 9476 9477
refl 9463
law 9479
subst 9466 9462 9215 9478 9480
spec 3464 9387 3465
subst 9461 9463 9216 9481 9482
refl 9457
law 9484
subst 9460 9456 9216 9483 9485
spec 3472 9388 3473
subst 9455 9457 9407 9486 9487
refl 9451
law 9489
subst 9454 9450 9407 9488 9490
spec 3472 9389 3473
subst 9449 9451 9408 9491 9492
refl 9445
law 9494
subst 9448 9444 9408 9493 9495
spec 3472 9390 3473
subst 9443 9445 9409 9496 9497
refl 9439
law 9499
subst 9442 9438 9409 9498 9500
spec 5012 9391 5013
subst 9406 9439 9410 9501 9502
subst 9406 9410 9220 9437 9503
refl 9402
law 9505
subst 9405 9401 9220 9504 9506
spec 8449 9391 8450
subst 9400 9402 9221 9507 9508
* 2018 8109
+ 8453 9510
* 2018 8111
+ 8456 9512
= 9513 1
+ 8109 9510
+ 8111 9512
= 9516 8447
= 9512 1
+ 17 8076
+ 17 9519
+ 5 9520
+ 5 9521
+ 8109 9522
+ 117 8131
+ 117 9524
+ 17 9525
+ 17 9526
+ 8111 9527
= 9528 1
+ 617 9522
+ 5 9530
+ 4518 9527
+ 17 9532
= 9533 25
= 9532 1
+ 5 9387
+ 5 9536
+ 17 9537
+ 17 9394
+ 17 9539
+ 117 9540
= 9541 1
+ 17 9536
+ 5 9543
+ 117 9539
+ 17 9545
= 9546 25
spec 3605 9387 3608
refl 9544
law 9549
subst 9547 9543 9389 9548 9550
spec 3605 9536 3608
subst 9542 9544 9390 9551 9552
+ 117 9522
+ 17 9554
+ 132 9527
+ 117 9556
= 9557 118
= 9556 1
+ 117 9521
+ 5 9560
+ 132 9526
+ 17 9562
= 9563 25
= 9562 1
+ 117 9520
+ 5 9566
+ 132 9525
+ 17 9568
= 9569 25
= 9568 1
+ 117 9519
+ 17 9572
+ 132 9524
+ 117 9574
= 9575 118
spec 3464 8076 3465
refl 9573
law 9578
subst 9576 9572 9386 9577 9579
spec 3464 9519 3465
subst 9571 9573 9387 9580 9581
refl 9567
law 9583
subst 9570 9566 9387 9582 9584
spec 3472 9520 3473
subst 9565 9567 9536 9585 9586
refl 9561
law 9588
subst 9564 9560 9536 9587 9589
spec 3472 9521 3473
subst 9559 9561 9537 9590 9591
refl 9555
law 9593
subst 9558 9554 9537 9592 9594
spec 5012 9522 5013
subst 9535 9555 9538 9595 9596
subst 9535 9538 9390 9553 9597
refl 9531
law 9599
subst 9534 9530 9390 9598 9600
spec 8449 9522 8450
subst 9529 9531 9391 9601 9602
* 846 8109
+ 8453 9604
* 846 8111
+ 8456 9606
= 9607 1
+ 8109 9604
+ 8111 9606
= 9610 8447
= 9606 1
+ 8109 8109
+ 8111 8111
= 9614 1
+ 617 8109
+ 5 9616
+ 4518 8111
+ 17 9618
= 9619 25
= 9618 1
+ 5 9519
+ 17 9622
spec 3605 9519 3608
+ 117 8109
+ 17 9625
+ 132 8111
+ 117 9627
= 9628 118
= 9627 1
+ 117 617
+ 5 9631
+ 132 4518
+ 17 9633
= 9634 25
spec 3464 117 3465
refl 9632
law 9637
subst 9635 9631 9519 9636 9638
spec 3472 617 3473
subst 9630 9632 9622 9639 9640
refl 9626
law 9642
subst 9629 9625 9622 9641 9643
spec 5012 8109 5013
subst 9621 9626 9623 9644 9645
subst 9621 9623 9521 9624 9646
refl 9617
law 9648
subst 9620 9616 9521 9647 9649
spec 8449 8109 8450
subst 9615 9617 9522 9650 9651
+ 8453 8453
+ 8456 8456
= 9654 1
+ 8109 8453
+ 8111 8456
= 9657 8447
= 8456 1
* 51 617
+ 7601 9660
* 51 4518
+ 7466 9662
= 9663 1
+ 5 9660
+ 17 9662
= 9666 25
= 9662 1
* 51 117
+ 7466 9669
* 51 132
+ 9669 9671
= 9672 1
+ 17 9669
+ 117 9671
= 9675 118
spec 56 117 913
refl 9674
law 9678
subst 9676 9669 117 9677 9679
+ 1 9671
= 9672 9681
spec 56 17 913
refl 9670
law 9684
subst 9682 7466 17 9683 9685
subst 9673 9674 617 9680 9686
* 51 118
+ 9669 55
= 9688 9689
spec 7604 17 7605
spec 9690 117 9691
subst 9668 9670 617 9687 9692
refl 9665
law 9694
subst 9667 9660 617 9693 9695
+ 1 9662
= 9663 9697
refl 9661
law 9699
subst 9698 7601 5 7853 9700
subst 9664 9665 8109 9696 9701
* 51 25
+ 7466 55
= 9703 9704
spec 7604 5 7605
spec 9705 617 9706
subst 9659 9661 8109 9702 9707
refl 9656
law 9709
subst 9658 8453 8109 9708 9710
+ 1 8456
= 9654 9712
refl 9653
law 9714
subst 9713 8453 8109 9708 9715
subst 9655 9656 9613 9711 9716
spec 2605 8109 2611
subst 9612 9653 9613 9717 9718
subst 9612 9613 9522 9652 9719
refl 9609
law 9721
subst 9611 9604 9522 9720 9722
+ 1 9606
= 9607 9724
refl 9605
law 9726
subst 9725 8453 8109 9708 9727
subst 9608 9609 9523 9723 9728
spec 2625 8109 2626
subst 9518 9605 9523 9729 9730
subst 9518 9523 9391 9603 9731
refl 9515
law 9733
subst 9517 9510 9391 9732 9734
+ 1 9512
= 9513 9736
refl 9511
law 9738
subst 9737 8453 8109 9708 9739
subst 9514 9515 9392 9735 9740
spec 2640 8109 2641
subst 9385 9511 9392 9741 9742
subst 9385 9392 9221 9509 9743
refl 9382
law 9745
subst 9384 9377 9221 9744 9746
+ 1 9379
= 9380 9748
refl 9378
law 9750
subst 9749 8453 8109 9708 9751
subst 9381 9382 9222 9747 9752
spec 2655 8109 2656
subst 9213 9378 9222 9753 9754
subst 9213 9222 9012 9376 9755
refl 9210
law 9757
subst 9212 9205 9012 9756 9758
+ 1 9207
= 9208 9760
refl 9206
law 9762
subst 9761 8453 8109 9708 9763
subst 9209 9210 9013 9759 9764
spec 2670 8109 2671
subst 9002 9206 9013 9765 9766
subst 9002 9013 8764 9204 9767
refl 8999
law 9769
subst 9001 8994 8764 9768 9770
+ 1 8996
= 8997 9772
refl 8995
law 9774
subst 9773 8453 8109 9708 9775
subst 8998 8999 8765 9771 9776
spec 2685 8109 2686
subst 8752 8995 8765 9777 9778
subst 8752 8765 8477 8993 9779
refl 8749
law 9781
subst 8751 8744 8477 9780 9782
+ 1 8746
= 8747 9784
refl 8745
law 9786
subst 9785 8453 8109 9708 9787
subst 8748 8749 8478 9783 9788
spec 2700 8109 2701
subst 8463 8745 8478 9789 9790
subst 8463 8478 8129 8743 9791
refl 8460
law 9793
subst 8462 8454 8129 9792 9794
+ 1 8457
= 8458 9796
refl 8455
law 9798
subst 9797 8453 8109 9708 9799
subst 8459 8460 8130 9795 9800
spec 2715 8109 2716
subst 8113 8455 8130 9801 9802
subst 8113 8130 8101 8452 9803
* 2024 336
* 2024 8103
= 9806 2713
= 8103 1
+ 617 5
+ 4518 17
= 9810 1
+ 17 672
spec 3605 117 3608
+ 17 140
+ 117 138
= 9815 118
refl 9814
law 9817
subst 9816 140 672 7325 9818
spec 5012 5 5013
subst 9811 9814 9812 9819 9820
subst 9811 9812 8109 9813 9821
= 8103 42
refl 336
law 9824
subst 9823 335 617 5380 9825
subst 9808 9809 8109 9822 9826
refl 9805
law 9828
subst 9807 336 8109 9827 9829
* 1 8103
= 8104 9831
refl 337
law 9833
subst 9832 310 2024 2277 9834
subst 8108 9805 8110 9830 9835
subst 8108 8110 8101 9804 9836
refl 338
law 9838
subst 8107 337 8101 9837 9839
subst 8106 338 8102 9840 9839
+ 8101 1
+ 117 8179
+ 17 9843
+ 17 9844
+ 17 9845
+ 17 9846
+ 17 9847
+ 17 9848
+ 17 9849
+ 17 9850
+ 17 9851
+ 9852 5
= 9853 1
+ 1 8100
+ 5 9855
+ 5 118
= 3587 9857
all 9858
spec 34 5 913
spec 9859 1 9860
spec 32 8100 9861
+ 8100 1
+ 5 9863
+ 9851 5
+ 17 9865
= 9866 25
= 9865 1
+ 1 8099
+ 5 9869
spec 32 8099 9861
+ 8099 1
+ 5 9872
+ 9850 5
+ 17 9874
= 9875 25
= 9874 1
+ 1 8098
+ 5 9878
spec 32 8098 9861
+ 8098 1
+ 5 9881
+ 9849 5
+ 17 9883
= 9884 25
= 9883 1
+ 1 8097
+ 5 9887
spec 32 8097 9861
+ 8097 1
+ 5 9890
+ 9848 5
+ 17 9892
= 9893 25
= 9892 1
+ 1 8096
+ 5 9896
spec 32 8096 9861
+ 8096 1
+ 5 9899
+ 9847 5
+ 17 9901
= 9902 25
= 9901 1
+ 1 8095
+ 5 9905
spec 32 8095 9861
+ 8095 1
+ 5 9908
+ 9846 5
+ 17 9910
= 9911 25
= 9910 1
+ 1 8094
+ 5 9914
spec 32 8094 9861
+ 8094 1
+ 5 9917
+ 9845 5
+ 17 9919
= 9920 25
= 9919 1
+ 1 8093
+ 5 9923
spec 32 8093 9861
+ 8093 1
+ 5 9926
+ 9844 5
+ 17 9928
= 9929 25
= 9928 1
+ 1 8092
+ 5 9932
spec 32 8092 9861
+ 8092 1
+ 5 9935
+ 9843 5
+ 17 9937
= 9938 25
= 9937 1
+ 1 8091
+ 17 9941
spec 3606 1 3607
spec 9858 8091 9943
+ 8091 1
+ 17 9945
+ 8179 5
+ 117 9947
= 9948 118
= 9947 1
+ 1 8090
+ 17 9951
spec 9858 8090 9943
+ 8090 1
+ 17 9954
+ 8178 5
+ 117 9956
= 9957 118
= 9956 1
+ 1 8089
+ 17 9960
spec 9858 8089 9943
+ 8089 1
+ 17 9963
+ 8177 5
+ 117 9965
= 9966 118
= 9965 1
+ 1 8088
+ 17 9969
spec 9858 8088 9943
+ 8088 1
+ 17 9972
+ 8176 5
+ 117 9974
= 9975 118
= 9974 1
+ 1 8087
+ 17 9978
spec 9858 8087 9943
+ 8087 1
+ 17 9981
+ 8175 5
+ 117 9983
= 9984 118
= 9983 1
+ 1 8086
+ 17 9987
spec 9858 8086 9943
+ 8086 1
+ 17 9990
+ 8174 5
+ 117 9992
= 9993 118
= 9992 1
+ 1 8085
+ 17 9996
spec 9858 8085 9943
+ 8085 1
+ 17 9999
+ 8173 5
+ 117 10001
= 10002 118
= 10001 1
+ 1 8084
+ 17 10005
spec 9858 8084 9943
+ 8084 1
+ 17 10008
+ 8172 5
+ 117 10010
= 10011 118
= 10010 1
+ 1 8083
+ 17 10014
spec 9858 8083 9943
+ 8083 1
+ 17 10017
+ 8171 5
+ 117 10019
= 10020 118
= 10019 1
+ 1 8082
+ 117 10023
spec 3254 8082 3261
+ 8082 1
+ 117 10026
+ 8137 5
+ 132 10028
= 10029 133
= 10028 1
+ 1 8081
+ 117 10032
spec 3254 8081 3261
+ 8081 1
+ 117 10035
+ 8136 5
+ 132 10037
= 10038 133
= 10037 1
+ 1 8080
+ 117 10041
spec 3254 8080 3261
+ 8080 1
+ 117 10044
+ 8135 5
+ 132 10046
= 10047 133
= 10046 1
+ 1 8079
+ 117 10050
spec 3254 8079 3261
+ 8079 1
+ 117 10053
+ 8134 5
+ 132 10055
= 10056 133
= 10055 1
+ 1 8078
+ 117 10059
spec 3254 8078 3261
+ 8078 1
+ 117 10062
+ 8133 5
+ 132 10064
= 10065 133
= 10064 1
+ 1 8077
+ 117 10068
spec 3254 8077 3261
+ 8077 1
+ 117 10071
+ 8132 5
+ 132 10073
= 10074 133
= 10073 1
+ 1 8076
+ 117 10077
spec 3254 8076 3261
+ 8076 1
+ 117 10080
+ 8131 5
+ 132 10082
= 10083 133
= 10082 1
+ 117 3355
spec 3254 117 3261
+ 117 118
+ 132 3235
= 10089 133
refl 10088
law 10091
subst 10090 118 3355 3410 10092
+ 8131 1
+ 132 133
= 10094 10095
spec 3314 117 3315
spec 10096 1 10097
subst 10085 10088 10086 10093 10098
subst 10085 10086 10077 10087 10099
refl 10081
law 10101
subst 10084 10080 10077 10100 10102
+ 8132 1
+ 132 10094
= 10104 10105
spec 3314 8076 3315
spec 10106 1 10107
subst 10076 10081 10078 10103 10108
subst 10076 10078 10068 10079 10109
refl 10072
law 10111
subst 10075 10071 10068 10110 10112
+ 8133 1
+ 132 10104
= 10114 10115
spec 3314 8077 3315
spec 10116 1 10117
subst 10067 10072 10069 10113 10118
subst 10067 10069 10059 10070 10119
refl 10063
law 10121
subst 10066 10062 10059 10120 10122
+ 8134 1
+ 132 10114
= 10124 10125
spec 3314 8078 3315
spec 10126 1 10127
subst 10058 10063 10060 10123 10128
subst 10058 10060 10050 10061 10129
refl 10054
law 10131
subst 10057 10053 10050 10130 10132
+ 8135 1
+ 132 10124
= 10134 10135
spec 3314 8079 3315
spec 10136 1 10137
subst 10049 10054 10051 10133 10138
subst 10049 10051 10041 10052 10139
refl 10045
law 10141
subst 10048 10044 10041 10140 10142
+ 8136 1
+ 132 10134
= 10144 10145
spec 3314 8080 3315
spec 10146 1 10147
subst 10040 10045 10042 10143 10148
subst 10040 10042 10032 10043 10149
refl 10036
law 10151
subst 10039 10035 10032 10150 10152
+ 8137 1
+ 132 10144
= 10154 10155
spec 3314 8081 3315
spec 10156 1 10157
subst 10031 10036 10033 10153 10158
subst 10031 10033 10023 10034 10159
refl 10027
law 10161
subst 10030 10026 10023 10160 10162
+ 8171 1
+ 132 10154
= 10164 10165
spec 3314 8082 3315
spec 10166 1 10167
subst 10022 10027 10024 10163 10168
subst 10022 10024 10014 10025 10169
refl 10018
law 10171
subst 10021 10017 10014 10170 10172
+ 8172 1
+ 117 10164
= 10174 10175
spec 3576 8083 3577
spec 10176 1 10177
subst 10013 10018 10015 10173 10178
subst 10013 10015 10005 10016 10179
refl 10009
law 10181
subst 10012 10008 10005 10180 10182
+ 8173 1
+ 117 10174
= 10184 10185
spec 3576 8084 3577
spec 10186 1 10187
subst 10004 10009 10006 10183 10188
subst 10004 10006 9996 10007 10189
refl 10000
law 10191
subst 10003 9999 9996 10190 10192
+ 8174 1
+ 117 10184
= 10194 10195
spec 3576 8085 3577
spec 10196 1 10197
subst 9995 10000 9997 10193 10198
subst 9995 9997 9987 9998 10199
refl 9991
law 10201
subst 9994 9990 9987 10200 10202
+ 8175 1
+ 117 10194
= 10204 10205
spec 3576 8086 3577
spec 10206 1 10207
subst 9986 9991 9988 10203 10208
subst 9986 9988 9978 9989 10209
refl 9982
law 10211
subst 9985 9981 9978 10210 10212
+ 8176 1
+ 117 10204
= 10214 10215
spec 3576 8087 3577
spec 10216 1 10217
subst 9977 9982 9979 10213 10218
subst 9977 9979 9969 9980 10219
refl 9973
law 10221
subst 9976 9972 9969 10220 10222
+ 8177 1
+ 117 10214
= 10224 10225
spec 3576 8088 3577
spec 10226 1 10227
subst 9968 9973 9970 10223 10228
subst 9968 9970 9960 9971 10229
refl 9964
law 10231
subst 9967 9963 9960 10230 10232
+ 8178 1
+ 117 10224
= 10234 10235
spec 3576 8089 3577
spec 10236 1 10237
subst 9959 9964 9961 10233 10238
subst 9959 9961 9951 9962 10239
refl 9955
law 10241
subst 9958 9954 9951 10240 10242
+ 8179 1
+ 117 10234
= 10244 10245
spec 3576 8090 3577
spec 10246 1 10247
subst 9950 9955 9952 10243 10248
subst 9950 9952 9941 9953 10249
refl 9946
law 10251
subst 9949 9945 9941 10250 10252
+ 9843 1
+ 117 10244
= 10254 10255
spec 3576 8091 3577
spec 10256 1 10257
subst 9940 9946 9942 10253 10258
subst 9940 9942 9932 9944 10259
refl 9936
law 10261
subst 9939 9935 9932 10260 10262
+ 9844 1
+ 17 10254
= 10264 10265
spec 3589 8092 3590
spec 10266 1 10267
subst 9931 9936 9933 10263 10268
subst 9931 9933 9923 9934 10269
refl 9927
law 10271
subst 9930 9926 9923 10270 10272
+ 9845 1
+ 17 10264
= 10274 10275
spec 3589 8093 3590
spec 10276 1 10277
subst 9922 9927 9924 10273 10278
subst 9922 9924 9914 9925 10279
refl 9918
law 10281
subst 9921 9917 9914 10280 10282
+ 9846 1
+ 17 10274
= 10284 10285
spec 3589 8094 3590
spec 10286 1 10287
subst 9913 9918 9915 10283 10288
subst 9913 9915 9905 9916 10289
refl 9909
law 10291
subst 9912 9908 9905 10290 10292
+ 9847 1
+ 17 10284
= 10294 10295
spec 3589 8095 3590
spec 10296 1 10297
subst 9904 9909 9906 10293 10298
subst 9904 9906 9896 9907 10299
refl 9900
law 10301
subst 9903 9899 9896 10300 10302
+ 9848 1
+ 17 10294
= 10304 10305
spec 3589 8096 3590
spec 10306 1 10307
subst 9895 9900 9897 10303 10308
subst 9895 9897 9887 9898 10309
refl 9891
law 10311
subst 9894 9890 9887 10310 10312
+ 9849 1
+ 17 10304
= 10314 10315
spec 3589 8097 3590
spec 10316 1 10317
subst 9886 9891 9888 10313 10318
subst 9886 9888 9878 9889 10319
refl 9882
law 10321
subst 9885 9881 9878 10320 10322
+ 9850 1
+ 17 10314
= 10324 10325
spec 3589 8098 3590
spec 10326 1 10327
subst 9877 9882 9879 10323 10328
subst 9877 9879 9869 9880 10329
refl 9873
law 10331
subst 9876 9872 9869 10330 10332
+ 9851 1
+ 17 10324
= 10334 10335
spec 3589 8099 3590
spec 10336 1 10337
subst 9868 9873 9870 10333 10338
subst 9868 9870 9855 9871 10339
refl 9864
law 10341
subst 9867 9863 9855 10340 10342
+ 9852 1
+ 17 10334
= 10344 10345
spec 3589 8100 3590
spec 10346 1 10347
subst 9854 9864 9856 10343 10348
subst 9854 9856 8102 9862 10349
= 8074 13
= 8073 1
+ 5 7827
+ 5 10353
+ 5 10354
+ 5 10355
+ 5 10356
+ 5 10357
+ 8092 10358
+ 17 17
+ 17 10360
+ 17 10361
+ 17 10362
+ 17 10363
+ 17 10364
+ 17 10365
+ 17 10366
+ 9843 10367
= 10368 1
+ 5 8169
+ 17 10370
+ 17 8187
+ 117 10372
= 10373 1
+ 5 8170
+ 17 8188
= 10376 25
refl 10375
law 10378
subst 10377 8170 8100 8266 10379
spec 3605 8169 3608
subst 10374 10375 8101 10380 10381
+ 8091 10358
+ 17 10383
+ 8179 10367
+ 117 10385
= 10386 118
= 10385 1
+ 5 8090
+ 5 10389
+ 5 10390
+ 5 10391
+ 5 10392
+ 5 10393
+ 5 10394
+ 5 10395
+ 5 10396
+ 17 10397
+ 17 8178
+ 17 10399
+ 17 10400
+ 17 10401
+ 17 10402
+ 17 10403
+ 17 10404
+ 17 10405
+ 17 10406
+ 117 10407
= 10408 1
+ 17 10396
+ 5 10410
+ 117 10406
+ 17 10412
= 10413 25
= 10412 1
+ 17 10395
+ 5 10416
+ 117 10405
+ 17 10418
= 10419 25
= 10418 1
+ 17 10394
+ 5 10422
+ 117 10404
+ 17 10424
= 10425 25
= 10424 1
+ 17 10393
+ 5 10428
+ 117 10403
+ 17 10430
= 10431 25
= 10430 1
+ 17 10392
+ 5 10434
+ 117 10402
+ 17 10436
= 10437 25
= 10436 1
+ 17 10391
+ 5 10440
+ 117 10401
+ 17 10442
= 10443 25
= 10442 1
+ 17 10390
+ 5 10446
+ 117 10400
+ 17 10448
= 10449 25
= 10448 1
+ 17 10389
+ 5 10452
+ 117 10399
+ 17 10454
= 10455 25
spec 3605 8090 3608
refl 10453
law 10458
subst 10456 10452 8162 10457 10459
spec 3605 10389 3608
subst 10451 10453 8163 10460 10461
refl 10447
law 10463
subst 10450 10446 8163 10462 10464
spec 3605 10390 3608
subst 10445 10447 8164 10465 10466
refl 10441
law 10468
subst 10444 10440 8164 10467 10469
spec 3605 10391 3608
subst 10439 10441 8165 10470 10471
refl 10435
law 10473
subst 10438 10434 8165 10472 10474
spec 3605 10392 3608
subst 10433 10435 8166 10475 10476
refl 10429
law 10478
subst 10432 10428 8166 10477 10479
spec 3605 10393 3608
subst 10427 10429 8167 10480 10481
refl 10423
law 10483
subst 10426 10422 8167 10482 10484
spec 3605 10394 3608
subst 10421 10423 8168 10485 10486
refl 10417
law 10488
subst 10420 10416 8168 10487 10489
spec 3605 10395 3608
subst 10415 10417 8169 10490 10491
refl 10411
law 10493
subst 10414 10410 8169 10492 10494
spec 3605 10396 3608
subst 10409 10411 10370 10495 10496
+ 8090 10358
+ 17 10498
+ 8178 10367
+ 117 10500
= 10501 118
= 10500 1
+ 5 8089
+ 5 10504
+ 5 10505
+ 5 10506
+ 5 10507
+ 5 10508
+ 5 10509
+ 5 10510
+ 5 10511
+ 17 10512
+ 17 8177
+ 17 10514
+ 17 10515
+ 17 10516
+ 17 10517
+ 17 10518
+ 17 10519
+ 17 10520
+ 17 10521
+ 117 10522
= 10523 1
+ 17 10511
+ 5 10525
+ 117 10521
+ 17 10527
= 10528 25
= 10527 1
+ 17 10510
+ 5 10531
+ 117 10520
+ 17 10533
= 10534 25
= 10533 1
+ 17 10509
+ 5 10537
+ 117 10519
+ 17 10539
= 10540 25
= 10539 1
+ 17 10508
+ 5 10543
+ 117 10518
+ 17 10545
= 10546 25
= 10545 1
+ 17 10507
+ 5 10549
+ 117 10517
+ 17 10551
= 10552 25
= 10551 1
+ 17 10506
+ 5 10555
+ 117 10516
+ 17 10557
= 10558 25
= 10557 1
+ 17 10505
+ 5 10561
+ 117 10515
+ 17 10563
= 10564 25
= 10563 1
+ 17 10504
+ 5 10567
+ 117 10514
+ 17 10569
= 10570 25
spec 3605 8089 3608
refl 10568
law 10573
subst 10571 10567 10389 10572 10574
spec 3605 10504 3608
subst 10566 10568 10390 10575 10576
refl 10562
law 10578
subst 10565 10561 10390 10577 10579
spec 3605 10505 3608
subst 10560 10562 10391 10580 10581
refl 10556
law 10583
subst 10559 10555 10391 10582 10584
spec 3605 10506 3608
subst 10554 10556 10392 10585 10586
refl 10550
law 10588
subst 10553 10549 10392 10587 10589
spec 3605 10507 3608
subst 10548 10550 10393 10590 10591
refl 10544
law 10593
subst 10547 10543 10393 10592 10594
spec 3605 10508 3608
subst 10542 10544 10394 10595 10596
refl 10538
law 10598
subst 10541 10537 10394 10597 10599
spec 3605 10509 3608
subst 10536 10538 10395 10600 10601
refl 10532
law 10603
subst 10535 10531 10395 10602 10604
spec 3605 10510 3608
subst 10530 10532 10396 10605 10606
refl 10526
law 10608
subst 10529 10525 10396 10607 10609
spec 3605 10511 3608
subst 10524 10526 10397 10610 10611
+ 8089 10358
+ 17 10613
+ 8177 10367
+ 117 10615
= 10616 118
= 10615 1
+ 5 8088
+ 5 10619
+ 5 10620
+ 5 10621
+ 5 10622
+ 5 10623
+ 5 10624
+ 5 10625
+ 5 10626
+ 17 10627
+ 17 8176
+ 17 10629
+ 17 10630
+ 17 10631
+ 17 10632
+ 17 10633
+ 17 10634
+ 17 10635
+ 17 10636
+ 117 10637
= 10638 1
+ 17 10626
+ 5 10640
+ 117 10636
+ 17 10642
= 10643 25
= 10642 1
+ 17 10625
+ 5 10646
+ 117 10635
+ 17 10648
= 10649 25
= 10648 1
+ 17 10624
+ 5 10652
+ 117 10634
+ 17 10654
= 10655 25
= 10654 1
+ 17 10623
+ 5 10658
+ 117 10633
+ 17 10660
= 10661 25
= 10660 1
+ 17 10622
+ 5 10664
+ 117 10632
+ 17 10666
= 10667 25
= 10666 1
+ 17 10621
+ 5 10670
+ 117 10631
+ 17 10672
= 10673 25
= 10672 1
+ 17 10620
+ 5 10676
+ 117 10630
+ 17 10678
= 10679 25
= 10678 1
+ 17 10619
+ 5 10682
+ 117 10629
+ 17 10684
= 10685 25
spec 3605 8088 3608
refl 10683
law 10688
subst 10686 10682 10504 10687 10689
spec 3605 10619 3608
subst 10681 10683 10505 10690 10691
refl 10677
law 10693
subst 10680 10676 10505 10692 10694
spec 3605 10620 3608
subst 10675 10677 10506 10695 10696
refl 10671
law 10698
subst 10674 10670 10506 10697 10699
spec 3605 10621 3608
subst 10669 10671 10507 10700 10701
refl 10665
law 10703
subst 10668 10664 10507 10702 10704
spec 3605 10622 3608
subst 10663 10665 10508 10705 10706
refl 10659
law 10708
subst 10662 10658 10508 10707 10709
spec 3605 10623 3608
subst 10657 10659 10509 10710 10711
refl 10653
law 10713
subst 10656 10652 10509 10712 10714
spec 3605 10624 3608
subst 10651 10653 10510 10715 10716
refl 10647
law 10718
subst 10650 10646 10510 10717 10719
spec 3605 10625 3608
subst 10645 10647 10511 10720 10721
refl 10641
law 10723
subst 10644 10640 10511 10722 10724
spec 3605 10626 3608
subst 10639 10641 10512 10725 10726
+ 8088 10358
+ 17 10728
+ 8176 10367
+ 117 10730
= 10731 118
= 10730 1
+ 5 8087
+ 5 10734
+ 5 10735
+ 5 10736
+ 5 10737
+ 5 10738
+ 5 10739
+ 5 10740
+ 5 10741
+ 17 10742
+ 17 8175
+ 17 10744
+ 17 10745
+ 17 10746
+ 17 10747
+ 17 10748
+ 17 10749
+ 17 10750
+ 17 10751
+ 117 10752
= 10753 1
+ 17 10741
+ 5 10755
+ 117 10751
+ 17 10757
= 10758 25
= 10757 1
+ 17 10740
+ 5 10761
+ 117 10750
+ 17 10763
= 10764 25
= 10763 1
+ 17 10739
+ 5 10767
+ 117 10749
+ 17 10769
= 10770 25
= 10769 1
+ 17 10738
+ 5 10773
+ 117 10748
+ 17 10775
= 10776 25
= 10775 1
+ 17 10737
+ 5 10779
+ 117 10747
+ 17 10781
= 10782 25
= 10781 1
+ 17 10736
+ 5 10785
+ 117 10746
+ 17 10787
= 10788 25
= 10787 1
+ 17 10735
+ 5 10791
+ 117 10745
+ 17 10793
= 10794 25
= 10793 1
+ 17 10734
+ 5 10797
+ 117 10744
+ 17 10799
= 10800 25
spec 3605 8087 3608
refl 10798
law 10803
subst 10801 10797 10619 10802 10804
spec 3605 10734 3608
subst 10796 10798 10620 10805 10806
refl 10792
law 10808
subst 10795 10791 10620 10807 10809
spec 3605 10735 3608
subst 10790 10792 10621 10810 10811
refl 10786
law 10813
subst 10789 10785 10621 10812 10814
spec 3605 10736 3608
subst 10784 10786 10622 10815 10816
refl 10780
law 10818
subst 10783 10779 10622 10817 10819
spec 3605 10737 3608
subst 10778 10780 10623 10820 10821
refl 10774
law 10823
subst 10777 10773 10623 10822 10824
spec 3605 10738 3608
subst 10772 10774 10624 10825 10826
refl 10768
law 10828
subst 10771 10767 10624 10827 10829
spec 3605 10739 3608
subst 10766 10768 10625 10830 10831
refl 10762
law 10833
subst 10765 10761 10625 10832 10834
spec 3605 10740 3608
subst 10760 10762 10626 10835 10836
refl 10756
law 10838
subst 10759 10755 10626 10837 10839
spec 3605 10741 3608
subst 10754 10756 10627 10840 10841
+ 8087 10358
+ 17 10843
+ 8175 10367
+ 117 10845
= 10846 118
= 10845 1
+ 5 8086
+ 5 10849
+ 5 10850
+ 5 10851
+ 5 10852
+ 5 10853
+ 5 10854
+ 5 10855
+ 5 10856
+ 17 10857
+ 17 8174
+ 17 10859
+ 17 10860
+ 17 10861
+ 17 10862
+ 17 10863
+ 17 10864
+ 17 10865
+ 17 10866
+ 117 10867
= 10868 1
+ 17 10856
+ 5 10870
+ 117 10866
+ 17 10872
= 10873 25
= 10872 1
+ 17 10855
+ 5 10876
+ 117 10865
+ 17 10878
= 10879 25
= 10878 1
+ 17 10854
+ 5 10882
+ 117 10864
+ 17 10884
= 10885 25
= 10884 1
+ 17 10853
+ 5 10888
+ 117 10863
+ 17 10890
= 10891 25
= 10890 1
+ 17 10852
+ 5 10894
+ 117 10862
+ 17 10896
= 10897 25
= 10896 1
+ 17 10851
+ 5 10900
+ 117 10861
+ 17 10902
= 10903 25
= 10902 1
+ 17 10850
+ 5 10906
+ 117 10860
+ 17 10908
= 10909 25
= 10908 1
+ 17 10849
+ 5 10912
+ 117 10859
+ 17 10914
= 10915 25
spec 3605 8086 3608
refl 10913
law 10918
subst 10916 10912 10734 10917 10919
spec 3605 10849 3608
subst 10911 10913 10735 10920 10921
refl 10907
law 10923
subst 10910 10906 10735 10922 10924
spec 3605 10850 3608
subst 10905 10907 10736 10925 10926
refl 10901
law 10928
subst 10904 10900 10736 10927 10929
spec 3605 10851 3608
subst 10899 10901 10737 10930 10931
refl 10895
law 10933
subst 10898 10894 10737 10932 10934
spec 3605 10852 3608
subst 10893 10895 10738 10935 10936
refl 10889
law 10938
subst 10892 10888 10738 10937 10939
spec 3605 10853 3608
subst 10887 10889 10739 10940 10941
refl 10883
law 10943
subst 10886 10882 10739 10942 10944
spec 3605 10854 3608
subst 10881 10883 10740 10945 10946
refl 10877
law 10948
subst 10880 10876 10740 10947 10949
spec 3605 10855 3608
subst 10875 10877 10741 10950 10951
refl 10871
law 10953
subst 10874 10870 10741 10952 10954
spec 3605 10856 3608
subst 10869 10871 10742 10955 10956
+ 8086 10358
+ 17 10958
+ 8174 10367
+ 117 10960
= 10961 118
= 10960 1
+ 5 8085
+ 5 10964
+ 5 10965
+ 5 10966
+ 5 10967
+ 5 10968
+ 5 10969
+ 5 10970
+ 5 10971
+ 17 10972
+ 17 8173
+ 17 10974
+ 17 10975
+ 17 10976
+ 17 10977
+ 17 10978
+ 17 10979
+ 17 10980
+ 17 10981
+ 117 10982
= 10983 1
+ 17 10971
+ 5 10985
+ 117 10981
+ 17 10987
= 10988 25
= 10987 1
+ 17 10970
+ 5 10991
+ 117 10980
+ 17 10993
= 10994 25
= 10993 1
+ 17 10969
+ 5 10997
+ 117 10979
+ 17 10999
= 11000 25
= 10999 1
+ 17 10968
+ 5 11003
+ 117 10978
+ 17 11005
= 11006 25
= 11005 1
+ 17 10967
+ 5 11009
+ 117 10977
+ 17 11011
= 11012 25
= 11011 1
+ 17 10966
+ 5 11015
+ 117 10976
+ 17 11017
= 11018 25
= 11017 1
+ 17 10965
+ 5 11021
+ 117 10975
+ 17 11023
= 11024 25
= 11023 1
+ 17 10964
+ 5 11027
+ 117 10974
+ 17 11029
= 11030 25
spec 3605 8085 3608
refl 11028
law 11033
subst 11031 11027 10849 11032 11034
spec 3605 10964 3608
subst 11026 11028 10850 11035 11036
refl 11022
law 11038
subst 11025 11021 10850 11037 11039
spec 3605 10965 3608
subst 11020 11022 10851 11040 11041
refl 11016
law 11043
subst 11019 11015 10851 11042 11044
spec 3605 10966 3608
subst 11014 11016 10852 11045 11046
refl 11010
law 11048
subst 11013 11009 10852 11047 11049
spec 3605 10967 3608
subst 11008 11010 10853 11050 11051
refl 11004
law 11053
subst 11007 11003 10853 11052 11054
spec 3605 10968 3608
subst 11002 11004 10854 11055 11056
refl 10998
law 11058
subst 11001 10997 10854 11057 11059
spec 3605 10969 3608
subst 10996 10998 10855 11060 11061
refl 10992
law 11063
subst 10995 10991 10855 11062 11064
spec 3605 10970 3608
subst 10990 10992 10856 11065 11066
refl 10986
law 11068
subst 10989 10985 10856 11067 11069
spec 3605 10971 3608
subst 10984 10986 10857 11070 11071
+ 8085 10358
+ 17 11073
+ 8173 10367
+ 117 11075
= 11076 118
= 11075 1
+ 5 8084
+ 5 11079
+ 5 11080
+ 5 11081
+ 5 11082
+ 5 11083
+ 5 11084
+ 5 11085
+ 5 11086
+ 17 11087
+ 17 8172
+ 17 11089
+ 17 11090
+ 17 11091
+ 17 11092
+ 17 11093
+ 17 11094
+ 17 11095
+ 17 11096
+ 117 11097
= 11098 1
+ 17 11086
+ 5 11100
+ 117 11096
+ 17 11102
= 11103 25
= 11102 1
+ 17 11085
+ 5 11106
+ 117 11095
+ 17 11108
= 11109 25
= 11108 1
+ 17 11084
+ 5 11112
+ 117 11094
+ 17 11114
= 11115 25
= 11114 1
+ 17 11083
+ 5 11118
+ 117 11093
+ 17 11120
= 11121 25
= 11120 1
+ 17 11082
+ 5 11124
+ 117 11092
+ 17 11126
= 11127 25
= 11126 1
+ 17 11081
+ 5 11130
+ 117 11091
+ 17 11132
= 11133 25
= 11132 1
+ 17 11080
+ 5 11136
+ 117 11090
+ 17 11138
= 11139 25
= 11138 1
+ 17 11079
+ 5 11142
+ 117 11089
+ 17 11144
= 11145 25
spec 3605 8084 3608
refl 11143
law 11148
subst 11146 11142 10964 11147 11149
spec 3605 11079 3608
subst 11141 11143 10965 11150 11151
refl 11137
law 11153
subst 11140 11136 10965 11152 11154
spec 3605 11080 3608
subst 11135 11137 10966 11155 11156
refl 11131
law 11158
subst 11134 11130 10966 11157 11159
spec 3605 11081 3608
subst 11129 11131 10967 11160 11161
refl 11125
law 11163
subst 11128 11124 10967 11162 11164
spec 3605 11082 3608
subst 11123 11125 10968 11165 11166
refl 11119
law 11168
subst 11122 11118 10968 11167 11169
spec 3605 11083 3608
subst 11117 11119 10969 11170 11171
refl 11113
law 11173
subst 11116 11112 10969 11172 11174
spec 3605 11084 3608
subst 11111 11113 10970 11175 11176
refl 11107
law 11178
subst 11110 11106 10970 11177 11179
spec 3605 11085 3608
subst 11105 11107 10971 11180 11181
refl 11101
law 11183
subst 11104 11100 10971 11182 11184
spec 3605 11086 3608
subst 11099 11101 10972 11185 11186
+ 8084 10358
+ 17 11188
+ 8172 10367
+ 117 11190
= 11191 118
= 11190 1
+ 5 8083
+ 5 11194
+ 5 11195
+ 5 11196
+ 5 11197
+ 5 11198
+ 5 11199
+ 5 11200
+ 5 11201
+ 17 11202
+ 17 8171
+ 17 11204
+ 17 11205
+ 17 11206
+ 17 11207
+ 17 11208
+ 17 11209
+ 17 11210
+ 17 11211
+ 117 11212
= 11213 1
+ 17 11201
+ 5 11215
+ 117 11211
+ 17 11217
= 11218 25
= 11217 1
+ 17 11200
+ 5 11221
+ 117 11210
+ 17 11223
= 11224 25
= 11223 1
+ 17 11199
+ 5 11227
+ 117 11209
+ 17 11229
= 11230 25
= 11229 1
+ 17 11198
+ 5 11233
+ 117 11208
+ 17 11235
= 11236 25
= 11235 1
+ 17 11197
+ 5 11239
+ 117 11207
+ 17 11241
= 11242 25
= 11241 1
+ 17 11196
+ 5 11245
+ 117 11206
+ 17 11247
= 11248 25
= 11247 1
+ 17 11195
+ 5 11251
+ 117 11205
+ 17 11253
= 11254 25
= 11253 1
+ 17 11194
+ 5 11257
+ 117 11204
+ 17 11259
= 11260 25
spec 3605 8083 3608
refl 11258
law 11263
subst 11261 11257 11079 11262 11264
spec 3605 11194 3608
subst 11256 11258 11080 11265 11266
refl 11252
law 11268
subst 11255 11251 11080 11267 11269
spec 3605 11195 3608
subst 11250 11252 11081 11270 11271
refl 11246
law 11273
subst 11249 11245 11081 11272 11274
spec 3605 11196 3608
subst 11244 11246 11082 11275 11276
refl 11240
law 11278
subst 11243 11239 11082 11277 11279
spec 3605 11197 3608
subst 11238 11240 11083 11280 11281
refl 11234
law 11283
subst 11237 11233 11083 11282 11284
spec 3605 11198 3608
subst 11232 11234 11084 11285 11286
refl 11228
law 11288
subst 11231 11227 11084 11287 11289
spec 3605 11199 3608
subst 11226 11228 11085 11290 11291
refl 11222
law 11293
subst 11225 11221 11085 11292 11294
spec 3605 11200 3608
subst 11220 11222 11086 11295 11296
refl 11216
law 11298
subst 11219 11215 11086 11297 11299
spec 3605 11201 3608
subst 11214 11216 11087 11300 11301
+ 8083 10358
+ 17 11303
+ 8171 10367
+ 117 11305
= 11306 118
= 11305 1
+ 5 8082
+ 5 11309
+ 5 11310
+ 5 11311
+ 5 11312
+ 5 11313
+ 5 11314
+ 5 11315
+ 5 11316
+ 117 11317
+ 17 8137
+ 17 11319
+ 17 11320
+ 17 11321
+ 17 11322
+ 17 11323
+ 17 11324
+ 17 11325
+ 17 11326
+ 132 11327
= 11328 1
+ 117 11316
+ 5 11330
+ 132 11326
+ 17 11332
= 11333 25
= 11332 1
+ 117 11315
+ 5 11336
+ 132 11325
+ 17 11338
= 11339 25
= 11338 1
+ 117 11314
+ 5 11342
+ 132 11324
+ 17 11344
= 11345 25
= 11344 1
+ 117 11313
+ 5 11348
+ 132 11323
+ 17 11350
= 11351 25
= 11350 1
+ 117 11312
+ 5 11354
+ 132 11322
+ 17 11356
= 11357 25
= 11356 1
+ 117 11311
+ 5 11360
+ 132 11321
+ 17 11362
= 11363 25
= 11362 1
+ 117 11310
+ 5 11366
+ 132 11320
+ 17 11368
= 11369 25
= 11368 1
+ 117 11309
+ 5 11372
+ 132 11319
+ 17 11374
= 11375 25
spec 3472 8082 3473
refl 11373
law 11378
subst 11376 11372 11194 11377 11379
spec 3472 11309 3473
subst 11371 11373 11195 11380 11381
refl 11367
law 11383
subst 11370 11366 11195 11382 11384
spec 3472 11310 3473
subst 11365 11367 11196 11385 11386
refl 11361
law 11388
subst 11364 11360 11196 11387 11389
spec 3472 11311 3473
subst 11359 11361 11197 11390 11391
refl 11355
law 11393
subst 11358 11354 11197 11392 11394
spec 3472 11312 3473
subst 11353 11355 11198 11395 11396
refl 11349
law 11398
subst 11352 11348 11198 11397 11399
spec 3472 11313 3473
subst 11347 11349 11199 11400 11401
refl 11343
law 11403
subst 11346 11342 11199 11402 11404
spec 3472 11314 3473
subst 11341 11343 11200 11405 11406
refl 11337
law 11408
subst 11340 11336 11200 11407 11409
spec 3472 11315 3473
subst 11335 11337 11201 11410 11411
refl 11331
law 11413
subst 11334 11330 11201 11412 11414
spec 3472 11316 3473
subst 11329 11331 11202 11415 11416
+ 8082 10358
+ 117 11418
+ 8137 10367
+ 132 11420
= 11421 133
= 11420 1
+ 5 8081
+ 5 11424
+ 5 11425
+ 5 11426
+ 5 11427
+ 5 11428
+ 5 11429
+ 5 11430
+ 5 11431
+ 117 11432
+ 17 8136
+ 17 11434
+ 17 11435
+ 17 11436
+ 17 11437
+ 17 11438
+ 17 11439
+ 17 11440
+ 17 11441
+ 132 11442
= 11443 1
+ 117 11431
+ 5 11445
+ 132 11441
+ 17 11447
= 11448 25
= 11447 1
+ 117 11430
+ 5 11451
+ 132 11440
+ 17 11453
= 11454 25
= 11453 1
+ 117 11429
+ 5 11457
+ 132 11439
+ 17 11459
= 11460 25
= 11459 1
+ 117 11428
+ 5 11463
+ 132 11438
+ 17 11465
= 11466 25
= 11465 1
+ 117 11427
+ 5 11469
+ 132 11437
+ 17 11471
= 11472 25
= 11471 1
+ 117 11426
+ 5 11475
+ 132 11436
+ 17 11477
= 11478 25
= 11477 1
+ 117 11425
+ 5 11481
+ 132 11435
+ 17 11483
= 11484 25
= 11483 1
+ 117 11424
+ 5 11487
+ 132 11434
+ 17 11489
= 11490 25
spec 3472 8081 3473
refl 11488
law 11493
subst 11491 11487 11309 11492 11494
spec 3472 11424 3473
subst 11486 11488 11310 11495 11496
refl 11482
law 11498
subst 11485 11481 11310 11497 11499
spec 3472 11425 3473
subst 11480 11482 11311 11500 11501
refl 11476
law 11503
subst 11479 11475 11311 11502 11504
spec 3472 11426 3473
subst 11474 11476 11312 11505 11506
refl 11470
law 11508
subst 11473 11469 11312 11507 11509
spec 3472 11427 3473
subst 11468 11470 11313 11510 11511
refl 11464
law 11513
subst 11467 11463 11313 11512 11514
spec 3472 11428 3473
subst 11462 11464 11314 11515 11516
refl 11458
law 11518
subst 11461 11457 11314 11517 11519
spec 3472 11429 3473
subst 11456 11458 11315 11520 11521
refl 11452
law 11523
subst 11455 11451 11315 11522 11524
spec 3472 11430 3473
subst 11450 11452 11316 11525 11526
refl 11446
law 11528
subst 11449 11445 11316 11527 11529
spec 3472 11431 3473
subst 11444 11446 11317 11530 11531
+ 8081 10358
+ 117 11533
+ 8136 10367
+ 132 11535
= 11536 133
= 11535 1
+ 5 8080
+ 5 11539
+ 5 11540
+ 5 11541
+ 5 11542
+ 5 11543
+ 5 11544
+ 5 11545
+ 5 11546
+ 117 11547
+ 17 8135
+ 17 11549
+ 17 11550
+ 17 11551
+ 17 11552
+ 17 11553
+ 17 11554
+ 17 11555
+ 17 11556
+ 132 11557
= 11558 1
+ 117 11546
+ 5 11560
+ 132 11556
+ 17 11562
= 11563 25
= 11562 1
+ 117 11545
+ 5 11566
+ 132 11555
+ 17 11568
= 11569 25
= 11568 1
+ 117 11544
+ 5 11572
+ 132 11554
+ 17 11574
= 11575 25
= 11574 1
+ 117 11543
+ 5 11578
+ 132 11553
+ 17 11580
= 11581 25
= 11580 1
+ 117 11542
+ 5 11584
+ 132 11552
+ 17 11586
= 11587 25
= 11586 1
+ 117 11541
+ 5 11590
+ 132 11551
+ 17 11592
= 11593 25
= 11592 1
+ 117 11540
+ 5 11596
+ 132 11550
+ 17 11598
= 11599 25
= 11598 1
+ 117 11539
+ 5 11602
+ 132 11549
+ 17 11604
= 11605 25
spec 3472 8080 3473
refl 11603
law 11608
subst 11606 11602 11424 11607 11609
spec 3472 11539 3473
subst 11601 11603 11425 11610 11611
refl 11597
law 11613
subst 11600 11596 11425 11612 11614
spec 3472 11540 3473
subst 11595 11597 11426 11615 11616
refl 11591
law 11618
subst 11594 11590 11426 11617 11619
spec 3472 11541 3473
subst 11589 11591 11427 11620 11621
refl 11585
law 11623
subst 11588 11584 11427 11622 11624
spec 3472 11542 3473
subst 11583 11585 11428 11625 11626
refl 11579
law 11628
subst 11582 11578 11428 11627 11629
spec 3472 11543 3473
subst 11577 11579 11429 11630 11631
refl 11573
law 11633
subst 11576 11572 11429 11632 11634
spec 3472 11544 3473
subst 11571 11573 11430 11635 11636
refl 11567
law 11638
subst 11570 11566 11430 11637 11639
spec 3472 11545 3473
subst 11565 11567 11431 11640 11641
refl 11561
law 11643
subst 11564 11560 11431 11642 11644
spec 3472 11546 3473
subst 11559 11561 11432 11645 11646
+ 8080 10358
+ 117 11648
+ 8135 10367
+ 132 11650
= 11651 133
= 11650 1
+ 5 8079
+ 5 11654
+ 5 11655
+ 5 11656
+ 5 11657
+ 5 11658
+ 5 11659
+ 5 11660
+ 5 11661
+ 117 11662
+ 17 8134
+ 17 11664
+ 17 11665
+ 17 11666
+ 17 11667
+ 17 11668
+ 17 11669
+ 17 11670
+ 17 11671
+ 132 11672
= 11673 1
+ 117 11661
+ 5 11675
+ 132 11671
+ 17 11677
= 11678 25
= 11677 1
+ 117 11660
+ 5 11681
+ 132 11670
+ 17 11683
= 11684 25
= 11683 1
+ 117 11659
+ 5 11687
+ 132 11669
+ 17 11689
= 11690 25
= 11689 1
+ 117 11658
+ 5 11693
+ 132 11668
+ 17 11695
= 11696 25
= 11695 1
+ 117 11657
+ 5 11699
+ 132 11667
+ 17 11701
= 11702 25
= 11701 1
+ 117 11656
+ 5 11705
+ 132 11666
+ 17 11707
= 11708 25
= 11707 1
+ 117 11655
+ 5 11711
+ 132 11665
+ 17 11713
= 11714 25
= 11713 1
+ 117 11654
+ 5 11717
+ 132 11664
+ 17 11719
= 11720 25
spec 3472 8079 3473
refl 11718
law 11723
subst 11721 11717 11539 11722 11724
spec 3472 11654 3473
subst 11716 11718 11540 11725 11726
refl 11712
law 11728
subst 11715 11711 11540 11727 11729
spec 3472 11655 3473
subst 11710 11712 11541 11730 11731
refl 11706
law 11733
subst 11709 11705 11541 11732 11734
spec 3472 11656 3473
subst 11704 11706 11542 11735 11736
refl 11700
law 11738
subst 11703 11699 11542 11737 11739
spec 3472 11657 3473
subst 11698 11700 11543 11740 11741
refl 11694
law 11743
subst 11697 11693 11543 11742 11744
spec 3472 11658 3473
subst 11692 11694 11544 11745 11746
refl 11688
law 11748
subst 11691 11687 11544 11747 11749
spec 3472 11659 3473
subst 11686 11688 11545 11750 11751
refl 11682
law 11753
subst 11685 11681 11545 11752 11754
spec 3472 11660 3473
subst 11680 11682 11546 11755 11756
refl 11676
law 11758
subst 11679 11675 11546 11757 11759
spec 3472 11661 3473
subst 11674 11676 11547 11760 11761
+ 8079 10358
+ 117 11763
+ 8134 10367
+ 132 11765
= 11766 133
= 11765 1
+ 5 8078
+ 5 11769
+ 5 11770
+ 5 11771
+ 5 11772
+ 5 11773
+ 5 11774
+ 5 11775
+ 5 11776
+ 117 11777
+ 17 8133
+ 17 11779
+ 17 11780
+ 17 11781
+ 17 11782
+ 17 11783
+ 17 11784
+ 17 11785
+ 17 11786
+ 132 11787
= 11788 1
+ 117 11776
+ 5 11790
+ 132 11786
+ 17 11792
= 11793 25
= 11792 1
+ 117 11775
+ 5 11796
+ 132 11785
+ 17 11798
= 11799 25
= 11798 1
+ 117 11774
+ 5 11802
+ 132 11784
+ 17 11804
= 11805 25
= 11804 1
+ 117 11773
+ 5 11808
+ 132 11783
+ 17 11810
= 11811 25
= 11810 1
+ 117 11772
+ 5 11814
+ 132 11782
+ 17 11816
= 11817 25
= 11816 1
+ 117 11771
+ 5 11820
+ 132 11781
+ 17 11822
= 11823 25
= 11822 1
+ 117 11770
+ 5 11826
+ 132 11780
+ 17 11828
= 11829 25
= 11828 1
+ 117 11769
+ 5 11832
+ 132 11779
+ 17 11834
= 11835 25
spec 3472 8078 3473
refl 11833
law 11838
subst 11836 11832 11654 11837 11839
spec 3472 11769 3473
subst 11831 11833 11655 11840 11841
refl 11827
law 11843
subst 11830 11826 11655 11842 11844
spec 3472 11770 3473
subst 11825 11827 11656 11845 11846
refl 11821
law 11848
subst 11824 11820 11656 11847 11849
spec 3472 11771 3473
subst 11819 11821 11657 11850 11851
refl 11815
law 11853
subst 11818 11814 11657 11852 11854
spec 3472 11772 3473
subst 11813 11815 11658 11855 11856
refl 11809
law 11858
subst 11812 11808 11658 11857 11859
spec 3472 11773 3473
subst 11807 11809 11659 11860 11861
refl 11803
law 11863
subst 11806 11802 11659 11862 11864
spec 3472 11774 3473
subst 11801 11803 11660 11865 11866
refl 11797
law 11868
subst 11800 11796 11660 11867 11869
spec 3472 11775 3473
subst 11795 11797 11661 11870 11871
refl 11791
law 11873
subst 11794 11790 11661 11872 11874
spec 3472 11776 3473
subst 11789 11791 11662 11875 11876
+ 8078 10358
+ 117 11878
+ 8133 10367
+ 132 11880
= 11881 133
= 11880 1
+ 5 8077
+ 5 11884
+ 5 11885
+ 5 11886
+ 5 11887
+ 5 11888
+ 5 11889
+ 5 11890
+ 5 11891
+ 117 11892
+ 17 8132
+ 17 11894
+ 17 11895
+ 17 11896
+ 17 11897
+ 17 11898
+ 17 11899
+ 17 11900
+ 17 11901
+ 132 11902
= 11903 1
+ 117 11891
+ 5 11905
+ 132 11901
+ 17 11907
= 11908 25
= 11907 1
+ 117 11890
+ 5 11911
+ 132 11900
+ 17 11913
= 11914 25
= 11913 1
+ 117 11889
+ 5 11917
+ 132 11899
+ 17 11919
= 11920 25
= 11919 1
+ 117 11888
+ 5 11923
+ 132 11898
+ 17 11925
= 11926 25
= 11925 1
+ 117 11887
+ 5 11929
+ 132 11897
+ 17 11931
= 11932 25
= 11931 1
+ 117 11886
+ 5 11935
+ 132 11896
+ 17 11937
= 11938 25
= 11937 1
+ 117 11885
+ 5 11941
+ 132 11895
+ 17 11943
= 11944 25
= 11943 1
+ 117 11884
+ 5 11947
+ 132 11894
+ 17 11949
= 11950 25
spec 3472 8077 3473
refl 11948
law 11953
subst 11951 11947 11769 11952 11954
spec 3472 11884 3473
subst 11946 11948 11770 11955 11956
refl 11942
law 11958
subst 11945 11941 11770 11957 11959
spec 3472 11885 3473
subst 11940 11942 11771 11960 11961
refl 11936
law 11963
subst 11939 11935 11771 11962 11964
spec 3472 11886 3473
subst 11934 11936 11772 11965 11966
refl 11930
law 11968
subst 11933 11929 11772 11967 11969
spec 3472 11887 3473
subst 11928 11930 11773 11970 11971
refl 11924
law 11973
subst 11927 11923 11773 11972 11974
spec 3472 11888 3473
subst 11922 11924 11774 11975 11976
refl 11918
law 11978
subst 11921 11917 11774 11977 11979
spec 3472 11889 3473
subst 11916 11918 11775 11980 11981
refl 11912
law 11983
subst 11915 11911 11775 11982 11984
spec 3472 11890 3473
subst 11910 11912 11776 11985 11986
refl 11906
law 11988
subst 11909 11905 11776 11987 11989
spec 3472 11891 3473
subst 11904 11906 11777 11990 11991
+ 8077 10358
+ 117 11993
+ 8132 10367
+ 132 11995
= 11996 133
= 11995 1
+ 5 8076
+ 5 11999
+ 5 12000
+ 5 12001
+ 5 12002
+ 5 12003
+ 5 12004
+ 5 12005
+ 5 12006
+ 117 12007
+ 17 8131
+ 17 12009
+ 17 12010
+ 17 12011
+ 17 12012
+ 17 12013
+ 17 12014
+ 17 12015
+ 17 12016
+ 132 12017
= 12018 1
+ 117 12006
+ 5 12020
+ 132 12016
+ 17 12022
= 12023 25
= 12022 1
+ 117 12005
+ 5 12026
+ 132 12015
+ 17 12028
= 12029 25
= 12028 1
+ 117 12004
+ 5 12032
+ 132 12014
+ 17 12034
= 12035 25
= 12034 1
+ 117 12003
+ 5 12038
+ 132 12013
+ 17 12040
= 12041 25
= 12040 1
+ 117 12002
+ 5 12044
+ 132 12012
+ 17 12046
= 12047 25
= 12046 1
+ 117 12001
+ 5 12050
+ 132 12011
+ 17 12052
= 12053 25
= 12052 1
+ 117 12000
+ 5 12056
+ 132 12010
+ 17 12058
= 12059 25
= 12058 1
+ 117 11999
+ 5 12062
+ 132 12009
+ 17 12064
= 12065 25
spec 3472 8076 3473
refl 12063
law 12068
subst 12066 12062 11884 12067 12069
spec 3472 11999 3473
subst 12061 12063 11885 12070 12071
refl 12057
law 12073
subst 12060 12056 11885 12072 12074
spec 3472 12000 3473
subst 12055 12057 11886 12075 12076
refl 12051
law 12078
subst 12054 12050 11886 12077 12079
spec 3472 12001 3473
subst 12049 12051 11887 12080 12081
refl 12045
law 12083
subst 12048 12044 11887 12082 12084
spec 3472 12002 3473
subst 12043 12045 11888 12085 12086
refl 12039
law 12088
subst 12042 12038 11888 12087 12089
spec 3472 12003 3473
subst 12037 12039 11889 12090 12091
refl 12033
law 12093
subst 12036 12032 11889 12092 12094
spec 3472 12004 3473
subst 12031 12033 11890 12095 12096
refl 12027
law 12098
subst 12030 12026 11890 12097 12099
spec 3472 12005 3473
subst 12025 12027 11891 12100 12101
refl 12021
law 12103
subst 12024 12020 11891 12102 12104
spec 3472 12006 3473
subst 12019 12021 11892 12105 12106
+ 8076 10358
+ 117 12108
+ 8131 10367
+ 132 12110
= 12111 133
= 12110 1
+ 5 672
+ 5 12114
+ 5 12115
+ 5 12116
+ 5 12117
+ 5 12118
+ 5 12119
+ 5 12120
+ 117 12121
+ 17 615
+ 17 12123
+ 17 12124
+ 17 12125
+ 17 12126
+ 17 12127
+ 17 12128
+ 17 12129
+ 132 12130
= 12131 1
+ 117 12120
+ 5 12133
+ 132 12129
+ 17 12135
= 12136 25
= 12135 1
+ 117 12119
+ 5 12139
+ 132 12128
+ 17 12141
= 12142 25
= 12141 1
+ 117 12118
+ 5 12145
+ 132 12127
+ 17 12147
= 12148 25
= 12147 1
+ 117 12117
+ 5 12151
+ 132 12126
+ 17 12153
= 12154 25
= 12153 1
+ 117 12116
+ 5 12157
+ 132 12125
+ 17 12159
= 12160 25
= 12159 1
+ 117 12115
+ 5 12163
+ 132 12124
+ 17 12165
= 12166 25
= 12165 1
+ 117 12114
+ 5 12169
+ 132 12123
+ 17 12171
= 12172 25
= 12171 1
+ 117 672
+ 5 12175
+ 132 615
+ 17 12177
= 12178 25
spec 3472 117 3473
refl 12176
law 12181
subst 12179 12175 11999 12180 12182
spec 3472 672 3473
subst 12174 12176 12000 12183 12184
refl 12170
law 12186
subst 12173 12169 12000 12185 12187
spec 3472 12114 3473
subst 12168 12170 12001 12188 12189
refl 12164
law 12191
subst 12167 12163 12001 12190 12192
spec 3472 12115 3473
subst 12162 12164 12002 12193 12194
refl 12158
law 12196
subst 12161 12157 12002 12195 12197
spec 3472 12116 3473
subst 12156 12158 12003 12198 12199
refl 12152
law 12201
subst 12155 12151 12003 12200 12202
spec 3472 12117 3473
subst 12150 12152 12004 12203 12204
refl 12146
law 12206
subst 12149 12145 12004 12205 12207
spec 3472 12118 3473
subst 12144 12146 12005 12208 12209
refl 12140
law 12211
subst 12143 12139 12005 12210 12212
spec 3472 12119 3473
subst 12138 12140 12006 12213 12214
refl 12134
law 12216
subst 12137 12133 12006 12215 12217
spec 3472 12120 3473
subst 12132 12134 12007 12218 12219
+ 117 10358
+ 117 12221
+ 132 10367
+ 132 12223
= 12224 133
= 12223 1
+ 117 10357
+ 5 12227
+ 132 10366
+ 17 12229
= 12230 25
= 12229 1
+ 117 10356
+ 5 12233
+ 132 10365
+ 17 12235
= 12236 25
= 12235 1
+ 117 10355
+ 5 12239
+ 132 10364
+ 17 12241
= 12242 25
= 12241 1
+ 117 10354
+ 5 12245
+ 132 10363
+ 17 12247
= 12248 25
= 12247 1
+ 117 10353
+ 5 12251
+ 132 10362
+ 17 12253
= 12254 25
= 12253 1
+ 117 7827
+ 5 12257
+ 132 10361
+ 17 12259
= 12260 25
= 12259 1
+ 117 7826
+ 5 12263
+ 132 10360
+ 17 12265
= 12266 25
= 12265 1
+ 5 140
+ 17 138
= 12270 25
refl 12269
law 12272
subst 12271 140 672 7325 12273
spec 3472 5 3473
subst 12268 12269 12114 12274 12275
refl 12264
law 12277
subst 12267 12263 12114 12276 12278
spec 3472 7826 3473
subst 12262 12264 12115 12279 12280
refl 12258
law 12282
subst 12261 12257 12115 12281 12283
spec 3472 7827 3473
subst 12256 12258 12116 12284 12285
refl 12252
law 12287
subst 12255 12251 12116 12286 12288
spec 3472 10353 3473
subst 12250 12252 12117 12289 12290
refl 12246
law 12292
subst 12249 12245 12117 12291 12293
spec 3472 10354 3473
subst 12244 12246 12118 12294 12295
refl 12240
law 12297
subst 12243 12239 12118 12296 12298
spec 3472 10355 3473
subst 12238 12240 12119 12299 12300
refl 12234
law 12302
subst 12237 12233 12119 12301 12303
spec 3472 10356 3473
subst 12232 12234 12120 12304 12305
refl 12228
law 12307
subst 12231 12227 12120 12306 12308
spec 3472 10357 3473
subst 12226 12228 12121 12309 12310
refl 12222
law 12312
subst 12225 12221 12121 12311 12313
spec 10096 10358 10097
subst 12113 12222 12122 12314 12315
subst 12113 12122 12007 12220 12316
refl 12109
law 12318
subst 12112 12108 12007 12317 12319
spec 10106 10358 10107
subst 11998 12109 12008 12320 12321
subst 11998 12008 11892 12107 12322
refl 11994
law 12324
subst 11997 11993 11892 12323 12325
spec 10116 10358 10117
subst 11883 11994 11893 12326 12327
subst 11883 11893 11777 11992 12328
refl 11879
law 12330
subst 11882 11878 11777 12329 12331
spec 10126 10358 10127
subst 11768 11879 11778 12332 12333
subst 11768 11778 11662 11877 12334
refl 11764
law 12336
subst 11767 11763 11662 12335 12337
spec 10136 10358 10137
subst 11653 11764 11663 12338 12339
subst 11653 11663 11547 11762 12340
refl 11649
law 12342
subst 11652 11648 11547 12341 12343
spec 10146 10358 10147
subst 11538 11649 11548 12344 12345
subst 11538 11548 11432 11647 12346
refl 11534
law 12348
subst 11537 11533 11432 12347 12349
spec 10156 10358 10157
subst 11423 11534 11433 12350 12351
subst 11423 11433 11317 11532 12352
refl 11419
law 12354
subst 11422 11418 11317 12353 12355
spec 10166 10358 10167
subst 11308 11419 11318 12356 12357
subst 11308 11318 11202 11417 12358
refl 11304
law 12360
subst 11307 11303 11202 12359 12361
spec 10176 10358 10177
subst 11193 11304 11203 12362 12363
subst 11193 11203 11087 11302 12364
refl 11189
law 12366
subst 11192 11188 11087 12365 12367
spec 10186 10358 10187
subst 11078 11189 11088 12368 12369
subst 11078 11088 10972 11187 12370
refl 11074
law 12372
subst 11077 11073 10972 12371 12373
spec 10196 10358 10197
subst 10963 11074 10973 12374 12375
subst 10963 10973 10857 11072 12376
refl 10959
law 12378
subst 10962 10958 10857 12377 12379
spec 10206 10358 10207
subst 10848 10959 10858 12380 12381
subst 10848 10858 10742 10957 12382
refl 10844
law 12384
subst 10847 10843 10742 12383 12385
spec 10216 10358 10217
subst 10733 10844 10743 12386 12387
subst 10733 10743 10627 10842 12388
refl 10729
law 12390
subst 10732 10728 10627 12389 12391
spec 10226 10358 10227
subst 10618 10729 10628 12392 12393
subst 10618 10628 10512 10727 12394
refl 10614
law 12396
subst 10617 10613 10512 12395 12397
spec 10236 10358 10237
subst 10503 10614 10513 12398 12399
subst 10503 10513 10397 10612 12400
refl 10499
law 12402
subst 10502 10498 10397 12401 12403
spec 10246 10358 10247
subst 10388 10499 10398 12404 12405
subst 10388 10398 10370 10497 12406
refl 10384
law 12408
subst 10387 10383 10370 12407 12409
spec 10256 10358 10257
subst 10369 10384 10371 12410 12411
subst 10369 10371 8101 10382 12412
+ 8092 332
+ 9843 330
= 12415 10254
= 330 1
* 2024 5
* 2024 17
= 12419 1
* 2023 5
+ 7601 12421
* 2023 17
+ 7466 12423
= 12424 1
+ 5 12421
+ 17 12423
= 12427 25
= 12423 1
* 2022 5
+ 7601 12430
* 2022 17
+ 7466 12432
= 12433 1
+ 5 12430
+ 17 12432
= 12436 25
= 12432 1
* 2021 5
+ 7601 12439
* 2021 17
+ 7466 12441
= 12442 1
+ 5 12439
+ 17 12441
= 12445 25
= 12441 1
* 2020 5
+ 7601 12448
* 2020 17
+ 7466 12450
= 12451 1
+ 5 12448
+ 17 12450
= 12454 25
= 12450 1
* 2019 5
+ 7601 12457
* 2019 17
+ 7466 12459
= 12460 1
+ 5 12457
+ 17 12459
= 12463 25
= 12459 1
+ 7601 7835
+ 7466 7836
= 12467 1
+ 5 7835
+ 17 7836
= 12470 25
refl 12469
law 12472
subst 12471 7835 7827 7875 12473
+ 1 7836
= 12467 12475
refl 12466
law 12477
subst 12476 7601 5 7853 12478
subst 12468 12469 10353 12474 12479
spec 2640 5 2641
subst 12465 12466 10353 12480 12481
refl 12462
law 12483
subst 12464 12457 10353 12482 12484
+ 1 12459
= 12460 12486
refl 12458
law 12488
subst 12487 7601 5 7853 12489
subst 12461 12462 10354 12485 12490
spec 2655 5 2656
subst 12456 12458 10354 12491 12492
refl 12453
law 12494
subst 12455 12448 10354 12493 12495
+ 1 12450
= 12451 12497
refl 12449
law 12499
subst 12498 7601 5 7853 12500
subst 12452 12453 10355 12496 12501
spec 2670 5 2671
subst 12447 12449 10355 12502 12503
refl 12444
law 12505
subst 12446 12439 10355 12504 12506
+ 1 12441
= 12442 12508
refl 12440
law 12510
subst 12509 7601 5 7853 12511
subst 12443 12444 10356 12507 12512
spec 2685 5 2686
subst 12438 12440 10356 12513 12514
refl 12435
law 12516
subst 12437 12430 10356 12515 12517
+ 1 12432
= 12433 12519
refl 12431
law 12521
subst 12520 7601 5 7853 12522
subst 12434 12435 10357 12518 12523
spec 2700 5 2701
subst 12429 12431 10357 12524 12525
refl 12426
law 12527
subst 12428 12421 10357 12526 12528
+ 1 12423
= 12424 12530
refl 12422
law 12532
subst 12531 7601 5 7853 12533
subst 12425 12426 10358 12529 12534
spec 2715 5 2716
subst 12420 12422 10358 12535 12536
= 330 4906
refl 332
law 12539
subst 12538 310 2024 2277 12540
subst 12417 12418 10358 12537 12541
refl 12414
law 12543
subst 12416 332 10358 12542 12544
+ 1 330
= 8073 12546
= 8072 1
+ 8083 10367
+ 8171 8083
= 12550 1
+ 17 8121
+ 117 12552
+ 117 8145
+ 132 12554
= 12555 1
+ 17 8315
+ 117 8317
= 12558 118
refl 12557
law 12560
subst 12559 8315 8091 8397 12561
spec 3464 8121 3465
subst 12556 12557 8092 12562 12563
+ 8082 10367
+ 117 12565
+ 8137 8083
+ 132 12567
= 12568 133
= 12567 1
+ 17 8470
+ 17 12571
+ 117 12572
+ 117 8485
+ 117 12574
+ 132 12575
= 12576 1
+ 117 12571
+ 17 12578
+ 132 12574
+ 117 12580
= 12581 118
= 12580 1
+ 17 8626
+ 117 8628
= 12585 118
refl 12584
law 12587
subst 12586 8626 8120 8697 12588
spec 3464 8470 3465
subst 12583 12584 8121 12589 12590
refl 12579
law 12592
subst 12582 12578 8121 12591 12593
spec 3464 12571 3465
subst 12577 12579 12552 12594 12595
+ 8081 10367
+ 117 12597
+ 8136 8083
+ 132 12599
= 12600 133
= 12599 1
+ 17 8758
+ 17 12603
+ 17 12604
+ 117 12605
+ 117 8771
+ 117 12607
+ 117 12608
+ 132 12609
= 12610 1
+ 117 12604
+ 17 12612
+ 132 12608
+ 117 12614
= 12615 118
= 12614 1
+ 117 12603
+ 17 12618
+ 132 12607
+ 117 12620
= 12621 118
= 12620 1
+ 17 8892
+ 117 8894
= 12625 118
refl 12624
law 12627
subst 12626 8892 8469 8952 12628
spec 3464 8758 3465
subst 12623 12624 8470 12629 12630
refl 12619
law 12632
subst 12622 12618 8470 12631 12633
spec 3464 12603 3465
subst 12617 12619 12571 12634 12635
refl 12613
law 12637
subst 12616 12612 12571 12636 12638
spec 3464 12604 3465
subst 12611 12613 12572 12639 12640
+ 8080 10367
+ 117 12642
+ 8135 8083
+ 132 12644
= 12645 133
= 12644 1
+ 17 9007
+ 17 12648
+ 17 12649
+ 17 12650
+ 117 12651
+ 117 9018
+ 117 12653
+ 117 12654
+ 117 12655
+ 132 12656
= 12657 1
+ 117 12650
+ 17 12659
+ 132 12655
+ 117 12661
= 12662 118
= 12661 1
+ 117 12649
+ 17 12665
+ 132 12654
+ 117 12667
= 12668 118
= 12667 1
+ 117 12648
+ 17 12671
+ 132 12653
+ 117 12673
= 12674 118
= 12673 1
+ 17 9119
+ 117 9121
= 12678 118
refl 12677
law 12680
subst 12679 9119 8757 9168 12681
spec 3464 9007 3465
subst 12676 12677 8758 12682 12683
refl 12672
law 12685
subst 12675 12671 8758 12684 12686
spec 3464 12648 3465
subst 12670 12672 12603 12687 12688
refl 12666
law 12690
subst 12669 12665 12603 12689 12691
spec 3464 12649 3465
subst 12664 12666 12604 12692 12693
refl 12660
law 12695
subst 12663 12659 12604 12694 12696
spec 3464 12650 3465
subst 12658 12660 12605 12697 12698
+ 8079 10367
+ 117 12700
+ 8134 8083
+ 132 12702
= 12703 133
= 12702 1
+ 17 9217
+ 17 12706
+ 17 12707
+ 17 12708
+ 17 12709
+ 117 12710
+ 117 9226
+ 117 12712
+ 117 12713
+ 117 12714
+ 117 12715
+ 132 12716
= 12717 1
+ 117 12709
+ 17 12719
+ 132 12715
+ 117 12721
= 12722 118
= 12721 1
+ 117 12708
+ 17 12725
+ 132 12714
+ 117 12727
= 12728 118
= 12727 1
+ 117 12707
+ 17 12731
+ 132 12713
+ 117 12733
= 12734 118
= 12733 1
+ 117 12706
+ 17 12737
+ 132 12712
+ 117 12739
= 12740 118
= 12739 1
+ 17 9307
+ 117 9309
= 12744 118
refl 12743
law 12746
subst 12745 9307 9006 9345 12747
spec 3464 9217 3465
subst 12742 12743 9007 12748 12749
refl 12738
law 12751
subst 12741 12737 9007 12750 12752
spec 3464 12706 3465
subst 12736 12738 12648 12753 12754
refl 12732
law 12756
subst 12735 12731 12648 12755 12757
spec 3464 12707 3465
subst 12730 12732 12649 12758 12759
refl 12726
law 12761
subst 12729 12725 12649 12760 12762
spec 3464 12708 3465
subst 12724 12726 12650 12763 12764
refl 12720
law 12766
subst 12723 12719 12650 12765 12767
spec 3464 12709 3465
subst 12718 12720 12651 12768 12769
+ 8078 10367
+ 117 12771
+ 8133 8083
+ 132 12773
= 12774 133
= 12773 1
+ 17 9388
+ 17 12777
+ 17 12778
+ 17 12779
+ 17 12780
+ 17 12781
+ 117 12782
+ 117 9395
+ 117 12784
+ 117 12785
+ 117 12786
+ 117 12787
+ 117 12788
+ 132 12789
= 12790 1
+ 117 12781
+ 17 12792
+ 132 12788
+ 117 12794
= 12795 118
= 12794 1
+ 117 12780
+ 17 12798
+ 132 12787
+ 117 12800
= 12801 118
= 12800 1
+ 117 12779
+ 17 12804
+ 132 12786
+ 117 12806
= 12807 118
= 12806 1
+ 117 12778
+ 17 12810
+ 132 12785
+ 117 12812
= 12813 118
= 12812 1
+ 117 12777
+ 17 12816
+ 132 12784
+ 117 12818
= 12819 118
= 12818 1
+ 17 9456
+ 117 9458
= 12823 118
refl 12822
law 12825
subst 12824 9456 9216 9483 12826
spec 3464 9388 3465
subst 12821 12822 9217 12827 12828
refl 12817
law 12830
subst 12820 12816 9217 12829 12831
spec 3464 12777 3465
subst 12815 12817 12706 12832 12833
refl 12811
law 12835
subst 12814 12810 12706 12834 12836
spec 3464 12778 3465
subst 12809 12811 12707 12837 12838
refl 12805
law 12840
subst 12808 12804 12707 12839 12841
spec 3464 12779 3465
subst 12803 12805 12708 12842 12843
refl 12799
law 12845
subst 12802 12798 12708 12844 12846
spec 3464 12780 3465
subst 12797 12799 12709 12847 12848
refl 12793
law 12850
subst 12796 12792 12709 12849 12851
spec 3464 12781 3465
subst 12791 12793 12710 12852 12853
+ 8077 10367
+ 117 12855
+ 8132 8083
+ 132 12857
= 12858 133
= 12857 1
+ 17 9520
+ 17 12861
+ 17 12862
+ 17 12863
+ 17 12864
+ 17 12865
+ 17 12866
+ 117 12867
+ 117 9525
+ 117 12869
+ 117 12870
+ 117 12871
+ 117 12872
+ 117 12873
+ 117 12874
+ 132 12875
= 12876 1
+ 117 12866
+ 17 12878
+ 132 12874
+ 117 12880
= 12881 118
= 12880 1
+ 117 12865
+ 17 12884
+ 132 12873
+ 117 12886
= 12887 118
= 12886 1
+ 117 12864
+ 17 12890
+ 132 12872
+ 117 12892
= 12893 118
= 12892 1
+ 117 12863
+ 17 12896
+ 132 12871
+ 117 12898
= 12899 118
= 12898 1
+ 117 12862
+ 17 12902
+ 132 12870
+ 117 12904
= 12905 118
= 12904 1
+ 117 12861
+ 17 12908
+ 132 12869
+ 117 12910
= 12911 118
= 12910 1
+ 17 9566
+ 117 9568
= 12915 118
refl 12914
law 12917
subst 12916 9566 9387 9582 12918
spec 3464 9520 3465
subst 12913 12914 9388 12919 12920
refl 12909
law 12922
subst 12912 12908 9388 12921 12923
spec 3464 12861 3465
subst 12907 12909 12777 12924 12925
refl 12903
law 12927
subst 12906 12902 12777 12926 12928
spec 3464 12862 3465
subst 12901 12903 12778 12929 12930
refl 12897
law 12932
subst 12900 12896 12778 12931 12933
spec 3464 12863 3465
subst 12895 12897 12779 12934 12935
refl 12891
law 12937
subst 12894 12890 12779 12936 12938
spec 3464 12864 3465
subst 12889 12891 12780 12939 12940
refl 12885
law 12942
subst 12888 12884 12780 12941 12943
spec 3464 12865 3465
subst 12883 12885 12781 12944 12945
refl 12879
law 12947
subst 12882 12878 12781 12946 12948
spec 3464 12866 3465
subst 12877 12879 12782 12949 12950
+ 8076 10367
+ 117 12952
+ 8131 8083
+ 132 12954
= 12955 133
= 12954 1
+ 17 617
+ 17 12958
+ 17 12959
+ 17 12960
+ 17 12961
+ 17 12962
+ 17 12963
+ 17 12964
+ 117 12965
+ 117 4518
+ 117 12967
+ 117 12968
+ 117 12969
+ 117 12970
+ 117 12971
+ 117 12972
+ 117 12973
+ 132 12974
= 12975 1
+ 117 12964
+ 17 12977
+ 132 12973
+ 117 12979
= 12980 118
= 12979 1
+ 117 12963
+ 17 12983
+ 132 12972
+ 117 12985
= 12986 118
= 12985 1
+ 117 12962
+ 17 12989
+ 132 12971
+ 117 12991
= 12992 118
= 12991 1
+ 117 12961
+ 17 12995
+ 132 12970
+ 117 12997
= 12998 118
= 12997 1
+ 117 12960
+ 17 13001
+ 132 12969
+ 117 13003
= 13004 118
= 13003 1
+ 117 12959
+ 17 13007
+ 132 12968
+ 117 13009
= 13010 118
= 13009 1
+ 117 12958
+ 17 13013
+ 132 12967
+ 117 13015
= 13016 118
= 13015 1
+ 17 9631
+ 117 9633
= 13020 118
refl 13019
law 13022
subst 13021 9631 9519 9636 13023
spec 3464 617 3465
subst 13018 13019 9520 13024 13025
refl 13014
law 13027
subst 13017 13013 9520 13026 13028
spec 3464 12958 3465
subst 13012 13014 12861 13029 13030
refl 13008
law 13032
subst 13011 13007 12861 13031 13033
spec 3464 12959 3465
subst 13006 13008 12862 13034 13035
refl 13002
law 13037
subst 13005 13001 12862 13036 13038
spec 3464 12960 3465
subst 13000 13002 12863 13039 13040
refl 12996
law 13042
subst 12999 12995 12863 13041 13043
spec 3464 12961 3465
subst 12994 12996 12864 13044 13045
refl 12990
law 13047
subst 12993 12989 12864 13046 13048
spec 3464 12962 3465
subst 12988 12990 12865 13049 13050
refl 12984
law 13052
subst 12987 12983 12865 13051 13053
spec 3464 12963 3465
subst 12982 12984 12866 13054 13055
refl 12978
law 13057
subst 12981 12977 12866 13056 13058
spec 3464 12964 3465
subst 12976 12978 12867 13059 13060
+ 117 10367
+ 117 13062
+ 132 8083
+ 132 13064
= 13065 133
= 13064 1
+ 117 10366
+ 17 13068
+ 132 8082
+ 117 13070
= 13071 118
= 13070 1
+ 117 10365
+ 17 13074
+ 132 8081
+ 117 13076
= 13077 118
= 13076 1
+ 117 10364
+ 17 13080
+ 132 8080
+ 117 13082
= 13083 118
= 13082 1
+ 117 10363
+ 17 13086
+ 132 8079
+ 117 13088
= 13089 118
= 13088 1
+ 117 10362
+ 17 13092
+ 132 8078
+ 117 13094
= 13095 118
= 13094 1
+ 117 10361
+ 17 13098
+ 132 8077
+ 117 13100
= 13101 118
= 13100 1
+ 117 10360
+ 17 13104
+ 132 8076
+ 117 13106
= 13107 118
= 13106 1
+ 17 335
+ 117 779
= 13111 118
refl 13110
law 13113
subst 13112 335 617 5380 13114
spec 3464 17 3465
subst 13109 13110 12958 13115 13116
refl 13105
law 13118
subst 13108 13104 12958 13117 13119
spec 3464 10360 3465
subst 13103 13105 12959 13120 13121
refl 13099
law 13123
subst 13102 13098 12959 13122 13124
spec 3464 10361 3465
subst 13097 13099 12960 13125 13126
refl 13093
law 13128
subst 13096 13092 12960 13127 13129
spec 3464 10362 3465
subst 13091 13093 12961 13130 13131
refl 13087
law 13133
subst 13090 13086 12961 13132 13134
spec 3464 10363 3465
subst 13085 13087 12962 13135 13136
refl 13081
law 13138
subst 13084 13080 12962 13137 13139
spec 3464 10364 3465
subst 13079 13081 12963 13140 13141
refl 13075
law 13143
subst 13078 13074 12963 13142 13144
spec 3464 10365 3465
subst 13073 13075 12964 13145 13146
refl 13069
law 13148
subst 13072 13068 12964 13147 13149
spec 3464 10366 3465
subst 13067 13069 12965 13150 13151
refl 13063
law 13153
subst 13066 13062 12965 13152 13154
spec 10096 10367 10097
subst 12957 13063 12966 13155 13156
subst 12957 12966 12867 13061 13157
refl 12953
law 13159
subst 12956 12952 12867 13158 13160
spec 10106 10367 10107
subst 12860 12953 12868 13161 13162
subst 12860 12868 12782 12951 13163
refl 12856
law 13165
subst 12859 12855 12782 13164 13166
spec 10116 10367 10117
subst 12776 12856 12783 13167 13168
subst 12776 12783 12710 12854 13169
refl 12772
law 13171
subst 12775 12771 12710 13170 13172
spec 10126 10367 10127
subst 12705 12772 12711 13173 13174
subst 12705 12711 12651 12770 13175
refl 12701
law 13177
subst 12704 12700 12651 13176 13178
spec 10136 10367 10137
subst 12647 12701 12652 13179 13180
subst 12647 12652 12605 12699 13181
refl 12643
law 13183
subst 12646 12642 12605 13182 13184
spec 10146 10367 10147
subst 12602 12643 12606 13185 13186
subst 12602 12606 12572 12641 13187
refl 12598
law 13189
subst 12601 12597 12572 13188 13190
spec 10156 10367 10157
subst 12570 12598 12573 13191 13192
subst 12570 12573 12552 12596 13193
refl 12566
law 13195
subst 12569 12565 12552 13194 13196
spec 10166 10367 10167
subst 12551 12566 12553 13197 13198
subst 12551 12553 8092 12564 13199
+ 8083 330
+ 8171 329
= 13202 10164
= 329 1
* 2024 117
= 13205 1
* 2023 117
+ 9669 13207
= 13208 1
+ 117 13207
= 13210 118
= 13207 1
* 2022 117
+ 9669 13213
= 13214 1
+ 117 13213
= 13216 118
= 13213 1
* 2021 117
+ 9669 13219
= 13220 1
+ 117 13219
= 13222 118
= 13219 1
* 2020 117
+ 9669 13225
= 13226 1
+ 117 13225
= 13228 118
= 13225 1
* 2019 117
+ 9669 13231
= 13232 1
+ 117 13231
= 13234 118
= 13231 1
* 2018 117
+ 9669 13237
= 13238 1
+ 117 13237
= 13240 118
= 13237 1
* 846 117
+ 9669 13243
= 13244 1
+ 117 13243
= 13246 118
= 13243 1
+ 9669 9669
= 13249 1
+ 117 9669
= 13251 118
refl 7851
law 13253
subst 13252 7466 17 9683 13254
+ 1 9669
= 13249 13256
refl 7848
law 13258
subst 13257 7466 17 9683 13259
subst 13250 7851 10360 13255 13260
spec 2605 17 2611
subst 13248 7848 10360 13261 13262
refl 7844
law 13264
subst 13247 7840 10360 13263 13265
+ 1 13243
= 13244 13267
refl 7841
law 13269
subst 13268 7466 17 9683 13270
subst 13245 7844 10361 13266 13271
spec 2625 17 2626
subst 13242 7841 10361 13272 13273
refl 12470
law 13275
subst 13241 7836 10361 13274 13276
+ 1 13237
= 13238 13278
refl 12467
law 13280
subst 13279 7466 17 9683 13281
subst 13239 12470 10362 13277 13282
spec 2640 17 2641
subst 13236 12467 10362 13283 13284
refl 12463
law 13286
subst 13235 12459 10362 13285 13287
+ 1 13231
= 13232 13289
refl 12460
law 13291
subst 13290 7466 17 9683 13292
subst 13233 12463 10363 13288 13293
spec 2655 17 2656
subst 13230 12460 10363 13294 13295
refl 12454
law 13297
subst 13229 12450 10363 13296 13298
+ 1 13225
= 13226 13300
refl 12451
law 13302
subst 13301 7466 17 9683 13303
subst 13227 12454 10364 13299 13304
spec 2670 17 2671
subst 13224 12451 10364 13305 13306
refl 12445
law 13308
subst 13223 12441 10364 13307 13309
+ 1 13219
= 13220 13311
refl 12442
law 13313
subst 13312 7466 17 9683 13314
subst 13221 12445 10365 13310 13315
spec 2685 17 2686
subst 13218 12442 10365 13316 13317
refl 12436
law 13319
subst 13217 12432 10365 13318 13320
+ 1 13213
= 13214 13322
refl 12433
law 13324
subst 13323 7466 17 9683 13325
subst 13215 12436 10366 13321 13326
spec 2700 17 2701
subst 13212 12433 10366 13327 13328
refl 12427
law 13330
subst 13211 12423 10366 13329 13331
+ 1 13207
= 13208 13333
refl 12424
law 13335
subst 13334 7466 17 9683 13336
subst 13209 12427 10367 13332 13337
spec 2715 17 2716
subst 13206 12424 10367 13338 13339
= 329 4913
refl 330
law 13342
subst 13341 310 2024 2277 13343
subst 13204 12419 10367 13340 13344
refl 13201
law 13346
subst 13203 330 10367 13345 13347
+ 1 329
= 8072 13349
= 8071 1
* 2024 132
= 13352 1
* 2023 132
+ 9671 13354
= 13355 1
+ 132 13354
= 13357 133
= 13354 1
* 2022 132
+ 9671 13360
= 13361 1
+ 132 13360
= 13363 133
= 13360 1
* 2021 132
+ 9671 13366
= 13367 1
+ 132 13366
= 13369 133
= 13366 1
* 2020 132
+ 9671 13372
= 13373 1
+ 132 13372
= 13375 133
= 13372 1
* 2019 132
+ 9671 13378
= 13379 1
+ 132 13378
= 13381 133
= 13378 1
* 2018 132
+ 9671 13384
= 13385 1
+ 132 13384
= 13387 133
= 13384 1
* 846 132
+ 9671 13390
= 13391 1
+ 132 13390
= 13393 133
= 13390 1
+ 9671 9671
= 13396 1
+ 132 9671
= 13398 133
refl 13251
law 13400
subst 13399 9669 117 9677 13401
= 13396 9681
refl 13249
law 13404
subst 13403 9669 117 9677 13405
subst 13397 13251 8076 13402 13406
spec 2605 117 2611
subst 13395 13249 8076 13407 13408
refl 13246
law 13410
subst 13394 13243 8076 13409 13411
+ 1 13390
= 13391 13413
refl 13244
law 13415
subst 13414 9669 117 9677 13416
subst 13392 13246 8077 13412 13417
spec 2625 117 2626
subst 13389 13244 8077 13418 13419
refl 13240
law 13421
subst 13388 13237 8077 13420 13422
+ 1 13384
= 13385 13424
refl 13238
law 13426
subst 13425 9669 117 9677 13427
subst 13386 13240 8078 13423 13428
spec 2640 117 2641
subst 13383 13238 8078 13429 13430
refl 13234
law 13432
subst 13382 13231 8078 13431 13433
+ 1 13378
= 13379 13435
refl 13232
law 13437
subst 13436 9669 117 9677 13438
subst 13380 13234 8079 13434 13439
spec 2655 117 2656
subst 13377 13232 8079 13440 13441
refl 13228
law 13443
subst 13376 13225 8079 13442 13444
+ 1 13372
= 13373 13446
refl 13226
law 13448
subst 13447 9669 117 9677 13449
subst 13374 13228 8080 13445 13450
spec 2670 117 2671
subst 13371 13226 8080 13451 13452
refl 13222
law 13454
subst 13370 13219 8080 13453 13455
+ 1 13366
= 13367 13457
refl 13220
law 13459
subst 13458 9669 117 9677 13460
subst 13368 13222 8081 13456 13461
spec 2685 117 2686
subst 13365 13220 8081 13462 13463
refl 13216
law 13465
subst 13364 13213 8081 13464 13466
+ 1 13360
= 13361 13468
refl 13214
law 13470
subst 13469 9669 117 9677 13471
subst 13362 13216 8082 13467 13472
spec 2700 117 2701
subst 13359 13214 8082 13473 13474
refl 13210
law 13476
subst 13358 13207 8082 13475 13477
+ 1 13354
= 13355 13479
refl 13208
law 13481
subst 13480 9669 117 9677 13482
subst 13356 13210 8083 13478 13483
spec 2715 117 2716
subst 13353 13208 8083 13484 13485
= 8071 5228
refl 329
law 13488
subst 13487 310 2024 2277 13489
subst 13351 13205 8083 13486 13490
refl 331
law 13492
subst 13350 329 8083 13491 13493
subst 12548 13201 12549 13348 13494
subst 12548 12549 8092 13200 13495
refl 333
law 13497
subst 12547 331 8092 13496 13498
subst 10352 12414 10359 12545 13499
subst 10352 10359 8101 12413 13500
refl 334
law 13502
subst 10351 333 8101 13501 13503
subst 8075 9842 8102 10350 13504
subst 8075 8102 338 9841 13505
gen 13506
gen 13507
gen 13508
gen 13509
mp 343 8070 13510
intro 13511
= 7947 1
* 1 64
+ 13514 13514
+ 13514 13515
+ 13514 13516
+ 13514 13517
+ 13514 13518
+ 13514 13519
+ 13514 13520
+ 13514 13521
= 1 7973
= 7973 1
* 2024 13514
* 5 1053
* 2024 13526
= 13527 1
* 51 13514
* 2023 13514
+ 13529 13530
* 51 13526
* 2023 13526
+ 13532 13533
= 13534 1
+ 13514 13530
+ 13526 13533
+ 13526 1
= 13537 13538
= 13533 1
* 2022 13514
+ 13529 13541
* 2022 13526
+ 13532 13543
= 13544 1
+ 13514 13541
+ 13526 13543
= 13547 13538
= 13543 1
* 2021 13514
+ 13529 13550
* 2021 13526
+ 13532 13552
= 13553 1
+ 13514 13550
+ 13526 13552
= 13556 13538
= 13552 1
* 2020 13514
+ 13529 13559
* 2020 13526
+ 13532 13561
= 13562 1
+ 13514 13559
+ 13526 13561
= 13565 13538
= 13561 1
* 2019 13514
+ 13529 13568
* 2019 13526
+ 13532 13570
= 13571 1
+ 13514 13568
+ 13526 13570
= 13574 13538
= 13570 1
* 2018 13514
+ 13529 13577
* 2018 13526
+ 13532 13579
= 13580 1
+ 13514 13577
+ 13526 13579
= 13583 13538
= 13579 1
* 846 13514
+ 13529 13586
* 846 13526
+ 13532 13588
= 13589 1
+ 13514 13586
+ 13526 13588
= 13592 13538
= 13588 1
+ 13529 13529
+ 13532 13532
= 13596 1
+ 13514 13529
+ 13526 13532
= 13599 13538
spec 56 13514 913
refl 13598
law 13602
subst 13600 13529 13514 13601 13603
+ 1 13532
= 13596 13605
refl 13595
law 13607
subst 13606 13529 13514 13601 13608
subst 13597 13598 13515 13604 13609
spec 2605 13514 2611
subst 13594 13595 13515 13610 13611
refl 13591
law 13613
subst 13593 13586 13515 13612 13614
+ 1 13588
= 13589 13616
refl 13587
law 13618
subst 13617 13529 13514 13601 13619
subst 13590 13591 13516 13615 13620
spec 2625 13514 2626
subst 13585 13587 13516 13621 13622
refl 13582
law 13624
subst 13584 13577 13516 13623 13625
+ 1 13579
= 13580 13627
refl 13578
law 13629
subst 13628 13529 13514 13601 13630
subst 13581 13582 13517 13626 13631
spec 2640 13514 2641
subst 13576 13578 13517 13632 13633
refl 13573
law 13635
subst 13575 13568 13517 13634 13636
+ 1 13570
= 13571 13638
refl 13569
law 13640
subst 13639 13529 13514 13601 13641
subst 13572 13573 13518 13637 13642
spec 2655 13514 2656
subst 13567 13569 13518 13643 13644
refl 13564
law 13646
subst 13566 13559 13518 13645 13647
+ 1 13561
= 13562 13649
refl 13560
law 13651
subst 13650 13529 13514 13601 13652
subst 13563 13564 13519 13648 13653
spec 2670 13514 2671
subst 13558 13560 13519 13654 13655
refl 13555
law 13657
subst 13557 13550 13519 13656 13658
+ 1 13552
= 13553 13660
refl 13551
law 13662
subst 13661 13529 13514 13601 13663
subst 13554 13555 13520 13659 13664
spec 2685 13514 2686
subst 13549 13551 13520 13665 13666
refl 13546
law 13668
subst 13548 13541 13520 13667 13669
+ 1 13543
= 13544 13671
refl 13542
law 13673
subst 13672 13529 13514 13601 13674
subst 13545 13546 13521 13670 13675
spec 2700 13514 2701
subst 13540 13542 13521 13676 13677
refl 13536
law 13679
subst 13539 13530 13521 13678 13680
+ 1 13533
= 13534 13682
refl 13531
law 13684
subst 13683 13529 13514 13601 13685
subst 13535 13536 13522 13681 13686
spec 2715 13514 2716
subst 13528 13531 13522 13687 13688
* 2024 294
* 2024 7972
= 13691 2713
= 7972 1
* 1 59
* 5 69
= 13695 59
refl 13694
law 13697
subst 13696 59 64 5875 13698
* 64 1
spec 5866 1 5868
* 59 1
* 69 5
= 13703 64
refl 13702
law 13705
subst 13704 59 64 5875 13706
= 1 13703
spec 84 1 5885
subst 13708 13702 294 13709 13706
subst 13693 13702 13700 13707 13710
subst 13693 13700 13694 13701 13711
subst 13693 13694 13514 13699 13712
refl 13690
law 13714
subst 13692 294 13514 13713 13715
* 1 7972
= 7973 13717
refl 325
law 13719
subst 13718 310 2024 2277 13720
subst 13524 13690 13525 13716 13721
subst 13524 13525 13522 13689 13722
subst 13523 325 13522 13723 13720
* 2018 13516
+ 13526 13526
+ 13526 13726
* 2018 13727
= 13728 1
+ 13516 13519
+ 13526 13727
+ 13526 13731
+ 13526 13732
+ 13727 13733
= 13734 1
+ 13515 13519
+ 13514 13736
+ 13726 13733
+ 13526 13738
= 13739 13538
+ 13726 1
+ 13526 13538
= 13741 13742
* 17 492
+ 13744 5
+ 13745 1
+ 13744 8
= 13746 13747
all 13748
spec 23 13514 913
spec 13749 13514 13750
spec 13743 13519 13751
refl 13737
law 13753
subst 13740 13736 13521 13752 13754
+ 13727 1
+ 13526 13741
= 13756 13757
spec 13749 13515 13750
spec 13758 13519 13759
subst 13735 13737 13522 13755 13760
* 51 13516
* 846 13516
+ 13762 13763
* 51 13727
* 846 13727
+ 13765 13766
= 13767 1
+ 13516 13763
+ 13727 13766
= 13770 13756
= 13766 1
+ 13516 13516
+ 13727 13727
= 13774 1
+ 13515 13516
+ 13514 13776
+ 13726 13727
+ 13526 13778
= 13779 13538
spec 13743 13516 13751
refl 13777
law 13782
subst 13780 13776 13518 13781 13783
spec 13758 13516 13759
subst 13775 13777 13519 13784 13785
+ 13762 13762
+ 13765 13765
= 13788 1
+ 13516 13762
+ 13727 13765
= 13791 13756
= 13765 1
* 51 13515
+ 13529 13794
* 51 13726
+ 13532 13796
= 13797 1
+ 13514 13794
+ 13526 13796
= 13800 13538
= 13796 1
* 51 13538
+ 13532 55
= 13803 13804
spec 7604 13514 7605
spec 13805 13514 13806
subst 13802 13595 13515 13610 13807
refl 13799
law 13809
subst 13801 13794 13515 13808 13810
+ 1 13796
= 13797 13812
refl 13795
law 13814
subst 13813 13529 13514 13601 13815
subst 13798 13799 13516 13811 13816
spec 13805 13515 13806
subst 13793 13795 13516 13817 13818
refl 13790
law 13820
subst 13792 13762 13516 13819 13821
+ 1 13765
= 13788 13823
refl 13787
law 13825
subst 13824 13762 13516 13819 13826
subst 13789 13790 13773 13822 13827
spec 2605 13516 2611
subst 13772 13787 13773 13828 13829
subst 13772 13773 13519 13786 13830
refl 13769
law 13832
subst 13771 13763 13519 13831 13833
+ 1 13766
= 13767 13835
refl 13764
law 13837
subst 13836 13762 13516 13819 13838
subst 13768 13769 13730 13834 13839
spec 2625 13516 2626
subst 13729 13764 13730 13840 13841
subst 13729 13730 13522 13761 13842
* 2018 323
* 2018 7946
= 13845 2623
= 7946 1
* 7827 293
* 10361 288
= 13849 1
* 7826 293
+ 294 13851
* 10360 288
+ 7972 13853
= 13854 1
+ 13514 13851
+ 13526 13853
= 13857 13538
= 13853 1
+ 294 294
+ 7972 7972
= 13861 1
+ 13514 294
+ 13526 7972
= 13864 13538
refl 13863
law 13866
subst 13865 294 13514 13713 13867
+ 1 7972
= 13861 13869
refl 13860
law 13871
subst 13870 294 13514 13713 13872
subst 13862 13863 13515 13868 13873
* 10360 1
+ 70 70
= 13875 13876
* 140 1
+ 525 59
= 13878 13879
all 13880
spec 80 5 913
spec 13881 5 13882
spec 13877 293 13883
subst 13859 13860 13515 13874 13884
refl 13856
law 13886
subst 13858 13851 13515 13885 13887
+ 1 13853
= 13854 13889
refl 13852
law 13891
subst 13890 294 13514 13713 13892
subst 13855 13856 13516 13888 13893
* 10361 1
+ 70 13875
= 13895 13896
spec 13881 7826 13882
spec 13897 293 13898
subst 13850 13852 13516 13894 13899
* 1 288
= 7946 13901
refl 323
law 13903
subst 13902 315 7827 7880 13904
subst 13847 13848 13516 13900 13905
refl 13844
law 13907
subst 13846 323 13516 13906 13908
* 1 7946
= 7947 13910
subst 13911 274 2018 2247 8023
subst 13513 13844 13725 13909 13912
subst 13513 13725 13522 13843 13913
subst 13513 13522 325 13724 13914
gen 13915
gen 13916
mp 328 13512 13917
intro 13918
= 7944 1
+ 13901 13901
+ 13901 13921
+ 13901 13922
+ 13901 13923
+ 13901 13924
+ 13901 13925
+ 13901 13926
+ 13901 13927
+ 13901 13928
+ 13901 13929
+ 13901 13930
+ 13901 13931
+ 13901 13932
+ 13901 13933
+ 13901 13934
+ 13901 13935
+ 13901 13936
+ 13901 13937
+ 13901 13938
+ 13901 13939
+ 13901 13940
+ 13901 13941
+ 13901 13942
+ 13901 13943
+ 13901 13944
+ 13901 13945
= 1 7965
= 7965 1
* 2024 13922
* 5 360
+ 13950 13950
+ 13950 13951
* 2024 13952
= 13953 1
+ 13922 13943
+ 13950 13952
+ 13950 13956
+ 13950 13957
+ 13950 13958
+ 13950 13959
+ 13950 13960
+ 13950 13961
+ 13950 13962
+ 13950 13963
+ 13950 13964
+ 13950 13965
+ 13950 13966
+ 13950 13967
+ 13950 13968
+ 13950 13969
+ 13950 13970
+ 13950 13971
+ 13950 13972
+ 13950 13973
+ 13950 13974
+ 13950 13975
+ 13952 13976
= 13977 1
+ 13921 13943
+ 13901 13979
+ 13951 13976
+ 13950 13981
+ 13950 1
= 13982 13983
+ 13951 1
+ 13950 13983
= 13985 13986
* 17 489
+ 13988 5
+ 13989 1
+ 13988 8
= 13990 13991
all 13992
spec 23 13901 913
spec 13993 13901 13994
spec 13987 13943 13995
refl 13980
law 13997
subst 13984 13979 13945 13996 13998
+ 13952 1
+ 13950 13985
= 14000 14001
spec 13993 13921 13994
spec 14002 13943 14003
subst 13978 13980 13946 13999 14004
* 51 13922
* 2023 13922
+ 14006 14007
* 51 13952
* 2023 13952
+ 14009 14010
= 14011 1
+ 13922 14007
+ 13952 14010
= 14014 14000
= 14010 1
+ 13922 13940
+ 13952 13973
= 14018 1
+ 13921 13940
+ 13901 14020
+ 13951 13973
+ 13950 14022
= 14023 13983
spec 13987 13940 13995
refl 14021
law 14026
subst 14024 14020 13942 14025 14027
spec 14002 13940 14003
subst 14019 14021 13943 14028 14029
* 2022 13922
+ 14006 14031
* 2022 13952
+ 14009 14033
= 14034 1
+ 13922 14031
+ 13952 14033
= 14037 14000
= 14033 1
+ 13922 13937
+ 13952 13970
= 14041 1
+ 13921 13937
+ 13901 14043
+ 13951 13970
+ 13950 14045
= 14046 13983
spec 13987 13937 13995
refl 14044
law 14049
subst 14047 14043 13939 14048 14050
spec 14002 13937 14003
subst 14042 14044 13940 14051 14052
* 2021 13922
+ 14006 14054
* 2021 13952
+ 14009 14056
= 14057 1
+ 13922 14054
+ 13952 14056
= 14060 14000
= 14056 1
+ 13922 13934
+ 13952 13967
= 14064 1
+ 13921 13934
+ 13901 14066
+ 13951 13967
+ 13950 14068
= 14069 13983
spec 13987 13934 13995
refl 14067
law 14072
subst 14070 14066 13936 14071 14073
spec 14002 13934 14003
subst 14065 14067 13937 14074 14075
* 2020 13922
+ 14006 14077
* 2020 13952
+ 14009 14079
= 14080 1
+ 13922 14077
+ 13952 14079
= 14083 14000
= 14079 1
+ 13922 13931
+ 13952 13964
= 14087 1
+ 13921 13931
+ 13901 14089
+ 13951 13964
+ 13950 14091
= 14092 13983
spec 13987 13931 13995
refl 14090
law 14095
subst 14093 14089 13933 14094 14096
spec 14002 13931 14003
subst 14088 14090 13934 14097 14098
* 2019 13922
+ 14006 14100
* 2019 13952
+ 14009 14102
= 14103 1
+ 13922 14100
+ 13952 14102
= 14106 14000
= 14102 1
+ 13922 13928
+ 13952 13961
= 14110 1
+ 13921 13928
+ 13901 14112
+ 13951 13961
+ 13950 14114
= 14115 13983
spec 13987 13928 13995
refl 14113
law 14118
subst 14116 14112 13930 14117 14119
spec 14002 13928 14003
subst 14111 14113 13931 14120 14121
* 2018 13922
+ 14006 14123
* 2018 13952
+ 14009 14125
= 14126 1
+ 13922 14123
+ 13952 14125
= 14129 14000
= 14125 1
+ 13922 13925
+ 13952 13958
= 14133 1
+ 13921 13925
+ 13901 14135
+ 13951 13958
+ 13950 14137
= 14138 13983
spec 13987 13925 13995
refl 14136
law 14141
subst 14139 14135 13927 14140 14142
spec 14002 13925 14003
subst 14134 14136 13928 14143 14144
* 846 13922
+ 14006 14146
* 846 13952
+ 14009 14148
= 14149 1
+ 13922 14146
+ 13952 14148
= 14152 14000
= 14148 1
+ 13922 13922
+ 13952 13952
= 14156 1
+ 13921 13922
+ 13901 14158
+ 13951 13952
+ 13950 14160
= 14161 13983
spec 13987 13922 13995
refl 14159
law 14164
subst 14162 14158 13924 14163 14165
spec 14002 13922 14003
subst 14157 14159 13925 14166 14167
+ 14006 14006
+ 14009 14009
= 14170 1
+ 13922 14006
+ 13952 14009
= 14173 14000
= 14009 1
* 51 13901
* 51 13921
+ 14176 14177
* 51 13950
* 51 13951
+ 14179 14180
= 14181 1
+ 13901 14177
+ 13950 14180
= 14184 13983
= 14180 1
+ 14176 14176
+ 14179 14179
= 14188 1
+ 13901 14176
+ 13950 14179
= 14191 13983
spec 56 13901 913
refl 14190
law 14194
subst 14192 14176 13901 14193 14195
+ 1 14179
= 14188 14197
refl 14187
law 14199
subst 14198 14176 13901 14193 14200
subst 14189 14190 13921 14196 14201
* 51 13983
+ 14179 55
= 14203 14204
spec 7604 13901 7605
spec 14205 13901 14206
subst 14186 14187 13921 14202 14207
refl 14183
law 14209
subst 14185 14177 13921 14208 14210
+ 1 14180
= 14181 14212
refl 14178
law 14214
subst 14213 14176 13901 14193 14215
subst 14182 14183 13922 14211 14216
spec 14205 13921 14206
subst 14175 14178 13922 14217 14218
refl 14172
law 14220
subst 14174 14006 13922 14219 14221
+ 1 14009
= 14170 14223
refl 14169
law 14225
subst 14224 14006 13922 14219 14226
subst 14171 14172 14155 14222 14227
spec 2605 13922 2611
subst 14154 14169 14155 14228 14229
subst 14154 14155 13925 14168 14230
refl 14151
law 14232
subst 14153 14146 13925 14231 14233
+ 1 14148
= 14149 14235
refl 14147
law 14237
subst 14236 14006 13922 14219 14238
subst 14150 14151 14132 14234 14239
spec 2625 13922 2626
subst 14131 14147 14132 14240 14241
subst 14131 14132 13928 14145 14242
refl 14128
law 14244
subst 14130 14123 13928 14243 14245
+ 1 14125
= 14126 14247
refl 14124
law 14249
subst 14248 14006 13922 14219 14250
subst 14127 14128 14109 14246 14251
spec 2640 13922 2641
subst 14108 14124 14109 14252 14253
subst 14108 14109 13931 14122 14254
refl 14105
law 14256
subst 14107 14100 13931 14255 14257
+ 1 14102
= 14103 14259
refl 14101
law 14261
subst 14260 14006 13922 14219 14262
subst 14104 14105 14086 14258 14263
spec 2655 13922 2656
subst 14085 14101 14086 14264 14265
subst 14085 14086 13934 14099 14266
refl 14082
law 14268
subst 14084 14077 13934 14267 14269
+ 1 14079
= 14080 14271
refl 14078
law 14273
subst 14272 14006 13922 14219 14274
subst 14081 14082 14063 14270 14275
spec 2670 13922 2671
subst 14062 14078 14063 14276 14277
subst 14062 14063 13937 14076 14278
refl 14059
law 14280
subst 14061 14054 13937 14279 14281
+ 1 14056
= 14057 14283
refl 14055
law 14285
subst 14284 14006 13922 14219 14286
subst 14058 14059 14040 14282 14287
spec 2685 13922 2686
subst 14039 14055 14040 14288 14289
subst 14039 14040 13940 14053 14290
refl 14036
law 14292
subst 14038 14031 13940 14291 14293
+ 1 14033
= 14034 14295
refl 14032
law 14297
subst 14296 14006 13922 14219 14298
subst 14035 14036 14017 14294 14299
spec 2700 13922 2701
subst 14016 14032 14017 14300 14301
subst 14016 14017 13943 14030 14302
refl 14013
law 14304
subst 14015 14007 13943 14303 14305
+ 1 14010
= 14011 14307
refl 14008
law 14309
subst 14308 14006 13922 14219 14310
subst 14012 14013 13955 14306 14311
spec 2715 13922 2716
subst 13954 14008 13955 14312 14313
subst 13954 13955 13946 14005 14314
* 2024 291
* 2024 7964
= 14317 2713
= 7964 1
* 2018 13901
* 2018 13950
= 14321 1
* 846 13901
+ 14176 14323
* 846 13950
+ 14179 14325
= 14326 1
+ 13901 14323
+ 13950 14325
= 14329 13983
= 14325 1
spec 2605 13901 2611
subst 14331 14187 13921 14202 14332
refl 14328
law 14334
subst 14330 14323 13921 14333 14335
+ 1 14325
= 14326 14337
refl 14324
law 14339
subst 14338 14176 13901 14193 14340
subst 14327 14328 13922 14336 14341
spec 2625 13901 2626
subst 14322 14324 13922 14342 14343
* 2018 290
* 2018 7963
= 14346 2623
= 7963 1
* 5 64
* 17 1053
= 14350 1
* 64 5
spec 5866 5 5868
* 59 5
* 69 17
= 14355 4906
refl 14354
law 14357
subst 14356 59 64 5875 14358
= 1 14355
spec 84 5 5885
subst 14360 14354 14349 14361 14358
subst 14351 14354 14352 14359 14362
subst 14351 14352 13901 14353 14363
* 17 69
= 14365 70
refl 6274
law 14367
subst 14366 59 64 5875 14368
spec 6137 1 6138
subst 14348 6274 14349 14369 14370
subst 14348 14349 13901 14364 14371
refl 14345
law 14373
subst 14347 290 13901 14372 14374
* 1 7963
= 7964 14376
refl 291
law 14378
subst 14377 274 2018 2247 14379
subst 14319 14345 14320 14375 14380
subst 14319 14320 13922 14344 14381
refl 14316
law 14383
subst 14318 291 13922 14382 14384
* 1 7964
= 7965 14386
refl 319
law 14388
subst 14387 310 2024 2277 14389
subst 13948 14316 13949 14385 14390
subst 13948 13949 13946 14315 14391
subst 13947 319 13946 14392 14389
* 2018 13928
* 2018 13961
= 14395 1
+ 13928 13937
+ 13961 13970
= 14398 1
+ 13927 13937
+ 13901 14400
+ 13960 13970
+ 13950 14402
= 14403 13983
= 14402 1
+ 13926 13937
+ 13901 14406
+ 13959 13970
+ 13950 14408
= 14409 13983
= 14408 1
+ 13925 13937
+ 13901 14412
+ 13958 13970
+ 13950 14414
= 14415 13983
= 14414 1
+ 13924 13937
+ 13901 14418
+ 13957 13970
+ 13950 14420
= 14421 13983
= 14420 1
+ 13923 13937
+ 13901 14424
+ 13956 13970
+ 13950 14426
= 14427 13983
= 14426 1
+ 13901 14040
+ 13950 14041
= 14431 13983
refl 14430
law 14433
subst 14432 14040 13940 14053 14434
+ 13956 1
+ 13950 14000
= 14436 14437
spec 13993 13922 13994
spec 14438 13937 14439
subst 14429 14430 13941 14435 14440
refl 14425
law 14442
subst 14428 14424 13941 14441 14443
+ 13957 1
+ 13950 14436
= 14445 14446
spec 13993 13923 13994
spec 14447 13937 14448
subst 14423 14425 13942 14444 14449
refl 14419
law 14451
subst 14422 14418 13942 14450 14452
+ 13958 1
+ 13950 14445
= 14454 14455
spec 13993 13924 13994
spec 14456 13937 14457
subst 14417 14419 13943 14453 14458
refl 14413
law 14460
subst 14416 14412 13943 14459 14461
+ 13959 1
+ 13950 14454
= 14463 14464
spec 13993 13925 13994
spec 14465 13937 14466
subst 14411 14413 13944 14462 14467
refl 14407
law 14469
subst 14410 14406 13944 14468 14470
+ 13960 1
+ 13950 14463
= 14472 14473
spec 13993 13926 13994
spec 14474 13937 14475
subst 14405 14407 13945 14471 14476
refl 14401
law 14478
subst 14404 14400 13945 14477 14479
+ 13961 1
+ 13950 14472
= 14481 14482
spec 13993 13927 13994
spec 14483 13937 14484
subst 14399 14401 13946 14480 14485
* 51 13928
* 846 13928
+ 14487 14488
* 51 13961
* 846 13961
+ 14490 14491
= 14492 1
+ 13928 14488
+ 13961 14491
= 14495 14481
= 14491 1
+ 13928 13928
+ 13961 13961
= 14499 1
+ 13927 13928
+ 13901 14501
+ 13960 13961
+ 13950 14503
= 14504 13983
= 14503 1
+ 13926 13928
+ 13901 14507
+ 13959 13961
+ 13950 14509
= 14510 13983
= 14509 1
+ 13925 13928
+ 13901 14513
+ 13958 13961
+ 13950 14515
= 14516 13983
= 14515 1
+ 13924 13928
+ 13901 14519
+ 13957 13961
+ 13950 14521
= 14522 13983
= 14521 1
+ 13923 13928
+ 13901 14525
+ 13956 13961
+ 13950 14527
= 14528 13983
= 14527 1
+ 13901 14109
+ 13950 14110
= 14532 13983
refl 14531
law 14534
subst 14533 14109 13931 14122 14535
spec 14438 13928 14439
subst 14530 14531 13932 14536 14537
refl 14526
law 14539
subst 14529 14525 13932 14538 14540
spec 14447 13928 14448
subst 14524 14526 13933 14541 14542
refl 14520
law 14544
subst 14523 14519 13933 14543 14545
spec 14456 13928 14457
subst 14518 14520 13934 14546 14547
refl 14514
law 14549
subst 14517 14513 13934 14548 14550
spec 14465 13928 14466
subst 14512 14514 13935 14551 14552
refl 14508
law 14554
subst 14511 14507 13935 14553 14555
spec 14474 13928 14475
subst 14506 14508 13936 14556 14557
refl 14502
law 14559
subst 14505 14501 13936 14558 14560
spec 14483 13928 14484
subst 14500 14502 13937 14561 14562
+ 14487 14487
+ 14490 14490
= 14565 1
+ 13928 14487
+ 13961 14490
= 14568 14481
= 14490 1
* 51 13927
+ 14176 14571
* 51 13960
+ 14179 14573
= 14574 1
+ 13901 14571
+ 13950 14573
= 14577 13983
= 14573 1
* 51 13926
+ 14176 14580
* 51 13959
+ 14179 14582
= 14583 1
+ 13901 14580
+ 13950 14582
= 14586 13983
= 14582 1
* 51 13925
+ 14176 14589
* 51 13958
+ 14179 14591
= 14592 1
+ 13901 14589
+ 13950 14591
= 14595 13983
= 14591 1
* 51 13924
+ 14176 14598
* 51 13957
+ 14179 14600
= 14601 1
+ 13901 14598
+ 13950 14600
= 14604 13983
= 14600 1
* 51 13923
+ 14176 14607
* 51 13956
+ 14179 14609
= 14610 1
+ 13901 14607
+ 13950 14609
= 14613 13983
= 14609 1
+ 14176 14006
+ 14179 14009
= 14617 1
+ 13901 14006
+ 13950 14009
= 14620 13983
refl 14619
law 14622
subst 14621 14006 13922 14219 14623
= 14617 14223
refl 14616
law 14626
subst 14625 14176 13901 14193 14627
subst 14618 14619 13923 14624 14628
spec 14205 13922 14206
subst 14615 14616 13923 14629 14630
refl 14612
law 14632
subst 14614 14607 13923 14631 14633
+ 1 14609
= 14610 14635
refl 14608
law 14637
subst 14636 14176 13901 14193 14638
subst 14611 14612 13924 14634 14639
spec 14205 13923 14206
subst 14606 14608 13924 14640 14641
refl 14603
law 14643
subst 14605 14598 13924 14642 14644
+ 1 14600
= 14601 14646
refl 14599
law 14648
subst 14647 14176 13901 14193 14649
subst 14602 14603 13925 14645 14650
spec 14205 13924 14206
subst 14597 14599 13925 14651 14652
refl 14594
law 14654
subst 14596 14589 13925 14653 14655
+ 1 14591
= 14592 14657
refl 14590
law 14659
subst 14658 14176 13901 14193 14660
subst 14593 14594 13926 14656 14661
spec 14205 13925 14206
subst 14588 14590 13926 14662 14663
refl 14585
law 14665
subst 14587 14580 13926 14664 14666
+ 1 14582
= 14583 14668
refl 14581
law 14670
subst 14669 14176 13901 14193 14671
subst 14584 14585 13927 14667 14672
spec 14205 13926 14206
subst 14579 14581 13927 14673 14674
refl 14576
law 14676
subst 14578 14571 13927 14675 14677
+ 1 14573
= 14574 14679
refl 14572
law 14681
subst 14680 14176 13901 14193 14682
subst 14575 14576 13928 14678 14683
spec 14205 13927 14206
subst 14570 14572 13928 14684 14685
refl 14567
law 14687
subst 14569 14487 13928 14686 14688
+ 1 14490
= 14565 14690
refl 14564
law 14692
subst 14691 14487 13928 14686 14693
subst 14566 14567 14498 14689 14694
spec 2605 13928 2611
subst 14497 14564 14498 14695 14696
subst 14497 14498 13937 14563 14697
refl 14494
law 14699
subst 14496 14488 13937 14698 14700
+ 1 14491
= 14492 14702
refl 14489
law 14704
subst 14703 14487 13928 14686 14705
subst 14493 14494 14397 14701 14706
spec 2625 13928 2626
subst 14396 14489 14397 14707 14708
subst 14396 14397 13946 14486 14709
* 2018 317
* 2018 7943
= 14712 2623
= 7943 1
+ 288 288
+ 288 14715
+ 288 14716
+ 288 14717
+ 288 14718
+ 288 14719
+ 288 14720
+ 288 14721
* 14722 1
+ 360 360
+ 360 14724
+ 360 14725
+ 360 14726
+ 360 14727
+ 360 14728
+ 360 14729
+ 360 14730
* 14731 5
= 14732 1
* 14721 1
+ 290 14734
* 14730 5
+ 7963 14736
= 14737 1
+ 13901 14734
+ 13950 14736
= 14740 13983
= 14736 1
* 14720 1
+ 290 14743
* 14729 5
+ 7963 14745
= 14746 1
+ 13901 14743
+ 13950 14745
= 14749 13983
= 14745 1
* 14719 1
+ 290 14752
* 14728 5
+ 7963 14754
= 14755 1
+ 13901 14752
+ 13950 14754
= 14758 13983
= 14754 1
* 14718 1
+ 290 14761
* 14727 5
+ 7963 14763
= 14764 1
+ 13901 14761
+ 13950 14763
= 14767 13983
= 14763 1
* 14717 1
+ 290 14770
* 14726 5
+ 7963 14772
= 14773 1
+ 13901 14770
+ 13950 14772
= 14776 13983
= 14772 1
* 14716 1
+ 290 14779
* 14725 5
+ 7963 14781
= 14782 1
+ 13901 14779
+ 13950 14781
= 14785 13983
= 14781 1
* 14715 1
+ 290 14788
* 14724 5
+ 7963 14790
= 14791 1
+ 13901 14788
+ 13950 14790
= 14794 13983
= 14790 1
+ 290 290
+ 7963 7963
= 14798 1
+ 13901 290
+ 13950 7963
= 14801 13983
refl 14800
law 14803
subst 14802 290 13901 14372 14804
+ 1 7963
= 14798 14806
refl 14797
law 14808
subst 14807 290 13901 14372 14809
subst 14799 14800 13921 14805 14810
* 14724 1
+ 6135 6135
= 14812 14813
+ 489 5
* 14815 1
+ 7697 59
= 14816 14817
all 14818
spec 80 288 913
spec 14819 288 14820
spec 14814 1 14821
subst 14796 14797 13921 14811 14822
refl 14793
law 14824
subst 14795 14788 13921 14823 14825
+ 1 14790
= 14791 14827
refl 14789
law 14829
subst 14828 290 13901 14372 14830
subst 14792 14793 13922 14826 14831
* 14725 1
+ 6135 14812
= 14833 14834
spec 14819 14715 14820
spec 14835 1 14836
subst 14787 14789 13922 14832 14837
refl 14784
law 14839
subst 14786 14779 13922 14838 14840
+ 1 14781
= 14782 14842
refl 14780
law 14844
subst 14843 290 13901 14372 14845
subst 14783 14784 13923 14841 14846
* 14726 1
+ 6135 14833
= 14848 14849
spec 14819 14716 14820
spec 14850 1 14851
subst 14778 14780 13923 14847 14852
refl 14775
law 14854
subst 14777 14770 13923 14853 14855
+ 1 14772
= 14773 14857
refl 14771
law 14859
subst 14858 290 13901 14372 14860
subst 14774 14775 13924 14856 14861
* 14727 1
+ 6135 14848
= 14863 14864
spec 14819 14717 14820
spec 14865 1 14866
subst 14769 14771 13924 14862 14867
refl 14766
law 14869
subst 14768 14761 13924 14868 14870
+ 1 14763
= 14764 14872
refl 14762
law 14874
subst 14873 290 13901 14372 14875
subst 14765 14766 13925 14871 14876
* 14728 1
+ 6135 14863
= 14878 14879
spec 14819 14718 14820
spec 14880 1 14881
subst 14760 14762 13925 14877 14882
refl 14757
law 14884
subst 14759 14752 13925 14883 14885
+ 1 14754
= 14755 14887
refl 14753
law 14889
subst 14888 290 13901 14372 14890
subst 14756 14757 13926 14886 14891
* 14729 1
+ 6135 14878
= 14893 14894
spec 14819 14719 14820
spec 14895 1 14896
subst 14751 14753 13926 14892 14897
refl 14748
law 14899
subst 14750 14743 13926 14898 14900
+ 1 14745
= 14746 14902
refl 14744
law 14904
subst 14903 290 13901 14372 14905
subst 14747 14748 13927 14901 14906
* 14730 1
+ 6135 14893
= 14908 14909
spec 14819 14720 14820
spec 14910 1 14911
subst 14742 14744 13927 14907 14912
refl 14739
law 14914
subst 14741 14734 13927 14913 14915
+ 1 14736
= 14737 14917
refl 14735
law 14919
subst 14918 290 13901 14372 14920
subst 14738 14739 13928 14916 14921
* 14731 1
+ 6135 14908
= 14923 14924
spec 14819 14721 14820
spec 14925 1 14926
subst 14733 14735 13928 14922 14927
= 7943 64
= 7941 1
* 7827 7827
* 10361 10361
= 14932 1
+ 14716 14719
+ 14725 14728
= 14935 1
+ 14715 14719
+ 288 14937
+ 14724 14728
+ 360 14939
= 14940 6046
+ 14724 1
+ 360 6046
= 14942 14943
+ 14815 1
+ 489 8
= 14945 14946
all 14947
spec 23 288 913
spec 14948 288 14949
spec 14944 14719 14950
refl 14938
law 14952
subst 14941 14937 14721 14951 14953
+ 14725 1
+ 360 14942
= 14955 14956
spec 14948 14715 14949
spec 14957 14719 14958
subst 14936 14938 14722 14954 14959
* 5 7827
* 7826 7827
+ 14961 14962
* 17 10361
* 10360 10361
+ 14964 14965
= 14966 1
+ 14716 14962
+ 14725 14965
= 14969 14955
= 14965 1
+ 14716 14716
+ 14725 14725
= 14973 1
+ 14715 14716
+ 288 14975
+ 14724 14725
+ 360 14977
= 14978 6046
spec 14944 14716 14950
refl 14976
law 14981
subst 14979 14975 14718 14980 14982
spec 14957 14716 14958
subst 14974 14976 14719 14983 14984
+ 14961 14961
+ 14964 14964
= 14987 1
+ 14716 14961
+ 14725 14964
= 14990 14955
= 14964 1
* 5 7826
+ 288 14993
* 17 10360
+ 360 14995
= 14996 6046
* 17 25
+ 360 70
= 14998 14999
* 117 8
+ 153 525
= 15001 15002
all 15003
spec 74 5 913
spec 15004 5 15005
spec 15000 5 15006
refl 14994
law 15008
subst 14997 14993 14715 15007 15009
spec 15000 7826 15006
subst 14992 14994 14716 15010 15011
refl 14989
law 15013
subst 14991 14961 14716 15012 15014
+ 1 14964
= 14987 15016
refl 14986
law 15018
subst 15017 14961 14716 15012 15019
subst 14988 14989 14972 15015 15020
spec 13877 7827 13883
subst 14971 14986 14972 15021 15022
subst 14971 14972 14719 14985 15023
refl 14968
law 15025
subst 14970 14962 14719 15024 15026
+ 1 14965
= 14966 15028
refl 14963
law 15030
subst 15029 14961 14716 15012 15031
subst 14967 14968 14934 15027 15032
spec 13897 7827 13898
subst 14933 14963 14934 15033 15034
subst 14933 14934 14722 14960 15035
* 7827 315
* 10361 7555
= 15038 13895
refl 15037
law 15040
subst 15039 315 7827 7880 15041
* 1 7555
= 7941 15043
refl 316
law 15045
subst 15044 315 7827 7880 15046
subst 14930 15037 14931 15042 15047
subst 14930 14931 14722 15036 15048
refl 317
law 15050
subst 14929 316 14722 15049 15051
subst 14714 14723 13928 14928 15052
refl 14711
law 15054
subst 14713 317 13928 15053 15055
* 1 7943
= 7944 15057
subst 15058 274 2018 2247 8041
subst 13920 14711 14394 15056 15059
subst 13920 14394 13946 14710 15060
subst 13920 13946 319 14393 15061
gen 15062
gen 15063
mp 322 13919 15064
intro 15065
= 7937 1
+ 6250 6250
+ 6250 15068
+ 6250 15069
+ 6250 15070
+ 6250 15071
+ 6250 15072
+ 6250 15073
+ 6250 15074
+ 6250 15075
+ 6250 15076
+ 6250 15077
+ 6250 15078
+ 6250 15079
+ 6250 15080
+ 6250 15081
+ 6250 15082
+ 6250 15083
+ 6250 15084
+ 6250 15085
+ 6250 15086
+ 6250 15087
+ 6250 15088
+ 6250 15089
+ 6250 15090
+ 6250 15091
+ 6250 15092
= 1 7951
= 7951 1
* 2024 15069
+ 6109 6109
+ 6109 15097
* 2024 15098
= 15099 1
+ 15069 15090
+ 6109 15098
+ 6109 15102
+ 6109 15103
+ 6109 15104
+ 6109 15105
+ 6109 15106
+ 6109 15107
+ 6109 15108
+ 6109 15109
+ 6109 15110
+ 6109 15111
+ 6109 15112
+ 6109 15113
+ 6109 15114
+ 6109 15115
+ 6109 15116
+ 6109 15117
+ 6109 15118
+ 6109 15119
+ 6109 15120
+ 6109 15121
+ 15098 15122
= 15123 1
+ 15068 15090
+ 6250 15125
+ 15097 15122
+ 6109 15127
= 15128 6261
+ 15097 1
+ 6109 6261
= 15130 15131
+ 6119 5
+ 15133 1
= 15134 6548
all 15135
spec 23 6250 913
spec 15136 6250 15137
spec 15132 15090 15138
refl 15126
law 15140
subst 15129 15125 15092 15139 15141
+ 15098 1
+ 6109 15130
= 15143 15144
spec 15136 15068 15137
spec 15145 15090 15146
subst 15124 15126 15093 15142 15147
* 51 15069
* 2023 15069
+ 15149 15150
* 51 15098
* 2023 15098
+ 15152 15153
= 15154 1
+ 15069 15150
+ 15098 15153
= 15157 15143
= 15153 1
+ 15069 15087
+ 15098 15119
= 15161 1
+ 15068 15087
+ 6250 15163
+ 15097 15119
+ 6109 15165
= 15166 6261
spec 15132 15087 15138
refl 15164
law 15169
subst 15167 15163 15089 15168 15170
spec 15145 15087 15146
subst 15162 15164 15090 15171 15172
* 2022 15069
+ 15149 15174
* 2022 15098
+ 15152 15176
= 15177 1
+ 15069 15174
+ 15098 15176
= 15180 15143
= 15176 1
+ 15069 15084
+ 15098 15116
= 15184 1
+ 15068 15084
+ 6250 15186
+ 15097 15116
+ 6109 15188
= 15189 6261
spec 15132 15084 15138
refl 15187
law 15192
subst 15190 15186 15086 15191 15193
spec 15145 15084 15146
subst 15185 15187 15087 15194 15195
* 2021 15069
+ 15149 15197
* 2021 15098
+ 15152 15199
= 15200 1
+ 15069 15197
+ 15098 15199
= 15203 15143
= 15199 1
+ 15069 15081
+ 15098 15113
= 15207 1
+ 15068 15081
+ 6250 15209
+ 15097 15113
+ 6109 15211
= 15212 6261
spec 15132 15081 15138
refl 15210
law 15215
subst 15213 15209 15083 15214 15216
spec 15145 15081 15146
subst 15208 15210 15084 15217 15218
* 2020 15069
+ 15149 15220
* 2020 15098
+ 15152 15222
= 15223 1
+ 15069 15220
+ 15098 15222
= 15226 15143
= 15222 1
+ 15069 15078
+ 15098 15110
= 15230 1
+ 15068 15078
+ 6250 15232
+ 15097 15110
+ 6109 15234
= 15235 6261
spec 15132 15078 15138
refl 15233
law 15238
subst 15236 15232 15080 15237 15239
spec 15145 15078 15146
subst 15231 15233 15081 15240 15241
* 2019 15069
+ 15149 15243
* 2019 15098
+ 15152 15245
= 15246 1
+ 15069 15243
+ 15098 15245
= 15249 15143
= 15245 1
+ 15069 15075
+ 15098 15107
= 15253 1
+ 15068 15075
+ 6250 15255
+ 15097 15107
+ 6109 15257
= 15258 6261
spec 15132 15075 15138
refl 15256
law 15261
subst 15259 15255 15077 15260 15262
spec 15145 15075 15146
subst 15254 15256 15078 15263 15264
* 2018 15069
+ 15149 15266
* 2018 15098
+ 15152 15268
= 15269 1
+ 15069 15266
+ 15098 15268
= 15272 15143
= 15268 1
+ 15069 15072
+ 15098 15104
= 15276 1
+ 15068 15072
+ 6250 15278
+ 15097 15104
+ 6109 15280
= 15281 6261
spec 15132 15072 15138
refl 15279
law 15284
subst 15282 15278 15074 15283 15285
spec 15145 15072 15146
subst 15277 15279 15075 15286 15287
* 846 15069
+ 15149 15289
* 846 15098
+ 15152 15291
= 15292 1
+ 15069 15289
+ 15098 15291
= 15295 15143
= 15291 1
+ 15069 15069
+ 15098 15098
= 15299 1
+ 15068 15069
+ 6250 15301
+ 15097 15098
+ 6109 15303
= 15304 6261
spec 15132 15069 15138
refl 15302
law 15307
subst 15305 15301 15071 15306 15308
spec 15145 15069 15146
subst 15300 15302 15072 15309 15310
+ 15149 15149
+ 15152 15152
= 15313 1
+ 15069 15149
+ 15098 15152
= 15316 15143
= 15152 1
* 51 6250
* 51 15068
+ 15319 15320
* 51 6109
* 51 15097
+ 15322 15323
= 15324 1
+ 6250 15320
+ 6109 15323
= 15327 6261
= 15323 1
+ 15319 15319
+ 15322 15322
= 15331 1
+ 6250 15319
+ 6109 15322
= 15334 6261
spec 56 6250 913
refl 15333
law 15337
subst 15335 15319 6250 15336 15338
+ 1 15322
= 15331 15340
refl 15330
law 15342
subst 15341 15319 6250 15336 15343
subst 15332 15333 15068 15339 15344
* 51 6261
+ 15322 55
= 15346 15347
spec 7604 6250 7605
spec 15348 6250 15349
subst 15329 15330 15068 15345 15350
refl 15326
law 15352
subst 15328 15320 15068 15351 15353
+ 1 15323
= 15324 15355
refl 15321
law 15357
subst 15356 15319 6250 15336 15358
subst 15325 15326 15069 15354 15359
spec 15348 15068 15349
subst 15318 15321 15069 15360 15361
refl 15315
law 15363
subst 15317 15149 15069 15362 15364
+ 1 15152
= 15313 15366
refl 15312
law 15368
subst 15367 15149 15069 15362 15369
subst 15314 15315 15298 15365 15370
spec 2605 15069 2611
subst 15297 15312 15298 15371 15372
subst 15297 15298 15072 15311 15373
refl 15294
law 15375
subst 15296 15289 15072 15374 15376
+ 1 15291
= 15292 15378
refl 15290
law 15380
subst 15379 15149 15069 15362 15381
subst 15293 15294 15275 15377 15382
spec 2625 15069 2626
subst 15274 15290 15275 15383 15384
subst 15274 15275 15075 15288 15385
refl 15271
law 15387
subst 15273 15266 15075 15386 15388
+ 1 15268
= 15269 15390
refl 15267
law 15392
subst 15391 15149 15069 15362 15393
subst 15270 15271 15252 15389 15394
spec 2640 15069 2641
subst 15251 15267 15252 15395 15396
subst 15251 15252 15078 15265 15397
refl 15248
law 15399
subst 15250 15243 15078 15398 15400
+ 1 15245
= 15246 15402
refl 15244
law 15404
subst 15403 15149 15069 15362 15405
subst 15247 15248 15229 15401 15406
spec 2655 15069 2656
subst 15228 15244 15229 15407 15408
subst 15228 15229 15081 15242 15409
refl 15225
law 15411
subst 15227 15220 15081 15410 15412
+ 1 15222
= 15223 15414
refl 15221
law 15416
subst 15415 15149 15069 15362 15417
subst 15224 15225 15206 15413 15418
spec 2670 15069 2671
subst 15205 15221 15206 15419 15420
subst 15205 15206 15084 15219 15421
refl 15202
law 15423
subst 15204 15197 15084 15422 15424
+ 1 15199
= 15200 15426
refl 15198
law 15428
subst 15427 15149 15069 15362 15429
subst 15201 15202 15183 15425 15430
spec 2685 15069 2686
subst 15182 15198 15183 15431 15432
subst 15182 15183 15087 15196 15433
refl 15179
law 15435
subst 15181 15174 15087 15434 15436
+ 1 15176
= 15177 15438
refl 15175
law 15440
subst 15439 15149 15069 15362 15441
subst 15178 15179 15160 15437 15442
spec 2700 15069 2701
subst 15159 15175 15160 15443 15444
subst 15159 15160 15090 15173 15445
refl 15156
law 15447
subst 15158 15150 15090 15446 15448
+ 1 15153
= 15154 15450
refl 15151
law 15452
subst 15451 15149 15069 15362 15453
subst 15155 15156 15101 15449 15454
spec 2715 15069 2716
subst 15100 15151 15101 15455 15456
subst 15100 15101 15093 15148 15457
* 2024 311
* 2024 347
= 15460 2713
= 347 1
* 2018 6250
* 2018 6109
= 15464 1
* 846 6250
+ 15319 15466
* 846 6109
+ 15322 15468
= 15469 1
+ 6250 15466
+ 6109 15468
= 15472 6261
= 15468 1
spec 2605 6250 2611
subst 15474 15330 15068 15345 15475
refl 15471
law 15477
subst 15473 15466 15068 15476 15478
+ 1 15468
= 15469 15480
refl 15467
law 15482
subst 15481 15319 6250 15336 15483
subst 15470 15471 15069 15479 15484
spec 2625 6250 2626
subst 15465 15467 15069 15485 15486
* 2018 297
* 2018 289
= 15489 2623
refl 15488
law 15491
subst 15490 297 6250 6277 15492
* 1 289
= 347 15494
refl 311
law 15496
subst 15495 274 2018 2247 15497
subst 15462 15488 15463 15493 15498
subst 15462 15463 15069 15487 15499
refl 15459
law 15501
subst 15461 311 15069 15500 15502
* 1 347
= 7951 15504
refl 312
law 15506
subst 15505 310 2024 2277 15507
subst 15095 15459 15096 15503 15508
subst 15095 15096 15093 15458 15509
subst 15094 312 15093 15510 15507
+ 293 293
+ 293 15512
+ 293 15513
+ 293 15514
+ 293 15515
+ 293 15516
+ 293 15517
+ 293 15518
+ 1 1
+ 1 15520
* 15519 15521
* 14722 7827
= 15523 1
* 293 15521
* 15518 15521
+ 15525 15526
* 288 7827
* 14721 7827
+ 15528 15529
= 15530 1
+ 15069 15526
+ 15098 15529
= 15533 15143
= 15529 1
* 15517 15521
+ 15525 15536
* 14720 7827
+ 15528 15538
= 15539 1
+ 15069 15536
+ 15098 15538
= 15542 15143
= 15538 1
* 15516 15521
+ 15525 15545
* 14719 7827
+ 15528 15547
= 15548 1
+ 15069 15545
+ 15098 15547
= 15551 15143
= 15547 1
* 15515 15521
+ 15525 15554
* 14718 7827
+ 15528 15556
= 15557 1
+ 15069 15554
+ 15098 15556
= 15560 15143
= 15556 1
* 15514 15521
+ 15525 15563
* 14717 7827
+ 15528 15565
= 15566 1
+ 15069 15563
+ 15098 15565
= 15569 15143
= 15565 1
* 15513 15521
+ 15525 15572
* 14716 7827
+ 15528 15574
= 15575 1
+ 15069 15572
+ 15098 15574
= 15578 15143
= 15574 1
* 15512 15521
+ 15525 15581
* 14715 7827
+ 15528 15583
= 15584 1
+ 15069 15581
+ 15098 15583
= 15587 15143
= 15583 1
+ 15525 15525
+ 15528 15528
= 15591 1
+ 15069 15525
+ 15098 15528
= 15594 15143
= 15528 1
* 293 15520
+ 297 15597
* 288 7826
+ 289 15599
= 15600 1
+ 6250 15597
+ 6109 15599
= 15603 6261
= 15599 1
+ 297 297
+ 289 289
= 15607 1
+ 6250 297
+ 6109 289
= 15610 6261
refl 15609
law 15612
subst 15611 297 6250 6277 15613
+ 1 289
= 15607 15615
refl 15606
law 15617
subst 15616 297 6250 6277 15618
subst 15608 15609 15068 15614 15619
* 288 8
+ 289 290
= 15621 15622
* 360 8
+ 7963 6135
= 15624 15625
all 15626
spec 74 293 913
spec 15627 1 15628
spec 15623 1 15629
subst 15605 15606 15068 15620 15630
refl 15602
law 15632
subst 15604 15597 15068 15631 15633
+ 1 15599
= 15600 15635
refl 15598
law 15637
subst 15636 297 6250 6277 15638
subst 15601 15602 15069 15634 15639
spec 15623 15520 15629
subst 15596 15598 15069 15640 15641
refl 15593
law 15643
subst 15595 15525 15069 15642 15644
+ 1 15528
= 15591 15646
refl 15590
law 15648
subst 15647 15525 15069 15642 15649
subst 15592 15593 15298 15645 15650
= 14788 14797
+ 360 5
* 15653 1
+ 6135 59
= 15654 15655
all 15656
spec 80 293 913
spec 15657 293 15658
spec 15652 15521 15659
subst 15589 15590 15298 15651 15660
subst 15589 15298 15072 15311 15661
refl 15586
law 15663
subst 15588 15581 15072 15662 15664
+ 1 15583
= 15584 15666
refl 15582
law 15668
subst 15667 15525 15069 15642 15669
subst 15585 15586 15275 15665 15670
= 14779 14789
spec 15657 15512 15658
spec 15672 15521 15673
subst 15580 15582 15275 15671 15674
subst 15580 15275 15075 15288 15675
refl 15577
law 15677
subst 15579 15572 15075 15676 15678
+ 1 15574
= 15575 15680
refl 15573
law 15682
subst 15681 15525 15069 15642 15683
subst 15576 15577 15252 15679 15684
= 14770 14780
spec 15657 15513 15658
spec 15686 15521 15687
subst 15571 15573 15252 15685 15688
subst 15571 15252 15078 15265 15689
refl 15568
law 15691
subst 15570 15563 15078 15690 15692
+ 1 15565
= 15566 15694
refl 15564
law 15696
subst 15695 15525 15069 15642 15697
subst 15567 15568 15229 15693 15698
= 14761 14771
spec 15657 15514 15658
spec 15700 15521 15701
subst 15562 15564 15229 15699 15702
subst 15562 15229 15081 15242 15703
refl 15559
law 15705
subst 15561 15554 15081 15704 15706
+ 1 15556
= 15557 15708
refl 15555
law 15710
subst 15709 15525 15069 15642 15711
subst 15558 15559 15206 15707 15712
= 14752 14762
spec 15657 15515 15658
spec 15714 15521 15715
subst 15553 15555 15206 15713 15716
subst 15553 15206 15084 15219 15717
refl 15550
law 15719
subst 15552 15545 15084 15718 15720
+ 1 15547
= 15548 15722
refl 15546
law 15724
subst 15723 15525 15069 15642 15725
subst 15549 15550 15183 15721 15726
= 14743 14753
spec 15657 15516 15658
spec 15728 15521 15729
subst 15544 15546 15183 15727 15730
subst 15544 15183 15087 15196 15731
refl 15541
law 15733
subst 15543 15536 15087 15732 15734
+ 1 15538
= 15539 15736
refl 15537
law 15738
subst 15737 15525 15069 15642 15739
subst 15540 15541 15160 15735 15740
= 14734 14744
spec 15657 15517 15658
spec 15742 15521 15743
subst 15535 15537 15160 15741 15744
subst 15535 15160 15090 15173 15745
refl 15532
law 15747
subst 15534 15526 15090 15746 15748
+ 1 15529
= 15530 15750
refl 15527
law 15752
subst 15751 15525 15069 15642 15753
subst 15531 15532 15101 15749 15754
= 14723 14735
spec 15657 15518 15658
spec 15756 15521 15757
subst 15524 15527 15101 15755 15758
subst 15524 15101 15093 15148 15759
* 15519 302
* 14722 315
= 15762 14723
= 315 1
= 7835 1
= 7839 1
+ 1 2603
= 7843 8
= 7838 1
= 7847 1
+ 1 55
= 7850 8
spec 56 1 913
refl 15771
law 15774
subst 15772 55 1 15773 15775
+ 1 7601
= 7847 15777
refl 2604
law 15779
subst 15778 55 1 15773 15780
subst 15770 15771 15520 15776 15781
spec 2605 1 2611
subst 15769 2604 15520 15782 15783
refl 15767
law 15785
subst 15768 2603 15520 15784 15786
+ 1 7838
= 7839 15788
refl 2624
law 15790
subst 15789 55 1 15773 15791
subst 15766 15767 15521 15787 15792
spec 2625 1 2626
subst 15765 2624 15521 15793 15794
= 315 64
refl 302
law 15797
subst 15796 274 2018 2247 15798
subst 15764 2623 15521 15795 15799
refl 15761
law 15801
subst 15763 302 15521 15800 15802
* 1 315
= 7937 15804
= 316 1
* 15521 15521
= 14931 1
+ 15513 15516
= 14934 1
+ 15512 15516
+ 293 15811
+ 288 1
= 14938 15813
+ 14715 1
+ 288 15813
= 15815 15816
+ 15653 1
+ 360 8
= 15818 15819
all 15820
spec 23 293 913
spec 15821 293 15822
spec 15817 15516 15823
refl 15812
law 15825
subst 15814 15811 15518 15824 15826
+ 14716 1
+ 288 15815
= 15828 15829
spec 15821 15512 15822
spec 15830 15516 15831
subst 15810 15812 15519 15827 15832
* 1 15521
* 15520 15521
+ 15834 15835
= 14963 1
+ 15513 15835
= 14968 15828
= 14962 1
+ 15513 15513
= 14972 1
+ 15512 15513
+ 293 15843
= 14976 15813
spec 15817 15513 15823
refl 15844
law 15847
subst 15845 15843 15515 15846 15848
spec 15830 15513 15831
subst 15842 15844 15516 15849 15850
+ 15834 15834
= 14986 1
+ 15513 15834
= 14989 15828
= 14961 1
* 1 15520
+ 293 15857
= 14994 15813
* 5 8
+ 288 59
= 15860 15861
spec 74 1 913
spec 73 1 15863
spec 15862 1 15864
refl 15858
law 15866
subst 15859 15857 15512 15865 15867
spec 15862 15520 15864
subst 15856 15858 15513 15868 15869
refl 15854
law 15871
subst 15855 15834 15513 15870 15872
+ 1 14961
= 14986 15874
refl 15852
law 15876
subst 15875 15834 15513 15870 15877
subst 15853 15854 15841 15873 15878
* 7826 1
+ 59 59
= 15880 15881
spec 80 1 913
spec 79 1 15883
spec 15882 15521 15884
subst 15840 15852 15841 15879 15885
subst 15840 15841 15516 15851 15886
refl 15838
law 15888
subst 15839 15835 15516 15887 15889
+ 1 14962
= 14963 15891
refl 15836
law 15893
subst 15892 15834 15513 15870 15894
subst 15837 15838 15809 15890 15895
* 7827 1
+ 59 15880
= 15897 15898
spec 79 15520 15883
spec 15899 15521 15900
subst 15808 15836 15809 15896 15901
subst 15808 15809 15519 15833 15902
* 15521 302
= 15037 15897
refl 15904
law 15906
subst 15905 302 15521 15800 15907
= 316 15804
refl 303
law 15910
subst 15909 302 15521 15800 15911
subst 15806 15904 15807 15908 15912
subst 15806 15807 15519 15903 15913
refl 304
law 15915
subst 15805 303 15519 15914 15916
subst 15067 15761 15522 15803 15917
subst 15067 15522 15093 15760 15918
subst 15067 15093 312 15511 15919
gen 15920
mp 314 15066 15921
intro 15922
* 18 18
* 15924 18
= 15925 1
+ 13901 6109
+ 13901 15927
+ 13901 15928
+ 13514 15929
+ 13514 15930
+ 13514 15931
+ 6250 15932
+ 361 7964
* 274 7972
+ 15934 15935
+ 15936 289
= 1 15937
= 15937 1
+ 15932 6250
+ 13950 6119
+ 13950 15941
+ 13950 15942
+ 13526 15943
+ 13526 15944
+ 13526 15945
+ 15946 6109
= 15947 1
+ 6250 15931
+ 13514 15949
+ 13526 6261
+ 6109 13538
= 15951 15952
+ 13744 1
+ 5 15954
= 13747 15955
all 15956
spec 34 13514 913
spec 15957 6250 15958
spec 15953 15931 15959
+ 15931 6250
+ 13514 15961
+ 15945 6109
+ 13526 15963
= 15964 13538
= 15963 1
+ 6250 15930
+ 13514 15967
spec 15953 15930 15959
+ 15930 6250
+ 13514 15970
+ 15944 6109
+ 13526 15972
= 15973 13538
= 15972 1
+ 6250 15929
+ 13514 15976
spec 15953 15929 15959
+ 15929 6250
+ 13514 15979
+ 15943 6109
+ 13526 15981
= 15982 13538
= 15981 1
+ 6250 15928
+ 13901 15985
+ 13950 6261
+ 6109 13983
= 15987 15988
+ 13988 1
+ 5 15990
= 13991 15991
all 15992
spec 34 13901 913
spec 15993 6250 15994
spec 15989 15928 15995
+ 15928 6250
+ 13901 15997
+ 15942 6109
+ 13950 15999
= 16000 13983
= 15999 1
+ 6250 15927
+ 13901 16003
spec 15989 15927 15995
+ 15927 6250
+ 13901 16006
+ 15941 6109
+ 13950 16008
= 16009 13983
= 16008 1
+ 6250 6109
+ 13901 16012
spec 15989 6109 15995
+ 6109 6250
+ 13901 16015
+ 6119 6109
+ 13950 16017
= 16018 13983
+ 1 6119
= 6121 16020
spec 15 6109 913
spec 16021 6250 16022
refl 16016
law 16024
subst 16019 16015 16012 16023 16025
+ 15941 1
+ 13950 6121
= 16027 16028
spec 13993 6109 13994
spec 16029 6250 16030
subst 16011 16016 16013 16026 16031
subst 16011 16013 16003 16014 16032
refl 16007
law 16034
subst 16010 16006 16003 16033 16035
+ 15942 1
+ 13950 16027
= 16037 16038
spec 13993 15927 13994
spec 16039 6250 16040
subst 16002 16007 16004 16036 16041
subst 16002 16004 15985 16005 16042
refl 15998
law 16044
subst 16001 15997 15985 16043 16045
+ 15943 1
+ 13950 16037
= 16047 16048
spec 13993 15928 13994
spec 16049 6250 16050
subst 15984 15998 15986 16046 16051
subst 15984 15986 15976 15996 16052
refl 15980
law 16054
subst 15983 15979 15976 16053 16055
+ 15944 1
+ 13526 16047
= 16057 16058
spec 13749 15929 13750
spec 16059 6250 16060
subst 15975 15980 15977 16056 16061
subst 15975 15977 15967 15978 16062
refl 15971
law 16064
subst 15974 15970 15967 16063 16065
+ 15945 1
+ 13526 16057
= 16067 16068
spec 13749 15930 13750
spec 16069 6250 16070
subst 15966 15971 15968 16066 16071
subst 15966 15968 15949 15969 16072
refl 15962
law 16074
subst 15965 15961 15949 16073 16075
+ 15946 1
+ 13526 16067
= 16077 16078
spec 13749 15931 13750
spec 16079 6250 16080
subst 15948 15962 15950 16076 16081
subst 15948 15950 15933 15960 16082
+ 15932 297
+ 15946 289
= 16085 16077
refl 16084
law 16087
subst 16086 297 6250 6277 16088
= 15937 15615
= 15936 1
+ 15929 13516
+ 15943 13727
= 16093 1
+ 13514 15928
+ 13514 16095
+ 13514 16096
+ 13901 16097
+ 13526 15942
+ 13526 16099
+ 13526 16100
+ 13950 16101
= 16102 1
+ 13901 16096
+ 13514 16104
+ 13950 16100
+ 13526 16106
= 16107 13538
= 16106 1
+ 13901 16095
+ 13514 16110
+ 13950 16099
+ 13526 16112
= 16113 13538
+ 13950 13538
+ 13526 13983
= 16115 16116
spec 15993 13514 15994
spec 16117 15928 16118
refl 16111
law 16120
subst 16114 16110 15930 16119 16121
spec 16117 16095 16118
subst 16109 16111 15931 16122 16123
refl 16105
law 16125
subst 16108 16104 15931 16124 16126
spec 16117 16096 16118
subst 16103 16105 15932 16127 16128
+ 15928 13516
+ 13901 16130
+ 15942 13727
+ 13950 16132
= 16133 13983
= 16132 1
+ 13514 15927
+ 13514 16136
+ 13514 16137
+ 13901 16138
+ 13526 15941
+ 13526 16140
+ 13526 16141
+ 13950 16142
= 16143 1
+ 13901 16137
+ 13514 16145
+ 13950 16141
+ 13526 16147
= 16148 13538
= 16147 1
+ 13901 16136
+ 13514 16151
+ 13950 16140
+ 13526 16153
= 16154 13538
spec 16117 15927 16118
refl 16152
law 16157
subst 16155 16151 16095 16156 16158
spec 16117 16136 16118
subst 16150 16152 16096 16159 16160
refl 16146
law 16162
subst 16149 16145 16096 16161 16163
spec 16117 16137 16118
subst 16144 16146 16097 16164 16165
+ 15927 13516
+ 13901 16167
+ 15941 13727
+ 13950 16169
= 16170 13983
= 16169 1
+ 13514 6109
+ 13514 16173
+ 13514 16174
+ 13901 16175
+ 13526 6119
+ 13526 16177
+ 13526 16178
+ 13950 16179
= 16180 1
+ 13901 16174
+ 13514 16182
+ 13950 16178
+ 13526 16184
= 16185 13538
= 16184 1
+ 13901 16173
+ 13514 16188
+ 13950 16177
+ 13526 16190
= 16191 13538
spec 16117 6109 16118
refl 16189
law 16194
subst 16192 16188 16136 16193 16195
spec 16117 16173 16118
subst 16187 16189 16137 16196 16197
refl 16183
law 16199
subst 16186 16182 16137 16198 16200
spec 16117 16174 16118
subst 16181 16183 16138 16201 16202
+ 6109 13516
+ 13901 16204
+ 6119 13727
+ 13950 16206
= 16207 13983
= 16206 1
+ 6109 13515
+ 13514 16210
+ 6119 13726
+ 13526 16212
= 16213 13538
= 16212 1
+ 6109 13514
+ 13514 16216
+ 6119 13526
+ 13526 16218
= 16219 13538
spec 16021 13514 16022
refl 16217
law 16222
subst 16220 16216 16173 16221 16223
+ 6119 13538
+ 13526 6121
= 16225 16226
+ 7711 8
+ 5 7713
= 16228 16229
all 16230
spec 34 6109 913
spec 16231 13514 16232
spec 16227 13514 16233
subst 16215 16217 16174 16224 16234
refl 16211
law 16236
subst 16214 16210 16174 16235 16237
spec 16227 13515 16233
subst 16209 16211 16175 16238 16239
refl 16205
law 16241
subst 16208 16204 16175 16240 16242
spec 16029 13516 16030
subst 16172 16205 16176 16243 16244
subst 16172 16176 16138 16203 16245
refl 16168
law 16247
subst 16171 16167 16138 16246 16248
spec 16039 13516 16040
subst 16135 16168 16139 16249 16250
subst 16135 16139 16097 16166 16251
refl 16131
law 16253
subst 16134 16130 16097 16252 16254
spec 16049 13516 16050
subst 16094 16131 16098 16255 16256
subst 16094 16098 15932 16129 16257
+ 15929 295
+ 15943 15935
= 16260 16047
= 15935 1
* 2018 294
* 2018 7972
= 16264 2623
refl 16263
law 16266
subst 16265 294 13514 13713 16267
= 15935 13717
refl 295
law 16270
subst 16269 274 2018 2247 16271
subst 16262 16263 13577 16268 16272
subst 16262 13577 13516 13623 16273
refl 16259
law 16275
subst 16261 295 13516 16274 16276
+ 1 15935
= 15936 16278
= 15934 1
+ 6109 13922
+ 6119 13952
= 16282 1
+ 6109 13921
+ 13901 16284
+ 6119 13951
+ 13950 16286
= 16287 13983
= 16286 1
+ 6109 13901
+ 13901 16290
+ 6119 13950
+ 13950 16292
= 16293 13983
spec 16021 13901 16022
refl 16291
law 16296
subst 16294 16290 15927 16295 16297
+ 6119 13983
= 16299 16028
spec 16231 13901 16232
spec 16300 13901 16301
subst 16289 16291 15928 16298 16302
refl 16285
law 16304
subst 16288 16284 15928 16303 16305
spec 16300 13921 16301
subst 16283 16285 15929 16306 16307
+ 6109 291
+ 6119 7964
= 16310 6121
refl 16309
law 16312
subst 16311 291 13922 14382 16313
+ 1 7964
= 15934 16315
refl 292
law 16317
subst 16316 289 6109 6139 16318
subst 16280 16309 16281 16314 16319
subst 16280 16281 15929 16308 16320
refl 296
law 16322
subst 16279 292 15929 16321 16323
subst 16091 16259 16092 16277 16324
subst 16091 16092 15932 16258 16325
refl 298
law 16327
subst 16090 296 15932 16326 16328
subst 15939 16084 15940 16089 16329
subst 15939 15940 15933 16083 16330
subst 15938 298 15933 16331 16328
+ 64 288
+ 64 16333
+ 293 16334
* 16335 13
+ 1053 360
+ 1053 16337
+ 288 16338
* 16339 3446
= 16340 1
+ 6250 13514
+ 16342 15931
+ 6109 13526
+ 16344 1
= 16345 15952
spec 15136 13514 15137
spec 16346 15931 16347
* 293 13
* 16334 13
+ 16349 16350
* 288 3446
* 16338 3446
+ 16352 16353
= 16354 1
+ 16342 16350
+ 16344 16353
= 16357 16345
= 16353 1
+ 13514 13901
+ 16360 16095
+ 13526 13950
+ 16362 16099
= 16363 1
+ 16362 1
= 16365 16116
spec 13749 13901 13750
spec 16366 16095 16367
subst 16364 16111 15931 16122 16368
* 64 13
* 16333 13
+ 16370 16371
* 1053 3446
* 16337 3446
+ 16373 16374
= 16375 1
+ 16360 16371
+ 16362 16374
= 16378 16365
= 16374 1
+ 16360 15927
spec 16366 15927 16367
* 288 13
+ 16370 16383
* 360 3446
+ 16373 16385
= 16386 1
+ 16360 16383
+ 16362 16385
= 16389 16365
= 16385 1
+ 290 289
+ 7963 361
= 16393 1
+ 13901 289
+ 13950 361
= 16396 13983
refl 16395
law 16398
subst 16397 289 6109 6139 16399
+ 1 361
= 16393 16401
refl 16392
law 16403
subst 16402 290 13901 14372 16404
subst 16394 16395 15927 16400 16405
* 489 8
* 489 5
+ 16408 7697
= 16407 16409
all 16410
spec 74 288 913
spec 16411 1 16412
spec 15626 5 16413
subst 16391 16392 15927 16406 16414
refl 16388
law 16416
subst 16390 16383 15927 16415 16417
+ 1 16385
= 16386 16419
= 16373 1
+ 13700 14352
* 1053 5
* 1053 17
+ 16423 16424
= 16425 1
+ 13514 14352
+ 13526 16424
= 16428 13538
refl 16427
law 16430
subst 16429 14352 13901 14353 16431
+ 1 16424
= 16425 16433
= 16423 1
subst 16435 13694 13514 13699 13701
refl 16422
law 16437
subst 16434 13700 13514 16436 16438
subst 16426 16427 16360 16432 16439
* 1053 8
+ 16423 5857
= 16441 16442
* 492 8
+ 5858 5895
= 16444 16445
all 16446
spec 74 64 913
spec 16447 1 16448
spec 16443 5 16449
subst 16421 16422 16360 16440 16450
refl 16384
law 16452
subst 16420 16370 16360 16451 16453
subst 16387 16388 16381 16418 16454
* 16337 1
+ 5857 6135
= 16456 16457
+ 492 5
* 16459 1
+ 5895 59
= 16460 16461
all 16462
spec 80 64 913
spec 16463 288 16464
spec 16458 13 16465
subst 16380 16384 16381 16455 16466
subst 16380 16381 16095 16382 16467
refl 16377
law 16469
subst 16379 16371 16095 16468 16470
+ 1 16374
= 16375 16472
refl 16372
law 16474
subst 16473 16370 16360 16451 16475
subst 16376 16377 16361 16471 16476
* 16338 1
+ 5857 16456
= 16478 16479
spec 16463 16333 16464
spec 16480 13 16481
subst 16359 16372 16361 16477 16482
subst 16359 16361 15931 16369 16483
refl 16356
law 16485
subst 16358 16350 15931 16484 16486
+ 1 16353
= 16354 16488
= 16352 1
* 293 5
+ 297 16491
* 288 17
+ 289 16493
= 16494 1
+ 6250 16491
+ 6109 16493
= 16497 6261
spec 6275 5 6276
refl 16496
law 16500
subst 16498 16491 13514 16499 16501
+ 1 16493
= 16494 16503
refl 16492
law 16505
subst 16504 297 6250 6277 16506
subst 16495 16496 16342 16502 16507
spec 15623 5 15629
subst 16490 16492 16342 16508 16509
refl 16351
law 16511
subst 16489 16349 16342 16510 16512
subst 16355 16356 16343 16487 16513
* 16339 1
+ 290 16478
= 16515 16516
spec 15657 16334 15658
spec 16517 13 16518
subst 16341 16351 16343 16514 16519
subst 16341 16343 15933 16348 16520
* 16335 8
* 16339 18
= 16523 16515
refl 16522
law 16525
subst 16524 8 13 5289 16526
* 1 18
= 15925 16528
= 15924 1
* 13 13
* 3446 3446
= 16532 1
+ 293 64
+ 16534 16333
+ 288 1053
+ 16536 1
+ 1053 1
+ 288 16538
= 16537 16539
spec 15821 64 15822
spec 16540 16333 16541
* 1 13
* 5 13
+ 16543 16544
* 5 3446
* 17 3446
+ 16546 16547
= 16548 1
+ 16534 16544
+ 16536 16547
= 16551 16537
= 16547 1
+ 59 288
+ 69 360
+ 1 360
= 16555 16556
refl 16554
law 16558
subst 16557 59 64 5875 16559
spec 15004 1 15005
spec 72 5 16561
subst 16553 16554 16333 16560 16562
refl 16550
law 16564
subst 16552 16544 16333 16563 16565
+ 1 16547
= 16548 16567
spec 15862 5 15864
refl 16545
law 16570
subst 16568 16543 16534 16569 16571
subst 16549 16550 16535 16566 16572
* 3446 1
+ 59 70
= 16574 16575
spec 79 5 15883
spec 16576 13 16577
subst 16533 16545 16535 16573 16578
subst 16533 16535 16335 16542 16579
* 13 8
* 3446 18
= 16582 16574
refl 16581
law 16584
subst 16583 8 13 5289 16585
= 15924 16528
refl 286
law 16588
subst 16587 8 13 5289 16589
subst 16530 16581 16531 16586 16590
subst 16530 16531 16335 16580 16591
refl 287
law 16593
subst 16529 286 16335 16592 16594
subst 15926 16522 16336 16527 16595
subst 15926 16336 15933 16521 16596
subst 15926 15933 298 16332 16597
gen 16598
gen 16599
mp 301 15923 16600
intro 16601
= 8 273
imp 16603 89
all 16604
imp 16605 89
spec 218 273 5639
spec 271 1 913
spec 270 273 16608
mp 278 16609 913
mp 16606 16607 16610
imp 1838 1836
imp 225 16612
spec 215 51 913
spec 16613 1 16614
mp 225 16615 5690
refl 51
law 16617
subst 279 51 1 913 16618
mp 279 913 16619
intro 16620
mp 1838 16616 16621
mp 1836 16611 16622
intro 16623
intro 16624
intro 16625
gen 16626
mp 285 16602 16627
intro 16628
+ 17 51
+ 16630 1
+ 5 51
= 16631 16632
imp 16633 89
all 16634
imp 16635 89
= 3574 18
imp 16637 89
all 16638
imp 16639 89
imp 16640 4508
all 16641
spec 171 5 913
spec 16642 1 16643
spec 169 51 16644
= 174 16632
imp 16646 89
all 16647
imp 16648 89
= 16631 173
imp 16650 89
all 16651
imp 16652 89
+ 117 51
+ 16654 1
= 16655 233
imp 16656 89
all 16657
imp 16658 89
= 16655 5
imp 16660 89
all 16661
imp 16662 89
imp 4314 16663
imp 16659 16664
+ 132 51
+ 16666 1
= 16667 17
imp 16668 89
all 16669
imp 16670 89
= 16667 5
imp 16672 89
all 16673
imp 16674 89
imp 113 16675
imp 16671 16676
all 16677
spec 130 16632 913
spec 16678 6 16679
spec 16665 2842 16680
= 16632 6
= 16630 1
imp 16683 16663
spec 115 16632 913
spec 16684 6 16685
= 1 173
= 173 1
spec 4334 51 5288
= 1 16630
s 4817
s 4708
= 16692 198
refl 16691
law 16694
subst 16693 4817 5 4820 16695
addS 5 0
law 16697
subst 16683 16691 6 16696 16698
refl 16632
law 16700
subst 16690 16632 6 16699 16701
subst 16688 16632 2058 16689 16702
refl 6
law 16704
subst 16687 6 2058 16703 16705
subst 16683 2058 6 16706 16689
mp 16682 16686 16707
mp 16653 16681 16708
= 7 16632
imp 16710 89
all 16711
imp 16712 89
= 4281 173
imp 16714 89
all 16715
imp 16716 89
imp 191 4314
imp 16717 16718
spec 4329 198 4330
spec 16719 2842 16720
mp 178 16721 913
= 198 2842
= 6 1
imp 16724 191
spec 115 198 913
spec 16725 2842 16726
= 1 16632
spec 15 1 913
spec 14 51 16729
refl 2842
law 16731
subst 16728 2842 221 16730 16732
= 16632 1
s 1868
= 16691 198
refl 16735
law 16737
subst 16736 1868 1 6848 16738
addS 1 0
law 16740
subst 16734 16735 198 16739 16741
subst 16728 2842 198 16742 16732
subst 16724 2842 221 16730 16743
subst 16724 221 2842 16733 16744
mp 16723 16727 16745
mp 16713 16722 16746
mp 16649 16709 16747
mp 16636 16645 16748
intro 16749
gen 16750
gen 16751
mp 272 16629 16752
intro 16753
spec 226 1 913
mp 225 16755 913
= 7 132
imp 16757 89
all 16758
imp 16759 89
= 5648 132
imp 16761 89
imp 16760 16762
imp 16763 89
imp 16764 89
all 16765
imp 16766 89
imp 16767 89
all 16768
imp 16769 89
= 256 402
imp 16771 89
imp 255 16772
imp 16773 89
imp 16774 89
all 16775
imp 16776 89
imp 16777 89
all 16778
imp 16779 89
subst 6223 5 198 913 6225
= 7 173
imp 16782 89
all 16783
imp 16784 89
* 173 1
+ 16786 5
= 16787 132
imp 16788 89
all 16789
imp 16790 89
imp 16791 89
imp 16785 16792
imp 16793 89
imp 16794 89
all 16795
spec 250 1 913
spec 249 17 16797
= 7 4317
imp 16799 89
all 16800
imp 16801 89
* 233 5
+ 16803 1
= 16804 402
imp 16805 89
imp 16802 16806
imp 16807 89
imp 16808 89
all 16809
imp 16810 89
imp 16811 89
all 16812
imp 16813 89
s 402
= 7 16815
imp 16816 89
all 16817
imp 16818 89
* 4317 5
+ 16820 1
= 16821 702
imp 16822 89
imp 16819 16823
imp 16824 89
imp 16825 89
all 16826
imp 16827 89
imp 16828 89
all 16829
imp 16830 89
spec 16829 1 913
= 174 233
imp 16833 89
all 16834
imp 16835 89
imp 16836 16789
imp 16837 89
spec 16809 5 913
mp 16836 913 913
mp 16788 16840 913
intro 16841
mp 16838 16839 16842
intro 16843
mp 16811 16832 16844
intro 16845
mp 16831 913 16846
intro 16847
gen 16848
mp 16790 913 16849
intro 16850
dne 16851
intro 16852
mp 16791 913 913
intro 16854
intro 16855
mp 16793 913 16856
intro 16857
dne 16858
mp 16791 16853 16859
intro 16860
mp 16785 913 913
intro 16862
intro 16863
mp 16793 913 16864
intro 16865
dne 16866
mp 16785 16861 16867
intro 16868
mp 16794 16869 913
mp 16814 913 16870
intro 16871
gen 16872
mp 16796 16798 16873
intro 16874
dne 16875
subst 16780 198 5 16781 16876
mp 16770 913 16877
intro 16878
gen 16879
mp 201 16756 16880
intro 16881
dne 16882
intro 16883
gen 16884
gen 16885
mp 269 16754 16886
intro 16887
= 239 173
imp 16889 89
all 16890
imp 16891 89
imp 16892 89
imp 237 16893
imp 16894 89
imp 16895 89
all 16896
imp 16897 89
imp 249 16898
all 16899
= 16787 0
imp 16901 89
all 16902
imp 16903 89
imp 16904 89
imp 16785 16905
imp 16906 89
imp 16907 89
all 16908
imp 16909 89
ind 249
+ 58 0
= 16912 0
imp 16913 89
all 16914
imp 16915 89
imp 16916 89
imp 231 16917
imp 16918 89
spec 16908 0 913
spec 231 1 913
mp 231 913 16921
* 198 0
+ 16923 0
= 16924 0
spec 16914 0 913
* 6 0
+ 16927 0
= 16928 1
mul0 198
law 16930
add0 16923
law 16932
subst 16929 16923 0 16931 16933
mp 16925 16926 16934
intro 16935
mp 16916 16922 16936
intro 16937
mp 16919 16920 16938
intro 16939
mp 16910 16911 16940
* 4317 1
+ 16942 5
= 16943 233
imp 16944 89
all 16945
imp 16946 89
imp 16947 89
imp 16802 16948
imp 16949 89
imp 16950 89
all 16951
imp 16952 89
mp 243 913 913
intro 16954
intro 16955
mp 245 913 16956
intro 16957
dne 16958
* 16815 1
+ 16960 5
= 16961 4317
imp 16962 89
all 16963
imp 16964 89
imp 16965 89
imp 16819 16966
imp 16967 89
imp 16968 89
all 16969
imp 16970 89
= 6 233
imp 16972 89
s 173
+ 16974 1
= 16975 4317
imp 16976 89
all 16977
imp 16978 89
+ 16942 173
= 16980 233
imp 16981 89
all 16982
imp 16983 89
imp 16984 89
imp 16979 16985
imp 16986 89
spec 16969 6 913
= 174 4317
imp 16989 89
all 16990
imp 16991 89
imp 16688 89
s 233
+ 16994 1
= 16995 5
imp 16996 89
all 16997
imp 16998 89
imp 16993 16999
imp 4314 17000
spec 215 6 913
spec 17001 233 17002
mp 16992 17003 913
mp 16973 17004 913
mp 16979 913 17005
+ 238 6
= 17007 173
spec 16982 1 913
+ 16820 173
= 17010 1
s 239
+ 16820 17
s 17013
= 17014 198
refl 17012
law 17016
subst 17015 239 17 913 17017
addS 238 5
law 17019
subst 17011 17012 173 17018 17020
mp 17008 17009 17021
intro 17022
mp 16984 17006 17023
intro 17024
mp 16987 16988 17025
intro 17026
mp 16971 913 17027
intro 17028
= 221 4317
imp 17030 89
all 17031
imp 17032 89
+ 16942 0
= 17034 233
imp 17035 89
all 17036
imp 17037 89
imp 17038 89
imp 17033 17039
imp 17040 89
spec 16969 0 913
spec 231 117 913
mp 17033 913 17043
* 233 198
+ 17045 0
= 17046 173
spec 17036 198 913
* 4317 6
+ 17049 0
= 17050 1
+ 238 233
+ 16820 4317
= 17053 1
+ 64 1
+ 64 173
= 17055 17056
= 1 4317
subst 16687 6 233 913 16705
refl 233
law 17060
subst 17058 233 6 17059 17061
+ 58 6
refl 17063
law 17064
subst 17057 6 233 17062 17065
subst 17054 17007 173 17021 17066
mulS 233 1
law 17068
add0 17045
law 17070
subst 17051 17045 17052 17069 17071
subst 17051 17052 173 17067 17072
mp 17047 17048 17073
intro 17074
mp 17038 17044 17075
intro 17076
mp 17041 17042 17077
intro 17078
mp 16971 913 17079
intro 17080
mp 16973 17029 17081
intro 17082
dne 17083
mp 16971 913 17084
intro 17085
gen 17086
mp 242 16959 17087
intro 17088
dne 17089
intro 17090
mp 237 913 913
intro 17092
intro 17093
mp 245 913 17094
intro 17095
dne 17096
mp 237 17091 17097
mp 16953 913 17098
intro 17099
gen 17100
mp 248 913 17101
intro 17102
dne 17103
intro 17104
gen 17105
mp 16900 16941 17106
gen 17107
mp 251 16888 17108
intro 17109
imp 102 231
spec 180 0 913
spec 17111 1 17112
mp 102 17113 5642
gen 17114
mp 232 17110 17115
intro 17116
spec 203 1 913
spec 2454 1 2455
mp 225 17119 913
mp 2452 17120 4712
intro 17121
mp 197 17118 17122
intro 17123
gen 17124
mp 227 17117 17125
intro 17126
spec 4329 1 4330
spec 4395 5 17128
imp 4276 89
imp 17130 4314
imp 126 17131
spec 215 5 913
spec 17132 1 17133
mp 113 17134 913
mp 192 17135 913
mp 191 17129 17136
mp 209 17137 913
mp 4419 4420 17138
intro 17139
dne 17140
intro 17141
intro 17142
gen 17143
gen 17144
mp 220 17127 17145
intro 17146
mp 197 17118 913
= 4318 117
imp 17149 89
all 17150
imp 17151 89
spec 17150 1 913
+ 4317 5
= 17154 1
= 1 138
refl 140
law 17157
subst 17156 140 17 913 17158
subst 5312 17 140 17159 5314
= 17154 133
+ 51 3355
+ 117 198
+ 132 6
= 1 17164
= 17164 1
+ 117 221
+ 132 2058
= 17168 1
+ 51 118
+ 51 3235
= 17171 221
refl 17170
law 17173
subst 17172 118 3355 3410 17174
+ 132 221
+ 51 133
= 17176 17177
spec 3259 51 3260
spec 17178 1 17179
subst 17169 17170 17162 17175 17180
= 17164 133
refl 17163
law 17183
subst 17182 198 221 16744 17184
subst 17166 17167 17162 17181 17185
subst 17165 17163 17162 17186 17184
+ 1598 1
+ 51 132
+ 17189 5
= 17190 1
+ 17189 1
= 17192 17177
spec 2062 117 2063
spec 17193 1 17194
subst 17191 17170 17162 17175 17195
= 17154 13
= 4317 1
spec 3408 51 3409
= 1 16666
= 16666 1
s 4709
s 4852
= 17203 198
add0 117
law 17205
refl 17202
law 17207
subst 17204 4709 117 17206 17208
addS 117 0
law 17210
subst 17201 17202 233 17209 17211
refl 16654
law 17213
subst 17200 16654 233 17212 17214
subst 17198 16654 1598 17199 17215
refl 4281
law 17217
subst 17197 233 1598 17216 17218
subst 17155 17188 17162 17196 17219
subst 17155 17162 17163 17187 17220
subst 17161 198 5 16781 17221
subst 17155 140 17 17160 17222
mp 4390 17153 17223
intro 17224
mp 17152 913 17225
intro 17226
gen 17227
mp 201 17148 17228
intro 17229
dne 17230
mp 4393 913 17231
intro 17232
= 117 118
subst 17234 0 1 4712 4720
subst 4702 25 5 913 17235
mp 37 913 17236
intro 17237
dne 17238
mp 4393 913 17239
intro 17240
mp 197 17233 17241
intro 17242
dne 17243
mp 4393 913 17244
intro 17245
gen 17246
mp 112 913 17247
intro 17248
dne 17249
intro 17250
intro 17251
gen 17252
gen 17253
mp 216 17147 17254
intro 17255
imp 191 89
= 8 173
imp 17258 89
all 17259
imp 17260 89
imp 17257 17261
all 17262
imp 211 17263
all 17264
imp 102 89
imp 17266 582
all 17267
ind 211
mp 102 913 5642
intro 17270
dne 17271
intro 17272
gen 17273
mp 17268 17269 17274
= 25 233
imp 17276 89
all 17277
imp 17278 89
= 8 4317
imp 17280 89
all 17281
imp 17282 89
spec 180 1 913
spec 179 17 17284
imp 4310 89
= 8 132
imp 17287 89
all 17288
imp 17289 89
imp 17286 17290
spec 17291 1 913
= 4318 6
imp 17293 89
all 17294
imp 17295 89
imp 4310 17296
spec 180 17 913
spec 17297 1 17298
mp 126 17299 913
subst 4326 198 5 16781 17300
mp 4393 913 17301
intro 17302
mp 4454 17292 17303
mp 4275 17285 17304
subst 17283 198 5 16781 17305
mp 17279 913 17306
intro 17307
gen 17308
mp 201 17148 17309
intro 17310
dne 17311
mp 17261 913 17312
intro 17313
= 8 233
imp 17315 89
all 17316
imp 17317 89
spec 102 6 913
subst 17318 0 1 4712 17319
mp 17261 913 17320
intro 17321
mp 197 17314 17322
intro 17323
dne 17324
intro 17325
gen 17326
intro 17327
gen 17328
mp 17265 17275 17329
mp 212 17256 17330
intro 17331
= 198 0
imp 17333 89
= 6 198
imp 17335 89
all 17336
imp 17337 89
imp 17334 17338
imp 203 17339
all 17340
= 0 0
imp 17342 89
= 0 198
imp 17344 89
all 17345
imp 17346 89
imp 17343 17347
ind 203
mp 17342 913 5686
intro 17350
dne 17351
intro 17352
mp 17348 17349 17353
= 198 198
spec 17336 1 913
refl 198
law 17357
mp 17355 17356 17358
intro 17359
intro 17360
intro 17361
gen 17362
mp 17341 17354 17363
mp 204 17332 17364
intro 17365
mp 191 17129 913
spec 115 1 913
spec 114 5 17368
subst 6223 5 1 913 6225
mp 4471 17369 17370
mp 209 17367 17371
mp 4419 4420 17372
intro 17373
intro 17374
gen 17375
gen 17376
mp 195 17366 17377
intro 17378
nz 1
law 17380
+ 5 198
= 17382 4817
+ 1 6
= 17384 1868
= 6 0
imp 17385 17386
+ 1 173
= 17388 13
= 173 5
imp 17389 17390
all 17391
spec 46 198 913
spec 17392 0 17393
spec 17387 5 17394
+ 17 6
= 17396 1
+ 173 5
= 17398 1
subst 17399 5 4817 4823 913
+ 51 13
= 1 17398
+ 6651 5
= 17403 1
+ 51 18
= 17405 221
refl 2060
law 17407
subst 17406 8 13 5289 17408
+ 6651 1
+ 51 25
= 17410 17411
spec 2062 5 2063
spec 17412 1 17413
subst 17404 2060 17401 17409 17414
= 17398 13
refl 7
law 17417
subst 17416 6 2058 16703 17418
subst 17399 2059 17401 17415 17419
subst 17402 7 17401 17420 17418
+ 5 221
+ 17 2058
= 17423 1
+ 17 221
= 17425 17411
spec 9859 51 9860
spec 17426 1 17427
subst 17424 2060 17401 17409 17428
= 17396 25
refl 17382
law 17431
subst 17430 198 221 16744 17432
subst 17397 17422 17401 17429 17433
subst 17397 17401 7 17421 17434
subst 17397 7 4817 17400 17435
mp 17383 17395 17436
mp 17333 17381 17437
mp 89 913 17438
intro 17439
gen 17440
mp 184 913 17441
intro 17442
dne 17443
intro 17444
gen 17445
mp 187 17379 17446
intro 17447
spec 16715 1 913
+ 233 5
= 17450 198
subst 6223 5 25 4688 6225
= 17450 1
+ 51 42
s 25
s 140
= 1 17456
= 17456 1
+ 42 51
+ 672 51
= 17460 1
+ 1 6651
= 17422 2060
spec 34 1 913
spec 33 51 17464
spec 17463 17 17465
+ 1 16630
+ 5 16654
= 17468 8
spec 3542 51 3543
refl 17467
law 17471
subst 17469 16630 6651 17470 17472
= 4421 9857
spec 23 1 913
spec 22 17 17475
spec 17474 51 17476
subst 17461 17467 17462 17473 17477
subst 17461 17462 17454 17466 17478
s 42
= 1 17460
+ 42 0
s 17482
+ 672 0
s 17484
= 17485 198
add0 42
law 17487
refl 17483
law 17489
subst 17486 17482 42 17488 17490
addS 42 0
law 17492
subst 17461 17483 17480 17491 17493
refl 17459
law 17495
subst 17481 17459 17480 17494 17496
= 17456 198
refl 17455
law 17499
subst 17498 25 42 4336 17500
subst 17458 17480 17459 17497 17501
subst 17458 17459 17454 17479 17502
subst 17457 17455 17454 17503 17500
+ 1598 5
= 17505 1
+ 51 140
= 17507 221
refl 17411
law 17509
subst 17508 25 42 4336 17510
= 17188 17170
spec 2062 17 2063
spec 17512 1 17513
subst 17506 17411 17454 17511 17514
= 17450 13
= 233 1
= 1 16654
= 16654 1
= 17202 198
refl 16692
law 17521
subst 17520 4708 17 4719 17522
addS 17 0
law 17524
subst 17519 16692 173 17523 17525
refl 16630
law 17527
subst 17518 16630 173 17526 17528
subst 17517 16630 6651 17470 17529
refl 174
law 17531
subst 17516 173 6651 17530 17532
subst 17453 17410 17454 17515 17533
subst 17453 17454 17455 17504 17534
subst 17451 25 5 17452 17535
mp 175 17449 17536
intro 17537
mp 16717 913 17538
intro 17539
gen 17540
mp 112 913 17541
intro 17542
dne 17543
intro 17544
gen 17545
gen 17546
mp 181 17448 17547
intro 17548
spec 135 1 913
+ 118 5
= 17551 18
= 3574 118
= 3235 117
imp 17553 17554
= 4586 8
= 765 5
imp 17556 17557
all 17558
spec 40 118 913
spec 17559 17 17560
spec 17555 5 17561
+ 3235 17
= 17563 1
+ 1 672
+ 138 5
= 1 17566
= 17566 1
+ 615 5
= 17569 1
+ 5 3355
spec 32 117 9861
+ 17 3235
= 17573 25
refl 9857
law 17575
subst 17574 118 3355 3410 17576
= 4430 3471
spec 3589 117 3590
spec 17578 1 17579
subst 17570 9857 17571 17577 17580
subst 17570 17571 17565 17572 17581
= 17566 13
refl 164
law 17584
subst 17583 140 672 7325 17585
subst 17568 4421 17565 17582 17586
subst 17567 164 17565 17587 17585
+ 3355 5
+ 3357 17
= 17590 1
+ 1 140
+ 5 138
= 17593 8
refl 17592
law 17595
subst 17594 140 672 7325 17596
+ 3357 1
= 17598 3253
spec 22 117 17475
spec 17599 5 17600
subst 17591 17592 17565 17597 17601
= 17563 42
refl 17551
law 17604
subst 17603 118 3355 3410 17605
subst 17564 17589 17565 17602 17606
subst 17564 17565 164 17588 17607
subst 17564 164 18 913 17608
mp 17552 17562 17609
mp 119 17550 17610
intro 17611
mp 137 913 17612
intro 17613
gen 17614
mp 167 913 17615
intro 17616
dne 17617
intro 17618
gen 17619
gen 17620
gen 17621
mp 172 17549 17622
intro 17623
* 402 117
+ 17625 1
= 17626 151
imp 17627 89
all 17628
imp 17629 89
* 702 132
+ 17631 1
= 17632 17625
imp 17633 89
all 17634
imp 17635 89
+ 5861 438
+ 17625 17637
= 17638 151
spec 17634 17637 913
+ 1429 64
+ 17631 17641
= 17642 4913
= 1 402
= 1 3437
refl 1520
law 17646
subst 17645 1520 132 913 17647
refl 132
law 17649
subst 17644 132 1520 17648 17650
* 3437 5
+ 1429 17652
+ 17631 17653
* 3437 1
= 17654 17655
= 1 3235
refl 118
law 17658
subst 17657 118 17 913 17659
subst 5312 17 118 17660 5314
= 17654 1
* 117 402
+ 5861 17663
+ 4986 17664
+ 64 17665
* 1520 118
* 3437 3235
= 1 17668
= 17668 1
* 3596 3355
* 3598 3357
= 17672 1
+ 64 5861
+ 4986 17663
+ 17674 17675
+ 1053 1429
* 132 702
+ 4992 17678
+ 17677 17679
= 17680 1
+ 5861 17675
+ 64 17682
+ 1429 17679
+ 1053 17684
= 17685 16538
+ 1429 4997
+ 1429 1
+ 4992 17688
= 17687 17689
+ 17663 8
+ 17663 1
+ 5 17692
= 17691 17693
all 17694
spec 34 5861 913
spec 17695 4986 17696
spec 17690 17663 17697
refl 17683
law 17699
subst 17686 17682 17665 17698 17700
+ 17677 1
+ 1053 17688
= 17702 17703
+ 16459 1
+ 492 8
= 17705 17706
all 17707
spec 23 64 913
spec 17708 5861 17709
spec 17704 17675 17710
subst 17681 17683 17666 17701 17711
* 5 3355
* 402 3355
+ 17713 17714
* 17 3357
* 702 3357
+ 17716 17717
= 17718 1
+ 17674 17714
+ 17677 17717
= 17721 17702
= 17717 1
+ 405 17625
+ 703 17631
= 17725 1
+ 4986 17625
+ 4992 17631
= 17728 4997
spec 5019 117 5020
refl 17727
law 17731
subst 17729 17625 17663 17730 17732
+ 1 17631
= 17725 17734
refl 17724
law 17736
subst 17735 405 4986 5021 17737
subst 17726 17727 17675 17733 17738
* 702 8
+ 703 705
= 17740 17741
spec 5591 1 5592
spec 17742 117 17743
subst 17723 17724 17675 17739 17744
refl 17720
law 17746
subst 17722 17714 17675 17745 17747
+ 1 17717
= 17718 17749
= 17716 1
+ 59 5861
+ 69 1429
+ 1 1429
= 17753 17754
refl 17752
law 17756
subst 17755 59 64 5875 17757
spec 72 117 16561
subst 17751 17752 17674 17758 17759
refl 17715
law 17761
subst 17750 17713 17674 17760 17762
subst 17719 17720 17676 17748 17763
* 3598 1
+ 70 705
= 17765 17766
spec 13881 402 13882
spec 17767 3355 17768
subst 17673 17715 17676 17764 17769
subst 17673 17676 17666 17712 17770
* 3596 118
* 3598 3235
= 17773 17765
refl 17772
law 17775
subst 17774 118 3355 3410 17776
* 1 3235
= 17668 17778
refl 17667
law 17780
subst 17779 1520 3596 3640 17781
subst 17670 17772 17671 17777 17782
subst 17670 17671 17666 17771 17783
subst 17669 17667 17666 17784 17781
+ 4986 5861
+ 64 17786
+ 17663 17787
+ 4992 1429
+ 1053 17789
+ 17678 17790
= 17791 1
+ 17663 17786
+ 64 17793
+ 17678 17789
+ 1053 17795
= 17796 16538
= 17795 1
+ 17663 5861
+ 4986 17799
+ 17678 1429
+ 4992 17801
= 17802 4997
+ 17678 1
+ 1 17678
= 17804 17805
spec 15 17663 913
spec 17806 5861 17807
refl 17800
law 17809
subst 17803 17799 17664 17808 17810
+ 17678 4997
+ 4992 17804
= 17812 17813
* 402 754
+ 17815 8
+ 17815 1
+ 5 17817
= 17816 17818
all 17819
spec 34 17663 913
spec 17820 4986 17821
spec 17814 5861 17822
subst 17798 17800 17665 17811 17823
refl 17794
law 17825
subst 17797 17793 17665 17824 17826
+ 17678 16538
+ 1053 17804
= 17828 17829
spec 17820 64 17821
spec 17830 17786 17831
subst 17792 17794 17666 17827 17832
* 1520 1
+ 5861 17834
+ 17663 17835
+ 17678 17653
= 17837 17804
= 17653 1
+ 64 4986
+ 5861 17840
+ 1053 4992
+ 1429 17842
= 17843 1
+ 5861 4986
+ 64 17845
+ 1429 4992
+ 1053 17847
= 17848 16538
= 17688 17754
spec 15 5861 913
spec 17850 4986 17851
refl 17846
law 17853
subst 17849 17845 17786 17852 17854
+ 1429 16538
= 17856 17703
spec 17695 64 17696
spec 17857 4986 17858
subst 17844 17846 17787 17855 17859
= 17653 17688
= 17652 1
* 3596 1
* 3598 5
= 17864 1
+ 59 405
+ 69 703
= 17867 1
+ 64 405
+ 1053 703
= 17870 16538
refl 17869
law 17872
subst 17871 405 4986 5021 17873
= 17867 5560
refl 17866
law 17876
subst 17875 59 64 5875 17877
subst 17868 17869 17840 17874 17878
spec 17767 1 17768
subst 17865 17866 17840 17879 17880
= 17652 64
refl 17834
law 17883
subst 17882 1520 3596 3640 17884
subst 17862 17863 17840 17881 17885
refl 17835
law 17887
subst 17861 17834 17840 17886 17888
subst 17839 17841 17787 17860 17889
refl 17836
law 17891
subst 17838 17835 17787 17890 17892
+ 1 17653
= 17654 17894
+ 17625 17835
refl 17896
law 17897
subst 17895 17625 17663 17730 17898
subst 17662 17836 17788 17893 17899
subst 17662 17788 17666 17833 17900
subst 17662 17666 17667 17785 17901
subst 17656 118 17 17661 17902
subst 17643 1520 132 17651 17903
mp 17639 17640 17904
intro 17905
mp 17636 913 17906
intro 17907
gen 17908
mp 121 913 17909
intro 17910
dne 17911
mp 17630 913 17912
intro 17913
gen 17914
mp 136 913 17915
intro 17916
dne 17917
intro 17918
intro 17919
gen 17920
gen 17921
gen 17922
gen 17923
mp 163 17624 17924
intro 17925
+ 723 1
= 17927 138
imp 17928 89
all 17929
imp 17930 89
+ 4011 1
= 17932 723
imp 17933 89
all 17934
imp 17935 89
+ 723 8
= 17937 138
spec 17934 8 913
+ 4011 18
= 17940 3355
= 17940 4598
= 17940 1
+ 5 4951
+ 1 17944
+ 1520 118
+ 3437 3235
= 1 17947
= 17947 1
+ 3596 3355
+ 3598 3357
= 17951 1
+ 1 4951
+ 5 17953
spec 32 4951 9861
+ 402 3355
+ 5 17956
+ 702 3357
+ 17 17958
= 17959 25
= 17958 1
+ 1 723
+ 5 4011
= 17963 8
spec 3638 117 3639
refl 17962
law 17966
subst 17964 723 4951 17965 17967
spec 3274 117 3281
subst 17961 17962 17953 17968 17969
refl 17957
law 17971
subst 17960 17956 17953 17970 17972
+ 3598 1
= 17974 3503
spec 3589 402 3590
spec 17975 3355 17976
subst 17952 17957 17954 17973 17977
subst 17952 17954 17945 17955 17978
+ 3596 118
+ 3598 3235
= 17981 17974
refl 17980
law 17983
subst 17982 118 3355 3410 17984
= 17947 3414
refl 17946
law 17987
subst 17986 1520 3596 3640 17988
subst 17949 17980 17950 17985 17989
subst 17949 17950 17945 17979 17990
subst 17948 17946 17945 17991 17988
+ 4951 13
+ 4961 3446
= 17994 1
+ 1 3596
+ 117 17996
+ 5 3598
+ 132 17998
= 17999 1
+ 117 3596
+ 1 18001
+ 132 3598
+ 5 18003
= 18004 8
spec 3472 402 3473
refl 18002
law 18007
subst 18005 18001 17944 18006 18008
spec 3254 3596 3261
subst 18000 18002 17945 18009 18010
+ 402 13
+ 117 18012
+ 702 3446
+ 132 18014
= 18015 133
= 18014 1
+ 1 1520
+ 5 3437
= 18019 8
refl 18018
law 18021
subst 18020 1520 3596 3640 18022
spec 3274 5 3281
subst 18017 18018 17996 18023 18024
refl 18013
law 18026
subst 18016 18012 17996 18025 18027
+ 4961 1
= 18029 3328
spec 3314 402 3315
spec 18030 13 18031
subst 17995 18013 17997 18028 18032
subst 17995 17997 17945 18011 18033
+ 4951 8
+ 4961 18
= 18036 18029
refl 18035
law 18038
subst 18037 8 13 5289 18039
+ 1 18
= 17940 18041
refl 17937
law 18043
subst 18042 723 4951 17965 18044
subst 17943 18035 17993 18040 18045
subst 17943 17993 17945 18034 18046
subst 17943 17945 17946 17992 18047
subst 17942 118 17 17661 18048
subst 17941 1520 132 17651 18049
mp 17938 17939 18050
intro 18051
mp 17936 913 18052
intro 18053
gen 18054
mp 121 913 18055
intro 18056
dne 18057
mp 17931 913 18058
intro 18059
gen 18060
mp 136 913 18061
intro 18062
dne 18063
intro 18064
intro 18065
gen 18066
gen 18067
gen 18068
gen 18069
mp 150 17926 18070
intro 18071
= 3252 17
spec 5770 8 913
+ 402 18
= 18075 1
= 18075 13
= 1 132
= 1 765
refl 3235
law 18080
subst 18079 3235 117 913 18081
refl 117
law 18083
subst 18078 117 3235 18082 18084
+ 1 3357
+ 765 5
= 1 18087
= 18087 1
+ 4189 5
= 18090 1
+ 5 3343
spec 32 132 9861
+ 17 1520
= 18094 25
spec 5058 1 5059
refl 3253
law 18097
subst 18095 133 3343 18096 18098
+ 17 3256
= 4442 18100
spec 3589 132 3590
spec 18101 1 18102
subst 18091 3253 18092 18099 18103
subst 18091 18092 18086 18093 18104
= 18087 13
spec 5058 5 5059
refl 3574
law 18108
subst 18106 3235 3357 18107 18109
subst 18089 17598 18086 18105 18110
subst 18088 3574 18086 18111 18109
+ 132 13
+ 402 3446
= 18114 1
+ 5 765
= 18116 8
refl 3414
law 18118
subst 18117 3235 3357 18107 18119
spec 7005 1 7006
spec 3258 5 18121
subst 18115 3414 18086 18120 18122
= 18075 3256
refl 3252
law 18125
subst 18124 8 13 5289 18126
subst 18076 18113 18086 18123 18127
subst 18076 18086 3574 18112 18128
subst 18077 3235 117 18085 18129
subst 18076 118 17 17661 18130
mp 18073 18074 18131
intro 18132
mp 5772 913 18133
intro 18134
gen 18135
mp 121 913 18136
intro 18137
dne 18138
mp 4508 913 18139
intro 18140
gen 18141
mp 121 913 18142
intro 18143
dne 18144
intro 18145
intro 18146
gen 18147
gen 18148
gen 18149
mp 131 18072 18150
intro 18151
= 4817 1
spec 111 0 913
= 4708 1
subst 18155 5 1 913 4820
mp 18153 18154 18156
intro 18157
intro 18158
gen 18159
gen 18160
mp 116 18152 18161
intro 18162
= 2842 198
spec 105 51 913
= 1 6
subst 18166 198 221 16744 17358
subst 16734 221 198 18167 16730
mp 18164 18165 18168
intro 18169
gen 18170
mp 108 18163 18171
intro 18172
spec 100 1 913
mp 3 18174 6680
intro 18175
gen 18176
mp 103 18173 18177
intro 18178
= 1868 1
spec 95 0 913
mp 18180 18181 6848
intro 18182
gen 18183
mp 98 18179 18184
intro 18185
= 2028 0
spec 90 0 913
mp 18187 18188 6310
intro 18189
gen 18190
mp 93 18186 18191
intro 18192
* 69 198
* 5 198
* 17 18195
= 18194 18196
imp 84 18197
all 18198
* 59 0
* 5 2028
= 18200 18201
ind 84
* 69 0
= 18204 1
= 4900 70
= 1 6006
refl 2028
law 18208
subst 18207 2028 0 6310 18209
refl 6006
law 18211
subst 18206 0 2028 18210 18212
= 1 4900
subst 18214 6006 0 6071 18212
subst 2452 6006 18201 18213 18215
mul0 59
law 18217
subst 18205 0 18201 18216 18218
mp 18202 18203 18219
* 493 6
= 18221 1
+ 82 69
+ 538 493
= 18224 1
+ 83 69
* 117 69
+ 18227 493
= 18228 1
+ 59 5
* 17 18230
+ 69 17
* 117 18232
= 18233 525
* 17 6
= 1 18235
mulS 5 1
law 18237
refl 18195
law 18239
subst 18236 18195 18230 18238 18240
refl 18231
law 18242
subst 18234 18230 18195 18241 18243
= 1 18233
* 117 256
+ 18227 525
= 18246 18247
* 132 8
+ 436 438
= 18249 18250
all 18251
spec 74 17 913
spec 18252 59 18253
spec 18248 5 18254
subst 18245 18231 18226 18255 18243
subst 18229 18231 18196 18244 18256
+ 1 493
= 18224 18258
refl 18223
law 18260
subst 18259 82 83 913 18261
subst 18225 18226 18196 18257 18262
mulS 69 1
law 18264
subst 18222 18223 18196 18263 18265
intro 18266
gen 18267
mp 18199 18220 18268
gen 18269
gen 18270
mp 87 18193 18271
intro 18272
* 335 5
= 18274 1
* 5 335
= 18276 1
+ 4906 64
+ 5861 1053
= 18279 1
+ 70 64
+ 153 1053
= 18282 5648
spec 66 1 913
spec 65 5 18284
refl 18281
law 18286
subst 18283 64 59 18285 18287
+ 1 1053
= 18279 18289
spec 65 17 18284
refl 18278
law 18292
subst 18290 4906 70 18291 18293
subst 18280 18281 77 18288 18294
* 5 118
+ 5861 59
= 18296 18297
spec 73 17 15863
spec 18298 5 18299
subst 18277 18278 77 18295 18300
* 335 1
* 1 335
= 18302 18303
spec 66 18 913
spec 18304 1 18305
subst 18275 16528 77 18301 18306
gen 18307
gen 18308
gen 18309
mp 81 18273 18310
intro 18311
* 17 17382
* 17 198
+ 69 18314
= 18313 18315
imp 72 18316
all 18317
* 5 1868
+ 59 6006
= 18319 18320
ind 72
* 17 4817
= 18323 1
= 69 1
+ 59 0
+ 69 0
= 18327 256
refl 18326
law 18329
subst 18328 0 6006 18215 18330
= 1 18327
add0 59
law 18333
subst 18332 18326 59 18334 18330
subst 18325 18326 18320 18331 18335
= 18323 70
refl 18319
law 18338
subst 18337 1868 1 6848 18339
subst 18324 59 18320 18336 18340
mp 18321 18322 18341
* 117 17396
= 18343 1
* 17 9
s 18
* 117 18346
= 18347 1
+ 68 17
* 117 18
+ 18350 117
= 18351 1
+ 71 17
+ 493 153
+ 18354 117
= 18355 1
+ 70 17
+ 69 18357
+ 153 117
+ 493 18359
+ 493 1
= 18360 18361
* 117 6
= 1 18363
mulS 17 1
law 18365
refl 18314
law 18367
subst 18364 18314 18357 18366 18368
refl 18358
law 18370
subst 18362 18357 18314 18369 18371
+ 18354 1
+ 493 5648
= 18373 18374
+ 1035 5
+ 18376 1
+ 1035 8
= 18377 18378
all 18379
spec 23 69 913
spec 18380 70 18381
spec 18375 17 18382
subst 18356 18358 18315 18372 18383
= 18351 3355
refl 18349
law 18386
subst 18385 68 71 913 18387
subst 18352 18353 18315 18384 18388
mulS 17 8
law 18390
subst 18348 18349 18315 18389 18391
= 18343 525
addS 5 1
law 18394
refl 18313
law 18396
subst 18393 17382 9 18395 18397
subst 18344 18345 18315 18392 18398
intro 18399
gen 18400
mp 18318 18342 18401
gen 18402
gen 18403
mp 75 18312 18404
intro 18405
* 198 5
= 18195 18407
imp 65 18408
all 18409
= 2028 48
ind 65
= 6006 1
= 1 6005
refl 48
law 18415
subst 18414 48 0 6303 18416
subst 18413 0 48 18417 6310
mp 18411 18412 18418
= 18235 1
= 18232 1
+ 64 5
* 6 17
= 1 18423
spec 62 1 913
spec 61 5 18425
refl 18407
law 18427
subst 18424 18407 18422 18426 18428
= 18232 42
refl 18230
law 18431
subst 18430 59 64 913 18432
subst 18421 18422 18407 18429 18433
subst 18420 18230 18407 18434 18238
intro 18435
gen 18436
mp 18410 18419 18437
gen 18438
mp 67 18406 18439
intro 18440
* 6 198
+ 18195 198
= 18442 18443
imp 61 18444
all 18445
+ 2028 0
= 16923 18447
ind 61
= 16927 1
+ 6006 0
= 1 18451
add0 2028
law 18453
refl 18447
law 18455
subst 18452 18447 2028 18454 18456
subst 2452 2028 18447 18457 18210
subst 18450 0 18447 18458 16931
mp 18448 18449 18459
* 173 6
= 18461 1
* 173 5
+ 18463 173
= 18464 1
+ 60 6
+ 69 5
+ 18467 173
= 18468 1
+ 60 5
s 18470
+ 18467 17
s 18472
= 18473 1
+ 18230 1
s 18475
+ 18232 5
s 18477
= 18478 1
+ 18230 198
+ 18232 6
= 18481 17384
refl 18480
law 18483
subst 18482 18230 18195 18241 18484
= 1 18481
addS 18230 1
law 18487
subst 18486 18480 18476 18488 18484
subst 18479 18480 18443 18485 18489
= 18473 198
+ 18467 1
+ 256 5
= 18492 18493
+ 493 5
+ 18495 1
+ 18361 5
= 18496 18497
all 18498
spec 29 59 913
spec 18499 1 18500
spec 18494 5 18501
refl 18471
law 18503
subst 18491 18470 18475 18502 18504
subst 18474 18476 18443 18490 18505
addS 60 5
law 18507
subst 18469 18471 18443 18506 18508
= 18464 17388
subst 18510 58 60 913 17065
subst 18465 18466 18443 18509 18511
mulS 6 1
law 18513
subst 18462 17063 18443 18512 18514
intro 18515
gen 18516
mp 18446 18460 18517
gen 18518
mp 63 18441 18519
intro 18520
* 51 198
= 18522 198
imp 56 18523
all 18524
* 51 0
= 18526 0
ind 56
mul0 51
law 18529
mp 18527 18528 18530
* 51 6
= 18532 1
+ 55 51
+ 7601 51
= 18535 1
+ 55 0
s 18537
+ 7601 0
s 18539
= 18540 1
s 55
s 7601
= 18543 198
refl 18542
law 18545
subst 18544 55 1 913 18546
= 18540 198
add0 55
law 18549
refl 18538
law 18551
subst 18548 18537 55 18550 18552
subst 18541 18542 198 18547 18553
addS 55 0
law 18555
subst 18536 18538 198 18554 18556
mulS 51 1
law 18558
subst 18533 18534 198 18557 18559
intro 18560
gen 18561
mp 18525 18531 18562
mp 57 18521 18563
intro 18564
= 5740 1
+ 2028 1
+ 6006 5
= 18568 1
= 18568 13
refl 18567
law 18571
subst 18570 2028 0 6310 18572
subst 18569 2 1 6680 18573
mulS 1 0
law 18575
subst 18566 18567 1 18574 18576
gen 18577
mp 54 18565 18578
intro 18579
* 0 198
= 18581 0
imp 49 18582
all 18583
= 5989 0
ind 49
mp 18585 18586 6049
* 0 6
= 18588 1
+ 48 0
+ 6005 0
= 18591 1
add0 48
law 18593
subst 18592 48 0 913 18594
mulS 0 1
law 18596
subst 18589 18590 0 18595 18597
intro 18598
gen 18599
mp 18584 18587 18600
mp 50 18580 18601
intro 18602
= 118 25
= 117 17
imp 18604 18605
= 133 8
= 132 5
imp 18607 18608
all 18609
spec 40 17 913
spec 18610 5 18611
spec 18606 1 18612
= 672 1
spec 14 5 16729
subst 18614 13 8 18615 913
subst 4695 42 8 18616 4336
mp 36 18613 18617
intro 18618
gen 18619
gen 18620
gen 18621
mp 47 18603 18622
intro 18623
+ 17 198
= 18625 17382
imp 18626 37
imp 38 18627
all 18628
= 4817 1868
imp 18630 109
ind 38
subst 18155 1868 1 6848 913
subst 4276 4817 1 18633 4823
intro 18634
mp 18631 18632 18635
= 17455 9
inj 25 8
law 18638
+ 117 6
= 18640 1
subst 18641 17382 9 18395 913
= 1 18640
addS 17 1
law 18644
refl 18625
law 18646
subst 18643 18625 17455 18645 18647
subst 17458 18625 9 18642 18648
mp 18637 18639 18649
mp 36 913 18650
intro 18651
intro 18652
gen 18653
mp 18629 18636 18654
gen 18655
gen 18656
mp 41 18624 18657
intro 18658
+ 117 18
= 18660 1
= 336 1
+ 3446 1
= 655 3604
spec 3589 17 3590
spec 18664 1 18665
= 336 13
refl 19
law 18668
subst 18667 18 3446 3544 18669
subst 18662 18663 31 18666 18670
= 1 336
+ 335 1
= 18673 3603
spec 3576 5 3577
spec 18674 1 18675
subst 18672 19 20 18676 18669
subst 18661 19 31 18671 18677
gen 18678
gen 18679
gen 18680
mp 35 18659 18681
intro 18682
+ 17 13
+ 140 17
= 1 18685
spec 3576 1 3577
spec 3588 5 18687
refl 26
law 18689
subst 18686 26 18684 18688 18690
= 18660 118
refl 20
law 18693
subst 18692 8 13 5289 18694
subst 18661 18684 26 18691 18695
subst 18662 20 26 18696 18676
gen 18697
gen 18698
gen 18699
mp 30 18683 18700
intro 18701
+ 18 198
+ 17 17382
= 18703 18704
imp 21 18705
all 18706
+ 8 0
+ 5 1868
= 18708 18709
ind 21
+ 18 0
= 18712 1
= 18 25
= 1 4817
refl 1868
law 18716
subst 18715 1868 1 6848 18717
subst 18714 1 1868 18718 4825
add0 8
law 18720
subst 18713 8 18709 18719 18721
mp 18710 18711 18722
+ 335 6
= 18724 1
s 19
s 336
= 18727 1
s 20
s 18660
= 18730 1
+ 17 9
+ 117 18346
= 18733 118
= 1 17396
subst 18735 17382 9 18395 17432
refl 18732
law 18737
subst 18734 9 17382 18736 18738
= 1 18733
addS 17 8
law 18741
subst 18740 18732 18729 18742 18738
subst 18731 18732 18704 18739 18743
= 18727 198
refl 18726
law 18746
subst 18745 19 20 913 18747
subst 18728 18729 18704 18744 18748
addS 18 1
law 18750
subst 18725 18726 18704 18749 18751
intro 18752
gen 18753
mp 18707 18723 18754
gen 18755
gen 18756
mp 24 18702 18757
intro 18758
+ 198 5
= 17382 18760
imp 14 18761
all 18762
= 1868 2
ind 14
= 1 5329
refl 2
law 18767
subst 18766 2 1 6680 18768
subst 18153 1 2 18769 6848
mp 18764 18765 18770
= 18346 1
s 13
+ 6 17
= 1 18774
spec 11 1 913
spec 10 5 18776
refl 18760
law 18778
subst 18775 18760 18773 18777 18779
= 18346 198
refl 9
law 18782
subst 18781 8 13 913 18783
subst 18772 18773 18760 18780 18784
subst 17397 9 18760 18785 18395
intro 18786
gen 18787
mp 18763 18771 18788
gen 18789
mp 16 18759 18790
intro 18791
+ 6 198
s 17382
= 18793 18794
imp 10 18795
all 18796
+ 198 0
= 18798 16735
ind 10
+ 6 0
= 18801 1
subst 17335 1 1868 18718 17358
add0 198
law 18804
subst 18802 198 16735 18803 18805
mp 18799 18800 18806
+ 173 6
= 18808 1
s 7
s 17398
= 18811 1
s 9
s 18346
= 18814 198
refl 18813
law 18816
subst 18815 9 17382 18736 18817
= 18811 198
refl 18810
law 18820
subst 18819 7 9 913 18821
subst 18812 18813 18794 18818 18822
addS 6 1
law 18824
subst 18809 18810 18794 18823 18825
intro 18826
gen 18827
mp 18797 18807 18828
gen 18829
mp 12 18792 18830
intro 18831
+ 0 198
= 18833 198
imp 3 18834
all 18835
= 6031 0
ind 3
mp 18837 18838 6033
+ 0 6
= 18840 1
s 2
s 5329
= 18843 198
refl 18842
law 18845
subst 18844 2 1 913 18846
addS 0 1
law 18848
subst 18841 18842 198 18847 18849
intro 18850
gen 18851
mp 18836 18839 18852
mp 4 18832 18853"
run_cmd FLT3Case1PA.PeanisMeta.Checked.install ``target ``certificate `FLT3Case1Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FLT3Case1PA.Peanis.Derives .pa [] target :=
  (FLT3Case1PA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FLT3Case1PA.Peanis.Env) : FLT3Case1PA.Peanis.Holds ρ target :=
  FLT3Case1PA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FLT3Case1PA.Peanis.Derives .pa [] .bot := FLT3Case1PA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, ((((∀ n1 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n1) = n0) → False)) → False) → False) → ((((∀ n1 : Nat, (((∀ n2 : Nat, (((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False) → False) → ((∀ n1 : Nat, (((∀ n2 : Nat, (((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))) → False)) → False) → False)) → False)))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → ((((∀ n2 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n2) = (n0 + n1)) → False)) → False) → False) → ((((∀ n2 : Nat, (((∀ n3 : Nat, (((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False) → False) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))) → False)) → False) → False)) → False)))))) → ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (((n0 + n1) * (n2 + n3)) * (n4 + n5))) → False)) → False) → False) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))) → False)) → False) → False)) → False) :=
  FLT3Case1PA.Peanis.export_negative verified FLT3Case1PA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (((∃ n1 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n1) = n0)) → False) → (((∃ n1 : Nat, (∃ n2 : Nat, ((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ 0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2))))) → False) → (∃ n1 : Nat, (∃ n2 : Nat, ((((n0 * n0) * n0) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n1)) = ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0)))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (((n0 * n1) = 0) → (((∃ n2 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n2) = (n0 + n1))) → False) → (((∃ n2 : Nat, (∃ n3 : Nat, ((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + (Nat.succ 0)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3))))) → False) → (∃ n2 : Nat, (∃ n3 : Nat, ((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n2)) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) + ((Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ (Nat.succ 0))))))))) * n3)))))))))) ∧ (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (((n0 + n1) * (n2 + n3)) * (n4 + n5)))) → False) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))))) :=
  FLT3Case1PA.Peanis.export_correct verified FLT3Case1PA.Peanis.emptyEnv em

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
end FLT3Case1Replay
