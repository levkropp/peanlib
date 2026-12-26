-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact FLT3Case2Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace FLT3Case2PA.Peanis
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

end FLT3Case2PA.Peanis



namespace FLT3Case2PA.Peanis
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

end FLT3Case2PA.Peanis



namespace FLT3Case2PA.Peanis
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

end FLT3Case2PA.Peanis



namespace FLT3Case2PA.Peanis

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

end FLT3Case2PA.Peanis



namespace FLT3Case2PA.Peanis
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

end FLT3Case2PA.Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace FLT3Case2PA.Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``FLT3Case2PA.Peanis.Term.var
  | "z" => some ``FLT3Case2PA.Peanis.Term.zero
  | "s" => some ``FLT3Case2PA.Peanis.Term.succ
  | "+" => some ``FLT3Case2PA.Peanis.Term.add
  | "*" => some ``FLT3Case2PA.Peanis.Term.mul
  | "bot" => some ``FLT3Case2PA.Peanis.Form.bot
  | "=" => some ``FLT3Case2PA.Peanis.Form.eq
  | "in" => some ``FLT3Case2PA.Peanis.Form.mem
  | "imp" => some ``FLT3Case2PA.Peanis.Form.imp
  | "all" => some ``FLT3Case2PA.Peanis.Form.allN
  | "allS" => some ``FLT3Case2PA.Peanis.Form.allS
  | "refl" => some ``FLT3Case2PA.Peanis.Law.refl
  | "inj" => some ``FLT3Case2PA.Peanis.Law.injective
  | "nz" => some ``FLT3Case2PA.Peanis.Law.nonzero
  | "add0" => some ``FLT3Case2PA.Peanis.Law.addZero
  | "addS" => some ``FLT3Case2PA.Peanis.Law.addSucc
  | "mul0" => some ``FLT3Case2PA.Peanis.Law.mulZero
  | "mulS" => some ``FLT3Case2PA.Peanis.Law.mulSucc
  | "?" => some ``FLT3Case2PA.Peanis.Proof.hole
  | "hyp" => some ``FLT3Case2PA.Peanis.Proof.hyp
  | "law" => some ``FLT3Case2PA.Peanis.Proof.law
  | "intro" => some ``FLT3Case2PA.Peanis.Proof.intro
  | "mp" => some ``FLT3Case2PA.Peanis.Proof.app
  | "dne" => some ``FLT3Case2PA.Peanis.Proof.dne
  | "gen" => some ``FLT3Case2PA.Peanis.Proof.genN
  | "genS" => some ``FLT3Case2PA.Peanis.Proof.genS
  | "spec" => some ``FLT3Case2PA.Peanis.Proof.specN
  | "specS" => some ``FLT3Case2PA.Peanis.Proof.specS
  | "subst" => some ``FLT3Case2PA.Peanis.Proof.subst
  | "ind" => some ``FLT3Case2PA.Peanis.Proof.ind
  | "comp" => some ``FLT3Case2PA.Peanis.Proof.comp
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

elab "flt3_case2_pa_table% " table:str : term => readTable constructorName table.getString

end FLT3Case2PA.Peanis.Export



namespace FLT3Case2PA.PeanisMeta.Direct
open FLT3Case2PA.Peanis Lean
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
  | term (t : FLT3Case2PA.Peanis.Term)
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

def termM : FLT3Case2PA.Peanis.Term → M Expr
  | .var n => do aM ``FLT3Case2PA.Peanis.Term.var #[← natM n]
  | .zero => cM ``FLT3Case2PA.Peanis.Term.zero
  | .succ x => do aM ``FLT3Case2PA.Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``FLT3Case2PA.Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``FLT3Case2PA.Peanis.Term.mul #[← termM x,← termM y]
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

end FLT3Case2PA.PeanisMeta.Direct

open FLT3Case2PA.Peanis Lean
namespace FLT3Case2PA.PeanisMeta.Checked
open FLT3Case2PA.PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (FLT3Case2PA.Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : FLT3Case2PA.Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : FLT3Case2PA.Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end FLT3Case2PA.PeanisMeta.Checked

namespace FLT3Case2PA.PeanisMeta.Checked
open FLT3Case2PA.Peanis Lean Direct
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
end FLT3Case2PA.PeanisMeta.Checked



namespace FLT3Case2Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : FLT3Case2PA.Peanis.Form :=
  flt3_case2_pa_table% "v n5
v n4
* 0 1
z
= 2 3
v n3
v n2
* 5 6
= 7 3
v n1
v n0
* 9 10
= 11 3
+ 0 1
= 13 3
bot
imp 14 15
v n7
v n6
+ 17 18
= 11 19
imp 20 15
all 21
imp 22 15
= 11 13
imp 24 15
all 25
imp 26 15
+ 5 6
= 11 28
imp 29 15
all 30
imp 31 15
s 3
= 10 33
imp 32 34
imp 27 35
imp 23 36
all 37
s 33
s 39
* 40 10
+ 18 0
= 41 42
imp 43 15
all 44
imp 45 15
+ 9 10
= 47 3
imp 48 15
imp 46 15
+ 1 5
= 41 51
imp 52 15
all 53
imp 54 15
imp 55 15
+ 6 9
= 41 57
imp 58 15
all 59
imp 60 15
imp 27 34
imp 23 62
all 63
* 0 0
* 1 1
+ 65 66
* 67 0
* 1 0
+ 69 2
* 70 1
+ 68 71
* 5 5
* 6 6
+ 73 74
* 75 5
* 6 5
+ 77 7
* 78 6
+ 76 79
+ 72 80
* 10 9
+ 82 11
* 83 9
* 9 9
* 10 10
+ 85 86
* 87 10
+ 84 88
+ 81 89
* 70 0
* 67 1
+ 91 92
* 78 5
* 75 6
+ 94 95
+ 93 96
* 87 9
* 83 10
+ 98 99
+ 97 100
= 90 101
imp 102 15
imp 64 103
imp 61 104
imp 56 105
imp 50 106
imp 49 107
imp 12 108
imp 8 109
imp 4 110
all 111
all 112
all 113
all 114
all 115
all 116
+ 81 100
+ 97 89
= 118 119
imp 120 55
imp 117 121
imp 46 122
imp 38 123
imp 16 124
imp 12 125
imp 8 126
imp 4 127
all 128
all 129
all 130
all 131
all 132
all 133
imp 120 15
imp 117 135
imp 46 136
imp 38 137
imp 16 138
imp 12 139
imp 8 140
imp 4 141
all 142
all 143
all 144
all 145
all 146
all 147
= 11 5
imp 149 15
all 150
imp 151 15
= 11 6
imp 153 15
all 154
imp 155 15
imp 156 34
imp 152 157
all 158
* 0 5
* 1 6
+ 160 161
* 0 9
* 1 10
+ 163 164
+ 165 33
= 162 166
imp 167 15
all 168
imp 169 15
imp 170 15
all 171
imp 172 15
imp 173 15
all 174
imp 175 15
imp 176 15
all 177
imp 178 15
imp 159 179
all 180
all 181
= 6 3
imp 183 15
= 9 3
imp 185 15
= 10 3
imp 187 15
* 74 6
* 85 9
+ 189 190
* 86 10
= 191 192
imp 193 15
imp 188 194
imp 186 195
imp 184 196
all 197
all 198
all 199
imp 117 200
imp 201 15
imp 182 202
imp 203 15
imp 204 15
imp 148 205
imp 206 15
imp 207 15
imp 134 208
imp 209 15"
noncomputable def certificate : FLT3Case2PA.Peanis.Proof :=
  flt3_case2_pa_table% "z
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
= 8 6
imp 114 89
all 115
imp 116 89
all 117
= 5 1
= 25 5
imp 120 89
all 121
imp 122 89
imp 119 123
all 124
all 125
v n3
+ 127 1
= 128 17
imp 129 89
all 130
imp 131 89
= 128 5
imp 133 89
all 134
imp 135 89
imp 123 136
imp 132 137
all 138
all 139
all 140
v n4
+ 142 1
= 143 127
imp 144 89
all 145
imp 146 89
+ 142 17
+ 148 1
+ 127 5
= 149 150
imp 151 89
all 152
imp 153 89
imp 123 154
imp 147 155
all 156
all 157
all 158
all 159
* 142 17
+ 161 1
* 127 5
= 162 163
imp 164 89
all 165
imp 166 89
imp 123 167
imp 147 168
all 169
all 170
all 171
all 172
+ 150 1
= 174 18
imp 175 89
all 176
imp 177 89
imp 178 132
all 179
all 180
all 181
s 17
+ 183 1
= 184 6
imp 185 89
all 186
imp 187 89
imp 123 188
all 189
all 190
= 7 5
imp 192 89
all 193
imp 194 89
imp 195 89
all 196
= 184 5
imp 198 89
all 199
imp 200 89
imp 119 89
imp 201 202
all 203
all 204
= 1 0
imp 206 89
s 1
= 5 208
imp 209 89
all 210
imp 211 89
imp 207 212
all 213
imp 123 89
= 8 17
imp 216 89
all 217
imp 218 89
imp 215 219
all 220
all 221
imp 202 201
imp 123 223
all 224
all 225
imp 219 119
imp 123 227
all 228
all 229
= 8 0
imp 231 206
all 232
all 233
* 17 208
* 5 208
= 235 236
imp 237 37
imp 132 238
all 239
all 240
all 241
all 238
all 243
all 244
imp 231 89
all 246
imp 247 89
imp 248 206
all 249
= 59 17
imp 251 89
all 252
imp 253 89
imp 254 254
imp 102 255
all 256
imp 257 89
imp 92 258
imp 259 89
imp 260 89
imp 102 261
imp 262 89
all 263
+ 51 1
= 265 5
imp 266 89
all 267
imp 268 89
imp 269 212
all 270
= 265 6
imp 272 89
all 273
imp 274 89
all 275
s 127
= 7 277
imp 278 89
all 279
imp 280 89
* 277 1
+ 282 5
= 283 17
imp 284 89
all 285
imp 286 89
imp 287 89
imp 281 288
imp 289 89
imp 290 89
all 291
imp 292 89
all 293
all 294
= 7 127
imp 296 89
all 297
imp 298 89
+ 69 1
= 300 127
imp 301 89
imp 299 302
imp 303 89
imp 304 89
all 305
imp 306 89
imp 307 89
all 308
imp 309 89
imp 269 310
all 311
all 312
= 17 0
= 1 127
imp 314 315
= 265 127
imp 317 89
all 318
imp 319 89
* 127 1
+ 321 5
= 322 142
imp 323 89
all 324
imp 325 89
imp 326 89
imp 299 327
imp 328 89
imp 320 329
imp 330 89
imp 316 331
imp 332 89
imp 304 333
all 334
all 335
all 336
all 337
= 5 0
= 1 17
imp 339 340
= 265 17
imp 342 89
all 343
imp 344 89
= 7 17
imp 346 89
all 347
imp 348 89
+ 70 5
= 350 127
imp 351 89
all 352
imp 353 89
imp 354 89
imp 349 355
imp 356 89
imp 345 357
imp 358 89
imp 341 359
imp 360 89
imp 361 89
all 362
imp 363 89
all 364
all 365
imp 188 123
all 367
all 368
= 59 127
imp 370 89
all 371
imp 372 89
= 59 142
imp 374 89
all 375
imp 376 89
imp 373 254
imp 377 378
all 379
imp 380 89
imp 254 381
imp 382 89
imp 383 89
imp 373 384
imp 385 89
imp 377 254
imp 373 387
all 388
imp 389 89
imp 373 390
imp 391 89
imp 392 89
imp 254 393
imp 394 89
imp 386 395
all 396
all 397
all 398
= 321 17
imp 400 89
all 401
imp 402 89
= 321 18
imp 404 89
all 405
imp 406 89
= 321 5
imp 408 89
all 409
imp 410 89
imp 407 411
imp 403 412
all 413
all 414
all 415
imp 407 403
imp 411 417
all 418
all 419
all 420
+ 17 163
+ 0 321
= 422 423
imp 424 89
all 425
imp 426 89
imp 427 89
all 428
imp 429 89
= 70 5
imp 431 89
all 432
imp 433 89
imp 430 434
all 435
all 436
v n5
* 438 5
+ 142 439
* 438 1
+ 127 441
= 440 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
+ 127 439
+ 17 441
= 450 451
imp 452 89
all 453
imp 454 89
imp 455 89
all 456
imp 457 89
= 440 451
imp 459 89
all 460
imp 461 89
imp 462 89
all 463
imp 464 89
imp 458 465
imp 449 466
all 467
all 468
all 469
all 470
* 142 5
+ 127 472
* 142 1
+ 17 474
= 473 475
imp 476 89
all 477
imp 478 89
imp 479 89
all 480
imp 481 89
+ 17 472
+ 127 474
= 483 484
imp 485 89
all 486
imp 487 89
imp 488 89
all 489
imp 490 89
imp 482 491
all 492
all 493
all 494
= 474 127
imp 496 89
all 497
imp 498 89
imp 482 458
imp 499 500
all 501
all 502
all 503
all 504
imp 434 430
all 506
all 507
= 59 438
imp 509 89
all 510
imp 511 89
imp 512 254
imp 377 513
all 514
imp 515 89
imp 377 516
imp 517 89
imp 518 89
imp 373 519
imp 520 89
imp 373 513
all 522
imp 523 89
imp 377 524
imp 525 89
imp 526 89
imp 254 527
imp 528 89
imp 521 529
imp 449 530
all 531
all 532
all 533
all 534
imp 314 339
= 7 142
imp 537 89
all 538
imp 539 89
* 127 17
+ 541 1
= 542 142
imp 543 89
imp 540 544
imp 545 89
imp 546 89
all 547
imp 548 89
imp 320 549
imp 550 89
imp 536 551
imp 552 89
imp 304 553
all 554
all 555
all 556
all 557
imp 339 206
imp 345 307
imp 560 89
imp 559 561
imp 562 89
imp 563 89
all 564
imp 565 89
all 566
all 567
imp 215 349
all 569
all 570
s 142
+ 572 1
s 438
= 573 574
imp 575 89
all 576
imp 577 89
* 572 5
+ 579 127
= 580 438
* 572 1
+ 582 17
= 583 438
imp 584 219
imp 581 585
imp 578 586
all 587
all 588
all 589
all 590
all 591
all 592
+ 277 1
= 594 438
imp 595 89
all 596
imp 597 89
* 142 127
+ 599 17
= 600 438
imp 601 89
imp 598 602
imp 603 89
= 7 438
imp 605 89
all 606
imp 607 89
+ 472 1
= 609 438
imp 610 89
imp 608 611
imp 612 89
= 127 5
= 17 1
imp 615 89
imp 614 616
imp 617 89
imp 613 618
imp 604 619
all 620
all 621
all 622
all 623
all 624
all 625
imp 333 304
imp 553 627
imp 320 628
all 629
all 630
all 631
all 632
imp 333 301
imp 553 634
all 635
all 636
all 637
all 638
+ 142 321
= 422 640
imp 641 89
all 642
imp 643 89
imp 644 89
all 645
imp 646 89
imp 361 647
all 648
all 649
all 650
= 127 0
= 5 17
imp 652 653
= 265 142
imp 655 89
all 656
imp 657 89
= 184 142
imp 659 89
all 660
imp 661 89
+ 474 17
= 663 127
imp 664 89
all 665
imp 666 89
imp 667 89
imp 662 668
imp 669 89
imp 658 670
imp 671 89
imp 654 672
imp 673 89
imp 512 387
all 675
imp 676 89
imp 373 677
imp 678 89
imp 679 89
imp 377 680
imp 681 89
imp 529 682
imp 674 683
all 684
all 685
all 686
all 687
= 25 127
imp 689 89
all 690
imp 691 89
imp 386 89
all 693
imp 694 89
imp 692 695
all 696
all 697
all 698
all 695
all 700
imp 434 411
imp 403 702
all 703
all 704
all 705
* 541 1
= 707 163
imp 708 89
all 709
imp 710 89
imp 434 711
all 712
all 713
all 714
imp 314 89
imp 711 434
imp 716 717
all 718
all 719
all 720
= 321 438
imp 722 89
all 723
imp 724 89
= 321 142
imp 726 89
all 727
imp 728 89
v n6
= 59 730
imp 731 89
all 732
imp 733 89
imp 512 377
imp 734 735
all 736
imp 737 89
imp 729 738
imp 739 89
imp 740 89
imp 725 741
imp 742 89
* 17 438
= 59 744
imp 745 89
all 746
imp 747 89
* 17 142
= 59 749
imp 750 89
all 751
imp 752 89
* 17 127
= 59 754
imp 755 89
all 756
imp 757 89
imp 753 758
imp 748 759
imp 743 760
all 761
all 762
all 763
all 764
all 765
imp 119 434
all 767
all 768
= 1 51
imp 254 770
imp 373 771
all 772
= 55 17
imp 774 89
all 775
imp 776 89
= 59 51
imp 778 89
all 779
imp 780 89
imp 254 781
imp 373 782
all 783
imp 784 89
imp 97 785
imp 786 89
imp 787 89
imp 777 788
imp 789 89
imp 773 790
all 791
all 792
= 321 69
imp 794 89
all 795
imp 796 89
imp 403 797
all 798
all 799
all 800
imp 373 770
imp 254 802
all 803
= 59 541
imp 805 89
all 806
imp 807 89
imp 808 373
imp 373 808
imp 810 89
imp 809 811
imp 812 89
imp 804 813
all 814
all 815
all 816
imp 377 770
imp 254 818
all 819
imp 808 254
imp 254 808
imp 822 89
imp 821 823
imp 824 89
imp 820 825
all 826
all 827
all 828
s 51
+ 830 1
= 831 17
imp 832 89
all 833
imp 834 89
imp 770 89
imp 836 340
imp 373 837
all 838
imp 839 89
imp 835 840
imp 841 89
* 5 5
* 843 5
= 70 844
imp 845 89
all 846
imp 847 89
imp 848 434
imp 842 849
all 850
all 851
+ 163 70
+ 69 321
+ 853 854
+ 127 17
* 856 8
= 855 857
all 858
all 859
all 860
all 861
* 1 1
+ 843 863
* 864 5
+ 64 59
* 866 1
+ 865 867
* 866 5
* 864 1
+ 869 870
+ 868 871
* 8 8
* 873 8
= 872 874
all 875
all 876
= 265 69
imp 878 89
all 879
imp 880 89
imp 269 881
imp 345 882
all 883
all 884
imp 339 89
imp 886 206
imp 99 887
all 888
all 889
= 441 142
imp 891 89
all 892
imp 893 89
= 441 127
imp 895 89
all 896
imp 897 89
imp 898 89
imp 894 899
imp 900 89
= 128 18
= 441 18
imp 903 89
all 904
imp 905 89
imp 902 906
imp 99 907
imp 901 908
all 909
all 910
all 911
all 912
all 913
imp 411 407
imp 403 915
all 916
all 917
all 918
= 441 17
imp 920 89
all 921
imp 922 89
= 441 5
imp 924 89
all 925
imp 926 89
imp 927 89
imp 923 928
imp 929 89
= 441 148
imp 931 89
all 932
imp 933 89
= 441 150
imp 935 89
all 936
imp 937 89
imp 938 89
imp 934 939
imp 940 89
imp 930 941
imp 901 942
all 943
all 944
all 945
all 946
all 947
+ 161 163
= 441 949
imp 950 89
all 951
imp 952 89
+ 541 472
= 441 954
imp 955 89
all 956
imp 957 89
imp 958 89
imp 953 959
imp 960 89
imp 901 961
all 962
all 963
all 964
all 965
all 966
imp 411 89
imp 403 968
imp 969 89
imp 407 970
imp 99 971
all 972
all 973
all 974
= 64 0
imp 99 976
all 977
all 978
= 541 0
* 853 854
= 981 0
imp 99 982
imp 980 983
all 984
all 985
all 986
all 987
v n7
= 831 989
imp 990 89
all 991
imp 992 89
v n8
= 59 994
imp 995 89
all 996
imp 997 89
= 1 989
imp 836 999
imp 998 1000
all 1001
imp 1002 89
imp 993 1003
imp 1004 89
* 438 142
= 1006 0
* 989 1
+ 730 438
= 1008 1009
imp 1010 89
all 1011
imp 1012 89
+ 142 127
= 1008 1014
imp 1015 89
all 1016
imp 1017 89
* 438 438
* 142 142
+ 1019 1020
* 1021 438
* 142 438
+ 1023 1006
* 1024 142
+ 1022 1025
* 127 127
* 17 17
+ 1027 1028
* 1029 127
+ 754 541
* 1031 17
+ 1030 1032
+ 1026 1033
+ 1034 868
* 1024 438
* 1021 142
+ 1036 1037
* 1031 127
* 1029 17
+ 1039 1040
+ 1038 1041
+ 1042 871
= 1035 1043
= 1008 18
imp 1045 89
all 1046
imp 1047 89
imp 1044 1048
imp 1018 1049
imp 1013 1050
imp 99 1051
imp 980 1052
imp 1007 1053
imp 1005 1054
all 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
= 25 69
imp 1063 89
all 1064
imp 1065 89
imp 269 1066
all 1067
all 1068
imp 207 123
imp 434 1070
all 1071
all 1072
= 48 5
imp 1074 89
all 1075
imp 1076 89
imp 1077 206
all 1078
* 830 1
s 830
= 1080 1081
imp 1082 89
all 1083
imp 1084 89
imp 1085 89
= 831 1081
imp 1087 89
all 1088
imp 1089 89
= 59 1081
imp 1091 89
all 1092
imp 1093 89
= 1 1081
imp 836 1095
imp 1094 1096
all 1097
imp 1098 89
imp 1090 1099
imp 1100 89
= 831 5
imp 1102 89
all 1103
imp 1104 89
= 1 5
imp 836 1106
imp 254 1107
all 1108
imp 1109 89
imp 1105 1110
imp 1111 89
imp 1112 89
imp 1106 89
imp 1114 89
imp 836 1115
imp 1116 89
imp 1117 89
imp 254 1118
imp 1119 89
imp 1120 89
all 1121
imp 1122 89
imp 1113 1123
imp 1105 1124
all 1125
imp 207 886
imp 434 1127
all 1128
all 1129
imp 349 89
imp 1105 1131
imp 1132 89
imp 1133 89
imp 254 1134
imp 1135 89
imp 1136 89
all 1137
imp 1138 89
imp 1113 1139
imp 1105 1140
all 1141
* 0 0
+ 1143 1
= 1144 0
imp 1145 89
all 1146
imp 1147 89
* 51 51
= 265 1149
imp 1150 89
all 1151
imp 1152 89
imp 1153 89
imp 1148 1154
imp 1155 89
imp 201 89
imp 1157 219
all 1158
all 1159
s 843
+ 1161 1
* 6 6
= 1162 1163
imp 1164 89
all 1165
imp 1166 89
all 1167
+ 843 1
= 1169 843
imp 1170 89
all 1171
imp 1172 89
imp 1167 89
imp 1173 1174
imp 1175 89
all 1176
= 1169 17
imp 1178 89
all 1179
imp 1180 89
= 184 1163
imp 1182 89
all 1183
imp 1184 89
imp 1185 89
imp 1181 1186
imp 1187 89
= 1169 277
imp 1189 89
all 1190
imp 1191 89
s 277
+ 1193 1
= 1194 1163
imp 1195 89
all 1196
imp 1197 89
imp 1198 89
imp 1192 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
imp 1188 1204
all 1205
all 1206
imp 1188 89
all 1208
imp 1209 89
all 1210
= 5 51
imp 1212 89
imp 202 1113
imp 1213 1214
imp 434 1215
all 1216
all 1217
imp 201 1113
imp 835 1219
imp 434 1220
all 1221
all 1222
= 573 127
imp 1224 89
all 1225
imp 1226 89
s 161
+ 1228 1
= 1229 163
imp 1230 89
all 1231
imp 1232 89
imp 123 1233
imp 345 1234
imp 1227 1235
all 1236
all 1237
all 1238
all 1239
= 7 843
imp 1241 89
all 1242
imp 1243 89
imp 1105 1244
all 1245
imp 1188 349
imp 835 1247
all 1248
all 1249
all 1247
imp 1105 1251
all 1252
+ 1028 1
= 1254 127
imp 1255 89
all 1256
imp 1257 89
= 1169 127
imp 1259 89
all 1260
imp 1261 89
= 594 1163
imp 1263 89
all 1264
imp 1265 89
imp 1266 89
imp 1262 1267
imp 1268 89
imp 1269 123
imp 1258 1270
all 1271
all 1272
all 1273
all 1270
imp 254 89
imp 1275 1276
imp 1105 1277
all 1278
imp 1279 89
imp 1105 1280
imp 1281 89
imp 1112 1282
imp 1282 1112
imp 1284 89
imp 1283 1285
imp 1286 89
all 1287
imp 373 89
imp 219 1289
imp 1105 1290
all 1291
imp 1292 842
imp 1185 1293
imp 835 1294
all 1295
all 1296
= 831 830
imp 1298 89
all 1299
imp 1300 89
= 59 830
imp 1302 89
all 1303
imp 1304 89
= 1 830
imp 836 1306
imp 1305 1307
all 1308
imp 1309 89
imp 1301 1310
imp 1311 89
imp 1112 1276
imp 1313 89
imp 1314 89
all 1315
imp 1316 89
imp 836 1317
all 1318
imp 1112 836
all 1320
+ 1033 868
+ 1322 1026
+ 1041 871
+ 1324 1038
= 1323 1325
imp 1044 1326
all 1327
all 1328
all 1329
all 1330
all 1331
all 1332
+ 989 730
= 59 1334
imp 1335 89
all 1336
imp 1337 89
+ 438 142
= 59 1339
imp 1340 89
all 1341
imp 1342 89
= 59 856
imp 1344 89
all 1345
imp 1346 89
imp 1347 770
imp 1343 1348
imp 1338 1349
all 1350
all 1349
imp 1044 1352
imp 1351 1353
imp 99 1354
imp 980 1355
imp 1007 1356
all 1357
all 1358
all 1359
all 1360
all 1361
all 1362
+ 1028 1027
* 1364 17
+ 541 754
* 1366 127
+ 1365 1367
+ 863 843
* 1369 1
+ 59 64
* 1371 5
+ 1370 1372
+ 1368 1373
+ 1374 1038
* 1366 17
* 1364 127
+ 1376 1377
* 1371 1
* 1369 5
+ 1379 1380
+ 1378 1381
+ 1382 1026
= 1375 1383
imp 1044 1384
all 1385
all 1386
all 1387
all 1388
all 1389
all 1390
= 1339 0
imp 1392 89
* 1081 1
= 1394 1009
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
= 1394 1014
imp 1400 89
all 1401
imp 1402 89
imp 1403 89
= 1394 18
imp 1405 89
all 1406
imp 1407 89
imp 1343 770
imp 1338 1409
all 1410
+ 1034 871
+ 1042 868
= 1412 1413
imp 1414 89
imp 1411 1415
imp 1408 1416
imp 1404 1417
imp 1399 1418
imp 246 1419
imp 99 1420
imp 980 1421
imp 1007 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
imp 1044 1403
imp 1429 1430
imp 1398 1431
imp 1351 1432
imp 1393 1433
imp 99 1434
imp 980 1435
imp 1007 1436
all 1437
all 1438
all 1439
all 1440
all 1441
all 1442
imp 1044 89
imp 1429 1444
imp 1398 1445
imp 1351 1446
imp 1393 1447
imp 99 1448
imp 980 1449
imp 1007 1450
all 1451
all 1452
all 1453
all 1454
all 1455
all 1456
imp 254 119
imp 434 1458
all 1459
all 1460
= 70 142
imp 1462 89
all 1463
imp 1464 89
= 70 127
imp 1466 89
all 1467
imp 1468 89
imp 377 373
imp 512 1470
all 1471
imp 1472 89
imp 1469 1473
imp 1474 89
imp 1475 89
imp 1465 1476
imp 1477 89
imp 682 119
imp 1478 1479
all 1480
all 1481
all 1482
all 1483
* 994 438
+ 1485 142
= 1486 989
* 994 17
+ 599 1488
* 994 1
+ 472 1490
+ 1491 730
= 1489 1492
+ 17 439
* 994 1494
* 989 127
+ 1495 1496
* 438 127
+ 1 1498
* 994 1499
* 989 5
+ 1500 1501
+ 1502 730
= 1497 1503
imp 1493 1504
imp 1487 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
all 1513
all 1514
= 128 142
imp 1516 89
all 1517
imp 1518 89
* 730 127
* 438 17
+ 1520 1521
* 730 5
+ 1523 441
+ 1524 142
= 1522 1525
imp 1526 89
all 1527
imp 1528 89
imp 1529 89
all 1530
imp 1531 89
imp 1532 89
all 1533
imp 1534 89
imp 1535 89
all 1536
imp 1537 89
imp 386 1538
imp 1519 1539
all 1540
all 1541
all 1542
all 1543
all 1539
all 1545
all 1546
+ 1498 161
+ 439 474
+ 1549 51
= 1548 1550
imp 1551 89
all 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
imp 1560 89
all 1561
imp 1562 89
imp 773 1563
all 1564
all 1565
imp 781 770
all 1567
= 441 994
imp 1569 89
all 1570
imp 1571 89
= 441 989
imp 1573 89
all 1574
imp 1575 89
v n9
= 59 1577
imp 1578 89
all 1579
imp 1580 89
imp 998 734
imp 1581 1582
all 1583
imp 1584 89
imp 1576 1585
imp 1586 89
imp 1587 89
imp 1572 1588
imp 1589 89
= 474 438
imp 1591 89
all 1592
imp 1593 89
= 474 730
imp 1595 89
all 1596
imp 1597 89
= 59 989
imp 1599 89
all 1600
imp 1601 89
imp 1602 512
imp 734 1603
all 1604
imp 1605 89
imp 1598 1606
imp 1607 89
imp 1608 89
imp 1594 1609
imp 1610 89
= 541 989
= 163 730
imp 377 772
all 1614
imp 722 1615
imp 1613 1616
imp 1612 1617
imp 658 1618
imp 1611 1619
imp 1590 1620
all 1621
all 1622
all 1623
all 1624
all 1625
all 1626
all 1627
all 1628
* 541 5
= 1394 1630
imp 1631 89
all 1632
imp 1633 89
imp 1634 89
= 1394 127
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
= 1394 17
imp 1641 89
all 1642
imp 1643 89
imp 1644 89
= 1394 5
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1650 89
imp 1645 1651
imp 1652 89
imp 1653 89
imp 1640 1654
imp 1655 89
imp 1635 1656
all 1657
all 1658
all 1659
= 7 1081
imp 1661 89
all 1662
imp 1663 89
imp 207 1307
imp 1664 1665
all 1666
* 843 1
* 1081 1668
+ 844 1669
* 5 863
* 1081 1671
+ 1670 1672
* 863 1
+ 1673 1674
= 874 1675
all 1676
all 1677
* 1394 1394
* 1679 1394
s 1081
s 1681
s 1682
s 1683
s 1684
s 1685
* 1081 1674
* 1686 1687
= 1680 1688
all 1689
* 1081 5
* 1691 1691
* 1692 1
* 1081 1693
* 1686 1669
= 1694 1695
all 1696
all 1697
* 1691 863
* 1081 1699
* 1686 1671
= 1700 1701
all 1702
all 1703
* 1686 127
* 1686 17
+ 1705 1706
* 1686 5
+ 1707 1708
+ 1709 1
+ 856 5
* 1686 1711
+ 1 1712
= 1710 1713
all 1714
all 1715
all 1716
all 1717
+ 1691 1
* 1719 1719
* 1720 1719
* 1081 844
+ 1722 1669
+ 1723 1671
* 1686 1724
+ 1674 1725
= 1721 1726
all 1727
all 1728
* 1028 17
+ 1730 1708
* 1686 1
+ 51 1732
= 1731 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
all 1738
imp 1739 89
imp 1740 89
+ 1685 1732
= 1731 1742
imp 1743 89
all 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1741 1749
imp 1650 1750
all 1751
+ 17 69
+ 0 70
= 1753 1754
imp 1755 89
all 1756
imp 1757 89
imp 1758 89
all 1759
imp 1760 89
all 1761
+ 148 439
+ 856 441
= 1763 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
all 1769
imp 1770 89
imp 449 1771
all 1772
all 1773
all 1774
all 1775
imp 1408 89
+ 1033 1708
+ 1041 51
+ 1779 1732
= 1778 1780
imp 1781 89
all 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
+ 1041 1685
+ 1789 1732
= 1778 1790
imp 1791 89
all 1792
imp 1793 89
imp 1794 89
all 1795
imp 1796 89
imp 1788 1797
imp 1777 1798
imp 99 1799
all 1800
all 1801
+ 17 142
+ 1803 439
+ 17 127
+ 1805 441
= 1804 1806
imp 1807 89
all 1808
imp 1809 89
imp 1810 89
all 1811
imp 1812 89
imp 1813 449
all 1814
all 1815
all 1816
all 1817
imp 449 1813
all 1819
all 1820
all 1821
all 1822
+ 856 474
= 473 1824
imp 1825 89
all 1826
imp 1827 89
imp 1828 89
all 1829
imp 1830 89
imp 1831 411
imp 411 1831
imp 1833 89
imp 1832 1834
imp 1835 89
all 1836
all 1837
all 1838
+ 1805 1
= 1840 5
imp 1841 89
all 1842
imp 1843 89
imp 201 1844
imp 482 1845
all 1846
all 1847
all 1848
+ 5 127
= 184 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 123
imp 482 1855
all 1856
all 1857
all 1858
= 184 127
imp 1860 89
all 1861
imp 1862 89
imp 299 119
imp 1863 1864
imp 482 1865
all 1866
all 1867
all 1868
+ 1685 1685
+ 1870 1708
= 1871 1742
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
+ 438 1523
* 730 1
+ 142 1881
= 1880 1882
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
+ 127 1523
+ 17 1881
= 1890 1891
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
+ 438 127
+ 1899 1523
+ 148 1881
= 1900 1901
imp 1902 89
all 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1898 1908
imp 1889 1909
all 1910
all 1911
all 1912
all 1913
all 1914
v n10
+ 1916 1708
+ 1577 142
+ 1918 1732
= 1917 1919
imp 1920 89
all 1921
imp 1922 89
imp 1923 89
all 1924
imp 1925 89
+ 994 1708
+ 989 127
+ 1928 1732
= 1927 1929
imp 1930 89
all 1931
imp 1932 89
imp 1933 89
all 1934
imp 1935 89
+ 730 1708
+ 438 17
+ 1938 1732
= 1937 1939
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
+ 994 730
+ 1947 127
+ 989 438
+ 1949 142
= 1948 1950
+ 1014 1708
+ 17 1732
= 1952 1953
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1951 1960
imp 1946 1961
imp 1936 1962
imp 1926 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
all 1970
all 1971
all 1972
= 1871 1733
imp 1974 89
all 1975
imp 1976 89
imp 1977 89
all 1978
imp 1979 89
imp 1980 89
+ 1685 51
+ 1982 1708
= 1983 1742
imp 1984 89
all 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
= 1983 1733
imp 1992 89
all 1993
imp 1994 89
imp 1995 89
all 1996
imp 1997 89
imp 1998 89
+ 51 1685
+ 2000 1708
= 2001 1742
imp 2002 89
all 2003
imp 2004 89
imp 2005 89
all 2006
imp 2007 89
imp 2008 89
= 2001 1733
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
+ 51 51
+ 2018 1708
= 2019 1742
imp 2020 89
all 2021
imp 2022 89
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
= 2019 1733
imp 2028 89
all 2029
imp 2030 89
imp 2031 89
all 2032
imp 2033 89
imp 2034 89
* 1009 1014
* 2036 18
= 1394 2037
imp 2038 89
all 2039
imp 2040 89
imp 2041 89
imp 2042 1415
imp 99 2043
imp 980 2044
imp 1007 2045
all 2046
all 2047
all 2048
all 2049
all 2050
all 2051
= 856 0
imp 2053 89
imp 1351 1445
imp 246 2055
imp 2054 2056
imp 1393 2057
imp 99 2058
imp 980 2059
imp 1007 2060
all 2061
all 2062
all 2063
all 2064
all 2065
all 2066
+ 1730 844
= 2068 1674
imp 2069 89
imp 207 2070
imp 886 2071
imp 716 2072
all 2073
all 2074
all 2075
imp 1429 2076
imp 2077 89
imp 1566 2078
imp 2079 89
imp 2080 89
imp 1457 2081
imp 2082 89
hyp
mp 1443 2084 2084
mp 1457 2084 2084
mp 1566 2084 2084
mp 2077 2087 2084
intro 2088
mp 2080 2086 2089
intro 2090
mp 2083 2085 2091
intro 2092
intro 2093
imp 682 89
all 2095
imp 734 378
all 2097
imp 2098 89
imp 254 2099
imp 2100 89
imp 2101 89
imp 512 2102
imp 2103 89
imp 2104 89
all 2105
imp 2106 89
spec 700 17 2084
spec 2107 5 2108
imp 395 89
all 2110
spec 700 1 2084
spec 695 5 2112
= 70 438
imp 2114 89
all 2115
imp 2116 89
imp 411 434
imp 1469 2118
spec 705 1 2084
spec 704 5 2120
spec 2119 142 2121
mp 254 2084 2084
intro 2123
intro 2124
mp 394 2084 2125
intro 2126
dne 2127
mp 254 2122 2128
imp 512 373
imp 734 2130
all 2131
imp 2132 89
imp 1465 2133
imp 2134 89
imp 2135 89
imp 2117 2136
mp 2117 2084 2084
intro 2138
intro 2139
mp 2137 2084 2140
intro 2141
dne 2142
mp 2117 2129 2143
= 474 5
imp 2145 89
all 2146
imp 2147 89
imp 2148 411
imp 729 2149
= 474 17
imp 2151 89
all 2152
imp 2153 89
imp 434 2148
imp 2154 2155
all 2156
spec 705 5 2084
spec 2157 17 2158
spec 2150 142 2159
imp 377 2130
all 2161
imp 2162 89
imp 1465 2163
imp 2164 89
imp 2165 89
imp 1469 2166
mp 1469 2084 2084
intro 2168
intro 2169
mp 2167 2084 2170
intro 2171
dne 2172
mp 1469 2160 2173
imp 734 377
imp 1602 2175
all 2176
imp 2177 89
imp 725 2178
= 321 730
imp 2180 89
all 2181
imp 2182 89
imp 2179 89
imp 2184 89
imp 2183 2185
mp 2184 2084 2084
intro 2187
intro 2188
mp 2186 2084 2189
intro 2190
dne 2191
mp 725 2084 2084
intro 2193
intro 2194
mp 2179 2192 2195
intro 2196
dne 2197
mp 725 2174 2198
imp 512 2175
all 2200
imp 2201 89
imp 725 2202
imp 2203 89
imp 2204 89
imp 729 2205
mp 2204 2084 2084
intro 2207
intro 2208
mp 2206 2084 2209
intro 2210
dne 2211
mp 2203 2212 2195
intro 2213
dne 2214
+ 1028 1143
* 2216 17
* 0 17
* 17 0
+ 2218 2219
* 2220 0
+ 2217 2221
+ 843 1143
* 2223 5
* 0 5
* 5 0
+ 2225 2226
* 2227 0
+ 2224 2228
+ 2222 2229
+ 1143 863
* 2231 0
* 1 0
+ 2233 48
* 2234 1
+ 2232 2235
+ 2230 2236
* 2220 17
* 2216 0
+ 2238 2239
* 2227 5
* 2223 0
+ 2241 2242
+ 2240 2243
* 2234 0
* 2231 1
+ 2245 2246
+ 2244 2247
= 2237 2248
+ 142 0
= 59 2250
imp 2251 89
all 2252
imp 2253 89
+ 127 0
= 59 2255
imp 2256 89
all 2257
imp 2258 89
+ 0 17
= 59 2260
imp 2261 89
all 2262
imp 2263 89
imp 2264 770
imp 2259 2265
imp 2254 2266
all 2267
= 2 0
imp 2269 89
+ 5 0
= 2271 0
imp 2272 89
+ 17 0
= 2274 0
imp 2275 89
= 2226 0
= 2219 0
* 127 0
= 2279 0
= 2255 0
imp 2281 89
+ 438 0
= 59 2283
imp 2284 89
all 2285
imp 2286 89
imp 2254 2265
imp 2287 2288
all 2289
+ 1027 1143
* 2291 127
* 0 127
+ 2293 2279
* 2294 0
+ 2292 2295
+ 2296 2222
+ 2297 2236
* 2294 127
* 2291 0
+ 2299 2300
+ 2301 2240
+ 2302 2247
= 2298 2303
imp 2304 89
imp 1429 2305
imp 2290 2306
imp 2270 2307
imp 2276 2308
imp 2282 2309
imp 49 2310
imp 2278 2311
imp 2280 2312
* 142 0
= 2314 0
= 2250 0
imp 2316 89
+ 730 0
= 59 2318
imp 2319 89
all 2320
imp 2321 89
imp 2287 1348
imp 2322 2323
all 2324
+ 1020 1143
* 2326 142
* 0 142
+ 2328 2314
* 2329 0
+ 2327 2330
+ 2331 2296
+ 2332 868
* 2329 142
* 2326 0
+ 2334 2335
+ 2336 2301
+ 2337 871
= 2333 2338
imp 2339 89
imp 1429 2340
imp 2325 2341
imp 246 2342
imp 2282 2343
imp 2317 2344
imp 99 2345
imp 2280 2346
imp 2315 2347
all 2348
* 438 0
= 2350 0
= 161 0
= 2283 0
imp 2353 89
= 148 0
imp 2355 89
+ 989 0
= 59 2357
imp 2358 89
all 2359
imp 2360 89
+ 730 142
= 59 2362
imp 2363 89
all 2364
imp 2365 89
imp 2366 1348
imp 2361 2367
all 2368
+ 1019 1143
* 2370 438
* 0 438
+ 2372 2350
* 2373 0
+ 2371 2374
+ 1020 1028
* 2376 142
+ 749 161
* 2378 17
+ 2377 2379
+ 2375 2380
+ 2381 868
* 2373 438
* 2370 0
+ 2383 2384
* 2378 142
* 2376 17
+ 2386 2387
+ 2385 2388
+ 2389 871
= 2382 2390
imp 2391 89
imp 1429 2392
imp 2369 2393
imp 246 2394
imp 2356 2395
imp 2354 2396
imp 99 2397
imp 2352 2398
imp 2351 2399
all 2400
all 2401
* 730 0
= 2403 0
= 2318 0
imp 2405 89
+ 994 0
= 59 2407
imp 2408 89
all 2409
imp 2410 89
imp 2411 1349
all 2412
* 730 730
+ 2414 1143
* 2415 730
* 0 730
+ 2417 2403
* 2418 0
+ 2416 2419
+ 2420 1033
+ 2421 868
* 2418 730
* 2415 0
+ 2423 2424
+ 2425 1041
+ 2426 871
= 2422 2427
imp 2428 89
imp 1429 2429
imp 2413 2430
imp 246 2431
imp 2054 2432
imp 2406 2433
imp 99 2434
imp 980 2435
imp 2404 2436
all 2437
all 2438
all 2439
* 989 142
= 2441 0
+ 989 142
= 2443 0
imp 2444 89
+ 1577 730
= 59 2446
imp 2447 89
all 2448
imp 2449 89
imp 2450 1349
all 2451
* 989 989
+ 2453 1020
* 2454 989
* 142 989
+ 2456 2441
* 2457 142
+ 2455 2458
+ 2459 1033
+ 2460 868
* 2457 989
* 2454 142
+ 2462 2463
+ 2464 1041
+ 2465 871
= 2461 2466
imp 2467 89
imp 1429 2468
imp 2452 2469
imp 246 2470
imp 2054 2471
imp 2445 2472
imp 99 2473
imp 980 2474
imp 2442 2475
all 2476
all 2477
all 2478
all 2479
spec 2066 17 2084
spec 2480 0 2481
spec 2440 5 2482
spec 2402 0 2483
spec 2349 0 2484
spec 2313 1 2485
mul0 17
law 2487
mp 2278 2486 2488
mul0 5
law 2490
mp 2277 2489 2491
spec 49 1 2084
mp 49 2492 2493
= 1 2255
add0 17
law 2496
refl 2274
law 2498
subst 2495 2274 17 2497 2499
= 989 0
= 994 1
= 474 0
refl 17
law 2504
subst 315 17 0 2084 2505
mul0 127
law 2507
subst 2503 0 17 2506 2508
= 1 599
refl 541
law 2511
subst 2510 541 989 2084 2512
subst 2502 541 0 2509 2513
mp 2501 2084 2514
intro 2515
subst 207 17 2274 2500 2516
mp 2276 2494 2517
= 1 2274
add0 5
law 2520
refl 2271
law 2522
subst 2519 2271 5 2521 2523
= 730 0
= 989 1
refl 5
law 2527
subst 340 5 0 2084 2528
subst 2503 0 5 2529 2508
= 1 161
refl 163
law 2532
subst 2531 163 730 2084 2533
subst 2526 163 0 2530 2534
mp 2525 2084 2535
intro 2536
subst 207 5 2271 2524 2537
mp 2273 2518 2538
+ 0 5
= 1 2540
spec 3 1 2084
refl 2
law 2543
subst 2541 2 1 2542 2544
= 438 0
= 730 1
refl 1
law 2548
subst 1106 1 0 2084 2549
subst 2503 0 1 2550 2508
= 1 472
refl 321
law 2553
subst 2552 321 438 2084 2554
subst 2547 321 0 2551 2555
mp 2546 2084 2556
intro 2557
subst 207 1 2 2545 2558
mp 2270 2539 2559
imp 2254 771
imp 2287 2561
all 2562
imp 2287 803
all 2564
imp 377 802
imp 254 2566
all 2567
subst 2568 17 2274 2500 2084
subst 2565 5 2271 2524 2569
subst 2563 1 2 2545 2570
mp 2268 2560 2571
mp 1429 2572 2084
+ 1143 843
* 2574 0
+ 2226 2225
* 2576 5
+ 2575 2577
+ 2297 2578
= 2579 1
* 1027 127
+ 2581 1730
= 2582 1
= 844 1
* 1 863
* 2576 0
* 2574 5
+ 2586 2587
+ 2302 2588
= 1 2589
= 2589 1
+ 0 2585
spec 3 2585 2084
+ 0 2247
+ 0 2588
= 2595 2
= 2588 1
+ 0 2246
+ 0 2587
= 2599 2
= 2587 1
* 5 59
= 1668 2602
spec 86 1 2084
spec 85 1 2604
spec 2603 1 2605
= 2587 64
= 2574 1
+ 0 863
spec 3 863 2084
+ 1 843
= 2574 2611
mul0 0
law 2613
refl 2231
law 2615
subst 2612 1143 0 2614 2616
subst 2608 2609 863 2610 2617
refl 2246
law 2619
subst 2607 2231 863 2618 2620
subst 2601 1674 2585 2606 2621
refl 2598
law 2623
subst 2600 2246 2585 2622 2624
+ 1 2587
= 2588 2626
= 2586 1
= 2586 2233
= 2576 1
+ 0 0
add0 0
law 2632
+ 0 48
+ 0 2225
= 2635 2
refl 2634
law 2637
subst 2636 48 0 2493 2638
+ 1 2225
= 2576 2640
mul0 1
law 2642
refl 2234
law 2644
subst 2641 2233 0 2643 2645
subst 2630 2634 2631 2639 2646
subst 2630 2631 0 2633 2647
refl 2245
law 2649
subst 2629 2234 0 2648 2650
subst 2628 1143 0 2614 2651
refl 2247
law 2653
subst 2627 2245 0 2652 2654
subst 2597 2598 2592 2625 2655
subst 2597 2592 2585 2593 2656
refl 2594
law 2658
subst 2596 2247 2585 2657 2659
+ 1 2588
= 2589 2661
= 2302 1
+ 0 2243
+ 0 2240
= 2665 2
= 2240 1
+ 0 2242
+ 0 2239
= 2669 2
= 2239 1
* 843 0
mul0 843
law 2673
= 2239 2233
= 2216 1
+ 843 0
add0 843
law 2678
= 2216 1254
refl 2223
law 2681
subst 2680 1143 0 2614 2682
subst 2676 2677 843 2679 2683
refl 2242
law 2685
subst 2675 2223 843 2684 2686
subst 2671 2672 0 2674 2687
refl 2668
law 2689
subst 2670 2242 0 2688 2690
+ 1 2239
= 2240 2692
= 2238 1
spec 49 5 2084
* 1 17
= 2238 2696
= 2220 1
+ 0 2226
+ 0 2219
= 2700 2
refl 2699
law 2702
subst 2701 2226 0 2491 2703
+ 1 2219
= 2220 2705
refl 2227
law 2707
subst 2706 2225 0 2695 2708
subst 2698 2699 2631 2704 2709
subst 2698 2631 0 2633 2710
refl 2241
law 2712
subst 2697 2227 0 2711 2713
subst 2694 2225 0 2695 2714
refl 2243
law 2716
subst 2693 2241 0 2715 2717
subst 2667 2668 2631 2691 2718
subst 2667 2631 0 2633 2719
refl 2664
law 2721
subst 2666 2243 0 2720 2722
+ 1 2240
= 2302 2724
= 2301 1
+ 0 2300
= 2727 2
= 2300 1
* 1028 0
mul0 1028
law 2731
= 2300 2233
= 2291 1
+ 1028 0
add0 1028
law 2736
+ 1027 1
= 2291 2738
refl 2216
law 2740
subst 2739 1143 0 2614 2741
subst 2734 2735 1028 2737 2742
refl 2239
law 2744
subst 2733 2216 1028 2743 2745
subst 2729 2730 0 2732 2746
refl 2669
law 2748
subst 2728 2239 0 2747 2749
+ 1 2300
= 2301 2751
= 2299 1
spec 49 17 2084
* 1 127
= 2299 2755
= 2294 1
+ 0 2279
= 2758 2
refl 2700
law 2760
subst 2759 2219 0 2488 2761
+ 1 2279
= 2294 2763
refl 2220
law 2765
subst 2764 2218 0 2754 2766
subst 2757 2700 2631 2762 2767
subst 2757 2631 0 2633 2768
refl 2238
law 2770
subst 2756 2220 0 2769 2771
subst 2753 2218 0 2754 2772
refl 2240
law 2774
subst 2752 2238 0 2773 2775
subst 2726 2669 2631 2750 2776
subst 2726 2631 0 2633 2777
refl 2244
law 2779
subst 2725 2240 0 2778 2780
subst 2663 2664 2631 2723 2781
subst 2663 2631 0 2633 2782
refl 2248
law 2784
subst 2662 2244 0 2783 2785
subst 2591 2594 2592 2660 2786
subst 2591 2592 2585 2593 2787
subst 2590 2248 2585 2788 2785
subst 2584 2585 2248 2789 2606
* 1020 142
= 2791 208
imp 2792 89
all 2793
= 2581 0
imp 2795 89
spec 213 2581 2084
= 0 2581
= 265 2791
imp 2799 89
all 2800
imp 2801 89
= 0 1
imp 2803 89
imp 269 2804
spec 204 0 2084
spec 2805 2581 2806
= 265 1020
imp 2808 89
all 2809
imp 2810 89
= 265 1019
imp 2812 89
all 2813
imp 2814 89
* 1019 5
= 265 2816
imp 2817 89
all 2818
imp 2819 89
imp 269 2820
imp 2815 2821
spec 884 1027 2084
spec 2822 127 2823
= 265 438
imp 2825 89
all 2826
imp 2827 89
= 265 439
imp 2829 89
all 2830
imp 2831 89
imp 269 2832
imp 2828 2833
spec 884 127 2084
spec 2834 127 2835
mp 658 2836 2084
mp 658 2837 2084
mp 2811 2824 2838
mp 658 2839 2084
mp 2802 2807 2840
= 1 2791
refl 2581
law 2843
subst 2842 2581 0 2084 2844
mp 2798 2841 2845
intro 2846
mp 2796 2797 2847
= 2582 844
* 2582 208
* 844 208
= 2850 2851
+ 2791 2581
* 2853 208
* 1730 208
= 2854 2855
= 2853 1730
imp 2856 2857
* 1019 438
+ 2859 2791
* 2860 208
= 2861 236
= 2860 5
imp 2862 2863
all 2864
spec 244 2582 2084
spec 2865 844 2866
spec 2858 1 2867
* 2853 1
* 1730 1
= 2869 2870
* 2853 2859
= 2872 1
* 599 599
* 2874 599
* 161 161
* 2876 161
+ 2875 2877
* 844 2791
* 1006 1006
* 2880 1006
* 1498 1498
* 2882 1498
+ 2881 2883
= 2884 1
* 994 994
* 2886 994
* 2453 989
+ 2887 2888
* 1577 1577
* 2890 1577
+ 2891 2887
= 2892 1
* 2414 730
= 2888 1
* 472 472
* 2896 472
* 1521 1521
* 2898 1521
= 2899 1
* 142 1020
* 5 2901
* 5 2902
* 5 2903
* 1730 2859
= 1 2905
= 2905 1
* 5 843
* 2908 2901
* 17 1028
* 438 1019
* 2910 2911
= 2912 1
* 843 2901
* 5 2914
* 1028 2911
* 17 2916
= 2917 70
* 1028 1
* 17 70
= 2919 2920
* 163 1
* 127 59
= 2922 2923
all 2924
spec 86 5 2084
spec 2925 5 2926
spec 2921 2901 2927
refl 2915
law 2929
subst 2918 2914 2903 2928 2930
* 2910 1
* 17 2919
= 2932 2933
spec 2925 843 2926
spec 2934 2901 2935
subst 2913 2915 2904 2931 2936
* 2908 2791
* 2910 2859
= 2939 2932
* 1019 1
* 438 441
= 2941 2942
* 1523 1
* 730 59
= 2944 2945
all 2946
spec 86 142 2084
spec 2947 142 2948
spec 2943 142 2949
refl 2938
law 2951
subst 2940 2791 2901 2950 2952
* 1 2859
= 2905 2954
spec 2921 5 2927
refl 2879
law 2957
subst 2955 844 2908 2956 2958
subst 2907 2938 2909 2953 2959
subst 2907 2909 2904 2937 2960
subst 2906 2879 2904 2961 2958
* 5 1020
* 5 2963
* 5 142
* 2964 2965
* 17 1019
* 17 2967
* 2968 744
= 2969 1
* 2963 2965
* 5 2971
* 2967 744
* 17 2973
= 2974 70
= 2973 1
* 1020 2965
* 5 2977
* 1019 744
* 17 2979
= 2980 70
= 2979 1
* 142 2963
* 438 2967
= 2984 1
* 2965 1020
* 744 1
* 17 441
= 2987 2988
spec 2925 142 2926
spec 2989 1020 2990
* 472 1020
* 1521 1019
* 1 1019
= 2993 2994
* 1 438
= 441 2996
spec 66 142 2084
spec 2997 5 2998
refl 2992
law 3000
subst 2995 472 2965 2999 3001
= 1 2993
* 1521 1
* 438 70
= 3004 3005
spec 2947 5 2948
spec 3006 1020 3007
subst 3003 2992 2983 3008 3001
subst 2985 2992 2986 3002 3009
subst 2985 2986 2902 2991 3010
* 142 2965
* 142 3012
* 438 744
* 438 3014
= 3015 441
= 3014 1
* 2965 142
spec 2989 142 2990
* 472 142
* 1521 438
= 3021 2996
refl 3020
law 3023
subst 3022 472 2965 2999 3024
= 1 3021
spec 3006 142 3007
subst 3026 3020 3012 3027 3024
subst 3017 3020 3018 3025 3028
subst 3017 3018 2963 3019 3029
refl 3013
law 3031
subst 3016 3012 2963 3030 3032
spec 2943 2965 2949
subst 2982 3013 2983 3033 3034
subst 2982 2983 2902 3011 3035
refl 2978
law 3037
subst 2981 2977 2902 3036 3038
* 2967 1
* 17 2941
= 3040 3041
spec 2925 1020 2926
spec 3042 2965 3043
subst 2976 2978 2903 3039 3044
refl 2972
law 3046
subst 2975 2971 2903 3045 3047
* 2968 1
* 17 3040
= 3049 3050
spec 2925 2963 2926
spec 3051 2965 3052
subst 2970 2972 2904 3048 3053
* 2964 472
* 2968 1521
= 3056 3049
refl 3055
law 3058
subst 3057 472 2965 2999 3059
* 1 1521
= 2899 3061
= 2898 1
* 2965 2965
* 744 744
= 3065 1
* 5 3012
* 17 3014
= 3068 70
refl 3067
law 3070
subst 3069 3012 2963 3030 3071
spec 2989 2965 2990
subst 3066 3067 2964 3072 3073
* 2965 472
* 744 1521
= 3076 2987
refl 3075
law 3078
subst 3077 472 2965 2999 3079
= 2898 3061
refl 2896
law 3082
subst 3081 472 2965 2999 3083
subst 3063 3075 3064 3080 3084
subst 3063 3064 2964 3074 3085
refl 2897
law 3087
subst 3062 2896 2964 3086 3088
subst 2900 3055 2966 3060 3089
subst 2900 2966 2904 3054 3090
subst 2900 2904 2879 2962 3091
= 2888 1674
= 1 1521
refl 472
law 3095
subst 3094 472 730 2084 3096
refl 2894
law 3098
subst 3093 730 472 3097 3099
subst 2895 2897 2879 3092 3100
subst 2893 2894 2879 3101 2084
+ 1674 2883
= 3103 2892
= 1 1006
refl 599
law 3106
subst 3105 599 994 2084 3107
+ 2891 1674
= 3109 2892
= 1 1498
refl 161
law 3112
subst 3111 161 989 2084 3113
refl 2889
law 3115
subst 3110 989 161 3114 3116
subst 3104 994 599 3108 3117
subst 2885 2889 2879 3102 3118
* 17 2901
* 17 3120
* 17 3121
* 127 2901
* 127 3123
* 127 3124
+ 3122 3125
= 1 2884
+ 3125 3122
* 142 2911
* 142 3129
* 142 3130
+ 3131 1
+ 1 3131
= 3132 3133
spec 15 3125 2084
spec 3134 3122 3135
+ 3125 2877
+ 3131 2883
= 3138 3132
= 2883 1
* 17 1020
* 17 3141
* 3142 749
* 127 1019
* 127 3144
* 127 438
* 3145 3146
= 3147 1
* 3141 749
* 17 3149
* 3144 3146
* 127 3151
= 3152 321
= 3151 1
* 1020 749
* 17 3155
* 1019 3146
* 127 3157
= 3158 321
= 3157 1
* 142 3141
* 438 3144
= 3162 1
* 749 1020
* 3146 1
* 127 441
= 3165 3166
* 472 1
* 142 59
= 3168 3169
all 3170
spec 86 17 2084
spec 3171 142 3172
spec 3167 1020 3173
* 161 1020
* 1498 1019
= 3176 2994
spec 2997 17 2998
refl 3175
law 3179
subst 3177 161 749 3178 3180
= 1 3176
* 1498 1
* 438 321
= 3183 3184
spec 2947 17 2948
spec 3185 1020 3186
subst 3182 3175 3161 3187 3180
subst 3163 3175 3164 3181 3188
subst 3163 3164 3120 3174 3189
* 142 749
* 142 3191
* 438 3146
* 438 3193
= 3194 441
= 3193 1
* 749 142
spec 3167 142 3173
* 161 142
* 1498 438
= 3200 2996
refl 3199
law 3202
subst 3201 161 749 3178 3203
= 1 3200
spec 3185 142 3186
subst 3205 3199 3191 3206 3203
subst 3196 3199 3197 3204 3207
subst 3196 3197 3141 3198 3208
refl 3192
law 3210
subst 3195 3191 3141 3209 3211
spec 2943 749 2949
subst 3160 3192 3161 3212 3213
subst 3160 3161 3120 3190 3214
refl 3156
law 3216
subst 3159 3155 3120 3215 3217
* 3144 1
* 127 2941
= 3219 3220
spec 3171 1020 3172
spec 3221 749 3222
subst 3154 3156 3121 3218 3223
refl 3150
law 3225
subst 3153 3149 3121 3224 3226
* 3145 1
* 127 3219
= 3228 3229
spec 3171 3141 3172
spec 3230 749 3231
subst 3148 3150 3122 3227 3232
* 3142 161
* 3145 1498
= 3235 3228
refl 3234
law 3237
subst 3236 161 749 3178 3238
* 1 1498
= 2883 3240
= 2882 1
* 749 749
* 3146 3146
= 3244 1
* 17 3191
* 127 3193
= 3247 321
refl 3246
law 3249
subst 3248 3191 3141 3209 3250
spec 3167 749 3173
subst 3245 3246 3142 3251 3252
* 749 161
* 3146 1498
= 3255 3165
refl 3254
law 3257
subst 3256 161 749 3178 3258
= 2882 3240
refl 2876
law 3261
subst 3260 161 749 3178 3262
subst 3242 3254 3243 3259 3263
subst 3242 3243 3142 3253 3264
refl 2877
law 3266
subst 3241 2876 3142 3265 3267
subst 3140 3234 3143 3239 3268
subst 3140 3143 3122 3233 3269
refl 3137
law 3271
subst 3139 2877 3122 3270 3272
+ 1 2883
= 2884 3274
= 2881 1
* 127 1020
* 127 3277
* 127 142
* 3278 3279
* 142 1019
* 142 3281
* 3282 1023
= 3283 1
* 3277 3279
* 127 3285
* 3281 1023
* 142 3287
= 3288 474
= 3287 1
* 1020 3279
* 127 3291
* 1019 1023
* 142 3293
= 3294 474
= 3293 1
* 142 3277
* 438 3281
= 3298 1
* 3279 1020
* 1023 1
* 142 441
= 3301 3302
* 439 1
* 438 59
= 3304 3305
all 3306
spec 86 127 2084
spec 3307 142 3308
spec 3303 1020 3309
* 599 1020
* 1006 1019
= 3312 2994
spec 2997 127 2998
refl 3311
law 3315
subst 3313 599 3279 3314 3316
= 1 3312
* 1006 1
* 438 474
= 3319 3320
spec 2947 127 2948
spec 3321 1020 3322
subst 3318 3311 3297 3323 3316
subst 3299 3311 3300 3317 3324
subst 3299 3300 3123 3310 3325
* 142 3279
* 142 3327
* 438 1023
* 438 3329
= 3330 441
= 3329 1
* 3279 142
spec 3303 142 3309
* 599 142
* 1006 438
= 3336 2996
refl 3335
law 3338
subst 3337 599 3279 3314 3339
= 1 3336
spec 3321 142 3322
subst 3341 3335 3327 3342 3339
subst 3332 3335 3333 3340 3343
subst 3332 3333 3277 3334 3344
refl 3328
law 3346
subst 3331 3327 3277 3345 3347
spec 2943 3279 2949
subst 3296 3328 3297 3348 3349
subst 3296 3297 3123 3326 3350
refl 3292
law 3352
subst 3295 3291 3123 3351 3353
* 3281 1
* 142 2941
= 3355 3356
spec 3307 1020 3308
spec 3357 3279 3358
subst 3290 3292 3124 3354 3359
refl 3286
law 3361
subst 3289 3285 3124 3360 3362
* 3282 1
* 142 3355
= 3364 3365
spec 3307 3277 3308
spec 3366 3279 3367
subst 3284 3286 3125 3363 3368
* 3278 599
* 3282 1006
= 3371 3364
refl 3370
law 3373
subst 3372 599 3279 3314 3374
* 1 1006
= 2881 3376
= 2880 1
* 3279 3279
* 1023 1023
= 3380 1
* 127 3327
* 142 3329
= 3383 474
refl 3382
law 3385
subst 3384 3327 3277 3345 3386
spec 3303 3279 3309
subst 3381 3382 3278 3387 3388
* 3279 599
* 1023 1006
= 3391 3301
refl 3390
law 3393
subst 3392 599 3279 3314 3394
= 2880 3376
refl 2874
law 3397
subst 3396 599 3279 3314 3398
subst 3378 3390 3379 3395 3399
subst 3378 3379 3278 3389 3400
refl 2875
law 3402
subst 3377 2874 3278 3401 3403
subst 3276 3370 3280 3375 3404
subst 3276 3280 3125 3369 3405
refl 2878
law 3407
subst 3275 2875 3125 3406 3408
subst 2885 3137 3128 3273 3409
subst 2885 3128 3126 3136 3410
subst 3127 2878 3126 3411 3408
* 127 1027
+ 2910 3413
* 3414 2901
+ 3413 2901
* 3416 2911
= 3417 1
* 2910 2901
* 3413 2901
+ 3419 3420
* 3413 2911
* 2901 2911
+ 3422 3423
= 3424 1
+ 3122 3420
* 127 2911
* 127 3427
* 127 3428
+ 3429 3423
+ 3429 1
= 3430 3431
= 3423 1
* 1027 2901
* 127 3434
* 1020 2911
* 142 3436
= 3437 474
* 1020 1
* 142 474
= 3439 3440
spec 3307 127 3308
spec 3441 2901 3442
refl 3435
law 3444
subst 3438 3434 3124 3443 3445
* 2901 1
* 142 3439
= 3447 3448
spec 3307 1027 3308
spec 3449 2901 3450
subst 3433 3435 3125 3446 3451
refl 3426
law 3453
subst 3432 3420 3125 3452 3454
+ 1 3423
= 3424 3456
= 3422 1
* 1028 2901
* 17 3459
* 1027 2911
* 127 3461
= 3462 321
* 1027 1
* 127 321
= 3464 3465
spec 3171 17 3172
spec 3466 2901 3467
refl 3460
law 3469
subst 3463 3459 3121 3468 3470
* 3413 1
* 127 3464
= 3472 3473
spec 3171 1028 3172
spec 3474 2901 3475
subst 3458 3460 3122 3471 3476
refl 3421
law 3478
subst 3457 3419 3122 3477 3479
subst 3425 3426 3126 3455 3480
* 3416 1
+ 3472 3447
= 3482 3483
+ 2901 5
* 3485 1
+ 3447 59
= 3486 3487
all 3488
spec 80 2910 2084
spec 3489 3413 3490
spec 3484 2901 3491
subst 3418 3421 3126 3481 3492
* 3414 2791
* 3416 2859
= 3495 3482
refl 3494
law 3497
subst 3496 2791 2901 2950 3498
= 2872 2954
= 2853 1
+ 3413 2910
+ 2901 1
+ 1 2901
= 3503 3504
spec 15 3413 2084
spec 3505 2910 3506
+ 3413 1730
+ 2901 2581
= 3509 3503
spec 3466 17 3467
refl 3508
law 3512
subst 3510 1730 2910 3511 3513
+ 1 2581
= 2853 3515
spec 3441 127 3442
refl 2582
law 3518
subst 3516 2581 3413 3517 3519
subst 3501 3508 3502 3514 3520
subst 3501 3502 3414 3507 3521
* 2582 2791
refl 3523
law 3524
subst 3500 2582 3414 3522 3525
subst 2873 3494 3415 3499 3526
subst 2873 3415 3126 3493 3527
subst 2873 3126 2878 3412 3528
subst 2873 2878 2879 3119 3529
subst 2871 2791 208 2084 3530
mp 2852 2868 3531
mp 2849 2084 3532
intro 3533
gen 3534
mp 2794 2848 3535
intro 3536
dne 3537
subst 2583 1674 2248 2790 3538
+ 2908 2910
= 1 2582
+ 2910 2908
+ 3413 1
+ 1 3413
= 3543 3544
spec 15 2910 2084
spec 3545 2908 3546
+ 2910 844
= 3508 3543
refl 3548
law 3550
subst 3549 844 2908 2956 3551
+ 1 1730
= 2582 3553
refl 2068
law 3555
subst 3554 1730 2910 3511 3556
subst 2583 3548 3542 3552 3557
subst 2583 3542 3540 3547 3558
subst 3541 2068 3540 3559 3556
+ 3540 0
add0 3540
law 3562
+ 3540 2236
+ 3414 2578
+ 3414 1
= 3565 3566
= 2578 1
+ 0 2235
+ 0 2577
= 3570 2
= 2577 1
= 2577 64
refl 2235
law 3574
subst 3573 2234 0 2648 3575
subst 3572 48 0 2493 3576
refl 3569
law 3578
subst 3571 2235 0 3577 3579
+ 1 2577
= 2578 3581
= 2575 1
* 863 0
mul0 863
law 3585
= 2575 2233
refl 2232
law 3588
subst 3587 2231 863 2618 3589
subst 3583 3584 0 3586 3590
refl 2236
law 3592
subst 3582 2232 0 3591 3593
subst 3568 3569 2631 3580 3594
subst 3568 2631 0 2633 3595
refl 3564
law 3597
subst 3567 2236 0 3596 3598
+ 1 2578
= 2579 3600
= 2297 1
+ 2910 2229
+ 3413 2222
= 3604 3543
= 2222 1
+ 2908 0
add0 2908
law 3608
+ 2908 2228
+ 2910 2221
+ 2910 1
= 3611 3612
= 2221 1
= 2221 2233
refl 2228
law 3616
subst 3615 2227 0 2711 3617
subst 3614 1143 0 2614 3618
refl 3610
law 3620
subst 3613 2228 0 3619 3621
+ 1 2221
= 2222 3623
= 2217 1
= 2217 2696
refl 2224
law 3627
subst 3626 2223 843 2684 3628
subst 3625 844 2908 2956 3629
refl 2229
law 3631
subst 3624 2224 2908 3630 3632
subst 3606 3610 3607 3622 3633
subst 3606 3607 2908 3609 3634
refl 3603
law 3636
subst 3605 2229 2908 3635 3637
+ 1 2222
= 2297 3639
= 2296 1
+ 2910 0
add0 2910
law 3643
+ 3413 2295
= 3645 3543
= 2295 1
= 2295 2233
refl 2221
law 3649
subst 3648 2220 0 2769 3650
subst 3647 1143 0 2614 3651
refl 3611
law 3653
subst 3646 2221 0 3652 3654
+ 1 2295
= 2296 3656
= 2292 1
= 2292 2755
refl 2217
law 3660
subst 3659 2216 1028 2743 3661
subst 3658 1730 2910 3511 3662
refl 2222
law 3664
subst 3657 2217 2910 3663 3665
subst 3641 3611 3642 3655 3666
subst 3641 3642 2910 3644 3667
refl 2230
law 3669
subst 3640 2222 2910 3668 3670
subst 3602 3603 3542 3638 3671
subst 3602 3542 3540 3547 3672
refl 2237
law 3674
subst 3601 2230 3540 3673 3675
subst 2580 3564 3561 3599 3676
subst 2580 3561 3540 3563 3677
subst 2580 3540 2068 3560 3678
subst 2580 2068 2248 3539 3679
mp 2249 2573 3680
intro 3681
= 1881 1577
imp 3683 89
all 3684
imp 3685 89
= 1881 994
imp 3687 89
all 3688
imp 3689 89
= 59 1916
imp 3691 89
all 3692
imp 3693 89
imp 1581 1602
imp 3694 3695
all 3696
imp 3697 89
imp 3690 3698
imp 3699 89
imp 3700 89
imp 3686 3701
imp 3702 89
= 441 730
imp 3704 89
all 3705
imp 3706 89
imp 1602 1582
all 3708
imp 3709 89
imp 1576 3710
imp 3711 89
imp 3712 89
imp 3707 3713
imp 3714 89
= 599 994
= 161 989
imp 377 771
imp 512 3718
all 3719
imp 1595 3720
imp 3717 3721
imp 3716 3722
imp 2828 3723
imp 3715 3724
imp 3703 3725
= 1008 1916
imp 3727 89
all 3728
imp 3729 89
= 1008 1577
imp 3731 89
all 3732
imp 3733 89
v n11
= 59 3735
imp 3736 89
all 3737
imp 3738 89
imp 3694 998
imp 3739 3740
all 3741
imp 3742 89
imp 3734 3743
imp 3744 89
imp 3745 89
imp 3730 3746
imp 3747 89
= 1881 989
imp 3749 89
all 3750
imp 3751 89
imp 998 3695
all 3753
imp 3754 89
imp 3690 3755
imp 3756 89
imp 3757 89
imp 3752 3758
imp 3759 89
= 265 730
imp 3761 89
all 3762
imp 3763 89
= 1006 1577
= 439 994
imp 734 772
all 3767
imp 1573 3768
imp 3766 3769
imp 3765 3770
imp 3764 3771
imp 3760 3772
imp 3748 3773
all 3774
= 1490 3735
imp 3776 89
all 3777
imp 3778 89
= 1490 1916
imp 3780 89
all 3781
imp 3782 89
v n12
= 59 3784
imp 3785 89
all 3786
imp 3787 89
imp 3739 1581
imp 3788 3789
all 3790
imp 3791 89
imp 3783 3792
imp 3793 89
imp 3794 89
imp 3779 3795
imp 3796 89
= 1008 994
imp 3798 89
all 3799
imp 3800 89
imp 1581 3740
all 3802
imp 3803 89
imp 3734 3804
imp 3805 89
imp 3806 89
imp 3801 3807
imp 3808 89
= 265 989
imp 3810 89
all 3811
imp 3812 89
* 730 17
= 3814 1916
= 1523 1577
imp 3687 1615
imp 3816 3817
imp 3815 3818
imp 3813 3819
imp 3809 3820
imp 3797 3821
all 3822
all 3823
* 1577 1
= 3825 3784
imp 3826 89
all 3827
imp 3828 89
= 3825 3735
imp 3830 89
all 3831
imp 3832 89
v n13
= 59 3834
imp 3835 89
all 3836
imp 3837 89
imp 3788 3694
imp 3838 3839
all 3840
imp 3841 89
imp 3833 3842
imp 3843 89
imp 3844 89
imp 3829 3845
imp 3846 89
= 474 1577
imp 3848 89
all 3849
imp 3850 89
= 474 1916
imp 3852 89
all 3853
imp 3854 89
imp 3739 512
imp 3694 3856
all 3857
imp 3858 89
imp 3855 3859
imp 3860 89
imp 3861 89
imp 3851 3862
imp 3863 89
= 541 3735
= 163 1916
= 321 1577
imp 3867 1615
imp 3866 3868
imp 3865 3869
imp 658 3870
imp 3864 3871
imp 3847 3872
all 3873
all 3874
all 3875
= 441 3834
imp 3877 89
all 3878
imp 3879 89
= 441 3784
imp 3881 89
all 3882
imp 3883 89
v n14
= 59 3885
imp 3886 89
all 3887
imp 3888 89
imp 3838 734
imp 3889 3890
all 3891
imp 3892 89
imp 3884 3893
imp 3894 89
imp 3895 89
imp 3880 3896
imp 3897 89
= 474 3735
imp 3899 89
all 3900
imp 3901 89
imp 3788 512
imp 734 3903
all 3904
imp 3905 89
imp 3902 3906
imp 3907 89
imp 3908 89
imp 1594 3909
imp 3910 89
= 541 3784
= 163 3735
= 321 1916
imp 3914 1615
imp 3913 3915
imp 3912 3916
imp 658 3917
imp 3911 3918
imp 3898 3919
all 3920
all 3921
all 3922
all 3923
= 441 3885
imp 3925 89
all 3926
imp 3927 89
v n15
= 59 3929
imp 3930 89
all 3931
imp 3932 89
imp 3889 734
imp 3933 3934
all 3935
imp 3936 89
imp 3880 3937
imp 3938 89
imp 3939 89
imp 3928 3940
imp 3941 89
= 541 3834
= 163 3784
imp 3944 1616
imp 3943 3945
imp 658 3946
imp 1611 3947
imp 3942 3948
all 3949
all 3950
all 3951
all 3952
all 3953
= 441 3929
imp 3955 89
all 3956
imp 3957 89
v n16
= 59 3959
imp 3960 89
all 3961
imp 3962 89
imp 3963 1582
all 3964
imp 3965 89
imp 1576 3966
imp 3967 89
imp 3968 89
imp 3958 3969
imp 3970 89
= 541 3885
imp 3972 1617
imp 658 3973
imp 1611 3974
imp 3971 3975
all 3976
all 3977
all 3978
all 3979
all 3980
all 3981
spec 1628 989 2084
spec 3982 730 3983
spec 3954 438 3984
spec 3924 142 3985
spec 3876 127 3986
spec 3824 17 3987
spec 3775 5 3988
spec 3726 1 3989
mp 1590 3990 2084
mp 1611 3991 2084
mp 658 3992 2084
mp 1612 3993 2084
mp 1613 3994 2084
mp 722 3995 2084
mp 1615 3682 3996
mp 89 2084 3997
intro 3998
gen 3999
mp 724 2215 4000
intro 4001
dne 4002
mp 89 2084 4003
intro 4004
gen 4005
mp 2116 2199 4006
intro 4007
dne 4008
mp 89 2084 4009
intro 4010
gen 4011
mp 511 2144 4012
intro 4013
dne 4014
intro 4015
imp 2804 269
imp 112 4017
spec 225 0 2084
spec 4018 1 4019
spec 112 1 2084
mp 112 4020 4021
= 48 127
imp 4023 89
all 4024
imp 4025 89
spec 1078 17 2084
mp 392 2084 2084
intro 4028
intro 4029
mp 394 2084 4030
intro 4031
dne 4032
mp 373 2084 2084
intro 4034
intro 4035
mp 391 4033 4036
intro 4037
dne 4038
subst 377 1 0 2084 4039
mp 4026 4027 4040
mp 314 2084 4041
intro 4042
refl 0
law 4044
subst 206 0 1 2084 4045
mp 206 4043 4046
intro 4047
mp 2804 4022 4048
mp 269 4016 4049
mp 89 2084 4050
intro 4051
gen 4052
mp 2111 2113 4053
intro 4054
dne 4055
mp 89 2084 4056
intro 4057
gen 4058
mp 2096 2109 4059
intro 4060
dne 4061
intro 4062
intro 4063
intro 4064
intro 4065
gen 4066
gen 4067
gen 4068
intro 4069
mp 2077 2094 4070
intro 4071
+ 1034 1381
+ 1042 1373
= 4073 4074
+ 5 17
* 2036 4076
= 1394 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
* 730 438
= 4083 0
= 599 0
* 1334 1339
* 4086 18
= 1394 4087
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
+ 2414 1019
* 4093 730
* 438 730
+ 4095 4083
* 4096 438
+ 4094 4097
+ 1020 1027
* 4099 142
+ 3279 599
* 4101 127
+ 4100 4102
+ 4098 4103
+ 4104 871
* 4096 730
* 4093 438
+ 4106 4107
* 4101 142
* 4099 127
+ 4109 4110
+ 4108 4111
+ 4112 868
= 4105 4113
imp 4114 89
imp 4092 4115
imp 99 4116
imp 4085 4117
imp 4084 4118
* 989 730
= 4120 0
+ 994 989
* 4122 1009
* 4123 18
= 1394 4124
imp 4125 89
all 4126
imp 4127 89
imp 4128 89
+ 2453 2414
* 4130 989
* 730 989
+ 4132 4120
* 4133 730
+ 4131 4134
+ 4135 1026
+ 4136 871
* 4133 989
* 4130 730
+ 4138 4139
+ 4140 1038
+ 4141 868
= 4137 4142
imp 4143 89
imp 4129 4144
imp 99 4145
imp 1007 4146
imp 4121 4147
all 4148
* 994 989
= 4150 0
= 3814 0
+ 1577 994
* 4153 1928
* 4154 18
= 1394 4155
imp 4156 89
all 4157
imp 4158 89
imp 4159 89
+ 2886 2453
* 4161 994
* 989 994
+ 4163 4150
* 4164 989
+ 4162 4165
+ 2414 1028
* 4167 730
* 17 730
+ 4169 3814
* 4170 17
+ 4168 4171
+ 4166 4172
+ 4173 871
* 4164 994
* 4161 989
+ 4175 4176
* 4170 730
* 4167 17
+ 4178 4179
+ 4177 4180
+ 4181 868
= 4174 4182
imp 4183 89
imp 4160 4184
imp 99 4185
imp 4152 4186
imp 4151 4187
all 4188
all 4189
* 1577 994
= 4191 0
+ 1916 1577
* 4193 1014
* 4194 18
= 1394 4195
imp 4196 89
all 4197
imp 4198 89
imp 4199 89
+ 2890 2886
* 4201 1577
* 994 1577
+ 4203 4191
* 4204 994
+ 4202 4205
+ 4206 1033
+ 4207 871
* 4204 1577
* 4201 994
+ 4209 4210
+ 4211 1041
+ 4212 868
= 4208 4213
imp 4214 89
imp 4200 4215
imp 99 4216
imp 980 4217
imp 4192 4218
all 4219
all 4220
all 4221
* 1916 142
= 4223 0
+ 3735 438
* 4225 1014
* 4226 18
= 1394 4227
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
* 1916 1916
+ 4233 1020
* 4234 1916
* 142 1916
+ 4236 4223
* 4237 142
+ 4235 4238
+ 4239 1033
+ 4240 871
* 4237 1916
* 4234 142
+ 4242 4243
+ 4244 1041
+ 4245 868
= 4241 4246
imp 4247 89
imp 4232 4248
imp 99 4249
imp 980 4250
imp 4224 4251
all 4252
all 4253
all 4254
all 4255
spec 2051 438 2084
spec 4256 142 4257
spec 4222 127 4258
spec 4190 17 4259
spec 4149 1 4260
spec 4119 5 4261
mp 1007 4262 2084
mp 980 4263 2084
= 70 0
= 2696 0
imp 4265 4266
spec 978 5 2084
spec 4267 1 4268
mp 99 4269 2084
mp 976 4264 4270
* 4086 5
= 1394 4272
imp 4273 89
all 4274
imp 4275 89
imp 4276 89
= 25 42
spec 15 5 2084
spec 4278 1 4279
subst 4277 8 13 4280 2084
mp 4082 4271 4281
* 5 17
+ 69 4283
* 4284 5
+ 843 1028
* 4286 17
+ 4285 4287
+ 4104 4288
= 4289 1
+ 1028 843
* 4291 17
+ 4283 69
* 4293 5
+ 4292 4294
+ 4104 4295
= 4296 1
* 4293 17
* 4291 5
+ 4298 4299
+ 4112 4300
= 4301 1
* 1 843
* 17 1027
+ 3281 3281
+ 3281 4305
+ 2901 4306
+ 4304 4307
+ 4304 4308
+ 4304 4309
+ 2910 4310
+ 4303 4311
+ 4303 4312
+ 4303 4313
+ 2585 4314
* 4286 5
* 4284 17
+ 4316 4317
+ 4112 4318
= 1 4319
= 4319 1
+ 4303 4303
+ 4303 4322
+ 2585 4323
+ 4311 4324
* 438 2414
+ 4326 4326
+ 4326 4327
+ 2911 4328
+ 3277 4329
+ 3277 4330
+ 3277 4331
+ 3413 4332
* 5 1028
+ 4334 4334
+ 4334 4335
+ 2908 4336
+ 4333 4337
= 4338 1
+ 4303 4310
+ 4303 4340
+ 4303 4341
+ 2585 4342
+ 2910 4343
+ 4334 4332
+ 4334 4345
+ 4334 4346
+ 2908 4347
+ 3413 4348
= 4349 1
+ 2910 4342
+ 2585 4351
+ 3413 4347
+ 2908 4353
+ 2908 1
= 4354 4355
= 4353 1
+ 2910 4341
+ 4303 4358
+ 3413 4346
+ 4334 4360
+ 4334 1
= 4361 4362
= 4360 1
+ 2910 4340
+ 4303 4365
+ 3413 4345
+ 4334 4367
= 4368 4362
+ 3413 4362
+ 4334 3543
= 4370 4371
+ 2901 8
+ 5 3503
= 4373 4374
all 4375
spec 34 2910 2084
spec 4376 4303 4377
spec 4372 4310 4378
refl 4366
law 4380
subst 4369 4365 4312 4379 4381
spec 4372 4340 4378
subst 4364 4366 4313 4382 4383
refl 4359
law 4385
subst 4363 4358 4313 4384 4386
spec 4372 4341 4378
subst 4357 4359 4314 4387 4388
refl 4352
law 4390
subst 4356 4351 4314 4389 4391
+ 3413 4355
+ 2908 3543
= 4393 4394
spec 4376 2585 4377
spec 4395 4342 4396
subst 4350 4352 4315 4392 4397
+ 4310 4324
+ 2910 4399
+ 4332 4337
+ 3413 4401
= 4402 3543
= 4401 1
+ 4303 4309
+ 4303 4405
+ 4303 4406
+ 2585 4407
+ 4304 4408
+ 4334 4331
+ 4334 4410
+ 4334 4411
+ 2908 4412
+ 3277 4413
= 4414 1
+ 4304 4407
+ 2585 4416
+ 3277 4412
+ 2908 4418
= 4419 4355
= 4418 1
+ 4304 4406
+ 4303 4422
+ 3277 4411
+ 4334 4424
= 4425 4362
= 4424 1
+ 4304 4405
+ 4303 4428
+ 3277 4410
+ 4334 4430
= 4431 4362
+ 3277 4362
+ 3277 1
+ 4334 4434
= 4433 4435
+ 3281 8
+ 3281 1
+ 5 4438
= 4437 4439
all 4440
spec 34 4304 2084
spec 4441 4303 4442
spec 4436 4309 4443
refl 4429
law 4445
subst 4432 4428 4340 4444 4446
spec 4436 4405 4443
subst 4427 4429 4341 4447 4448
refl 4423
law 4450
subst 4426 4422 4341 4449 4451
spec 4436 4406 4443
subst 4421 4423 4342 4452 4453
refl 4417
law 4455
subst 4420 4416 4342 4454 4456
+ 3277 4355
+ 2908 4434
= 4458 4459
spec 4441 2585 4442
spec 4460 4407 4461
subst 4415 4417 4343 4457 4462
+ 4309 4324
+ 4304 4464
+ 4331 4337
+ 3277 4466
= 4467 4434
= 4466 1
+ 4303 4308
+ 4303 4470
+ 4303 4471
+ 2585 4472
+ 4304 4473
+ 4334 4330
+ 4334 4475
+ 4334 4476
+ 2908 4477
+ 3277 4478
= 4479 1
+ 4304 4472
+ 2585 4481
+ 3277 4477
+ 2908 4483
= 4484 4355
= 4483 1
+ 4304 4471
+ 4303 4487
+ 3277 4476
+ 4334 4489
= 4490 4362
= 4489 1
+ 4304 4470
+ 4303 4493
+ 3277 4475
+ 4334 4495
= 4496 4362
spec 4436 4308 4443
refl 4494
law 4499
subst 4497 4493 4405 4498 4500
spec 4436 4470 4443
subst 4492 4494 4406 4501 4502
refl 4488
law 4504
subst 4491 4487 4406 4503 4505
spec 4436 4471 4443
subst 4486 4488 4407 4506 4507
refl 4482
law 4509
subst 4485 4481 4407 4508 4510
spec 4460 4472 4461
subst 4480 4482 4408 4511 4512
+ 4308 4324
+ 4304 4514
+ 4330 4337
+ 3277 4516
= 4517 4434
= 4516 1
+ 4303 4307
+ 4303 4520
+ 4303 4521
+ 2585 4522
+ 4304 4523
+ 4334 4329
+ 4334 4525
+ 4334 4526
+ 2908 4527
+ 3277 4528
= 4529 1
+ 4304 4522
+ 2585 4531
+ 3277 4527
+ 2908 4533
= 4534 4355
= 4533 1
+ 4304 4521
+ 4303 4537
+ 3277 4526
+ 4334 4539
= 4540 4362
= 4539 1
+ 4304 4520
+ 4303 4543
+ 3277 4525
+ 4334 4545
= 4546 4362
spec 4436 4307 4443
refl 4544
law 4549
subst 4547 4543 4470 4548 4550
spec 4436 4520 4443
subst 4542 4544 4471 4551 4552
refl 4538
law 4554
subst 4541 4537 4471 4553 4555
spec 4436 4521 4443
subst 4536 4538 4472 4556 4557
refl 4532
law 4559
subst 4535 4531 4472 4558 4560
spec 4460 4522 4461
subst 4530 4532 4473 4561 4562
+ 4307 4324
+ 4304 4564
+ 4329 4337
+ 3277 4566
= 4567 4434
= 4566 1
+ 4303 4306
+ 4303 4570
+ 4303 4571
+ 2585 4572
+ 2901 4573
+ 4334 4328
+ 4334 4575
+ 4334 4576
+ 2908 4577
+ 2911 4578
= 4579 1
+ 2901 4572
+ 2585 4581
+ 2911 4577
+ 2908 4583
= 4584 4355
= 4583 1
+ 2901 4571
+ 4303 4587
+ 2911 4576
+ 4334 4589
= 4590 4362
= 4589 1
+ 2901 4570
+ 4303 4593
+ 2911 4575
+ 4334 4595
= 4596 4362
+ 2911 4362
+ 2911 1
+ 4334 4599
= 4598 4600
* 730 2414
+ 4602 8
+ 4602 1
+ 5 4604
= 4603 4605
all 4606
spec 34 2901 2084
spec 4607 4303 4608
spec 4601 4306 4609
refl 4594
law 4611
subst 4597 4593 4520 4610 4612
spec 4601 4570 4609
subst 4592 4594 4521 4613 4614
refl 4588
law 4616
subst 4591 4587 4521 4615 4617
spec 4601 4571 4609
subst 4586 4588 4522 4618 4619
refl 4582
law 4621
subst 4585 4581 4522 4620 4622
+ 2911 4355
+ 2908 4599
= 4624 4625
spec 4607 2585 4608
spec 4626 4572 4627
subst 4580 4582 4523 4623 4628
+ 4306 4324
+ 2901 4630
+ 4328 4337
+ 2911 4632
= 4633 4599
= 4632 1
+ 4303 4305
+ 4303 4636
+ 4303 4637
+ 2585 4638
+ 3281 4639
+ 4334 4327
+ 4334 4641
+ 4334 4642
+ 2908 4643
+ 4326 4644
= 4645 1
+ 3281 4638
+ 2585 4647
+ 4326 4643
+ 2908 4649
= 4650 4355
= 4649 1
+ 3281 4637
+ 4303 4653
+ 4326 4642
+ 4334 4655
= 4656 4362
= 4655 1
+ 3281 4636
+ 4303 4659
+ 4326 4641
+ 4334 4661
= 4662 4362
+ 4326 4362
+ 4326 1
+ 4334 4665
= 4664 4666
* 730 2453
+ 4668 8
+ 4668 1
+ 5 4670
= 4669 4671
all 4672
spec 34 3281 2084
spec 4673 4303 4674
spec 4667 4305 4675
refl 4660
law 4677
subst 4663 4659 4570 4676 4678
spec 4667 4636 4675
subst 4658 4660 4571 4679 4680
refl 4654
law 4682
subst 4657 4653 4571 4681 4683
spec 4667 4637 4675
subst 4652 4654 4572 4684 4685
refl 4648
law 4687
subst 4651 4647 4572 4686 4688
+ 4326 4355
+ 2908 4665
= 4690 4691
spec 4673 2585 4674
spec 4692 4638 4693
subst 4646 4648 4573 4689 4694
+ 4305 4324
+ 3281 4696
+ 4327 4337
+ 4326 4698
= 4699 4665
= 4698 1
+ 4303 3281
+ 4303 4702
+ 4303 4703
+ 2585 4704
+ 3281 4705
+ 4334 4326
+ 4334 4707
+ 4334 4708
+ 2908 4709
+ 4326 4710
= 4711 1
+ 3281 4704
+ 2585 4713
+ 4326 4709
+ 2908 4715
= 4716 4355
= 4715 1
+ 3281 4703
+ 4303 4719
+ 4326 4708
+ 4334 4721
= 4722 4362
= 4721 1
+ 3281 4702
+ 4303 4725
+ 4326 4707
+ 4334 4727
= 4728 4362
spec 4667 3281 4675
refl 4726
law 4731
subst 4729 4725 4636 4730 4732
spec 4667 4702 4675
subst 4724 4726 4637 4733 4734
refl 4720
law 4736
subst 4723 4719 4637 4735 4737
spec 4667 4703 4675
subst 4718 4720 4638 4738 4739
refl 4714
law 4741
subst 4717 4713 4638 4740 4742
spec 4692 4704 4693
subst 4712 4714 4639 4743 4744
+ 3281 4324
+ 3281 4746
+ 4326 4337
+ 4326 4748
= 4749 4665
= 4748 1
+ 3281 4323
+ 2585 4752
+ 4326 4336
+ 2908 4754
= 4755 4355
= 4754 1
+ 3281 4322
+ 4303 4758
+ 4326 4335
+ 4334 4760
= 4761 4362
= 4760 1
+ 3281 4303
+ 4303 4764
+ 4326 4334
+ 4334 4766
= 4767 4362
+ 1 4326
= 4665 4769
spec 15 3281 2084
spec 4770 4303 4771
refl 4765
law 4773
subst 4768 4764 4702 4772 4774
spec 4667 4303 4675
subst 4763 4765 4703 4775 4776
refl 4759
law 4778
subst 4762 4758 4703 4777 4779
spec 4667 4322 4675
subst 4757 4759 4704 4780 4781
refl 4753
law 4783
subst 4756 4752 4704 4782 4784
spec 4692 4323 4693
subst 4751 4753 4705 4785 4786
refl 4747
law 4788
subst 4750 4746 4705 4787 4789
+ 4327 1
+ 4326 4665
= 4791 4792
+ 4668 5
+ 4794 1
= 4795 4669
all 4796
spec 23 3281 2084
spec 4797 3281 4798
spec 4793 4324 4799
subst 4701 4747 4706 4790 4800
subst 4701 4706 4639 4745 4801
refl 4697
law 4803
subst 4700 4696 4639 4802 4804
+ 4328 1
+ 4326 4791
= 4806 4807
spec 4797 4305 4798
spec 4808 4324 4809
subst 4635 4697 4640 4805 4810
subst 4635 4640 4573 4695 4811
refl 4631
law 4813
subst 4634 4630 4573 4812 4814
+ 4329 1
+ 2911 4806
= 4816 4817
+ 4602 5
+ 4819 1
= 4820 4603
all 4821
spec 23 2901 2084
spec 4822 4306 4823
spec 4818 4324 4824
subst 4569 4631 4574 4815 4825
subst 4569 4574 4523 4629 4826
refl 4565
law 4828
subst 4568 4564 4523 4827 4829
+ 4330 1
+ 3277 4816
= 4831 4832
+ 3281 5
+ 4834 1
= 4835 4437
all 4836
spec 23 4304 2084
spec 4837 4307 4838
spec 4833 4324 4839
subst 4519 4565 4524 4830 4840
subst 4519 4524 4473 4563 4841
refl 4515
law 4843
subst 4518 4514 4473 4842 4844
+ 4331 1
+ 3277 4831
= 4846 4847
spec 4837 4308 4838
spec 4848 4324 4849
subst 4469 4515 4474 4845 4850
subst 4469 4474 4408 4513 4851
refl 4465
law 4853
subst 4468 4464 4408 4852 4854
+ 4332 1
+ 3277 4846
= 4856 4857
spec 4837 4309 4838
spec 4858 4324 4859
subst 4404 4465 4409 4855 4860
subst 4404 4409 4343 4463 4861
refl 4400
law 4863
subst 4403 4399 4343 4862 4864
+ 4333 1
+ 3413 4856
= 4866 4867
+ 3485 1
= 4869 4373
all 4870
spec 23 2910 2084
spec 4871 4310 4872
spec 4868 4324 4873
subst 4339 4400 4344 4865 4874
subst 4339 4344 4315 4398 4875
+ 4311 1373
+ 4333 4318
= 4878 4866
= 4318 1
+ 2585 4303
+ 4881 4322
+ 2908 4334
+ 4883 1
+ 2908 4362
= 4884 4885
+ 2910 5
+ 4887 1
+ 2910 8
= 4888 4889
all 4890
spec 23 2585 2084
spec 4891 4303 4892
spec 4886 4322 4893
+ 4881 1372
+ 4883 4317
= 4896 4884
= 4317 1
+ 64 64
* 4899 5
+ 4283 4283
* 4901 17
= 4902 1
* 64 5
+ 4904 4904
* 4283 17
+ 4906 4906
= 4907 1
+ 4303 4904
+ 4334 4906
= 4910 4362
* 4283 1
* 5 70
= 4912 4913
spec 85 5 2604
spec 4914 5 4915
refl 4909
law 4917
subst 4911 4904 4303 4916 4918
+ 1 4906
= 4907 4920
refl 4905
law 4922
subst 4921 4904 4303 4916 4923
subst 4908 4909 4322 4919 4924
* 4901 1
+ 4912 4912
= 4926 4927
+ 754 5
* 4929 1
* 754 1
+ 4931 59
= 4930 4932
all 4933
spec 80 64 2084
spec 4934 64 4935
spec 4928 5 4936
subst 4903 4905 4322 4925 4937
= 4317 2696
+ 1 4283
= 4284 4940
= 70 2696
spec 66 5 2084
spec 4942 1 4943
refl 1371
law 4945
subst 4941 59 64 4944 4946
refl 1372
law 4948
subst 4939 1371 4899 4947 4949
subst 4898 4900 4322 4938 4950
refl 4895
law 4952
subst 4897 1372 4322 4951 4953
+ 1 4317
= 4318 4955
= 4316 1
+ 1674 1668
* 1028 5
+ 844 4959
= 4960 1
+ 2585 1668
+ 2908 4959
= 4963 4355
= 4959 1
* 5 64
* 17 4283
= 4967 1
* 59 5
* 69 17
= 4970 2696
refl 4969
law 4972
subst 4971 59 64 4944 4973
= 1 4970
spec 2925 1 2926
spec 84 5 4976
subst 4975 4969 4966 4977 4973
subst 4968 4969 4904 4974 4978
subst 4968 4904 4303 4916 4979
* 17 69
= 4981 70
refl 2602
law 4983
subst 4982 59 64 4944 4984
spec 2921 1 2927
subst 4965 2602 4966 4985 4986
subst 4965 4966 4303 4980 4987
refl 4962
law 4989
subst 4964 1668 4303 4988 4990
+ 1 4959
= 4960 4992
refl 4958
law 4994
subst 4993 1674 2585 2606 4995
subst 4961 4962 4881 4991 4996
* 4286 1
+ 1668 2919
= 4998 4999
+ 1028 5
* 5001 1
+ 2919 59
= 5002 5003
all 5004
spec 80 863 2084
spec 5005 843 5006
spec 5000 1 5007
subst 4957 4958 4881 4997 5008
refl 1373
law 5010
subst 4956 1370 4881 5009 5011
subst 4880 4895 4882 4954 5012
subst 4880 4882 4324 4894 5013
refl 4877
law 5015
subst 4879 1373 4324 5014 5016
+ 1 4318
= 4319 5018
= 4112 1
+ 4304 4304
+ 4304 5021
+ 2910 5022
+ 4307 5023
+ 3277 3277
+ 3277 5025
+ 3413 5026
+ 4329 5027
= 5028 1
+ 4304 4306
+ 4304 5030
+ 4304 5031
+ 2910 5032
+ 2901 5033
+ 3277 4328
+ 3277 5035
+ 3277 5036
+ 3413 5037
+ 2911 5038
= 5039 1
+ 2901 5032
+ 2910 5041
+ 2911 5037
+ 3413 5043
= 5044 3543
= 5043 1
+ 2901 5031
+ 4304 5047
+ 2911 5036
+ 3277 5049
= 5050 4434
= 5049 1
+ 2901 5030
+ 4304 5053
+ 2911 5035
+ 3277 5055
= 5056 4434
+ 2911 4434
+ 3277 4599
= 5058 5059
spec 4607 4304 4608
spec 5060 4306 5061
refl 5054
law 5063
subst 5057 5053 4308 5062 5064
spec 5060 5030 5061
subst 5052 5054 4309 5065 5066
refl 5048
law 5068
subst 5051 5047 4309 5067 5069
spec 5060 5031 5061
subst 5046 5048 4310 5070 5071
refl 5042
law 5073
subst 5045 5041 4310 5072 5074
+ 2911 3543
+ 3413 4599
= 5076 5077
spec 4607 2910 4608
spec 5078 5032 5079
subst 5040 5042 4311 5075 5080
+ 4306 5023
+ 2901 5082
+ 4328 5027
+ 2911 5084
= 5085 4599
= 5084 1
+ 4304 4305
+ 4304 5088
+ 4304 5089
+ 2910 5090
+ 3281 5091
+ 3277 4327
+ 3277 5093
+ 3277 5094
+ 3413 5095
+ 4326 5096
= 5097 1
+ 3281 5090
+ 2910 5099
+ 4326 5095
+ 3413 5101
= 5102 3543
= 5101 1
+ 3281 5089
+ 4304 5105
+ 4326 5094
+ 3277 5107
= 5108 4434
= 5107 1
+ 3281 5088
+ 4304 5111
+ 4326 5093
+ 3277 5113
= 5114 4434
+ 4326 4434
+ 3277 4665
= 5116 5117
spec 4673 4304 4674
spec 5118 4305 5119
refl 5112
law 5121
subst 5115 5111 5030 5120 5122
spec 5118 5088 5119
subst 5110 5112 5031 5123 5124
refl 5106
law 5126
subst 5109 5105 5031 5125 5127
spec 5118 5089 5119
subst 5104 5106 5032 5128 5129
refl 5100
law 5131
subst 5103 5099 5032 5130 5132
+ 4326 3543
+ 3413 4665
= 5134 5135
spec 4673 2910 4674
spec 5136 5090 5137
subst 5098 5100 5033 5133 5138
+ 4305 5023
+ 3281 5140
+ 4327 5027
+ 4326 5142
= 5143 4665
= 5142 1
+ 4304 3281
+ 4304 5146
+ 4304 5147
+ 2910 5148
+ 3281 5149
+ 3277 4326
+ 3277 5151
+ 3277 5152
+ 3413 5153
+ 4326 5154
= 5155 1
+ 3281 5148
+ 2910 5157
+ 4326 5153
+ 3413 5159
= 5160 3543
= 5159 1
+ 3281 5147
+ 4304 5163
+ 4326 5152
+ 3277 5165
= 5166 4434
= 5165 1
+ 3281 5146
+ 4304 5169
+ 4326 5151
+ 3277 5171
= 5172 4434
spec 5118 3281 5119
refl 5170
law 5175
subst 5173 5169 5088 5174 5176
spec 5118 5146 5119
subst 5168 5170 5089 5177 5178
refl 5164
law 5180
subst 5167 5163 5089 5179 5181
spec 5118 5147 5119
subst 5162 5164 5090 5182 5183
refl 5158
law 5185
subst 5161 5157 5090 5184 5186
spec 5136 5148 5137
subst 5156 5158 5091 5187 5188
+ 3281 5023
+ 3281 5190
+ 4326 5027
+ 4326 5192
= 5193 4665
= 5192 1
+ 3281 5022
+ 2910 5196
+ 4326 5026
+ 3413 5198
= 5199 3543
= 5198 1
+ 3281 5021
+ 4304 5202
+ 4326 5025
+ 3277 5204
= 5205 4434
= 5204 1
+ 3281 4304
+ 4304 5208
+ 4326 3277
+ 3277 5210
= 5211 4434
spec 4770 4304 4771
refl 5209
law 5214
subst 5212 5208 5146 5213 5215
spec 5118 4304 5119
subst 5207 5209 5147 5216 5217
refl 5203
law 5219
subst 5206 5202 5147 5218 5220
spec 5118 5021 5119
subst 5201 5203 5148 5221 5222
refl 5197
law 5224
subst 5200 5196 5148 5223 5225
spec 5136 5022 5137
subst 5195 5197 5149 5226 5227
refl 5191
law 5229
subst 5194 5190 5149 5228 5230
spec 4793 5023 4799
subst 5145 5191 5150 5231 5232
subst 5145 5150 5091 5189 5233
refl 5141
law 5235
subst 5144 5140 5091 5234 5236
spec 4808 5023 4809
subst 5087 5141 5092 5237 5238
subst 5087 5092 5033 5139 5239
refl 5083
law 5241
subst 5086 5082 5033 5240 5242
spec 4818 5023 4824
subst 5029 5083 5034 5243 5244
subst 5029 5034 4311 5081 5245
+ 4307 1041
+ 4329 4111
= 5248 4816
= 4111 1
+ 2910 4304
+ 5021 5251
+ 3413 3277
+ 5025 5253
= 5254 1
+ 2910 5021
+ 4304 5256
+ 3277 3543
+ 3413 4434
= 5258 5259
spec 4441 2910 4442
spec 5260 5021 5261
+ 4304 5251
+ 4304 5263
+ 3277 5253
+ 3277 5265
= 5266 4434
spec 5260 4304 5261
refl 5264
law 5269
subst 5267 5263 5256 5268 5270
+ 5025 1
+ 3277 4434
= 5272 5273
spec 4837 4304 4838
spec 5274 5251 5275
subst 5255 5264 5257 5271 5276
subst 5255 5257 5023 5262 5277
+ 5021 1040
+ 5025 4110
= 5280 5272
= 4110 1
+ 1027 1020
* 5283 127
= 5284 1
* 1027 17
+ 1730 5286
* 1020 127
+ 2581 5288
= 5289 1
+ 2910 5286
+ 3413 5288
= 5292 3543
= 5288 1
* 127 754
= 3327 1
* 754 127
* 3279 1
* 127 474
= 5298 5299
spec 3171 127 3172
spec 5300 127 5301
* 541 127
* 1 142
= 3335 5304
= 474 5304
spec 66 127 2084
spec 5306 17 5307
refl 5303
law 5309
subst 5305 541 754 5308 5310
= 1 3335
* 599 1
* 142 321
= 5313 5314
spec 3307 17 3308
spec 5315 127 5316
subst 5312 5303 5295 5317 5310
subst 5296 5303 5297 5311 5318
subst 5296 5297 4304 5302 5319
* 127 541
* 142 599
= 5322 474
refl 5321
law 5324
subst 5323 541 754 5308 5325
spec 3441 17 3442
subst 5294 5321 5295 5326 5327
subst 5294 5295 4304 5320 5328
refl 5291
law 5330
subst 5293 5286 4304 5329 5331
+ 1 5288
= 5289 5333
refl 5287
law 5335
subst 5334 1730 2910 3511 5336
subst 5290 5291 5251 5332 5337
* 5283 1
+ 3464 3439
= 5339 5340
+ 1020 5
* 5342 1
+ 3439 59
= 5343 5344
all 5345
spec 80 1028 2084
spec 5346 1027 5347
spec 5341 17 5348
subst 5285 5287 5251 5338 5349
= 4110 2755
+ 1020 1
+ 1 1020
= 5352 5353
spec 15 1027 2084
spec 5354 1028 5355
refl 1040
law 5357
subst 5351 1029 1364 5356 5358
subst 5282 1365 5251 5350 5359
refl 5279
law 5361
subst 5281 1040 5251 5360 5362
+ 1 4110
= 4111 5364
= 4109 1
+ 754 754
* 5367 127
+ 3279 3279
* 5369 142
= 5370 1
+ 5297 5297
+ 3333 3333
= 5373 1
+ 4304 5297
+ 3277 3333
= 5376 4434
refl 5375
law 5378
subst 5377 5297 4304 5302 5379
+ 1 3333
= 5373 5381
refl 5372
law 5383
subst 5382 5297 4304 5302 5384
subst 5374 5375 5021 5380 5385
* 5369 1
+ 5298 5298
= 5387 5388
+ 1023 5
* 5390 1
+ 3301 59
= 5391 5392
all 5393
spec 80 754 2084
spec 5394 754 5395
spec 5389 127 5396
subst 5371 5372 5021 5386 5397
= 4109 5304
+ 3279 1
= 4101 5400
refl 1031
law 5402
subst 5401 541 754 5308 5403
refl 1039
law 5405
subst 5399 1031 5367 5404 5406
subst 5366 5368 5021 5398 5407
refl 1041
law 5409
subst 5365 1039 5021 5408 5410
subst 5250 5279 5252 5363 5411
subst 5250 5252 5023 5278 5412
refl 5247
law 5414
subst 5249 1041 5023 5413 5415
+ 1 4111
= 4112 5417
= 4108 1
+ 2901 3281
+ 4305 5420
+ 2911 4326
+ 4327 5422
= 5423 1
+ 2901 4305
+ 3281 5425
+ 4326 4599
+ 2911 4665
= 5427 5428
spec 4673 2901 4674
spec 5429 4305 5430
+ 3281 5420
+ 3281 5432
+ 4326 5422
+ 4326 5434
= 5435 4665
spec 5429 3281 5430
refl 5433
law 5438
subst 5436 5432 5425 5437 5439
spec 4793 5420 4799
subst 5424 5433 5426 5440 5441
subst 5424 5426 4307 5431 5442
+ 4305 1037
+ 4327 4107
= 5445 4791
= 4107 1
+ 1020 1019
* 5448 142
+ 1019 2414
* 5450 438
= 5451 1
* 1019 142
+ 2791 5453
* 2414 438
+ 2859 5455
= 5456 1
+ 2901 5453
+ 2911 5455
= 5459 4599
= 5455 1
* 730 4095
= 5462 1
* 1023 438
* 4095 1
* 438 1881
= 5465 5466
spec 2947 438 2948
spec 5467 438 5468
* 4083 730
* 1 730
= 5470 5471
= 1881 5471
spec 66 438 2084
spec 5473 142 5474
refl 3336
law 5476
subst 5472 1006 1023 5475 5477
= 1 5470
* 4083 1
* 730 441
= 5480 5481
* 1501 1
* 989 59
= 5483 5484
all 5485
spec 86 438 2084
spec 5486 142 5487
spec 5482 438 5488
subst 5479 3336 3329 5489 5477
subst 5463 3336 5464 5478 5490
subst 5463 5464 3281 5469 5491
* 438 1006
* 730 4083
= 5494 1881
refl 5493
law 5496
subst 5495 1006 1023 5475 5497
* 2414 1
* 730 1881
= 5499 5500
spec 5486 438 5487
spec 5501 142 5502
subst 5461 5493 3329 5498 5503
subst 5461 3329 3281 5492 5504
refl 5458
law 5506
subst 5460 5453 3281 5505 5507
+ 1 5455
= 5456 5509
refl 5454
law 5511
subst 5510 2791 2901 2950 5512
subst 5457 5458 5420 5508 5513
* 5450 1
+ 2941 5499
= 5515 5516
+ 2414 5
* 5518 1
+ 5499 59
= 5519 5520
all 5521
spec 80 1020 2084
spec 5522 1019 5523
spec 5517 142 5524
subst 5452 5454 5420 5514 5525
= 4107 2996
+ 2414 1
+ 1 2414
= 5528 5529
spec 15 1019 2084
spec 5530 1020 5531
refl 1037
law 5533
subst 5527 1021 5448 5532 5534
subst 5447 5449 5420 5526 5535
refl 5444
law 5537
subst 5446 1037 5420 5536 5538
+ 1 4107
= 4108 5540
= 4106 1
+ 1023 1023
* 5543 438
+ 4095 4095
* 5545 730
= 5546 1
+ 5464 5464
* 4095 730
+ 5549 5549
= 5550 1
+ 3281 5464
+ 4326 5549
= 5553 4665
refl 5552
law 5555
subst 5554 5464 3281 5469 5556
+ 1 5549
= 5550 5558
refl 5548
law 5560
subst 5559 5464 3281 5469 5561
subst 5551 5552 4305 5557 5562
* 5545 1
+ 5465 5465
= 5564 5565
+ 4132 5
* 5567 1
* 4132 1
+ 5569 59
= 5568 5570
all 5571
spec 80 1023 2084
spec 5572 1023 5573
spec 5566 438 5574
subst 5547 5548 4305 5563 5575
= 4106 5471
+ 4095 1
= 4096 5578
refl 1024
law 5580
subst 5579 1006 1023 5475 5581
refl 1036
law 5583
subst 5577 1024 5543 5582 5584
subst 5542 5544 4305 5576 5585
refl 1038
law 5587
subst 5541 1036 4305 5586 5588
subst 5419 5444 5421 5539 5589
subst 5419 5421 4307 5443 5590
refl 1042
law 5592
subst 5418 1038 4307 5591 5593
subst 5020 5247 5024 5416 5594
subst 5020 5024 4311 5246 5595
refl 4074
law 5597
subst 5019 1042 4311 5596 5598
subst 4321 4877 4325 5017 5599
subst 4321 4325 4315 4876 5600
subst 4320 4074 4315 5601 5598
+ 4311 871
+ 4333 4300
= 5604 4866
= 4300 1
+ 4322 4881
+ 4335 4883
= 5608 1
+ 2585 4322
+ 4303 5610
+ 4334 4355
= 5612 4885
+ 4304 8
+ 4304 1
+ 5 5615
= 5614 5616
all 5617
spec 34 4303 2084
spec 5618 2585 5619
spec 5613 4322 5620
+ 4303 4881
+ 4303 5622
+ 4334 4883
+ 4334 5624
= 5625 4362
spec 5613 4303 5620
refl 5623
law 5628
subst 5626 5622 5610 5627 5629
+ 4335 1
+ 4334 4362
= 5631 5632
+ 4304 5
+ 5634 1
= 5635 5614
all 5636
spec 23 4303 2084
spec 5637 4303 5638
spec 5633 4881 5639
subst 5609 5623 5611 5630 5640
subst 5609 5611 4324 5621 5641
+ 4322 870
+ 4335 4299
= 5644 5631
= 4299 1
= 4299 64
+ 1 1028
= 1254 5648
spec 15 843 2084
spec 5649 863 5650
refl 870
law 5652
subst 5647 864 1369 5651 5653
subst 5646 1370 4881 5009 5654
refl 5643
law 5656
subst 5645 870 4881 5655 5657
+ 1 4299
= 4300 5659
= 4298 1
= 4298 2696
+ 4283 1
= 4293 5663
refl 866
law 5665
subst 5664 59 64 4944 5666
refl 869
law 5668
subst 5662 866 4899 5667 5669
subst 5661 4900 4322 4938 5670
refl 871
law 5672
subst 5660 869 4322 5671 5673
subst 5606 5643 5607 5658 5674
subst 5606 5607 4324 5642 5675
refl 5603
law 5677
subst 5605 871 4324 5676 5678
+ 1 4300
= 4301 5680
refl 1043
law 5682
subst 5681 1042 4311 5596 5683
subst 4302 5603 4325 5679 5684
subst 4302 4325 4315 4876 5685
subst 4302 4315 4074 5602 5686
subst 4297 1043 4074 5687 2084
* 1 64
* 17 754
* 142 1023
+ 5691 2911
+ 5691 5692
+ 5691 5693
+ 3413 5694
+ 5690 5695
+ 5690 5696
+ 5690 5697
+ 2908 5698
+ 5689 5699
+ 5689 5700
+ 5689 5701
= 1 4296
+ 5689 2908
+ 5689 5704
+ 5689 5705
+ 5698 5706
* 127 3279
* 438 4095
+ 5709 4602
+ 5709 5710
+ 5709 5711
+ 2901 5712
+ 5708 5713
+ 5708 5714
+ 5708 5715
* 5 4283
+ 5717 2910
+ 5717 5718
+ 5717 5719
+ 5716 5720
= 5721 1
+ 2908 5697
+ 5689 5723
+ 5689 5724
+ 5689 5725
+ 5690 5726
+ 2910 5715
+ 5717 5728
+ 5717 5729
+ 5717 5730
+ 5708 5731
= 5732 1
+ 5690 5725
+ 5689 5734
+ 5708 5730
+ 5717 5736
+ 5717 1
= 5737 5738
= 5736 1
+ 5690 5724
+ 5689 5741
+ 5708 5729
+ 5717 5743
= 5744 5738
= 5743 1
+ 5690 5723
+ 5689 5747
+ 5708 5728
+ 5717 5749
= 5750 5738
+ 5708 3612
+ 5708 1
+ 2910 5753
= 5752 5754
+ 5691 8
+ 5691 1
+ 5 5757
= 5756 5758
all 5759
spec 34 5690 2084
spec 5760 2908 5761
spec 5755 5697 5762
refl 5748
law 5764
subst 5751 5747 5699 5763 5765
+ 5708 5738
+ 5717 5753
= 5767 5768
spec 5760 5689 5761
spec 5769 5723 5770
subst 5746 5748 5700 5766 5771
refl 5742
law 5773
subst 5745 5741 5700 5772 5774
spec 5769 5724 5770
subst 5740 5742 5701 5775 5776
refl 5735
law 5778
subst 5739 5734 5701 5777 5779
spec 5769 5725 5770
subst 5733 5735 5702 5780 5781
+ 5697 5706
+ 5690 5783
+ 5715 5720
+ 5708 5785
= 5786 5753
= 5785 1
+ 2908 5696
+ 5689 5789
+ 5689 5790
+ 5689 5791
+ 5690 5792
+ 2910 5714
+ 5717 5794
+ 5717 5795
+ 5717 5796
+ 5708 5797
= 5798 1
+ 5690 5791
+ 5689 5800
+ 5708 5796
+ 5717 5802
= 5803 5738
= 5802 1
+ 5690 5790
+ 5689 5806
+ 5708 5795
+ 5717 5808
= 5809 5738
= 5808 1
+ 5690 5789
+ 5689 5812
+ 5708 5794
+ 5717 5814
= 5815 5738
spec 5755 5696 5762
refl 5813
law 5818
subst 5816 5812 5723 5817 5819
spec 5769 5789 5770
subst 5811 5813 5724 5820 5821
refl 5807
law 5823
subst 5810 5806 5724 5822 5824
spec 5769 5790 5770
subst 5805 5807 5725 5825 5826
refl 5801
law 5828
subst 5804 5800 5725 5827 5829
spec 5769 5791 5770
subst 5799 5801 5726 5830 5831
+ 5696 5706
+ 5690 5833
+ 5714 5720
+ 5708 5835
= 5836 5753
= 5835 1
+ 2908 5695
+ 5689 5839
+ 5689 5840
+ 5689 5841
+ 5690 5842
+ 2910 5713
+ 5717 5844
+ 5717 5845
+ 5717 5846
+ 5708 5847
= 5848 1
+ 5690 5841
+ 5689 5850
+ 5708 5846
+ 5717 5852
= 5853 5738
= 5852 1
+ 5690 5840
+ 5689 5856
+ 5708 5845
+ 5717 5858
= 5859 5738
= 5858 1
+ 5690 5839
+ 5689 5862
+ 5708 5844
+ 5717 5864
= 5865 5738
spec 5755 5695 5762
refl 5863
law 5868
subst 5866 5862 5789 5867 5869
spec 5769 5839 5770
subst 5861 5863 5790 5870 5871
refl 5857
law 5873
subst 5860 5856 5790 5872 5874
spec 5769 5840 5770
subst 5855 5857 5791 5875 5876
refl 5851
law 5878
subst 5854 5850 5791 5877 5879
spec 5769 5841 5770
subst 5849 5851 5792 5880 5881
+ 5695 5706
+ 5690 5883
+ 5713 5720
+ 5708 5885
= 5886 5753
= 5885 1
+ 2908 5694
+ 5689 5889
+ 5689 5890
+ 5689 5891
+ 3413 5892
+ 2910 5712
+ 5717 5894
+ 5717 5895
+ 5717 5896
+ 2901 5897
= 5898 1
+ 3413 5891
+ 5689 5900
+ 2901 5896
+ 5717 5902
= 5903 5738
= 5902 1
+ 3413 5890
+ 5689 5906
+ 2901 5895
+ 5717 5908
= 5909 5738
= 5908 1
+ 3413 5889
+ 5689 5912
+ 2901 5894
+ 5717 5914
= 5915 5738
+ 2901 3612
+ 2910 3503
= 5917 5918
+ 2911 8
+ 5 4599
= 5920 5921
all 5922
spec 34 3413 2084
spec 5923 2908 5924
spec 5919 5694 5925
refl 5913
law 5927
subst 5916 5912 5839 5926 5928
+ 2901 5738
+ 5717 3503
= 5930 5931
spec 5923 5689 5924
spec 5932 5889 5933
subst 5911 5913 5840 5929 5934
refl 5907
law 5936
subst 5910 5906 5840 5935 5937
spec 5932 5890 5933
subst 5905 5907 5841 5938 5939
refl 5901
law 5941
subst 5904 5900 5841 5940 5942
spec 5932 5891 5933
subst 5899 5901 5842 5943 5944
+ 5694 5706
+ 3413 5946
+ 5712 5720
+ 2901 5948
= 5949 3503
= 5948 1
+ 2908 5693
+ 5689 5952
+ 5689 5953
+ 5689 5954
+ 5691 5955
+ 2910 5711
+ 5717 5957
+ 5717 5958
+ 5717 5959
+ 5709 5960
= 5961 1
+ 5691 5954
+ 5689 5963
+ 5709 5959
+ 5717 5965
= 5966 5738
= 5965 1
+ 5691 5953
+ 5689 5969
+ 5709 5958
+ 5717 5971
= 5972 5738
= 5971 1
+ 5691 5952
+ 5689 5975
+ 5709 5957
+ 5717 5977
= 5978 5738
+ 5709 3612
+ 5709 1
+ 2910 5981
= 5980 5982
* 730 4132
+ 5984 8
+ 5984 1
+ 5 5986
= 5985 5987
all 5988
spec 34 5691 2084
spec 5989 2908 5990
spec 5983 5693 5991
refl 5976
law 5993
subst 5979 5975 5889 5992 5994
+ 5709 5738
+ 5717 5981
= 5996 5997
spec 5989 5689 5990
spec 5998 5952 5999
subst 5974 5976 5890 5995 6000
refl 5970
law 6002
subst 5973 5969 5890 6001 6003
spec 5998 5953 5999
subst 5968 5970 5891 6004 6005
refl 5964
law 6007
subst 5967 5963 5891 6006 6008
spec 5998 5954 5999
subst 5962 5964 5892 6009 6010
+ 5693 5706
+ 5691 6012
+ 5711 5720
+ 5709 6014
= 6015 5981
= 6014 1
+ 2908 5692
+ 5689 6018
+ 5689 6019
+ 5689 6020
+ 5691 6021
+ 2910 5710
+ 5717 6023
+ 5717 6024
+ 5717 6025
+ 5709 6026
= 6027 1
+ 5691 6020
+ 5689 6029
+ 5709 6025
+ 5717 6031
= 6032 5738
= 6031 1
+ 5691 6019
+ 5689 6035
+ 5709 6024
+ 5717 6037
= 6038 5738
= 6037 1
+ 5691 6018
+ 5689 6041
+ 5709 6023
+ 5717 6043
= 6044 5738
spec 5983 5692 5991
refl 6042
law 6047
subst 6045 6041 5952 6046 6048
spec 5998 6018 5999
subst 6040 6042 5953 6049 6050
refl 6036
law 6052
subst 6039 6035 5953 6051 6053
spec 5998 6019 5999
subst 6034 6036 5954 6054 6055
refl 6030
law 6057
subst 6033 6029 5954 6056 6058
spec 5998 6020 5999
subst 6028 6030 5955 6059 6060
+ 5692 5706
+ 5691 6062
+ 5710 5720
+ 5709 6064
= 6065 5981
= 6064 1
+ 2908 2911
+ 5689 6068
+ 5689 6069
+ 5689 6070
+ 5691 6071
+ 2910 4602
+ 5717 6073
+ 5717 6074
+ 5717 6075
+ 5709 6076
= 6077 1
+ 5691 6070
+ 5689 6079
+ 5709 6075
+ 5717 6081
= 6082 5738
= 6081 1
+ 5691 6069
+ 5689 6085
+ 5709 6074
+ 5717 6087
= 6088 5738
= 6087 1
+ 5691 6068
+ 5689 6091
+ 5709 6073
+ 5717 6093
= 6094 5738
spec 5983 2911 5991
refl 6092
law 6097
subst 6095 6091 6018 6096 6098
spec 5998 6068 5999
subst 6090 6092 6019 6099 6100
refl 6086
law 6102
subst 6089 6085 6019 6101 6103
spec 5998 6069 5999
subst 6084 6086 6020 6104 6105
refl 6080
law 6107
subst 6083 6079 6020 6106 6108
spec 5998 6070 5999
subst 6078 6080 6021 6109 6110
+ 2911 5706
+ 5691 6112
+ 4602 5720
+ 5709 6114
= 6115 5981
= 6114 1
+ 2911 5705
+ 5689 6118
+ 4602 5719
+ 5717 6120
= 6121 5738
= 6120 1
+ 2911 5704
+ 5689 6124
+ 4602 5718
+ 5717 6126
= 6127 5738
= 6126 1
+ 2911 2908
+ 5689 6130
+ 4602 2910
+ 5717 6132
= 6133 5738
+ 1 4602
= 4604 6135
spec 15 2911 2084
spec 6136 2908 6137
refl 6131
law 6139
subst 6134 6130 6068 6138 6140
+ 4602 5738
+ 5717 4604
= 6142 6143
* 989 2453
+ 6145 8
+ 6145 1
+ 5 6147
= 6146 6148
all 6149
spec 34 2911 2084
spec 6150 5689 6151
spec 6144 2908 6152
subst 6129 6131 6069 6141 6153
refl 6125
law 6155
subst 6128 6124 6069 6154 6156
spec 6144 5704 6152
subst 6123 6125 6070 6157 6158
refl 6119
law 6160
subst 6122 6118 6070 6159 6161
spec 6144 5705 6152
subst 6117 6119 6071 6162 6163
refl 6113
law 6165
subst 6116 6112 6071 6164 6166
+ 5710 1
+ 5709 4604
= 6168 6169
+ 5984 5
+ 6171 1
= 6172 5985
all 6173
spec 23 5691 2084
spec 6174 2911 6175
spec 6170 5706 6176
subst 6067 6113 6072 6167 6177
subst 6067 6072 6021 6111 6178
refl 6063
law 6180
subst 6066 6062 6021 6179 6181
+ 5711 1
+ 5709 6168
= 6183 6184
spec 6174 5692 6175
spec 6185 5706 6186
subst 6017 6063 6022 6182 6187
subst 6017 6022 5955 6061 6188
refl 6013
law 6190
subst 6016 6012 5955 6189 6191
+ 5712 1
+ 5709 6183
= 6193 6194
spec 6174 5693 6175
spec 6195 5706 6196
subst 5951 6013 5956 6192 6197
subst 5951 5956 5892 6011 6198
refl 5947
law 6200
subst 5950 5946 5892 6199 6201
+ 5713 1
+ 2901 6193
= 6203 6204
+ 2911 5
+ 6206 1
= 6207 5920
all 6208
spec 23 3413 2084
spec 6209 5694 6210
spec 6205 5706 6211
subst 5888 5947 5893 6202 6212
subst 5888 5893 5842 5945 6213
refl 5884
law 6215
subst 5887 5883 5842 6214 6216
+ 5714 1
+ 5708 6203
= 6218 6219
+ 5691 5
+ 6221 1
= 6222 5756
all 6223
spec 23 5690 2084
spec 6224 5695 6225
spec 6220 5706 6226
subst 5838 5884 5843 6217 6227
subst 5838 5843 5792 5882 6228
refl 5834
law 6230
subst 5837 5833 5792 6229 6231
+ 5715 1
+ 5708 6218
= 6233 6234
spec 6224 5696 6225
spec 6235 5706 6236
subst 5788 5834 5793 6232 6237
subst 5788 5793 5726 5832 6238
refl 5784
law 6240
subst 5787 5783 5726 6239 6241
+ 5716 1
+ 5708 6233
= 6243 6244
spec 6224 5697 6225
spec 6245 5706 6246
subst 5722 5784 5727 6242 6247
subst 5722 5727 5702 5782 6248
+ 5698 868
+ 5716 4295
= 6251 6243
= 4295 1
+ 5689 5689
+ 5704 6254
+ 5717 5717
+ 5718 6256
= 6257 1
+ 2908 6254
+ 5689 6259
+ 2910 6256
+ 5717 6261
= 6262 5738
= 6261 1
+ 2908 5689
+ 5689 6265
+ 2910 5717
+ 5717 6267
= 6268 5738
+ 1 2910
= 3612 6270
spec 15 2908 2084
spec 6271 5689 6272
refl 6266
law 6274
subst 6269 6265 5704 6273 6275
+ 2910 5738
+ 5717 3612
= 6277 6278
+ 3413 8
+ 5 3543
= 6280 6281
all 6282
spec 34 2908 2084
spec 6283 5689 6284
spec 6279 5689 6285
subst 6264 6266 5705 6276 6286
refl 6260
law 6288
subst 6263 6259 5705 6287 6289
+ 5718 1
= 6291 6278
+ 5690 5
+ 6293 1
+ 5690 8
= 6294 6295
all 6296
spec 23 5689 2084
spec 6297 2908 6298
spec 6292 6254 6299
subst 6258 6260 5706 6290 6300
+ 5704 867
+ 5718 4294
= 6303 6291
= 4294 1
* 4899 1
* 4901 5
= 6307 1
* 64 1
+ 6309 6309
* 4283 5
+ 6311 6311
= 6312 1
+ 5689 6309
+ 5717 6311
= 6315 5738
= 6311 1
* 1 59
* 5 69
= 6319 59
refl 6318
law 6321
subst 6320 59 64 4944 6322
spec 4914 1 4915
subst 6317 6318 5689 6323 6324
refl 6314
law 6326
subst 6316 6309 5689 6325 6327
+ 1 6311
= 6312 6329
refl 6310
law 6331
subst 6330 6309 5689 6325 6332
subst 6313 6314 6254 6328 6333
spec 4928 1 4936
subst 6308 6310 6254 6334 6335
= 4294 64
refl 867
law 6338
subst 6337 866 4899 5667 6339
subst 6305 6306 6254 6336 6340
refl 6302
law 6342
subst 6304 867 6254 6341 6343
+ 1 4294
= 4295 6345
= 4292 1
= 4287 1
* 863 5
+ 6349 844
* 843 17
+ 6351 1730
= 6352 1
+ 5689 844
+ 5717 1730
= 6355 5738
refl 6354
law 6357
subst 6356 844 2908 2956 6358
= 6352 3553
spec 2603 5 2605
refl 6350
law 6362
subst 6360 6349 5689 6361 6363
subst 6353 6354 5704 6359 6364
spec 5000 5 5007
subst 6348 6350 5704 6365 6366
= 4292 2696
refl 865
law 6369
subst 6368 864 1369 5651 6370
subst 6347 1380 5704 6367 6371
refl 868
law 6373
subst 6346 865 5704 6372 6374
subst 6253 6302 6255 6344 6375
subst 6253 6255 5706 6301 6376
refl 6250
law 6378
subst 6252 868 5706 6377 6379
+ 1 4295
= 4296 6381
= 4104 1
+ 5690 3413
+ 5690 6384
+ 5690 6385
+ 5694 6386
+ 5708 2901
+ 5708 6388
+ 5708 6389
+ 5712 6390
= 6391 1
+ 3413 5693
+ 5690 6393
+ 5690 6394
+ 5690 6395
+ 5691 6396
+ 2901 5711
+ 5708 6398
+ 5708 6399
+ 5708 6400
+ 5709 6401
= 6402 1
+ 5691 6395
+ 5690 6404
+ 5709 6400
+ 5708 6406
= 6407 5753
= 6406 1
+ 5691 6394
+ 5690 6410
+ 5709 6399
+ 5708 6412
= 6413 5753
= 6412 1
+ 5691 6393
+ 5690 6416
+ 5709 6398
+ 5708 6418
= 6419 5753
+ 5709 3503
+ 2901 5981
= 6421 6422
spec 5989 3413 5990
spec 6423 5693 6424
refl 6417
law 6426
subst 6420 6416 5695 6425 6427
+ 5709 5753
+ 5708 5981
= 6429 6430
spec 5989 5690 5990
spec 6431 6393 6432
subst 6415 6417 5696 6428 6433
refl 6411
law 6435
subst 6414 6410 5696 6434 6436
spec 6431 6394 6432
subst 6409 6411 5697 6437 6438
refl 6405
law 6440
subst 6408 6404 5697 6439 6441
spec 6431 6395 6432
subst 6403 6405 5698 6442 6443
+ 5693 6386
+ 5691 6445
+ 5711 6390
+ 5709 6447
= 6448 5981
= 6447 1
+ 3413 5692
+ 5690 6451
+ 5690 6452
+ 5690 6453
+ 5691 6454
+ 2901 5710
+ 5708 6456
+ 5708 6457
+ 5708 6458
+ 5709 6459
= 6460 1
+ 5691 6453
+ 5690 6462
+ 5709 6458
+ 5708 6464
= 6465 5753
= 6464 1
+ 5691 6452
+ 5690 6468
+ 5709 6457
+ 5708 6470
= 6471 5753
= 6470 1
+ 5691 6451
+ 5690 6474
+ 5709 6456
+ 5708 6476
= 6477 5753
spec 6423 5692 6424
refl 6475
law 6480
subst 6478 6474 6393 6479 6481
spec 6431 6451 6432
subst 6473 6475 6394 6482 6483
refl 6469
law 6485
subst 6472 6468 6394 6484 6486
spec 6431 6452 6432
subst 6467 6469 6395 6487 6488
refl 6463
law 6490
subst 6466 6462 6395 6489 6491
spec 6431 6453 6432
subst 6461 6463 6396 6492 6493
+ 5692 6386
+ 5691 6495
+ 5710 6390
+ 5709 6497
= 6498 5981
= 6497 1
+ 3413 2911
+ 5690 6501
+ 5690 6502
+ 5690 6503
+ 5691 6504
+ 2901 4602
+ 5708 6506
+ 5708 6507
+ 5708 6508
+ 5709 6509
= 6510 1
+ 5691 6503
+ 5690 6512
+ 5709 6508
+ 5708 6514
= 6515 5753
= 6514 1
+ 5691 6502
+ 5690 6518
+ 5709 6507
+ 5708 6520
= 6521 5753
= 6520 1
+ 5691 6501
+ 5690 6524
+ 5709 6506
+ 5708 6526
= 6527 5753
spec 6423 2911 6424
refl 6525
law 6530
subst 6528 6524 6451 6529 6531
spec 6431 6501 6432
subst 6523 6525 6452 6532 6533
refl 6519
law 6535
subst 6522 6518 6452 6534 6536
spec 6431 6502 6432
subst 6517 6519 6453 6537 6538
refl 6513
law 6540
subst 6516 6512 6453 6539 6541
spec 6431 6503 6432
subst 6511 6513 6454 6542 6543
+ 2911 6386
+ 5691 6545
+ 4602 6390
+ 5709 6547
= 6548 5981
= 6547 1
+ 2911 6385
+ 5690 6551
+ 4602 6389
+ 5708 6553
= 6554 5753
= 6553 1
+ 2911 6384
+ 5690 6557
+ 4602 6388
+ 5708 6559
= 6560 5753
= 6559 1
+ 2911 3413
+ 5690 6563
+ 4602 2901
+ 5708 6565
= 6566 5753
spec 6136 3413 6137
refl 6564
law 6569
subst 6567 6563 6501 6568 6570
+ 4602 5753
+ 5708 4604
= 6572 6573
spec 6150 5690 6151
spec 6574 3413 6575
subst 6562 6564 6502 6571 6576
refl 6558
law 6578
subst 6561 6557 6502 6577 6579
spec 6574 6384 6575
subst 6556 6558 6503 6580 6581
refl 6552
law 6583
subst 6555 6551 6503 6582 6584
spec 6574 6385 6575
subst 6550 6552 6504 6585 6586
refl 6546
law 6588
subst 6549 6545 6504 6587 6589
spec 6170 6386 6176
subst 6500 6546 6505 6590 6591
subst 6500 6505 6454 6544 6592
refl 6496
law 6594
subst 6499 6495 6454 6593 6595
spec 6185 6386 6186
subst 6450 6496 6455 6596 6597
subst 6450 6455 6396 6494 6598
refl 6446
law 6600
subst 6449 6445 6396 6599 6601
spec 6195 6386 6196
subst 6392 6446 6397 6602 6603
subst 6392 6397 5698 6444 6604
+ 5694 1033
+ 5712 4103
= 6607 6193
= 4103 1
+ 5690 5690
+ 6384 6610
+ 5708 5708
+ 6388 6612
= 6613 1
+ 3413 6610
+ 5690 6615
+ 2901 6612
+ 5708 6617
= 6618 5753
= 6617 1
+ 3413 5690
+ 5690 6621
+ 2901 5708
+ 5708 6623
= 6624 5753
spec 3505 5690 3506
refl 6622
law 6627
subst 6625 6621 6384 6626 6628
+ 2901 5753
+ 5708 3503
= 6630 6631
spec 5923 5690 5924
spec 6632 5690 6633
subst 6620 6622 6385 6629 6634
refl 6616
law 6636
subst 6619 6615 6385 6635 6637
+ 6388 1
= 6639 6631
spec 6224 3413 6225
spec 6640 6610 6641
subst 6614 6616 6386 6638 6642
+ 6384 1032
+ 6388 4102
= 6645 6639
= 4102 1
* 5367 17
* 5369 127
= 6649 1
* 754 17
+ 6651 6651
* 3279 127
+ 6653 6653
= 6654 1
+ 5690 6651
+ 5708 6653
= 6657 5753
= 6653 1
* 17 541
* 127 599
= 6661 321
refl 6660
law 6663
subst 6662 541 754 5308 6664
spec 5300 17 5301
subst 6659 6660 5690 6665 6666
refl 6656
law 6668
subst 6658 6651 5690 6667 6669
+ 1 6653
= 6654 6671
refl 6652
law 6673
subst 6672 6651 5690 6667 6674
subst 6655 6656 6610 6670 6675
spec 5389 17 5396
subst 6650 6652 6610 6676 6677
= 4102 2755
refl 1032
law 6680
subst 6679 1031 5367 5404 6681
subst 6647 6648 6610 6678 6682
refl 6644
law 6684
subst 6646 1032 6610 6683 6685
+ 1 4102
= 4103 6687
= 4100 1
* 5283 142
= 6690 1
* 1028 127
+ 6692 2581
* 1027 142
+ 6694 2791
= 6695 1
+ 5690 2581
+ 5708 2791
= 6698 5753
refl 6697
law 6700
subst 6699 2581 3413 3517 6701
+ 1 2791
= 6695 6703
spec 3466 127 3467
refl 6693
law 6706
subst 6704 6692 5690 6705 6707
subst 6696 6697 6384 6702 6708
spec 5341 127 5348
subst 6691 6693 6384 6709 6710
= 4100 5304
refl 1030
law 6713
subst 6712 1029 1364 5356 6714
subst 6689 1377 6384 6711 6715
refl 1033
law 6717
subst 6688 1030 6384 6716 6718
subst 6609 6644 6611 6686 6719
subst 6609 6611 6386 6643 6720
refl 6606
law 6722
subst 6608 1033 6386 6721 6723
+ 1 4103
= 4104 6725
= 4098 1
+ 5691 5691
+ 5692 6728
+ 5709 5709
+ 5710 6730
= 6731 1
+ 2911 6728
+ 5691 6733
+ 4602 6730
+ 5709 6735
= 6736 5981
= 6735 1
+ 2911 5691
+ 5691 6739
+ 4602 5709
+ 5709 6741
= 6742 5981
spec 6136 5691 6137
refl 6740
law 6745
subst 6743 6739 5692 6744 6746
+ 4602 5981
= 6748 6169
spec 6150 5691 6151
spec 6749 5691 6750
subst 6738 6740 5693 6747 6751
refl 6734
law 6753
subst 6737 6733 5693 6752 6754
spec 6170 6728 6176
subst 6732 6734 5694 6755 6756
+ 5692 1025
+ 5710 4097
= 6759 6168
= 4097 1
* 5543 142
* 5545 438
= 6763 1
* 1023 142
+ 6765 6765
* 4095 438
+ 6767 6767
= 6768 1
+ 5691 6765
+ 5709 6767
= 6771 5981
= 6767 1
* 142 1006
* 438 4083
= 6775 441
refl 6774
law 6777
subst 6776 1006 1023 5475 6778
spec 5467 142 5468
subst 6773 6774 5691 6779 6780
refl 6770
law 6782
subst 6772 6765 5691 6781 6783
+ 1 6767
= 6768 6785
refl 6766
law 6787
subst 6786 6765 5691 6781 6788
subst 6769 6770 6728 6784 6789
spec 5566 142 5574
subst 6764 6766 6728 6790 6791
= 4097 2996
refl 1025
law 6794
subst 6793 1024 5543 5582 6795
subst 6761 6762 6728 6792 6796
refl 6758
law 6798
subst 6760 1025 6728 6797 6799
+ 1 4097
= 4098 6801
= 4094 1
* 5448 438
* 5450 730
= 6805 1
* 1020 438
+ 6807 2859
* 1019 730
+ 6809 2894
= 6810 1
+ 5691 2859
+ 5709 2894
= 6813 5981
spec 5501 438 5502
refl 6812
law 6816
subst 6814 2859 2911 6815 6817
+ 1 2894
= 6810 6819
spec 2943 438 2949
refl 6808
law 6822
subst 6820 6807 5691 6821 6823
subst 6811 6812 5692 6818 6824
spec 5517 438 5524
subst 6806 6808 5692 6825 6826
= 4094 5471
refl 1022
law 6829
subst 6828 1021 5448 5532 6830
subst 6803 6804 5692 6827 6831
refl 1026
law 6833
subst 6802 1022 5692 6832 6834
subst 6727 6758 6729 6800 6835
subst 6727 6729 5694 6757 6836
refl 1034
law 6838
subst 6726 1026 5694 6837 6839
subst 6383 6606 6387 6724 6840
subst 6383 6387 5698 6605 6841
refl 1035
law 6843
subst 6382 1034 5698 6842 6844
subst 4297 6250 5707 6380 6845
subst 4297 5707 5702 6249 6846
subst 5703 1035 5702 6847 6844
+ 5698 1381
+ 5716 4288
= 6850 6243
= 4288 1
+ 6254 5704
+ 6256 1
+ 5717 5738
= 6854 6855
spec 6297 5689 6298
spec 6856 5704 6857
+ 6254 1380
+ 6256 4287
= 6860 6854
refl 6859
law 6862
subst 6861 1380 5704 6367 6863
+ 1 4287
= 4288 6865
= 4285 1
= 4285 64
refl 1379
law 6869
subst 6868 1371 4899 4947 6870
subst 6867 6306 6254 6336 6871
refl 1381
law 6873
subst 6866 1379 6254 6872 6874
subst 6852 6859 6853 6864 6875
subst 6852 6853 5706 6858 6876
refl 6849
law 6878
subst 6851 1381 5706 6877 6879
+ 1 4288
= 4289 6881
refl 4073
law 6883
subst 6882 1034 5698 6842 6884
subst 4290 6849 5707 6880 6885
subst 4290 5707 5702 6249 6886
subst 4290 5702 1035 6848 6887
subst 4290 1035 4074 5688 6888
mp 4075 4282 6889
mp 89 2084 6890
intro 6891
= 1394 2036
imp 6893 89
all 6894
imp 6895 89
imp 6896 89
+ 868 1026
+ 6898 1033
+ 871 1038
+ 6900 1041
= 6899 6901
imp 1347 1410
all 6903
= 69 0
= 18 0
imp 6906 89
= 59 1014
imp 6908 89
all 6909
imp 6910 89
= 59 4122
imp 6912 89
all 6913
imp 6914 89
+ 730 17
= 59 6916
imp 6917 89
all 6918
imp 6919 89
imp 6920 770
imp 6915 6921
imp 6911 6922
all 6923
= 1394 856
imp 6925 89
all 6926
imp 6927 89
+ 4295 4098
+ 1020 863
* 6930 142
+ 5304 474
* 6932 1
+ 6931 6933
+ 6929 6934
+ 4300 4108
* 6932 142
* 6930 1
+ 6937 6938
+ 6936 6939
= 6935 6940
imp 6941 89
imp 1429 6942
imp 6928 6943
imp 6924 6944
imp 6907 6945
imp 2503 6946
imp 4084 6947
imp 6905 6948
= 59 4153
imp 6950 89
all 6951
imp 6952 89
imp 6953 1348
imp 1343 6954
all 6955
+ 1033 4135
+ 6957 868
+ 1041 4140
+ 6959 871
= 6958 6960
imp 6961 89
imp 1429 6962
imp 1403 6963
imp 6956 6964
imp 2054 6965
imp 99 6966
imp 4121 6967
imp 980 6968
all 6969
= 1488 0
= 1014 0
imp 6972 89
= 59 1009
imp 6974 89
all 6975
imp 6976 89
+ 1916 142
= 59 6978
imp 6979 89
all 6980
imp 6981 89
imp 6982 1348
imp 6977 6983
all 6984
= 1394 1339
imp 6986 89
all 6987
imp 6988 89
+ 2886 1028
* 6990 994
* 17 994
+ 6992 1488
* 6993 17
+ 6991 6994
+ 4103 6995
+ 6996 868
* 6993 994
* 6990 17
+ 6998 6999
+ 4111 7000
+ 7001 871
= 6997 7002
imp 7003 89
imp 1429 7004
imp 6989 7005
imp 6985 7006
imp 6973 7007
imp 99 7008
imp 6971 7009
imp 4085 7010
all 7011
all 7012
* 730 142
= 7014 0
= 2362 0
imp 7016 89
= 59 1947
imp 7018 89
all 7019
imp 7020 89
imp 7021 1349
all 7022
= 1394 1949
imp 7024 89
all 7025
imp 7026 89
+ 2414 1020
* 7028 730
* 142 730
+ 7030 7014
* 7031 142
+ 7029 7032
+ 7033 1033
+ 7034 868
* 7031 730
* 7028 142
+ 7036 7037
+ 7038 1041
+ 7039 871
= 7035 7040
imp 7041 89
imp 1429 7042
imp 7027 7043
imp 7023 7044
imp 7017 7045
imp 99 7046
imp 980 7047
imp 7015 7048
all 7049
all 7050
all 7051
all 7052
spec 1456 5 2084
spec 7053 1 7054
spec 1454 438 7055
spec 7013 142 7056
spec 6970 127 7057
spec 6949 17 7058
mp 99 7059 2084
mp 1007 7060 2084
mp 980 7061 2084
mp 246 7062 2084
imp 6911 770
imp 6977 7064
imp 6915 7065
spec 7066 1 2084
mp 1338 7067 2084
mp 1343 7068 2084
mp 1347 7069 2084
intro 7070
intro 7071
intro 7072
gen 7073
mp 6904 7063 7074
mp 1408 7075 2084
mp 1429 7076 2084
+ 6929 4103
= 7078 1
+ 6936 4111
= 1 7080
= 7080 1
+ 4523 5023
+ 4528 5027
= 7084 1
+ 4522 5023
+ 2585 7086
+ 4527 5027
+ 2908 7088
= 7089 4355
= 7088 1
+ 4521 5023
+ 4303 7092
+ 4526 5027
+ 4334 7094
= 7095 4362
= 7094 1
+ 4520 5023
+ 4303 7098
+ 4525 5027
+ 4334 7100
= 7101 4362
= 7100 1
+ 4303 5024
+ 4334 5028
= 7105 4362
refl 7104
law 7107
subst 7106 5024 4311 5246 7108
+ 4525 1
+ 4334 4816
= 7110 7111
spec 5637 4307 5638
spec 7112 5023 7113
subst 7103 7104 4312 7109 7114
refl 7099
law 7116
subst 7102 7098 4312 7115 7117
+ 4526 1
+ 4334 7110
= 7119 7120
spec 5637 4520 5638
spec 7121 5023 7122
subst 7097 7099 4313 7118 7123
refl 7093
law 7125
subst 7096 7092 4313 7124 7126
+ 4527 1
+ 4334 7119
= 7128 7129
spec 5637 4521 5638
spec 7130 5023 7131
subst 7091 7093 4314 7127 7132
refl 7087
law 7134
subst 7090 7086 4314 7133 7135
+ 4528 1
+ 2908 7128
= 7137 7138
spec 4891 4522 4892
spec 7139 5023 7140
subst 7085 7087 4315 7136 7141
+ 4523 1041
+ 4528 4111
= 7144 7137
refl 7143
law 7146
subst 7145 1041 5023 5413 7147
= 7080 5417
= 6936 1
+ 4324 4307
+ 4337 4329
= 7152 1
+ 4323 4307
+ 2585 7154
+ 4336 4329
+ 2908 7156
= 7157 4355
= 7156 1
+ 4322 4307
+ 4303 7160
+ 4335 4329
+ 4334 7162
= 7163 4362
spec 5633 4307 5639
refl 7161
law 7166
subst 7164 7160 4521 7165 7167
+ 4336 1
+ 4334 5631
= 7169 7170
spec 5637 4322 5638
spec 7171 4307 7172
subst 7159 7161 4522 7168 7173
refl 7155
law 7175
subst 7158 7154 4522 7174 7176
+ 4337 1
+ 2908 7169
= 7178 7179
spec 4891 4323 4892
spec 7180 4307 7181
subst 7153 7155 4523 7177 7182
+ 4324 1038
+ 4337 4108
= 7185 7178
refl 7184
law 7187
subst 7186 1038 4307 5591 7188
+ 1 4108
= 6936 7190
refl 6900
law 7192
subst 7191 871 4324 5676 7193
subst 7150 7184 7151 7189 7194
subst 7150 7151 4523 7183 7195
refl 6901
law 7197
subst 7149 6900 4523 7196 7198
subst 7082 7143 7083 7148 7199
subst 7082 7083 4315 7142 7200
subst 7081 6901 4315 7201 7198
subst 4302 4315 6901 7202 5686
subst 4297 1043 6901 7203 2084
+ 5892 6386
+ 5897 6390
= 7206 1
+ 5891 6386
+ 5689 7208
+ 5896 6390
+ 5717 7210
= 7211 5738
= 7210 1
+ 5890 6386
+ 5689 7214
+ 5895 6390
+ 5717 7216
= 7217 5738
= 7216 1
+ 5889 6386
+ 5689 7220
+ 5894 6390
+ 5717 7222
= 7223 5738
= 7222 1
+ 2908 6387
+ 2910 6391
= 7227 3612
refl 7226
law 7229
subst 7228 6387 5698 6605 7230
+ 5894 1
+ 2910 6193
= 7232 7233
+ 3413 5
+ 7235 1
= 7236 6280
all 7237
spec 23 2908 2084
spec 7238 5694 7239
spec 7234 6386 7240
subst 7225 7226 5699 7231 7241
refl 7221
law 7243
subst 7224 7220 5699 7242 7244
+ 5895 1
+ 5717 7232
= 7246 7247
spec 6297 5889 6298
spec 7248 6386 7249
subst 7219 7221 5700 7245 7250
refl 7215
law 7252
subst 7218 7214 5700 7251 7253
+ 5896 1
+ 5717 7246
= 7255 7256
spec 6297 5890 6298
spec 7257 6386 7258
subst 7213 7215 5701 7254 7259
refl 7209
law 7261
subst 7212 7208 5701 7260 7262
+ 5897 1
+ 5717 7255
= 7264 7265
spec 6297 5891 6298
spec 7266 6386 7267
subst 7207 7209 5702 7263 7268
+ 5892 1033
+ 5897 4103
= 7271 7264
refl 7270
law 7273
subst 7272 1033 6386 6721 7274
= 7078 6725
= 6929 1
+ 5706 5694
+ 5720 5712
= 7279 1
+ 5705 5694
+ 5689 7281
+ 5719 5712
+ 5717 7283
= 7284 5738
= 7283 1
+ 5704 5694
+ 5689 7287
+ 5718 5712
+ 5717 7289
= 7290 5738
spec 6292 5694 6299
refl 7288
law 7293
subst 7291 7287 5890 7292 7294
+ 5719 1
+ 5717 6291
= 7296 7297
spec 6297 5704 6298
spec 7298 5694 7299
subst 7286 7288 5891 7295 7300
refl 7282
law 7302
subst 7285 7281 5891 7301 7303
+ 5720 1
+ 5717 7296
= 7305 7306
spec 6297 5705 6298
spec 7307 5694 7308
subst 7280 7282 5892 7304 7309
+ 5706 1026
+ 5720 4098
= 7312 7305
refl 7311
law 7314
subst 7313 1026 5694 6837 7315
+ 1 4098
= 6929 7317
refl 6898
law 7319
subst 7318 868 5706 6377 7320
subst 7277 7311 7278 7316 7321
subst 7277 7278 5892 7310 7322
refl 6899
law 7324
subst 7276 6898 5892 7323 7325
subst 7079 7270 7205 7275 7326
subst 7079 7205 5702 7269 7327
subst 7079 5702 1035 6848 7328
subst 7079 1035 6901 7204 7329
mp 6902 7077 7330
intro 7331
imp 2041 1408
imp 1408 2041
imp 7334 89
imp 7333 7335
= 59 4086
imp 7337 89
all 7338
imp 7339 89
imp 7340 770
imp 1094 7341
all 7342
= 59 4123
imp 7344 89
all 7345
imp 7346 89
imp 7347 770
imp 254 7348
all 7349
* 4086 856
= 59 7351
imp 7352 89
all 7353
imp 7354 89
imp 7355 1347
imp 1347 7355
imp 7357 89
imp 7356 7358
imp 7359 89
imp 7350 7360
* 4153 1334
= 59 7362
imp 7363 89
all 7364
imp 7365 89
imp 7366 770
imp 254 7367
all 7368
* 4123 17
= 59 7370
imp 7371 89
all 7372
imp 7373 89
imp 7374 254
imp 254 7374
imp 7376 89
imp 7375 7377
imp 7378 89
imp 7369 7379
all 7380
* 1339 856
spec 828 7382 2084
spec 7381 8 7383
spec 7361 1081 7384
= 1394 4086
imp 7386 89
all 7387
imp 7388 89
mp 1098 2084 2084
intro 7390
intro 7391
mp 1100 2084 7392
intro 7393
dne 7394
spec 1097 1 7395
mp 1094 7396 2084
mp 836 7397 2084
subst 7347 1 1081 7398 2084
mp 7389 2084 7399
intro 7400
dne 7401
intro 7402
intro 7403
gen 7404
mp 7343 7385 7405
mp 7333 2084 2084
intro 7407
intro 7408
mp 7336 7406 7409
intro 7410
dne 7411
mp 2041 7412 2084
mp 1408 7332 7413
intro 7414
imp 6896 1403
imp 1403 6896
imp 7417 89
imp 7416 7418
imp 1338 770
imp 1094 7420
all 7421
imp 6915 770
imp 254 7423
all 7424
imp 7340 1343
imp 1343 7340
imp 7427 89
imp 7426 7428
imp 7429 89
imp 7425 7430
imp 6953 770
imp 254 7432
all 7433
* 4122 17
= 59 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 254
imp 254 7439
imp 7441 89
imp 7440 7442
imp 7443 89
imp 7434 7444
all 7445
spec 828 1339 2084
spec 7446 856 7447
spec 7431 1081 7448
= 1394 1334
imp 7450 89
all 7451
imp 7452 89
subst 6915 1 1081 7398 2084
mp 7453 2084 7454
intro 7455
dne 7456
intro 7457
intro 7458
gen 7459
mp 7422 7449 7460
mp 7416 2084 2084
intro 7462
intro 7463
mp 7419 7461 7464
intro 7465
dne 7466
mp 6896 7467 2084
mp 1403 2084 7468
intro 7469
mp 6897 7415 7470
mp 89 2084 7471
intro 7472
imp 1347 7420
imp 1343 7474
all 7475
= 1881 0
+ 994 17
= 59 7478
imp 7479 89
all 7480
imp 7481 89
imp 7482 770
imp 6911 7483
imp 6977 7484
all 7485
+ 4103 4295
+ 2414 863
* 7488 730
+ 5471 1881
* 7490 1
+ 7489 7491
+ 7487 7492
+ 4111 4300
* 7490 730
* 7488 1
+ 7495 7496
+ 7494 7497
= 7493 7498
imp 7499 89
imp 1429 7500
imp 6989 7501
imp 7486 7502
imp 6973 7503
imp 7477 7504
imp 6905 7505
imp 4085 7506
= 1009 0
imp 7508 89
imp 6915 2367
all 7510
+ 4098 2380
+ 7512 868
+ 4108 2388
+ 7514 871
= 7513 7515
imp 7516 89
imp 1429 7517
imp 7453 7518
imp 7511 7519
imp 7509 7520
imp 99 7521
imp 2352 7522
imp 4084 7523
all 7524
all 7525
= 1334 0
imp 7527 89
imp 6953 1349
all 7529
= 1394 4122
imp 7531 89
all 7532
imp 7533 89
+ 4135 1033
+ 7535 868
+ 4140 1041
+ 7537 871
= 7536 7538
imp 7539 89
imp 1429 7540
imp 7534 7541
imp 7530 7542
imp 7528 7543
imp 99 7544
imp 980 7545
imp 4121 7546
all 7547
all 7548
all 7549
* 994 142
= 7551 0
+ 994 142
= 7553 0
imp 7554 89
+ 1916 730
= 59 7556
imp 7557 89
all 7558
imp 7559 89
imp 7560 1349
all 7561
+ 1577 438
= 1394 7563
imp 7564 89
all 7565
imp 7566 89
+ 2886 1020
* 7568 994
* 142 994
+ 7570 7551
* 7571 142
+ 7569 7572
+ 7573 1033
+ 7574 868
* 7571 994
* 7568 142
+ 7576 7577
+ 7578 1041
+ 7579 871
= 7575 7580
imp 7581 89
imp 1429 7582
imp 7567 7583
imp 7562 7584
imp 7555 7585
imp 99 7586
imp 980 7587
imp 7552 7588
all 7589
all 7590
all 7591
all 7592
spec 1456 127 2084
spec 7593 17 7594
spec 7550 5 7595
spec 7526 1 7596
spec 1452 438 7597
spec 7507 142 7598
mp 980 7599 2084
mp 99 7600 2084
mp 1007 7601 2084
mp 2054 7602 2084
mp 7476 7603 7074
mp 1403 7604 2084
mp 1429 7605 2084
+ 1028 863
* 7607 17
+ 2696 70
* 7609 1
+ 7608 7610
+ 4104 7611
* 7609 17
* 7607 1
+ 7613 7614
+ 4112 7615
= 7612 7616
+ 4103 7611
+ 7618 4098
+ 4111 7615
+ 7620 4108
= 7619 7621
imp 7617 7622
+ 4136 868
+ 4141 871
= 7624 7625
+ 1026 868
+ 7627 4135
+ 1038 871
+ 7629 4140
= 7628 7630
imp 7626 7631
all 7632
+ 4173 868
+ 4181 871
= 7634 7635
+ 4172 868
+ 7637 4166
+ 4180 871
+ 7639 4177
= 7638 7640
imp 7636 7641
all 7642
all 7643
+ 4207 868
+ 4212 871
= 7645 7646
+ 1322 4206
+ 1324 4211
= 7648 7649
imp 7647 7650
all 7651
all 7652
all 7653
+ 4240 868
+ 4245 871
= 7655 7656
+ 1322 4239
+ 1324 4244
= 7658 7659
imp 7657 7660
all 7661
all 7662
all 7663
all 7664
spec 1332 438 2084
spec 7665 142 7666
spec 7654 127 7667
spec 7644 17 7668
spec 7633 5 7669
spec 7623 1 7670
mp 1044 7671 2084
mp 1326 7606 7672
mp 89 2084 7673
intro 7674
mp 1404 7473 7675
intro 7676
dne 7677
mp 89 2084 7678
intro 7679
= 59 148
imp 7681 89
all 7682
imp 7683 89
imp 7684 770
imp 6977 7685
imp 6915 7686
all 7687
imp 7617 89
imp 1429 7689
imp 7453 7690
imp 7688 7691
imp 7509 7692
imp 4265 7693
imp 4085 7694
imp 4084 7695
imp 1338 1348
imp 6953 7697
all 7698
imp 7626 89
imp 1429 7700
imp 7534 7701
imp 7699 7702
imp 7528 7703
imp 99 7704
imp 1007 7705
imp 4121 7706
all 7707
= 4122 0
imp 7709 89
= 59 4193
imp 7711 89
all 7712
imp 7713 89
= 59 7553
imp 7715 89
all 7716
imp 7717 89
imp 7718 1348
imp 7714 7719
all 7720
= 1394 4153
imp 7722 89
all 7723
imp 7724 89
imp 7636 89
imp 1429 7726
imp 7725 7727
imp 7721 7728
imp 7710 7729
imp 99 7730
imp 4152 7731
imp 4151 7732
all 7733
all 7734
= 4153 0
imp 7736 89
+ 3735 1916
= 59 7738
imp 7739 89
all 7740
imp 7741 89
imp 7742 1349
all 7743
= 1394 4193
imp 7745 89
all 7746
imp 7747 89
imp 7647 89
imp 1429 7749
imp 7748 7750
imp 7744 7751
imp 7737 7752
imp 99 7753
imp 980 7754
imp 4192 7755
all 7756
all 7757
all 7758
= 6978 0
imp 7760 89
+ 3784 730
= 59 7762
imp 7763 89
all 7764
imp 7765 89
imp 7766 1349
all 7767
= 1394 4225
imp 7769 89
all 7770
imp 7771 89
imp 7657 89
imp 1429 7773
imp 7772 7774
imp 7768 7775
imp 7761 7776
imp 99 7777
imp 980 7778
imp 4224 7779
all 7780
all 7781
all 7782
all 7783
spec 1456 438 2084
spec 7784 142 7785
spec 7759 127 7786
spec 7735 17 7787
spec 7708 5 7788
spec 7696 1 7789
mp 1007 7790 2084
mp 980 7791 2084
mp 99 7792 2084
mp 1393 7793 2084
mp 1351 7794 2084
mp 1398 7795 2084
mp 1429 7796 2084
mp 1044 7797 2084
mp 89 2084 7798
intro 7799
mp 1399 7680 7800
intro 7801
dne 7802
mp 89 2084 7803
intro 7804
mp 2042 6892 7805
intro 7806
dne 7807
intro 7808
mp 1101 7809 2084
intro 7810
intro 7811
intro 7812
intro 7813
intro 7814
intro 7815
intro 7816
intro 7817
intro 7818
gen 7819
gen 7820
gen 7821
gen 7822
gen 7823
gen 7824
mp 2067 4072 7825
intro 7826
imp 1777 89
imp 1404 7828
imp 7829 89
imp 7830 89
imp 1399 7831
imp 7832 89
+ 4135 1708
+ 4140 51
+ 7835 1732
= 7834 7836
imp 7837 89
all 7838
imp 7839 89
imp 7840 89
all 7841
imp 7842 89
imp 7843 89
+ 4140 1685
+ 7845 1732
= 7834 7846
imp 7847 89
all 7848
imp 7849 89
imp 7850 89
all 7851
imp 7852 89
imp 7844 7853
+ 1026 1708
+ 1038 51
+ 7856 1732
= 7855 7857
imp 7858 89
all 7859
imp 7860 89
imp 7861 89
all 7862
imp 7863 89
imp 7864 89
+ 1038 1685
+ 7866 1732
= 7855 7867
imp 7868 89
all 7869
imp 7870 89
imp 7871 89
all 7872
imp 7873 89
imp 7865 7874
+ 4166 1708
+ 4177 1685
+ 7877 1732
= 7876 7878
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
all 7883
imp 7884 89
+ 4098 1708
+ 4108 1685
+ 7887 1732
= 7886 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
all 7893
imp 7894 89
+ 4103 1708
+ 4111 17
+ 7897 1732
= 7896 7898
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
all 7903
imp 7904 89
+ 4104 4300
+ 4112 4295
= 7906 7907
= 1871 1953
imp 7909 89
all 7910
imp 7911 89
imp 7912 89
all 7913
imp 7914 89
imp 7908 7915
imp 7905 7916
imp 7895 7917
imp 7885 7918
+ 4206 1708
+ 4211 1685
+ 7921 1732
= 7920 7922
imp 7923 89
all 7924
imp 7925 89
imp 7926 89
all 7927
imp 7928 89
+ 4140 127
+ 7930 1732
= 7834 7931
imp 7932 89
all 7933
imp 7934 89
imp 7935 89
all 7936
imp 7937 89
+ 1038 17
+ 7939 1732
= 7855 7940
imp 7941 89
all 7942
imp 7943 89
imp 7944 89
all 7945
imp 7946 89
+ 4136 1041
+ 4141 1033
= 7948 7949
+ 1685 127
+ 7951 1708
= 7952 1953
imp 7953 89
all 7954
imp 7955 89
imp 7956 89
all 7957
imp 7958 89
imp 7950 7959
imp 7947 7960
imp 7938 7961
imp 7929 7962
all 7963
+ 4233 2890
* 7965 1916
* 1577 1916
* 1916 1577
+ 7967 7968
* 7969 1577
+ 7966 7970
+ 7971 1708
* 7969 1916
* 7965 1577
+ 7973 7974
+ 7975 142
+ 7976 1732
= 7972 7977
imp 7978 89
all 7979
imp 7980 89
imp 7981 89
all 7982
imp 7983 89
+ 4177 127
+ 7985 1732
= 7876 7986
imp 7987 89
all 7988
imp 7989 89
imp 7990 89
all 7991
imp 7992 89
+ 4108 17
+ 7994 1732
= 7886 7995
imp 7996 89
all 7997
imp 7998 89
imp 7999 89
all 8000
imp 8001 89
+ 4166 4098
+ 8003 4111
+ 4177 4108
+ 8005 4103
= 8004 8006
imp 8007 1960
imp 8002 8008
imp 7993 8009
imp 7984 8010
all 8011
all 8012
* 3735 3735
+ 8014 4233
* 8015 3735
* 1916 3735
* 3735 1916
+ 8017 8018
* 8019 1916
+ 8016 8020
+ 8021 1708
* 8019 3735
* 8015 1916
+ 8023 8024
+ 8025 142
+ 8026 1732
= 8022 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
+ 4211 127
+ 8035 1732
= 7920 8036
imp 8037 89
all 8038
imp 8039 89
imp 8040 89
all 8041
imp 8042 89
= 7834 1939
imp 8044 89
all 8045
imp 8046 89
imp 8047 89
all 8048
imp 8049 89
+ 4206 4135
+ 8051 127
+ 4211 4140
+ 8053 1026
= 8052 8054
imp 8055 1960
imp 8050 8056
imp 8043 8057
imp 8034 8058
all 8059
all 8060
all 8061
* 3784 3784
+ 8063 8014
* 8064 3784
* 3735 3784
* 3784 3735
+ 8066 8067
* 8068 3735
+ 8065 8069
+ 8070 1708
* 8068 3784
* 8064 3735
+ 8072 8073
+ 8074 142
+ 8075 1732
= 8071 8076
imp 8077 89
all 8078
imp 8079 89
imp 8080 89
all 8081
imp 8082 89
+ 7975 127
+ 8084 1732
= 7972 8085
imp 8086 89
all 8087
imp 8088 89
imp 8089 89
all 8090
imp 8091 89
+ 7971 4166
+ 8093 127
+ 7975 4177
+ 8095 142
= 8094 8096
imp 8097 1960
imp 1946 8098
imp 8092 8099
imp 8083 8100
all 8101
all 8102
all 8103
all 8104
* 3834 3834
+ 8106 8063
* 8107 3834
* 3784 3834
* 3834 3784
+ 8109 8110
* 8111 3784
+ 8108 8112
+ 8113 1708
* 8111 3834
* 8107 3784
+ 8115 8116
+ 8117 142
+ 8118 1732
= 8114 8119
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
all 8124
imp 8125 89
= 8022 1929
imp 8127 89
all 8128
imp 8129 89
imp 8130 89
all 8131
imp 8132 89
+ 8021 4206
+ 8134 127
+ 8025 438
+ 8136 142
= 8135 8137
imp 8138 1960
imp 1946 8139
imp 8133 8140
imp 8126 8141
all 8142
all 8143
all 8144
all 8145
all 8146
* 3885 3885
+ 8148 8106
* 8149 3885
* 3834 3885
* 3885 3834
+ 8151 8152
* 8153 3834
+ 8150 8154
+ 8155 1708
* 8153 3885
* 8149 3834
+ 8157 8158
+ 8159 142
+ 8160 1732
= 8156 8161
imp 8162 89
all 8163
imp 8164 89
imp 8165 89
all 8166
imp 8167 89
+ 8070 730
+ 8169 127
+ 8074 438
+ 8171 142
= 8170 8172
imp 8173 1960
imp 1946 8174
imp 1936 8175
imp 8168 8176
all 8177
all 8178
all 8179
all 8180
all 8181
all 8182
* 3929 3929
+ 8184 8148
* 8185 3929
* 3885 3929
* 3929 3885
+ 8187 8188
* 8189 3885
+ 8186 8190
+ 8191 1708
= 8192 1919
imp 8193 89
all 8194
imp 8195 89
imp 8196 89
all 8197
imp 8198 89
+ 8113 730
+ 8200 127
= 8201 1950
imp 8202 1960
imp 1946 8203
imp 1936 8204
imp 8199 8205
all 8206
all 8207
all 8208
all 8209
all 8210
all 8211
all 8212
spec 1972 1026 2084
spec 8213 1038 8214
spec 8183 1033 8215
spec 8147 1041 8216
spec 8105 868 8217
spec 8062 871 8218
spec 8013 1685 8219
spec 7964 1685 8220
spec 7919 1685 8221
mp 7853 8222 2084
mp 7874 8223 2084
mp 1797 8224 2084
mp 1414 8225 2084
mp 1878 2084 8226
intro 8227
mp 1788 2084 2084
mp 1797 8228 8229
mp 89 2084 8230
intro 8231
spec 7919 51 8221
mp 7853 8233 2084
mp 7874 8234 2084
mp 1787 8235 2084
mp 1414 8236 2084
mp 1980 2084 8237
mp 89 2084 8238
intro 8239
mp 1788 8232 8240
intro 8241
dne 8242
intro 8243
= 1394 150
imp 8245 89
all 8246
imp 8247 89
imp 8248 89
+ 2380 1708
+ 2388 51
+ 8251 1732
= 8250 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
all 8257
imp 8258 89
imp 8259 89
+ 2388 1685
+ 8261 1732
= 8250 8262
imp 8263 89
all 8264
imp 8265 89
imp 8266 89
all 8267
imp 8268 89
imp 8260 8269
imp 8249 8270
imp 4265 8271
spec 1801 5 2084
spec 8272 1 8273
mp 99 8274 2084
mp 1777 8275 2084
mp 1798 8244 8276
intro 8277
mp 7865 2084 2084
mp 7874 8278 8279
mp 89 2084 8280
intro 8281
+ 4108 51
+ 8283 1732
= 7886 8284
imp 8285 89
all 8286
imp 8287 89
imp 8288 89
all 8289
imp 8290 89
= 1983 1953
imp 8292 89
all 8293
imp 8294 89
imp 8295 89
all 8296
imp 8297 89
imp 7908 8298
imp 7905 8299
imp 8291 8300
imp 7885 8301
spec 7964 51 8220
spec 8302 1685 8303
mp 7853 8304 2084
mp 7864 8305 2084
mp 1797 8306 2084
mp 1414 8307 2084
mp 1990 2084 8308
intro 8309
mp 1797 8310 8229
mp 89 2084 8311
intro 8312
spec 8302 51 8303
mp 7853 8314 2084
mp 7864 8315 2084
mp 1787 8316 2084
mp 1414 8317 2084
mp 1998 2084 8318
mp 89 2084 8319
intro 8320
mp 1788 8313 8321
intro 8322
dne 8323
intro 8324
mp 1798 8325 8276
mp 89 2084 8326
intro 8327
mp 7865 8282 8328
intro 8329
dne 8330
intro 8331
+ 438 5
= 1394 8333
imp 8334 89
all 8335
imp 8336 89
imp 8337 89
+ 4172 1708
+ 4180 51
+ 8340 1732
= 8339 8341
imp 8342 89
all 8343
imp 8344 89
imp 8345 89
all 8346
imp 8347 89
imp 8348 89
+ 4180 1685
+ 8350 1732
= 8339 8351
imp 8352 89
all 8353
imp 8354 89
imp 8355 89
all 8356
imp 8357 89
imp 8349 8358
imp 8338 8359
imp 2503 8360
spec 1801 127 2084
spec 8361 17 8362
mp 980 8363 2084
mp 1404 8364 2084
mp 7875 8332 8365
intro 8366
mp 7844 2084 2084
mp 7853 8367 8368
mp 89 2084 8369
intro 8370
+ 4177 51
+ 8372 1732
= 7876 8373
imp 8374 89
all 8375
imp 8376 89
imp 8377 89
all 8378
imp 8379 89
= 2001 1953
imp 8381 89
all 8382
imp 8383 89
imp 8384 89
all 8385
imp 8386 89
imp 7908 8387
imp 7905 8388
imp 7895 8389
imp 8380 8390
+ 4211 51
+ 8392 1732
= 7920 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
all 8398
imp 8399 89
+ 51 127
+ 8401 1708
= 8402 1953
imp 8403 89
all 8404
imp 8405 89
imp 8406 89
all 8407
imp 8408 89
imp 7950 8409
imp 7947 8410
imp 7938 8411
imp 8400 8412
all 8413
spec 8013 51 8219
spec 8414 1685 8415
spec 8391 1685 8416
mp 7843 8417 2084
mp 7874 8418 2084
mp 1797 8419 2084
mp 1414 8420 2084
mp 2008 2084 8421
intro 8422
mp 1797 8423 8229
mp 89 2084 8424
intro 8425
spec 8391 51 8416
mp 7843 8427 2084
mp 7874 8428 2084
mp 1787 8429 2084
mp 1414 8430 2084
mp 2016 2084 8431
mp 89 2084 8432
intro 8433
mp 1788 8426 8434
intro 8435
dne 8436
intro 8437
mp 1798 8438 8276
intro 8439
mp 7874 8440 8279
mp 89 2084 8441
intro 8442
= 2019 1953
imp 8444 89
all 8445
imp 8446 89
imp 8447 89
all 8448
imp 8449 89
imp 7908 8450
imp 7905 8451
imp 8291 8452
imp 8380 8453
spec 8414 51 8415
spec 8454 1685 8455
mp 7843 8456 2084
mp 7864 8457 2084
mp 1797 8458 2084
mp 1414 8459 2084
mp 2026 2084 8460
intro 8461
mp 1797 8462 8229
mp 89 2084 8463
intro 8464
spec 8454 51 8455
mp 7843 8466 2084
mp 7864 8467 2084
mp 1787 8468 2084
mp 1414 8469 2084
mp 2034 2084 8470
mp 89 2084 8471
intro 8472
mp 1788 8465 8473
intro 8474
dne 8475
intro 8476
mp 1798 8477 8276
mp 89 2084 8478
intro 8479
mp 7865 8443 8480
intro 8481
dne 8482
intro 8483
mp 7875 8484 8365
mp 89 2084 8485
intro 8486
mp 7844 8371 8487
intro 8488
dne 8489
intro 8490
+ 989 5
= 1394 8492
imp 8493 89
all 8494
imp 8495 89
imp 8496 89
+ 6995 1708
+ 7000 51
+ 8499 1732
= 8498 8500
imp 8501 89
all 8502
imp 8503 89
imp 8504 89
all 8505
imp 8506 89
imp 8507 89
+ 7000 1685
+ 8509 1732
= 8498 8510
imp 8511 89
all 8512
imp 8513 89
imp 8514 89
all 8515
imp 8516 89
imp 8508 8517
imp 8497 8518
imp 7477 8519
spec 1801 438 2084
spec 8520 142 8521
mp 1007 8522 2084
mp 1399 8523 2084
mp 7854 8491 8524
intro 8525
mp 1777 2084 2084
intro 8527
intro 8528
mp 7829 2084 8529
intro 8530
dne 8531
mp 1777 8526 8532
intro 8533
mp 1404 2084 2084
intro 8535
intro 8536
mp 7829 2084 8537
intro 8538
dne 8539
mp 1404 8534 8540
intro 8541
mp 7830 2084 2084
intro 8543
intro 8544
mp 7832 2084 8545
intro 8546
dne 8547
mp 7830 8542 8548
intro 8549
mp 1399 2084 2084
intro 8551
intro 8552
mp 7832 2084 8553
intro 8554
dne 8555
mp 1399 8550 8556
intro 8557
imp 7453 89
imp 6989 89
imp 8560 1651
imp 8561 89
imp 8562 89
imp 8559 8563
imp 8564 89
imp 4277 8565
* 7435 5
= 1394 8567
imp 8568 89
all 8569
imp 8570 89
imp 8571 89
imp 7534 89
imp 8573 1654
imp 8574 89
imp 8572 8575
all 8576
spec 1659 1339 2084
spec 8577 856 8578
spec 8566 8 8579
mp 2042 8580 2084
mp 7833 8558 8581
intro 8582
intro 8583
intro 8584
intro 8585
intro 8586
gen 8587
gen 8588
gen 8589
gen 8590
gen 8591
gen 8592
mp 2052 7827 8593
intro 8594
= 51 830
= 51 1
imp 8597 89
imp 1105 8598
spec 204 51 2084
spec 8599 830 8600
+ 830 0
= 8602 830
spec 1299 0 2084
= 8602 1
= 1 2018
= 2018 1
+ 51 0
s 8608
= 8609 208
add0 51
law 8611
refl 8609
law 8613
subst 8610 8608 51 8612 8614
addS 51 0
law 8616
subst 8607 8609 830 8615 8617
refl 2018
law 8619
subst 8606 2018 830 8618 8620
refl 830
law 8622
subst 1306 830 2018 8621 8623
+ 2018 0
add0 2018
law 8626
+ 1 0
= 8602 8628
refl 8602
law 8630
subst 8629 830 2018 8621 8631
subst 8605 8625 2018 8627 8632
subst 8605 2018 830 8624 8633
mp 8603 8604 8634
intro 8635
mp 1301 8601 8636
= 831 1686
imp 8638 89
all 8639
imp 8640 89
+ 1081 1
= 8642 1686
imp 8643 89
all 8644
imp 8645 89
+ 830 1708
= 8647 1733
imp 8648 89
all 8649
imp 8650 89
imp 8651 89
all 8652
imp 8653 89
= 8647 1953
imp 8655 89
all 8656
imp 8657 89
imp 8658 89
all 8659
imp 8660 89
= 7 1686
imp 8662 89
all 8663
imp 8664 89
= 830 1
imp 8665 8666
imp 8646 8667
imp 8661 8668
+ 127 1708
= 8670 1953
imp 8671 89
all 8672
imp 8673 89
imp 8674 89
all 8675
imp 8676 89
= 184 1686
imp 8678 89
all 8679
imp 8680 89
imp 8665 119
imp 8681 8682
imp 8677 8683
all 8684
spec 1868 1686 2084
spec 8685 830 8686
spec 8669 51 8687
+ 2018 1732
= 8647 8689
imp 8690 89
all 8691
imp 8692 89
imp 8693 89
all 8694
imp 8695 89
imp 8450 8661
imp 8696 8697
+ 127 1732
= 8647 8699
imp 8700 89
all 8701
imp 8702 89
imp 8703 89
all 8704
imp 8705 89
imp 8677 8661
imp 8706 8707
all 8708
+ 142 1708
= 8710 8699
imp 8711 89
all 8712
imp 8713 89
imp 8714 89
all 8715
imp 8716 89
= 8710 1953
imp 8718 89
all 8719
imp 8720 89
imp 8721 89
all 8722
imp 8723 89
imp 8677 8724
imp 8717 8725
all 8726
all 8727
spec 470 1686 2084
spec 8728 830 8729
spec 8709 2018 8730
spec 8698 51 8731
+ 830 1732
= 2019 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
all 8738
imp 8739 89
+ 17 1708
= 8741 8689
imp 8742 89
all 8743
imp 8744 89
imp 8745 89
all 8746
imp 8747 89
imp 8450 8748
= 8741 8699
imp 8750 89
all 8751
imp 8752 89
imp 8753 89
all 8754
imp 8755 89
imp 8677 8756
all 8757
spec 494 1686 2084
spec 8758 2018 8759
spec 8749 830 8760
* 1686 0
+ 2018 8762
= 8763 8733
imp 8764 89
all 8765
imp 8766 89
spec 8738 0 2084
+ 830 8762
= 8763 8769
spec 8765 0 2084
= 8763 1
= 1 8769
= 8769 1
+ 2018 1
= 8763 8775
= 8762 1
+ 51 2018
+ 51 8778
+ 51 8779
+ 51 8780
+ 51 8781
+ 51 8782
+ 51 8783
* 8784 0
mul0 8784
law 8786
= 8762 2233
= 1686 1
+ 8783 51
= 8790 1
+ 8782 51
+ 51 8792
= 8793 265
= 8792 1
+ 8781 51
+ 51 8796
= 8797 265
= 8796 1
+ 8780 51
+ 51 8800
= 8801 265
= 8800 1
+ 8779 51
+ 51 8804
= 8805 265
= 8804 1
+ 8778 51
+ 51 8808
= 8809 265
= 8808 1
+ 2018 51
+ 51 8812
= 8813 265
+ 51 265
= 8775 8815
+ 51 5
+ 8817 1
+ 51 8
= 8818 8819
all 8820
spec 23 51 2084
spec 8821 51 8822
spec 8816 51 8823
refl 8813
law 8825
subst 8814 8812 8778 8824 8826
+ 8778 1
+ 51 8775
= 8828 8829
spec 8821 2018 8822
spec 8830 51 8831
subst 8811 8813 8779 8827 8832
refl 8809
law 8834
subst 8810 8808 8779 8833 8835
+ 8779 1
+ 51 8828
= 8837 8838
spec 8821 8778 8822
spec 8839 51 8840
subst 8807 8809 8780 8836 8841
refl 8805
law 8843
subst 8806 8804 8780 8842 8844
+ 8780 1
+ 51 8837
= 8846 8847
spec 8821 8779 8822
spec 8848 51 8849
subst 8803 8805 8781 8845 8850
refl 8801
law 8852
subst 8802 8800 8781 8851 8853
+ 8781 1
+ 51 8846
= 8855 8856
spec 8821 8780 8822
spec 8857 51 8858
subst 8799 8801 8782 8854 8859
refl 8797
law 8861
subst 8798 8796 8782 8860 8862
+ 8782 1
+ 51 8855
= 8864 8865
spec 8821 8781 8822
spec 8866 51 8867
subst 8795 8797 8783 8863 8868
refl 8793
law 8870
subst 8794 8792 8783 8869 8871
+ 8783 1
+ 51 8864
= 8873 8874
spec 8821 8782 8822
spec 8875 51 8876
subst 8791 8793 8784 8872 8877
s 8783
= 1 8790
+ 8783 0
s 8881
= 8882 208
add0 8783
law 8884
refl 8882
law 8886
subst 8883 8881 8783 8885 8887
addS 8783 0
law 8889
subst 8791 8882 8879 8888 8890
refl 8790
law 8892
subst 8880 8790 8879 8891 8893
= 1686 208
= 1685 1
s 8782
= 1 8792
+ 8782 0
s 8899
= 8900 208
add0 8782
law 8902
refl 8900
law 8904
subst 8901 8899 8782 8903 8905
addS 8782 0
law 8907
subst 8795 8900 8897 8906 8908
refl 8792
law 8910
subst 8898 8792 8897 8909 8911
= 1685 208
= 1684 1
s 8781
= 1 8796
+ 8781 0
s 8917
= 8918 208
add0 8781
law 8920
refl 8918
law 8922
subst 8919 8917 8781 8921 8923
addS 8781 0
law 8925
subst 8799 8918 8915 8924 8926
refl 8796
law 8928
subst 8916 8796 8915 8927 8929
= 1684 208
= 1683 1
s 8780
= 1 8800
+ 8780 0
s 8935
= 8936 208
add0 8780
law 8938
refl 8936
law 8940
subst 8937 8935 8780 8939 8941
addS 8780 0
law 8943
subst 8803 8936 8933 8942 8944
refl 8800
law 8946
subst 8934 8800 8933 8945 8947
= 1683 208
= 1682 1
s 8779
= 1 8804
+ 8779 0
s 8953
= 8954 208
add0 8779
law 8956
refl 8954
law 8958
subst 8955 8953 8779 8957 8959
addS 8779 0
law 8961
subst 8807 8954 8951 8960 8962
refl 8804
law 8964
subst 8952 8804 8951 8963 8965
= 1682 208
= 1681 1
s 8778
= 1 8808
+ 8778 0
s 8971
= 8972 208
add0 8778
law 8974
refl 8972
law 8976
subst 8973 8971 8778 8975 8977
addS 8778 0
law 8979
subst 8811 8972 8969 8978 8980
refl 8808
law 8982
subst 8970 8808 8969 8981 8983
= 1681 208
= 1081 1
s 2018
= 1 8812
= 8812 1
s 8625
= 8990 208
refl 8990
law 8992
subst 8991 8625 2018 8627 8993
addS 2018 0
law 8995
subst 8989 8990 8987 8994 8996
refl 8812
law 8998
subst 8988 8812 8987 8997 8999
= 1081 208
refl 1081
law 9002
subst 9001 830 2018 8621 9003
subst 8986 8987 8812 9000 9004
subst 8986 8812 8778 8824 9005
refl 1681
law 9007
subst 8985 1081 8778 9006 9008
subst 8968 8969 8808 8984 9009
subst 8968 8808 8779 8833 9010
refl 1682
law 9012
subst 8967 1681 8779 9011 9013
subst 8950 8951 8804 8966 9014
subst 8950 8804 8780 8842 9015
refl 1683
law 9017
subst 8949 1682 8780 9016 9018
subst 8932 8933 8800 8948 9019
subst 8932 8800 8781 8851 9020
refl 1684
law 9022
subst 8931 1683 8781 9021 9023
subst 8914 8915 8796 8930 9024
subst 8914 8796 8782 8860 9025
refl 1685
law 9027
subst 8913 1684 8782 9026 9028
subst 8896 8897 8792 8912 9029
subst 8896 8792 8783 8869 9030
refl 1686
law 9032
subst 8895 1685 8783 9031 9033
subst 8789 8879 8790 8894 9034
subst 8789 8790 8784 8878 9035
refl 8762
law 9037
subst 8788 1686 8784 9036 9038
subst 8777 8785 0 8787 9039
refl 8763
law 9041
subst 8776 8762 0 9040 9042
+ 1 8762
= 8769 9044
refl 8769
law 9046
subst 9045 830 2018 8621 9047
subst 8774 8763 8625 9043 9048
subst 8774 8625 2018 8627 9049
subst 8773 8769 2018 9050 9047
subst 8772 8625 2018 8627 9043
subst 8772 2018 8769 9051 9052
mp 8770 8771 9053
intro 9054
mp 8767 8768 9055
intro 9056
mp 8740 8761 9057
mp 8696 8732 9058
mp 2034 9059 2084
mp 8654 8688 9060
+ 1081 1683
= 9062 1686
spec 8644 1683 2084
= 9062 1
= 1 1686
subst 9066 1686 8784 9036 9033
+ 8778 8781
= 9068 1
+ 2018 8781
+ 51 9070
= 9071 265
spec 8816 8781 8823
refl 9071
law 9074
subst 9072 9070 8783 9073 9075
spec 8830 8781 8831
subst 9069 9071 8784 9076 9077
+ 8778 1683
= 9079 8828
refl 9079
law 9081
subst 9080 1683 8781 9021 9082
+ 1 1683
= 9062 9084
refl 9062
law 9086
subst 9085 1081 8778 9006 9087
subst 9065 9079 9068 9083 9088
subst 9065 9068 8784 9078 9089
subst 9065 8784 1686 9067 9090
mp 9063 9064 9091
intro 9092
mp 8646 9061 9093
+ 830 1684
= 9095 1686
spec 8639 1684 2084
= 9095 1
+ 2018 8782
spec 8816 8782 8823
+ 2018 1684
= 9101 8775
refl 9101
law 9103
subst 9102 1684 8782 9026 9104
+ 1 1684
= 9095 9106
refl 9095
law 9108
subst 9107 830 2018 8621 9109
subst 9098 9101 9099 9105 9110
subst 9098 9099 8784 9100 9111
subst 9098 8784 1686 9067 9112
mp 9096 9097 9113
intro 9114
mp 8641 9094 9115
subst 1306 830 51 9116 8623
mp 8596 8637 9117
intro 9118
mp 2035 8595 9119
intro 9120
= 830 1685
= 8642 1685
imp 9123 89
all 9124
imp 9125 89
= 8642 5
imp 9127 89
all 9128
imp 9129 89
imp 8666 89
imp 9130 9131
spec 204 830 2084
spec 9132 1685 9133
+ 1081 1682
= 9135 1685
spec 9124 1682 2084
= 9135 1
= 1 1685
subst 9139 1685 8783 9031 9028
+ 8778 8780
= 9141 1
+ 2018 8780
+ 51 9143
= 9144 265
spec 8816 8780 8823
refl 9144
law 9147
subst 9145 9143 8782 9146 9148
spec 8830 8780 8831
subst 9142 9144 8783 9149 9150
+ 8778 1682
= 9152 8828
refl 9152
law 9154
subst 9153 1682 8780 9016 9155
+ 1 1682
= 9135 9157
refl 9135
law 9159
subst 9158 1081 8778 9006 9160
subst 9138 9152 9141 9156 9161
subst 9138 9141 8783 9151 9162
subst 9138 8783 1685 9140 9163
mp 9136 9137 9164
intro 9165
mp 9126 9134 9166
+ 1686 1
= 9168 1686
imp 9169 89
all 9170
imp 9171 89
= 8647 1742
imp 9173 89
all 9174
imp 9175 89
imp 9176 89
all 9177
imp 9178 89
spec 8669 1685 8687
spec 8698 1685 8731
mp 8696 9181 9058
mp 2026 9182 2084
mp 9179 9180 9183
mp 8646 9184 9093
+ 1686 0
= 9186 1686
spec 9170 0 2084
= 9186 1
+ 8784 0
add0 8784
law 9191
= 9186 8628
refl 9186
law 9194
subst 9193 1686 8784 9036 9195
subst 9189 9190 8784 9192 9196
subst 9189 8784 1686 9067 9197
mp 9187 9188 9198
intro 9199
mp 9172 9185 9200
mp 9122 9167 9201
intro 9202
mp 2027 9121 9203
intro 9204
= 0 51
= 265 51
imp 9207 89
all 9208
imp 9209 89
spec 2805 51 2806
= 8608 51
spec 9208 0 2084
mp 9212 9213 8612
intro 9214
mp 9210 9211 9215
= 265 1686
imp 9217 89
all 9218
imp 9219 89
+ 0 1708
= 9221 1733
imp 9222 89
all 9223
imp 9224 89
imp 9225 89
all 9226
imp 9227 89
= 9221 1953
imp 9229 89
all 9230
imp 9231 89
imp 9232 89
all 9233
imp 9234 89
imp 8665 2803
imp 9220 9236
imp 9235 9237
spec 8685 0 8686
spec 9238 51 9239
+ 2000 1732
= 9221 9241
imp 9242 89
all 9243
imp 9244 89
imp 9245 89
all 9246
imp 9247 89
imp 8387 9235
imp 9248 9249
= 9221 8699
imp 9251 89
all 9252
imp 9253 89
imp 9254 89
all 9255
imp 9256 89
imp 8677 9235
imp 9257 9258
all 9259
spec 8728 0 8729
spec 9260 2000 9261
spec 9250 51 9262
+ 0 1732
= 2001 9264
imp 9265 89
all 9266
imp 9267 89
imp 9268 89
all 9269
imp 9270 89
= 8741 9241
imp 9272 89
all 9273
imp 9274 89
imp 9275 89
all 9276
imp 9277 89
imp 8387 9278
spec 8758 2000 8759
spec 9279 0 9280
+ 2000 8762
= 9282 9264
imp 9283 89
all 9284
imp 9285 89
spec 9269 0 2084
* 1686 51
+ 0 9288
= 9282 9289
spec 9284 51 2084
= 9282 1
= 1 9289
= 9289 1
+ 0 8784
spec 3 8784 2084
= 9289 2
= 9288 1
* 8784 51
= 9299 1
* 8783 51
+ 1149 9301
= 9302 1
+ 51 9301
= 9304 265
= 9301 1
* 8782 51
+ 1149 9307
= 9308 1
+ 51 9307
= 9310 265
= 9307 1
* 8781 51
+ 1149 9313
= 9314 1
+ 51 9313
= 9316 265
= 9313 1
* 8780 51
+ 1149 9319
= 9320 1
+ 51 9319
= 9322 265
= 9319 1
* 8779 51
+ 1149 9325
= 9326 1
+ 51 9325
= 9328 265
= 9325 1
* 8778 51
+ 1149 9331
= 9332 1
+ 51 9331
= 9334 265
= 9331 1
* 2018 51
+ 1149 9337
= 9338 1
+ 51 9337
= 9340 265
= 9337 1
+ 1149 1149
= 9343 1
+ 51 1149
= 9345 265
spec 56 51 2084
refl 9345
law 9348
subst 9346 1149 51 9347 9349
+ 1 1149
= 9343 9351
refl 9343
law 9353
subst 9352 1149 51 9347 9354
subst 9344 9345 2018 9350 9355
* 2018 1
+ 55 55
= 9357 9358
* 8817 1
+ 55 59
= 9360 9361
all 9362
spec 80 51 2084
spec 9363 51 9364
spec 9359 51 9365
subst 9342 9343 2018 9356 9366
refl 9340
law 9368
subst 9341 9337 2018 9367 9369
+ 1 9337
= 9338 9371
refl 9338
law 9373
subst 9372 1149 51 9347 9374
subst 9339 9340 8778 9370 9375
* 8778 1
+ 55 9357
= 9377 9378
spec 9363 2018 9364
spec 9379 51 9380
subst 9336 9338 8778 9376 9381
refl 9334
law 9383
subst 9335 9331 8778 9382 9384
+ 1 9331
= 9332 9386
refl 9332
law 9388
subst 9387 1149 51 9347 9389
subst 9333 9334 8779 9385 9390
* 8779 1
+ 55 9377
= 9392 9393
spec 9363 8778 9364
spec 9394 51 9395
subst 9330 9332 8779 9391 9396
refl 9328
law 9398
subst 9329 9325 8779 9397 9399
+ 1 9325
= 9326 9401
refl 9326
law 9403
subst 9402 1149 51 9347 9404
subst 9327 9328 8780 9400 9405
* 8780 1
+ 55 9392
= 9407 9408
spec 9363 8779 9364
spec 9409 51 9410
subst 9324 9326 8780 9406 9411
refl 9322
law 9413
subst 9323 9319 8780 9412 9414
+ 1 9319
= 9320 9416
refl 9320
law 9418
subst 9417 1149 51 9347 9419
subst 9321 9322 8781 9415 9420
* 8781 1
+ 55 9407
= 9422 9423
spec 9363 8780 9364
spec 9424 51 9425
subst 9318 9320 8781 9421 9426
refl 9316
law 9428
subst 9317 9313 8781 9427 9429
+ 1 9313
= 9314 9431
refl 9314
law 9433
subst 9432 1149 51 9347 9434
subst 9315 9316 8782 9430 9435
* 8782 1
+ 55 9422
= 9437 9438
spec 9363 8781 9364
spec 9439 51 9440
subst 9312 9314 8782 9436 9441
refl 9310
law 9443
subst 9311 9307 8782 9442 9444
+ 1 9307
= 9308 9446
refl 9308
law 9448
subst 9447 1149 51 9347 9449
subst 9309 9310 8783 9445 9450
* 8783 1
+ 55 9437
= 9452 9453
spec 9363 8782 9364
spec 9454 51 9455
subst 9306 9308 8783 9451 9456
refl 9304
law 9458
subst 9305 9301 8783 9457 9459
+ 1 9301
= 9302 9461
refl 9302
law 9463
subst 9462 1149 51 9347 9464
subst 9303 9304 8784 9460 9465
* 8784 1
+ 55 9452
= 9467 9468
spec 9363 8783 9364
spec 9469 51 9470
subst 9300 9302 8784 9466 9471
= 9288 52
refl 9288
law 9474
subst 9473 1686 8784 9036 9475
subst 9298 9299 8784 9472 9476
refl 9289
law 9478
subst 9297 9288 8784 9477 9479
subst 9294 9295 8784 9296 9480
subst 9293 9289 8784 9481 9479
+ 8784 8762
+ 8784 1
= 9483 9484
refl 9483
law 9486
subst 9485 8762 0 9040 9487
= 9282 9044
= 2000 265
refl 2000
law 9491
subst 9490 1685 8783 9031 9492
refl 9282
law 9494
subst 9489 2000 8784 9493 9495
subst 9292 9483 9190 9488 9496
subst 9292 9190 8784 9192 9497
subst 9292 8784 9289 9482 9498
mp 9290 9291 9499
intro 9500
mp 9286 9287 9501
intro 9502
mp 9271 9281 9503
mp 9248 9263 9504
mp 2016 9505 2084
mp 9228 9240 9506
= 2000 1686
spec 9218 1685 2084
= 2000 1
subst 9510 8784 1686 9067 9493
mp 9508 9509 9511
intro 9512
mp 9220 9507 9513
mp 8641 9514 9115
mp 9206 9216 9515
intro 9516
mp 2017 9205 9517
intro 9518
= 0 1685
= 265 1685
imp 9521 89
all 9522
imp 9523 89
spec 2805 1685 2806
+ 51 1684
= 9526 1685
spec 9522 1684 2084
= 9526 1
= 9526 265
refl 9526
law 9531
subst 9530 1684 8782 9026 9532
subst 9529 8783 1685 9140 9533
mp 9527 9528 9534
intro 9535
mp 9524 9525 9536
= 9221 1742
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
all 9542
imp 9543 89
spec 9238 1685 9239
spec 9250 1685 9262
mp 9248 9546 9504
mp 2008 9547 2084
mp 9544 9545 9548
mp 9220 9549 9513
mp 9172 9550 9200
mp 9520 9537 9551
intro 9552
mp 2009 9519 9553
intro 9554
+ 1982 1732
= 9221 9556
imp 9557 89
all 9558
imp 9559 89
imp 9560 89
all 9561
imp 9562 89
imp 8298 9235
imp 9563 9564
spec 9260 1982 9261
spec 9565 51 9566
= 1983 9264
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
= 8741 9556
imp 9575 89
all 9576
imp 9577 89
imp 9578 89
all 9579
imp 9580 89
imp 8298 9581
spec 8758 1982 8759
spec 9582 0 9583
+ 1982 8762
= 9585 9264
imp 9586 89
all 9587
imp 9588 89
spec 9572 0 2084
= 9585 9289
spec 9587 51 2084
= 9585 1
= 9585 9044
= 1982 1
+ 1 51
= 1982 9596
refl 1982
law 9598
subst 9597 1685 8783 9031 9599
subst 9595 8790 8784 8878 9600
refl 9585
law 9602
subst 9594 1982 8784 9601 9603
subst 9593 9483 9190 9488 9604
subst 9593 9190 8784 9192 9605
subst 9593 8784 9289 9482 9606
mp 9591 9592 9607
intro 9608
mp 9589 9590 9609
intro 9610
mp 9574 9584 9611
mp 9563 9567 9612
mp 1998 9613 2084
mp 9228 9240 9614
mp 9220 9615 9513
mp 8641 9616 9115
mp 9206 9216 9617
intro 9618
mp 1999 9555 9619
intro 9620
spec 9565 1685 9566
mp 9563 9622 9612
mp 1990 9623 2084
mp 9544 9545 9624
mp 9220 9625 9513
mp 9172 9626 9200
mp 9520 9537 9627
intro 9628
mp 1991 9621 9629
intro 9630
= 51 1684
= 831 1684
imp 9633 89
all 9634
imp 9635 89
spec 8599 1684 8600
+ 830 1682
= 9638 1684
spec 9634 1682 2084
= 9638 1
= 1 1684
subst 9642 1684 8782 9026 9023
+ 2018 1682
= 9644 8775
refl 9644
law 9646
subst 9645 1682 8780 9016 9647
= 9638 9157
refl 9638
law 9650
subst 9649 830 2018 8621 9651
subst 9641 9644 9143 9648 9652
subst 9641 9143 8782 9146 9653
subst 9641 8782 1684 9643 9654
mp 9639 9640 9655
intro 9656
mp 9636 9637 9657
+ 1685 1
= 9659 1686
imp 9660 89
all 9661
imp 9662 89
+ 1684 1708
= 9664 1733
imp 9665 89
all 9666
imp 9667 89
imp 9668 89
all 9669
imp 9670 89
= 9664 1953
imp 9672 89
all 9673
imp 9674 89
imp 9675 89
all 9676
imp 9677 89
imp 8665 8914
imp 9663 9679
imp 9678 9680
spec 8685 1684 8686
spec 9681 51 9682
+ 1870 1732
= 9664 9684
imp 9685 89
all 9686
imp 9687 89
imp 9688 89
all 9689
imp 9690 89
imp 7915 9678
imp 9691 9692
= 9664 8699
imp 9694 89
all 9695
imp 9696 89
imp 9697 89
all 9698
imp 9699 89
imp 8677 9678
imp 9700 9701
all 9702
spec 8728 1684 8729
spec 9703 1870 9704
spec 9693 51 9705
+ 1684 1732
= 1871 9707
imp 9708 89
all 9709
imp 9710 89
imp 9711 89
all 9712
imp 9713 89
= 8741 9684
imp 9715 89
all 9716
imp 9717 89
imp 9718 89
all 9719
imp 9720 89
imp 7915 9721
spec 8758 1870 8759
spec 9722 1684 9723
+ 1870 8762
= 9725 9707
imp 9726 89
all 9727
imp 9728 89
spec 9712 0 2084
+ 1684 9288
= 9725 9731
spec 9727 51 2084
= 9725 1
+ 51 8784
+ 51 9735
+ 51 9736
+ 51 9737
+ 51 9738
+ 51 9739
+ 51 9740
= 1 9731
= 9731 1
+ 8782 8784
= 9744 1
+ 8781 8784
+ 51 9746
= 9747 265
= 9746 1
+ 8780 8784
+ 51 9750
= 9751 265
= 9750 1
+ 8779 8784
+ 51 9754
= 9755 265
= 9754 1
+ 8778 8784
+ 51 9758
= 9759 265
= 9758 1
+ 2018 8784
+ 51 9762
= 9763 265
spec 8816 8784 8823
refl 9763
law 9766
subst 9764 9762 9736 9765 9767
spec 8830 8784 8831
subst 9761 9763 9737 9768 9769
refl 9759
law 9771
subst 9760 9758 9737 9770 9772
spec 8839 8784 8840
subst 9757 9759 9738 9773 9774
refl 9755
law 9776
subst 9756 9754 9738 9775 9777
spec 8848 8784 8849
subst 9753 9755 9739 9778 9779
refl 9751
law 9781
subst 9752 9750 9739 9780 9782
spec 8857 8784 8858
subst 9749 9751 9740 9783 9784
refl 9747
law 9786
subst 9748 9746 9740 9785 9787
spec 8866 8784 8867
subst 9745 9747 9741 9788 9789
+ 8782 9288
= 9791 8864
refl 9791
law 9793
subst 9792 9288 8784 9477 9794
+ 1 9288
= 9731 9796
refl 9731
law 9798
subst 9797 1684 8782 9026 9799
subst 9743 9791 9744 9795 9800
subst 9743 9744 9741 9790 9801
subst 9742 9731 9741 9802 9799
+ 9741 0
add0 9741
law 9805
+ 9741 8762
+ 9741 1
= 9807 9808
refl 9807
law 9810
subst 9809 8762 0 9040 9811
= 9725 9044
= 1870 1
+ 8783 8783
= 9815 1
+ 8782 8783
+ 51 9817
= 9818 265
= 9817 1
+ 8781 8783
+ 51 9821
= 9822 265
= 9821 1
+ 8780 8783
+ 51 9825
= 9826 265
= 9825 1
+ 8779 8783
+ 51 9829
= 9830 265
= 9829 1
+ 8778 8783
+ 51 9833
= 9834 265
= 9833 1
+ 2018 8783
+ 51 9837
= 9838 265
spec 8816 8783 8823
refl 9838
law 9841
subst 9839 9837 9735 9840 9842
spec 8830 8783 8831
subst 9836 9838 9736 9843 9844
refl 9834
law 9846
subst 9835 9833 9736 9845 9847
spec 8839 8783 8840
subst 9832 9834 9737 9848 9849
refl 9830
law 9851
subst 9831 9829 9737 9850 9852
spec 8848 8783 8849
subst 9828 9830 9738 9853 9854
refl 9826
law 9856
subst 9827 9825 9738 9855 9857
spec 8857 8783 8858
subst 9824 9826 9739 9858 9859
refl 9822
law 9861
subst 9823 9821 9739 9860 9862
spec 8866 8783 8867
subst 9820 9822 9740 9863 9864
refl 9818
law 9866
subst 9819 9817 9740 9865 9867
spec 8875 8783 8876
subst 9816 9818 9741 9868 9869
+ 8783 1685
= 9871 8873
refl 9871
law 9873
subst 9872 1685 8783 9031 9874
+ 1 1685
= 1870 9876
refl 1870
law 9878
subst 9877 1685 8783 9031 9879
subst 9814 9871 9815 9875 9880
subst 9814 9815 9741 9870 9881
refl 9725
law 9883
subst 9813 1870 9741 9882 9884
subst 9734 9807 9804 9812 9885
subst 9734 9804 9741 9806 9886
subst 9734 9741 9731 9803 9887
mp 9732 9733 9888
intro 9889
mp 9729 9730 9890
intro 9891
mp 9714 9724 9892
mp 9691 9706 9893
mp 1980 9894 2084
mp 9671 9683 9895
= 1982 1686
spec 9661 51 2084
subst 9595 8784 1686 9067 9601
mp 9897 9898 9899
intro 9900
mp 9663 9896 9901
mp 8641 9902 9115
subst 9642 1684 51 9903 9023
mp 9632 9658 9904
intro 9905
mp 1981 9631 9906
intro 9907
+ 1577 989
+ 9909 438
+ 9910 1014
+ 9911 1708
+ 9910 17
+ 9913 1732
= 9912 9914
imp 9915 89
all 9916
imp 9917 89
imp 9918 89
all 9919
imp 9920 89
+ 17 1339
+ 9922 1708
+ 1805 1732
= 9923 9924
imp 9925 89
all 9926
imp 9927 89
imp 9928 89
all 9929
imp 9930 89
+ 1339 1708
= 9932 8699
imp 9933 89
all 9934
imp 9935 89
imp 9936 89
all 9937
imp 9938 89
imp 9931 9939
+ 1949 127
+ 17 1009
+ 9942 1708
= 9943 9924
imp 9944 89
all 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
+ 1009 1708
= 9951 8699
imp 9952 89
all 9953
imp 9954 89
imp 9955 89
all 9956
imp 9957 89
imp 9950 9958
all 9959
+ 1803 1708
= 9961 9924
imp 9962 89
all 9963
imp 9964 89
imp 9965 89
all 9966
imp 9967 89
imp 9968 8717
all 9969
all 9970
spec 1817 1686 2084
spec 9971 18 9972
spec 9960 1 9973
spec 9940 9941 9974
+ 1916 994
+ 9976 730
+ 9977 1339
+ 9978 1708
= 9979 1953
imp 9980 89
all 9981
imp 9982 89
imp 9983 89
all 9984
imp 9985 89
+ 1949 128
+ 9941 1
+ 142 5
+ 1947 9989
= 9990 1
+ 438 989
+ 127 9992
+ 1 9993
+ 1947 142
+ 9995 5
= 1 9996
= 9996 1
+ 9993 1
+ 730 994
+ 142 10000
+ 10001 5
= 10002 1
+ 1 9992
+ 127 10004
+ 142 8
+ 5 143
= 10006 10007
+ 438 8
+ 438 1
+ 5 10010
= 10009 10011
all 10012
spec 34 127 2084
spec 10013 1 10014
spec 10008 9992 10015
+ 9992 1
+ 127 10017
+ 10000 5
+ 142 10019
= 10020 143
= 10019 1
+ 1 989
+ 438 10023
+ 730 8
+ 730 1
+ 5 10026
= 10025 10027
+ 989 8
+ 989 1
+ 5 10030
= 10029 10031
all 10032
spec 34 438 2084
spec 10033 1 10034
spec 10028 989 10035
+ 438 10030
+ 994 5
+ 730 10038
= 10039 10026
+ 994 1
+ 1 994
= 10041 10042
spec 15 989 2084
spec 10043 1 10044
refl 10037
law 10046
subst 10040 10030 10023 10045 10047
+ 10000 1
+ 730 10041
= 10049 10050
+ 8492 1
= 10052 10029
all 10053
spec 23 438 2084
spec 10054 989 10055
spec 10051 1 10056
subst 10022 10037 10024 10048 10057
subst 10022 10024 10004 10036 10058
refl 10018
law 10060
subst 10021 10017 10004 10059 10061
+ 10001 1
+ 142 10049
= 10063 10064
+ 8333 1
= 10066 10009
all 10067
spec 23 127 2084
spec 10068 9992 10069
spec 10065 1 10070
subst 10003 10018 10005 10062 10071
subst 10003 10005 9994 10016 10072
= 9996 13
= 9995 1
+ 9992 127
+ 10000 142
= 10077 1
+ 127 989
+ 438 10079
+ 730 143
+ 142 10026
= 10081 10082
spec 10033 127 10034
spec 10083 989 10084
+ 438 1928
+ 730 7553
= 10087 10026
spec 10043 127 10044
refl 10086
law 10090
subst 10088 1928 10079 10089 10091
spec 10051 127 10056
subst 10078 10086 10080 10092 10093
subst 10078 10080 9993 10085 10094
+ 1 142
= 9995 10096
spec 10043 438 10044
refl 9941
law 10099
subst 10097 1949 9992 10098 10100
subst 10075 10076 9993 10095 10101
refl 9988
law 10103
subst 10074 9941 9993 10102 10104
subst 9998 9999 9994 10073 10105
subst 9997 9988 9994 10106 10104
+ 1 127
+ 9992 10108
+ 5 142
+ 10000 10110
= 10111 1
+ 1 10079
+ 438 10113
+ 142 994
+ 5 10115
+ 730 10116
= 10117 1
+ 1 10080
+ 730 10115
+ 5 10120
= 10121 8
refl 10119
law 10123
subst 10122 10080 9993 10085 10124
spec 10028 10079 10035
subst 10118 10119 9994 10125 10126
+ 989 10108
+ 438 10128
+ 994 10110
+ 730 10130
= 10131 10026
= 10130 1
+ 1 1928
+ 5 7553
= 10135 8
refl 10134
law 10137
subst 10136 1928 10079 10089 10138
+ 994 8
+ 5 10041
= 10140 10141
+ 1577 8
+ 1577 1
+ 5 10144
= 10143 10145
all 10146
spec 34 989 2084
spec 10147 1 10148
spec 10142 127 10149
subst 10133 10134 10113 10139 10150
refl 10129
law 10152
subst 10132 10128 10113 10151 10153
spec 10051 10108 10056
subst 10112 10129 10114 10154 10155
subst 10112 10114 9994 10127 10156
+ 9992 128
+ 10000 9989
= 10159 10049
= 143 10096
spec 15 127 2084
spec 10161 1 10162
refl 10158
law 10164
subst 10160 128 10108 10163 10165
+ 1 9989
= 9990 10167
refl 9987
law 10169
subst 10168 1949 9992 10098 10170
subst 9991 10158 10109 10166 10171
subst 9991 10109 9994 10157 10172
subst 9991 9994 9988 10107 10173
+ 730 127
+ 9976 10175
+ 10176 1732
= 8741 10177
imp 10178 89
all 10179
imp 10180 89
imp 10181 89
all 10182
imp 10183 89
+ 989 17
+ 10185 8333
+ 10186 127
+ 9941 18
+ 994 127
+ 10189 6916
+ 10190 142
= 10191 1
+ 17 9993
+ 5 10193
+ 9995 856
= 1 10195
= 10195 1
+ 9993 4076
+ 10001 1805
= 10199 1
+ 17 9992
+ 5 10201
+ 127 10202
+ 127 10000
+ 17 10204
+ 142 10205
= 10206 1
+ 127 10201
+ 5 10208
+ 142 10204
+ 17 10210
= 10211 25
+ 142 128
+ 127 143
= 10213 10214
spec 10013 17 10014
spec 10215 9992 10216
refl 10209
law 10218
subst 10212 10208 10193 10217 10219
+ 142 25
+ 17 143
= 10221 10222
spec 10013 5 10014
spec 10223 10201 10224
subst 10207 10209 10194 10220 10225
+ 9992 4076
+ 127 10227
+ 10000 1805
+ 142 10229
= 10230 143
= 10229 1
+ 17 989
+ 5 10233
+ 438 10234
+ 127 994
+ 17 10236
+ 730 10237
= 10238 1
+ 438 10233
+ 5 10240
+ 730 10236
+ 17 10242
= 10243 25
+ 730 128
+ 127 10026
= 10245 10246
spec 10033 17 10034
spec 10247 989 10248
refl 10241
law 10250
subst 10244 10240 10201 10249 10251
+ 730 25
+ 17 10026
= 10253 10254
spec 10033 5 10034
spec 10255 10233 10256
subst 10239 10241 10202 10252 10257
+ 989 4076
+ 438 10259
+ 994 1805
+ 730 10261
= 10262 10026
= 10261 1
+ 5 10185
+ 17 10189
= 10266 25
spec 10043 17 10044
refl 10265
law 10269
subst 10267 10185 10233 10268 10270
+ 994 25
+ 17 10041
= 10272 10273
spec 10147 5 10148
spec 10274 17 10275
subst 10264 10265 10234 10271 10276
refl 10260
law 10278
subst 10263 10259 10234 10277 10279
spec 10051 4076 10056
subst 10232 10260 10235 10280 10281
subst 10232 10235 10202 10258 10282
refl 10228
law 10284
subst 10231 10227 10202 10283 10285
spec 10065 4076 10070
subst 10200 10228 10203 10286 10287
subst 10200 10203 10194 10226 10288
+ 9993 18
+ 10001 856
= 10291 10063
= 128 10108
spec 15 17 2084
spec 10293 5 10294
refl 10290
law 10296
subst 10292 18 4076 10295 10297
+ 1 856
= 10195 10299
refl 10188
law 10301
subst 10300 9941 9993 10102 10302
subst 10197 10290 10198 10298 10303
subst 10197 10198 10194 10289 10304
subst 10196 10188 10194 10305 10302
+ 10202 127
+ 10205 142
= 10308 1
+ 10201 127
+ 5 10310
+ 10204 142
+ 17 10312
= 10313 25
= 10312 1
+ 17 10076
+ 127 10077
= 10317 128
refl 10316
law 10319
subst 10318 10076 9993 10095 10320
+ 10204 1
+ 127 10049
= 10322 10323
+ 9989 1
= 10325 10006
all 10326
spec 23 17 2084
spec 10327 9992 10328
spec 10324 127 10329
subst 10315 10316 10193 10321 10330
refl 10311
law 10332
subst 10314 10310 10193 10331 10333
+ 10205 1
+ 17 10322
= 10335 10336
+ 127 8
= 174 10338
all 10339
spec 23 5 2084
spec 10340 10201 10341
spec 10337 127 10342
subst 10309 10311 10194 10334 10343
= 10191 10096
= 10190 1
+ 5 438
+ 10233 10347
+ 17 730
+ 10236 10349
= 10350 1
+ 5 9992
+ 17 10352
+ 127 25
+ 17 128
= 10354 10355
all 10008
spec 34 17 2084
spec 10357 5 10358
spec 10356 9992 10359
+ 989 10347
+ 17 10361
+ 994 10349
+ 127 10363
= 10364 128
= 10363 1
+ 5 1949
+ 17 1947
= 10368 25
refl 10367
law 10370
subst 10369 1949 9992 10098 10371
spec 10274 438 10275
subst 10366 10367 10352 10372 10373
refl 10362
law 10375
subst 10365 10361 10352 10374 10376
+ 10236 1
+ 127 10041
= 10378 10379
spec 10327 989 10328
spec 10380 10347 10381
subst 10351 10362 10353 10377 10382
subst 10351 10353 10202 10360 10383
+ 10233 8333
+ 10236 6916
= 10386 10378
+ 1 730
= 10026 10388
spec 15 438 2084
spec 10389 5 10390
refl 10385
law 10392
subst 10387 8333 10347 10391 10393
+ 1 6916
= 10190 10395
refl 10186
law 10397
subst 10396 10185 10233 10268 10398
subst 10346 10385 10348 10394 10399
subst 10346 10348 10202 10384 10400
refl 10187
law 10402
subst 10345 10186 10202 10401 10403
subst 10192 10307 10194 10344 10404
subst 10192 10194 10188 10306 10405
+ 9976 438
+ 10407 1708
+ 9909 1938
+ 10409 1732
= 10408 10410
imp 10411 89
all 10412
imp 10413 89
imp 10414 89
all 10415
imp 10416 89
+ 1918 1928
+ 10418 438
+ 10419 1708
+ 10407 1732
= 10420 10421
imp 10422 89
all 10423
imp 10424 89
imp 10425 89
all 10426
imp 10427 89
+ 1916 438
+ 10429 7553
+ 10430 730
+ 10431 1708
+ 3735 1577
+ 10433 730
+ 10434 1732
= 10432 10435
imp 10436 89
all 10437
imp 10438 89
imp 10439 89
all 10440
imp 10441 89
+ 10434 1708
= 10443 1953
imp 10444 89
all 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
= 10432 1953
imp 10451 89
all 10452
imp 10453 89
imp 10454 89
all 10455
imp 10456 89
imp 10450 10457
imp 10442 10458
+ 3735 730
+ 10460 7563
+ 10461 989
+ 10462 1708
= 10463 8699
imp 10464 89
all 10465
imp 10466 89
imp 10467 89
all 10468
imp 10469 89
= 10463 1953
imp 10471 89
all 10472
imp 10473 89
imp 10474 89
all 10475
imp 10476 89
imp 8677 10477
imp 10470 10478
all 10479
spec 8728 10187 8729
spec 10480 1948 10481
spec 10459 9987 10482
+ 10419 1732
= 10408 10484
imp 10485 89
all 10486
imp 10487 89
imp 10488 89
all 10489
imp 10490 89
= 8741 10435
imp 10492 89
all 10493
imp 10494 89
imp 10495 89
all 10496
imp 10497 89
imp 10450 10498
spec 8758 1948 8759
spec 10499 10187 10500
+ 9976 1708
+ 10418 1732
= 10502 10503
imp 10504 89
all 10505
imp 10506 89
imp 10507 89
all 10508
imp 10509 89
+ 10433 1708
+ 10430 1732
= 10511 10512
imp 10513 89
all 10514
imp 10515 89
imp 10516 89
all 10517
imp 10518 89
+ 10433 17
+ 10520 1708
+ 10430 17
+ 10522 1732
= 10521 10523
imp 10524 89
all 10525
imp 10526 89
imp 10527 89
all 10528
imp 10529 89
imp 10519 10530
+ 3784 1916
+ 10532 1708
= 10533 8699
imp 10534 89
all 10535
imp 10536 89
imp 10537 89
all 10538
imp 10539 89
+ 10532 17
+ 10541 1708
+ 856 1732
= 10542 10543
imp 10544 89
all 10545
imp 10546 89
imp 10547 89
all 10548
imp 10549 89
imp 10540 10550
all 10551
+ 148 1708
= 10553 10543
imp 10554 89
all 10555
imp 10556 89
imp 10557 89
all 10558
imp 10559 89
imp 8717 10560
all 10561
all 10562
spec 1775 1686 2084
spec 10563 1947 10564
spec 10552 10186 10565
spec 10531 127 10566
+ 3735 1708
+ 10429 1732
= 10568 10569
imp 10570 89
all 10571
imp 10572 89
imp 10573 89
all 10574
imp 10575 89
+ 1577 1708
= 10577 1953
imp 10578 89
all 10579
imp 10580 89
imp 10581 89
all 10582
imp 10583 89
+ 10429 17
+ 10585 1732
= 10511 10586
imp 10587 89
all 10588
imp 10589 89
imp 10590 89
all 10591
imp 10592 89
imp 10584 10593
imp 10576 10594
+ 3784 1708
+ 10460 1732
= 10596 10597
imp 10598 89
all 10599
imp 10600 89
imp 10601 89
all 10602
imp 10603 89
+ 3784 127
+ 10605 1708
+ 10460 17
+ 10607 1732
= 10606 10608
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
all 10613
imp 10614 89
imp 8677 10615
imp 10604 10616
all 10617
+ 3834 1708
+ 142 1732
= 10619 10620
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
all 10625
imp 10626 89
+ 3834 127
+ 10628 1708
+ 148 1732
= 10629 10630
imp 10631 89
all 10632
imp 10633 89
imp 10634 89
all 10635
imp 10636 89
imp 8677 10637
imp 10627 10638
all 10639
all 10640
+ 438 1708
= 10642 10620
imp 10643 89
all 10644
imp 10645 89
imp 10646 89
all 10647
imp 10648 89
+ 1899 1708
= 10650 10630
imp 10651 89
all 10652
imp 10653 89
imp 10654 89
all 10655
imp 10656 89
imp 8677 10657
imp 10649 10658
all 10659
all 10660
all 10661
spec 1914 1686 2084
spec 10662 994 10663
spec 10641 10185 10664
spec 10618 730 10665
spec 10595 8333 10666
mp 1926 10667 2084
mp 1936 10668 2084
mp 10510 10567 10669
mp 10491 10501 10670
mp 10428 10483 10671
+ 9909 142
= 1 10673
refl 1948
law 10675
subst 10674 1948 1950 2084 10676
+ 989 1708
+ 10175 1732
= 10678 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
+ 10233 1708
+ 17 10175
+ 10688 1732
= 10687 10689
imp 10690 89
all 10691
imp 10692 89
imp 10693 89
all 10694
imp 10695 89
imp 10686 10696
= 1927 8699
imp 10698 89
all 10699
imp 10700 89
imp 10701 89
all 10702
imp 10703 89
+ 17 994
+ 10705 1708
= 10706 9924
imp 10707 89
all 10708
imp 10709 89
imp 10710 89
all 10711
imp 10712 89
imp 10704 10713
all 10714
imp 8717 9968
all 10716
all 10717
spec 1822 1686 2084
spec 10718 142 10719
spec 10715 128 10720
spec 10697 1949 10721
mp 1946 10722 2084
subst 10184 1950 1948 10677 10723
subst 10450 9987 9987 10170 10724
mp 10417 10672 10725
subst 10184 10187 10188 10406 10726
subst 9986 9987 9988 10174 10727
mp 9921 9975 10728
intro 10729
intro 10730
intro 10731
intro 10732
gen 10733
gen 10734
gen 10735
gen 10736
gen 10737
gen 10738
gen 10739
gen 10740
gen 10741
mp 1973 9908 10742
intro 10743
+ 1014 1523
= 10745 1901
imp 10746 89
all 10747
imp 10748 89
imp 10749 89
all 10750
imp 10751 89
+ 1014 1881
= 1900 10753
imp 10754 89
all 10755
imp 10756 89
imp 10757 89
all 10758
imp 10759 89
+ 2362 1501
+ 1339 1008
= 10761 10762
imp 10763 89
all 10764
imp 10765 89
imp 10766 89
all 10767
imp 10768 89
+ 1339 1501
+ 17 1008
= 10770 10771
imp 10772 89
all 10773
imp 10774 89
imp 10775 89
all 10776
imp 10777 89
= 10761 10771
imp 10779 89
all 10780
imp 10781 89
imp 10782 89
all 10783
imp 10784 89
imp 10778 10785
imp 10769 10786
* 994 5
+ 1949 10788
+ 127 1490
= 10789 10790
imp 10791 89
all 10792
imp 10793 89
imp 10794 89
all 10795
imp 10796 89
+ 127 10788
+ 17 1490
= 10798 10799
imp 10800 89
all 10801
imp 10802 89
imp 10803 89
all 10804
imp 10805 89
= 10789 10799
imp 10807 89
all 10808
imp 10809 89
imp 10810 89
all 10811
imp 10812 89
imp 10806 10813
imp 10797 10814
all 10815
* 1577 5
+ 142 10817
+ 127 3825
= 10818 10819
imp 10820 89
all 10821
imp 10822 89
imp 10823 89
all 10824
imp 10825 89
+ 127 10817
+ 17 3825
= 10827 10828
imp 10829 89
all 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
= 10818 10828
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
all 10840
imp 10841 89
imp 10835 10842
imp 10826 10843
all 10844
all 10845
spec 470 142 2084
spec 10846 150 10847
spec 10816 18 10848
spec 10787 25 10849
+ 730 1501
+ 438 1008
= 10851 10852
imp 10853 89
all 10854
imp 10855 89
imp 10856 89
all 10857
imp 10858 89
+ 6916 1501
+ 1938 1008
= 10860 10861
imp 10862 89
all 10863
imp 10864 89
imp 10865 89
all 10866
imp 10867 89
imp 10859 10868
+ 989 10788
= 10870 10790
imp 10871 89
all 10872
imp 10873 89
imp 10874 89
all 10875
imp 10876 89
+ 10185 10788
+ 856 1490
= 10878 10879
imp 10880 89
all 10881
imp 10882 89
imp 10883 89
all 10884
imp 10885 89
imp 10877 10886
all 10887
+ 148 10817
+ 856 3825
= 10889 10890
imp 10891 89
all 10892
imp 10893 89
imp 10894 89
all 10895
imp 10896 89
imp 10826 10897
all 10898
all 10899
spec 1775 142 2084
spec 10900 127 10901
spec 10888 17 10902
spec 10869 5 10903
mp 1889 10904 2084
mp 10760 10850 10905
+ 142 1501
+ 127 1008
= 10907 10908
imp 10909 89
all 10910
imp 10911 89
imp 10912 89
all 10913
imp 10914 89
+ 1803 1501
+ 1805 1008
= 10916 10917
imp 10918 89
all 10919
imp 10920 89
imp 10921 89
all 10922
imp 10923 89
imp 10915 10924
+ 438 10788
= 10926 10790
imp 10927 89
all 10928
imp 10929 89
imp 10930 89
all 10931
imp 10932 89
+ 17 438
+ 10934 10788
+ 1805 1490
= 10935 10936
imp 10937 89
all 10938
imp 10939 89
imp 10940 89
all 10941
imp 10942 89
imp 10933 10943
all 10944
+ 1803 10817
+ 1805 3825
= 10946 10947
imp 10948 89
all 10949
imp 10950 89
imp 10951 89
all 10952
imp 10953 89
imp 10826 10954
all 10955
all 10956
spec 1822 142 2084
spec 10957 5 10958
spec 10945 1 10959
spec 10925 17 10960
mp 1898 10961 2084
mp 10752 10906 10962
intro 10963
intro 10964
gen 10965
gen 10966
gen 10967
gen 10968
gen 10969
mp 1915 10744 10970
intro 10971
= 1684 1685
= 9659 1685
imp 10974 89
all 10975
imp 10976 89
= 9659 5
imp 10978 89
all 10979
imp 10980 89
imp 8914 89
imp 10981 10982
spec 204 1684 2084
spec 10983 1685 10984
+ 1685 0
= 10986 1685
spec 10975 0 2084
= 10986 1
= 10986 8628
refl 10986
law 10991
subst 10990 1685 8783 9031 10992
subst 10989 8881 8783 8885 10993
subst 10989 8783 1685 9140 10994
mp 10987 10988 10995
intro 10996
mp 10977 10985 10997
= 9664 1742
imp 10999 89
all 11000
imp 11001 89
imp 11002 89
all 11003
imp 11004 89
spec 9681 1685 9682
spec 9693 1685 9705
mp 9691 11007 9893
mp 1878 11008 2084
mp 11005 11006 11009
mp 9663 11010 9901
mp 9172 11011 9200
mp 10973 10998 11012
intro 11013
mp 1879 10972 11014
intro 11015
= 8 127
imp 11017 89
all 11018
imp 11019 89
imp 11020 615
imp 136 11021
spec 229 5 2084
spec 11022 1 11023
= 594 10110
imp 11025 89
all 11026
imp 11027 89
imp 11028 136
imp 465 11029
= 184 10347
imp 11031 89
all 11032
imp 11033 89
imp 11034 123
imp 1898 11035
all 11036
spec 1858 17 2084
spec 11037 5 11038
spec 11030 1 11039
mp 482 11040 2084
= 128 1850
imp 11042 89
all 11043
imp 11044 89
= 594 142
imp 11046 89
all 11047
imp 11048 89
= 143 5
imp 11050 89
all 11051
imp 11052 89
= 594 5
imp 11054 89
all 11055
imp 11056 89
imp 11053 11057
imp 11049 11058
= 573 17
imp 11060 89
all 11061
imp 11062 89
= 573 5
imp 11064 89
all 11065
imp 11066 89
imp 123 11067
imp 11063 11068
all 11069
spec 140 6 2084
spec 11070 17 11071
spec 11059 42 11072
mp 1863 11073 2084
spec 11043 1 2084
spec 10293 1 10294
mp 4278 11075 11076
intro 11077
mp 11045 11074 11078
mp 1854 11041 11079
mp 123 11024 11080
= 7 1805
imp 11082 89
all 11083
imp 11084 89
= 184 10110
imp 11086 89
all 11087
imp 11088 89
imp 11089 123
imp 458 11090
spec 11037 1 11038
spec 11091 5 11092
+ 142 441
= 1494 11094
imp 11095 89
all 11096
imp 11097 89
imp 11098 89
all 11099
imp 11100 89
imp 465 11101
+ 17 1523
+ 127 1881
= 11103 11104
imp 11105 89
all 11106
imp 11107 89
imp 11108 89
all 11109
imp 11110 89
imp 1898 11111
all 11112
spec 494 17 2084
spec 11113 5 11114
spec 11102 1 11115
mp 482 11116 2084
mp 491 11093 11117
= 128 1805
imp 11119 89
all 11120
imp 11121 89
imp 11053 201
imp 662 11123
= 594 17
imp 11125 89
all 11126
imp 11127 89
imp 123 11057
imp 11128 11129
all 11130
spec 140 208 2084
spec 11131 17 11132
spec 11124 4076 11133
mp 299 11134 2084
= 18 4076
spec 11120 5 2084
mp 11136 11137 10295
intro 11138
mp 11122 11135 11139
mp 11085 11118 11140
mp 219 11081 11141
intro 11142
intro 11143
intro 11144
gen 11145
gen 11146
gen 11147
mp 1869 11016 11148
intro 11149
= 184 17
imp 11151 89
all 11152
imp 11153 89
spec 196 5 2084
+ 1850 1
= 11156 17
imp 11157 89
all 11158
imp 11159 89
= 594 1803
imp 11161 89
all 11162
imp 11163 89
+ 1803 1
= 11165 5
imp 11166 89
all 11167
imp 11168 89
imp 11169 11057
imp 11164 11170
spec 11070 42 11071
spec 11171 5 11172
mp 1854 11173 2084
imp 201 11169
imp 458 11175
+ 10934 1
= 11177 5
imp 11178 89
all 11179
imp 11180 89
imp 201 11181
imp 1898 11182
all 11183
spec 1848 17 2084
spec 11184 1 11185
spec 11176 5 11186
mp 491 11187 11117
imp 136 89
imp 11189 299
spec 570 5 2084
spec 11190 1 11191
mp 215 11192 2084
mp 349 11188 11193
mp 11160 11174 11194
mp 11154 11155 11195
intro 11196
dne 11197
intro 11198
intro 11199
gen 11200
gen 11201
gen 11202
mp 1859 11150 11203
intro 11204
= 25 183
imp 11206 89
all 11207
imp 11208 89
= 128 277
imp 11210 89
all 11211
imp 11212 89
imp 11057 136
imp 11213 11214
= 143 17
imp 11216 89
all 11217
imp 11218 89
imp 123 11053
imp 11219 11220
all 11221
spec 140 5 2084
spec 11222 6 11223
spec 11215 1 11224
spec 117 5 2084
mp 11209 11225 11226
mp 201 11227 2084
+ 127 142
+ 11229 1
= 11230 17
imp 11231 89
all 11232
imp 11233 89
= 174 17
imp 11235 89
all 11236
imp 11237 89
= 11230 150
imp 11239 89
all 11240
imp 11241 89
+ 142 438
+ 11243 1
= 11244 148
imp 11245 89
all 11246
imp 11247 89
= 149 5
imp 11249 89
all 11250
imp 11251 89
= 11244 5
imp 11253 89
all 11254
imp 11255 89
imp 11252 11256
imp 11248 11257
+ 438 730
+ 11259 1
= 11260 17
imp 11261 89
all 11262
imp 11263 89
= 11260 5
imp 11265 89
all 11266
imp 11267 89
imp 123 11268
imp 11264 11269
all 11270
spec 140 1805 2084
spec 11271 25 11272
spec 11258 5 11273
= 128 127
imp 11275 89
all 11276
imp 11277 89
= 143 142
imp 11279 89
all 11280
imp 11281 89
= 10010 5
imp 11283 89
all 11284
imp 11285 89
= 11244 9989
imp 11287 89
all 11288
imp 11289 89
imp 11286 11290
imp 11282 11291
= 10010 438
imp 11293 89
all 11294
imp 11295 89
+ 1938 1
= 11297 8333
imp 11298 89
all 11299
imp 11300 89
imp 123 11301
imp 11296 11302
all 11303
= 10026 127
imp 11305 89
all 11306
imp 11307 89
+ 6916 1
= 11309 150
imp 11310 89
all 11311
imp 11312 89
imp 123 11313
imp 11308 11314
all 11315
all 11316
spec 159 17 2084
spec 11317 17 11318
spec 11304 127 11319
spec 11292 1 11320
spec 107 17 2084
mp 11278 11321 11322
imp 207 11286
imp 927 11324
spec 1072 127 2084
spec 11325 1 11326
+ 148 441
= 440 11328
imp 11329 89
all 11330
imp 11331 89
imp 11332 89
all 11333
imp 11334 89
imp 11335 2148
imp 2148 11335
imp 11337 89
imp 11336 11338
+ 1938 1881
= 1880 11340
imp 11341 89
all 11342
imp 11343 89
imp 11344 89
all 11345
imp 11346 89
imp 11347 927
imp 927 11347
imp 11349 89
imp 11348 11350
imp 11351 89
+ 127 1501
+ 856 1008
= 11353 11354
imp 11355 89
all 11356
imp 11357 89
imp 11358 89
all 11359
imp 11360 89
= 1881 5
imp 11362 89
all 11363
imp 11364 89
imp 11361 11365
imp 11365 11361
imp 11367 89
imp 11366 11368
imp 11369 89
all 11370
spec 1838 127 2084
spec 11371 17 11372
spec 11352 1 11373
mp 11336 2084 2084
intro 11375
intro 11376
mp 11339 11374 11377
intro 11378
dne 11379
= 1880 1891
imp 11381 89
all 11382
imp 11383 89
imp 11384 89
all 11385
imp 11386 89
= 1 150
refl 25
law 11389
subst 11388 25 5 2084 11390
subst 11387 5 25 11391 2084
mp 11335 11380 11392
mp 2148 11327 11393
mp 207 11394 2084
mp 11053 11323 11395
mp 11242 11274 11396
= 150 1
imp 11398 11252
spec 125 25 2084
spec 11399 5 11400
mp 120 11401 2084
mp 11238 11397 11402
intro 11403
= 127 1
imp 11405 89
imp 11067 11406
spec 204 17 2084
spec 11407 5 11408
mp 11128 11409 2084
= 2255 1
= 2255 128
subst 11412 0 1 2550 2499
subst 11411 25 5 2084 11413
subst 11405 2274 5 11414 2500
mp 37 11410 11415
intro 11416
mp 207 11404 11417
mp 11234 2084 11418
intro 11419
gen 11420
mp 122 11228 11421
intro 11422
dne 11423
intro 11424
intro 11425
gen 11426
gen 11427
gen 11428
mp 1849 11205 11429
intro 11430
+ 0 474
= 483 11432
imp 11433 89
all 11434
imp 11435 89
imp 11436 89
all 11437
imp 11438 89
+ 0 441
= 1494 11440
imp 11441 89
all 11442
imp 11443 89
imp 11444 89
all 11445
imp 11446 89
imp 11447 2148
spec 436 17 2084
spec 11448 1 11449
+ 856 472
+ 2255 474
= 11451 11452
imp 11453 89
all 11454
imp 11455 89
imp 11456 89
all 11457
imp 11458 89
+ 1805 439
+ 2274 441
= 11460 11461
imp 11462 89
all 11463
imp 11464 89
imp 11465 89
all 11466
imp 11467 89
= 450 11440
imp 11469 89
all 11470
imp 11471 89
imp 11472 89
all 11473
imp 11474 89
imp 11468 11475
+ 1803 1523
+ 1805 1881
= 11477 11478
imp 11479 89
all 11480
imp 11481 89
imp 11482 89
all 11483
imp 11484 89
+ 142 1523
= 11486 11104
imp 11487 89
all 11488
imp 11489 89
imp 11490 89
all 11491
imp 11492 89
imp 11485 11493
all 11494
imp 10924 10915
all 11496
all 11497
spec 1817 17 2084
spec 11498 1 11499
spec 11495 0 11500
spec 11476 5 11501
+ 1014 439
= 11503 451
imp 11504 89
all 11505
imp 11506 89
imp 11507 89
all 11508
imp 11509 89
refl 8
law 11511
spec 11102 8 11115
mp 1831 11513 2084
subst 11101 8 8 11512 11514
subst 11510 5 2271 2524 11515
mp 11459 11502 11516
mp 11439 11450 11517
intro 11518
mp 1832 2084 11519
= 11451 484
imp 11521 89
all 11522
imp 11523 89
imp 11524 89
all 11525
imp 11526 89
+ 1014 441
= 1494 11528
imp 11529 89
all 11530
imp 11531 89
imp 11532 89
all 11533
imp 11534 89
imp 11510 11535
spec 11113 8 11114
spec 11536 5 11537
+ 2250 441
= 1494 11539
imp 11540 89
all 11541
imp 11542 89
imp 11543 89
all 11544
imp 11545 89
imp 11475 11468
imp 11493 11485
all 11548
all 10925
all 11550
spec 1822 17 2084
spec 11551 1 11552
spec 11549 0 11553
spec 11547 5 11554
imp 2148 11447
spec 507 17 2084
spec 11556 1 11557
mp 411 11558 2084
mp 11439 11555 11559
subst 11546 8 8 11512 11560
subst 11510 2271 5 2521 11561
mp 11527 11538 11562
intro 11563
mp 1833 11520 11564
intro 11565
gen 11566
gen 11567
gen 11568
mp 1839 11431 11569
intro 11570
+ 127 438
+ 11572 1523
+ 11229 1881
= 11573 11574
imp 11575 89
all 11576
imp 11577 89
imp 11578 89
all 11579
imp 11580 89
+ 142 730
+ 11582 1501
+ 11243 1008
= 11583 11584
imp 11585 89
all 11586
imp 11587 89
imp 11588 89
all 11589
imp 11590 89
+ 11572 3814
= 11592 11574
imp 11593 89
all 11594
imp 11595 89
spec 11589 5 2084
spec 11594 1 2084
= 11592 1
+ 17 440
+ 438 3814
+ 127 11601
= 11602 1
+ 17 442
+ 127 11486
= 11605 1
+ 2996 1805
+ 11229 1523
= 1 11608
= 11608 1
+ 1805 2996
* 5 730
+ 11229 11612
= 11613 1
+ 2996 127
+ 17 11615
+ 11612 1
+ 127 11617
+ 11612 128
= 11618 11619
spec 10357 2996 10358
spec 11620 127 11621
+ 127 2996
+ 17 11623
+ 142 11612
+ 127 11625
= 11626 128
spec 10161 2996 10162
refl 11624
law 11629
subst 11627 11623 11615 11628 11630
= 11230 10214
spec 10327 127 10328
spec 11632 2996 11633
subst 11614 11624 11616 11631 11634
subst 11614 11616 11607 11622 11635
= 11608 11230
spec 5473 1 5474
refl 1806
law 11639
subst 11637 441 2996 11638 11640
subst 11610 11611 11607 11636 11641
subst 11609 1806 11607 11642 11640
= 11605 128
= 11486 1
= 11486 143
refl 442
law 11647
subst 11646 441 2996 11638 11648
subst 11645 11623 11615 11628 11649
refl 11604
law 11651
subst 11644 442 11615 11650 11652
subst 11606 11616 11607 11622 11653
subst 11606 11607 1806 11643 11654
= 11602 128
refl 11600
law 11657
subst 11656 440 442 2084 11658
subst 11603 11604 1806 11655 11659
* 5 438
+ 11661 1803
= 1 11602
+ 11661 142
+ 17 11664
+ 4169 1
+ 127 11666
+ 4169 128
= 11667 11668
spec 10357 11661 10358
spec 11669 142 11670
= 11601 1
+ 142 11661
+ 1 438
= 10010 11674
spec 15 142 2084
spec 11675 11661 11676
= 11601 10010
spec 5473 5 5474
refl 440
law 11680
subst 11678 439 11661 11679 11681
subst 11672 11673 11664 11677 11682
subst 11656 440 11664 11683 11658
subst 11603 11665 11662 11671 11684
subst 11663 11600 11662 11685 11658
+ 1803 11661
+ 11572 4169
= 11688 1
+ 17 11673
+ 438 4169
+ 127 11691
= 11692 128
refl 11690
law 11694
subst 11693 11673 11664 11677 11695
+ 11572 1
+ 127 10010
= 11697 11698
spec 10327 142 10328
spec 11699 11661 11700
subst 11689 11690 11665 11696 11701
subst 11689 11665 11662 11671 11702
= 11592 11697
refl 1804
law 11705
subst 11704 439 11661 11679 11706
subst 11599 11687 11662 11703 11707
subst 11599 11662 11600 11686 11708
subst 11599 11600 1806 11660 11709
mp 1807 11598 11710
intro 11711
mp 11596 11597 11712
intro 11713
mp 11591 2084 11714
intro 11715
gen 11716
mp 445 2084 11717
intro 11718
dne 11719
mp 11581 2084 11720
intro 11721
gen 11722
mp 448 2084 11723
intro 11724
dne 11725
intro 11726
gen 11727
gen 11728
gen 11729
gen 11730
mp 1823 11571 11731
intro 11732
= 11601 1882
imp 11734 89
all 11735
imp 11736 89
spec 10857 5 2084
spec 11735 1 2084
= 11600 11604
+ 1 11601
+ 1 11486
= 11741 11742
= 11601 11486
imp 11743 11744
+ 730 1496
+ 1 11746
= 11747 13
= 11746 5
imp 11748 11749
all 11750
spec 46 440 2084
spec 11751 442 11752
spec 11745 17 11753
= 1 11605
subst 11755 11604 11607 11654 11652
subst 11610 11607 11604 11756 11642
subst 11599 1806 11604 11757 2084
= 1 11592
subst 11759 1804 11662 11708 11706
subst 11603 11662 1804 11760 11685
subst 11603 1804 11604 11758 11761
mp 11740 11754 11762
mp 443 11739 11763
intro 11764
mp 11737 11738 11765
intro 11766
mp 10859 2084 11767
intro 11768
gen 11769
mp 1809 2084 11770
intro 11771
dne 11772
mp 1889 2084 11773
intro 11774
gen 11775
mp 1812 2084 11776
intro 11777
dne 11778
intro 11779
gen 11780
gen 11781
gen 11782
gen 11783
mp 1818 11733 11784
intro 11785
+ 2581 1708
= 11787 1733
imp 11788 89
all 11789
imp 11790 89
imp 11791 89
all 11792
imp 11793 89
imp 11794 89
= 11787 1742
imp 11796 89
all 11797
imp 11798 89
imp 11799 89
all 11800
imp 11801 89
imp 11795 11802
+ 2331 1708
= 11804 1953
imp 11805 89
all 11806
imp 11807 89
imp 11808 89
all 11809
imp 11810 89
+ 2243 1685
+ 2240 1685
= 1 11813
= 11813 1
+ 0 8783
spec 3 8783 2084
+ 0 1685
= 11818 2
refl 11818
law 11820
subst 11819 1685 8783 9031 11821
= 11813 9876
refl 11812
law 11824
subst 11823 2243 0 2720 11825
subst 11815 11818 11816 11822 11826
subst 11815 11816 8783 11817 11827
subst 11814 11812 8783 11828 11825
subst 8896 8783 11812 11829 9031
= 8741 1742
imp 11831 89
all 11832
imp 11833 89
imp 11834 89
all 11835
imp 11836 89
= 1730 1
= 1 2222
subst 11839 2229 2908 3635 3632
subst 11838 2908 2229 11840 2956
subst 11837 844 2229 11841 2084
subst 11811 1685 11812 11830 11842
subst 8269 0 1 2550 11843
intro 11844
intro 11845
mp 11795 2084 2084
mp 11802 11846 11847
mp 1798 2084 11848
intro 11849
+ 2243 51
+ 2240 51
= 1 11852
= 11852 1
+ 0 51
spec 3 51 2084
= 11852 9596
refl 11851
law 11858
subst 11857 2243 0 2720 11859
subst 11854 11855 51 11856 11860
subst 11853 11851 51 11861 11859
= 8741 1733
imp 11863 89
all 11864
imp 11865 89
imp 11866 89
all 11867
imp 11868 89
subst 11869 844 2229 11841 2084
subst 11811 51 11851 11862 11870
subst 8259 0 1 2550 11871
mp 1787 2084 11872
intro 11873
dne 11874
intro 11875
mp 1798 2084 11876
intro 11877
mp 11795 11850 11878
intro 11879
dne 11880
intro 11881
spec 1751 5 2084
mp 1645 11883 2084
mp 11803 11882 11884
intro 11885
subst 8249 1 0 2084 2084
subst 1650 2271 5 2521 11887
mp 1645 11886 11888
intro 11889
mp 886 2084 2084
mp 206 11890 11891
mp 1798 2084 11892
intro 11893
+ 1368 1708
+ 1378 51
+ 11896 1732
= 11895 11897
imp 11898 89
all 11899
imp 11900 89
imp 11901 89
all 11902
imp 11903 89
+ 1143 1027
* 11905 0
+ 2279 2293
* 11907 127
+ 11906 11908
+ 11909 1708
= 11910 1953
imp 11911 89
all 11912
imp 11913 89
imp 11914 89
all 11915
imp 11916 89
+ 1674 51
+ 2247 51
+ 844 51
= 11920 1
+ 51 2585
+ 2588 51
= 1 11923
= 11923 1
+ 2585 51
+ 1 2908
= 4355 11927
spec 15 2585 2084
spec 11928 51 11929
= 11923 9596
refl 11919
law 11932
subst 11931 2247 2585 2657 11933
subst 11925 11926 11922 11930 11934
subst 11924 11919 11922 11935 11933
= 11920 9596
refl 11918
law 11938
subst 11937 1674 2585 2606 11939
subst 11921 11926 11922 11930 11940
subst 11921 11922 11919 11936 11941
+ 2581 51
+ 11943 1732
= 8741 11944
imp 11945 89
all 11946
imp 11947 89
imp 11948 89
all 11949
imp 11950 89
= 1 2578
subst 11952 2236 0 3596 3593
+ 1730 51
+ 11954 1732
= 1983 11955
imp 11956 89
all 11957
imp 11958 89
imp 11959 89
all 11960
imp 11961 89
spec 9565 11918 9566
= 8741 9264
imp 11964 89
all 11965
imp 11966 89
imp 11967 89
all 11968
imp 11969 89
= 1 1982
subst 11971 1982 8784 9601 9599
subst 8789 8784 1982 11972 9036
spec 1761 1686 2084
subst 11970 1686 1982 11973 11974
subst 8298 0 0 4045 11975
mp 9574 9584 11976
mp 9563 11963 11977
+ 11954 1708
= 11979 9556
imp 11980 89
all 11981
imp 11982 89
imp 11983 89
all 11984
imp 11985 89
+ 11943 1708
= 11987 1953
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
all 11992
imp 11993 89
imp 11994 11951
spec 8758 11918 8759
spec 11995 1982 11996
+ 2581 17
+ 11998 1708
+ 1685 17
+ 12000 1732
= 11999 12001
imp 12002 89
all 12003
imp 12004 89
imp 12005 89
all 12006
imp 12007 89
imp 11802 12008
+ 2791 1708
= 12010 8699
imp 12011 89
all 12012
imp 12013 89
imp 12014 89
all 12015
imp 12016 89
+ 2791 17
+ 12018 1708
= 12019 10543
imp 12020 89
all 12021
imp 12022 89
imp 12023 89
all 12024
imp 12025 89
imp 12017 12026
all 12027
spec 10563 1674 10564
spec 12028 1685 12029
spec 12009 51 12030
mp 1749 12031 2084
mp 11986 11997 12032
mp 11962 11978 12033
subst 11951 0 2236 11953 12034
subst 11917 11918 11919 11942 12035
subst 11904 0 5 2529 12036
mp 1787 2084 12037
intro 12038
dne 12039
intro 12040
intro 12041
mp 1741 2084 2084
mp 1749 12042 12043
mp 1798 2084 12044
intro 12045
+ 1378 1685
+ 12047 1732
= 11895 12048
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
all 12053
imp 12054 89
+ 1674 1685
+ 2247 1685
+ 844 1685
= 12058 1
+ 51 11922
+ 51 12060
+ 51 12061
+ 51 12062
+ 51 12063
+ 51 12064
+ 51 12065
+ 2588 1685
= 1 12067
= 12067 1
+ 2585 8783
+ 2908 8783
= 12071 1
+ 2585 8782
+ 51 12073
+ 2908 8782
+ 51 12075
= 12076 265
= 12075 1
+ 2585 8781
+ 51 12079
+ 2908 8781
+ 51 12081
= 12082 265
= 12081 1
+ 2585 8780
+ 51 12085
+ 2908 8780
+ 51 12087
= 12088 265
= 12087 1
+ 2585 8779
+ 51 12091
+ 2908 8779
+ 51 12093
= 12094 265
= 12093 1
+ 2585 8778
+ 51 12097
+ 2908 8778
+ 51 12099
= 12100 265
= 12099 1
+ 2585 2018
+ 51 12103
+ 2908 2018
+ 51 12105
= 12106 265
= 12105 1
+ 51 11926
+ 2908 51
+ 51 12110
= 12111 265
refl 12109
law 12113
subst 12112 11926 11922 11930 12114
+ 2908 265
+ 51 4355
= 12116 12117
+ 5 3612
= 4889 12119
all 12120
spec 34 2585 2084
spec 12121 51 12122
spec 12118 51 12123
subst 12108 12109 12060 12115 12124
refl 12104
law 12126
subst 12107 12103 12060 12125 12127
spec 12118 2018 12123
subst 12102 12104 12061 12128 12129
refl 12098
law 12131
subst 12101 12097 12061 12130 12132
spec 12118 8778 12123
subst 12096 12098 12062 12133 12134
refl 12092
law 12136
subst 12095 12091 12062 12135 12137
spec 12118 8779 12123
subst 12090 12092 12063 12138 12139
refl 12086
law 12141
subst 12089 12085 12063 12140 12142
spec 12118 8780 12123
subst 12084 12086 12064 12143 12144
refl 12080
law 12146
subst 12083 12079 12064 12145 12147
spec 12118 8781 12123
subst 12078 12080 12065 12148 12149
refl 12074
law 12151
subst 12077 12073 12065 12150 12152
spec 12118 8782 12123
subst 12072 12074 12066 12153 12154
+ 2585 1685
+ 2908 1685
= 12157 4355
refl 12156
law 12159
subst 12158 1685 8783 9031 12160
= 12067 9876
refl 12057
law 12163
subst 12162 2247 2585 2657 12164
subst 12069 12156 12070 12161 12165
subst 12069 12070 12066 12155 12166
subst 12068 12057 12066 12167 12164
= 12058 9876
refl 12056
law 12170
subst 12169 1674 2585 2606 12171
subst 12059 12156 12070 12161 12172
subst 12059 12070 12066 12155 12173
subst 12059 12066 12057 12168 12174
+ 2581 1685
+ 12176 1732
= 8741 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
all 12182
imp 12183 89
+ 1730 1685
+ 12185 1732
= 2001 12186
imp 12187 89
all 12188
imp 12189 89
imp 12190 89
all 12191
imp 12192 89
spec 9250 12056 9262
= 1 2000
subst 12195 2000 8784 9493 9492
subst 8789 8784 2000 12196 9036
subst 11970 1686 2000 12197 11974
subst 8387 0 0 4045 12198
mp 9271 9281 12199
mp 9248 12194 12200
+ 12185 1708
= 12202 9241
imp 12203 89
all 12204
imp 12205 89
imp 12206 89
all 12207
imp 12208 89
+ 12176 1708
= 12210 1953
imp 12211 89
all 12212
imp 12213 89
imp 12214 89
all 12215
imp 12216 89
imp 12217 12184
spec 8758 12056 8759
spec 12218 2000 12219
+ 51 17
+ 12221 1732
= 11999 12222
imp 12223 89
all 12224
imp 12225 89
imp 12226 89
all 12227
imp 12228 89
imp 11794 12229
spec 12028 51 12029
spec 12230 1685 12231
mp 1740 12232 2084
mp 12209 12220 12233
mp 12193 12201 12234
subst 12184 0 2236 11953 12235
subst 11917 12056 12057 12175 12236
subst 12055 0 5 2529 12237
intro 12238
mp 1798 2084 12239
intro 12240
mp 1741 12046 12241
intro 12242
dne 12243
intro 12244
spec 1751 1 2084
mp 1650 12246 2084
mp 1750 12245 12247
intro 12248
= 1394 4076
imp 12250 89
all 12251
imp 12252 89
imp 12253 89
subst 12254 5 0 2084 2084
subst 1650 2 1 2542 12255
mp 1650 12249 12256
mp 1798 2084 12257
intro 12258
mp 886 11894 12259
intro 12260
dne 12261
intro 12262
imp 716 206
imp 4265 12264
spec 889 5 2084
spec 12265 1 12266
mp 99 12267 2084
mp 887 12263 12268
intro 12269
intro 12270
gen 12271
gen 12272
mp 1802 11786 12273
intro 12274
+ 1899 3814
= 12276 10753
imp 12277 89
all 12278
imp 12279 89
spec 10767 5 2084
spec 12278 1 2084
= 12276 1
+ 440 17
+ 11601 127
= 12285 1
+ 442 17
+ 11486 127
= 12288 1
= 1 10745
= 10745 1
+ 1 1523
= 10745 12292
spec 10161 17 10162
refl 1764
law 12295
subst 12293 856 1805 12294 12296
subst 12291 1806 11611 11641 12297
subst 12291 11611 11607 11636 12298
subst 12290 1764 11607 12299 12296
+ 11615 17
+ 11612 142
+ 12302 127
= 12303 1
+ 2996 856
+ 11612 1014
= 12306 11617
refl 12305
law 12308
subst 12307 856 1805 12294 12309
+ 12302 1
+ 11612 143
= 12311 12312
* 17 989
+ 12314 5
+ 12315 1
+ 12314 8
= 12316 12317
all 12318
spec 23 2996 2084
spec 12319 127 12320
spec 12313 17 12321
subst 12304 12305 11607 12310 12322
= 12288 10108
refl 12287
law 12325
subst 12324 442 11615 11650 12326
subst 12289 12301 11607 12323 12327
subst 12289 11607 1764 12300 12328
= 12285 10108
refl 12284
law 12331
subst 12330 440 442 2084 12332
subst 12286 12287 1764 12329 12333
= 1 12285
+ 11664 17
+ 4169 438
+ 12337 127
= 12338 1
+ 11661 148
+ 4169 1899
= 12341 11666
spec 11675 17 11676
refl 12340
law 12344
subst 12342 148 1803 12343 12345
+ 12337 1
+ 4169 10010
= 12347 12348
* 127 989
+ 12350 5
+ 12351 1
+ 12350 8
= 12352 12353
all 12354
spec 23 11661 2084
spec 12355 142 12356
spec 12349 17 12357
subst 12339 12340 11662 12346 12358
subst 12330 440 11664 11683 12332
subst 12286 12336 11662 12359 12360
subst 12335 12284 11662 12361 12332
+ 1 3814
= 12276 12363
refl 1763
law 12365
subst 12364 148 1803 12343 12366
subst 12283 1804 11687 11707 12367
subst 12283 11687 11662 11703 12368
subst 12283 11662 12284 12362 12369
subst 12283 12284 1764 12334 12370
mp 1765 12282 12371
intro 12372
mp 12280 12281 12373
intro 12374
mp 10769 2084 12375
intro 12376
gen 12377
mp 445 2084 12378
intro 12379
dne 12380
mp 10760 2084 12381
intro 12382
gen 12383
mp 448 2084 12384
intro 12385
dne 12386
intro 12387
gen 12388
gen 12389
gen 12390
gen 12391
mp 1776 12275 12392
intro 12393
+ 5 2226
+ 0 59
= 12395 12396
imp 12397 89
all 12398
imp 12399 89
spec 1759 0 2084
+ 1 2233
+ 0 52
= 12402 12403
spec 12398 51 2084
= 12395 1
* 5 51
+ 0 12407
= 1 12408
= 12408 1
= 12408 2
spec 53 1 2084
refl 12403
law 12413
subst 12411 52 1 12412 12414
subst 12410 2 1 2542 12415
subst 12409 12403 1 12416 12414
add0 1
law 12418
= 12395 8
refl 12402
law 12421
subst 12420 2233 0 2643 12422
subst 12406 8628 1 12419 12423
subst 12406 1 12403 12417 12424
mp 12404 12405 12425
intro 12426
mp 12400 12401 12427
intro 12428
gen 12429
mp 1762 12394 12430
intro 12431
= 1719 17
imp 12433 89
imp 1664 12434
imp 12435 89
imp 12436 89
all 12437
imp 12438 89
imp 12439 89
all 12440
= 265 1081
imp 12442 89
all 12443
imp 12444 89
spec 312 1 2084
spec 311 1081 12446
+ 51 830
= 12448 1081
spec 12443 830 2084
= 12448 1
subst 1095 1081 8778 9006 9003
= 12448 265
refl 12448
law 12454
subst 12453 830 2018 8621 12455
subst 12451 8778 1081 12452 12456
mp 12449 12450 12457
intro 12458
mp 12445 12447 12459
= 12010 1742
imp 12461 89
all 12462
imp 12463 89
imp 12464 89
all 12465
imp 12466 89
+ 1691 830
= 12468 17
+ 2581 8762
= 12470 1742
imp 12471 89
all 12472
imp 12473 89
spec 12465 0 2084
+ 1730 8762
* 843 830
* 1081 12477
+ 1722 12478
* 830 830
* 5 12480
+ 12479 12481
* 1686 12482
+ 1685 12483
= 12476 12484
spec 12472 12482 2084
= 12470 1
= 2581 1
* 12468 12468
* 12489 12468
* 1081 17
+ 12491 830
* 12492 12492
* 12493 12492
= 12494 1
* 12480 830
+ 12496 12483
* 1081 1730
* 1028 830
* 1081 12499
+ 12498 12500
* 17 12480
+ 12501 12502
* 1686 12503
+ 12496 12504
+ 1 12504
= 12505 12506
= 12496 1
* 8779 2018
= 12509 1
* 51 2018
* 8778 2018
+ 12511 12512
= 12513 1
+ 2018 12512
= 12515 8775
= 12512 1
+ 2018 8779
spec 8816 8779 8823
* 2018 2018
+ 12511 12520
= 12521 1
+ 2018 12520
= 12523 8775
= 12520 1
+ 2018 2018
spec 8816 2018 8823
+ 12511 12511
= 12528 1
+ 2018 12511
= 12530 8775
= 12511 1
* 51 265
+ 1149 55
= 12533 12534
* 51 8
* 51 5
+ 12537 55
= 12536 12538
all 12539
spec 74 51 2084
spec 12540 51 12541
spec 12535 51 12542
subst 12532 9343 2018 9356 12543
refl 12530
law 12545
subst 12531 12511 2018 12544 12546
+ 1 12511
= 12528 12548
refl 12528
law 12550
subst 12549 12511 2018 12544 12551
subst 12529 12530 12526 12547 12552
spec 9359 2018 9365
subst 12525 12528 12526 12553 12554
subst 12525 12526 8779 12527 12555
refl 12523
law 12557
subst 12524 12520 8779 12556 12558
+ 1 12520
= 12521 12560
refl 12521
law 12562
subst 12561 12511 2018 12544 12563
subst 12522 12523 12518 12559 12564
spec 9379 2018 9380
subst 12517 12521 12518 12565 12566
subst 12517 12518 8781 12519 12567
refl 12515
law 12569
subst 12516 12512 8781 12568 12570
+ 1 12512
= 12513 12572
refl 12513
law 12574
subst 12573 12511 2018 12544 12575
subst 12514 12515 9070 12571 12576
spec 9394 2018 9395
subst 12510 12513 9070 12577 12578
subst 12510 9070 8783 9073 12579
* 8779 830
= 12581 9392
refl 12581
law 12583
subst 12582 830 2018 8621 12584
* 1 830
= 12496 12586
= 12480 1
* 2018 830
= 12589 9357
refl 12589
law 12591
subst 12590 830 2018 8621 12592
= 12480 12586
refl 12480
law 12595
subst 12594 830 2018 8621 12596
subst 12588 12589 12520 12593 12597
subst 12588 12520 8779 12556 12598
refl 12496
law 12600
subst 12587 12480 8779 12599 12601
subst 12508 12581 12509 12585 12602
subst 12508 12509 8783 12580 12603
subst 12508 8783 1685 9140 12604
refl 12497
law 12606
subst 12507 12496 1685 12605 12607
+ 12491 1
* 12609 12609
* 12610 12609
* 1081 2919
+ 12498 12612
* 17 863
+ 12613 12614
* 1686 12615
+ 1674 12616
= 12611 12617
spec 1728 5 2084
spec 12618 830 12619
subst 12495 12497 12484 12608 12620
= 1674 12494
= 1 12492
refl 12468
law 12624
subst 12623 12468 17 2084 12625
subst 315 17 12468 12626 2505
refl 12490
law 12628
subst 12622 12468 17 12627 12629
subst 12488 12490 12484 12621 12630
= 1 2581
refl 1730
law 12633
subst 12632 1730 2910 3511 12634
+ 2910 8762
+ 3413 8762
= 12637 3543
refl 12636
law 12639
subst 12638 8762 0 9040 12640
= 12470 9044
refl 12476
law 12643
subst 12642 1730 2910 3511 12644
subst 12487 12636 3642 12641 12645
subst 12487 3642 2910 3644 12646
subst 12487 2910 1730 12635 12647
subst 12487 1730 12484 12631 12648
mp 12485 12486 12649
intro 12650
mp 12474 12475 12651
intro 12652
intro 12653
= 12609 127
subst 12655 1 830 2084 2084
mp 12469 12654 12656
intro 12657
spec 1666 1 2084
mp 1664 12659 2084
mp 207 12660 2084
mp 836 12661 2084
mp 1306 12658 12662
mp 12467 2084 12663
intro 12664
= 12010 1733
imp 12666 89
all 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
+ 1691 51
= 12673 17
= 12470 1733
imp 12675 89
all 12676
imp 12677 89
spec 12670 0 2084
* 843 51
* 1081 12680
+ 1722 12681
* 5 1149
+ 12682 12683
* 1686 12684
+ 51 12685
= 12476 12686
spec 12676 12684 2084
* 12673 12673
* 12689 12673
+ 12491 51
* 12691 12691
* 12692 12691
= 12693 1
* 1149 51
+ 12695 12685
* 1028 51
* 1081 12697
+ 12498 12698
* 17 1149
+ 12699 12700
* 1686 12701
+ 12695 12702
+ 1 12702
= 12703 12704
= 12695 1
= 12695 52
refl 12695
law 12708
subst 12707 1149 51 9347 12709
subst 12706 1149 51 9347 12710
refl 12696
law 12712
subst 12705 12695 51 12711 12713
spec 12618 51 12619
subst 12694 12696 12686 12714 12715
= 1674 12693
= 1 12691
refl 12673
law 12719
subst 12718 12673 17 2084 12720
subst 315 17 12673 12721 2505
refl 12690
law 12723
subst 12717 12673 17 12722 12724
subst 12488 12690 12686 12716 12725
subst 12487 1730 12686 12726 12648
mp 12687 12688 12727
intro 12728
mp 12678 12679 12729
intro 12730
intro 12731
subst 12655 1 51 2084 2084
mp 12674 12732 12733
mp 12672 2084 12734
intro 12735
dne 12736
mp 12467 2084 12737
intro 12738
mp 836 12665 12739
intro 12740
dne 12741
mp 12467 2084 12742
intro 12743
= 1691 17
spec 1637 5 2084
= 12491 1
+ 1691 0
subst 12655 1 0 2084 2084
+ 5 5
+ 5 12750
+ 12491 0
= 1 12752
= 12752 1
+ 12751 0
add0 12751
law 12756
= 12752 8628
* 8778 5
* 8778 17
= 12760 1
* 2018 5
+ 12537 12762
* 51 17
* 2018 17
+ 12764 12765
= 12766 1
+ 5 12762
+ 17 12765
= 12769 25
= 12765 1
+ 12537 12537
+ 12764 12764
= 12773 1
+ 5 12537
+ 17 12764
= 12776 25
spec 56 5 2084
refl 12775
law 12779
subst 12777 12537 5 12778 12780
+ 1 12764
= 12773 12782
refl 12772
law 12784
subst 12783 12537 5 12778 12785
subst 12774 12775 12750 12781 12786
spec 9359 5 9365
subst 12771 12772 12750 12787 12788
refl 12768
law 12790
subst 12770 12762 12750 12789 12791
+ 1 12765
= 12766 12793
refl 12763
law 12795
subst 12794 12537 5 12778 12796
subst 12767 12768 12751 12792 12797
spec 9379 5 9380
subst 12761 12763 12751 12798 12799
= 12491 2696
refl 1691
law 12802
subst 12801 1081 8778 9006 12803
subst 12747 12759 12751 12800 12804
refl 12748
law 12806
subst 12758 1691 12751 12805 12807
subst 12754 12755 12751 12757 12808
subst 12753 12748 12751 12809 12807
subst 12747 12751 12748 12810 12805
subst 12747 12748 17 12749 12811
mp 12745 12746 12812
intro 12813
mp 1639 2084 12814
intro 12815
dne 12816
mp 12467 2084 12817
intro 12818
mp 207 12744 12819
intro 12820
dne 12821
intro 12822
mp 12433 2084 2084
intro 12824
intro 12825
mp 12435 2084 12826
intro 12827
dne 12828
mp 12433 12823 12829
intro 12830
mp 1664 2084 2084
intro 12832
intro 12833
mp 12435 2084 12834
intro 12835
dne 12836
mp 1664 12831 12837
intro 12838
mp 12436 12839 2084
mp 12467 2084 12840
intro 12841
gen 12842
mp 12438 2084 12843
intro 12844
dne 12845
mp 11802 2084 12846
intro 12847
gen 12848
mp 12441 12460 12849
intro 12850
dne 12851
intro 12852
intro 12853
gen 12854
mp 1752 12432 12855
intro 12856
+ 12491 5
* 12858 12858
* 12859 12858
= 12860 1
* 1692 1691
+ 12862 1694
+ 12863 1700
+ 12864 1674
* 12491 12491
* 12866 12491
* 12866 5
* 1081 12868
+ 12867 12869
* 12491 843
* 1081 12871
+ 12870 12872
+ 12873 844
= 12874 1
* 1686 1722
+ 12876 1694
+ 12877 1700
+ 12878 1674
* 1686 12498
+ 12880 12869
+ 12881 12872
+ 12882 844
= 12883 1
+ 12876 1695
+ 12885 1700
+ 12886 1674
* 1081 4959
* 1686 12888
+ 12880 12889
+ 12890 12872
+ 12891 844
= 12892 1
+ 12885 1701
+ 12894 1674
* 17 843
* 1686 12896
+ 12890 12897
+ 12898 1
+ 12498 12888
+ 12900 12896
* 1686 12901
+ 1 12902
= 12899 12903
* 1081 2581
* 1686 12905
* 1081 5286
* 1686 12907
+ 12906 12908
+ 12909 1708
+ 12910 1
+ 12905 12907
+ 12912 5
* 1686 12913
+ 1 12914
= 12911 12915
all 12916
* 1081 2791
* 1686 12918
+ 12919 1706
+ 12920 1708
+ 12921 1
+ 12918 17
+ 12923 5
* 1686 12924
+ 1 12925
= 12922 12926
all 12927
all 12928
spec 1717 1722 2084
spec 12929 1669 12930
spec 12917 1671 12931
spec 12904 1674 12932
+ 12890 1
+ 12934 844
+ 12898 844
= 12935 12936
= 1 12872
* 12491 863
* 1081 12939
* 1686 12614
= 12940 12941
spec 1703 5 2084
spec 12942 1 12943
refl 1700
law 12945
subst 12938 1700 1701 12944 12946
refl 12895
law 12948
subst 12937 1701 1700 12947 12949
subst 12893 12895 1726 12933 12950
+ 12880 1
+ 12952 12872
+ 12953 844
= 12954 12892
= 1 12869
* 12866 1
* 1081 12957
* 1686 12612
= 12958 12959
spec 1697 5 2084
spec 12960 1 12961
refl 1694
law 12963
subst 12956 1694 1695 12962 12964
refl 12887
law 12966
subst 12955 1695 1694 12965 12967
subst 12884 12887 1726 12951 12968
+ 1 12869
+ 12970 12872
+ 12971 844
= 12972 12883
= 1 12867
spec 1689 5 2084
refl 12862
law 12976
subst 12974 12862 12876 12975 12977
refl 12879
law 12979
subst 12973 12876 12862 12978 12980
subst 12875 12879 1726 12969 12981
+ 12867 12958
+ 12983 12940
+ 12984 1674
= 12611 12985
spec 1677 1691 2084
spec 12986 1 12987
subst 12861 12865 1726 12982 12988
gen 12989
gen 12990
mp 1729 12857 12991
intro 12992
* 1686 142
+ 12994 1705
+ 12995 1706
+ 12996 5
= 12997 1
+ 127 127
+ 127 12999
+ 127 13000
+ 127 13001
+ 127 13002
+ 127 13003
+ 127 13004
+ 127 13005
+ 17 13006
+ 17 13007
+ 17 13008
+ 17 13009
+ 17 13010
+ 17 13011
+ 17 13012
+ 17 13013
+ 17 13014
+ 5 13015
+ 5 13016
+ 5 13017
+ 5 13018
+ 5 13019
+ 5 13020
+ 5 13021
+ 5 13022
+ 5 13023
+ 1 13024
+ 1014 17
* 1686 13026
+ 5 13027
= 1 13028
= 13028 8
= 13027 1
+ 5 1805
* 8784 13032
+ 17 11229
* 8784 13034
= 13035 1
+ 17 13005
+ 17 13037
+ 17 13038
+ 17 13039
+ 17 13040
+ 17 13041
+ 17 13042
+ 17 13043
+ 5 13044
+ 5 13045
+ 5 13046
+ 5 13047
+ 5 13048
+ 5 13049
+ 5 13050
+ 5 13051
+ 13032 13052
+ 142 142
+ 142 13054
+ 142 13055
+ 142 13056
+ 142 13057
+ 142 13058
+ 142 13059
+ 127 13060
+ 127 13061
+ 127 13062
+ 127 13063
+ 127 13064
+ 127 13065
+ 127 13066
+ 127 13067
+ 17 13068
+ 17 13069
+ 17 13070
+ 17 13071
+ 17 13072
+ 17 13073
+ 17 13074
+ 17 13075
+ 13034 13076
= 13077 1
+ 1805 13052
+ 5 13079
+ 11229 13076
+ 17 13081
= 13082 25
= 13081 1
+ 5 13014
+ 5 13085
+ 5 13086
+ 5 13087
+ 5 13088
+ 5 13089
+ 5 13090
+ 5 13091
+ 17 13092
+ 142 13060
+ 127 13094
+ 127 13095
+ 127 13096
+ 127 13097
+ 127 13098
+ 127 13099
+ 127 13100
+ 127 13101
+ 17 13102
+ 17 13103
+ 17 13104
+ 17 13105
+ 17 13106
+ 17 13107
+ 17 13108
+ 17 13109
+ 127 13110
= 13111 1
+ 17 13091
+ 5 13113
+ 127 13109
+ 17 13115
= 13116 25
= 13115 1
+ 17 13090
+ 5 13119
+ 127 13108
+ 17 13121
= 13122 25
= 13121 1
+ 17 13089
+ 5 13125
+ 127 13107
+ 17 13127
= 13128 25
= 13127 1
+ 17 13088
+ 5 13131
+ 127 13106
+ 17 13133
= 13134 25
= 13133 1
+ 17 13087
+ 5 13137
+ 127 13105
+ 17 13139
= 13140 25
= 13139 1
+ 17 13086
+ 5 13143
+ 127 13104
+ 17 13145
= 13146 25
= 13145 1
+ 17 13085
+ 5 13149
+ 127 13103
+ 17 13151
= 13152 25
spec 10356 13014 10359
refl 13150
law 13155
subst 13153 13149 13016 13154 13156
spec 10356 13085 10359
subst 13148 13150 13017 13157 13158
refl 13144
law 13160
subst 13147 13143 13017 13159 13161
spec 10356 13086 10359
subst 13142 13144 13018 13162 13163
refl 13138
law 13165
subst 13141 13137 13018 13164 13166
spec 10356 13087 10359
subst 13136 13138 13019 13167 13168
refl 13132
law 13170
subst 13135 13131 13019 13169 13171
spec 10356 13088 10359
subst 13130 13132 13020 13172 13173
refl 13126
law 13175
subst 13129 13125 13020 13174 13176
spec 10356 13089 10359
subst 13124 13126 13021 13177 13178
refl 13120
law 13180
subst 13123 13119 13021 13179 13181
spec 10356 13090 10359
subst 13118 13120 13022 13182 13183
refl 13114
law 13185
subst 13117 13113 13022 13184 13186
spec 10356 13091 10359
subst 13112 13114 13023 13187 13188
+ 127 13052
+ 17 13190
+ 142 13076
+ 127 13192
= 13193 128
= 13192 1
+ 127 13051
+ 5 13196
+ 142 13075
+ 17 13198
= 13199 25
= 13198 1
+ 127 13050
+ 5 13202
+ 142 13074
+ 17 13204
= 13205 25
= 13204 1
+ 127 13049
+ 5 13208
+ 142 13073
+ 17 13210
= 13211 25
= 13210 1
+ 127 13048
+ 5 13214
+ 142 13072
+ 17 13216
= 13217 25
= 13216 1
+ 127 13047
+ 5 13220
+ 142 13071
+ 17 13222
= 13223 25
= 13222 1
+ 127 13046
+ 5 13226
+ 142 13070
+ 17 13228
= 13229 25
= 13228 1
+ 127 13045
+ 5 13232
+ 142 13069
+ 17 13234
= 13235 25
= 13234 1
+ 127 13044
+ 5 13238
+ 142 13068
+ 17 13240
= 13241 25
= 13240 1
+ 127 13043
+ 17 13244
+ 142 13067
+ 127 13246
= 13247 128
= 13246 1
+ 127 13042
+ 17 13250
+ 142 13066
+ 127 13252
= 13253 128
= 13252 1
+ 127 13041
+ 17 13256
+ 142 13065
+ 127 13258
= 13259 128
= 13258 1
+ 127 13040
+ 17 13262
+ 142 13064
+ 127 13264
= 13265 128
= 13264 1
+ 127 13039
+ 17 13268
+ 142 13063
+ 127 13270
= 13271 128
= 13270 1
+ 127 13038
+ 17 13274
+ 142 13062
+ 127 13276
= 13277 128
= 13276 1
+ 127 13037
+ 17 13280
+ 142 13061
+ 127 13282
= 13283 128
spec 10215 13005 10216
refl 13281
law 13286
subst 13284 13280 13007 13285 13287
spec 10215 13037 10216
subst 13279 13281 13008 13288 13289
refl 13275
law 13291
subst 13278 13274 13008 13290 13292
spec 10215 13038 10216
subst 13273 13275 13009 13293 13294
refl 13269
law 13296
subst 13272 13268 13009 13295 13297
spec 10215 13039 10216
subst 13267 13269 13010 13298 13299
refl 13263
law 13301
subst 13266 13262 13010 13300 13302
spec 10215 13040 10216
subst 13261 13263 13011 13303 13304
refl 13257
law 13306
subst 13260 13256 13011 13305 13307
spec 10215 13041 10216
subst 13255 13257 13012 13308 13309
refl 13251
law 13311
subst 13254 13250 13012 13310 13312
spec 10215 13042 10216
subst 13249 13251 13013 13313 13314
refl 13245
law 13316
subst 13248 13244 13013 13315 13317
spec 10215 13043 10216
subst 13243 13245 13014 13318 13319
refl 13239
law 13321
subst 13242 13238 13014 13320 13322
spec 10223 13044 10224
subst 13237 13239 13085 13323 13324
refl 13233
law 13326
subst 13236 13232 13085 13325 13327
spec 10223 13045 10224
subst 13231 13233 13086 13328 13329
refl 13227
law 13331
subst 13230 13226 13086 13330 13332
spec 10223 13046 10224
subst 13225 13227 13087 13333 13334
refl 13221
law 13336
subst 13224 13220 13087 13335 13337
spec 10223 13047 10224
subst 13219 13221 13088 13338 13339
refl 13215
law 13341
subst 13218 13214 13088 13340 13342
spec 10223 13048 10224
subst 13213 13215 13089 13343 13344
refl 13209
law 13346
subst 13212 13208 13089 13345 13347
spec 10223 13049 10224
subst 13207 13209 13090 13348 13349
refl 13203
law 13351
subst 13206 13202 13090 13350 13352
spec 10223 13050 10224
subst 13201 13203 13091 13353 13354
refl 13197
law 13356
subst 13200 13196 13091 13355 13357
spec 10223 13051 10224
subst 13195 13197 13092 13358 13359
refl 13191
law 13361
subst 13194 13190 13092 13360 13362
spec 11632 13052 11633
subst 13084 13191 13093 13363 13364
subst 13084 13093 13023 13189 13365
refl 13080
law 13367
subst 13083 13079 13023 13366 13368
+ 13034 1
+ 17 11230
= 13370 13371
spec 10340 1805 10341
spec 13372 13052 13373
subst 13078 13080 13024 13369 13374
* 51 13032
* 8783 13032
+ 13376 13377
* 51 13034
* 8783 13034
+ 13379 13380
= 13381 1
+ 13032 13377
+ 13034 13380
= 13384 13370
= 13380 1
+ 17 13004
+ 17 13387
+ 17 13388
+ 17 13389
+ 17 13390
+ 17 13391
+ 17 13392
+ 5 13393
+ 5 13394
+ 5 13395
+ 5 13396
+ 5 13397
+ 5 13398
+ 5 13399
+ 13032 13400
+ 127 13059
+ 127 13402
+ 127 13403
+ 127 13404
+ 127 13405
+ 127 13406
+ 127 13407
+ 17 13408
+ 17 13409
+ 17 13410
+ 17 13411
+ 17 13412
+ 17 13413
+ 17 13414
+ 13034 13415
= 13416 1
+ 1805 13400
+ 5 13418
+ 11229 13415
+ 17 13420
= 13421 25
= 13420 1
+ 5 13043
+ 5 13424
+ 5 13425
+ 5 13426
+ 5 13427
+ 5 13428
+ 5 13429
+ 17 13430
+ 17 13067
+ 17 13432
+ 17 13433
+ 17 13434
+ 17 13435
+ 17 13436
+ 17 13437
+ 127 13438
= 13439 1
+ 17 13429
+ 5 13441
+ 127 13437
+ 17 13443
= 13444 25
= 13443 1
+ 17 13428
+ 5 13447
+ 127 13436
+ 17 13449
= 13450 25
= 13449 1
+ 17 13427
+ 5 13453
+ 127 13435
+ 17 13455
= 13456 25
= 13455 1
+ 17 13426
+ 5 13459
+ 127 13434
+ 17 13461
= 13462 25
= 13461 1
+ 17 13425
+ 5 13465
+ 127 13433
+ 17 13467
= 13468 25
= 13467 1
+ 17 13424
+ 5 13471
+ 127 13432
+ 17 13473
= 13474 25
spec 10356 13043 10359
refl 13472
law 13477
subst 13475 13471 13045 13476 13478
spec 10356 13424 10359
subst 13470 13472 13046 13479 13480
refl 13466
law 13482
subst 13469 13465 13046 13481 13483
spec 10356 13425 10359
subst 13464 13466 13047 13484 13485
refl 13460
law 13487
subst 13463 13459 13047 13486 13488
spec 10356 13426 10359
subst 13458 13460 13048 13489 13490
refl 13454
law 13492
subst 13457 13453 13048 13491 13493
spec 10356 13427 10359
subst 13452 13454 13049 13494 13495
refl 13448
law 13497
subst 13451 13447 13049 13496 13498
spec 10356 13428 10359
subst 13446 13448 13050 13499 13500
refl 13442
law 13502
subst 13445 13441 13050 13501 13503
spec 10356 13429 10359
subst 13440 13442 13051 13504 13505
+ 127 13400
+ 17 13507
+ 142 13415
+ 127 13509
= 13510 128
= 13509 1
+ 127 13399
+ 5 13513
+ 142 13414
+ 17 13515
= 13516 25
= 13515 1
+ 127 13398
+ 5 13519
+ 142 13413
+ 17 13521
= 13522 25
= 13521 1
+ 127 13397
+ 5 13525
+ 142 13412
+ 17 13527
= 13528 25
= 13527 1
+ 127 13396
+ 5 13531
+ 142 13411
+ 17 13533
= 13534 25
= 13533 1
+ 127 13395
+ 5 13537
+ 142 13410
+ 17 13539
= 13540 25
= 13539 1
+ 127 13394
+ 5 13543
+ 142 13409
+ 17 13545
= 13546 25
= 13545 1
+ 127 13393
+ 5 13549
+ 142 13408
+ 17 13551
= 13552 25
= 13551 1
+ 127 13392
+ 17 13555
+ 142 13407
+ 127 13557
= 13558 128
= 13557 1
+ 127 13391
+ 17 13561
+ 142 13406
+ 127 13563
= 13564 128
= 13563 1
+ 127 13390
+ 17 13567
+ 142 13405
+ 127 13569
= 13570 128
= 13569 1
+ 127 13389
+ 17 13573
+ 142 13404
+ 127 13575
= 13576 128
= 13575 1
+ 127 13388
+ 17 13579
+ 142 13403
+ 127 13581
= 13582 128
= 13581 1
+ 127 13387
+ 17 13585
+ 142 13402
+ 127 13587
= 13588 128
spec 10215 13004 10216
refl 13586
law 13591
subst 13589 13585 13037 13590 13592
spec 10215 13387 10216
subst 13584 13586 13038 13593 13594
refl 13580
law 13596
subst 13583 13579 13038 13595 13597
spec 10215 13388 10216
subst 13578 13580 13039 13598 13599
refl 13574
law 13601
subst 13577 13573 13039 13600 13602
spec 10215 13389 10216
subst 13572 13574 13040 13603 13604
refl 13568
law 13606
subst 13571 13567 13040 13605 13607
spec 10215 13390 10216
subst 13566 13568 13041 13608 13609
refl 13562
law 13611
subst 13565 13561 13041 13610 13612
spec 10215 13391 10216
subst 13560 13562 13042 13613 13614
refl 13556
law 13616
subst 13559 13555 13042 13615 13617
spec 10215 13392 10216
subst 13554 13556 13043 13618 13619
refl 13550
law 13621
subst 13553 13549 13043 13620 13622
spec 10223 13393 10224
subst 13548 13550 13424 13623 13624
refl 13544
law 13626
subst 13547 13543 13424 13625 13627
spec 10223 13394 10224
subst 13542 13544 13425 13628 13629
refl 13538
law 13631
subst 13541 13537 13425 13630 13632
spec 10223 13395 10224
subst 13536 13538 13426 13633 13634
refl 13532
law 13636
subst 13535 13531 13426 13635 13637
spec 10223 13396 10224
subst 13530 13532 13427 13638 13639
refl 13526
law 13641
subst 13529 13525 13427 13640 13642
spec 10223 13397 10224
subst 13524 13526 13428 13643 13644
refl 13520
law 13646
subst 13523 13519 13428 13645 13647
spec 10223 13398 10224
subst 13518 13520 13429 13648 13649
refl 13514
law 13651
subst 13517 13513 13429 13650 13652
spec 10223 13399 10224
subst 13512 13514 13430 13653 13654
refl 13508
law 13656
subst 13511 13507 13430 13655 13657
spec 11632 13400 11633
subst 13423 13508 13431 13658 13659
subst 13423 13431 13051 13506 13660
refl 13419
law 13662
subst 13422 13418 13051 13661 13663
spec 13372 13400 13373
subst 13417 13419 13052 13664 13665
* 8782 13032
+ 13376 13667
* 8782 13034
+ 13379 13669
= 13670 1
+ 13032 13667
+ 13034 13669
= 13673 13370
= 13669 1
+ 17 13003
+ 17 13676
+ 17 13677
+ 17 13678
+ 17 13679
+ 17 13680
+ 5 13681
+ 5 13682
+ 5 13683
+ 5 13684
+ 5 13685
+ 5 13686
+ 13032 13687
+ 127 13058
+ 127 13689
+ 127 13690
+ 127 13691
+ 127 13692
+ 127 13693
+ 17 13694
+ 17 13695
+ 17 13696
+ 17 13697
+ 17 13698
+ 17 13699
+ 13034 13700
= 13701 1
+ 1805 13687
+ 5 13703
+ 11229 13700
+ 17 13705
= 13706 25
= 13705 1
+ 5 13392
+ 5 13709
+ 5 13710
+ 5 13711
+ 5 13712
+ 5 13713
+ 17 13714
+ 17 13407
+ 17 13716
+ 17 13717
+ 17 13718
+ 17 13719
+ 17 13720
+ 127 13721
= 13722 1
+ 17 13713
+ 5 13724
+ 127 13720
+ 17 13726
= 13727 25
= 13726 1
+ 17 13712
+ 5 13730
+ 127 13719
+ 17 13732
= 13733 25
= 13732 1
+ 17 13711
+ 5 13736
+ 127 13718
+ 17 13738
= 13739 25
= 13738 1
+ 17 13710
+ 5 13742
+ 127 13717
+ 17 13744
= 13745 25
= 13744 1
+ 17 13709
+ 5 13748
+ 127 13716
+ 17 13750
= 13751 25
spec 10356 13392 10359
refl 13749
law 13754
subst 13752 13748 13394 13753 13755
spec 10356 13709 10359
subst 13747 13749 13395 13756 13757
refl 13743
law 13759
subst 13746 13742 13395 13758 13760
spec 10356 13710 10359
subst 13741 13743 13396 13761 13762
refl 13737
law 13764
subst 13740 13736 13396 13763 13765
spec 10356 13711 10359
subst 13735 13737 13397 13766 13767
refl 13731
law 13769
subst 13734 13730 13397 13768 13770
spec 10356 13712 10359
subst 13729 13731 13398 13771 13772
refl 13725
law 13774
subst 13728 13724 13398 13773 13775
spec 10356 13713 10359
subst 13723 13725 13399 13776 13777
+ 127 13687
+ 17 13779
+ 142 13700
+ 127 13781
= 13782 128
= 13781 1
+ 127 13686
+ 5 13785
+ 142 13699
+ 17 13787
= 13788 25
= 13787 1
+ 127 13685
+ 5 13791
+ 142 13698
+ 17 13793
= 13794 25
= 13793 1
+ 127 13684
+ 5 13797
+ 142 13697
+ 17 13799
= 13800 25
= 13799 1
+ 127 13683
+ 5 13803
+ 142 13696
+ 17 13805
= 13806 25
= 13805 1
+ 127 13682
+ 5 13809
+ 142 13695
+ 17 13811
= 13812 25
= 13811 1
+ 127 13681
+ 5 13815
+ 142 13694
+ 17 13817
= 13818 25
= 13817 1
+ 127 13680
+ 17 13821
+ 142 13693
+ 127 13823
= 13824 128
= 13823 1
+ 127 13679
+ 17 13827
+ 142 13692
+ 127 13829
= 13830 128
= 13829 1
+ 127 13678
+ 17 13833
+ 142 13691
+ 127 13835
= 13836 128
= 13835 1
+ 127 13677
+ 17 13839
+ 142 13690
+ 127 13841
= 13842 128
= 13841 1
+ 127 13676
+ 17 13845
+ 142 13689
+ 127 13847
= 13848 128
spec 10215 13003 10216
refl 13846
law 13851
subst 13849 13845 13387 13850 13852
spec 10215 13676 10216
subst 13844 13846 13388 13853 13854
refl 13840
law 13856
subst 13843 13839 13388 13855 13857
spec 10215 13677 10216
subst 13838 13840 13389 13858 13859
refl 13834
law 13861
subst 13837 13833 13389 13860 13862
spec 10215 13678 10216
subst 13832 13834 13390 13863 13864
refl 13828
law 13866
subst 13831 13827 13390 13865 13867
spec 10215 13679 10216
subst 13826 13828 13391 13868 13869
refl 13822
law 13871
subst 13825 13821 13391 13870 13872
spec 10215 13680 10216
subst 13820 13822 13392 13873 13874
refl 13816
law 13876
subst 13819 13815 13392 13875 13877
spec 10223 13681 10224
subst 13814 13816 13709 13878 13879
refl 13810
law 13881
subst 13813 13809 13709 13880 13882
spec 10223 13682 10224
subst 13808 13810 13710 13883 13884
refl 13804
law 13886
subst 13807 13803 13710 13885 13887
spec 10223 13683 10224
subst 13802 13804 13711 13888 13889
refl 13798
law 13891
subst 13801 13797 13711 13890 13892
spec 10223 13684 10224
subst 13796 13798 13712 13893 13894
refl 13792
law 13896
subst 13795 13791 13712 13895 13897
spec 10223 13685 10224
subst 13790 13792 13713 13898 13899
refl 13786
law 13901
subst 13789 13785 13713 13900 13902
spec 10223 13686 10224
subst 13784 13786 13714 13903 13904
refl 13780
law 13906
subst 13783 13779 13714 13905 13907
spec 11632 13687 11633
subst 13708 13780 13715 13908 13909
subst 13708 13715 13399 13778 13910
refl 13704
law 13912
subst 13707 13703 13399 13911 13913
spec 13372 13687 13373
subst 13702 13704 13400 13914 13915
* 8781 13032
+ 13376 13917
* 8781 13034
+ 13379 13919
= 13920 1
+ 13032 13917
+ 13034 13919
= 13923 13370
= 13919 1
+ 17 13002
+ 17 13926
+ 17 13927
+ 17 13928
+ 17 13929
+ 5 13930
+ 5 13931
+ 5 13932
+ 5 13933
+ 5 13934
+ 13032 13935
+ 127 13057
+ 127 13937
+ 127 13938
+ 127 13939
+ 127 13940
+ 17 13941
+ 17 13942
+ 17 13943
+ 17 13944
+ 17 13945
+ 13034 13946
= 13947 1
+ 1805 13935
+ 5 13949
+ 11229 13946
+ 17 13951
= 13952 25
= 13951 1
+ 5 13680
+ 5 13955
+ 5 13956
+ 5 13957
+ 5 13958
+ 17 13959
+ 17 13693
+ 17 13961
+ 17 13962
+ 17 13963
+ 17 13964
+ 127 13965
= 13966 1
+ 17 13958
+ 5 13968
+ 127 13964
+ 17 13970
= 13971 25
= 13970 1
+ 17 13957
+ 5 13974
+ 127 13963
+ 17 13976
= 13977 25
= 13976 1
+ 17 13956
+ 5 13980
+ 127 13962
+ 17 13982
= 13983 25
= 13982 1
+ 17 13955
+ 5 13986
+ 127 13961
+ 17 13988
= 13989 25
spec 10356 13680 10359
refl 13987
law 13992
subst 13990 13986 13682 13991 13993
spec 10356 13955 10359
subst 13985 13987 13683 13994 13995
refl 13981
law 13997
subst 13984 13980 13683 13996 13998
spec 10356 13956 10359
subst 13979 13981 13684 13999 14000
refl 13975
law 14002
subst 13978 13974 13684 14001 14003
spec 10356 13957 10359
subst 13973 13975 13685 14004 14005
refl 13969
law 14007
subst 13972 13968 13685 14006 14008
spec 10356 13958 10359
subst 13967 13969 13686 14009 14010
+ 127 13935
+ 17 14012
+ 142 13946
+ 127 14014
= 14015 128
= 14014 1
+ 127 13934
+ 5 14018
+ 142 13945
+ 17 14020
= 14021 25
= 14020 1
+ 127 13933
+ 5 14024
+ 142 13944
+ 17 14026
= 14027 25
= 14026 1
+ 127 13932
+ 5 14030
+ 142 13943
+ 17 14032
= 14033 25
= 14032 1
+ 127 13931
+ 5 14036
+ 142 13942
+ 17 14038
= 14039 25
= 14038 1
+ 127 13930
+ 5 14042
+ 142 13941
+ 17 14044
= 14045 25
= 14044 1
+ 127 13929
+ 17 14048
+ 142 13940
+ 127 14050
= 14051 128
= 14050 1
+ 127 13928
+ 17 14054
+ 142 13939
+ 127 14056
= 14057 128
= 14056 1
+ 127 13927
+ 17 14060
+ 142 13938
+ 127 14062
= 14063 128
= 14062 1
+ 127 13926
+ 17 14066
+ 142 13937
+ 127 14068
= 14069 128
spec 10215 13002 10216
refl 14067
law 14072
subst 14070 14066 13676 14071 14073
spec 10215 13926 10216
subst 14065 14067 13677 14074 14075
refl 14061
law 14077
subst 14064 14060 13677 14076 14078
spec 10215 13927 10216
subst 14059 14061 13678 14079 14080
refl 14055
law 14082
subst 14058 14054 13678 14081 14083
spec 10215 13928 10216
subst 14053 14055 13679 14084 14085
refl 14049
law 14087
subst 14052 14048 13679 14086 14088
spec 10215 13929 10216
subst 14047 14049 13680 14089 14090
refl 14043
law 14092
subst 14046 14042 13680 14091 14093
spec 10223 13930 10224
subst 14041 14043 13955 14094 14095
refl 14037
law 14097
subst 14040 14036 13955 14096 14098
spec 10223 13931 10224
subst 14035 14037 13956 14099 14100
refl 14031
law 14102
subst 14034 14030 13956 14101 14103
spec 10223 13932 10224
subst 14029 14031 13957 14104 14105
refl 14025
law 14107
subst 14028 14024 13957 14106 14108
spec 10223 13933 10224
subst 14023 14025 13958 14109 14110
refl 14019
law 14112
subst 14022 14018 13958 14111 14113
spec 10223 13934 10224
subst 14017 14019 13959 14114 14115
refl 14013
law 14117
subst 14016 14012 13959 14116 14118
spec 11632 13935 11633
subst 13954 14013 13960 14119 14120
subst 13954 13960 13686 14011 14121
refl 13950
law 14123
subst 13953 13949 13686 14122 14124
spec 13372 13935 13373
subst 13948 13950 13687 14125 14126
* 8780 13032
+ 13376 14128
* 8780 13034
+ 13379 14130
= 14131 1
+ 13032 14128
+ 13034 14130
= 14134 13370
= 14130 1
+ 17 13001
+ 17 14137
+ 17 14138
+ 17 14139
+ 5 14140
+ 5 14141
+ 5 14142
+ 5 14143
+ 13032 14144
+ 127 13056
+ 127 14146
+ 127 14147
+ 127 14148
+ 17 14149
+ 17 14150
+ 17 14151
+ 17 14152
+ 13034 14153
= 14154 1
+ 1805 14144
+ 5 14156
+ 11229 14153
+ 17 14158
= 14159 25
= 14158 1
+ 5 13929
+ 5 14162
+ 5 14163
+ 5 14164
+ 17 14165
+ 17 13940
+ 17 14167
+ 17 14168
+ 17 14169
+ 127 14170
= 14171 1
+ 17 14164
+ 5 14173
+ 127 14169
+ 17 14175
= 14176 25
= 14175 1
+ 17 14163
+ 5 14179
+ 127 14168
+ 17 14181
= 14182 25
= 14181 1
+ 17 14162
+ 5 14185
+ 127 14167
+ 17 14187
= 14188 25
spec 10356 13929 10359
refl 14186
law 14191
subst 14189 14185 13931 14190 14192
spec 10356 14162 10359
subst 14184 14186 13932 14193 14194
refl 14180
law 14196
subst 14183 14179 13932 14195 14197
spec 10356 14163 10359
subst 14178 14180 13933 14198 14199
refl 14174
law 14201
subst 14177 14173 13933 14200 14202
spec 10356 14164 10359
subst 14172 14174 13934 14203 14204
+ 127 14144
+ 17 14206
+ 142 14153
+ 127 14208
= 14209 128
= 14208 1
+ 127 14143
+ 5 14212
+ 142 14152
+ 17 14214
= 14215 25
= 14214 1
+ 127 14142
+ 5 14218
+ 142 14151
+ 17 14220
= 14221 25
= 14220 1
+ 127 14141
+ 5 14224
+ 142 14150
+ 17 14226
= 14227 25
= 14226 1
+ 127 14140
+ 5 14230
+ 142 14149
+ 17 14232
= 14233 25
= 14232 1
+ 127 14139
+ 17 14236
+ 142 14148
+ 127 14238
= 14239 128
= 14238 1
+ 127 14138
+ 17 14242
+ 142 14147
+ 127 14244
= 14245 128
= 14244 1
+ 127 14137
+ 17 14248
+ 142 14146
+ 127 14250
= 14251 128
spec 10215 13001 10216
refl 14249
law 14254
subst 14252 14248 13926 14253 14255
spec 10215 14137 10216
subst 14247 14249 13927 14256 14257
refl 14243
law 14259
subst 14246 14242 13927 14258 14260
spec 10215 14138 10216
subst 14241 14243 13928 14261 14262
refl 14237
law 14264
subst 14240 14236 13928 14263 14265
spec 10215 14139 10216
subst 14235 14237 13929 14266 14267
refl 14231
law 14269
subst 14234 14230 13929 14268 14270
spec 10223 14140 10224
subst 14229 14231 14162 14271 14272
refl 14225
law 14274
subst 14228 14224 14162 14273 14275
spec 10223 14141 10224
subst 14223 14225 14163 14276 14277
refl 14219
law 14279
subst 14222 14218 14163 14278 14280
spec 10223 14142 10224
subst 14217 14219 14164 14281 14282
refl 14213
law 14284
subst 14216 14212 14164 14283 14285
spec 10223 14143 10224
subst 14211 14213 14165 14286 14287
refl 14207
law 14289
subst 14210 14206 14165 14288 14290
spec 11632 14144 11633
subst 14161 14207 14166 14291 14292
subst 14161 14166 13934 14205 14293
refl 14157
law 14295
subst 14160 14156 13934 14294 14296
spec 13372 14144 13373
subst 14155 14157 13935 14297 14298
* 8779 13032
+ 13376 14300
* 8779 13034
+ 13379 14302
= 14303 1
+ 13032 14300
+ 13034 14302
= 14306 13370
= 14302 1
+ 17 13000
+ 17 14309
+ 17 14310
+ 5 14311
+ 5 14312
+ 5 14313
+ 13032 14314
+ 127 13055
+ 127 14316
+ 127 14317
+ 17 14318
+ 17 14319
+ 17 14320
+ 13034 14321
= 14322 1
+ 1805 14314
+ 5 14324
+ 11229 14321
+ 17 14326
= 14327 25
= 14326 1
+ 5 14139
+ 5 14330
+ 5 14331
+ 17 14332
+ 17 14148
+ 17 14334
+ 17 14335
+ 127 14336
= 14337 1
+ 17 14331
+ 5 14339
+ 127 14335
+ 17 14341
= 14342 25
= 14341 1
+ 17 14330
+ 5 14345
+ 127 14334
+ 17 14347
= 14348 25
spec 10356 14139 10359
refl 14346
law 14351
subst 14349 14345 14141 14350 14352
spec 10356 14330 10359
subst 14344 14346 14142 14353 14354
refl 14340
law 14356
subst 14343 14339 14142 14355 14357
spec 10356 14331 10359
subst 14338 14340 14143 14358 14359
+ 127 14314
+ 17 14361
+ 142 14321
+ 127 14363
= 14364 128
= 14363 1
+ 127 14313
+ 5 14367
+ 142 14320
+ 17 14369
= 14370 25
= 14369 1
+ 127 14312
+ 5 14373
+ 142 14319
+ 17 14375
= 14376 25
= 14375 1
+ 127 14311
+ 5 14379
+ 142 14318
+ 17 14381
= 14382 25
= 14381 1
+ 127 14310
+ 17 14385
+ 142 14317
+ 127 14387
= 14388 128
= 14387 1
+ 127 14309
+ 17 14391
+ 142 14316
+ 127 14393
= 14394 128
spec 10215 13000 10216
refl 14392
law 14397
subst 14395 14391 14137 14396 14398
spec 10215 14309 10216
subst 14390 14392 14138 14399 14400
refl 14386
law 14402
subst 14389 14385 14138 14401 14403
spec 10215 14310 10216
subst 14384 14386 14139 14404 14405
refl 14380
law 14407
subst 14383 14379 14139 14406 14408
spec 10223 14311 10224
subst 14378 14380 14330 14409 14410
refl 14374
law 14412
subst 14377 14373 14330 14411 14413
spec 10223 14312 10224
subst 14372 14374 14331 14414 14415
refl 14368
law 14417
subst 14371 14367 14331 14416 14418
spec 10223 14313 10224
subst 14366 14368 14332 14419 14420
refl 14362
law 14422
subst 14365 14361 14332 14421 14423
spec 11632 14314 11633
subst 14329 14362 14333 14424 14425
subst 14329 14333 14143 14360 14426
refl 14325
law 14428
subst 14328 14324 14143 14427 14429
spec 13372 14314 13373
subst 14323 14325 14144 14430 14431
* 8778 13032
+ 13376 14433
* 8778 13034
+ 13379 14435
= 14436 1
+ 13032 14433
+ 13034 14435
= 14439 13370
= 14435 1
+ 17 12999
+ 17 14442
+ 5 14443
+ 5 14444
+ 13032 14445
+ 127 13054
+ 127 14447
+ 17 14448
+ 17 14449
+ 13034 14450
= 14451 1
+ 1805 14445
+ 5 14453
+ 11229 14450
+ 17 14455
= 14456 25
= 14455 1
+ 5 14310
+ 5 14459
+ 17 14460
+ 17 14317
+ 17 14462
+ 127 14463
= 14464 1
+ 17 14459
+ 5 14466
+ 127 14462
+ 17 14468
= 14469 25
spec 10356 14310 10359
refl 14467
law 14472
subst 14470 14466 14312 14471 14473
spec 10356 14459 10359
subst 14465 14467 14313 14474 14475
+ 127 14445
+ 17 14477
+ 142 14450
+ 127 14479
= 14480 128
= 14479 1
+ 127 14444
+ 5 14483
+ 142 14449
+ 17 14485
= 14486 25
= 14485 1
+ 127 14443
+ 5 14489
+ 142 14448
+ 17 14491
= 14492 25
= 14491 1
+ 127 14442
+ 17 14495
+ 142 14447
+ 127 14497
= 14498 128
spec 10215 12999 10216
refl 14496
law 14501
subst 14499 14495 14309 14500 14502
spec 10215 14442 10216
subst 14494 14496 14310 14503 14504
refl 14490
law 14506
subst 14493 14489 14310 14505 14507
spec 10223 14443 10224
subst 14488 14490 14459 14508 14509
refl 14484
law 14511
subst 14487 14483 14459 14510 14512
spec 10223 14444 10224
subst 14482 14484 14460 14513 14514
refl 14478
law 14516
subst 14481 14477 14460 14515 14517
spec 11632 14445 11633
subst 14458 14478 14461 14518 14519
subst 14458 14461 14313 14476 14520
refl 14454
law 14522
subst 14457 14453 14313 14521 14523
spec 13372 14445 13373
subst 14452 14454 14314 14524 14525
* 2018 13032
+ 13376 14527
* 2018 13034
+ 13379 14529
= 14530 1
+ 13032 14527
+ 13034 14529
= 14533 13370
= 14529 1
+ 13032 13032
+ 13034 13034
= 14537 1
+ 1805 13032
+ 5 14539
+ 11229 13034
+ 17 14541
= 14542 25
= 14541 1
+ 5 14442
+ 17 14545
spec 10356 14442 10359
+ 127 13032
+ 17 14548
+ 142 13034
+ 127 14550
= 14551 128
= 14550 1
+ 127 1805
+ 5 14554
+ 142 11229
+ 17 14556
= 14557 25
spec 10215 127 10216
refl 14555
law 14560
subst 14558 14554 14442 14559 14561
spec 10223 1805 10224
subst 14553 14555 14545 14562 14563
refl 14549
law 14565
subst 14552 14548 14545 14564 14566
spec 11632 13032 11633
subst 14544 14549 14546 14567 14568
subst 14544 14546 14444 14547 14569
refl 14540
law 14571
subst 14543 14539 14444 14570 14572
spec 13372 13032 13373
subst 14538 14540 14445 14573 14574
+ 13376 13376
+ 13379 13379
= 14577 1
+ 13032 13376
+ 13034 13379
= 14580 13370
= 13379 1
* 51 1805
+ 12537 14583
* 51 11229
+ 12764 14585
= 14586 1
+ 5 14583
+ 17 14585
= 14589 25
= 14585 1
* 51 127
+ 12764 14592
* 51 142
+ 14592 14594
= 14595 1
+ 17 14592
+ 127 14594
= 14598 128
spec 56 127 2084
refl 14597
law 14601
subst 14599 14592 127 14600 14602
+ 1 14594
= 14595 14604
spec 56 17 2084
refl 14593
law 14607
subst 14605 12764 17 14606 14608
subst 14596 14597 1805 14603 14609
* 51 128
+ 14592 55
= 14611 14612
spec 12540 17 12541
spec 14613 127 14614
subst 14591 14593 1805 14610 14615
refl 14588
law 14617
subst 14590 14583 1805 14616 14618
+ 1 14585
= 14586 14620
refl 14584
law 14622
subst 14621 12537 5 12778 14623
subst 14587 14588 13032 14619 14624
* 51 25
+ 12764 55
= 14626 14627
spec 12540 5 12541
spec 14628 1805 14629
subst 14582 14584 13032 14625 14630
refl 14579
law 14632
subst 14581 13376 13032 14631 14633
+ 1 13379
= 14577 14635
refl 14576
law 14637
subst 14636 13376 13032 14631 14638
subst 14578 14579 14536 14634 14639
spec 9359 13032 9365
subst 14535 14576 14536 14640 14641
subst 14535 14536 14445 14575 14642
refl 14532
law 14644
subst 14534 14527 14445 14643 14645
+ 1 14529
= 14530 14647
refl 14528
law 14649
subst 14648 13376 13032 14631 14650
subst 14531 14532 14446 14646 14651
spec 9379 13032 9380
subst 14441 14528 14446 14652 14653
subst 14441 14446 14314 14526 14654
refl 14438
law 14656
subst 14440 14433 14314 14655 14657
+ 1 14435
= 14436 14659
refl 14434
law 14661
subst 14660 13376 13032 14631 14662
subst 14437 14438 14315 14658 14663
spec 9394 13032 9395
subst 14308 14434 14315 14664 14665
subst 14308 14315 14144 14432 14666
refl 14305
law 14668
subst 14307 14300 14144 14667 14669
+ 1 14302
= 14303 14671
refl 14301
law 14673
subst 14672 13376 13032 14631 14674
subst 14304 14305 14145 14670 14675
spec 9409 13032 9410
subst 14136 14301 14145 14676 14677
subst 14136 14145 13935 14299 14678
refl 14133
law 14680
subst 14135 14128 13935 14679 14681
+ 1 14130
= 14131 14683
refl 14129
law 14685
subst 14684 13376 13032 14631 14686
subst 14132 14133 13936 14682 14687
spec 9424 13032 9425
subst 13925 14129 13936 14688 14689
subst 13925 13936 13687 14127 14690
refl 13922
law 14692
subst 13924 13917 13687 14691 14693
+ 1 13919
= 13920 14695
refl 13918
law 14697
subst 14696 13376 13032 14631 14698
subst 13921 13922 13688 14694 14699
spec 9439 13032 9440
subst 13675 13918 13688 14700 14701
subst 13675 13688 13400 13916 14702
refl 13672
law 14704
subst 13674 13667 13400 14703 14705
+ 1 13669
= 13670 14707
refl 13668
law 14709
subst 14708 13376 13032 14631 14710
subst 13671 13672 13401 14706 14711
spec 9454 13032 9455
subst 13386 13668 13401 14712 14713
subst 13386 13401 13052 13666 14714
refl 13383
law 14716
subst 13385 13377 13052 14715 14717
+ 1 13380
= 13381 14719
refl 13378
law 14721
subst 14720 13376 13032 14631 14722
subst 13382 13383 13053 14718 14723
spec 9469 13032 9470
subst 13036 13378 13053 14724 14725
subst 13036 13053 13024 13375 14726
* 8784 1711
* 8784 13026
= 14729 9467
= 13026 1
+ 1805 5
+ 11229 17
= 14733 1
+ 17 1850
spec 10356 127 10359
+ 17 150
+ 127 148
= 14738 128
spec 10161 5 10162
refl 14737
law 14741
subst 14739 150 1850 14740 14742
spec 11632 5 11633
subst 14734 14737 14735 14743 14744
subst 14734 14735 13032 14736 14745
= 13026 42
refl 1711
law 14748
subst 14747 856 1805 12294 14749
subst 14731 14732 13032 14746 14750
refl 14728
law 14752
subst 14730 1711 13032 14751 14753
* 1 13026
= 13027 14755
refl 1712
law 14757
subst 14756 1686 8784 9036 14758
subst 13031 14728 13033 14754 14759
subst 13031 13033 13024 14727 14760
refl 1713
law 14762
subst 13030 1712 13024 14761 14763
subst 13029 1713 13025 14764 14763
+ 13024 1
+ 127 13102
+ 17 14767
+ 17 14768
+ 17 14769
+ 17 14770
+ 17 14771
+ 17 14772
+ 17 14773
+ 17 14774
+ 17 14775
+ 14776 5
= 14777 1
+ 1 13023
+ 5 14779
+ 5 128
= 10338 14781
all 14782
spec 34 5 2084
spec 14783 1 14784
spec 32 13023 14785
+ 13023 1
+ 5 14787
+ 14775 5
+ 17 14789
= 14790 25
= 14789 1
+ 1 13022
+ 5 14793
spec 32 13022 14785
+ 13022 1
+ 5 14796
+ 14774 5
+ 17 14798
= 14799 25
= 14798 1
+ 1 13021
+ 5 14802
spec 32 13021 14785
+ 13021 1
+ 5 14805
+ 14773 5
+ 17 14807
= 14808 25
= 14807 1
+ 1 13020
+ 5 14811
spec 32 13020 14785
+ 13020 1
+ 5 14814
+ 14772 5
+ 17 14816
= 14817 25
= 14816 1
+ 1 13019
+ 5 14820
spec 32 13019 14785
+ 13019 1
+ 5 14823
+ 14771 5
+ 17 14825
= 14826 25
= 14825 1
+ 1 13018
+ 5 14829
spec 32 13018 14785
+ 13018 1
+ 5 14832
+ 14770 5
+ 17 14834
= 14835 25
= 14834 1
+ 1 13017
+ 5 14838
spec 32 13017 14785
+ 13017 1
+ 5 14841
+ 14769 5
+ 17 14843
= 14844 25
= 14843 1
+ 1 13016
+ 5 14847
spec 32 13016 14785
+ 13016 1
+ 5 14850
+ 14768 5
+ 17 14852
= 14853 25
= 14852 1
+ 1 13015
+ 5 14856
spec 32 13015 14785
+ 13015 1
+ 5 14859
+ 14767 5
+ 17 14861
= 14862 25
= 14861 1
+ 1 13014
+ 17 14865
spec 10357 1 10358
spec 14782 13014 14867
+ 13014 1
+ 17 14869
+ 13102 5
+ 127 14871
= 14872 128
= 14871 1
+ 1 13013
+ 17 14875
spec 14782 13013 14867
+ 13013 1
+ 17 14878
+ 13101 5
+ 127 14880
= 14881 128
= 14880 1
+ 1 13012
+ 17 14884
spec 14782 13012 14867
+ 13012 1
+ 17 14887
+ 13100 5
+ 127 14889
= 14890 128
= 14889 1
+ 1 13011
+ 17 14893
spec 14782 13011 14867
+ 13011 1
+ 17 14896
+ 13099 5
+ 127 14898
= 14899 128
= 14898 1
+ 1 13010
+ 17 14902
spec 14782 13010 14867
+ 13010 1
+ 17 14905
+ 13098 5
+ 127 14907
= 14908 128
= 14907 1
+ 1 13009
+ 17 14911
spec 14782 13009 14867
+ 13009 1
+ 17 14914
+ 13097 5
+ 127 14916
= 14917 128
= 14916 1
+ 1 13008
+ 17 14920
spec 14782 13008 14867
+ 13008 1
+ 17 14923
+ 13096 5
+ 127 14925
= 14926 128
= 14925 1
+ 1 13007
+ 17 14929
spec 14782 13007 14867
+ 13007 1
+ 17 14932
+ 13095 5
+ 127 14934
= 14935 128
= 14934 1
+ 1 13006
+ 17 14938
spec 14782 13006 14867
+ 13006 1
+ 17 14941
+ 13094 5
+ 127 14943
= 14944 128
= 14943 1
+ 1 13005
+ 127 14947
spec 10008 13005 10015
+ 13005 1
+ 127 14950
+ 13060 5
+ 142 14952
= 14953 143
= 14952 1
+ 1 13004
+ 127 14956
spec 10008 13004 10015
+ 13004 1
+ 127 14959
+ 13059 5
+ 142 14961
= 14962 143
= 14961 1
+ 1 13003
+ 127 14965
spec 10008 13003 10015
+ 13003 1
+ 127 14968
+ 13058 5
+ 142 14970
= 14971 143
= 14970 1
+ 1 13002
+ 127 14974
spec 10008 13002 10015
+ 13002 1
+ 127 14977
+ 13057 5
+ 142 14979
= 14980 143
= 14979 1
+ 1 13001
+ 127 14983
spec 10008 13001 10015
+ 13001 1
+ 127 14986
+ 13056 5
+ 142 14988
= 14989 143
= 14988 1
+ 1 13000
+ 127 14992
spec 10008 13000 10015
+ 13000 1
+ 127 14995
+ 13055 5
+ 142 14997
= 14998 143
= 14997 1
+ 1 12999
+ 127 15001
spec 10008 12999 10015
+ 12999 1
+ 127 15004
+ 13054 5
+ 142 15006
= 15007 143
= 15006 1
+ 127 10108
spec 10008 127 10015
+ 127 128
+ 142 9989
= 15013 143
refl 15012
law 15015
subst 15014 128 10108 10163 15016
+ 13054 1
+ 142 143
= 15018 15019
spec 10068 127 10069
spec 15020 1 15021
subst 15009 15012 15010 15017 15022
subst 15009 15010 15001 15011 15023
refl 15005
law 15025
subst 15008 15004 15001 15024 15026
+ 13055 1
+ 142 15018
= 15028 15029
spec 10068 12999 10069
spec 15030 1 15031
subst 15000 15005 15002 15027 15032
subst 15000 15002 14992 15003 15033
refl 14996
law 15035
subst 14999 14995 14992 15034 15036
+ 13056 1
+ 142 15028
= 15038 15039
spec 10068 13000 10069
spec 15040 1 15041
subst 14991 14996 14993 15037 15042
subst 14991 14993 14983 14994 15043
refl 14987
law 15045
subst 14990 14986 14983 15044 15046
+ 13057 1
+ 142 15038
= 15048 15049
spec 10068 13001 10069
spec 15050 1 15051
subst 14982 14987 14984 15047 15052
subst 14982 14984 14974 14985 15053
refl 14978
law 15055
subst 14981 14977 14974 15054 15056
+ 13058 1
+ 142 15048
= 15058 15059
spec 10068 13002 10069
spec 15060 1 15061
subst 14973 14978 14975 15057 15062
subst 14973 14975 14965 14976 15063
refl 14969
law 15065
subst 14972 14968 14965 15064 15066
+ 13059 1
+ 142 15058
= 15068 15069
spec 10068 13003 10069
spec 15070 1 15071
subst 14964 14969 14966 15067 15072
subst 14964 14966 14956 14967 15073
refl 14960
law 15075
subst 14963 14959 14956 15074 15076
+ 13060 1
+ 142 15068
= 15078 15079
spec 10068 13004 10069
spec 15080 1 15081
subst 14955 14960 14957 15077 15082
subst 14955 14957 14947 14958 15083
refl 14951
law 15085
subst 14954 14950 14947 15084 15086
+ 13094 1
+ 142 15078
= 15088 15089
spec 10068 13005 10069
spec 15090 1 15091
subst 14946 14951 14948 15087 15092
subst 14946 14948 14938 14949 15093
refl 14942
law 15095
subst 14945 14941 14938 15094 15096
+ 13095 1
+ 127 15088
= 15098 15099
spec 10327 13006 10328
spec 15100 1 15101
subst 14937 14942 14939 15097 15102
subst 14937 14939 14929 14940 15103
refl 14933
law 15105
subst 14936 14932 14929 15104 15106
+ 13096 1
+ 127 15098
= 15108 15109
spec 10327 13007 10328
spec 15110 1 15111
subst 14928 14933 14930 15107 15112
subst 14928 14930 14920 14931 15113
refl 14924
law 15115
subst 14927 14923 14920 15114 15116
+ 13097 1
+ 127 15108
= 15118 15119
spec 10327 13008 10328
spec 15120 1 15121
subst 14919 14924 14921 15117 15122
subst 14919 14921 14911 14922 15123
refl 14915
law 15125
subst 14918 14914 14911 15124 15126
+ 13098 1
+ 127 15118
= 15128 15129
spec 10327 13009 10328
spec 15130 1 15131
subst 14910 14915 14912 15127 15132
subst 14910 14912 14902 14913 15133
refl 14906
law 15135
subst 14909 14905 14902 15134 15136
+ 13099 1
+ 127 15128
= 15138 15139
spec 10327 13010 10328
spec 15140 1 15141
subst 14901 14906 14903 15137 15142
subst 14901 14903 14893 14904 15143
refl 14897
law 15145
subst 14900 14896 14893 15144 15146
+ 13100 1
+ 127 15138
= 15148 15149
spec 10327 13011 10328
spec 15150 1 15151
subst 14892 14897 14894 15147 15152
subst 14892 14894 14884 14895 15153
refl 14888
law 15155
subst 14891 14887 14884 15154 15156
+ 13101 1
+ 127 15148
= 15158 15159
spec 10327 13012 10328
spec 15160 1 15161
subst 14883 14888 14885 15157 15162
subst 14883 14885 14875 14886 15163
refl 14879
law 15165
subst 14882 14878 14875 15164 15166
+ 13102 1
+ 127 15158
= 15168 15169
spec 10327 13013 10328
spec 15170 1 15171
subst 14874 14879 14876 15167 15172
subst 14874 14876 14865 14877 15173
refl 14870
law 15175
subst 14873 14869 14865 15174 15176
+ 14767 1
+ 127 15168
= 15178 15179
spec 10327 13014 10328
spec 15180 1 15181
subst 14864 14870 14866 15177 15182
subst 14864 14866 14856 14868 15183
refl 14860
law 15185
subst 14863 14859 14856 15184 15186
+ 14768 1
+ 17 15178
= 15188 15189
spec 10340 13015 10341
spec 15190 1 15191
subst 14855 14860 14857 15187 15192
subst 14855 14857 14847 14858 15193
refl 14851
law 15195
subst 14854 14850 14847 15194 15196
+ 14769 1
+ 17 15188
= 15198 15199
spec 10340 13016 10341
spec 15200 1 15201
subst 14846 14851 14848 15197 15202
subst 14846 14848 14838 14849 15203
refl 14842
law 15205
subst 14845 14841 14838 15204 15206
+ 14770 1
+ 17 15198
= 15208 15209
spec 10340 13017 10341
spec 15210 1 15211
subst 14837 14842 14839 15207 15212
subst 14837 14839 14829 14840 15213
refl 14833
law 15215
subst 14836 14832 14829 15214 15216
+ 14771 1
+ 17 15208
= 15218 15219
spec 10340 13018 10341
spec 15220 1 15221
subst 14828 14833 14830 15217 15222
subst 14828 14830 14820 14831 15223
refl 14824
law 15225
subst 14827 14823 14820 15224 15226
+ 14772 1
+ 17 15218
= 15228 15229
spec 10340 13019 10341
spec 15230 1 15231
subst 14819 14824 14821 15227 15232
subst 14819 14821 14811 14822 15233
refl 14815
law 15235
subst 14818 14814 14811 15234 15236
+ 14773 1
+ 17 15228
= 15238 15239
spec 10340 13020 10341
spec 15240 1 15241
subst 14810 14815 14812 15237 15242
subst 14810 14812 14802 14813 15243
refl 14806
law 15245
subst 14809 14805 14802 15244 15246
+ 14774 1
+ 17 15238
= 15248 15249
spec 10340 13021 10341
spec 15250 1 15251
subst 14801 14806 14803 15247 15252
subst 14801 14803 14793 14804 15253
refl 14797
law 15255
subst 14800 14796 14793 15254 15256
+ 14775 1
+ 17 15248
= 15258 15259
spec 10340 13022 10341
spec 15260 1 15261
subst 14792 14797 14794 15257 15262
subst 14792 14794 14779 14795 15263
refl 14788
law 15265
subst 14791 14787 14779 15264 15266
+ 14776 1
+ 17 15258
= 15268 15269
spec 10340 13023 10341
spec 15270 1 15271
subst 14778 14788 14780 15267 15272
subst 14778 14780 13025 14786 15273
= 12997 13
= 12996 1
+ 5 12751
+ 5 15277
+ 5 15278
+ 5 15279
+ 5 15280
+ 5 15281
+ 13015 15282
+ 17 17
+ 17 15284
+ 17 15285
+ 17 15286
+ 17 15287
+ 17 15288
+ 17 15289
+ 17 15290
+ 14767 15291
= 15292 1
+ 5 13092
+ 17 15294
+ 17 13110
+ 127 15296
= 15297 1
+ 5 13093
+ 17 13111
= 15300 25
refl 15299
law 15302
subst 15301 13093 13023 13189 15303
spec 10356 13092 10359
subst 15298 15299 13024 15304 15305
+ 13014 15282
+ 17 15307
+ 13102 15291
+ 127 15309
= 15310 128
= 15309 1
+ 5 13013
+ 5 15313
+ 5 15314
+ 5 15315
+ 5 15316
+ 5 15317
+ 5 15318
+ 5 15319
+ 5 15320
+ 17 15321
+ 17 13101
+ 17 15323
+ 17 15324
+ 17 15325
+ 17 15326
+ 17 15327
+ 17 15328
+ 17 15329
+ 17 15330
+ 127 15331
= 15332 1
+ 17 15320
+ 5 15334
+ 127 15330
+ 17 15336
= 15337 25
= 15336 1
+ 17 15319
+ 5 15340
+ 127 15329
+ 17 15342
= 15343 25
= 15342 1
+ 17 15318
+ 5 15346
+ 127 15328
+ 17 15348
= 15349 25
= 15348 1
+ 17 15317
+ 5 15352
+ 127 15327
+ 17 15354
= 15355 25
= 15354 1
+ 17 15316
+ 5 15358
+ 127 15326
+ 17 15360
= 15361 25
= 15360 1
+ 17 15315
+ 5 15364
+ 127 15325
+ 17 15366
= 15367 25
= 15366 1
+ 17 15314
+ 5 15370
+ 127 15324
+ 17 15372
= 15373 25
= 15372 1
+ 17 15313
+ 5 15376
+ 127 15323
+ 17 15378
= 15379 25
spec 10356 13013 10359
refl 15377
law 15382
subst 15380 15376 13085 15381 15383
spec 10356 15313 10359
subst 15375 15377 13086 15384 15385
refl 15371
law 15387
subst 15374 15370 13086 15386 15388
spec 10356 15314 10359
subst 15369 15371 13087 15389 15390
refl 15365
law 15392
subst 15368 15364 13087 15391 15393
spec 10356 15315 10359
subst 15363 15365 13088 15394 15395
refl 15359
law 15397
subst 15362 15358 13088 15396 15398
spec 10356 15316 10359
subst 15357 15359 13089 15399 15400
refl 15353
law 15402
subst 15356 15352 13089 15401 15403
spec 10356 15317 10359
subst 15351 15353 13090 15404 15405
refl 15347
law 15407
subst 15350 15346 13090 15406 15408
spec 10356 15318 10359
subst 15345 15347 13091 15409 15410
refl 15341
law 15412
subst 15344 15340 13091 15411 15413
spec 10356 15319 10359
subst 15339 15341 13092 15414 15415
refl 15335
law 15417
subst 15338 15334 13092 15416 15418
spec 10356 15320 10359
subst 15333 15335 15294 15419 15420
+ 13013 15282
+ 17 15422
+ 13101 15291
+ 127 15424
= 15425 128
= 15424 1
+ 5 13012
+ 5 15428
+ 5 15429
+ 5 15430
+ 5 15431
+ 5 15432
+ 5 15433
+ 5 15434
+ 5 15435
+ 17 15436
+ 17 13100
+ 17 15438
+ 17 15439
+ 17 15440
+ 17 15441
+ 17 15442
+ 17 15443
+ 17 15444
+ 17 15445
+ 127 15446
= 15447 1
+ 17 15435
+ 5 15449
+ 127 15445
+ 17 15451
= 15452 25
= 15451 1
+ 17 15434
+ 5 15455
+ 127 15444
+ 17 15457
= 15458 25
= 15457 1
+ 17 15433
+ 5 15461
+ 127 15443
+ 17 15463
= 15464 25
= 15463 1
+ 17 15432
+ 5 15467
+ 127 15442
+ 17 15469
= 15470 25
= 15469 1
+ 17 15431
+ 5 15473
+ 127 15441
+ 17 15475
= 15476 25
= 15475 1
+ 17 15430
+ 5 15479
+ 127 15440
+ 17 15481
= 15482 25
= 15481 1
+ 17 15429
+ 5 15485
+ 127 15439
+ 17 15487
= 15488 25
= 15487 1
+ 17 15428
+ 5 15491
+ 127 15438
+ 17 15493
= 15494 25
spec 10356 13012 10359
refl 15492
law 15497
subst 15495 15491 15313 15496 15498
spec 10356 15428 10359
subst 15490 15492 15314 15499 15500
refl 15486
law 15502
subst 15489 15485 15314 15501 15503
spec 10356 15429 10359
subst 15484 15486 15315 15504 15505
refl 15480
law 15507
subst 15483 15479 15315 15506 15508
spec 10356 15430 10359
subst 15478 15480 15316 15509 15510
refl 15474
law 15512
subst 15477 15473 15316 15511 15513
spec 10356 15431 10359
subst 15472 15474 15317 15514 15515
refl 15468
law 15517
subst 15471 15467 15317 15516 15518
spec 10356 15432 10359
subst 15466 15468 15318 15519 15520
refl 15462
law 15522
subst 15465 15461 15318 15521 15523
spec 10356 15433 10359
subst 15460 15462 15319 15524 15525
refl 15456
law 15527
subst 15459 15455 15319 15526 15528
spec 10356 15434 10359
subst 15454 15456 15320 15529 15530
refl 15450
law 15532
subst 15453 15449 15320 15531 15533
spec 10356 15435 10359
subst 15448 15450 15321 15534 15535
+ 13012 15282
+ 17 15537
+ 13100 15291
+ 127 15539
= 15540 128
= 15539 1
+ 5 13011
+ 5 15543
+ 5 15544
+ 5 15545
+ 5 15546
+ 5 15547
+ 5 15548
+ 5 15549
+ 5 15550
+ 17 15551
+ 17 13099
+ 17 15553
+ 17 15554
+ 17 15555
+ 17 15556
+ 17 15557
+ 17 15558
+ 17 15559
+ 17 15560
+ 127 15561
= 15562 1
+ 17 15550
+ 5 15564
+ 127 15560
+ 17 15566
= 15567 25
= 15566 1
+ 17 15549
+ 5 15570
+ 127 15559
+ 17 15572
= 15573 25
= 15572 1
+ 17 15548
+ 5 15576
+ 127 15558
+ 17 15578
= 15579 25
= 15578 1
+ 17 15547
+ 5 15582
+ 127 15557
+ 17 15584
= 15585 25
= 15584 1
+ 17 15546
+ 5 15588
+ 127 15556
+ 17 15590
= 15591 25
= 15590 1
+ 17 15545
+ 5 15594
+ 127 15555
+ 17 15596
= 15597 25
= 15596 1
+ 17 15544
+ 5 15600
+ 127 15554
+ 17 15602
= 15603 25
= 15602 1
+ 17 15543
+ 5 15606
+ 127 15553
+ 17 15608
= 15609 25
spec 10356 13011 10359
refl 15607
law 15612
subst 15610 15606 15428 15611 15613
spec 10356 15543 10359
subst 15605 15607 15429 15614 15615
refl 15601
law 15617
subst 15604 15600 15429 15616 15618
spec 10356 15544 10359
subst 15599 15601 15430 15619 15620
refl 15595
law 15622
subst 15598 15594 15430 15621 15623
spec 10356 15545 10359
subst 15593 15595 15431 15624 15625
refl 15589
law 15627
subst 15592 15588 15431 15626 15628
spec 10356 15546 10359
subst 15587 15589 15432 15629 15630
refl 15583
law 15632
subst 15586 15582 15432 15631 15633
spec 10356 15547 10359
subst 15581 15583 15433 15634 15635
refl 15577
law 15637
subst 15580 15576 15433 15636 15638
spec 10356 15548 10359
subst 15575 15577 15434 15639 15640
refl 15571
law 15642
subst 15574 15570 15434 15641 15643
spec 10356 15549 10359
subst 15569 15571 15435 15644 15645
refl 15565
law 15647
subst 15568 15564 15435 15646 15648
spec 10356 15550 10359
subst 15563 15565 15436 15649 15650
+ 13011 15282
+ 17 15652
+ 13099 15291
+ 127 15654
= 15655 128
= 15654 1
+ 5 13010
+ 5 15658
+ 5 15659
+ 5 15660
+ 5 15661
+ 5 15662
+ 5 15663
+ 5 15664
+ 5 15665
+ 17 15666
+ 17 13098
+ 17 15668
+ 17 15669
+ 17 15670
+ 17 15671
+ 17 15672
+ 17 15673
+ 17 15674
+ 17 15675
+ 127 15676
= 15677 1
+ 17 15665
+ 5 15679
+ 127 15675
+ 17 15681
= 15682 25
= 15681 1
+ 17 15664
+ 5 15685
+ 127 15674
+ 17 15687
= 15688 25
= 15687 1
+ 17 15663
+ 5 15691
+ 127 15673
+ 17 15693
= 15694 25
= 15693 1
+ 17 15662
+ 5 15697
+ 127 15672
+ 17 15699
= 15700 25
= 15699 1
+ 17 15661
+ 5 15703
+ 127 15671
+ 17 15705
= 15706 25
= 15705 1
+ 17 15660
+ 5 15709
+ 127 15670
+ 17 15711
= 15712 25
= 15711 1
+ 17 15659
+ 5 15715
+ 127 15669
+ 17 15717
= 15718 25
= 15717 1
+ 17 15658
+ 5 15721
+ 127 15668
+ 17 15723
= 15724 25
spec 10356 13010 10359
refl 15722
law 15727
subst 15725 15721 15543 15726 15728
spec 10356 15658 10359
subst 15720 15722 15544 15729 15730
refl 15716
law 15732
subst 15719 15715 15544 15731 15733
spec 10356 15659 10359
subst 15714 15716 15545 15734 15735
refl 15710
law 15737
subst 15713 15709 15545 15736 15738
spec 10356 15660 10359
subst 15708 15710 15546 15739 15740
refl 15704
law 15742
subst 15707 15703 15546 15741 15743
spec 10356 15661 10359
subst 15702 15704 15547 15744 15745
refl 15698
law 15747
subst 15701 15697 15547 15746 15748
spec 10356 15662 10359
subst 15696 15698 15548 15749 15750
refl 15692
law 15752
subst 15695 15691 15548 15751 15753
spec 10356 15663 10359
subst 15690 15692 15549 15754 15755
refl 15686
law 15757
subst 15689 15685 15549 15756 15758
spec 10356 15664 10359
subst 15684 15686 15550 15759 15760
refl 15680
law 15762
subst 15683 15679 15550 15761 15763
spec 10356 15665 10359
subst 15678 15680 15551 15764 15765
+ 13010 15282
+ 17 15767
+ 13098 15291
+ 127 15769
= 15770 128
= 15769 1
+ 5 13009
+ 5 15773
+ 5 15774
+ 5 15775
+ 5 15776
+ 5 15777
+ 5 15778
+ 5 15779
+ 5 15780
+ 17 15781
+ 17 13097
+ 17 15783
+ 17 15784
+ 17 15785
+ 17 15786
+ 17 15787
+ 17 15788
+ 17 15789
+ 17 15790
+ 127 15791
= 15792 1
+ 17 15780
+ 5 15794
+ 127 15790
+ 17 15796
= 15797 25
= 15796 1
+ 17 15779
+ 5 15800
+ 127 15789
+ 17 15802
= 15803 25
= 15802 1
+ 17 15778
+ 5 15806
+ 127 15788
+ 17 15808
= 15809 25
= 15808 1
+ 17 15777
+ 5 15812
+ 127 15787
+ 17 15814
= 15815 25
= 15814 1
+ 17 15776
+ 5 15818
+ 127 15786
+ 17 15820
= 15821 25
= 15820 1
+ 17 15775
+ 5 15824
+ 127 15785
+ 17 15826
= 15827 25
= 15826 1
+ 17 15774
+ 5 15830
+ 127 15784
+ 17 15832
= 15833 25
= 15832 1
+ 17 15773
+ 5 15836
+ 127 15783
+ 17 15838
= 15839 25
spec 10356 13009 10359
refl 15837
law 15842
subst 15840 15836 15658 15841 15843
spec 10356 15773 10359
subst 15835 15837 15659 15844 15845
refl 15831
law 15847
subst 15834 15830 15659 15846 15848
spec 10356 15774 10359
subst 15829 15831 15660 15849 15850
refl 15825
law 15852
subst 15828 15824 15660 15851 15853
spec 10356 15775 10359
subst 15823 15825 15661 15854 15855
refl 15819
law 15857
subst 15822 15818 15661 15856 15858
spec 10356 15776 10359
subst 15817 15819 15662 15859 15860
refl 15813
law 15862
subst 15816 15812 15662 15861 15863
spec 10356 15777 10359
subst 15811 15813 15663 15864 15865
refl 15807
law 15867
subst 15810 15806 15663 15866 15868
spec 10356 15778 10359
subst 15805 15807 15664 15869 15870
refl 15801
law 15872
subst 15804 15800 15664 15871 15873
spec 10356 15779 10359
subst 15799 15801 15665 15874 15875
refl 15795
law 15877
subst 15798 15794 15665 15876 15878
spec 10356 15780 10359
subst 15793 15795 15666 15879 15880
+ 13009 15282
+ 17 15882
+ 13097 15291
+ 127 15884
= 15885 128
= 15884 1
+ 5 13008
+ 5 15888
+ 5 15889
+ 5 15890
+ 5 15891
+ 5 15892
+ 5 15893
+ 5 15894
+ 5 15895
+ 17 15896
+ 17 13096
+ 17 15898
+ 17 15899
+ 17 15900
+ 17 15901
+ 17 15902
+ 17 15903
+ 17 15904
+ 17 15905
+ 127 15906
= 15907 1
+ 17 15895
+ 5 15909
+ 127 15905
+ 17 15911
= 15912 25
= 15911 1
+ 17 15894
+ 5 15915
+ 127 15904
+ 17 15917
= 15918 25
= 15917 1
+ 17 15893
+ 5 15921
+ 127 15903
+ 17 15923
= 15924 25
= 15923 1
+ 17 15892
+ 5 15927
+ 127 15902
+ 17 15929
= 15930 25
= 15929 1
+ 17 15891
+ 5 15933
+ 127 15901
+ 17 15935
= 15936 25
= 15935 1
+ 17 15890
+ 5 15939
+ 127 15900
+ 17 15941
= 15942 25
= 15941 1
+ 17 15889
+ 5 15945
+ 127 15899
+ 17 15947
= 15948 25
= 15947 1
+ 17 15888
+ 5 15951
+ 127 15898
+ 17 15953
= 15954 25
spec 10356 13008 10359
refl 15952
law 15957
subst 15955 15951 15773 15956 15958
spec 10356 15888 10359
subst 15950 15952 15774 15959 15960
refl 15946
law 15962
subst 15949 15945 15774 15961 15963
spec 10356 15889 10359
subst 15944 15946 15775 15964 15965
refl 15940
law 15967
subst 15943 15939 15775 15966 15968
spec 10356 15890 10359
subst 15938 15940 15776 15969 15970
refl 15934
law 15972
subst 15937 15933 15776 15971 15973
spec 10356 15891 10359
subst 15932 15934 15777 15974 15975
refl 15928
law 15977
subst 15931 15927 15777 15976 15978
spec 10356 15892 10359
subst 15926 15928 15778 15979 15980
refl 15922
law 15982
subst 15925 15921 15778 15981 15983
spec 10356 15893 10359
subst 15920 15922 15779 15984 15985
refl 15916
law 15987
subst 15919 15915 15779 15986 15988
spec 10356 15894 10359
subst 15914 15916 15780 15989 15990
refl 15910
law 15992
subst 15913 15909 15780 15991 15993
spec 10356 15895 10359
subst 15908 15910 15781 15994 15995
+ 13008 15282
+ 17 15997
+ 13096 15291
+ 127 15999
= 16000 128
= 15999 1
+ 5 13007
+ 5 16003
+ 5 16004
+ 5 16005
+ 5 16006
+ 5 16007
+ 5 16008
+ 5 16009
+ 5 16010
+ 17 16011
+ 17 13095
+ 17 16013
+ 17 16014
+ 17 16015
+ 17 16016
+ 17 16017
+ 17 16018
+ 17 16019
+ 17 16020
+ 127 16021
= 16022 1
+ 17 16010
+ 5 16024
+ 127 16020
+ 17 16026
= 16027 25
= 16026 1
+ 17 16009
+ 5 16030
+ 127 16019
+ 17 16032
= 16033 25
= 16032 1
+ 17 16008
+ 5 16036
+ 127 16018
+ 17 16038
= 16039 25
= 16038 1
+ 17 16007
+ 5 16042
+ 127 16017
+ 17 16044
= 16045 25
= 16044 1
+ 17 16006
+ 5 16048
+ 127 16016
+ 17 16050
= 16051 25
= 16050 1
+ 17 16005
+ 5 16054
+ 127 16015
+ 17 16056
= 16057 25
= 16056 1
+ 17 16004
+ 5 16060
+ 127 16014
+ 17 16062
= 16063 25
= 16062 1
+ 17 16003
+ 5 16066
+ 127 16013
+ 17 16068
= 16069 25
spec 10356 13007 10359
refl 16067
law 16072
subst 16070 16066 15888 16071 16073
spec 10356 16003 10359
subst 16065 16067 15889 16074 16075
refl 16061
law 16077
subst 16064 16060 15889 16076 16078
spec 10356 16004 10359
subst 16059 16061 15890 16079 16080
refl 16055
law 16082
subst 16058 16054 15890 16081 16083
spec 10356 16005 10359
subst 16053 16055 15891 16084 16085
refl 16049
law 16087
subst 16052 16048 15891 16086 16088
spec 10356 16006 10359
subst 16047 16049 15892 16089 16090
refl 16043
law 16092
subst 16046 16042 15892 16091 16093
spec 10356 16007 10359
subst 16041 16043 15893 16094 16095
refl 16037
law 16097
subst 16040 16036 15893 16096 16098
spec 10356 16008 10359
subst 16035 16037 15894 16099 16100
refl 16031
law 16102
subst 16034 16030 15894 16101 16103
spec 10356 16009 10359
subst 16029 16031 15895 16104 16105
refl 16025
law 16107
subst 16028 16024 15895 16106 16108
spec 10356 16010 10359
subst 16023 16025 15896 16109 16110
+ 13007 15282
+ 17 16112
+ 13095 15291
+ 127 16114
= 16115 128
= 16114 1
+ 5 13006
+ 5 16118
+ 5 16119
+ 5 16120
+ 5 16121
+ 5 16122
+ 5 16123
+ 5 16124
+ 5 16125
+ 17 16126
+ 17 13094
+ 17 16128
+ 17 16129
+ 17 16130
+ 17 16131
+ 17 16132
+ 17 16133
+ 17 16134
+ 17 16135
+ 127 16136
= 16137 1
+ 17 16125
+ 5 16139
+ 127 16135
+ 17 16141
= 16142 25
= 16141 1
+ 17 16124
+ 5 16145
+ 127 16134
+ 17 16147
= 16148 25
= 16147 1
+ 17 16123
+ 5 16151
+ 127 16133
+ 17 16153
= 16154 25
= 16153 1
+ 17 16122
+ 5 16157
+ 127 16132
+ 17 16159
= 16160 25
= 16159 1
+ 17 16121
+ 5 16163
+ 127 16131
+ 17 16165
= 16166 25
= 16165 1
+ 17 16120
+ 5 16169
+ 127 16130
+ 17 16171
= 16172 25
= 16171 1
+ 17 16119
+ 5 16175
+ 127 16129
+ 17 16177
= 16178 25
= 16177 1
+ 17 16118
+ 5 16181
+ 127 16128
+ 17 16183
= 16184 25
spec 10356 13006 10359
refl 16182
law 16187
subst 16185 16181 16003 16186 16188
spec 10356 16118 10359
subst 16180 16182 16004 16189 16190
refl 16176
law 16192
subst 16179 16175 16004 16191 16193
spec 10356 16119 10359
subst 16174 16176 16005 16194 16195
refl 16170
law 16197
subst 16173 16169 16005 16196 16198
spec 10356 16120 10359
subst 16168 16170 16006 16199 16200
refl 16164
law 16202
subst 16167 16163 16006 16201 16203
spec 10356 16121 10359
subst 16162 16164 16007 16204 16205
refl 16158
law 16207
subst 16161 16157 16007 16206 16208
spec 10356 16122 10359
subst 16156 16158 16008 16209 16210
refl 16152
law 16212
subst 16155 16151 16008 16211 16213
spec 10356 16123 10359
subst 16150 16152 16009 16214 16215
refl 16146
law 16217
subst 16149 16145 16009 16216 16218
spec 10356 16124 10359
subst 16144 16146 16010 16219 16220
refl 16140
law 16222
subst 16143 16139 16010 16221 16223
spec 10356 16125 10359
subst 16138 16140 16011 16224 16225
+ 13006 15282
+ 17 16227
+ 13094 15291
+ 127 16229
= 16230 128
= 16229 1
+ 5 13005
+ 5 16233
+ 5 16234
+ 5 16235
+ 5 16236
+ 5 16237
+ 5 16238
+ 5 16239
+ 5 16240
+ 127 16241
+ 17 13060
+ 17 16243
+ 17 16244
+ 17 16245
+ 17 16246
+ 17 16247
+ 17 16248
+ 17 16249
+ 17 16250
+ 142 16251
= 16252 1
+ 127 16240
+ 5 16254
+ 142 16250
+ 17 16256
= 16257 25
= 16256 1
+ 127 16239
+ 5 16260
+ 142 16249
+ 17 16262
= 16263 25
= 16262 1
+ 127 16238
+ 5 16266
+ 142 16248
+ 17 16268
= 16269 25
= 16268 1
+ 127 16237
+ 5 16272
+ 142 16247
+ 17 16274
= 16275 25
= 16274 1
+ 127 16236
+ 5 16278
+ 142 16246
+ 17 16280
= 16281 25
= 16280 1
+ 127 16235
+ 5 16284
+ 142 16245
+ 17 16286
= 16287 25
= 16286 1
+ 127 16234
+ 5 16290
+ 142 16244
+ 17 16292
= 16293 25
= 16292 1
+ 127 16233
+ 5 16296
+ 142 16243
+ 17 16298
= 16299 25
spec 10223 13005 10224
refl 16297
law 16302
subst 16300 16296 16118 16301 16303
spec 10223 16233 10224
subst 16295 16297 16119 16304 16305
refl 16291
law 16307
subst 16294 16290 16119 16306 16308
spec 10223 16234 10224
subst 16289 16291 16120 16309 16310
refl 16285
law 16312
subst 16288 16284 16120 16311 16313
spec 10223 16235 10224
subst 16283 16285 16121 16314 16315
refl 16279
law 16317
subst 16282 16278 16121 16316 16318
spec 10223 16236 10224
subst 16277 16279 16122 16319 16320
refl 16273
law 16322
subst 16276 16272 16122 16321 16323
spec 10223 16237 10224
subst 16271 16273 16123 16324 16325
refl 16267
law 16327
subst 16270 16266 16123 16326 16328
spec 10223 16238 10224
subst 16265 16267 16124 16329 16330
refl 16261
law 16332
subst 16264 16260 16124 16331 16333
spec 10223 16239 10224
subst 16259 16261 16125 16334 16335
refl 16255
law 16337
subst 16258 16254 16125 16336 16338
spec 10223 16240 10224
subst 16253 16255 16126 16339 16340
+ 13005 15282
+ 127 16342
+ 13060 15291
+ 142 16344
= 16345 143
= 16344 1
+ 5 13004
+ 5 16348
+ 5 16349
+ 5 16350
+ 5 16351
+ 5 16352
+ 5 16353
+ 5 16354
+ 5 16355
+ 127 16356
+ 17 13059
+ 17 16358
+ 17 16359
+ 17 16360
+ 17 16361
+ 17 16362
+ 17 16363
+ 17 16364
+ 17 16365
+ 142 16366
= 16367 1
+ 127 16355
+ 5 16369
+ 142 16365
+ 17 16371
= 16372 25
= 16371 1
+ 127 16354
+ 5 16375
+ 142 16364
+ 17 16377
= 16378 25
= 16377 1
+ 127 16353
+ 5 16381
+ 142 16363
+ 17 16383
= 16384 25
= 16383 1
+ 127 16352
+ 5 16387
+ 142 16362
+ 17 16389
= 16390 25
= 16389 1
+ 127 16351
+ 5 16393
+ 142 16361
+ 17 16395
= 16396 25
= 16395 1
+ 127 16350
+ 5 16399
+ 142 16360
+ 17 16401
= 16402 25
= 16401 1
+ 127 16349
+ 5 16405
+ 142 16359
+ 17 16407
= 16408 25
= 16407 1
+ 127 16348
+ 5 16411
+ 142 16358
+ 17 16413
= 16414 25
spec 10223 13004 10224
refl 16412
law 16417
subst 16415 16411 16233 16416 16418
spec 10223 16348 10224
subst 16410 16412 16234 16419 16420
refl 16406
law 16422
subst 16409 16405 16234 16421 16423
spec 10223 16349 10224
subst 16404 16406 16235 16424 16425
refl 16400
law 16427
subst 16403 16399 16235 16426 16428
spec 10223 16350 10224
subst 16398 16400 16236 16429 16430
refl 16394
law 16432
subst 16397 16393 16236 16431 16433
spec 10223 16351 10224
subst 16392 16394 16237 16434 16435
refl 16388
law 16437
subst 16391 16387 16237 16436 16438
spec 10223 16352 10224
subst 16386 16388 16238 16439 16440
refl 16382
law 16442
subst 16385 16381 16238 16441 16443
spec 10223 16353 10224
subst 16380 16382 16239 16444 16445
refl 16376
law 16447
subst 16379 16375 16239 16446 16448
spec 10223 16354 10224
subst 16374 16376 16240 16449 16450
refl 16370
law 16452
subst 16373 16369 16240 16451 16453
spec 10223 16355 10224
subst 16368 16370 16241 16454 16455
+ 13004 15282
+ 127 16457
+ 13059 15291
+ 142 16459
= 16460 143
= 16459 1
+ 5 13003
+ 5 16463
+ 5 16464
+ 5 16465
+ 5 16466
+ 5 16467
+ 5 16468
+ 5 16469
+ 5 16470
+ 127 16471
+ 17 13058
+ 17 16473
+ 17 16474
+ 17 16475
+ 17 16476
+ 17 16477
+ 17 16478
+ 17 16479
+ 17 16480
+ 142 16481
= 16482 1
+ 127 16470
+ 5 16484
+ 142 16480
+ 17 16486
= 16487 25
= 16486 1
+ 127 16469
+ 5 16490
+ 142 16479
+ 17 16492
= 16493 25
= 16492 1
+ 127 16468
+ 5 16496
+ 142 16478
+ 17 16498
= 16499 25
= 16498 1
+ 127 16467
+ 5 16502
+ 142 16477
+ 17 16504
= 16505 25
= 16504 1
+ 127 16466
+ 5 16508
+ 142 16476
+ 17 16510
= 16511 25
= 16510 1
+ 127 16465
+ 5 16514
+ 142 16475
+ 17 16516
= 16517 25
= 16516 1
+ 127 16464
+ 5 16520
+ 142 16474
+ 17 16522
= 16523 25
= 16522 1
+ 127 16463
+ 5 16526
+ 142 16473
+ 17 16528
= 16529 25
spec 10223 13003 10224
refl 16527
law 16532
subst 16530 16526 16348 16531 16533
spec 10223 16463 10224
subst 16525 16527 16349 16534 16535
refl 16521
law 16537
subst 16524 16520 16349 16536 16538
spec 10223 16464 10224
subst 16519 16521 16350 16539 16540
refl 16515
law 16542
subst 16518 16514 16350 16541 16543
spec 10223 16465 10224
subst 16513 16515 16351 16544 16545
refl 16509
law 16547
subst 16512 16508 16351 16546 16548
spec 10223 16466 10224
subst 16507 16509 16352 16549 16550
refl 16503
law 16552
subst 16506 16502 16352 16551 16553
spec 10223 16467 10224
subst 16501 16503 16353 16554 16555
refl 16497
law 16557
subst 16500 16496 16353 16556 16558
spec 10223 16468 10224
subst 16495 16497 16354 16559 16560
refl 16491
law 16562
subst 16494 16490 16354 16561 16563
spec 10223 16469 10224
subst 16489 16491 16355 16564 16565
refl 16485
law 16567
subst 16488 16484 16355 16566 16568
spec 10223 16470 10224
subst 16483 16485 16356 16569 16570
+ 13003 15282
+ 127 16572
+ 13058 15291
+ 142 16574
= 16575 143
= 16574 1
+ 5 13002
+ 5 16578
+ 5 16579
+ 5 16580
+ 5 16581
+ 5 16582
+ 5 16583
+ 5 16584
+ 5 16585
+ 127 16586
+ 17 13057
+ 17 16588
+ 17 16589
+ 17 16590
+ 17 16591
+ 17 16592
+ 17 16593
+ 17 16594
+ 17 16595
+ 142 16596
= 16597 1
+ 127 16585
+ 5 16599
+ 142 16595
+ 17 16601
= 16602 25
= 16601 1
+ 127 16584
+ 5 16605
+ 142 16594
+ 17 16607
= 16608 25
= 16607 1
+ 127 16583
+ 5 16611
+ 142 16593
+ 17 16613
= 16614 25
= 16613 1
+ 127 16582
+ 5 16617
+ 142 16592
+ 17 16619
= 16620 25
= 16619 1
+ 127 16581
+ 5 16623
+ 142 16591
+ 17 16625
= 16626 25
= 16625 1
+ 127 16580
+ 5 16629
+ 142 16590
+ 17 16631
= 16632 25
= 16631 1
+ 127 16579
+ 5 16635
+ 142 16589
+ 17 16637
= 16638 25
= 16637 1
+ 127 16578
+ 5 16641
+ 142 16588
+ 17 16643
= 16644 25
spec 10223 13002 10224
refl 16642
law 16647
subst 16645 16641 16463 16646 16648
spec 10223 16578 10224
subst 16640 16642 16464 16649 16650
refl 16636
law 16652
subst 16639 16635 16464 16651 16653
spec 10223 16579 10224
subst 16634 16636 16465 16654 16655
refl 16630
law 16657
subst 16633 16629 16465 16656 16658
spec 10223 16580 10224
subst 16628 16630 16466 16659 16660
refl 16624
law 16662
subst 16627 16623 16466 16661 16663
spec 10223 16581 10224
subst 16622 16624 16467 16664 16665
refl 16618
law 16667
subst 16621 16617 16467 16666 16668
spec 10223 16582 10224
subst 16616 16618 16468 16669 16670
refl 16612
law 16672
subst 16615 16611 16468 16671 16673
spec 10223 16583 10224
subst 16610 16612 16469 16674 16675
refl 16606
law 16677
subst 16609 16605 16469 16676 16678
spec 10223 16584 10224
subst 16604 16606 16470 16679 16680
refl 16600
law 16682
subst 16603 16599 16470 16681 16683
spec 10223 16585 10224
subst 16598 16600 16471 16684 16685
+ 13002 15282
+ 127 16687
+ 13057 15291
+ 142 16689
= 16690 143
= 16689 1
+ 5 13001
+ 5 16693
+ 5 16694
+ 5 16695
+ 5 16696
+ 5 16697
+ 5 16698
+ 5 16699
+ 5 16700
+ 127 16701
+ 17 13056
+ 17 16703
+ 17 16704
+ 17 16705
+ 17 16706
+ 17 16707
+ 17 16708
+ 17 16709
+ 17 16710
+ 142 16711
= 16712 1
+ 127 16700
+ 5 16714
+ 142 16710
+ 17 16716
= 16717 25
= 16716 1
+ 127 16699
+ 5 16720
+ 142 16709
+ 17 16722
= 16723 25
= 16722 1
+ 127 16698
+ 5 16726
+ 142 16708
+ 17 16728
= 16729 25
= 16728 1
+ 127 16697
+ 5 16732
+ 142 16707
+ 17 16734
= 16735 25
= 16734 1
+ 127 16696
+ 5 16738
+ 142 16706
+ 17 16740
= 16741 25
= 16740 1
+ 127 16695
+ 5 16744
+ 142 16705
+ 17 16746
= 16747 25
= 16746 1
+ 127 16694
+ 5 16750
+ 142 16704
+ 17 16752
= 16753 25
= 16752 1
+ 127 16693
+ 5 16756
+ 142 16703
+ 17 16758
= 16759 25
spec 10223 13001 10224
refl 16757
law 16762
subst 16760 16756 16578 16761 16763
spec 10223 16693 10224
subst 16755 16757 16579 16764 16765
refl 16751
law 16767
subst 16754 16750 16579 16766 16768
spec 10223 16694 10224
subst 16749 16751 16580 16769 16770
refl 16745
law 16772
subst 16748 16744 16580 16771 16773
spec 10223 16695 10224
subst 16743 16745 16581 16774 16775
refl 16739
law 16777
subst 16742 16738 16581 16776 16778
spec 10223 16696 10224
subst 16737 16739 16582 16779 16780
refl 16733
law 16782
subst 16736 16732 16582 16781 16783
spec 10223 16697 10224
subst 16731 16733 16583 16784 16785
refl 16727
law 16787
subst 16730 16726 16583 16786 16788
spec 10223 16698 10224
subst 16725 16727 16584 16789 16790
refl 16721
law 16792
subst 16724 16720 16584 16791 16793
spec 10223 16699 10224
subst 16719 16721 16585 16794 16795
refl 16715
law 16797
subst 16718 16714 16585 16796 16798
spec 10223 16700 10224
subst 16713 16715 16586 16799 16800
+ 13001 15282
+ 127 16802
+ 13056 15291
+ 142 16804
= 16805 143
= 16804 1
+ 5 13000
+ 5 16808
+ 5 16809
+ 5 16810
+ 5 16811
+ 5 16812
+ 5 16813
+ 5 16814
+ 5 16815
+ 127 16816
+ 17 13055
+ 17 16818
+ 17 16819
+ 17 16820
+ 17 16821
+ 17 16822
+ 17 16823
+ 17 16824
+ 17 16825
+ 142 16826
= 16827 1
+ 127 16815
+ 5 16829
+ 142 16825
+ 17 16831
= 16832 25
= 16831 1
+ 127 16814
+ 5 16835
+ 142 16824
+ 17 16837
= 16838 25
= 16837 1
+ 127 16813
+ 5 16841
+ 142 16823
+ 17 16843
= 16844 25
= 16843 1
+ 127 16812
+ 5 16847
+ 142 16822
+ 17 16849
= 16850 25
= 16849 1
+ 127 16811
+ 5 16853
+ 142 16821
+ 17 16855
= 16856 25
= 16855 1
+ 127 16810
+ 5 16859
+ 142 16820
+ 17 16861
= 16862 25
= 16861 1
+ 127 16809
+ 5 16865
+ 142 16819
+ 17 16867
= 16868 25
= 16867 1
+ 127 16808
+ 5 16871
+ 142 16818
+ 17 16873
= 16874 25
spec 10223 13000 10224
refl 16872
law 16877
subst 16875 16871 16693 16876 16878
spec 10223 16808 10224
subst 16870 16872 16694 16879 16880
refl 16866
law 16882
subst 16869 16865 16694 16881 16883
spec 10223 16809 10224
subst 16864 16866 16695 16884 16885
refl 16860
law 16887
subst 16863 16859 16695 16886 16888
spec 10223 16810 10224
subst 16858 16860 16696 16889 16890
refl 16854
law 16892
subst 16857 16853 16696 16891 16893
spec 10223 16811 10224
subst 16852 16854 16697 16894 16895
refl 16848
law 16897
subst 16851 16847 16697 16896 16898
spec 10223 16812 10224
subst 16846 16848 16698 16899 16900
refl 16842
law 16902
subst 16845 16841 16698 16901 16903
spec 10223 16813 10224
subst 16840 16842 16699 16904 16905
refl 16836
law 16907
subst 16839 16835 16699 16906 16908
spec 10223 16814 10224
subst 16834 16836 16700 16909 16910
refl 16830
law 16912
subst 16833 16829 16700 16911 16913
spec 10223 16815 10224
subst 16828 16830 16701 16914 16915
+ 13000 15282
+ 127 16917
+ 13055 15291
+ 142 16919
= 16920 143
= 16919 1
+ 5 12999
+ 5 16923
+ 5 16924
+ 5 16925
+ 5 16926
+ 5 16927
+ 5 16928
+ 5 16929
+ 5 16930
+ 127 16931
+ 17 13054
+ 17 16933
+ 17 16934
+ 17 16935
+ 17 16936
+ 17 16937
+ 17 16938
+ 17 16939
+ 17 16940
+ 142 16941
= 16942 1
+ 127 16930
+ 5 16944
+ 142 16940
+ 17 16946
= 16947 25
= 16946 1
+ 127 16929
+ 5 16950
+ 142 16939
+ 17 16952
= 16953 25
= 16952 1
+ 127 16928
+ 5 16956
+ 142 16938
+ 17 16958
= 16959 25
= 16958 1
+ 127 16927
+ 5 16962
+ 142 16937
+ 17 16964
= 16965 25
= 16964 1
+ 127 16926
+ 5 16968
+ 142 16936
+ 17 16970
= 16971 25
= 16970 1
+ 127 16925
+ 5 16974
+ 142 16935
+ 17 16976
= 16977 25
= 16976 1
+ 127 16924
+ 5 16980
+ 142 16934
+ 17 16982
= 16983 25
= 16982 1
+ 127 16923
+ 5 16986
+ 142 16933
+ 17 16988
= 16989 25
spec 10223 12999 10224
refl 16987
law 16992
subst 16990 16986 16808 16991 16993
spec 10223 16923 10224
subst 16985 16987 16809 16994 16995
refl 16981
law 16997
subst 16984 16980 16809 16996 16998
spec 10223 16924 10224
subst 16979 16981 16810 16999 17000
refl 16975
law 17002
subst 16978 16974 16810 17001 17003
spec 10223 16925 10224
subst 16973 16975 16811 17004 17005
refl 16969
law 17007
subst 16972 16968 16811 17006 17008
spec 10223 16926 10224
subst 16967 16969 16812 17009 17010
refl 16963
law 17012
subst 16966 16962 16812 17011 17013
spec 10223 16927 10224
subst 16961 16963 16813 17014 17015
refl 16957
law 17017
subst 16960 16956 16813 17016 17018
spec 10223 16928 10224
subst 16955 16957 16814 17019 17020
refl 16951
law 17022
subst 16954 16950 16814 17021 17023
spec 10223 16929 10224
subst 16949 16951 16815 17024 17025
refl 16945
law 17027
subst 16948 16944 16815 17026 17028
spec 10223 16930 10224
subst 16943 16945 16816 17029 17030
+ 12999 15282
+ 127 17032
+ 13054 15291
+ 142 17034
= 17035 143
= 17034 1
+ 5 1850
+ 5 17038
+ 5 17039
+ 5 17040
+ 5 17041
+ 5 17042
+ 5 17043
+ 5 17044
+ 127 17045
+ 17 1803
+ 17 17047
+ 17 17048
+ 17 17049
+ 17 17050
+ 17 17051
+ 17 17052
+ 17 17053
+ 142 17054
= 17055 1
+ 127 17044
+ 5 17057
+ 142 17053
+ 17 17059
= 17060 25
= 17059 1
+ 127 17043
+ 5 17063
+ 142 17052
+ 17 17065
= 17066 25
= 17065 1
+ 127 17042
+ 5 17069
+ 142 17051
+ 17 17071
= 17072 25
= 17071 1
+ 127 17041
+ 5 17075
+ 142 17050
+ 17 17077
= 17078 25
= 17077 1
+ 127 17040
+ 5 17081
+ 142 17049
+ 17 17083
= 17084 25
= 17083 1
+ 127 17039
+ 5 17087
+ 142 17048
+ 17 17089
= 17090 25
= 17089 1
+ 127 17038
+ 5 17093
+ 142 17047
+ 17 17095
= 17096 25
= 17095 1
+ 127 1850
+ 5 17099
+ 142 1803
+ 17 17101
= 17102 25
spec 10223 127 10224
refl 17100
law 17105
subst 17103 17099 16923 17104 17106
spec 10223 1850 10224
subst 17098 17100 16924 17107 17108
refl 17094
law 17110
subst 17097 17093 16924 17109 17111
spec 10223 17038 10224
subst 17092 17094 16925 17112 17113
refl 17088
law 17115
subst 17091 17087 16925 17114 17116
spec 10223 17039 10224
subst 17086 17088 16926 17117 17118
refl 17082
law 17120
subst 17085 17081 16926 17119 17121
spec 10223 17040 10224
subst 17080 17082 16927 17122 17123
refl 17076
law 17125
subst 17079 17075 16927 17124 17126
spec 10223 17041 10224
subst 17074 17076 16928 17127 17128
refl 17070
law 17130
subst 17073 17069 16928 17129 17131
spec 10223 17042 10224
subst 17068 17070 16929 17132 17133
refl 17064
law 17135
subst 17067 17063 16929 17134 17136
spec 10223 17043 10224
subst 17062 17064 16930 17137 17138
refl 17058
law 17140
subst 17061 17057 16930 17139 17141
spec 10223 17044 10224
subst 17056 17058 16931 17142 17143
+ 127 15282
+ 127 17145
+ 142 15291
+ 142 17147
= 17148 143
= 17147 1
+ 127 15281
+ 5 17151
+ 142 15290
+ 17 17153
= 17154 25
= 17153 1
+ 127 15280
+ 5 17157
+ 142 15289
+ 17 17159
= 17160 25
= 17159 1
+ 127 15279
+ 5 17163
+ 142 15288
+ 17 17165
= 17166 25
= 17165 1
+ 127 15278
+ 5 17169
+ 142 15287
+ 17 17171
= 17172 25
= 17171 1
+ 127 15277
+ 5 17175
+ 142 15286
+ 17 17177
= 17178 25
= 17177 1
+ 127 12751
+ 5 17181
+ 142 15285
+ 17 17183
= 17184 25
= 17183 1
+ 127 12750
+ 5 17187
+ 142 15284
+ 17 17189
= 17190 25
= 17189 1
+ 5 150
+ 17 148
= 17194 25
refl 17193
law 17196
subst 17195 150 1850 14740 17197
spec 10223 5 10224
subst 17192 17193 17038 17198 17199
refl 17188
law 17201
subst 17191 17187 17038 17200 17202
spec 10223 12750 10224
subst 17186 17188 17039 17203 17204
refl 17182
law 17206
subst 17185 17181 17039 17205 17207
spec 10223 12751 10224
subst 17180 17182 17040 17208 17209
refl 17176
law 17211
subst 17179 17175 17040 17210 17212
spec 10223 15277 10224
subst 17174 17176 17041 17213 17214
refl 17170
law 17216
subst 17173 17169 17041 17215 17217
spec 10223 15278 10224
subst 17168 17170 17042 17218 17219
refl 17164
law 17221
subst 17167 17163 17042 17220 17222
spec 10223 15279 10224
subst 17162 17164 17043 17223 17224
refl 17158
law 17226
subst 17161 17157 17043 17225 17227
spec 10223 15280 10224
subst 17156 17158 17044 17228 17229
refl 17152
law 17231
subst 17155 17151 17044 17230 17232
spec 10223 15281 10224
subst 17150 17152 17045 17233 17234
refl 17146
law 17236
subst 17149 17145 17045 17235 17237
spec 15020 15282 15021
subst 17037 17146 17046 17238 17239
subst 17037 17046 16931 17144 17240
refl 17033
law 17242
subst 17036 17032 16931 17241 17243
spec 15030 15282 15031
subst 16922 17033 16932 17244 17245
subst 16922 16932 16816 17031 17246
refl 16918
law 17248
subst 16921 16917 16816 17247 17249
spec 15040 15282 15041
subst 16807 16918 16817 17250 17251
subst 16807 16817 16701 16916 17252
refl 16803
law 17254
subst 16806 16802 16701 17253 17255
spec 15050 15282 15051
subst 16692 16803 16702 17256 17257
subst 16692 16702 16586 16801 17258
refl 16688
law 17260
subst 16691 16687 16586 17259 17261
spec 15060 15282 15061
subst 16577 16688 16587 17262 17263
subst 16577 16587 16471 16686 17264
refl 16573
law 17266
subst 16576 16572 16471 17265 17267
spec 15070 15282 15071
subst 16462 16573 16472 17268 17269
subst 16462 16472 16356 16571 17270
refl 16458
law 17272
subst 16461 16457 16356 17271 17273
spec 15080 15282 15081
subst 16347 16458 16357 17274 17275
subst 16347 16357 16241 16456 17276
refl 16343
law 17278
subst 16346 16342 16241 17277 17279
spec 15090 15282 15091
subst 16232 16343 16242 17280 17281
subst 16232 16242 16126 16341 17282
refl 16228
law 17284
subst 16231 16227 16126 17283 17285
spec 15100 15282 15101
subst 16117 16228 16127 17286 17287
subst 16117 16127 16011 16226 17288
refl 16113
law 17290
subst 16116 16112 16011 17289 17291
spec 15110 15282 15111
subst 16002 16113 16012 17292 17293
subst 16002 16012 15896 16111 17294
refl 15998
law 17296
subst 16001 15997 15896 17295 17297
spec 15120 15282 15121
subst 15887 15998 15897 17298 17299
subst 15887 15897 15781 15996 17300
refl 15883
law 17302
subst 15886 15882 15781 17301 17303
spec 15130 15282 15131
subst 15772 15883 15782 17304 17305
subst 15772 15782 15666 15881 17306
refl 15768
law 17308
subst 15771 15767 15666 17307 17309
spec 15140 15282 15141
subst 15657 15768 15667 17310 17311
subst 15657 15667 15551 15766 17312
refl 15653
law 17314
subst 15656 15652 15551 17313 17315
spec 15150 15282 15151
subst 15542 15653 15552 17316 17317
subst 15542 15552 15436 15651 17318
refl 15538
law 17320
subst 15541 15537 15436 17319 17321
spec 15160 15282 15161
subst 15427 15538 15437 17322 17323
subst 15427 15437 15321 15536 17324
refl 15423
law 17326
subst 15426 15422 15321 17325 17327
spec 15170 15282 15171
subst 15312 15423 15322 17328 17329
subst 15312 15322 15294 15421 17330
refl 15308
law 17332
subst 15311 15307 15294 17331 17333
spec 15180 15282 15181
subst 15293 15308 15295 17334 17335
subst 15293 15295 13024 15306 17336
+ 13015 1708
+ 14767 1706
= 17339 15178
= 1706 1
* 8784 5
* 8784 17
= 17343 1
* 8783 5
+ 12537 17345
* 8783 17
+ 12764 17347
= 17348 1
+ 5 17345
+ 17 17347
= 17351 25
= 17347 1
* 8782 5
+ 12537 17354
* 8782 17
+ 12764 17356
= 17357 1
+ 5 17354
+ 17 17356
= 17360 25
= 17356 1
* 8781 5
+ 12537 17363
* 8781 17
+ 12764 17365
= 17366 1
+ 5 17363
+ 17 17365
= 17369 25
= 17365 1
* 8780 5
+ 12537 17372
* 8780 17
+ 12764 17374
= 17375 1
+ 5 17372
+ 17 17374
= 17378 25
= 17374 1
* 8779 5
+ 12537 17381
* 8779 17
+ 12764 17383
= 17384 1
+ 5 17381
+ 17 17383
= 17387 25
= 17383 1
+ 12537 12759
+ 12764 12760
= 17391 1
+ 5 12759
+ 17 12760
= 17394 25
refl 17393
law 17396
subst 17395 12759 12751 12800 17397
+ 1 12760
= 17391 17399
refl 17390
law 17401
subst 17400 12537 5 12778 17402
subst 17392 17393 15277 17398 17403
spec 9394 5 9395
subst 17389 17390 15277 17404 17405
refl 17386
law 17407
subst 17388 17381 15277 17406 17408
+ 1 17383
= 17384 17410
refl 17382
law 17412
subst 17411 12537 5 12778 17413
subst 17385 17386 15278 17409 17414
spec 9409 5 9410
subst 17380 17382 15278 17415 17416
refl 17377
law 17418
subst 17379 17372 15278 17417 17419
+ 1 17374
= 17375 17421
refl 17373
law 17423
subst 17422 12537 5 12778 17424
subst 17376 17377 15279 17420 17425
spec 9424 5 9425
subst 17371 17373 15279 17426 17427
refl 17368
law 17429
subst 17370 17363 15279 17428 17430
+ 1 17365
= 17366 17432
refl 17364
law 17434
subst 17433 12537 5 12778 17435
subst 17367 17368 15280 17431 17436
spec 9439 5 9440
subst 17362 17364 15280 17437 17438
refl 17359
law 17440
subst 17361 17354 15280 17439 17441
+ 1 17356
= 17357 17443
refl 17355
law 17445
subst 17444 12537 5 12778 17446
subst 17358 17359 15281 17442 17447
spec 9454 5 9455
subst 17353 17355 15281 17448 17449
refl 17350
law 17451
subst 17352 17345 15281 17450 17452
+ 1 17347
= 17348 17454
refl 17346
law 17456
subst 17455 12537 5 12778 17457
subst 17349 17350 15282 17453 17458
spec 9469 5 9470
subst 17344 17346 15282 17459 17460
= 1706 2696
refl 1708
law 17463
subst 17462 1686 8784 9036 17464
subst 17341 17342 15282 17461 17465
refl 17338
law 17467
subst 17340 1708 15282 17466 17468
+ 1 1706
= 12996 17470
= 12995 1
+ 13006 15291
+ 13094 13006
= 17474 1
+ 17 13044
+ 127 17476
+ 127 13068
+ 142 17478
= 17479 1
+ 17 13238
+ 127 13240
= 17482 128
refl 17481
law 17484
subst 17483 13238 13014 13320 17485
spec 10215 13044 10216
subst 17480 17481 13015 17486 17487
+ 13005 15291
+ 127 17489
+ 13060 13006
+ 142 17491
= 17492 143
= 17491 1
+ 17 13393
+ 17 17495
+ 127 17496
+ 127 13408
+ 127 17498
+ 142 17499
= 17500 1
+ 127 17495
+ 17 17502
+ 142 17498
+ 127 17504
= 17505 128
= 17504 1
+ 17 13549
+ 127 13551
= 17509 128
refl 17508
law 17511
subst 17510 13549 13043 13620 17512
spec 10215 13393 10216
subst 17507 17508 13044 17513 17514
refl 17503
law 17516
subst 17506 17502 13044 17515 17517
spec 10215 17495 10216
subst 17501 17503 17476 17518 17519
+ 13004 15291
+ 127 17521
+ 13059 13006
+ 142 17523
= 17524 143
= 17523 1
+ 17 13681
+ 17 17527
+ 17 17528
+ 127 17529
+ 127 13694
+ 127 17531
+ 127 17532
+ 142 17533
= 17534 1
+ 127 17528
+ 17 17536
+ 142 17532
+ 127 17538
= 17539 128
= 17538 1
+ 127 17527
+ 17 17542
+ 142 17531
+ 127 17544
= 17545 128
= 17544 1
+ 17 13815
+ 127 13817
= 17549 128
refl 17548
law 17551
subst 17550 13815 13392 13875 17552
spec 10215 13681 10216
subst 17547 17548 13393 17553 17554
refl 17543
law 17556
subst 17546 17542 13393 17555 17557
spec 10215 17527 10216
subst 17541 17543 17495 17558 17559
refl 17537
law 17561
subst 17540 17536 17495 17560 17562
spec 10215 17528 10216
subst 17535 17537 17496 17563 17564
+ 13003 15291
+ 127 17566
+ 13058 13006
+ 142 17568
= 17569 143
= 17568 1
+ 17 13930
+ 17 17572
+ 17 17573
+ 17 17574
+ 127 17575
+ 127 13941
+ 127 17577
+ 127 17578
+ 127 17579
+ 142 17580
= 17581 1
+ 127 17574
+ 17 17583
+ 142 17579
+ 127 17585
= 17586 128
= 17585 1
+ 127 17573
+ 17 17589
+ 142 17578
+ 127 17591
= 17592 128
= 17591 1
+ 127 17572
+ 17 17595
+ 142 17577
+ 127 17597
= 17598 128
= 17597 1
+ 17 14042
+ 127 14044
= 17602 128
refl 17601
law 17604
subst 17603 14042 13680 14091 17605
spec 10215 13930 10216
subst 17600 17601 13681 17606 17607
refl 17596
law 17609
subst 17599 17595 13681 17608 17610
spec 10215 17572 10216
subst 17594 17596 17527 17611 17612
refl 17590
law 17614
subst 17593 17589 17527 17613 17615
spec 10215 17573 10216
subst 17588 17590 17528 17616 17617
refl 17584
law 17619
subst 17587 17583 17528 17618 17620
spec 10215 17574 10216
subst 17582 17584 17529 17621 17622
+ 13002 15291
+ 127 17624
+ 13057 13006
+ 142 17626
= 17627 143
= 17626 1
+ 17 14140
+ 17 17630
+ 17 17631
+ 17 17632
+ 17 17633
+ 127 17634
+ 127 14149
+ 127 17636
+ 127 17637
+ 127 17638
+ 127 17639
+ 142 17640
= 17641 1
+ 127 17633
+ 17 17643
+ 142 17639
+ 127 17645
= 17646 128
= 17645 1
+ 127 17632
+ 17 17649
+ 142 17638
+ 127 17651
= 17652 128
= 17651 1
+ 127 17631
+ 17 17655
+ 142 17637
+ 127 17657
= 17658 128
= 17657 1
+ 127 17630
+ 17 17661
+ 142 17636
+ 127 17663
= 17664 128
= 17663 1
+ 17 14230
+ 127 14232
= 17668 128
refl 17667
law 17670
subst 17669 14230 13929 14268 17671
spec 10215 14140 10216
subst 17666 17667 13930 17672 17673
refl 17662
law 17675
subst 17665 17661 13930 17674 17676
spec 10215 17630 10216
subst 17660 17662 17572 17677 17678
refl 17656
law 17680
subst 17659 17655 17572 17679 17681
spec 10215 17631 10216
subst 17654 17656 17573 17682 17683
refl 17650
law 17685
subst 17653 17649 17573 17684 17686
spec 10215 17632 10216
subst 17648 17650 17574 17687 17688
refl 17644
law 17690
subst 17647 17643 17574 17689 17691
spec 10215 17633 10216
subst 17642 17644 17575 17692 17693
+ 13001 15291
+ 127 17695
+ 13056 13006
+ 142 17697
= 17698 143
= 17697 1
+ 17 14311
+ 17 17701
+ 17 17702
+ 17 17703
+ 17 17704
+ 17 17705
+ 127 17706
+ 127 14318
+ 127 17708
+ 127 17709
+ 127 17710
+ 127 17711
+ 127 17712
+ 142 17713
= 17714 1
+ 127 17705
+ 17 17716
+ 142 17712
+ 127 17718
= 17719 128
= 17718 1
+ 127 17704
+ 17 17722
+ 142 17711
+ 127 17724
= 17725 128
= 17724 1
+ 127 17703
+ 17 17728
+ 142 17710
+ 127 17730
= 17731 128
= 17730 1
+ 127 17702
+ 17 17734
+ 142 17709
+ 127 17736
= 17737 128
= 17736 1
+ 127 17701
+ 17 17740
+ 142 17708
+ 127 17742
= 17743 128
= 17742 1
+ 17 14379
+ 127 14381
= 17747 128
refl 17746
law 17749
subst 17748 14379 14139 14406 17750
spec 10215 14311 10216
subst 17745 17746 14140 17751 17752
refl 17741
law 17754
subst 17744 17740 14140 17753 17755
spec 10215 17701 10216
subst 17739 17741 17630 17756 17757
refl 17735
law 17759
subst 17738 17734 17630 17758 17760
spec 10215 17702 10216
subst 17733 17735 17631 17761 17762
refl 17729
law 17764
subst 17732 17728 17631 17763 17765
spec 10215 17703 10216
subst 17727 17729 17632 17766 17767
refl 17723
law 17769
subst 17726 17722 17632 17768 17770
spec 10215 17704 10216
subst 17721 17723 17633 17771 17772
refl 17717
law 17774
subst 17720 17716 17633 17773 17775
spec 10215 17705 10216
subst 17715 17717 17634 17776 17777
+ 13000 15291
+ 127 17779
+ 13055 13006
+ 142 17781
= 17782 143
= 17781 1
+ 17 14443
+ 17 17785
+ 17 17786
+ 17 17787
+ 17 17788
+ 17 17789
+ 17 17790
+ 127 17791
+ 127 14448
+ 127 17793
+ 127 17794
+ 127 17795
+ 127 17796
+ 127 17797
+ 127 17798
+ 142 17799
= 17800 1
+ 127 17790
+ 17 17802
+ 142 17798
+ 127 17804
= 17805 128
= 17804 1
+ 127 17789
+ 17 17808
+ 142 17797
+ 127 17810
= 17811 128
= 17810 1
+ 127 17788
+ 17 17814
+ 142 17796
+ 127 17816
= 17817 128
= 17816 1
+ 127 17787
+ 17 17820
+ 142 17795
+ 127 17822
= 17823 128
= 17822 1
+ 127 17786
+ 17 17826
+ 142 17794
+ 127 17828
= 17829 128
= 17828 1
+ 127 17785
+ 17 17832
+ 142 17793
+ 127 17834
= 17835 128
= 17834 1
+ 17 14489
+ 127 14491
= 17839 128
refl 17838
law 17841
subst 17840 14489 14310 14505 17842
spec 10215 14443 10216
subst 17837 17838 14311 17843 17844
refl 17833
law 17846
subst 17836 17832 14311 17845 17847
spec 10215 17785 10216
subst 17831 17833 17701 17848 17849
refl 17827
law 17851
subst 17830 17826 17701 17850 17852
spec 10215 17786 10216
subst 17825 17827 17702 17853 17854
refl 17821
law 17856
subst 17824 17820 17702 17855 17857
spec 10215 17787 10216
subst 17819 17821 17703 17858 17859
refl 17815
law 17861
subst 17818 17814 17703 17860 17862
spec 10215 17788 10216
subst 17813 17815 17704 17863 17864
refl 17809
law 17866
subst 17812 17808 17704 17865 17867
spec 10215 17789 10216
subst 17807 17809 17705 17868 17869
refl 17803
law 17871
subst 17806 17802 17705 17870 17872
spec 10215 17790 10216
subst 17801 17803 17706 17873 17874
+ 12999 15291
+ 127 17876
+ 13054 13006
+ 142 17878
= 17879 143
= 17878 1
+ 17 1805
+ 17 17882
+ 17 17883
+ 17 17884
+ 17 17885
+ 17 17886
+ 17 17887
+ 17 17888
+ 127 17889
+ 127 11229
+ 127 17891
+ 127 17892
+ 127 17893
+ 127 17894
+ 127 17895
+ 127 17896
+ 127 17897
+ 142 17898
= 17899 1
+ 127 17888
+ 17 17901
+ 142 17897
+ 127 17903
= 17904 128
= 17903 1
+ 127 17887
+ 17 17907
+ 142 17896
+ 127 17909
= 17910 128
= 17909 1
+ 127 17886
+ 17 17913
+ 142 17895
+ 127 17915
= 17916 128
= 17915 1
+ 127 17885
+ 17 17919
+ 142 17894
+ 127 17921
= 17922 128
= 17921 1
+ 127 17884
+ 17 17925
+ 142 17893
+ 127 17927
= 17928 128
= 17927 1
+ 127 17883
+ 17 17931
+ 142 17892
+ 127 17933
= 17934 128
= 17933 1
+ 127 17882
+ 17 17937
+ 142 17891
+ 127 17939
= 17940 128
= 17939 1
+ 17 14554
+ 127 14556
= 17944 128
refl 17943
law 17946
subst 17945 14554 14442 14559 17947
spec 10215 1805 10216
subst 17942 17943 14443 17948 17949
refl 17938
law 17951
subst 17941 17937 14443 17950 17952
spec 10215 17882 10216
subst 17936 17938 17785 17953 17954
refl 17932
law 17956
subst 17935 17931 17785 17955 17957
spec 10215 17883 10216
subst 17930 17932 17786 17958 17959
refl 17926
law 17961
subst 17929 17925 17786 17960 17962
spec 10215 17884 10216
subst 17924 17926 17787 17963 17964
refl 17920
law 17966
subst 17923 17919 17787 17965 17967
spec 10215 17885 10216
subst 17918 17920 17788 17968 17969
refl 17914
law 17971
subst 17917 17913 17788 17970 17972
spec 10215 17886 10216
subst 17912 17914 17789 17973 17974
refl 17908
law 17976
subst 17911 17907 17789 17975 17977
spec 10215 17887 10216
subst 17906 17908 17790 17978 17979
refl 17902
law 17981
subst 17905 17901 17790 17980 17982
spec 10215 17888 10216
subst 17900 17902 17791 17983 17984
+ 127 15291
+ 127 17986
+ 142 13006
+ 142 17988
= 17989 143
= 17988 1
+ 127 15290
+ 17 17992
+ 142 13005
+ 127 17994
= 17995 128
= 17994 1
+ 127 15289
+ 17 17998
+ 142 13004
+ 127 18000
= 18001 128
= 18000 1
+ 127 15288
+ 17 18004
+ 142 13003
+ 127 18006
= 18007 128
= 18006 1
+ 127 15287
+ 17 18010
+ 142 13002
+ 127 18012
= 18013 128
= 18012 1
+ 127 15286
+ 17 18016
+ 142 13001
+ 127 18018
= 18019 128
= 18018 1
+ 127 15285
+ 17 18022
+ 142 13000
+ 127 18024
= 18025 128
= 18024 1
+ 127 15284
+ 17 18028
+ 142 12999
+ 127 18030
= 18031 128
= 18030 1
+ 17 856
+ 127 1014
= 18035 128
refl 18034
law 18037
subst 18036 856 1805 12294 18038
spec 10215 17 10216
subst 18033 18034 17882 18039 18040
refl 18029
law 18042
subst 18032 18028 17882 18041 18043
spec 10215 15284 10216
subst 18027 18029 17883 18044 18045
refl 18023
law 18047
subst 18026 18022 17883 18046 18048
spec 10215 15285 10216
subst 18021 18023 17884 18049 18050
refl 18017
law 18052
subst 18020 18016 17884 18051 18053
spec 10215 15286 10216
subst 18015 18017 17885 18054 18055
refl 18011
law 18057
subst 18014 18010 17885 18056 18058
spec 10215 15287 10216
subst 18009 18011 17886 18059 18060
refl 18005
law 18062
subst 18008 18004 17886 18061 18063
spec 10215 15288 10216
subst 18003 18005 17887 18064 18065
refl 17999
law 18067
subst 18002 17998 17887 18066 18068
spec 10215 15289 10216
subst 17997 17999 17888 18069 18070
refl 17993
law 18072
subst 17996 17992 17888 18071 18073
spec 10215 15290 10216
subst 17991 17993 17889 18074 18075
refl 17987
law 18077
subst 17990 17986 17889 18076 18078
spec 15020 15291 15021
subst 17881 17987 17890 18079 18080
subst 17881 17890 17791 17985 18081
refl 17877
law 18083
subst 17880 17876 17791 18082 18084
spec 15030 15291 15031
subst 17784 17877 17792 18085 18086
subst 17784 17792 17706 17875 18087
refl 17780
law 18089
subst 17783 17779 17706 18088 18090
spec 15040 15291 15041
subst 17700 17780 17707 18091 18092
subst 17700 17707 17634 17778 18093
refl 17696
law 18095
subst 17699 17695 17634 18094 18096
spec 15050 15291 15051
subst 17629 17696 17635 18097 18098
subst 17629 17635 17575 17694 18099
refl 17625
law 18101
subst 17628 17624 17575 18100 18102
spec 15060 15291 15061
subst 17571 17625 17576 18103 18104
subst 17571 17576 17529 17623 18105
refl 17567
law 18107
subst 17570 17566 17529 18106 18108
spec 15070 15291 15071
subst 17526 17567 17530 18109 18110
subst 17526 17530 17496 17565 18111
refl 17522
law 18113
subst 17525 17521 17496 18112 18114
spec 15080 15291 15081
subst 17494 17522 17497 18115 18116
subst 17494 17497 17476 17520 18117
refl 17490
law 18119
subst 17493 17489 17476 18118 18120
spec 15090 15291 15091
subst 17475 17490 17477 18121 18122
subst 17475 17477 13015 17488 18123
+ 13006 1706
+ 13094 1705
= 18126 15088
= 1705 1
* 8784 127
= 18129 1
* 8783 127
+ 14592 18131
= 18132 1
+ 127 18131
= 18134 128
= 18131 1
* 8782 127
+ 14592 18137
= 18138 1
+ 127 18137
= 18140 128
= 18137 1
* 8781 127
+ 14592 18143
= 18144 1
+ 127 18143
= 18146 128
= 18143 1
* 8780 127
+ 14592 18149
= 18150 1
+ 127 18149
= 18152 128
= 18149 1
* 8779 127
+ 14592 18155
= 18156 1
+ 127 18155
= 18158 128
= 18155 1
* 8778 127
+ 14592 18161
= 18162 1
+ 127 18161
= 18164 128
= 18161 1
* 2018 127
+ 14592 18167
= 18168 1
+ 127 18167
= 18170 128
= 18167 1
+ 14592 14592
= 18173 1
+ 127 14592
= 18175 128
refl 12776
law 18177
subst 18176 12764 17 14606 18178
+ 1 14592
= 18173 18180
refl 12773
law 18182
subst 18181 12764 17 14606 18183
subst 18174 12776 15284 18179 18184
spec 9359 17 9365
subst 18172 12773 15284 18185 18186
refl 12769
law 18188
subst 18171 12765 15284 18187 18189
+ 1 18167
= 18168 18191
refl 12766
law 18193
subst 18192 12764 17 14606 18194
subst 18169 12769 15285 18190 18195
spec 9379 17 9380
subst 18166 12766 15285 18196 18197
refl 17394
law 18199
subst 18165 12760 15285 18198 18200
+ 1 18161
= 18162 18202
refl 17391
law 18204
subst 18203 12764 17 14606 18205
subst 18163 17394 15286 18201 18206
spec 9394 17 9395
subst 18160 17391 15286 18207 18208
refl 17387
law 18210
subst 18159 17383 15286 18209 18211
+ 1 18155
= 18156 18213
refl 17384
law 18215
subst 18214 12764 17 14606 18216
subst 18157 17387 15287 18212 18217
spec 9409 17 9410
subst 18154 17384 15287 18218 18219
refl 17378
law 18221
subst 18153 17374 15287 18220 18222
+ 1 18149
= 18150 18224
refl 17375
law 18226
subst 18225 12764 17 14606 18227
subst 18151 17378 15288 18223 18228
spec 9424 17 9425
subst 18148 17375 15288 18229 18230
refl 17369
law 18232
subst 18147 17365 15288 18231 18233
+ 1 18143
= 18144 18235
refl 17366
law 18237
subst 18236 12764 17 14606 18238
subst 18145 17369 15289 18234 18239
spec 9439 17 9440
subst 18142 17366 15289 18240 18241
refl 17360
law 18243
subst 18141 17356 15289 18242 18244
+ 1 18137
= 18138 18246
refl 17357
law 18248
subst 18247 12764 17 14606 18249
subst 18139 17360 15290 18245 18250
spec 9454 17 9455
subst 18136 17357 15290 18251 18252
refl 17351
law 18254
subst 18135 17347 15290 18253 18255
+ 1 18131
= 18132 18257
refl 17348
law 18259
subst 18258 12764 17 14606 18260
subst 18133 17351 15291 18256 18261
spec 9469 17 9470
subst 18130 17348 15291 18262 18263
= 1705 2755
refl 1706
law 18266
subst 18265 1686 8784 9036 18267
subst 18128 17343 15291 18264 18268
refl 18125
law 18270
subst 18127 1706 15291 18269 18271
+ 1 1705
= 12995 18273
= 12994 1
* 8784 142
= 18276 1
* 8783 142
+ 14594 18278
= 18279 1
+ 142 18278
= 18281 143
= 18278 1
* 8782 142
+ 14594 18284
= 18285 1
+ 142 18284
= 18287 143
= 18284 1
* 8781 142
+ 14594 18290
= 18291 1
+ 142 18290
= 18293 143
= 18290 1
* 8780 142
+ 14594 18296
= 18297 1
+ 142 18296
= 18299 143
= 18296 1
* 8779 142
+ 14594 18302
= 18303 1
+ 142 18302
= 18305 143
= 18302 1
* 8778 142
+ 14594 18308
= 18309 1
+ 142 18308
= 18311 143
= 18308 1
* 2018 142
+ 14594 18314
= 18315 1
+ 142 18314
= 18317 143
= 18314 1
+ 14594 14594
= 18320 1
+ 142 14594
= 18322 143
refl 18175
law 18324
subst 18323 14592 127 14600 18325
= 18320 14604
refl 18173
law 18328
subst 18327 14592 127 14600 18329
subst 18321 18175 12999 18326 18330
spec 9359 127 9365
subst 18319 18173 12999 18331 18332
refl 18170
law 18334
subst 18318 18167 12999 18333 18335
+ 1 18314
= 18315 18337
refl 18168
law 18339
subst 18338 14592 127 14600 18340
subst 18316 18170 13000 18336 18341
spec 9379 127 9380
subst 18313 18168 13000 18342 18343
refl 18164
law 18345
subst 18312 18161 13000 18344 18346
+ 1 18308
= 18309 18348
refl 18162
law 18350
subst 18349 14592 127 14600 18351
subst 18310 18164 13001 18347 18352
spec 9394 127 9395
subst 18307 18162 13001 18353 18354
refl 18158
law 18356
subst 18306 18155 13001 18355 18357
+ 1 18302
= 18303 18359
refl 18156
law 18361
subst 18360 14592 127 14600 18362
subst 18304 18158 13002 18358 18363
spec 9409 127 9410
subst 18301 18156 13002 18364 18365
refl 18152
law 18367
subst 18300 18149 13002 18366 18368
+ 1 18296
= 18297 18370
refl 18150
law 18372
subst 18371 14592 127 14600 18373
subst 18298 18152 13003 18369 18374
spec 9424 127 9425
subst 18295 18150 13003 18375 18376
refl 18146
law 18378
subst 18294 18143 13003 18377 18379
+ 1 18290
= 18291 18381
refl 18144
law 18383
subst 18382 14592 127 14600 18384
subst 18292 18146 13004 18380 18385
spec 9439 127 9440
subst 18289 18144 13004 18386 18387
refl 18140
law 18389
subst 18288 18137 13004 18388 18390
+ 1 18284
= 18285 18392
refl 18138
law 18394
subst 18393 14592 127 14600 18395
subst 18286 18140 13005 18391 18396
spec 9454 127 9455
subst 18283 18138 13005 18397 18398
refl 18134
law 18400
subst 18282 18131 13005 18399 18401
+ 1 18278
= 18279 18403
refl 18132
law 18405
subst 18404 14592 127 14600 18406
subst 18280 18134 13006 18402 18407
spec 9469 127 9470
subst 18277 18132 13006 18408 18409
= 12994 5304
refl 1705
law 18412
subst 18411 1686 8784 9036 18413
subst 18275 18129 13006 18410 18414
refl 1707
law 18416
subst 18274 1705 13006 18415 18417
subst 17472 18125 17473 18272 18418
subst 17472 17473 13015 18124 18419
refl 1709
law 18421
subst 17471 1707 13015 18420 18422
subst 15276 17338 15283 17469 18423
subst 15276 15283 13024 17337 18424
refl 1710
law 18426
subst 15275 1709 13024 18425 18427
subst 12998 14766 13025 15274 18428
subst 12998 13025 1713 14765 18429
gen 18430
gen 18431
gen 18432
gen 18433
mp 1718 12993 18434
intro 18435
= 12872 1
+ 5689 6254
+ 5689 18438
+ 5689 18439
+ 5689 18440
+ 5689 18441
+ 5689 18442
+ 5689 18443
= 1 12897
= 12897 1
* 8784 5689
* 8784 5717
= 18448 1
* 51 5689
* 8783 5689
+ 18450 18451
* 51 5717
* 8783 5717
+ 18453 18454
= 18455 1
+ 5689 18451
+ 5717 18454
= 18458 5738
= 18454 1
* 8782 5689
+ 18450 18461
* 8782 5717
+ 18453 18463
= 18464 1
+ 5689 18461
+ 5717 18463
= 18467 5738
= 18463 1
* 8781 5689
+ 18450 18470
* 8781 5717
+ 18453 18472
= 18473 1
+ 5689 18470
+ 5717 18472
= 18476 5738
= 18472 1
* 8780 5689
+ 18450 18479
* 8780 5717
+ 18453 18481
= 18482 1
+ 5689 18479
+ 5717 18481
= 18485 5738
= 18481 1
* 8779 5689
+ 18450 18488
* 8779 5717
+ 18453 18490
= 18491 1
+ 5689 18488
+ 5717 18490
= 18494 5738
= 18490 1
* 8778 5689
+ 18450 18497
* 8778 5717
+ 18453 18499
= 18500 1
+ 5689 18497
+ 5717 18499
= 18503 5738
= 18499 1
* 2018 5689
+ 18450 18506
* 2018 5717
+ 18453 18508
= 18509 1
+ 5689 18506
+ 5717 18508
= 18512 5738
= 18508 1
+ 18450 18450
+ 18453 18453
= 18516 1
+ 5689 18450
+ 5717 18453
= 18519 5738
spec 56 5689 2084
refl 18518
law 18522
subst 18520 18450 5689 18521 18523
+ 1 18453
= 18516 18525
refl 18515
law 18527
subst 18526 18450 5689 18521 18528
subst 18517 18518 6254 18524 18529
spec 9359 5689 9365
subst 18514 18515 6254 18530 18531
refl 18511
law 18533
subst 18513 18506 6254 18532 18534
+ 1 18508
= 18509 18536
refl 18507
law 18538
subst 18537 18450 5689 18521 18539
subst 18510 18511 18438 18535 18540
spec 9379 5689 9380
subst 18505 18507 18438 18541 18542
refl 18502
law 18544
subst 18504 18497 18438 18543 18545
+ 1 18499
= 18500 18547
refl 18498
law 18549
subst 18548 18450 5689 18521 18550
subst 18501 18502 18439 18546 18551
spec 9394 5689 9395
subst 18496 18498 18439 18552 18553
refl 18493
law 18555
subst 18495 18488 18439 18554 18556
+ 1 18490
= 18491 18558
refl 18489
law 18560
subst 18559 18450 5689 18521 18561
subst 18492 18493 18440 18557 18562
spec 9409 5689 9410
subst 18487 18489 18440 18563 18564
refl 18484
law 18566
subst 18486 18479 18440 18565 18567
+ 1 18481
= 18482 18569
refl 18480
law 18571
subst 18570 18450 5689 18521 18572
subst 18483 18484 18441 18568 18573
spec 9424 5689 9425
subst 18478 18480 18441 18574 18575
refl 18475
law 18577
subst 18477 18470 18441 18576 18578
+ 1 18472
= 18473 18580
refl 18471
law 18582
subst 18581 18450 5689 18521 18583
subst 18474 18475 18442 18579 18584
spec 9439 5689 9440
subst 18469 18471 18442 18585 18586
refl 18466
law 18588
subst 18468 18461 18442 18587 18589
+ 1 18463
= 18464 18591
refl 18462
law 18593
subst 18592 18450 5689 18521 18594
subst 18465 18466 18443 18590 18595
spec 9454 5689 9455
subst 18460 18462 18443 18596 18597
refl 18457
law 18599
subst 18459 18451 18443 18598 18600
+ 1 18454
= 18455 18602
refl 18452
law 18604
subst 18603 18450 5689 18521 18605
subst 18456 18457 18444 18601 18606
spec 9469 5689 9470
subst 18449 18452 18444 18607 18608
* 8784 1671
* 8784 12896
= 18611 9467
= 12896 1
* 59 1
* 69 5
= 18615 64
refl 18614
law 18617
subst 18616 59 64 4944 18618
= 1 18615
spec 84 1 4976
subst 18620 18614 1671 18621 18618
subst 18613 18614 6309 18619 18622
subst 18613 6309 6318 6324 18623
subst 18613 6318 5689 6323 18624
refl 18610
law 18626
subst 18612 1671 5689 18625 18627
* 1 12896
= 12897 18629
refl 1701
law 18631
subst 18630 1686 8784 9036 18632
subst 18446 18610 18447 18628 18633
subst 18446 18447 18444 18609 18634
subst 18445 1701 18444 18635 18632
* 8778 18438
+ 5717 6256
* 8778 18638
= 18639 1
+ 18438 18441
+ 5717 18638
+ 5717 18642
+ 5717 18643
+ 18638 18644
= 18645 1
+ 6254 18441
+ 5689 18647
+ 6256 18644
+ 5717 18649
= 18650 5738
spec 6856 18441 6857
refl 18648
law 18653
subst 18651 18647 18443 18652 18654
+ 18638 1
+ 5717 6854
= 18656 18657
spec 6297 6254 6298
spec 18658 18441 18659
subst 18646 18648 18444 18655 18660
* 51 18438
* 2018 18438
+ 18662 18663
* 51 18638
* 2018 18638
+ 18665 18666
= 18667 1
+ 18438 18663
+ 18638 18666
= 18670 18656
= 18666 1
+ 18438 18438
+ 18638 18638
= 18674 1
+ 6254 18438
+ 5689 18676
+ 6256 18638
+ 5717 18678
= 18679 5738
spec 6856 18438 6857
refl 18677
law 18682
subst 18680 18676 18440 18681 18683
spec 18658 18438 18659
subst 18675 18677 18441 18684 18685
+ 18662 18662
+ 18665 18665
= 18688 1
+ 18438 18662
+ 18638 18665
= 18691 18656
= 18665 1
* 51 6254
+ 18450 18694
* 51 6256
+ 18453 18696
= 18697 1
+ 5689 18694
+ 5717 18696
= 18700 5738
= 18696 1
* 51 5738
+ 18453 55
= 18703 18704
spec 12540 5689 12541
spec 18705 5689 18706
subst 18702 18515 6254 18530 18707
refl 18699
law 18709
subst 18701 18694 6254 18708 18710
+ 1 18696
= 18697 18712
refl 18695
law 18714
subst 18713 18450 5689 18521 18715
subst 18698 18699 18438 18711 18716
spec 18705 6254 18706
subst 18693 18695 18438 18717 18718
refl 18690
law 18720
subst 18692 18662 18438 18719 18721
+ 1 18665
= 18688 18723
refl 18687
law 18725
subst 18724 18662 18438 18719 18726
subst 18689 18690 18673 18722 18727
spec 9359 18438 9365
subst 18672 18687 18673 18728 18729
subst 18672 18673 18441 18686 18730
refl 18669
law 18732
subst 18671 18663 18441 18731 18733
+ 1 18666
= 18667 18735
refl 18664
law 18737
subst 18736 18662 18438 18719 18738
subst 18668 18669 18641 18734 18739
spec 9379 18438 9380
subst 18640 18664 18641 18740 18741
subst 18640 18641 18444 18661 18742
* 8778 1699
* 8778 12871
= 18745 9377
= 12871 1
* 12751 863
* 15285 843
= 18749 1
* 12750 863
+ 1671 18751
* 15284 843
+ 12896 18753
= 18754 1
+ 5689 18751
+ 5717 18753
= 18757 5738
= 18753 1
+ 1671 1671
+ 12896 12896
= 18761 1
+ 5689 1671
+ 5717 12896
= 18764 5738
refl 18763
law 18766
subst 18765 1671 5689 18625 18767
+ 1 12896
= 18761 18769
refl 18760
law 18771
subst 18770 1671 5689 18625 18772
subst 18762 18763 6254 18768 18773
* 15284 1
+ 70 70
= 18775 18776
* 150 1
+ 321 59
= 18778 18779
all 18780
spec 80 5 2084
spec 18781 5 18782
spec 18777 863 18783
subst 18759 18760 6254 18774 18784
refl 18756
law 18786
subst 18758 18751 6254 18785 18787
+ 1 18753
= 18754 18789
refl 18752
law 18791
subst 18790 1671 5689 18625 18792
subst 18755 18756 18438 18788 18793
* 15285 1
+ 70 18775
= 18795 18796
spec 18781 12750 18782
spec 18797 863 18798
subst 18750 18752 18438 18794 18799
= 12871 4303
refl 1699
law 18802
subst 18801 1691 12751 12805 18803
subst 18747 18748 18438 18800 18804
refl 18744
law 18806
subst 18746 1699 18438 18805 18807
* 1 12871
= 12872 18809
subst 18810 1081 8778 9006 12946
subst 18437 18744 18637 18808 18811
subst 18437 18637 18444 18743 18812
subst 18437 18444 1701 18636 18813
gen 18814
gen 18815
mp 1704 18436 18816
intro 18817
= 12869 1
+ 4303 4323
+ 4303 18820
+ 4303 18821
+ 4303 18822
+ 4303 18823
+ 4303 18824
+ 4303 18825
+ 4303 18826
+ 4303 18827
+ 4303 18828
+ 4303 18829
+ 4303 18830
+ 4303 18831
+ 4303 18832
+ 4303 18833
+ 4303 18834
+ 4303 18835
+ 4303 18836
+ 4303 18837
+ 4303 18838
+ 4303 18839
+ 4303 18840
+ 4303 18841
+ 4303 18842
= 1 12889
= 12889 1
* 8784 4323
* 8784 4336
= 18847 1
+ 4323 18840
+ 4334 4336
+ 4334 18850
+ 4334 18851
+ 4334 18852
+ 4334 18853
+ 4334 18854
+ 4334 18855
+ 4334 18856
+ 4334 18857
+ 4334 18858
+ 4334 18859
+ 4334 18860
+ 4334 18861
+ 4334 18862
+ 4334 18863
+ 4334 18864
+ 4334 18865
+ 4334 18866
+ 4334 18867
+ 4334 18868
+ 4334 18869
+ 4336 18870
= 18871 1
+ 4322 18840
+ 4303 18873
+ 4335 18870
+ 4334 18875
= 18876 4362
spec 5633 18840 5639
refl 18874
law 18879
subst 18877 18873 18842 18878 18880
spec 7171 18840 7172
subst 18872 18874 18843 18881 18882
* 51 4323
* 8783 4323
+ 18884 18885
* 51 4336
* 8783 4336
+ 18887 18888
= 18889 1
+ 4323 18885
+ 4336 18888
= 18892 7169
= 18888 1
+ 4323 18837
+ 4336 18867
= 18896 1
+ 4322 18837
+ 4303 18898
+ 4335 18867
+ 4334 18900
= 18901 4362
spec 5633 18837 5639
refl 18899
law 18904
subst 18902 18898 18839 18903 18905
spec 7171 18837 7172
subst 18897 18899 18840 18906 18907
* 8782 4323
+ 18884 18909
* 8782 4336
+ 18887 18911
= 18912 1
+ 4323 18909
+ 4336 18911
= 18915 7169
= 18911 1
+ 4323 18834
+ 4336 18864
= 18919 1
+ 4322 18834
+ 4303 18921
+ 4335 18864
+ 4334 18923
= 18924 4362
spec 5633 18834 5639
refl 18922
law 18927
subst 18925 18921 18836 18926 18928
spec 7171 18834 7172
subst 18920 18922 18837 18929 18930
* 8781 4323
+ 18884 18932
* 8781 4336
+ 18887 18934
= 18935 1
+ 4323 18932
+ 4336 18934
= 18938 7169
= 18934 1
+ 4323 18831
+ 4336 18861
= 18942 1
+ 4322 18831
+ 4303 18944
+ 4335 18861
+ 4334 18946
= 18947 4362
spec 5633 18831 5639
refl 18945
law 18950
subst 18948 18944 18833 18949 18951
spec 7171 18831 7172
subst 18943 18945 18834 18952 18953
* 8780 4323
+ 18884 18955
* 8780 4336
+ 18887 18957
= 18958 1
+ 4323 18955
+ 4336 18957
= 18961 7169
= 18957 1
+ 4323 18828
+ 4336 18858
= 18965 1
+ 4322 18828
+ 4303 18967
+ 4335 18858
+ 4334 18969
= 18970 4362
spec 5633 18828 5639
refl 18968
law 18973
subst 18971 18967 18830 18972 18974
spec 7171 18828 7172
subst 18966 18968 18831 18975 18976
* 8779 4323
+ 18884 18978
* 8779 4336
+ 18887 18980
= 18981 1
+ 4323 18978
+ 4336 18980
= 18984 7169
= 18980 1
+ 4323 18825
+ 4336 18855
= 18988 1
+ 4322 18825
+ 4303 18990
+ 4335 18855
+ 4334 18992
= 18993 4362
spec 5633 18825 5639
refl 18991
law 18996
subst 18994 18990 18827 18995 18997
spec 7171 18825 7172
subst 18989 18991 18828 18998 18999
* 8778 4323
+ 18884 19001
* 8778 4336
+ 18887 19003
= 19004 1
+ 4323 19001
+ 4336 19003
= 19007 7169
= 19003 1
+ 4323 18822
+ 4336 18852
= 19011 1
+ 4322 18822
+ 4303 19013
+ 4335 18852
+ 4334 19015
= 19016 4362
spec 5633 18822 5639
refl 19014
law 19019
subst 19017 19013 18824 19018 19020
spec 7171 18822 7172
subst 19012 19014 18825 19021 19022
* 2018 4323
+ 18884 19024
* 2018 4336
+ 18887 19026
= 19027 1
+ 4323 19024
+ 4336 19026
= 19030 7169
= 19026 1
+ 4323 4323
+ 4336 4336
= 19034 1
+ 4322 4323
+ 4303 19036
+ 4335 4336
+ 4334 19038
= 19039 4362
spec 5633 4323 5639
refl 19037
law 19042
subst 19040 19036 18821 19041 19043
spec 7171 4323 7172
subst 19035 19037 18822 19044 19045
+ 18884 18884
+ 18887 18887
= 19048 1
+ 4323 18884
+ 4336 18887
= 19051 7169
= 18887 1
* 51 4303
* 51 4322
+ 19054 19055
* 51 4334
* 51 4335
+ 19057 19058
= 19059 1
+ 4303 19055
+ 4334 19058
= 19062 4362
= 19058 1
+ 19054 19054
+ 19057 19057
= 19066 1
+ 4303 19054
+ 4334 19057
= 19069 4362
spec 56 4303 2084
refl 19068
law 19072
subst 19070 19054 4303 19071 19073
+ 1 19057
= 19066 19075
refl 19065
law 19077
subst 19076 19054 4303 19071 19078
subst 19067 19068 4322 19074 19079
* 51 4362
+ 19057 55
= 19081 19082
spec 12540 4303 12541
spec 19083 4303 19084
subst 19064 19065 4322 19080 19085
refl 19061
law 19087
subst 19063 19055 4322 19086 19088
+ 1 19058
= 19059 19090
refl 19056
law 19092
subst 19091 19054 4303 19071 19093
subst 19060 19061 4323 19089 19094
spec 19083 4322 19084
subst 19053 19056 4323 19095 19096
refl 19050
law 19098
subst 19052 18884 4323 19097 19099
+ 1 18887
= 19048 19101
refl 19047
law 19103
subst 19102 18884 4323 19097 19104
subst 19049 19050 19033 19100 19105
spec 9359 4323 9365
subst 19032 19047 19033 19106 19107
subst 19032 19033 18822 19046 19108
refl 19029
law 19110
subst 19031 19024 18822 19109 19111
+ 1 19026
= 19027 19113
refl 19025
law 19115
subst 19114 18884 4323 19097 19116
subst 19028 19029 19010 19112 19117
spec 9379 4323 9380
subst 19009 19025 19010 19118 19119
subst 19009 19010 18825 19023 19120
refl 19006
law 19122
subst 19008 19001 18825 19121 19123
+ 1 19003
= 19004 19125
refl 19002
law 19127
subst 19126 18884 4323 19097 19128
subst 19005 19006 18987 19124 19129
spec 9394 4323 9395
subst 18986 19002 18987 19130 19131
subst 18986 18987 18828 19000 19132
refl 18983
law 19134
subst 18985 18978 18828 19133 19135
+ 1 18980
= 18981 19137
refl 18979
law 19139
subst 19138 18884 4323 19097 19140
subst 18982 18983 18964 19136 19141
spec 9409 4323 9410
subst 18963 18979 18964 19142 19143
subst 18963 18964 18831 18977 19144
refl 18960
law 19146
subst 18962 18955 18831 19145 19147
+ 1 18957
= 18958 19149
refl 18956
law 19151
subst 19150 18884 4323 19097 19152
subst 18959 18960 18941 19148 19153
spec 9424 4323 9425
subst 18940 18956 18941 19154 19155
subst 18940 18941 18834 18954 19156
refl 18937
law 19158
subst 18939 18932 18834 19157 19159
+ 1 18934
= 18935 19161
refl 18933
law 19163
subst 19162 18884 4323 19097 19164
subst 18936 18937 18918 19160 19165
spec 9439 4323 9440
subst 18917 18933 18918 19166 19167
subst 18917 18918 18837 18931 19168
refl 18914
law 19170
subst 18916 18909 18837 19169 19171
+ 1 18911
= 18912 19173
refl 18910
law 19175
subst 19174 18884 4323 19097 19176
subst 18913 18914 18895 19172 19177
spec 9454 4323 9455
subst 18894 18910 18895 19178 19179
subst 18894 18895 18840 18908 19180
refl 18891
law 19182
subst 18893 18885 18840 19181 19183
+ 1 18888
= 18889 19185
refl 18886
law 19187
subst 19186 18884 4323 19097 19188
subst 18890 18891 18849 19184 19189
spec 9469 4323 9470
subst 18848 18886 18849 19190 19191
subst 18848 18849 18843 18883 19192
* 8784 1669
* 8784 12888
= 19195 9467
= 12888 1
* 8778 4303
* 8778 4334
= 19199 1
* 2018 4303
+ 19054 19201
* 2018 4334
+ 19057 19203
= 19204 1
+ 4303 19201
+ 4334 19203
= 19207 4362
= 19203 1
spec 9359 4303 9365
subst 19209 19065 4322 19080 19210
refl 19206
law 19212
subst 19208 19201 4322 19211 19213
+ 1 19203
= 19204 19215
refl 19202
law 19217
subst 19216 19054 4303 19071 19218
subst 19205 19206 4323 19214 19219
spec 9379 4303 9380
subst 19200 19202 4323 19220 19221
* 8778 1668
* 8778 4959
= 19224 9377
refl 19223
law 19226
subst 19225 1668 4303 4988 19227
* 1 4959
= 12888 19229
refl 1669
law 19231
subst 19230 1081 8778 9006 19232
subst 19197 19223 19198 19228 19233
subst 19197 19198 4323 19222 19234
refl 19194
law 19236
subst 19196 1669 4323 19235 19237
* 1 12888
= 12889 19239
refl 1695
law 19241
subst 19240 1686 8784 9036 19242
subst 18845 19194 18846 19238 19243
subst 18845 18846 18843 19193 19244
subst 18844 1695 18843 19245 19242
* 8778 18825
* 8778 18855
= 19248 1
+ 18825 18834
+ 18855 18864
= 19251 1
+ 18824 18834
+ 4303 19253
+ 18854 18864
+ 4334 19255
= 19256 4362
= 19255 1
+ 18823 18834
+ 4303 19259
+ 18853 18864
+ 4334 19261
= 19262 4362
= 19261 1
+ 18822 18834
+ 4303 19265
+ 18852 18864
+ 4334 19267
= 19268 4362
= 19267 1
+ 18821 18834
+ 4303 19271
+ 18851 18864
+ 4334 19273
= 19274 4362
= 19273 1
+ 18820 18834
+ 4303 19277
+ 18850 18864
+ 4334 19279
= 19280 4362
= 19279 1
+ 4303 18918
+ 4334 18919
= 19284 4362
refl 19283
law 19286
subst 19285 18918 18837 18931 19287
+ 18850 1
+ 4334 7169
= 19289 19290
spec 5637 4323 5638
spec 19291 18834 19292
subst 19282 19283 18838 19288 19293
refl 19278
law 19295
subst 19281 19277 18838 19294 19296
+ 18851 1
+ 4334 19289
= 19298 19299
spec 5637 18820 5638
spec 19300 18834 19301
subst 19276 19278 18839 19297 19302
refl 19272
law 19304
subst 19275 19271 18839 19303 19305
+ 18852 1
+ 4334 19298
= 19307 19308
spec 5637 18821 5638
spec 19309 18834 19310
subst 19270 19272 18840 19306 19311
refl 19266
law 19313
subst 19269 19265 18840 19312 19314
+ 18853 1
+ 4334 19307
= 19316 19317
spec 5637 18822 5638
spec 19318 18834 19319
subst 19264 19266 18841 19315 19320
refl 19260
law 19322
subst 19263 19259 18841 19321 19323
+ 18854 1
+ 4334 19316
= 19325 19326
spec 5637 18823 5638
spec 19327 18834 19328
subst 19258 19260 18842 19324 19329
refl 19254
law 19331
subst 19257 19253 18842 19330 19332
+ 18855 1
+ 4334 19325
= 19334 19335
spec 5637 18824 5638
spec 19336 18834 19337
subst 19252 19254 18843 19333 19338
* 51 18825
* 2018 18825
+ 19340 19341
* 51 18855
* 2018 18855
+ 19343 19344
= 19345 1
+ 18825 19341
+ 18855 19344
= 19348 19334
= 19344 1
+ 18825 18825
+ 18855 18855
= 19352 1
+ 18824 18825
+ 4303 19354
+ 18854 18855
+ 4334 19356
= 19357 4362
= 19356 1
+ 18823 18825
+ 4303 19360
+ 18853 18855
+ 4334 19362
= 19363 4362
= 19362 1
+ 18822 18825
+ 4303 19366
+ 18852 18855
+ 4334 19368
= 19369 4362
= 19368 1
+ 18821 18825
+ 4303 19372
+ 18851 18855
+ 4334 19374
= 19375 4362
= 19374 1
+ 18820 18825
+ 4303 19378
+ 18850 18855
+ 4334 19380
= 19381 4362
= 19380 1
+ 4303 18987
+ 4334 18988
= 19385 4362
refl 19384
law 19387
subst 19386 18987 18828 19000 19388
spec 19291 18825 19292
subst 19383 19384 18829 19389 19390
refl 19379
law 19392
subst 19382 19378 18829 19391 19393
spec 19300 18825 19301
subst 19377 19379 18830 19394 19395
refl 19373
law 19397
subst 19376 19372 18830 19396 19398
spec 19309 18825 19310
subst 19371 19373 18831 19399 19400
refl 19367
law 19402
subst 19370 19366 18831 19401 19403
spec 19318 18825 19319
subst 19365 19367 18832 19404 19405
refl 19361
law 19407
subst 19364 19360 18832 19406 19408
spec 19327 18825 19328
subst 19359 19361 18833 19409 19410
refl 19355
law 19412
subst 19358 19354 18833 19411 19413
spec 19336 18825 19337
subst 19353 19355 18834 19414 19415
+ 19340 19340
+ 19343 19343
= 19418 1
+ 18825 19340
+ 18855 19343
= 19421 19334
= 19343 1
* 51 18824
+ 19054 19424
* 51 18854
+ 19057 19426
= 19427 1
+ 4303 19424
+ 4334 19426
= 19430 4362
= 19426 1
* 51 18823
+ 19054 19433
* 51 18853
+ 19057 19435
= 19436 1
+ 4303 19433
+ 4334 19435
= 19439 4362
= 19435 1
* 51 18822
+ 19054 19442
* 51 18852
+ 19057 19444
= 19445 1
+ 4303 19442
+ 4334 19444
= 19448 4362
= 19444 1
* 51 18821
+ 19054 19451
* 51 18851
+ 19057 19453
= 19454 1
+ 4303 19451
+ 4334 19453
= 19457 4362
= 19453 1
* 51 18820
+ 19054 19460
* 51 18850
+ 19057 19462
= 19463 1
+ 4303 19460
+ 4334 19462
= 19466 4362
= 19462 1
+ 19054 18884
+ 19057 18887
= 19470 1
+ 4303 18884
+ 4334 18887
= 19473 4362
refl 19472
law 19475
subst 19474 18884 4323 19097 19476
= 19470 19101
refl 19469
law 19479
subst 19478 19054 4303 19071 19480
subst 19471 19472 18820 19477 19481
spec 19083 4323 19084
subst 19468 19469 18820 19482 19483
refl 19465
law 19485
subst 19467 19460 18820 19484 19486
+ 1 19462
= 19463 19488
refl 19461
law 19490
subst 19489 19054 4303 19071 19491
subst 19464 19465 18821 19487 19492
spec 19083 18820 19084
subst 19459 19461 18821 19493 19494
refl 19456
law 19496
subst 19458 19451 18821 19495 19497
+ 1 19453
= 19454 19499
refl 19452
law 19501
subst 19500 19054 4303 19071 19502
subst 19455 19456 18822 19498 19503
spec 19083 18821 19084
subst 19450 19452 18822 19504 19505
refl 19447
law 19507
subst 19449 19442 18822 19506 19508
+ 1 19444
= 19445 19510
refl 19443
law 19512
subst 19511 19054 4303 19071 19513
subst 19446 19447 18823 19509 19514
spec 19083 18822 19084
subst 19441 19443 18823 19515 19516
refl 19438
law 19518
subst 19440 19433 18823 19517 19519
+ 1 19435
= 19436 19521
refl 19434
law 19523
subst 19522 19054 4303 19071 19524
subst 19437 19438 18824 19520 19525
spec 19083 18823 19084
subst 19432 19434 18824 19526 19527
refl 19429
law 19529
subst 19431 19424 18824 19528 19530
+ 1 19426
= 19427 19532
refl 19425
law 19534
subst 19533 19054 4303 19071 19535
subst 19428 19429 18825 19531 19536
spec 19083 18824 19084
subst 19423 19425 18825 19537 19538
refl 19420
law 19540
subst 19422 19340 18825 19539 19541
+ 1 19343
= 19418 19543
refl 19417
law 19545
subst 19544 19340 18825 19539 19546
subst 19419 19420 19351 19542 19547
spec 9359 18825 9365
subst 19350 19417 19351 19548 19549
subst 19350 19351 18834 19416 19550
refl 19347
law 19552
subst 19349 19341 18834 19551 19553
+ 1 19344
= 19345 19555
refl 19342
law 19557
subst 19556 19340 18825 19539 19558
subst 19346 19347 19250 19554 19559
spec 9379 18825 9380
subst 19249 19342 19250 19560 19561
subst 19249 19250 18843 19339 19562
* 8778 1693
* 8778 12868
= 19565 9377
= 12868 1
+ 843 843
+ 843 19568
+ 843 19569
+ 843 19570
+ 843 19571
+ 843 19572
+ 843 19573
+ 843 19574
* 19575 1
+ 1028 1028
+ 1028 19577
+ 1028 19578
+ 1028 19579
+ 1028 19580
+ 1028 19581
+ 1028 19582
+ 1028 19583
* 19584 5
= 19585 1
* 19574 1
+ 1668 19587
* 19583 5
+ 4959 19589
= 19590 1
+ 4303 19587
+ 4334 19589
= 19593 4362
= 19589 1
* 19573 1
+ 1668 19596
* 19582 5
+ 4959 19598
= 19599 1
+ 4303 19596
+ 4334 19598
= 19602 4362
= 19598 1
* 19572 1
+ 1668 19605
* 19581 5
+ 4959 19607
= 19608 1
+ 4303 19605
+ 4334 19607
= 19611 4362
= 19607 1
* 19571 1
+ 1668 19614
* 19580 5
+ 4959 19616
= 19617 1
+ 4303 19614
+ 4334 19616
= 19620 4362
= 19616 1
* 19570 1
+ 1668 19623
* 19579 5
+ 4959 19625
= 19626 1
+ 4303 19623
+ 4334 19625
= 19629 4362
= 19625 1
* 19569 1
+ 1668 19632
* 19578 5
+ 4959 19634
= 19635 1
+ 4303 19632
+ 4334 19634
= 19638 4362
= 19634 1
* 19568 1
+ 1668 19641
* 19577 5
+ 4959 19643
= 19644 1
+ 4303 19641
+ 4334 19643
= 19647 4362
= 19643 1
+ 1668 1668
+ 4959 4959
= 19651 1
+ 4303 1668
+ 4334 4959
= 19654 4362
refl 19653
law 19656
subst 19655 1668 4303 4988 19657
= 19651 4992
refl 19650
law 19660
subst 19659 1668 4303 4988 19661
subst 19652 19653 4322 19658 19662
* 19577 1
+ 2919 2919
= 19664 19665
+ 1027 5
* 19667 1
+ 3464 59
= 19668 19669
all 19670
spec 80 843 2084
spec 19671 843 19672
spec 19666 1 19673
subst 19649 19650 4322 19663 19674
refl 19646
law 19676
subst 19648 19641 4322 19675 19677
+ 1 19643
= 19644 19679
refl 19642
law 19681
subst 19680 1668 4303 4988 19682
subst 19645 19646 4323 19678 19683
* 19578 1
+ 2919 19664
= 19685 19686
spec 19671 19568 19672
spec 19687 1 19688
subst 19640 19642 4323 19684 19689
refl 19637
law 19691
subst 19639 19632 4323 19690 19692
+ 1 19634
= 19635 19694
refl 19633
law 19696
subst 19695 1668 4303 4988 19697
subst 19636 19637 18820 19693 19698
* 19579 1
+ 2919 19685
= 19700 19701
spec 19671 19569 19672
spec 19702 1 19703
subst 19631 19633 18820 19699 19704
refl 19628
law 19706
subst 19630 19623 18820 19705 19707
+ 1 19625
= 19626 19709
refl 19624
law 19711
subst 19710 1668 4303 4988 19712
subst 19627 19628 18821 19708 19713
* 19580 1
+ 2919 19700
= 19715 19716
spec 19671 19570 19672
spec 19717 1 19718
subst 19622 19624 18821 19714 19719
refl 19619
law 19721
subst 19621 19614 18821 19720 19722
+ 1 19616
= 19617 19724
refl 19615
law 19726
subst 19725 1668 4303 4988 19727
subst 19618 19619 18822 19723 19728
* 19581 1
+ 2919 19715
= 19730 19731
spec 19671 19571 19672
spec 19732 1 19733
subst 19613 19615 18822 19729 19734
refl 19610
law 19736
subst 19612 19605 18822 19735 19737
+ 1 19607
= 19608 19739
refl 19606
law 19741
subst 19740 1668 4303 4988 19742
subst 19609 19610 18823 19738 19743
* 19582 1
+ 2919 19730
= 19745 19746
spec 19671 19572 19672
spec 19747 1 19748
subst 19604 19606 18823 19744 19749
refl 19601
law 19751
subst 19603 19596 18823 19750 19752
+ 1 19598
= 19599 19754
refl 19597
law 19756
subst 19755 1668 4303 4988 19757
subst 19600 19601 18824 19753 19758
* 19583 1
+ 2919 19745
= 19760 19761
spec 19671 19573 19672
spec 19762 1 19763
subst 19595 19597 18824 19759 19764
refl 19592
law 19766
subst 19594 19587 18824 19765 19767
+ 1 19589
= 19590 19769
refl 19588
law 19771
subst 19770 1668 4303 4988 19772
subst 19591 19592 18825 19768 19773
* 19584 1
+ 2919 19760
= 19775 19776
spec 19671 19574 19672
spec 19777 1 19778
subst 19586 19588 18825 19774 19779
= 12868 64
= 12866 1
* 12751 12751
* 15285 15285
= 19784 1
+ 19569 19572
+ 19578 19581
= 19787 1
+ 19568 19572
+ 843 19789
+ 19577 19581
+ 1028 19791
= 19792 1254
+ 19577 1
+ 1028 1254
= 19794 19795
+ 19667 1
+ 1027 8
= 19797 19798
all 19799
spec 23 843 2084
spec 19800 843 19801
spec 19796 19572 19802
refl 19790
law 19804
subst 19793 19789 19574 19803 19805
+ 19578 1
+ 1028 19794
= 19807 19808
spec 19800 19568 19801
spec 19809 19572 19810
subst 19788 19790 19575 19806 19811
* 5 12751
* 12750 12751
+ 19813 19814
* 17 15285
* 15284 15285
+ 19816 19817
= 19818 1
+ 19569 19814
+ 19578 19817
= 19821 19807
= 19817 1
+ 19569 19569
+ 19578 19578
= 19825 1
+ 19568 19569
+ 843 19827
+ 19577 19578
+ 1028 19829
= 19830 1254
spec 19796 19569 19802
refl 19828
law 19833
subst 19831 19827 19571 19832 19834
spec 19809 19569 19810
subst 19826 19828 19572 19835 19836
+ 19813 19813
+ 19816 19816
= 19839 1
+ 19569 19813
+ 19578 19816
= 19842 19807
= 19816 1
* 5 12750
+ 843 19845
* 17 15284
+ 1028 19847
= 19848 1254
* 17 25
+ 1028 70
= 19850 19851
* 127 8
+ 163 321
= 19853 19854
all 19855
spec 74 5 2084
spec 19856 5 19857
spec 19852 5 19858
refl 19846
law 19860
subst 19849 19845 19568 19859 19861
spec 19852 12750 19858
subst 19844 19846 19569 19862 19863
refl 19841
law 19865
subst 19843 19813 19569 19864 19866
+ 1 19816
= 19839 19868
refl 19838
law 19870
subst 19869 19813 19569 19864 19871
subst 19840 19841 19824 19867 19872
spec 18777 12751 18783
subst 19823 19838 19824 19873 19874
subst 19823 19824 19572 19837 19875
refl 19820
law 19877
subst 19822 19814 19572 19876 19878
+ 1 19817
= 19818 19880
refl 19815
law 19882
subst 19881 19813 19569 19864 19883
subst 19819 19820 19786 19879 19884
spec 18797 12751 18798
subst 19785 19815 19786 19885 19886
subst 19785 19786 19575 19812 19887
* 12751 1691
* 15285 12491
= 19890 18795
refl 19889
law 19892
subst 19891 1691 12751 12805 19893
* 1 12491
= 12866 19895
refl 1692
law 19897
subst 19896 1691 12751 12805 19898
subst 19782 19889 19783 19894 19899
subst 19782 19783 19575 19888 19900
refl 1693
law 19902
subst 19781 1692 19575 19901 19903
subst 19567 19576 18825 19780 19904
refl 19564
law 19906
subst 19566 1693 18825 19905 19907
* 1 12868
= 12869 19909
subst 19910 1081 8778 9006 12964
subst 18819 19564 19247 19908 19911
subst 18819 19247 18843 19563 19912
subst 18819 18843 1695 19246 19913
gen 19914
gen 19915
mp 1698 18818 19916
intro 19917
= 12862 1
+ 2585 2585
+ 2585 19920
+ 2585 19921
+ 2585 19922
+ 2585 19923
+ 2585 19924
+ 2585 19925
+ 2585 19926
+ 2585 19927
+ 2585 19928
+ 2585 19929
+ 2585 19930
+ 2585 19931
+ 2585 19932
+ 2585 19933
+ 2585 19934
+ 2585 19935
+ 2585 19936
+ 2585 19937
+ 2585 19938
+ 2585 19939
+ 2585 19940
+ 2585 19941
+ 2585 19942
+ 2585 19943
+ 2585 19944
= 1 12876
= 12876 1
* 8784 19921
+ 2908 2908
+ 2908 19949
* 8784 19950
= 19951 1
+ 19921 19942
+ 2908 19950
+ 2908 19954
+ 2908 19955
+ 2908 19956
+ 2908 19957
+ 2908 19958
+ 2908 19959
+ 2908 19960
+ 2908 19961
+ 2908 19962
+ 2908 19963
+ 2908 19964
+ 2908 19965
+ 2908 19966
+ 2908 19967
+ 2908 19968
+ 2908 19969
+ 2908 19970
+ 2908 19971
+ 2908 19972
+ 2908 19973
+ 19950 19974
= 19975 1
+ 19920 19942
+ 2585 19977
+ 19949 19974
+ 2908 19979
= 19980 4355
+ 19949 1
+ 2908 4355
= 19982 19983
spec 4891 2585 4892
spec 19984 19942 19985
refl 19978
law 19987
subst 19981 19977 19944 19986 19988
+ 19950 1
+ 2908 19982
= 19990 19991
spec 4891 19920 4892
spec 19992 19942 19993
subst 19976 19978 19945 19989 19994
* 51 19921
* 8783 19921
+ 19996 19997
* 51 19950
* 8783 19950
+ 19999 20000
= 20001 1
+ 19921 19997
+ 19950 20000
= 20004 19990
= 20000 1
+ 19921 19939
+ 19950 19971
= 20008 1
+ 19920 19939
+ 2585 20010
+ 19949 19971
+ 2908 20012
= 20013 4355
spec 19984 19939 19985
refl 20011
law 20016
subst 20014 20010 19941 20015 20017
spec 19992 19939 19993
subst 20009 20011 19942 20018 20019
* 8782 19921
+ 19996 20021
* 8782 19950
+ 19999 20023
= 20024 1
+ 19921 20021
+ 19950 20023
= 20027 19990
= 20023 1
+ 19921 19936
+ 19950 19968
= 20031 1
+ 19920 19936
+ 2585 20033
+ 19949 19968
+ 2908 20035
= 20036 4355
spec 19984 19936 19985
refl 20034
law 20039
subst 20037 20033 19938 20038 20040
spec 19992 19936 19993
subst 20032 20034 19939 20041 20042
* 8781 19921
+ 19996 20044
* 8781 19950
+ 19999 20046
= 20047 1
+ 19921 20044
+ 19950 20046
= 20050 19990
= 20046 1
+ 19921 19933
+ 19950 19965
= 20054 1
+ 19920 19933
+ 2585 20056
+ 19949 19965
+ 2908 20058
= 20059 4355
spec 19984 19933 19985
refl 20057
law 20062
subst 20060 20056 19935 20061 20063
spec 19992 19933 19993
subst 20055 20057 19936 20064 20065
* 8780 19921
+ 19996 20067
* 8780 19950
+ 19999 20069
= 20070 1
+ 19921 20067
+ 19950 20069
= 20073 19990
= 20069 1
+ 19921 19930
+ 19950 19962
= 20077 1
+ 19920 19930
+ 2585 20079
+ 19949 19962
+ 2908 20081
= 20082 4355
spec 19984 19930 19985
refl 20080
law 20085
subst 20083 20079 19932 20084 20086
spec 19992 19930 19993
subst 20078 20080 19933 20087 20088
* 8779 19921
+ 19996 20090
* 8779 19950
+ 19999 20092
= 20093 1
+ 19921 20090
+ 19950 20092
= 20096 19990
= 20092 1
+ 19921 19927
+ 19950 19959
= 20100 1
+ 19920 19927
+ 2585 20102
+ 19949 19959
+ 2908 20104
= 20105 4355
spec 19984 19927 19985
refl 20103
law 20108
subst 20106 20102 19929 20107 20109
spec 19992 19927 19993
subst 20101 20103 19930 20110 20111
* 8778 19921
+ 19996 20113
* 8778 19950
+ 19999 20115
= 20116 1
+ 19921 20113
+ 19950 20115
= 20119 19990
= 20115 1
+ 19921 19924
+ 19950 19956
= 20123 1
+ 19920 19924
+ 2585 20125
+ 19949 19956
+ 2908 20127
= 20128 4355
spec 19984 19924 19985
refl 20126
law 20131
subst 20129 20125 19926 20130 20132
spec 19992 19924 19993
subst 20124 20126 19927 20133 20134
* 2018 19921
+ 19996 20136
* 2018 19950
+ 19999 20138
= 20139 1
+ 19921 20136
+ 19950 20138
= 20142 19990
= 20138 1
+ 19921 19921
+ 19950 19950
= 20146 1
+ 19920 19921
+ 2585 20148
+ 19949 19950
+ 2908 20150
= 20151 4355
spec 19984 19921 19985
refl 20149
law 20154
subst 20152 20148 19923 20153 20155
spec 19992 19921 19993
subst 20147 20149 19924 20156 20157
+ 19996 19996
+ 19999 19999
= 20160 1
+ 19921 19996
+ 19950 19999
= 20163 19990
= 19999 1
* 51 2585
* 51 19920
+ 20166 20167
* 51 2908
* 51 19949
+ 20169 20170
= 20171 1
+ 2585 20167
+ 2908 20170
= 20174 4355
= 20170 1
+ 20166 20166
+ 20169 20169
= 20178 1
+ 2585 20166
+ 2908 20169
= 20181 4355
spec 56 2585 2084
refl 20180
law 20184
subst 20182 20166 2585 20183 20185
+ 1 20169
= 20178 20187
refl 20177
law 20189
subst 20188 20166 2585 20183 20190
subst 20179 20180 19920 20186 20191
* 51 4355
+ 20169 55
= 20193 20194
spec 12540 2585 12541
spec 20195 2585 20196
subst 20176 20177 19920 20192 20197
refl 20173
law 20199
subst 20175 20167 19920 20198 20200
+ 1 20170
= 20171 20202
refl 20168
law 20204
subst 20203 20166 2585 20183 20205
subst 20172 20173 19921 20201 20206
spec 20195 19920 20196
subst 20165 20168 19921 20207 20208
refl 20162
law 20210
subst 20164 19996 19921 20209 20211
+ 1 19999
= 20160 20213
refl 20159
law 20215
subst 20214 19996 19921 20209 20216
subst 20161 20162 20145 20212 20217
spec 9359 19921 9365
subst 20144 20159 20145 20218 20219
subst 20144 20145 19924 20158 20220
refl 20141
law 20222
subst 20143 20136 19924 20221 20223
+ 1 20138
= 20139 20225
refl 20137
law 20227
subst 20226 19996 19921 20209 20228
subst 20140 20141 20122 20224 20229
spec 9379 19921 9380
subst 20121 20137 20122 20230 20231
subst 20121 20122 19927 20135 20232
refl 20118
law 20234
subst 20120 20113 19927 20233 20235
+ 1 20115
= 20116 20237
refl 20114
law 20239
subst 20238 19996 19921 20209 20240
subst 20117 20118 20099 20236 20241
spec 9394 19921 9395
subst 20098 20114 20099 20242 20243
subst 20098 20099 19930 20112 20244
refl 20095
law 20246
subst 20097 20090 19930 20245 20247
+ 1 20092
= 20093 20249
refl 20091
law 20251
subst 20250 19996 19921 20209 20252
subst 20094 20095 20076 20248 20253
spec 9409 19921 9410
subst 20075 20091 20076 20254 20255
subst 20075 20076 19933 20089 20256
refl 20072
law 20258
subst 20074 20067 19933 20257 20259
+ 1 20069
= 20070 20261
refl 20068
law 20263
subst 20262 19996 19921 20209 20264
subst 20071 20072 20053 20260 20265
spec 9424 19921 9425
subst 20052 20068 20053 20266 20267
subst 20052 20053 19936 20066 20268
refl 20049
law 20270
subst 20051 20044 19936 20269 20271
+ 1 20046
= 20047 20273
refl 20045
law 20275
subst 20274 19996 19921 20209 20276
subst 20048 20049 20030 20272 20277
spec 9439 19921 9440
subst 20029 20045 20030 20278 20279
subst 20029 20030 19939 20043 20280
refl 20026
law 20282
subst 20028 20021 19939 20281 20283
+ 1 20023
= 20024 20285
refl 20022
law 20287
subst 20286 19996 19921 20209 20288
subst 20025 20026 20007 20284 20289
spec 9454 19921 9455
subst 20006 20022 20007 20290 20291
subst 20006 20007 19942 20020 20292
refl 20003
law 20294
subst 20005 19997 19942 20293 20295
+ 1 20000
= 20001 20297
refl 19998
law 20299
subst 20298 19996 19921 20209 20300
subst 20002 20003 19953 20296 20301
spec 9469 19921 9470
subst 19952 19998 19953 20302 20303
subst 19952 19953 19945 19995 20304
* 8784 1687
* 8784 1722
= 20307 9467
= 1722 1
* 8778 2585
* 8778 2908
= 20311 1
* 2018 2585
+ 20166 20313
* 2018 2908
+ 20169 20315
= 20316 1
+ 2585 20313
+ 2908 20315
= 20319 4355
= 20315 1
spec 9359 2585 9365
subst 20321 20177 19920 20192 20322
refl 20318
law 20324
subst 20320 20313 19920 20323 20325
+ 1 20315
= 20316 20327
refl 20314
law 20329
subst 20328 20166 2585 20183 20330
subst 20317 20318 19921 20326 20331
spec 9379 2585 9380
subst 20312 20314 19921 20332 20333
* 8778 1674
* 8778 844
= 20336 9377
refl 20335
law 20338
subst 20337 1674 2585 2606 20339
* 1 844
= 1722 20341
refl 1687
law 20343
subst 20342 1081 8778 9006 20344
subst 20309 20335 20310 20340 20345
subst 20309 20310 19921 20334 20346
refl 20306
law 20348
subst 20308 1687 19921 20347 20349
* 1 1722
= 12876 20351
refl 1688
law 20353
subst 20352 1686 8784 9036 20354
subst 19947 20306 19948 20350 20355
subst 19947 19948 19945 20305 20356
subst 19946 1688 19945 20357 20354
+ 863 863
+ 863 20359
+ 863 20360
+ 863 20361
+ 863 20362
+ 863 20363
+ 863 20364
+ 863 20365
+ 1 1
+ 1 20367
* 20366 20368
* 19575 12751
= 20370 1
* 863 20368
* 20365 20368
+ 20372 20373
* 843 12751
* 19574 12751
+ 20375 20376
= 20377 1
+ 19921 20373
+ 19950 20376
= 20380 19990
= 20376 1
* 20364 20368
+ 20372 20383
* 19573 12751
+ 20375 20385
= 20386 1
+ 19921 20383
+ 19950 20385
= 20389 19990
= 20385 1
* 20363 20368
+ 20372 20392
* 19572 12751
+ 20375 20394
= 20395 1
+ 19921 20392
+ 19950 20394
= 20398 19990
= 20394 1
* 20362 20368
+ 20372 20401
* 19571 12751
+ 20375 20403
= 20404 1
+ 19921 20401
+ 19950 20403
= 20407 19990
= 20403 1
* 20361 20368
+ 20372 20410
* 19570 12751
+ 20375 20412
= 20413 1
+ 19921 20410
+ 19950 20412
= 20416 19990
= 20412 1
* 20360 20368
+ 20372 20419
* 19569 12751
+ 20375 20421
= 20422 1
+ 19921 20419
+ 19950 20421
= 20425 19990
= 20421 1
* 20359 20368
+ 20372 20428
* 19568 12751
+ 20375 20430
= 20431 1
+ 19921 20428
+ 19950 20430
= 20434 19990
= 20430 1
+ 20372 20372
+ 20375 20375
= 20438 1
+ 19921 20372
+ 19950 20375
= 20441 19990
= 20375 1
* 863 20367
+ 1674 20444
* 843 12750
+ 844 20446
= 20447 1
+ 2585 20444
+ 2908 20446
= 20450 4355
= 20446 1
+ 1674 1674
+ 844 844
= 20454 1
+ 2585 1674
+ 2908 844
= 20457 4355
refl 20456
law 20459
subst 20458 1674 2585 2606 20460
+ 1 844
= 20454 20462
refl 20453
law 20464
subst 20463 1674 2585 2606 20465
subst 20455 20456 19920 20461 20466
* 843 8
+ 844 1668
= 20468 20469
* 1028 8
+ 4959 2919
= 20471 20472
all 20473
spec 74 863 2084
spec 20474 1 20475
spec 20470 1 20476
subst 20452 20453 19920 20467 20477
refl 20449
law 20479
subst 20451 20444 19920 20478 20480
+ 1 20446
= 20447 20482
refl 20445
law 20484
subst 20483 1674 2585 2606 20485
subst 20448 20449 19921 20481 20486
spec 20470 20367 20476
subst 20443 20445 19921 20487 20488
refl 20440
law 20490
subst 20442 20372 19921 20489 20491
+ 1 20375
= 20438 20493
refl 20437
law 20495
subst 20494 20372 19921 20489 20496
subst 20439 20440 20145 20492 20497
= 19641 19650
spec 5005 863 5006
spec 20499 20368 20500
subst 20436 20437 20145 20498 20501
subst 20436 20145 19924 20158 20502
refl 20433
law 20504
subst 20435 20428 19924 20503 20505
+ 1 20430
= 20431 20507
refl 20429
law 20509
subst 20508 20372 19921 20489 20510
subst 20432 20433 20122 20506 20511
= 19632 19642
spec 5005 20359 5006
spec 20513 20368 20514
subst 20427 20429 20122 20512 20515
subst 20427 20122 19927 20135 20516
refl 20424
law 20518
subst 20426 20419 19927 20517 20519
+ 1 20421
= 20422 20521
refl 20420
law 20523
subst 20522 20372 19921 20489 20524
subst 20423 20424 20099 20520 20525
= 19623 19633
spec 5005 20360 5006
spec 20527 20368 20528
subst 20418 20420 20099 20526 20529
subst 20418 20099 19930 20112 20530
refl 20415
law 20532
subst 20417 20410 19930 20531 20533
+ 1 20412
= 20413 20535
refl 20411
law 20537
subst 20536 20372 19921 20489 20538
subst 20414 20415 20076 20534 20539
= 19614 19624
spec 5005 20361 5006
spec 20541 20368 20542
subst 20409 20411 20076 20540 20543
subst 20409 20076 19933 20089 20544
refl 20406
law 20546
subst 20408 20401 19933 20545 20547
+ 1 20403
= 20404 20549
refl 20402
law 20551
subst 20550 20372 19921 20489 20552
subst 20405 20406 20053 20548 20553
= 19605 19615
spec 5005 20362 5006
spec 20555 20368 20556
subst 20400 20402 20053 20554 20557
subst 20400 20053 19936 20066 20558
refl 20397
law 20560
subst 20399 20392 19936 20559 20561
+ 1 20394
= 20395 20563
refl 20393
law 20565
subst 20564 20372 19921 20489 20566
subst 20396 20397 20030 20562 20567
= 19596 19606
spec 5005 20363 5006
spec 20569 20368 20570
subst 20391 20393 20030 20568 20571
subst 20391 20030 19939 20043 20572
refl 20388
law 20574
subst 20390 20383 19939 20573 20575
+ 1 20385
= 20386 20577
refl 20384
law 20579
subst 20578 20372 19921 20489 20580
subst 20387 20388 20007 20576 20581
= 19587 19597
spec 5005 20364 5006
spec 20583 20368 20584
subst 20382 20384 20007 20582 20585
subst 20382 20007 19942 20020 20586
refl 20379
law 20588
subst 20381 20373 19942 20587 20589
+ 1 20376
= 20377 20591
refl 20374
law 20593
subst 20592 20372 19921 20489 20594
subst 20378 20379 19953 20590 20595
= 19576 19588
spec 5005 20365 5006
spec 20597 20368 20598
subst 20371 20374 19953 20596 20599
subst 20371 19953 19945 19995 20600
* 20366 1394
* 19575 1691
= 20603 19576
= 1691 1
= 12759 1
= 12763 1
+ 1 9357
= 12768 8
= 12762 1
= 12772 1
+ 1 55
= 12775 8
spec 56 1 2084
refl 20612
law 20615
subst 20613 55 1 20614 20616
+ 1 12537
= 12772 20618
refl 9358
law 20620
subst 20619 55 1 20614 20621
subst 20611 20612 20367 20617 20622
spec 9359 1 9365
subst 20610 9358 20367 20623 20624
refl 20608
law 20626
subst 20609 9357 20367 20625 20627
+ 1 12762
= 12763 20629
refl 9378
law 20631
subst 20630 55 1 20614 20632
subst 20607 20608 20368 20628 20633
spec 9379 1 9380
subst 20606 9378 20368 20634 20635
= 1691 64
refl 1394
law 20638
subst 20637 1081 8778 9006 20639
subst 20605 9377 20368 20636 20640
refl 20602
law 20642
subst 20604 1394 20368 20641 20643
* 1 1691
= 12862 20645
= 1692 1
* 20368 20368
= 19783 1
+ 20360 20363
= 19786 1
+ 20359 20363
+ 863 20652
= 19790 1169
+ 19568 1
+ 843 1169
= 20655 20656
+ 5001 1
+ 1028 8
= 20658 20659
all 20660
spec 23 863 2084
spec 20661 863 20662
spec 20657 20363 20663
refl 20653
law 20665
subst 20654 20652 20365 20664 20666
+ 19569 1
+ 843 20655
= 20668 20669
spec 20661 20359 20662
spec 20670 20363 20671
subst 20651 20653 20366 20667 20672
* 1 20368
* 20367 20368
+ 20674 20675
= 19815 1
+ 20360 20675
= 19820 20668
= 19814 1
+ 20360 20360
= 19824 1
+ 20359 20360
+ 863 20683
= 19828 1169
spec 20657 20360 20663
refl 20684
law 20687
subst 20685 20683 20362 20686 20688
spec 20670 20360 20671
subst 20682 20684 20363 20689 20690
+ 20674 20674
= 19838 1
+ 20360 20674
= 19841 20668
= 19813 1
* 1 20367
+ 863 20697
= 19846 1169
* 5 8
+ 843 59
= 20700 20701
spec 74 1 2084
spec 73 1 20703
spec 20702 1 20704
refl 20698
law 20706
subst 20699 20697 20359 20705 20707
spec 20702 20367 20704
subst 20696 20698 20360 20708 20709
refl 20694
law 20711
subst 20695 20674 20360 20710 20712
+ 1 19813
= 19838 20714
refl 20692
law 20716
subst 20715 20674 20360 20710 20717
subst 20693 20694 20681 20713 20718
* 12750 1
+ 59 59
= 20720 20721
spec 80 1 2084
spec 79 1 20723
spec 20722 20368 20724
subst 20680 20692 20681 20719 20725
subst 20680 20681 20363 20691 20726
refl 20678
law 20728
subst 20679 20675 20363 20727 20729
+ 1 19814
= 19815 20731
refl 20676
law 20733
subst 20732 20674 20360 20710 20734
subst 20677 20678 20650 20730 20735
* 12751 1
+ 59 20720
= 20737 20738
spec 79 20367 20723
spec 20739 20368 20740
subst 20649 20676 20650 20736 20741
subst 20649 20650 20366 20673 20742
* 20368 1394
= 19889 20737
refl 20744
law 20746
subst 20745 1394 20368 20641 20747
= 1692 20645
refl 1679
law 20750
subst 20749 1394 20368 20641 20751
subst 20647 20744 20648 20748 20752
subst 20647 20648 20366 20743 20753
refl 1680
law 20755
subst 20646 1679 20366 20754 20756
subst 19919 20602 20369 20644 20757
subst 19919 20369 19945 20601 20758
subst 19919 19945 1688 20358 20759
gen 20760
mp 1690 19918 20761
intro 20762
* 18 18
* 20764 18
= 20765 1
+ 4303 2908
+ 4303 20767
+ 4303 20768
+ 5689 20769
+ 5689 20770
+ 5689 20771
+ 2585 20772
+ 1730 12888
* 1081 12896
+ 20774 20775
+ 20776 844
= 1 20777
= 20777 1
+ 20772 2585
+ 4334 2910
+ 4334 20781
+ 4334 20782
+ 5717 20783
+ 5717 20784
+ 5717 20785
+ 20786 2908
= 20787 1
+ 2585 20771
+ 5689 20789
+ 5717 4355
+ 2908 5738
= 20791 20792
+ 5690 1
+ 5 20794
= 6295 20795
all 20796
spec 34 5689 2084
spec 20797 2585 20798
spec 20793 20771 20799
+ 20771 2585
+ 5689 20801
+ 20785 2908
+ 5717 20803
= 20804 5738
= 20803 1
+ 2585 20770
+ 5689 20807
spec 20793 20770 20799
+ 20770 2585
+ 5689 20810
+ 20784 2908
+ 5717 20812
= 20813 5738
= 20812 1
+ 2585 20769
+ 5689 20816
spec 20793 20769 20799
+ 20769 2585
+ 5689 20819
+ 20783 2908
+ 5717 20821
= 20822 5738
= 20821 1
+ 2585 20768
+ 4303 20825
spec 5613 20768 5620
+ 20768 2585
+ 4303 20828
+ 20782 2908
+ 4334 20830
= 20831 4362
= 20830 1
+ 2585 20767
+ 4303 20834
spec 5613 20767 5620
+ 20767 2585
+ 4303 20837
+ 20781 2908
+ 4334 20839
= 20840 4362
= 20839 1
+ 2585 2908
+ 4303 20843
spec 5613 2908 5620
+ 2908 2585
+ 4303 20846
+ 4334 3542
= 20848 4362
spec 6271 2585 6272
refl 20847
law 20851
subst 20849 20846 20843 20850 20852
+ 20781 1
+ 4334 3612
= 20854 20855
spec 5637 2908 5638
spec 20856 2585 20857
subst 20842 20847 20844 20853 20858
subst 20842 20844 20834 20845 20859
refl 20838
law 20861
subst 20841 20837 20834 20860 20862
+ 20782 1
+ 4334 20854
= 20864 20865
spec 5637 20767 5638
spec 20866 2585 20867
subst 20833 20838 20835 20863 20868
subst 20833 20835 20825 20836 20869
refl 20829
law 20871
subst 20832 20828 20825 20870 20872
+ 20783 1
+ 4334 20864
= 20874 20875
spec 5637 20768 5638
spec 20876 2585 20877
subst 20824 20829 20826 20873 20878
subst 20824 20826 20816 20827 20879
refl 20820
law 20881
subst 20823 20819 20816 20880 20882
+ 20784 1
+ 5717 20874
= 20884 20885
spec 6297 20769 6298
spec 20886 2585 20887
subst 20815 20820 20817 20883 20888
subst 20815 20817 20807 20818 20889
refl 20811
law 20891
subst 20814 20810 20807 20890 20892
+ 20785 1
+ 5717 20884
= 20894 20895
spec 6297 20770 6298
spec 20896 2585 20897
subst 20806 20811 20808 20893 20898
subst 20806 20808 20789 20809 20899
refl 20802
law 20901
subst 20805 20801 20789 20900 20902
+ 20786 1
+ 5717 20894
= 20904 20905
spec 6297 20771 6298
spec 20906 2585 20907
subst 20788 20802 20790 20903 20908
subst 20788 20790 20773 20800 20909
+ 20772 1674
+ 20786 844
= 20912 20904
refl 20911
law 20914
subst 20913 1674 2585 2606 20915
= 20777 20462
= 20776 1
+ 20769 18438
+ 20783 18638
= 20920 1
+ 5689 20768
+ 5689 20922
+ 5689 20923
+ 4303 20924
+ 5717 20782
+ 5717 20926
+ 5717 20927
+ 4334 20928
= 20929 1
+ 4303 20923
+ 5689 20931
+ 4334 20927
+ 5717 20933
= 20934 5738
= 20933 1
+ 4303 20922
+ 5689 20937
+ 4334 20926
+ 5717 20939
= 20940 5738
+ 4334 5738
+ 5717 4362
= 20942 20943
spec 5618 5689 5619
spec 20944 20768 20945
refl 20938
law 20947
subst 20941 20937 20770 20946 20948
spec 20944 20922 20945
subst 20936 20938 20771 20949 20950
refl 20932
law 20952
subst 20935 20931 20771 20951 20953
spec 20944 20923 20945
subst 20930 20932 20772 20954 20955
+ 20768 18438
+ 4303 20957
+ 20782 18638
+ 4334 20959
= 20960 4362
= 20959 1
+ 5689 20767
+ 5689 20963
+ 5689 20964
+ 4303 20965
+ 5717 20781
+ 5717 20967
+ 5717 20968
+ 4334 20969
= 20970 1
+ 4303 20964
+ 5689 20972
+ 4334 20968
+ 5717 20974
= 20975 5738
= 20974 1
+ 4303 20963
+ 5689 20978
+ 4334 20967
+ 5717 20980
= 20981 5738
spec 20944 20767 20945
refl 20979
law 20984
subst 20982 20978 20922 20983 20985
spec 20944 20963 20945
subst 20977 20979 20923 20986 20987
refl 20973
law 20989
subst 20976 20972 20923 20988 20990
spec 20944 20964 20945
subst 20971 20973 20924 20991 20992
+ 20767 18438
+ 4303 20994
+ 20781 18638
+ 4334 20996
= 20997 4362
= 20996 1
+ 4303 5706
+ 4334 5720
= 21001 1
+ 4303 5705
+ 5689 21003
+ 4334 5719
+ 5717 21005
= 21006 5738
= 21005 1
+ 4303 5704
+ 5689 21009
+ 4334 5718
+ 5717 21011
= 21012 5738
spec 20944 2908 20945
refl 21010
law 21015
subst 21013 21009 20963 21014 21016
spec 20944 5704 20945
subst 21008 21010 20964 21017 21018
refl 21004
law 21020
subst 21007 21003 20964 21019 21021
spec 20944 5705 20945
subst 21002 21004 20965 21022 21023
+ 2908 18438
+ 4303 21025
+ 2910 18638
+ 4334 21027
= 21028 4362
= 21027 1
spec 6279 6254 6285
subst 21030 6260 5706 6290 21031
refl 21026
law 21033
subst 21029 21025 5706 21032 21034
spec 20856 18438 20857
subst 20999 21026 21000 21035 21036
subst 20999 21000 20965 21024 21037
refl 20995
law 21039
subst 20998 20994 20965 21038 21040
spec 20866 18438 20867
subst 20962 20995 20966 21041 21042
subst 20962 20966 20924 20993 21043
refl 20958
law 21045
subst 20961 20957 20924 21044 21046
spec 20876 18438 20877
subst 20921 20958 20925 21047 21048
subst 20921 20925 20772 20956 21049
+ 20769 1672
+ 20783 20775
= 21052 20874
= 20775 1
* 8778 1671
* 8778 12896
= 21056 9377
refl 21055
law 21058
subst 21057 1671 5689 18625 21059
= 20775 18629
refl 1672
law 21062
subst 21061 1081 8778 9006 21063
subst 21054 21055 18497 21060 21064
subst 21054 18497 18438 18543 21065
refl 21051
law 21067
subst 21053 1672 18438 21066 21068
+ 1 20775
= 20776 21070
= 20774 1
+ 2908 4323
+ 2910 4336
= 21074 1
+ 2908 4322
+ 4303 21076
+ 2910 4335
+ 4334 21078
= 21079 4362
= 21078 1
+ 2908 4303
+ 4303 21082
+ 2910 4334
+ 4334 21084
= 21085 4362
spec 6271 4303 6272
refl 21083
law 21088
subst 21086 21082 20767 21087 21089
+ 2910 4362
= 21091 20855
spec 6283 4303 6284
spec 21092 4303 21093
subst 21081 21083 20768 21090 21094
refl 21077
law 21096
subst 21080 21076 20768 21095 21097
spec 21092 4322 21093
subst 21075 21077 20769 21098 21099
+ 2908 1669
+ 2910 12888
= 21102 3612
refl 21101
law 21104
subst 21103 1669 4323 19235 21105
+ 1 12888
= 20774 21107
refl 1670
law 21109
subst 21108 844 2908 2956 21110
subst 21072 21101 21073 21106 21111
subst 21072 21073 20769 21100 21112
refl 1673
law 21114
subst 21071 1670 20769 21113 21115
subst 20918 21051 20919 21069 21116
subst 20918 20919 20772 21050 21117
refl 1675
law 21119
subst 20917 1673 20772 21118 21120
subst 20779 20911 20780 20916 21121
subst 20779 20780 20773 20910 21122
subst 20778 1675 20773 21123 21120
+ 64 843
+ 64 21125
+ 863 21126
* 21127 13
+ 4283 1028
+ 4283 21129
+ 843 21130
* 21131 4076
= 21132 1
+ 2585 5689
+ 21134 20771
+ 2908 5717
+ 21136 1
= 21137 20792
spec 4891 5689 4892
spec 21138 20771 21139
* 863 13
* 21126 13
+ 21141 21142
* 843 4076
* 21130 4076
+ 21144 21145
= 21146 1
+ 21134 21142
+ 21136 21145
= 21149 21137
= 21145 1
+ 5689 4303
+ 21152 20922
+ 5717 4334
+ 21154 20926
= 21155 1
+ 21154 1
= 21157 20943
spec 6297 4303 6298
spec 21158 20922 21159
subst 21156 20938 20771 20949 21160
* 64 13
* 21125 13
+ 21162 21163
* 4283 4076
* 21129 4076
+ 21165 21166
= 21167 1
+ 21152 21163
+ 21154 21166
= 21170 21157
= 21166 1
+ 21152 20767
spec 21158 20767 21159
* 843 13
+ 21162 21175
* 1028 4076
+ 21165 21177
= 21178 1
+ 21152 21175
+ 21154 21177
= 21181 21157
= 21177 1
+ 1668 844
+ 4959 1730
= 21185 1
+ 4303 844
+ 4334 1730
= 21188 4362
refl 21187
law 21190
subst 21189 844 2908 2956 21191
= 21185 3553
refl 21184
law 21194
subst 21193 1668 4303 4988 21195
subst 21186 21187 20767 21192 21196
* 1027 8
* 1027 5
+ 21199 3464
= 21198 21200
all 21201
spec 74 843 2084
spec 21202 1 21203
spec 20473 5 21204
subst 21183 21184 20767 21197 21205
refl 21180
law 21207
subst 21182 21175 20767 21206 21208
+ 1 21177
= 21178 21210
= 21165 1
+ 6309 4904
+ 6311 4906
= 21214 1
+ 5689 4904
+ 5717 4906
= 21217 5738
refl 21216
law 21219
subst 21218 4904 4303 4916 21220
= 21214 4920
refl 21213
law 21223
subst 21222 6309 5689 6325 21224
subst 21215 21216 21152 21221 21225
* 4283 8
+ 6311 4912
= 21227 21228
* 754 8
* 754 5
+ 21231 4931
= 21230 21232
all 21233
spec 74 64 2084
spec 21234 1 21235
spec 21229 5 21236
subst 21212 21213 21152 21226 21237
refl 21176
law 21239
subst 21211 21162 21152 21238 21240
subst 21179 21180 21173 21209 21241
* 21129 1
+ 4912 2919
= 21243 21244
spec 4934 843 4935
spec 21245 13 21246
subst 21172 21176 21173 21242 21247
subst 21172 21173 20922 21174 21248
refl 21169
law 21250
subst 21171 21163 20922 21249 21251
+ 1 21166
= 21167 21253
refl 21164
law 21255
subst 21254 21162 21152 21238 21256
subst 21168 21169 21153 21252 21257
* 21130 1
+ 4912 21243
= 21259 21260
spec 4934 21125 4935
spec 21261 13 21262
subst 21151 21164 21153 21258 21263
subst 21151 21153 20771 21161 21264
refl 21148
law 21266
subst 21150 21142 20771 21265 21267
+ 1 21145
= 21146 21269
= 21144 1
+ 1674 6349
+ 844 6351
= 21273 1
+ 2585 6349
+ 2908 6351
= 21276 4355
refl 21275
law 21278
subst 21277 6349 5689 6361 21279
+ 1 6351
= 21273 21281
refl 21272
law 21283
subst 21282 1674 2585 2606 21284
subst 21274 21275 21134 21280 21285
spec 20470 5 20476
subst 21271 21272 21134 21286 21287
refl 21143
law 21289
subst 21270 21141 21134 21288 21290
subst 21147 21148 21135 21268 21291
* 21131 1
+ 1668 21259
= 21293 21294
spec 5005 21126 5006
spec 21295 13 21296
subst 21133 21143 21135 21292 21297
subst 21133 21135 20773 21140 21298
* 21127 8
* 21131 18
= 21301 21293
refl 21300
law 21303
subst 21302 8 13 4280 21304
* 1 18
= 20765 21306
= 20764 1
* 13 13
* 4076 4076
= 21310 1
+ 863 64
+ 21312 21125
+ 843 4283
+ 21314 1
+ 843 5663
= 21315 21316
spec 20661 64 20662
spec 21317 21125 21318
* 1 13
* 5 13
+ 21320 21321
* 5 4076
* 17 4076
+ 21323 21324
= 21325 1
+ 21312 21321
+ 21314 21324
= 21328 21315
= 21324 1
+ 59 843
+ 69 1028
= 21332 5648
refl 21331
law 21334
subst 21333 59 64 4944 21335
spec 19856 1 19857
spec 72 5 21337
subst 21330 21331 21125 21336 21338
refl 21327
law 21340
subst 21329 21321 21125 21339 21341
+ 1 21324
= 21325 21343
spec 20702 5 20704
refl 21322
law 21346
subst 21344 21320 21312 21345 21347
subst 21326 21327 21313 21342 21348
* 4076 1
+ 59 70
= 21350 21351
spec 79 5 20723
spec 21352 13 21353
subst 21311 21322 21313 21349 21354
subst 21311 21313 21127 21319 21355
* 13 8
* 4076 18
= 21358 21350
refl 21357
law 21360
subst 21359 8 13 4280 21361
= 20764 21306
refl 873
law 21364
subst 21363 8 13 4280 21365
subst 21308 21357 21309 21362 21366
subst 21308 21309 21127 21356 21367
refl 874
law 21369
subst 21307 873 21127 21368 21370
subst 20766 21300 21128 21305 21371
subst 20766 21128 20773 21299 21372
subst 20766 20773 1675 21124 21373
gen 21374
gen 21375
mp 1678 20763 21376
intro 21377
= 8 830
imp 21379 89
all 21380
imp 21381 89
spec 229 1 2084
spec 228 830 21383
spec 368 1 2084
spec 367 830 21385
mp 1664 21386 2084
mp 21382 21384 21387
imp 8598 1105
imp 269 21389
spec 225 51 2084
spec 21390 1 21391
mp 206 2084 4046
intro 21393
mp 2804 4022 21394
mp 269 21392 21395
refl 51
law 21397
subst 770 51 1 2084 21398
mp 770 2084 21399
intro 21400
mp 8598 21396 21401
mp 1105 21388 21402
intro 21403
intro 21404
intro 21405
gen 21406
mp 1667 21378 21407
intro 21408
= 1394 541
imp 21410 89
all 21411
imp 21412 89
= 1394 599
imp 21414 89
all 21415
imp 21416 89
* 599 5
= 1394 21418
imp 21419 89
all 21420
imp 21421 89
imp 21417 21422
= 1394 69
imp 21424 89
all 21425
imp 21426 89
imp 1644 21427
all 21428
spec 800 1081 2084
spec 21429 69 21430
spec 21423 1 21431
= 1394 142
imp 21433 89
all 21434
imp 21435 89
= 1394 472
imp 21437 89
all 21438
imp 21439 89
imp 21436 21440
spec 21429 17 21430
spec 21441 5 21442
mp 1639 21443 2084
mp 21413 21432 21444
mp 1634 2084 21445
intro 21446
mp 1640 2084 21447
= 1 541
= 321 2755
spec 66 17 2084
spec 21450 5 21451
refl 69
law 21453
subst 21449 69 4283 21452 21454
= 1394 163
imp 21456 89
all 21457
imp 21458 89
imp 1639 21459
spec 21429 5 21430
spec 21460 17 21461
mp 1644 21462 2084
subst 1649 4283 69 21455 21463
mp 21413 21432 21464
mp 1634 2084 21465
intro 21466
mp 1645 2084 21467
* 1 69
* 5 541
= 21470 1
* 1 4283
= 1 1630
= 1630 1
= 21231 1
* 5 2696
* 5 127
* 17 21477
= 21478 1
* 64 17
spec 4914 17 4915
* 59 17
* 69 127
= 21483 2755
refl 21482
law 21485
subst 21484 59 64 4944 21486
= 1 21483
spec 84 17 4976
subst 21488 21482 21476 21489 21486
subst 21479 21482 21480 21487 21490
subst 21479 21480 21472 21481 21491
* 17 163
= 21493 70
spec 21450 1 21451
refl 4913
law 21496
subst 21494 70 2696 21495 21497
* 17 321
= 4931 21499
spec 2925 17 2926
spec 21500 1 21501
subst 21475 4913 21476 21498 21502
subst 21475 21476 21472 21492 21503
= 1630 64
refl 82
law 21506
subst 21505 69 4283 21452 21507
subst 21474 4912 21472 21504 21508
subst 21473 82 21472 21509 21507
= 21470 59
refl 21469
law 21512
subst 21511 69 4283 21452 21513
subst 21471 21472 82 21510 21514
spec 21429 1 21430
spec 21428 69 21516
mp 1649 21517 2084
subst 1649 21469 82 21515 21518
mp 1634 2084 21519
intro 21520
mp 1650 21468 21521
intro 21522
mp 1653 21448 21523
intro 21524
intro 21525
gen 21526
gen 21527
gen 21528
mp 1660 21409 21529
intro 21530
spec 1567 1 2084
* 438 51
= 3304 21533
imp 21534 89
all 21535
imp 21536 89
= 142 0
imp 21538 89
imp 2546 89
* 3814 1
= 21541 1523
imp 21542 89
all 21543
imp 21544 89
imp 21545 434
imp 21540 21546
imp 2525 89
* 989 17
* 21549 1
= 21550 1501
imp 21551 89
all 21552
imp 21553 89
imp 21554 434
imp 21548 21555
all 21556
spec 720 142 2084
spec 21557 1 21558
spec 21547 51 21559
= 0 142
spec 2805 142 2806
mp 2828 21562 2084
= 1 438
refl 142
law 21565
subst 21564 142 0 2084 21566
mp 21561 21563 21567
intro 21568
mp 21539 21560 21569
= 21541 5
imp 21571 89
all 21572
imp 21573 89
* 142 51
= 1 21533
spec 53 142 2084
refl 21575
law 21578
subst 21576 21575 142 21577 21579
= 3304 989
imp 21581 89
all 21582
imp 21583 89
= 3304 730
imp 21585 89
all 21586
imp 21587 89
mp 3712 2084 2084
intro 21589
intro 21590
mp 3714 2084 21591
intro 21592
dne 21593
mp 3709 2084 2084
intro 21595
intro 21596
mp 3711 21594 21597
intro 21598
dne 21599
spec 3708 474 21600
= 3304 994
imp 21602 89
all 21603
imp 21604 89
= 3304 1577
imp 21606 89
all 21607
imp 21608 89
mp 3700 2084 2084
intro 21610
intro 21611
mp 3702 2084 21612
intro 21613
dne 21614
mp 3697 2084 2084
intro 21616
intro 21617
mp 3699 21615 21618
intro 21619
dne 21620
spec 3696 474 21621
imp 434 21545
imp 434 21554
all 21624
spec 714 142 2084
spec 21625 1 21626
spec 21623 127 21627
mp 377 21628 2084
subst 21574 599 994 2084 21629
mp 21609 21622 21630
spec 21623 17 21627
mp 373 21632 2084
subst 21574 161 989 2084 21633
mp 21605 21631 21634
mp 21588 21601 21635
spec 21623 5 21627
mp 254 21637 2084
subst 21574 472 730 2084 21638
mp 21584 21636 21639
subst 21574 142 21575 21580 21640
mp 21537 21570 21641
mp 781 21532 21642
intro 21643
intro 21644
intro 21645
gen 21646
intro 21647
intro 21648
intro 21649
intro 21650
intro 21651
intro 21652
gen 21653
gen 21654
gen 21655
gen 21656
gen 21657
gen 21658
gen 21659
gen 21660
mp 1629 21531 21661
intro 21662
spec 1460 1 2084
spec 1459 51 21664
mp 781 21665 2084
spec 97 1 2084
mp 97 21666 21667
intro 21668
gen 21669
mp 1568 21663 21670
intro 21671
imp 512 378
all 21673
imp 21674 89
imp 254 21675
imp 21676 89
imp 21677 89
imp 377 21678
imp 21679 89
+ 1496 1521
+ 1501 441
+ 21682 142
= 21681 21683
imp 21684 89
all 21685
imp 21686 89
imp 21687 89
all 21688
imp 21689 89
imp 21690 89
all 21691
imp 21692 89
imp 21693 89
all 21694
imp 21695 89
imp 21680 21696
all 21697
spec 1546 5 2084
spec 21698 1 21699
spec 1539 51 21700
all 3718
= 55 127
imp 21703 89
all 21704
imp 21705 89
imp 377 782
all 21707
imp 21708 89
imp 97 21709
imp 21710 89
imp 21711 89
imp 21706 21712
imp 21713 89
imp 21702 21714
spec 792 5 2084
spec 21715 1 21716
mp 773 21717 2084
mp 790 21701 21718
intro 21719
gen 21720
gen 21721
mp 1566 21672 21722
intro 21723
spec 97 5 2084
mp 777 2084 21725
mp 97 2084 21667
spec 2566 1 2084
mp 373 21728 2084
mp 254 21729 2084
spec 90 51 2084
mp 53 21731 12412
intro 21732
subst 434 1 51 21730 21733
intro 21734
intro 21735
gen 21736
mp 784 21727 21737
intro 21738
mp 787 21726 21739
intro 21740
intro 21741
gen 21742
gen 21743
mp 793 21724 21744
intro 21745
+ 1496 3814
+ 1501 1881
+ 21748 142
= 21747 21749
imp 21750 89
all 21751
imp 21752 89
imp 21753 89
all 21754
imp 21755 89
imp 21756 89
all 21757
imp 21758 89
imp 21759 89
all 21760
imp 21761 89
imp 682 21762
imp 11282 21763
* 994 127
+ 21765 1521
+ 10788 441
+ 21767 142
= 21766 21768
imp 21769 89
all 21770
imp 21771 89
imp 21772 89
all 21773
imp 21774 89
imp 21775 89
all 21776
imp 21777 89
imp 21778 89
all 21779
imp 21780 89
imp 2104 21781
imp 11296 21782
all 21783
= 128 730
imp 21785 89
all 21786
imp 21787 89
imp 21788 1539
all 21789
all 21790
spec 1543 17 2084
spec 21791 17 21792
spec 21784 5 21793
spec 21764 1 21794
mp 11278 21795 11322
mp 386 21796 2084
intro 21797
gen 21798
gen 21799
gen 21800
mp 1547 21746 21801
intro 21802
= 128 572
imp 21804 89
all 21805
imp 21806 89
imp 21807 1539
all 21808
all 21809
all 21810
imp 1543 21811
all 21812
= 128 0
imp 21814 89
all 21815
imp 21816 89
imp 21817 1539
all 21818
all 21819
all 21820
ind 1543
+ 2350 161
+ 1549 127
= 21823 21824
imp 21825 89
all 21826
imp 21827 89
imp 21828 89
all 21829
imp 21830 89
imp 21831 89
all 21832
imp 21833 89
spec 1536 0 2084
* 127 51
+ 2314 21836
+ 472 321
+ 21838 17
= 21837 21839
imp 21840 89
all 21841
imp 21842 89
imp 21843 89
all 21844
imp 21845 89
spec 21832 51 2084
* 17 51
+ 2279 21848
+ 2279 70
+ 21850 5
= 21849 21851
imp 21852 89
all 21853
imp 21854 89
spec 21844 0 2084
+ 2219 12407
+ 2219 2226
+ 21858 1
= 21857 21859
spec 21853 0 2084
+ 2279 2219
+ 21862 1
= 21849 21863
= 70 17
imp 21865 89
all 21866
imp 21867 89
imp 373 373
imp 377 21869
all 21870
imp 21871 89
imp 21868 21872
imp 21873 89
imp 21874 89
imp 1469 21875
imp 21876 89
imp 2137 89
imp 734 513
all 21879
imp 21880 89
imp 377 21881
imp 21882 89
imp 21883 89
imp 512 21884
imp 21885 89
imp 21886 119
imp 21878 21887
all 21888
= 70 730
imp 21890 89
all 21891
imp 21892 89
imp 1602 1470
all 21894
imp 21895 89
imp 1469 21896
imp 21897 89
imp 21898 89
imp 21893 21899
imp 21900 89
imp 1602 387
all 21902
imp 21903 89
imp 373 21904
imp 21905 89
imp 21906 89
imp 734 21907
imp 21908 89
imp 21909 119
imp 21901 21910
all 21911
all 21912
spec 1483 17 2084
spec 21913 5 21914
spec 21889 1 21915
spec 1480 5 21916
mp 386 21917 2084
= 321 127
imp 21919 89
all 21920
imp 21921 89
imp 377 377
imp 254 21923
all 21924
imp 21925 89
imp 21922 21926
imp 21927 89
imp 21928 89
imp 411 21929
imp 21930 89
spec 249 17 2084
mp 21817 21932 2084
subst 315 17 0 21933 2505
spec 263 5 2084
subst 21931 0 17 21934 21935
mp 21877 21918 21936
subst 1106 1 5 21937 2549
= 21849 1
+ 21858 5
+ 21862 17
= 1 21941
= 21941 1
spec 3 5 2084
= 21941 42
= 21862 1
= 21862 2705
refl 21858
law 21948
subst 21947 2219 0 2488 21949
subst 21946 2699 2631 2704 21950
subst 21946 2631 0 2633 21951
refl 21940
law 21953
subst 21945 21858 0 21952 21954
subst 21943 2540 5 21944 21955
subst 21942 21940 5 21956 21954
+ 0 21848
= 21958 2
spec 53 5 2084
refl 12408
law 21961
subst 21959 12407 5 21960 21962
+ 1 21848
= 21849 21964
refl 21857
law 21966
subst 21965 2219 0 2488 21967
subst 21939 12408 2540 21963 21968
subst 21939 2540 5 21944 21969
subst 21939 5 21940 21957 21970
subst 21864 5 1 21938 21971
mp 21860 21861 21972
intro 21973
mp 21855 21856 21974
intro 21975
mp 21846 21847 21976
intro 21977
mp 21834 21835 21978
intro 21979
intro 21980
intro 21981
gen 21982
gen 21983
gen 21984
mp 21821 21822 21985
imp 652 340
+ 474 5
= 21988 127
imp 21989 89
all 21990
imp 21991 89
imp 21992 89
imp 540 21993
imp 21994 89
imp 658 21995
imp 21996 89
imp 21987 21997
imp 21998 89
imp 21999 89
all 22000
imp 339 315
= 350 142
imp 22003 89
all 22004
imp 22005 89
imp 22006 89
imp 349 22007
imp 22008 89
imp 345 22009
imp 22010 89
imp 22002 22011
imp 22012 89
imp 22013 89
all 22014
imp 22015 89
spec 365 5 2084
spec 22016 17 22017
+ 21748 438
= 21747 22019
imp 22020 89
all 22021
imp 22022 89
imp 22023 89
all 22024
imp 22025 89
imp 22026 89
all 22027
imp 22028 89
imp 22029 89
all 22030
imp 22031 89
+ 21765 21549
+ 10788 1008
+ 22034 730
= 22033 22035
imp 22036 89
all 22037
imp 22038 89
imp 22039 89
all 22040
imp 22041 89
imp 22042 89
all 22043
imp 22044 89
imp 22045 89
all 22046
imp 22047 89
= 184 438
imp 22049 89
all 22050
imp 22051 89
imp 22052 21990
imp 22053 89
+ 1498 1488
+ 439 1490
+ 22056 730
= 22055 22057
imp 22058 89
all 22059
imp 22060 89
imp 22061 89
all 22062
imp 22063 89
imp 22064 89
all 22065
imp 22066 89
imp 22067 89
all 22068
imp 373 2175
all 22070
imp 22071 89
imp 725 22072
imp 22073 89
imp 22074 89
imp 403 22075
imp 22076 89
= 25 730
imp 22078 89
all 22079
imp 22080 89
= 128 989
imp 22082 89
all 22083
imp 22084 89
imp 1602 254
imp 377 22086
all 22087
imp 22088 89
imp 734 22089
imp 22090 89
imp 22091 89
imp 373 22092
imp 22093 89
* 1577 17
+ 1520 22095
+ 1523 3825
+ 22097 142
= 22096 22098
imp 22099 89
all 22100
imp 22101 89
imp 22102 89
all 22103
imp 22104 89
imp 22105 89
all 22106
imp 22107 89
imp 22108 89
all 22109
imp 22110 89
imp 22094 22111
imp 22085 22112
= 143 994
imp 22114 89
all 22115
imp 22116 89
imp 22117 21697
all 22118
= 128 1577
imp 22120 89
all 22121
imp 22122 89
imp 22123 1539
all 22124
all 22125
spec 22126 5 2084
spec 22119 142 22127
spec 22113 17 22128
s 730
= 184 22130
imp 22131 89
all 22132
imp 22133 89
= 594 6
imp 22135 89
all 22136
imp 22137 89
imp 22138 136
spec 368 5 2084
spec 22139 438 22140
= 10010 22130
imp 22142 89
all 22143
imp 22144 89
= 594 730
imp 22146 89
all 22147
imp 22148 89
= 10026 5
imp 22150 89
all 22151
imp 22152 89
imp 22153 11057
imp 22149 22154
spec 11070 142 11071
spec 22155 574 22156
mp 22052 22157 2084
mp 22145 22158 2084
mp 22134 22141 22159
mp 22081 22129 22160
imp 2206 89
= 1880 11104
imp 22163 89
all 22164
imp 22165 89
imp 22166 89
all 22167
imp 22168 89
+ 142 1008
= 10851 22170
imp 22171 89
all 22172
imp 22173 89
imp 22174 89
all 22175
imp 22176 89
imp 734 22086
all 22178
imp 22179 89
imp 734 22180
imp 22181 89
imp 22182 89
imp 512 22183
imp 22184 89
imp 22185 22094
imp 22177 22186
imp 998 254
imp 1602 22188
all 22189
imp 22190 89
imp 1602 22191
imp 22192 89
imp 22193 89
imp 734 22194
imp 22195 89
imp 373 22188
all 22197
imp 22198 89
imp 1602 22199
imp 22200 89
imp 22201 89
imp 254 22202
imp 22203 89
imp 22196 22204
imp 10877 22205
all 22206
imp 1581 254
imp 377 22208
all 22209
imp 22210 89
imp 998 22211
imp 22212 89
imp 22213 89
imp 373 22214
imp 22215 89
imp 373 22208
all 22217
imp 22218 89
imp 998 22219
imp 22220 89
imp 22221 89
imp 254 22222
imp 22223 89
imp 22216 22224
imp 10826 22225
all 22226
all 22227
spec 534 142 2084
spec 22228 127 22229
spec 22207 5 22230
spec 22187 17 22231
+ 438 1881
= 1890 22233
imp 22234 89
all 22235
imp 22236 89
imp 22237 89
all 22238
imp 22239 89
= 10907 10771
imp 22241 89
all 22242
imp 22243 89
imp 22244 89
all 22245
imp 22246 89
+ 17 1501
= 22248 22170
imp 22249 89
all 22250
imp 22251 89
imp 22252 89
all 22253
imp 22254 89
imp 22247 22255
+ 17 10788
= 22257 10790
imp 22258 89
all 22259
imp 22260 89
imp 22261 89
all 22262
imp 22263 89
imp 10806 22264
all 22265
spec 494 142 2084
spec 22266 5 22267
spec 22256 127 22268
= 5 127
imp 21538 22270
+ 441 17
= 22272 142
imp 22273 89
all 22274
imp 22275 89
imp 22276 89
imp 22052 22277
imp 22278 89
imp 2828 22279
imp 22280 89
imp 22271 22281
imp 22282 89
= 1 142
imp 2546 22284
= 7 730
imp 22286 89
all 22287
imp 22288 89
+ 1881 5
= 22290 438
imp 22291 89
all 22292
imp 22293 89
imp 22294 89
imp 22289 22295
imp 22296 89
imp 3764 22297
imp 22298 89
imp 22285 22299
imp 22300 89
+ 730 1008
= 22248 22302
imp 22303 89
all 22304
imp 22305 89
imp 22306 89
all 22307
imp 22308 89
imp 22301 22309
imp 339 21564
= 350 730
imp 22312 89
all 22313
imp 22314 89
imp 22315 89
imp 349 22316
imp 22317 89
imp 345 22318
imp 22319 89
imp 22311 22320
imp 22321 89
+ 989 321
= 422 22323
imp 22324 89
all 22325
imp 22326 89
imp 22327 89
all 22328
imp 22329 89
imp 22322 22330
all 22331
spec 650 127 2084
spec 22332 142 22333
spec 22310 5 22334
mp 22283 22335 2084
mp 22240 22269 22336
mp 22169 22232 22337
imp 734 254
imp 1602 22339
all 22340
imp 22341 89
imp 512 22342
imp 22343 89
imp 22344 89
imp 734 22345
imp 22346 89
imp 22347 22185
imp 998 378
all 22349
imp 22350 89
imp 254 22351
imp 22352 89
imp 22353 89
imp 1602 22354
imp 22355 89
imp 22356 22204
all 22357
spec 398 142 2084
spec 22358 127 22359
spec 22348 17 22360
mp 743 22361 2084
mp 22162 22338 22362
mp 22077 22161 22363
* 1577 127
+ 22365 1488
+ 10817 1490
+ 22367 989
= 22366 22368
imp 22369 89
all 22370
imp 22371 89
imp 22372 89
all 22373
imp 22374 89
imp 22375 89
all 22376
imp 22377 89
imp 22378 89
all 22379
imp 22380 89
* 1916 127
+ 22382 22095
* 1916 5
+ 22384 3825
+ 22385 994
= 22383 22386
imp 22387 89
all 22388
imp 22389 89
imp 22390 89
all 22391
imp 22392 89
imp 22393 89
all 22394
imp 22395 89
imp 22396 89
all 22397
imp 22398 89
* 3735 127
* 1916 17
+ 22400 22401
* 3735 5
* 1916 1
+ 22403 22404
+ 22405 1577
= 22402 22406
imp 22407 89
all 22408
imp 22409 89
imp 22410 89
all 22411
imp 22412 89
imp 22413 89
all 22414
imp 22415 89
imp 22416 89
all 22417
imp 22418 89
* 3784 127
* 3735 17
+ 22420 22421
* 3784 5
* 3735 1
+ 22423 22424
+ 22425 1916
= 22422 22426
imp 22427 89
all 22428
imp 22429 89
imp 22430 89
all 22431
imp 22432 89
imp 22433 89
all 22434
imp 22435 89
imp 22436 89
all 22437
imp 22438 89
+ 438 2441
* 3735 22440
+ 22441 22401
= 22442 22406
imp 22443 89
all 22444
imp 22445 89
imp 22446 89
all 22447
imp 22448 89
imp 22449 89
all 22450
imp 22451 89
spec 22437 483 2084
+ 142 1520
* 1916 22454
* 1577 438
+ 22455 22456
= 22457 22386
imp 22458 89
all 22459
imp 22460 89
imp 22461 89
all 22462
imp 22463 89
spec 22450 127 2084
+ 127 1521
* 1577 22466
+ 22467 7551
+ 5 1006
* 1577 22469
+ 22470 1490
+ 22471 989
= 22468 22472
imp 22473 89
all 22474
imp 22475 89
+ 1 599
spec 22462 22477 2084
* 994 483
+ 22479 1496
* 994 22477
+ 22481 1501
+ 22482 730
= 22480 22483
spec 22474 5 2084
+ 7551 438
= 22486 989
+ 22456 730
= 22488 994
+ 7014 22365
+ 3814 3825
+ 22491 989
= 22490 22492
+ 1 1006
* 1577 22494
+ 22495 1488
+ 22496 989
= 22468 22497
imp 22493 22498
imp 22489 22499
* 1916 730
+ 22501 989
= 22502 1577
* 989 438
+ 22504 4223
+ 1501 22404
+ 22506 994
= 22505 22507
* 1916 11486
+ 22509 22456
+ 1 4083
* 1916 22511
+ 22512 10817
+ 22513 994
= 22510 22514
imp 22508 22515
imp 22503 22516
all 22517
* 3735 989
+ 22519 994
= 22520 1916
* 994 730
+ 22522 22421
+ 10788 22424
+ 22524 1577
= 22523 22525
* 3735 22248
+ 22527 22501
+ 1 4120
* 3735 22529
+ 22530 22384
+ 22531 1577
= 22528 22532
imp 22526 22533
imp 22521 22534
all 22535
all 22536
* 3784 994
+ 22538 1577
= 22539 3735
* 3784 17
+ 22365 22541
* 3784 1
+ 10817 22543
+ 22544 1916
= 22542 22545
* 3784 22257
+ 22547 22400
+ 1 21765
* 3784 22549
+ 22550 22403
+ 22551 1916
= 22548 22552
imp 22546 22553
imp 22540 22554
all 22555
all 22556
all 22557
* 3834 1577
+ 22559 142
= 22560 3784
* 3834 17
+ 599 22562
* 3834 1
+ 472 22564
+ 22565 3735
= 22563 22566
+ 17 10817
* 3834 22568
+ 22569 22420
+ 1 22365
* 3834 22571
+ 22572 22423
+ 22573 3735
= 22570 22574
imp 22567 22575
imp 22561 22576
all 22577
all 22578
all 22579
all 22580
* 3885 438
+ 22582 142
= 22583 3834
* 3885 17
+ 599 22585
* 3885 1
+ 472 22587
+ 22588 3784
= 22586 22589
* 3885 1494
* 3834 127
+ 22591 22592
* 3885 1499
* 3834 5
+ 22594 22595
+ 22596 3784
= 22593 22597
imp 22590 22598
imp 22584 22599
all 22600
all 22601
all 22602
all 22603
all 22604
* 3929 438
+ 22606 142
= 22607 3885
* 3929 17
+ 599 22609
* 3929 1
+ 472 22611
+ 22612 730
= 22610 22613
* 3929 1494
* 3885 127
+ 22615 22616
* 3929 1499
* 3885 5
+ 22618 22619
+ 22620 730
= 22617 22621
imp 22614 22622
imp 22608 22623
all 22624
all 22625
all 22626
all 22627
all 22628
all 22629
* 3959 438
+ 22631 142
= 22632 989
* 3959 17
+ 599 22634
* 3959 1
+ 472 22636
+ 22637 730
= 22635 22638
* 3959 1494
+ 22640 1496
* 3959 1499
+ 22642 1501
+ 22643 730
= 22641 22644
imp 22639 22645
imp 22633 22646
all 22647
all 22648
all 22649
all 22650
all 22651
all 22652
all 22653
spec 1514 994 2084
spec 22654 989 22655
spec 22630 730 22656
spec 22605 142 22657
spec 22581 438 22658
spec 22558 127 22659
spec 22537 17 22660
spec 22518 5 22661
spec 22500 1 22662
mp 22487 22663 2084
mp 22058 22664 2084
mp 22484 22485 22665
intro 22666
mp 22476 22478 22667
intro 22668
mp 22464 22465 22669
intro 22670
mp 22452 22453 22671
intro 22672
mp 22439 2084 22673
intro 22674
gen 22675
mp 22060 2084 22676
intro 22677
dne 22678
mp 22419 2084 22679
intro 22680
gen 22681
mp 22063 2084 22682
intro 22683
dne 22684
mp 22399 2084 22685
intro 22686
gen 22687
mp 22066 2084 22688
intro 22689
dne 22690
mp 22381 2084 22691
intro 22692
gen 22693
mp 22069 22364 22694
intro 22695
dne 22696
intro 22697
mp 22052 2084 2084
mp 21989 22699 2084
intro 22700
mp 22054 22698 22701
mp 22048 2084 22702
intro 22703
gen 22704
mp 21991 2084 22705
intro 22706
dne 22707
intro 22708
mp 21992 2084 2084
intro 22710
intro 22711
mp 21994 2084 22712
intro 22713
dne 22714
mp 21992 22709 22715
intro 22716
mp 540 2084 2084
intro 22718
intro 22719
mp 21994 2084 22720
intro 22721
dne 22722
mp 540 22717 22723
intro 22724
mp 21996 2084 2084
intro 22726
intro 22727
mp 21998 2084 22728
intro 22729
dne 22730
= 0 127
imp 22732 89
= 2 142
imp 22734 89
all 22735
imp 22736 89
spec 4018 127 4019
spec 112 127 2084
mp 22737 22738 22739
subst 206 0 127 2084 4045
mp 652 2084 22741
intro 22742
mp 22733 22740 22743
mp 658 22731 22744
mp 21995 22725 22745
mp 22032 2084 22746
intro 22747
gen 22748
mp 22001 22018 22749
intro 22750
dne 22751
mp 1538 2084 22752
intro 22753
subst 21931 0 17 2506 21935
mp 21877 21918 22755
subst 1106 1 5 22756 2549
subst 21864 5 1 22757 21971
mp 21860 21861 22758
intro 22759
mp 21855 21856 22760
intro 22761
mp 21846 21847 22762
intro 22763
mp 21834 21835 22764
intro 22765
mp 1538 2084 22766
intro 22767
mp 716 22754 22768
intro 22769
dne 22770
intro 22771
intro 22772
gen 22773
gen 22774
gen 22775
intro 22776
gen 22777
mp 21813 21986 22778
mp 1544 21803 22779
intro 22780
+ 127 3814
* 1577 22782
+ 22783 5304
+ 5 7014
* 1577 22785
+ 22786 2696
+ 22787 989
= 22784 22788
= 1 994
* 1577 730
+ 22791 438
= 1 22792
refl 1486
law 22794
subst 22793 1486 989 2084 22795
refl 989
law 22797
subst 22790 989 1486 22796 22798
* 22792 142
+ 22783 22800
= 22801 1
* 1485 150
+ 1489 22803
* 1486 5
+ 1500 22805
+ 22806 730
+ 1006 22365
* 22791 148
+ 22808 22809
= 22810 1
+ 1492 22803
+ 1521 10817
+ 22813 989
+ 22814 22809
= 22815 1
* 1 994
* 438 994
* 5 22818
* 127 22818
+ 22820 730
+ 22819 22821
+ 2965 22822
+ 22817 22823
* 22792 17
+ 22786 22825
+ 22826 989
= 1 22827
= 22827 1
+ 22819 22820
+ 2965 22830
+ 22817 22831
+ 22832 730
* 5 1577
* 730 1577
* 17 22835
* 142 22835
+ 22836 22837
+ 744 22838
+ 22834 22839
+ 22840 989
= 22841 1
+ 22831 730
+ 22817 22843
+ 22839 989
+ 22834 22845
+ 22834 1
= 22846 22847
= 22845 1
+ 22830 730
+ 2965 22850
+ 22838 989
+ 744 22852
+ 744 1
= 22853 22854
+ 22838 1
+ 22837 1
+ 22836 22857
= 22856 22858
* 989 1916
* 127 22860
+ 22861 5
+ 22862 1
+ 22861 8
= 22863 22864
all 22865
spec 23 22819 2084
spec 22866 22820 22867
spec 22859 730 22868
refl 22851
law 22870
subst 22855 22850 22822 22869 22871
+ 22839 1
+ 744 22856
= 22873 22874
* 127 730
+ 22876 5
+ 22877 1
+ 22876 8
= 22878 22879
all 22880
spec 23 2965 2084
spec 22881 22830 22882
spec 22875 730 22883
subst 22849 22851 22823 22872 22884
refl 22844
law 22886
subst 22848 22843 22823 22885 22887
+ 22840 1
+ 22834 22873
= 22889 22890
* 17 1916
+ 22892 5
+ 22893 1
+ 22892 8
= 22894 22895
all 22896
spec 23 22817 2084
spec 22897 22831 22898
spec 22891 730 22899
subst 22842 22844 22824 22888 22900
= 22827 10023
= 22826 1
+ 22817 22820
+ 2965 22819
+ 22904 22905
+ 22834 22837
+ 744 22836
+ 22907 22908
= 22909 1
+ 22820 22905
+ 22817 22911
+ 22837 22908
+ 22834 22913
= 22914 22847
= 22913 1
+ 22820 22819
+ 2965 22917
+ 22837 22836
+ 744 22919
= 22920 22854
+ 1 22837
= 22857 22922
spec 15 22820 2084
spec 22923 22819 22924
refl 22918
law 22926
subst 22921 22917 22830 22925 22927
+ 22837 22854
+ 744 22857
= 22929 22930
* 438 22860
+ 22932 8
+ 22932 1
+ 5 22934
= 22933 22935
all 22936
spec 34 22820 2084
spec 22937 2965 22938
spec 22931 22819 22939
subst 22916 22918 22831 22928 22940
refl 22912
law 22942
subst 22915 22911 22831 22941 22943
+ 22907 1
+ 22834 22857
= 22945 22946
spec 22897 22820 22898
spec 22947 22905 22948
subst 22910 22912 22832 22944 22949
+ 22904 22805
+ 22907 22825
= 22952 22945
= 22825 1
+ 142 22818
* 22955 5
+ 438 22835
* 22957 17
= 22958 1
* 22818 5
+ 472 22960
* 22835 17
+ 1521 22962
= 22963 1
+ 2965 22960
+ 744 22962
= 22966 22854
= 22962 1
* 5 994
* 438 22969
* 17 1577
* 730 22971
= 22972 1
* 11661 994
* 4169 1
* 17 1881
= 22975 22976
spec 2925 438 2926
spec 22977 994 22978
* 439 994
* 3814 1577
* 1 1577
= 22981 22982
refl 22980
law 22984
subst 22983 439 11661 11679 22985
= 1 22981
* 730 70
= 21541 22988
spec 5486 5 5487
spec 22989 994 22990
subst 22987 22980 22970 22991 22985
subst 22973 22980 22974 22986 22992
subst 22973 22974 22819 22979 22993
* 438 10788
* 730 22095
= 22996 1881
= 3825 22982
spec 66 994 2084
spec 22998 5 22999
refl 22995
law 23001
subst 22997 10788 22969 23000 23002
* 22835 1
* 730 3825
= 23004 23005
spec 5486 994 5487
spec 23006 5 23007
subst 22968 22995 22970 23003 23008
subst 22968 22970 22819 22994 23009
refl 22965
law 23011
subst 22967 22960 22819 23010 23012
+ 1 22962
= 22963 23014
refl 22961
law 23016
subst 23015 472 2965 2999 23017
subst 22964 22965 22905 23013 23018
* 22957 1
+ 441 23004
= 23020 23021
+ 730 5
* 23023 1
+ 1881 59
= 23024 23025
all 23026
spec 80 142 2084
spec 23027 22818 23028
spec 23022 5 23029
subst 22959 22961 22905 23019 23030
= 22825 2696
= 22792 1
+ 22818 142
+ 22835 1
+ 1 22835
= 23035 23036
spec 15 22818 2084
spec 23037 142 23038
= 22792 11674
spec 22998 438 22999
subst 23040 1485 22818 23041 22795
subst 23033 23034 22955 23039 23042
refl 22805
law 23044
subst 23032 1486 22955 23043 23045
subst 22954 22956 22905 23031 23046
refl 22951
law 23048
subst 22953 22805 22905 23047 23049
+ 1 22825
= 22826 23051
= 22786 1
+ 1 3146
* 994 23054
+ 5 7030
* 1577 23056
= 23057 1
* 994 3146
+ 1490 23059
* 1577 7030
+ 10817 23061
= 23062 1
+ 22817 23059
+ 22834 23061
= 23065 22847
= 23061 1
* 127 1485
* 142 22791
= 23069 474
refl 23068
law 23071
subst 23070 1485 22818 23041 23072
* 127 994
* 23074 438
* 142 1577
* 23076 1
* 142 3825
= 23077 23078
spec 3307 994 3308
spec 23079 438 23080
* 21765 438
* 1577 142
* 23083 730
= 23084 5471
spec 22998 127 22999
refl 23082
law 23087
subst 23085 21765 23074 23086 23088
= 1 23084
* 23083 1
* 1577 474
= 23091 23092
* 22384 1
* 1916 59
= 23094 23095
all 23096
spec 86 994 2084
spec 23097 127 23098
spec 23093 438 23099
subst 23090 23082 23059 23100 23088
subst 23067 23082 23075 23089 23101
subst 23067 23075 23068 23081 23102
subst 23067 23068 22820 23073 23103
refl 23064
law 23105
subst 23066 23059 22820 23104 23106
+ 1 23061
= 23062 23108
spec 22998 1 22999
refl 23060
law 23111
subst 23109 1490 22817 23110 23112
subst 23063 23064 22904 23107 23113
* 1577 8
+ 10817 3825
= 23115 23116
* 1916 8
+ 22384 22404
= 23118 23119
all 23120
spec 74 994 2084
spec 23121 1 23122
spec 23117 3146 23123
subst 23058 23060 22904 23114 23124
= 22786 3825
= 22785 8
spec 5473 127 5474
refl 1499
law 23129
subst 23127 1498 3146 23128 23130
refl 1500
law 23132
subst 23126 1499 23054 23131 23133
subst 23053 23055 22904 23125 23134
refl 22806
law 23136
subst 23052 1500 22904 23135 23137
subst 22903 22951 22906 23050 23138
subst 22903 22906 22832 22950 23139
refl 22807
law 23141
subst 22902 22806 22832 23140 23142
subst 22829 22833 22824 22901 23143
subst 22828 22807 22824 23144 23142
+ 2965 730
+ 22817 23146
+ 23147 22830
+ 744 989
+ 22834 23149
+ 23150 22838
= 23151 1
+ 23146 22830
+ 22817 23153
+ 23149 22838
+ 22834 23155
= 23156 22847
= 23155 1
+ 730 22830
+ 2965 23159
+ 989 22838
+ 744 23161
= 23162 22854
= 23161 1
+ 730 22820
+ 22819 23165
+ 989 22837
+ 22836 23167
+ 22836 1
= 23168 23169
= 10030 10023
spec 15 730 2084
spec 23171 22820 23172
refl 23166
law 23174
subst 23170 23165 22821 23173 23175
+ 989 23169
+ 22836 10030
= 23177 23178
all 10142
spec 34 730 2084
spec 23180 22819 23181
spec 23179 22820 23182
subst 23164 23166 22822 23176 23183
refl 23160
law 23185
subst 23163 23159 22822 23184 23186
+ 23149 1
+ 744 10030
= 23188 23189
spec 22881 730 22882
spec 23190 22830 23191
subst 23158 23160 22823 23187 23192
refl 23154
law 23194
subst 23157 23153 22823 23193 23195
+ 23150 1
+ 22834 23188
= 23197 23198
spec 22897 23146 22898
spec 23199 22830 23200
subst 23152 23154 22824 23196 23201
+ 23147 22803
+ 23150 22809
= 23204 23197
= 22809 1
* 22818 1850
* 22835 1803
= 23208 1
* 22818 127
+ 22960 23210
* 22835 142
+ 22962 23212
= 23213 1
+ 22819 23210
+ 22836 23212
= 23216 23169
= 23212 1
* 438 23074
* 730 23076
= 23220 1
* 3146 994
* 7030 1
* 142 1881
= 23223 23224
spec 3307 438 3308
spec 23225 994 23226
* 1498 994
* 7014 1577
= 23229 22982
refl 23228
law 23231
subst 23230 1498 3146 23128 23232
= 1 23229
* 7014 1
* 730 474
= 23235 23236
spec 5486 127 5487
spec 23237 994 23238
subst 23234 23228 23219 23239 23232
subst 23221 23228 23222 23233 23240
subst 23221 23222 22820 23227 23241
* 438 21765
* 730 23083
= 23244 1881
refl 23243
law 23246
subst 23245 21765 23074 23086 23247
spec 23006 127 23007
subst 23218 23243 23219 23248 23249
subst 23218 23219 22820 23242 23250
refl 23215
law 23252
subst 23217 23210 22820 23251 23253
+ 1 23212
= 23213 23255
refl 23211
law 23257
subst 23256 22960 22819 23010 23258
subst 23214 23215 22830 23254 23259
* 22835 25
+ 22962 23004
= 23261 23262
* 22860 8
* 22860 5
* 22860 1
+ 23265 23266
= 23264 23267
all 23268
spec 74 22818 2084
spec 23269 5 23270
spec 23263 127 23271
subst 23209 23211 22830 23260 23272
* 22818 150
* 22835 148
= 23275 23004
refl 23274
law 23277
subst 23276 150 1850 14740 23278
* 1 148
= 22809 23280
refl 22803
law 23282
subst 23281 1485 22818 23041 23283
subst 23206 23274 23207 23279 23284
subst 23206 23207 22830 23273 23285
refl 23203
law 23287
subst 23205 22803 22830 23286 23288
+ 1 22809
= 22815 23290
= 22814 1
+ 22817 2965
+ 23293 730
+ 22834 744
+ 23295 1
+ 22834 22854
= 23296 23297
spec 22897 2965 22898
spec 23298 730 23299
= 22814 10023
= 22813 1
+ 2965 22817
+ 1 744
= 22854 23304
spec 15 2965 2084
spec 23305 22817 23306
+ 2965 1490
+ 744 10817
= 23309 22854
refl 23308
law 23311
subst 23310 1490 22817 23110 23312
+ 1 10817
= 22813 23314
refl 1491
law 23316
subst 23315 472 2965 2999 23317
subst 23302 23308 23303 23313 23318
subst 23302 23303 23293 23307 23319
refl 1492
law 23321
subst 23301 1491 23293 23320 23322
subst 23292 23294 23147 23300 23323
refl 22812
law 23325
subst 23291 1492 23147 23324 23326
subst 22816 23203 23148 23289 23327
subst 22816 23148 22824 23202 23328
subst 22816 22824 22807 23145 23329
= 22810 23290
refl 22804
law 23332
subst 23331 1489 1492 2084 23333
subst 22811 22812 22807 23330 23334
+ 3279 22820
+ 6992 23336
+ 22819 23337
= 1 22810
+ 6992 3279
+ 23340 22830
* 127 1577
+ 23342 1023
+ 23343 22838
= 23344 1
+ 22819 23336
+ 6992 23346
+ 23342 23169
+ 23342 1
+ 22836 23349
= 23348 23350
+ 4236 8
+ 4236 1
+ 5 23353
= 23352 23354
all 23355
spec 34 6992 2084
spec 23356 22819 23357
spec 23351 23336 23358
+ 3279 22830
+ 6992 23360
+ 1023 22838
+ 23342 23362
= 23363 23349
+ 1023 23169
+ 1023 1
+ 22836 23366
= 23365 23367
+ 4095 8
+ 5 5578
= 23369 23370
all 23371
spec 34 3279 2084
spec 23372 22819 23373
spec 23368 22820 23374
refl 23361
law 23376
subst 23364 23360 23346 23375 23377
+ 23343 1
+ 23342 23366
= 23379 23380
+ 4236 5
+ 23382 1
= 23383 23352
all 23384
spec 23 6992 2084
spec 23385 3279 23386
spec 23381 22830 23387
subst 23345 23361 23347 23378 23388
subst 23345 23347 23338 23359 23389
+ 23340 22803
+ 23343 22809
= 23392 23379
refl 23391
law 23394
subst 23393 22803 22830 23286 23395
= 22808 1
+ 3279 6992
+ 1 1023
= 23366 23399
spec 15 3279 2084
spec 23400 6992 23401
+ 3279 1488
+ 1023 22365
= 23404 23366
spec 22998 17 22999
refl 23403
law 23407
subst 23405 1488 6992 23406 23408
= 22808 22571
refl 1489
law 23411
subst 23410 599 3279 3314 23412
subst 23397 23403 23398 23409 23413
subst 23397 23398 23340 23402 23414
subst 23331 1489 23340 23415 23333
subst 22811 23391 23341 23396 23416
subst 22811 23341 23338 23390 23417
subst 23339 22804 23338 23418 23333
+ 22819 6992
+ 23420 23336
+ 22836 23342
+ 23422 1
= 23423 23350
spec 22866 6992 22867
spec 23424 23336 23425
* 1486 127
+ 23420 23427
+ 23422 22800
= 23429 23423
= 22800 1
* 22955 127
* 22957 142
= 23433 1
+ 599 23210
+ 1006 23212
= 23436 1
+ 3279 23210
+ 1023 23212
= 23439 23366
refl 23438
law 23441
subst 23440 23210 22820 23251 23442
= 23436 23255
refl 23435
law 23445
subst 23444 599 3279 3314 23446
subst 23437 23438 23336 23443 23447
spec 23022 127 23029
subst 23434 23435 23336 23448 23449
= 22800 5304
refl 23427
law 23452
subst 23451 1486 22955 23043 23453
subst 23431 23432 23336 23450 23454
refl 23428
law 23456
subst 23430 23427 23336 23455 23457
+ 1 22800
= 22801 23459
= 22783 1
+ 11661 17
* 994 23462
+ 4169 127
* 1577 23464
= 23465 1
* 994 11661
+ 23467 1488
* 1577 4169
+ 23469 22365
= 23470 1
+ 22819 1488
+ 22836 22365
= 23473 23169
refl 23472
law 23475
subst 23474 1488 6992 23406 23476
= 23470 22571
= 23469 1
* 5 1485
* 17 22791
= 23481 70
refl 23480
law 23483
subst 23482 1485 22818 23041 23484
* 22969 438
* 22971 1
* 17 3825
= 23487 23488
spec 2925 994 2926
spec 23489 438 23490
* 10788 438
* 22095 730
= 23493 5471
refl 23492
law 23495
subst 23494 10788 22969 23000 23496
= 1 23493
* 22095 1
* 1577 70
= 23499 23500
spec 23097 5 23098
spec 23501 438 23502
subst 23498 23492 23467 23503 23496
subst 23479 23492 23486 23497 23504
subst 23479 23486 23480 23491 23505
subst 23479 23480 22819 23485 23506
refl 23468
law 23508
subst 23478 23467 22819 23507 23509
subst 23471 23472 23420 23477 23510
* 1577 11666
+ 23469 3825
= 23512 23513
spec 23121 11661 23122
spec 23514 17 23515
subst 23466 23468 23420 23511 23516
= 22783 3825
= 22782 1
+ 17 11661
spec 10293 11661 10294
= 22782 128
refl 1494
law 23523
subst 23522 439 11661 11679 23524
subst 23519 23520 23462 23521 23525
refl 1495
law 23527
subst 23518 1494 23462 23526 23528
subst 23461 23463 23420 23517 23529
+ 1495 23427
refl 23531
law 23532
subst 23460 1495 23420 23530 23533
subst 22802 23428 23421 23458 23534
subst 22802 23421 23338 23426 23535
subst 22802 23338 22804 23419 23536
subst 22802 22804 22807 23335 23537
subst 22789 1486 989 22799 23538
intro 23539
intro 23540
gen 23541
gen 23542
gen 23543
gen 23544
gen 23545
gen 23546
gen 23547
gen 23548
gen 23549
mp 1515 22781 23550
intro 23551
imp 373 615
imp 411 23553
spec 1460 5 2084
spec 23554 1 23555
mp 679 2084 2084
intro 23557
intro 23558
mp 681 2084 23559
intro 23560
dne 23561
mp 676 2084 2084
intro 23563
intro 23564
mp 678 23562 23565
intro 23566
dne 23567
spec 675 5 23568
mp 1465 2084 2084
intro 23570
intro 23571
mp 1477 2084 23572
intro 23573
dne 23574
mp 1465 23569 23575
mp 1475 2084 2084
intro 23577
intro 23578
mp 1477 2084 23579
intro 23580
dne 23581
mp 1474 23582 2170
intro 23583
dne 23584
mp 1469 23576 23585
mp 434 23556 23586
mp 1472 2084 2084
intro 23588
intro 23589
mp 1474 23582 23590
intro 23591
dne 23592
spec 1471 1 23593
mp 377 2084 2084
intro 23595
intro 23596
mp 681 2084 23597
intro 23598
dne 23599
mp 377 23594 23600
mp 678 23562 4036
intro 23602
dne 23603
mp 373 23601 23604
mp 254 23587 23605
intro 23606
intro 23607
gen 23608
gen 23609
gen 23610
gen 23611
mp 1484 23552 23612
intro 23613
imp 207 136
imp 411 23615
spec 1072 5 2084
spec 23616 1 23617
mp 434 23618 2084
mp 207 23619 2084
mp 123 11024 23620
spec 1072 1 2084
spec 1071 5 23622
mp 254 23623 2084
mp 886 23624 2084
mp 219 23621 23625
mp 119 2084 23626
intro 23627
subst 119 0 5 2529 2084
intro 23629
= 48 17
imp 23631 89
all 23632
imp 23633 89
spec 1078 5 2084
subst 373 1 0 2084 2084
mp 23634 23635 23636
mp 339 23630 23637
subst 1106 1 5 23638 2549
mp 119 2084 23639
intro 23640
mp 207 23628 23641
intro 23642
dne 23643
mp 119 2084 23644
intro 23645
subst 615 0 1 2550 2084
intro 23647
spec 1078 1 2084
subst 254 5 0 2084 2084
mp 1077 23649 23650
mp 206 23648 23651
mp 119 2084 23652
intro 23653
mp 886 23646 23654
intro 23655
dne 23656
intro 23657
intro 23658
gen 23659
gen 23660
mp 1461 23614 23661
intro 23662
= 1081 51
= 51 1081
spec 8599 1081 8600
+ 830 51
= 23667 1081
spec 1088 51 2084
= 23667 1
= 23667 9596
refl 23667
law 23672
subst 23671 830 2018 8621 23673
subst 23670 8812 8778 8824 23674
subst 23670 8778 1081 12452 23675
mp 23668 23669 23676
intro 23677
mp 1090 23666 23678
subst 1095 1081 51 2084 9003
mp 23665 23679 23680
intro 23681
spec 1350 1081 2084
mp 1398 23683 2084
mp 1403 23684 2084
mp 1408 23685 2084
mp 23664 23682 23686
intro 23687
imp 7617 8248
imp 6989 23689
imp 7453 23690
imp 4265 23691
imp 4085 23692
imp 4084 23693
imp 1101 23694
imp 7626 1408
imp 1398 23696
imp 7534 23697
imp 99 23698
imp 1007 23699
imp 4121 23700
imp 1101 23701
all 23702
= 1394 1928
imp 23704 89
all 23705
imp 23706 89
imp 7636 1408
imp 23707 23708
imp 7725 23709
imp 99 23710
imp 4152 23711
imp 4151 23712
imp 1101 23713
all 23714
all 23715
imp 7647 1408
imp 1403 23717
imp 7748 23718
imp 99 23719
imp 980 23720
imp 4192 23721
imp 1101 23722
all 23723
all 23724
all 23725
imp 7657 1408
imp 1403 23727
imp 7772 23728
imp 99 23729
imp 980 23730
imp 4224 23731
imp 1101 23732
all 23733
all 23734
all 23735
all 23736
imp 1044 1408
imp 1403 23738
imp 1398 23739
imp 99 23740
imp 980 23741
imp 1007 23742
imp 1101 23743
all 23744
all 23745
all 23746
all 23747
all 23748
spec 1061 1081 2084
spec 23749 438 23750
spec 23737 142 23751
spec 23726 127 23752
spec 23716 17 23753
spec 23703 5 23754
spec 23695 1 23755
mp 1101 23756 2084
mp 1007 23757 2084
mp 980 23758 2084
mp 99 23759 2084
mp 1398 23760 2084
mp 1403 23761 2084
mp 1044 23762 2084
mp 1408 23688 23763
intro 23764
imp 7617 6989
imp 1429 23766
imp 7453 23767
imp 7688 23768
imp 7509 23769
imp 4265 23770
imp 4085 23771
imp 4084 23772
imp 7626 1398
imp 1429 23774
imp 7534 23775
imp 7699 23776
imp 7528 23777
imp 99 23778
imp 1007 23779
imp 4121 23780
all 23781
imp 7636 23707
imp 1429 23783
imp 7725 23784
imp 7721 23785
imp 7710 23786
imp 99 23787
imp 4152 23788
imp 4151 23789
all 23790
all 23791
imp 7647 1403
imp 1429 23793
imp 7748 23794
imp 7744 23795
imp 7737 23796
imp 99 23797
imp 980 23798
imp 4192 23799
all 23800
all 23801
all 23802
imp 7657 1403
imp 1429 23804
imp 7772 23805
imp 7768 23806
imp 7761 23807
imp 99 23808
imp 980 23809
imp 4224 23810
all 23811
all 23812
all 23813
all 23814
spec 1442 438 2084
spec 23815 142 23816
spec 23803 127 23817
spec 23792 17 23818
spec 23782 5 23819
spec 23773 1 23820
mp 1007 23821 2084
mp 980 23822 2084
mp 99 23823 2084
mp 1393 23824 2084
mp 1351 23825 2084
mp 1398 23826 2084
mp 1429 23827 2084
mp 1044 23828 2084
mp 1403 23765 23829
intro 23830
intro 23831
intro 23832
intro 23833
intro 23834
intro 23835
intro 23836
intro 23837
gen 23838
gen 23839
gen 23840
gen 23841
gen 23842
gen 23843
mp 1457 23663 23844
intro 23845
= 59 11243
imp 23847 89
all 23848
imp 23849 89
= 59 1805
imp 23851 89
all 23852
imp 23853 89
imp 23854 770
imp 23850 23855
all 23856
= 1394 11229
imp 23858 89
all 23859
imp 23860 89
imp 23861 89
= 754 0
= 3279 0
= 4283 0
= 10026 0
imp 23866 89
= 1394 11243
imp 23868 89
all 23869
imp 23870 89
imp 23871 89
= 1394 1805
imp 23873 89
all 23874
imp 23875 89
imp 23876 89
= 59 11259
imp 23878 89
all 23879
imp 23880 89
= 59 11229
imp 23882 89
all 23883
imp 23884 89
imp 23885 770
imp 23881 23886
all 23887
+ 599 3279
* 23889 142
+ 5284 23890
+ 23891 4318
+ 23892 7497
* 23889 127
+ 23894 6690
+ 23895 4288
+ 23896 7492
= 23893 23897
imp 23898 89
imp 23888 23899
imp 8496 23900
imp 23877 23901
imp 23872 23902
imp 23867 23903
imp 7477 23904
imp 23865 23905
imp 23864 23906
= 1023 0
= 1394 11259
imp 23909 89
all 23910
imp 23911 89
imp 23912 89
+ 730 989
= 59 23914
imp 23915 89
all 23916
imp 23917 89
imp 23850 770
imp 23918 23919
all 23920
+ 1006 1023
* 23922 438
+ 5449 23923
+ 23924 1368
+ 23925 871
* 23922 142
+ 23927 6804
+ 23928 1378
+ 23929 868
= 23926 23930
imp 23931 89
imp 23921 23932
imp 1408 23933
imp 23862 23934
imp 23913 23935
imp 246 23936
imp 99 23937
imp 23863 23938
imp 23908 23939
all 23940
= 4095 0
= 1394 23914
imp 23943 89
all 23944
imp 23945 89
imp 23946 89
+ 989 994
= 59 23948
imp 23949 89
all 23950
imp 23951 89
imp 23952 1409
all 23953
+ 4083 4095
* 23955 730
+ 5451 23956
+ 23957 1033
+ 23958 871
* 23955 438
+ 23960 6805
+ 23961 1041
+ 23962 868
= 23959 23963
imp 23964 89
imp 23954 23965
imp 1408 23966
imp 1404 23967
imp 23947 23968
imp 246 23969
imp 99 23970
imp 980 23971
imp 23942 23972
all 23973
all 23974
= 4132 0
= 1394 23948
imp 23977 89
all 23978
imp 23979 89
imp 23980 89
+ 994 1577
= 59 23982
imp 23983 89
all 23984
imp 23985 89
imp 23986 1409
all 23987
+ 2414 2453
* 23989 730
+ 4120 4132
* 23991 989
+ 23990 23992
+ 23993 1033
+ 23994 871
* 23991 730
* 23989 989
+ 23996 23997
+ 23998 1041
+ 23999 868
= 23995 24000
imp 24001 89
imp 23988 24002
imp 1408 24003
imp 1404 24004
imp 23981 24005
imp 246 24006
imp 99 24007
imp 980 24008
imp 23976 24009
all 24010
all 24011
all 24012
+ 994 438
= 1394 24014
imp 24015 89
all 24016
imp 24017 89
imp 24018 89
imp 2450 1409
all 24020
+ 2460 871
+ 2465 868
= 24022 24023
imp 24024 89
imp 24021 24025
imp 1408 24026
imp 1404 24027
imp 24019 24028
imp 246 24029
imp 99 24030
imp 980 24031
imp 2442 24032
all 24033
all 24034
all 24035
all 24036
spec 1428 17 2084
spec 24037 127 24038
spec 24013 1 24039
spec 23975 5 24040
spec 23941 438 24041
spec 23907 142 24042
= 5304 0
imp 2503 24044
spec 978 127 2084
spec 24045 17 24046
mp 980 24047 2084
mp 23863 24043 24048
mp 976 24049 4270
mp 1007 24050 2084
mp 1393 24051 2084
subst 1650 856 1805 12294 2084
mp 23862 24052 24053
subst 1650 8 13 4280 2084
mp 12254 24054 24055
mp 1398 24056 2084
imp 23881 771
all 24058
imp 254 7064
all 24060
subst 24061 856 1805 12294 2084
subst 24059 8 13 4280 24062
mp 23857 24057 24063
+ 863 1028
* 24065 1
+ 70 2696
* 24067 17
+ 24066 24068
+ 23891 24069
+ 24070 4108
* 24067 1
* 24065 17
+ 24072 24073
+ 23895 24074
+ 24075 4098
= 24071 24076
imp 7617 24077
+ 23924 1373
+ 24079 4140
+ 23928 1381
+ 24081 4135
= 24080 24082
imp 7626 24083
all 24084
+ 1028 2414
* 24086 17
+ 3814 4169
* 24088 730
+ 24087 24089
+ 24090 1373
+ 24091 4177
* 24088 17
* 24086 730
+ 24093 24094
+ 24095 1381
+ 24096 4166
= 24092 24097
imp 7636 24098
all 24099
all 24100
+ 1374 4211
+ 1382 4206
= 24102 24103
imp 7647 24104
all 24105
all 24106
all 24107
+ 1374 4244
+ 1382 4239
= 24109 24110
imp 7657 24111
all 24112
all 24113
all 24114
all 24115
spec 1390 438 2084
spec 24116 142 24117
spec 24108 127 24118
spec 24101 17 24119
spec 24085 5 24120
spec 24078 1 24121
mp 1044 24122 2084
mp 1384 24064 24123
intro 24124
all 7686
imp 7617 24126
imp 7688 24127
imp 4265 24128
imp 4085 24129
imp 4084 24130
all 7697
imp 7626 24132
imp 7699 24133
imp 99 24134
imp 1007 24135
imp 4121 24136
all 24137
all 7719
imp 7636 24139
imp 7721 24140
imp 99 24141
imp 4152 24142
imp 4151 24143
all 24144
all 24145
imp 7647 1352
imp 7744 24147
imp 99 24148
imp 980 24149
imp 4192 24150
all 24151
all 24152
all 24153
imp 7657 1352
imp 7768 24155
imp 99 24156
imp 980 24157
imp 4224 24158
all 24159
all 24160
all 24161
all 24162
spec 1362 438 2084
spec 24163 142 24164
spec 24154 127 24165
spec 24146 17 24166
spec 24138 5 24167
spec 24131 1 24168
mp 1007 24169 2084
mp 980 24170 2084
mp 99 24171 2084
mp 1351 24172 2084
mp 1044 24173 2084
mp 1352 24125 24174
intro 24175
+ 7627 1033
+ 7629 1041
= 24177 24178
+ 4098 4295
+ 24180 6934
+ 4108 4300
+ 24182 6939
= 24181 24183
imp 24184 8337
imp 6928 24185
imp 7453 24186
imp 2503 24187
imp 6905 24188
imp 4084 24189
imp 1101 24190
imp 7539 1408
imp 1403 24192
imp 7534 24193
imp 99 24194
imp 980 24195
imp 4121 24196
imp 1101 24197
all 24198
= 1394 1899
imp 24200 89
all 24201
imp 24202 89
+ 4166 2380
+ 24204 868
+ 4177 2388
+ 24206 871
= 24205 24207
imp 24208 1408
imp 24203 24209
imp 7725 24210
imp 99 24211
imp 2352 24212
imp 4151 24213
imp 1101 24214
all 24215
all 24216
spec 23726 5 23752
spec 24217 1 24218
spec 24199 127 24219
spec 24191 17 24220
mp 1101 24221 2084
mp 1007 24222 2084
mp 99 24223 2084
mp 980 24224 2084
mp 1398 24225 2084
mp 1408 24226 2084
+ 24180 4103
= 24228 1
+ 24182 4111
= 1 24230
= 24230 1
= 24230 5417
= 24182 1
+ 4307 871
+ 4329 4300
= 24236 4816
refl 24235
law 24238
subst 24237 871 4324 5676 24239
= 24182 5680
refl 7629
law 24242
subst 24241 1038 4307 5591 24243
subst 24234 24235 4564 24240 24244
subst 24234 4564 4523 4827 24245
refl 24178
law 24247
subst 24233 7629 4523 24246 24248
subst 24232 7143 7083 7148 24249
subst 24232 7083 4315 7142 24250
subst 24231 24178 4315 24251 24248
subst 4302 4315 24178 24252 5686
subst 4297 1043 24178 24253 2084
= 24228 6725
= 24180 1
+ 5694 868
+ 5712 4295
= 24258 6193
refl 24257
law 24260
subst 24259 868 5706 6377 24261
= 24180 6381
refl 7627
law 24264
subst 24263 1026 5694 6837 24265
subst 24256 24257 5946 24262 24266
subst 24256 5946 5892 6199 24267
refl 24177
law 24269
subst 24255 7627 5892 24268 24270
subst 24229 7270 7205 7275 24271
subst 24229 7205 5702 7269 24272
subst 24229 5702 1035 6848 24273
subst 24229 1035 24178 24254 24274
mp 24179 24227 24275
mp 1403 2084 24276
intro 24277
mp 1777 24176 24278
intro 24279
dne 24280
intro 24281
intro 24282
intro 24283
intro 24284
intro 24285
intro 24286
intro 24287
intro 24288
gen 24289
gen 24290
gen 24291
gen 24292
gen 24293
gen 24294
mp 1443 23846 24295
intro 24296
+ 23892 4108
= 24298 1
+ 23896 4098
= 1 24300
= 24300 1
+ 2908 6386
+ 5689 24303
+ 5689 24304
+ 5689 24305
+ 24306 5694
+ 2910 6390
+ 5717 24308
+ 5717 24309
+ 5717 24310
+ 24311 5712
= 24312 1
+ 24305 5694
+ 5689 24314
+ 24310 5712
+ 5717 24316
= 24317 5738
= 24316 1
+ 24304 5694
+ 5689 24320
+ 24309 5712
+ 5717 24322
= 24323 5738
= 24322 1
+ 24303 5694
+ 5689 24326
+ 24308 5712
+ 5717 24328
= 24329 5738
= 24328 1
+ 6386 5694
+ 2908 24332
+ 6390 5712
+ 2910 24334
= 24335 3612
= 24334 1
+ 6385 5694
+ 5690 24338
+ 6389 5712
+ 5708 24340
= 24341 5753
= 24340 1
+ 6384 5694
+ 5690 24344
+ 6388 5712
+ 5708 24346
= 24347 5753
spec 6640 5694 6641
refl 24345
law 24350
subst 24348 24344 5696 24349 24351
+ 6389 1
+ 5708 6639
= 24353 24354
spec 6224 6384 6225
spec 24355 5694 24356
subst 24343 24345 5697 24352 24357
refl 24339
law 24359
subst 24342 24338 5697 24358 24360
+ 6390 1
+ 5708 24353
= 24362 24363
spec 6224 6385 6225
spec 24364 5694 24365
subst 24337 24339 5698 24361 24366
refl 24333
law 24368
subst 24336 24332 5698 24367 24369
+ 24308 1
+ 2910 24362
= 24371 24372
spec 7238 6386 7239
spec 24373 5694 24374
subst 24331 24333 5699 24370 24375
refl 24327
law 24377
subst 24330 24326 5699 24376 24378
+ 24309 1
+ 5717 24371
= 24380 24381
spec 6297 24303 6298
spec 24382 5694 24383
subst 24325 24327 5700 24379 24384
refl 24321
law 24386
subst 24324 24320 5700 24385 24387
+ 24310 1
+ 5717 24380
= 24389 24390
spec 6297 24304 6298
spec 24391 5694 24392
subst 24319 24321 5701 24388 24393
refl 24315
law 24395
subst 24318 24314 5701 24394 24396
+ 24311 1
+ 5717 24389
= 24398 24399
spec 6297 24305 6298
spec 24400 5694 24401
subst 24313 24315 5702 24397 24402
+ 24306 1026
+ 24311 4098
= 24405 24398
refl 24404
law 24407
subst 24406 1026 5694 6837 24408
= 24300 7317
= 23896 1
+ 6386 5706
+ 6390 5720
= 24413 1
+ 2908 6385
+ 5689 24415
+ 5689 24416
+ 5689 24417
+ 5690 24418
+ 2910 6389
+ 5717 24420
+ 5717 24421
+ 5717 24422
+ 5708 24423
= 24424 1
+ 5690 24417
+ 5689 24426
+ 5708 24422
+ 5717 24428
= 24429 5738
= 24428 1
+ 5690 24416
+ 5689 24432
+ 5708 24421
+ 5717 24434
= 24435 5738
= 24434 1
+ 5690 24415
+ 5689 24438
+ 5708 24420
+ 5717 24440
= 24441 5738
spec 5755 6385 5762
refl 24439
law 24444
subst 24442 24438 24303 24443 24445
spec 5769 24415 5770
subst 24437 24439 24304 24446 24447
refl 24433
law 24449
subst 24436 24432 24304 24448 24450
spec 5769 24416 5770
subst 24431 24433 24305 24451 24452
refl 24427
law 24454
subst 24430 24426 24305 24453 24455
spec 5769 24417 5770
subst 24425 24427 24306 24456 24457
+ 6385 5706
+ 5690 24459
+ 6389 5720
+ 5708 24461
= 24462 5753
= 24461 1
+ 2908 6384
+ 5689 24465
+ 5689 24466
+ 5689 24467
+ 5690 24468
+ 2910 6388
+ 5717 24470
+ 5717 24471
+ 5717 24472
+ 5708 24473
= 24474 1
+ 5690 24467
+ 5689 24476
+ 5708 24472
+ 5717 24478
= 24479 5738
= 24478 1
+ 5690 24466
+ 5689 24482
+ 5708 24471
+ 5717 24484
= 24485 5738
= 24484 1
+ 5690 24465
+ 5689 24488
+ 5708 24470
+ 5717 24490
= 24491 5738
spec 5755 6384 5762
refl 24489
law 24494
subst 24492 24488 24415 24493 24495
spec 5769 24465 5770
subst 24487 24489 24416 24496 24497
refl 24483
law 24499
subst 24486 24482 24416 24498 24500
spec 5769 24466 5770
subst 24481 24483 24417 24501 24502
refl 24477
law 24504
subst 24480 24476 24417 24503 24505
spec 5769 24467 5770
subst 24475 24477 24418 24506 24507
+ 6384 5706
+ 5690 24509
+ 6388 5720
+ 5708 24511
= 24512 5753
= 24511 1
+ 2908 3413
+ 5689 24515
+ 5689 24516
+ 5689 24517
+ 5690 24518
+ 2910 2901
+ 5717 24520
+ 5717 24521
+ 5717 24522
+ 5708 24523
= 24524 1
+ 5690 24517
+ 5689 24526
+ 5708 24522
+ 5717 24528
= 24529 5738
= 24528 1
+ 5690 24516
+ 5689 24532
+ 5708 24521
+ 5717 24534
= 24535 5738
= 24534 1
+ 5690 24515
+ 5689 24538
+ 5708 24520
+ 5717 24540
= 24541 5738
spec 5755 3413 5762
refl 24539
law 24544
subst 24542 24538 24465 24543 24545
spec 5769 24515 5770
subst 24537 24539 24466 24546 24547
refl 24533
law 24549
subst 24536 24532 24466 24548 24550
spec 5769 24516 5770
subst 24531 24533 24467 24551 24552
refl 24527
law 24554
subst 24530 24526 24467 24553 24555
spec 5769 24517 5770
subst 24525 24527 24468 24556 24557
+ 3413 5706
+ 5690 24559
+ 2901 5720
+ 5708 24561
= 24562 5753
= 24561 1
+ 3413 5705
+ 5689 24565
+ 2901 5719
+ 5717 24567
= 24568 5738
= 24567 1
+ 3413 5704
+ 5689 24571
+ 2901 5718
+ 5717 24573
= 24574 5738
= 24573 1
+ 3413 2908
+ 5689 24577
+ 2901 2910
+ 5717 24579
= 24580 5738
spec 3505 2908 3506
refl 24578
law 24583
subst 24581 24577 24515 24582 24584
spec 5932 2908 5933
subst 24576 24578 24516 24585 24586
refl 24572
law 24588
subst 24575 24571 24516 24587 24589
spec 5932 5704 5933
subst 24570 24572 24517 24590 24591
refl 24566
law 24593
subst 24569 24565 24517 24592 24594
spec 5932 5705 5933
subst 24564 24566 24518 24595 24596
refl 24560
law 24598
subst 24563 24559 24518 24597 24599
spec 6640 5706 6641
subst 24514 24560 24519 24600 24601
subst 24514 24519 24468 24558 24602
refl 24510
law 24604
subst 24513 24509 24468 24603 24605
spec 24355 5706 24356
subst 24464 24510 24469 24606 24607
subst 24464 24469 24418 24508 24608
refl 24460
law 24610
subst 24463 24459 24418 24609 24611
spec 24364 5706 24365
subst 24414 24460 24419 24612 24613
subst 24414 24419 24306 24458 24614
+ 6386 1381
+ 6390 4288
= 24617 24362
refl 24616
law 24619
subst 24618 1381 5706 6877 24620
= 23896 6881
= 23895 1
+ 6610 6384
+ 6612 1
+ 5708 5753
= 24625 24626
spec 6224 5690 6225
spec 24627 6384 24628
+ 6610 1377
+ 6612 6690
= 24631 24625
refl 24630
law 24633
subst 24632 1377 6384 6711 24634
+ 1 6690
= 23895 24636
= 23894 1
= 23894 2755
+ 1 3279
= 23889 24640
refl 1366
law 24642
subst 24641 541 754 5308 24643
refl 1376
law 24645
subst 24639 1366 5367 24644 24646
subst 24638 6648 6610 6678 24647
refl 1378
law 24649
subst 24637 1376 6610 24648 24650
subst 24623 24630 24624 24635 24651
subst 24623 24624 6386 24629 24652
refl 1382
law 24654
subst 24622 1378 6386 24653 24655
subst 24411 24616 24412 24621 24656
subst 24411 24412 24306 24615 24657
refl 1383
law 24659
subst 24410 1382 24306 24658 24660
subst 24302 24404 24307 24409 24661
subst 24302 24307 5702 24403 24662
subst 24301 1383 5702 24663 24660
subst 4297 5702 1383 24664 6847
subst 5703 1035 1043 2084 6844
subst 4302 1035 1383 24665 24666
= 1 4301
subst 24668 1043 4315 5686 5683
+ 4303 5023
+ 4303 24670
+ 4303 24671
+ 2585 24672
+ 24673 4307
+ 4334 5027
+ 4334 24675
+ 4334 24676
+ 2908 24677
+ 24678 4329
= 24679 1
+ 24672 4307
+ 2585 24681
+ 24677 4329
+ 2908 24683
= 24684 4355
= 24683 1
+ 24671 4307
+ 4303 24687
+ 24676 4329
+ 4334 24689
= 24690 4362
= 24689 1
+ 24670 4307
+ 4303 24693
+ 24675 4329
+ 4334 24695
= 24696 4362
= 24695 1
+ 5023 4307
+ 4303 24699
+ 5027 4329
+ 4334 24701
= 24702 4362
= 24701 1
+ 5022 4307
+ 2910 24705
+ 5026 4329
+ 3413 24707
= 24708 3543
= 24707 1
+ 5021 4307
+ 4304 24711
+ 5025 4329
+ 3277 24713
= 24714 4434
spec 5274 4307 5275
refl 24712
law 24717
subst 24715 24711 4309 24716 24718
+ 5026 1
+ 3277 5272
= 24720 24721
spec 4837 5021 4838
spec 24722 4307 24723
subst 24710 24712 4310 24719 24724
refl 24706
law 24726
subst 24709 24705 4310 24725 24727
+ 5027 1
+ 3413 24720
= 24729 24730
spec 4871 5022 4872
spec 24731 4307 24732
subst 24704 24706 4311 24728 24733
refl 24700
law 24735
subst 24703 24699 4311 24734 24736
+ 24675 1
+ 4334 24729
= 24738 24739
spec 5637 5023 5638
spec 24740 4307 24741
subst 24698 24700 4312 24737 24742
refl 24694
law 24744
subst 24697 24693 4312 24743 24745
+ 24676 1
+ 4334 24738
= 24747 24748
spec 5637 24670 5638
spec 24749 4307 24750
subst 24692 24694 4313 24746 24751
refl 24688
law 24753
subst 24691 24687 4313 24752 24754
+ 24677 1
+ 4334 24747
= 24756 24757
spec 5637 24671 5638
spec 24758 4307 24759
subst 24686 24688 4314 24755 24760
refl 24682
law 24762
subst 24685 24681 4314 24761 24763
+ 24678 1
+ 2908 24756
= 24765 24766
spec 4891 24672 4892
spec 24767 4307 24768
subst 24680 24682 4315 24764 24769
+ 24673 1038
+ 24678 4108
= 24772 24765
refl 24771
law 24774
subst 24773 1038 4307 5591 24775
= 24298 7190
= 23892 1
+ 5023 4324
+ 5027 4337
= 24780 1
+ 4303 5022
+ 4303 24782
+ 4303 24783
+ 2585 24784
+ 2910 24785
+ 4334 5026
+ 4334 24787
+ 4334 24788
+ 2908 24789
+ 3413 24790
= 24791 1
+ 2910 24784
+ 2585 24793
+ 3413 24789
+ 2908 24795
= 24796 4355
= 24795 1
+ 2910 24783
+ 4303 24799
+ 3413 24788
+ 4334 24801
= 24802 4362
= 24801 1
+ 2910 24782
+ 4303 24805
+ 3413 24787
+ 4334 24807
= 24808 4362
spec 4372 5022 4378
refl 24806
law 24811
subst 24809 24805 24670 24810 24812
spec 4372 24782 4378
subst 24804 24806 24671 24813 24814
refl 24800
law 24816
subst 24803 24799 24671 24815 24817
spec 4372 24783 4378
subst 24798 24800 24672 24818 24819
refl 24794
law 24821
subst 24797 24793 24672 24820 24822
spec 4395 24784 4396
subst 24792 24794 24673 24823 24824
+ 5022 4324
+ 2910 24826
+ 5026 4337
+ 3413 24828
= 24829 3543
= 24828 1
+ 4303 5021
+ 4303 24832
+ 4303 24833
+ 2585 24834
+ 4304 24835
+ 4334 5025
+ 4334 24837
+ 4334 24838
+ 2908 24839
+ 3277 24840
= 24841 1
+ 4304 24834
+ 2585 24843
+ 3277 24839
+ 2908 24845
= 24846 4355
= 24845 1
+ 4304 24833
+ 4303 24849
+ 3277 24838
+ 4334 24851
= 24852 4362
= 24851 1
+ 4304 24832
+ 4303 24855
+ 3277 24837
+ 4334 24857
= 24858 4362
spec 4436 5021 4443
refl 24856
law 24861
subst 24859 24855 24782 24860 24862
spec 4436 24832 4443
subst 24854 24856 24783 24863 24864
refl 24850
law 24866
subst 24853 24849 24783 24865 24867
spec 4436 24833 4443
subst 24848 24850 24784 24868 24869
refl 24844
law 24871
subst 24847 24843 24784 24870 24872
spec 4460 24834 4461
subst 24842 24844 24785 24873 24874
+ 5021 4324
+ 4304 24876
+ 5025 4337
+ 3277 24878
= 24879 4434
= 24878 1
+ 4303 4304
+ 4303 24882
+ 4303 24883
+ 2585 24884
+ 4304 24885
+ 4334 3277
+ 4334 24887
+ 4334 24888
+ 2908 24889
+ 3277 24890
= 24891 1
+ 4304 24884
+ 2585 24893
+ 3277 24889
+ 2908 24895
= 24896 4355
= 24895 1
+ 4304 24883
+ 4303 24899
+ 3277 24888
+ 4334 24901
= 24902 4362
= 24901 1
+ 4304 24882
+ 4303 24905
+ 3277 24887
+ 4334 24907
= 24908 4362
spec 4436 4304 4443
refl 24906
law 24911
subst 24909 24905 24832 24910 24912
spec 4436 24882 4443
subst 24904 24906 24833 24913 24914
refl 24900
law 24916
subst 24903 24899 24833 24915 24917
spec 4436 24883 4443
subst 24898 24900 24834 24918 24919
refl 24894
law 24921
subst 24897 24893 24834 24920 24922
spec 4460 24884 4461
subst 24892 24894 24835 24923 24924
+ 4304 4324
+ 4304 24926
+ 3277 4337
+ 3277 24928
= 24929 4434
= 24928 1
+ 4304 4323
+ 2585 24932
+ 3277 4336
+ 2908 24934
= 24935 4355
= 24934 1
+ 4304 4322
+ 4303 24938
+ 3277 4335
+ 4334 24940
= 24941 4362
= 24940 1
+ 4304 4303
+ 4303 24944
+ 3277 4334
+ 4334 24946
= 24947 4362
+ 1 3277
= 4434 24949
spec 15 4304 2084
spec 24950 4303 24951
refl 24945
law 24953
subst 24948 24944 24882 24952 24954
spec 4436 4303 4443
subst 24943 24945 24883 24955 24956
refl 24939
law 24958
subst 24942 24938 24883 24957 24959
spec 4436 4322 4443
subst 24937 24939 24884 24960 24961
refl 24933
law 24963
subst 24936 24932 24884 24962 24964
spec 4460 4323 4461
subst 24931 24933 24885 24965 24966
refl 24927
law 24968
subst 24930 24926 24885 24967 24969
spec 5274 4324 5275
subst 24881 24927 24886 24970 24971
subst 24881 24886 24835 24925 24972
refl 24877
law 24974
subst 24880 24876 24835 24973 24975
spec 24722 4324 24723
subst 24831 24877 24836 24976 24977
subst 24831 24836 24785 24875 24978
refl 24827
law 24980
subst 24830 24826 24785 24979 24981
spec 24731 4324 24732
subst 24781 24827 24786 24982 24983
subst 24781 24786 24673 24825 24984
+ 5023 1373
+ 5027 4318
= 24987 24729
refl 24986
law 24989
subst 24988 1373 4324 5014 24990
= 23892 5018
= 23891 1
+ 5251 5021
+ 5253 1
= 24995 5259
spec 4871 4304 4872
spec 24996 5021 24997
+ 5251 1367
+ 5253 23890
= 25000 24995
= 23890 1
= 23890 5304
refl 1367
law 25004
subst 25003 1366 5367 24644 25005
subst 25002 5368 5021 5398 25006
refl 24999
law 25008
subst 25001 1367 5021 25007 25009
+ 1 23890
= 23891 25011
refl 1368
law 25013
subst 25012 1365 5251 5350 25014
subst 24993 24999 24994 25010 25015
subst 24993 24994 5023 24998 25016
refl 1374
law 25018
subst 24992 1368 5023 25017 25019
subst 24778 24986 24779 24991 25020
subst 24778 24779 24673 24985 25021
refl 1375
law 25023
subst 24777 1374 24673 25022 25024
subst 24299 24771 24674 24776 25025
subst 24299 24674 4315 24770 25026
subst 24299 4315 1043 24669 25027
subst 24299 1043 1383 24667 25028
intro 25029
gen 25030
gen 25031
gen 25032
gen 25033
gen 25034
gen 25035
mp 1391 24297 25036
intro 25037
spec 1318 1 2084
mp 836 25039 2084
spec 1320 1 2084
mp 1112 25041 2084
imp 6953 1410
spec 25043 1 2084
+ 1034 4135
+ 1042 4140
= 25045 25046
= 1490 0
= 70 1334
imp 25049 89
all 25050
imp 25051 89
= 70 1339
imp 25053 89
all 25054
imp 25055 89
+ 2886 863
* 25057 994
+ 22817 1490
* 25059 1
+ 25058 25060
+ 4104 25061
* 25059 994
* 25057 1
+ 25063 25064
+ 4112 25065
= 25062 25066
+ 1577 5
= 70 25068
imp 25069 89
all 25070
imp 25071 89
imp 25067 25072
imp 25056 25073
imp 25052 25074
imp 25048 25075
imp 4085 25076
imp 4084 25077
imp 842 25078
= 831 127
imp 25080 89
all 25081
imp 25082 89
imp 836 315
imp 377 25084
all 25085
imp 25086 89
imp 25083 25087
imp 25088 89
= 321 4122
imp 25090 89
all 25091
imp 25092 89
= 321 1009
imp 25094 89
all 25095
imp 25096 89
imp 7626 407
imp 25097 25098
imp 25093 25099
imp 99 25100
imp 1007 25101
imp 4121 25102
imp 25089 25103
all 25104
= 831 142
imp 25106 89
all 25107
imp 25108 89
imp 836 22284
imp 512 25110
all 25111
imp 25112 89
imp 25109 25113
imp 25114 89
= 474 4153
imp 25116 89
all 25117
imp 25118 89
= 474 1928
imp 25120 89
all 25121
imp 25122 89
= 474 18
imp 25124 89
all 25125
imp 25126 89
imp 7636 25127
imp 25123 25128
imp 25119 25129
imp 99 25130
imp 4152 25131
imp 4151 25132
imp 25115 25133
all 25134
all 25135
= 831 438
imp 25137 89
all 25138
imp 25139 89
imp 836 21564
imp 734 25141
all 25142
imp 25143 89
imp 25140 25144
imp 25145 89
= 441 4193
imp 25147 89
all 25148
imp 25149 89
= 441 1014
imp 25151 89
all 25152
imp 25153 89
imp 7647 906
imp 25154 25155
imp 25150 25156
imp 99 25157
imp 980 25158
imp 4192 25159
imp 25146 25160
all 25161
all 25162
all 25163
= 831 730
imp 25165 89
all 25166
imp 25167 89
= 1 730
imp 836 25169
imp 1602 25170
all 25171
imp 25172 89
imp 25168 25173
imp 25174 89
= 1881 4225
imp 25176 89
all 25177
imp 25178 89
= 1881 1014
imp 25180 89
all 25181
imp 25182 89
= 1881 18
imp 25184 89
all 25185
imp 25186 89
imp 7657 25187
imp 25183 25188
imp 25179 25189
imp 99 25190
imp 980 25191
imp 4224 25192
imp 25175 25193
all 25194
all 25195
all 25196
all 25197
spec 1061 1 2084
spec 1060 438 25199
spec 25198 142 25200
spec 25164 127 25201
spec 25136 17 25202
spec 25105 989 25203
spec 25079 730 25204
mp 1112 25205 2084
mp 1007 25206 2084
mp 980 25207 2084
mp 4121 25208 2084
= 70 1009
imp 25210 89
all 25211
imp 25212 89
spec 2119 1339 2121
mp 254 25214 2084
mp 25213 25215 2084
mp 6977 25209 25216
= 70 1014
imp 25218 89
all 25219
imp 25220 89
spec 2119 856 2121
mp 254 25222 2084
mp 25221 25223 2084
mp 6911 25217 25224
+ 4136 1033
+ 4141 1041
= 25226 25227
+ 8003 6934
+ 8005 6939
= 25229 25230
+ 4098 6934
+ 25232 4166
+ 4108 6939
+ 25234 4177
= 25233 25235
imp 25231 25236
+ 8051 868
+ 8053 871
= 25238 25239
+ 4135 868
+ 25241 4206
+ 4140 871
+ 25243 4211
= 25242 25244
imp 25240 25245
all 25246
+ 7971 6995
+ 25248 868
+ 7975 7000
+ 25250 871
= 25249 25251
+ 6995 868
+ 25253 7971
+ 7000 871
+ 25255 7975
= 25254 25256
imp 25252 25257
all 25258
all 25259
+ 8021 1033
+ 25261 868
+ 8025 1041
+ 25263 871
= 25262 25264
+ 1322 8021
+ 1324 8025
= 25266 25267
imp 25265 25268
all 25269
all 25270
all 25271
+ 8063 1020
* 25273 3784
* 142 3784
* 3784 142
+ 25275 25276
* 25277 142
+ 25274 25278
+ 25279 1033
+ 25280 868
* 25277 3784
* 25273 142
+ 25282 25283
+ 25284 1041
+ 25285 871
= 25281 25286
+ 1322 25279
+ 1324 25284
= 25288 25289
imp 25287 25290
all 25291
all 25292
all 25293
all 25294
spec 1332 989 2084
spec 25295 730 25296
spec 25272 438 25297
spec 25260 142 25298
spec 25247 127 25299
spec 25237 17 25300
mp 25228 25301 2084
mp 25047 25225 25302
mp 6915 25044 25303
mp 6977 25304 25216
mp 6911 25305 25224
mp 770 25042 25306
intro 25307
mp 1313 2084 2125
intro 25309
dne 25310
mp 254 25308 25311
intro 25312
mp 1112 2084 2084
intro 25314
intro 25315
mp 1313 2084 25316
intro 25317
dne 25318
mp 1112 25313 25319
intro 25320
mp 1314 25321 2084
mp 89 2084 25322
intro 25323
gen 25324
mp 1316 25040 25325
intro 25326
dne 25327
intro 25328
dne 25329
intro 25330
intro 25331
gen 25332
intro 25333
intro 25334
intro 25335
intro 25336
intro 25337
gen 25338
gen 25339
gen 25340
gen 25341
gen 25342
gen 25343
mp 1363 25038 25344
intro 25345
+ 7487 4098
= 25347 1
+ 7494 4108
= 1 25349
= 25349 1
= 25349 7190
= 7494 1
+ 5023 871
+ 5027 4300
= 25355 24729
refl 25354
law 25357
subst 25356 871 4324 5676 25358
= 7494 5680
refl 1324
law 25361
subst 25360 1041 5023 5413 25362
subst 25353 25354 24779 25359 25363
subst 25353 24779 24673 24985 25364
refl 1325
law 25366
subst 25352 1324 24673 25365 25367
subst 25351 24771 24674 24776 25368
subst 25351 24674 4315 24770 25369
subst 25350 1325 4315 25370 25367
subst 4302 4315 1325 25371 5686
subst 4297 1043 1325 25372 2084
= 25347 7317
= 7487 1
+ 6386 868
+ 6390 4295
= 25377 24362
refl 25376
law 25379
subst 25378 868 5706 6377 25380
= 7487 6381
refl 1322
law 25383
subst 25382 1033 6386 6721 25384
subst 25375 25376 24412 25381 25385
subst 25375 24412 24306 24615 25386
refl 1323
law 25388
subst 25374 1322 24306 25387 25389
subst 25348 24404 24307 24409 25390
subst 25348 24307 5702 24403 25391
subst 25348 5702 1035 6848 25392
subst 25348 1035 1325 25373 25393
intro 25394
gen 25395
gen 25396
gen 25397
gen 25398
gen 25399
gen 25400
mp 1333 25346 25401
intro 25402
spec 8599 1 8600
mp 1105 2084 2084
intro 25405
intro 25406
mp 1111 2084 25407
intro 25408
dne 25409
mp 1105 25404 25410
subst 1106 1 51 2084 2549
mp 8597 25411 25412
intro 25413
intro 25414
gen 25415
mp 1321 25403 25416
intro 25417
imp 349 1318
all 25419
all 25420
= 7 6
imp 25422 89
all 25423
imp 25424 89
= 7 183
imp 25426 89
all 25427
imp 25428 89
imp 25429 1318
spec 25420 208 2084
spec 25430 1 25431
spec 107 208 2084
mp 25425 25432 25433
gen 25434
intro 25435
all 25430
imp 25420 25437
all 25438
= 7 0
imp 25440 89
all 25441
imp 25442 89
imp 25443 1318
all 25444
ind 25420
spec 196 1 2084
= 184 0
imp 25448 89
all 25449
imp 25450 89
imp 112 201
imp 25451 25452
spec 11131 0 11132
spec 25453 1 25454
mp 25443 25455 2084
mp 112 25456 4021
mp 195 25447 25457
intro 25458
dne 25459
intro 25460
gen 25461
mp 25445 25446 25462
spec 1141 1 2084
mp 1105 25464 21402
mp 1113 25465 2084
imp 1112 1289
imp 25467 89
imp 25468 89
all 25469
imp 25470 89
imp 299 1318
spec 25472 1 2084
mp 349 25473 2084
mp 1105 25404 2084
mp 8597 25475 25412
intro 25476
mp 836 25474 25477
imp 377 89
imp 1112 25479
imp 25480 89
imp 25481 89
all 25482
imp 25483 89
spec 25482 1 2084
spec 2119 17 2121
mp 254 25486 2084
mp 1469 25487 2084
mp 373 25314 25488
intro 25489
mp 25468 25485 25490
intro 25491
intro 25492
mp 254 25493 25311
intro 25494
mp 1112 25495 25319
intro 25496
mp 1314 25497 2084
mp 25484 2084 25498
intro 25499
gen 25500
mp 1316 25478 25501
intro 25502
dne 25503
intro 25504
mp 349 2084 2084
intro 25506
intro 25507
mp 1132 2084 25508
intro 25509
dne 25510
mp 349 25505 25511
intro 25512
mp 1132 2084 25407
intro 25514
dne 25515
mp 1105 25513 25516
intro 25517
mp 1133 2084 2084
intro 25519
intro 25520
mp 1135 2084 25521
intro 25522
dne 25523
mp 1133 25518 25524
intro 25525
mp 1135 2084 2125
intro 25527
dne 25528
mp 254 25526 25529
intro 25530
mp 1136 25531 2084
mp 25471 2084 25532
intro 25533
gen 25534
mp 1138 25466 25535
intro 25536
dne 25537
mp 1317 2084 25538
intro 25539
imp 92 89
imp 1112 25541
imp 25542 89
spec 1315 1 2084
spec 92 1 2084
mp 92 25314 25545
intro 25546
mp 25543 25544 25547
intro 25548
mp 1317 2084 25549
intro 25550
mp 1113 25540 25551
intro 25552
dne 25553
mp 1317 2084 25554
intro 25555
= 1080 5
imp 25557 89
all 25558
imp 25559 89
imp 25560 89
imp 1312 25561
imp 25562 89
spec 1315 830 2084
mp 1312 2084 2084
spec 102 830 2084
subst 25560 0 1 2550 25566
mp 25560 25565 25567
intro 25568
mp 25563 25564 25569
intro 25570
mp 1317 2084 25571
intro 25572
mp 207 25556 25573
intro 25574
dne 25575
intro 25576
intro 25577
imp 540 1318
spec 25579 1 2084
imp 136 201
imp 1863 25581
spec 11131 5 11132
spec 25582 17 25583
mp 349 25584 2084
= 184 277
imp 25586 89
all 25587
imp 25588 89
spec 22139 17 22140
mp 25589 25590 2084
mp 692 25585 25591
mp 299 25580 25592
intro 25593
gen 25594
mp 25420 25578 25595
intro 25596
gen 25597
intro 25598
gen 25599
mp 25439 25463 25600
mp 25421 25436 25601
mp 1319 25418 25602
intro 25603
= 8 51
imp 25605 89
all 25606
imp 25607 89
imp 1305 89
imp 25608 25609
imp 1105 25610
all 25611
= 8642 12480
imp 25613 89
all 25614
imp 25615 89
= 8642 1163
imp 25617 89
all 25618
imp 25619 89
imp 219 25609
imp 1105 25621
all 25622
imp 25623 1312
imp 25620 25624
imp 1301 25625
spec 1296 830 2084
spec 25626 51 25627
mp 1301 25628 8636
+ 1081 51
= 25630 12480
spec 25614 51 2084
= 25630 1
= 1 12480
subst 25634 12480 8779 12599 12596
= 25630 9596
refl 25630
law 25637
subst 25636 1081 8778 9006 25638
subst 25633 8808 8779 8833 25639
subst 25633 8779 12480 25635 25640
mp 25631 25632 25641
intro 25642
mp 25616 25629 25643
= 831 51
imp 25645 89
all 25646
imp 25647 89
spec 196 51 2084
imp 123 1105
imp 835 25650
all 25651
spec 140 830 2084
spec 25652 1 25653
spec 25651 51 25654
mp 1105 25655 2084
mp 25608 25656 2084
mp 25648 25649 25657
intro 25658
intro 25659
intro 25660
gen 25661
mp 25612 25644 25662
mp 1312 25604 25663
intro 25664
= 1169 142
imp 25666 89
all 25667
imp 25668 89
= 573 1163
imp 25670 89
all 25671
imp 25672 89
imp 25673 89
imp 25669 25674
imp 25675 89
imp 25676 123
all 25677
imp 25678 1289
imp 1105 25679
all 25680
imp 25681 89
imp 835 25682
imp 25683 89
imp 842 25684
imp 25684 842
imp 25686 89
imp 25685 25687
spec 1287 5 2084
mp 25686 2084 2084
intro 25690
intro 25691
mp 25688 25689 25692
intro 25693
dne 25694
mp 835 2084 2084
imp 11020 25479
imp 1105 25697
spec 25698 1 2084
mp 1105 25699 2084
imp 11057 89
imp 25701 11020
spec 1159 5 2084
spec 25702 1 25703
imp 25676 89
all 25705
spec 1210 17 2084
= 573 142
imp 25708 89
all 25709
imp 25710 89
spec 196 127 2084
* 277 277
+ 25713 1
= 25714 142
imp 25715 89
all 25716
imp 25717 89
= 573 25713
imp 25719 89
all 25720
imp 25721 89
+ 574 1
* 572 572
= 25723 25724
imp 25725 89
all 25726
imp 25727 89
+ 25724 1
= 25729 5
imp 25730 89
all 25731
imp 25732 89
= 25723 5
imp 25734 89
all 25735
imp 25736 89
imp 25733 25737
imp 25728 25738
+ 22130 1
= 25740 17
imp 25741 89
all 25742
imp 25743 89
= 25740 5
imp 25745 89
all 25746
imp 25747 89
imp 123 25748
imp 25744 25749
all 25750
* 183 183
spec 140 277 2084
spec 25751 25752 25753
spec 25739 127 25754
mp 25722 25755 2084
= 25714 843
imp 25757 89
all 25758
imp 25759 89
= 25729 1028
imp 25761 89
all 25762
imp 25763 89
= 1254 5
imp 25765 89
all 25766
imp 25767 89
imp 25768 25733
imp 25764 25769
* 574 574
+ 25771 1
= 25772 17
imp 25773 89
all 25774
imp 25775 89
= 25772 5
imp 25777 89
all 25778
imp 25779 89
imp 123 25780
imp 25776 25781
all 25782
spec 140 25752 2084
spec 25783 863 25784
spec 25770 127 25785
= 25729 69
imp 25787 89
all 25788
imp 25789 89
imp 11067 25790
imp 11063 25791
= 25723 127
imp 25793 89
all 25794
imp 25795 89
* 574 17
+ 25797 1
= 25798 163
imp 25799 89
all 25800
imp 25801 89
imp 123 25802
imp 25796 25803
all 25804
= 25740 127
imp 25806 89
all 25807
imp 25808 89
* 22130 17
+ 25810 1
= 25811 163
imp 25812 89
all 25813
imp 25814 89
imp 123 25815
imp 25809 25816
all 25817
all 25818
spec 172 183 2084
spec 25819 1 25820
spec 25805 183 25821
spec 25792 1 25822
imp 136 11067
imp 1227 25824
= 25723 17
imp 25826 89
all 25827
imp 25828 89
imp 123 25737
imp 25829 25830
all 25831
spec 140 183 2084
spec 25832 5 25833
spec 25825 1 25834
mp 11128 25835 2084
= 1169 438
imp 25837 89
all 25838
imp 25839 89
= 25723 1163
imp 25841 89
all 25842
imp 25843 89
imp 25844 89
imp 25840 25845
imp 25846 89
imp 25847 136
spec 25848 1 2084
mp 25676 25849 2084
mp 123 25836 25850
mp 11057 25823 25851
mp 11057 25852 25851
mp 25760 25786 25853
mp 25669 2084 2084
intro 25855
intro 25856
mp 25675 2084 25857
intro 25858
dne 25859
mp 25669 25854 25860
mp 25718 25756 25861
mp 25711 25712 25862
mp 89 2084 25863
intro 25864
gen 25865
mp 25706 25707 25866
intro 25867
dne 25868
intro 25869
mp 1157 25704 25870
mp 219 25700 25871
mp 373 25872 2084
intro 25873
intro 25874
intro 25875
gen 25876
mp 25681 25696 25877
intro 25878
mp 25684 25695 25879
intro 25880
intro 25881
intro 25882
gen 25883
gen 25884
mp 1297 25665 25885
intro 25886
mp 1105 2084 25410
imp 1269 89
all 25889
spec 1210 5 2084
imp 11057 1113
imp 25083 25892
imp 411 25893
spec 1222 5 2084
spec 25894 17 25895
mp 1469 25896 2084
mp 835 25897 2084
= 594 183
imp 25899 89
all 25900
imp 25901 89
imp 201 11057
imp 25902 25903
spec 11070 208 11071
spec 25904 17 25905
imp 136 22138
spec 190 5 2084
spec 25907 1 25908
imp 25676 136
spec 25910 1 2084
mp 1269 25911 2084
mp 123 25909 25912
mp 188 25906 25913
imp 25676 540
spec 1252 17 2084
mp 25083 2084 2084
intro 25917
intro 25918
mp 25088 2084 25919
intro 25920
dne 25921
mp 25083 25916 25922
spec 25915 1 25923
mp 1269 25924 2084
mp 299 25914 25925
mp 1863 25898 25926
mp 25089 25927 2084
mp 89 2084 25928
intro 25929
gen 25930
mp 25890 25891 25931
intro 25932
dne 25933
intro 25934
intro 25935
intro 25936
gen 25937
mp 1279 25888 25938
intro 25939
intro 25940
mp 1283 2084 25941
mp 1105 25464 2084
mp 1113 25943 2084
imp 25847 123
all 25945
imp 25946 25479
imp 1105 25947
spec 25948 1 2084
spec 1129 1 2084
spec 1128 17 25950
= 64 17
spec 371 5 2084
= 4283 1
= 1 69
refl 59
law 25956
subst 25955 59 64 4944 25957
subst 25954 59 17 2084 25958
mp 25952 25953 25959
intro 25960
mp 373 25951 25961
= 0 17
spec 2805 17 2806
= 265 830
imp 25965 89
all 25966
imp 25967 89
imp 1105 269
imp 25968 25969
imp 123 269
imp 345 25971
all 25972
spec 140 51 2084
spec 25973 830 25974
spec 25970 17 25975
spec 117 51 2084
mp 25968 25976 25977
mp 25083 25978 2084
mp 320 25964 25979
mp 25963 25980 2506
intro 25981
mp 716 25962 25982
mp 206 25983 4046
intro 25984
mp 2804 4022 25985
mp 269 21392 25986
imp 11057 616
spec 204 5 2084
spec 25988 17 25989
mp 1863 25990 2084
subst 21865 51 1 25412 21960
subst 25955 59 5 25992 25957
subst 615 59 17 2084 25993
mp 653 25991 25994
intro 25995
mp 770 25996 21399
intro 25997
mp 8598 25987 25998
mp 1105 25949 25999
= 1254 142
imp 26001 89
all 26002
imp 26003 89
= 2738 438
imp 26005 89
all 26006
imp 26007 89
imp 26008 25848
= 1254 730
imp 26010 89
all 26011
imp 26012 89
= 1169 730
imp 26014 89
all 26015
imp 26016 89
= 25740 1163
imp 26018 89
all 26019
imp 26020 89
imp 26021 89
imp 26017 26022
imp 26023 89
imp 26024 123
imp 26013 26025
all 26026
spec 1273 127 2084
spec 26027 5 26028
spec 26009 1 26029
all 544
imp 26031 89
= 1254 541
imp 26033 89
all 26034
imp 26035 89
= 2738 599
imp 26037 89
all 26038
imp 26039 89
+ 599 1
= 26041 5
imp 26042 89
all 26043
imp 26044 89
= 2738 5
imp 26046 89
all 26047
imp 26048 89
imp 26045 26049
imp 26040 26050
= 5352 17
imp 26052 89
all 26053
imp 26054 89
= 5352 5
imp 26056 89
all 26057
imp 26058 89
imp 123 26059
imp 26055 26060
all 26061
spec 140 843 2084
spec 26062 69 26063
spec 26051 127 26064
= 25 17
imp 26066 89
all 26067
imp 26068 89
= 2738 472
imp 26070 89
all 26071
imp 26072 89
imp 136 26073
imp 1519 26074
= 143 438
imp 26076 89
all 26077
imp 26078 89
= 162 439
imp 26080 89
all 26081
imp 26082 89
imp 123 26083
imp 26079 26084
all 26085
= 10010 127
imp 26087 89
all 26088
imp 26089 89
+ 1521 1
= 26091 163
imp 26092 89
all 26093
imp 26094 89
imp 123 26095
imp 26090 26096
all 26097
all 26098
spec 172 5 2084
spec 26099 17 26100
spec 26086 5 26101
spec 26075 5 26102
imp 132 89
imp 11053 89
= 8 142
imp 26106 89
all 26107
imp 26108 89
imp 26105 26109
spec 221 17 2084
spec 26110 5 26111
mp 26104 26112 2084
mp 692 26103 26113
spec 107 5 2084
mp 26069 26114 26115
mp 26036 26065 26116
= 69 127
= 541 1
imp 26119 26045
spec 125 69 2084
spec 26120 127 26121
mp 26118 26122 2084
mp 26032 26117 26123
mp 26004 26030 26124
mp 25676 26125 2084
intro 26126
gen 26127
mp 25678 26000 26128
mp 373 26129 25961
mp 89 2084 26130
intro 26131
all 25910
spec 25948 5 2084
mp 835 26134 2084
= 2738 142
imp 26136 89
all 26137
imp 26138 89
= 5352 438
imp 26140 89
all 26141
imp 26142 89
imp 25847 11053
imp 26143 26144
spec 26027 17 26028
spec 26145 1 26146
= 2738 541
imp 26148 89
all 26149
imp 26150 89
= 5352 599
imp 26152 89
all 26153
imp 26154 89
imp 26045 26059
imp 26155 26156
+ 1019 1
= 26158 17
imp 26159 89
all 26160
imp 26161 89
= 26158 5
imp 26163 89
all 26164
imp 26165 89
imp 123 26166
imp 26162 26167
all 26168
spec 140 1028 2084
spec 26169 69 26170
spec 26157 127 26171
= 5352 472
imp 26173 89
all 26174
imp 26175 89
imp 11053 26176
imp 11282 26177
= 26091 439
imp 26179 89
all 26180
imp 26181 89
imp 123 26182
imp 11296 26183
all 26184
+ 3814 1
= 26186 163
imp 26187 89
all 26188
imp 26189 89
imp 123 26190
imp 11308 26191
all 26192
all 26193
spec 172 17 2084
spec 26194 17 26195
spec 26185 17 26196
spec 26178 5 26197
mp 11278 26198 11322
mp 132 26199 2084
mp 26151 26172 26200
mp 26032 26201 26123
mp 26139 26147 26202
mp 25676 26203 2084
intro 26204
gen 26205
mp 26133 26135 26206
mp 1469 26207 2084
mp 89 2084 26208
intro 26209
mp 215 26132 26210
intro 26211
dne 26212
mp 89 2084 26213
intro 26214
gen 26215
mp 253 2084 26216
intro 26217
dne 26218
intro 26219
mp 349 26220 25511
intro 26221
mp 1105 26222 25516
intro 26223
mp 1133 26224 25524
intro 26225
mp 254 26226 25529
intro 26227
mp 1136 26228 2084
mp 89 2084 26229
intro 26230
gen 26231
mp 1138 25944 26232
intro 26233
dne 26234
intro 26235
dne 26236
intro 26237
mp 1279 2084 2084
intro 26239
intro 26240
mp 1281 2084 26241
intro 26242
dne 26243
mp 1279 26238 26244
intro 26245
mp 1281 2084 25407
intro 26247
dne 26248
mp 1105 26246 26249
intro 26250
mp 1282 26251 2084
intro 26252
mp 1284 25942 26253
intro 26254
gen 26255
mp 1288 25887 26256
intro 26257
spec 1159 1 2084
spec 1158 5 26259
= 594 127
imp 26261 89
all 26262
imp 26263 89
spec 196 17 2084
+ 1163 1
= 26266 127
imp 26267 89
all 26268
imp 26269 89
= 573 25752
imp 26271 89
all 26272
imp 26273 89
+ 25752 1
= 26275 5
imp 26276 89
all 26277
imp 26278 89
imp 26279 11067
imp 26274 26280
* 208 208
spec 25832 26282 25833
spec 26281 17 26283
mp 1266 2084 2084
intro 26285
intro 26286
mp 1268 2084 26287
intro 26288
dne 26289
mp 1266 26284 26290
= 26266 1028
imp 26292 89
all 26293
imp 26294 89
= 26275 1027
imp 26296 89
all 26297
imp 26298 89
imp 26049 26279
imp 26299 26300
= 25714 17
imp 26302 89
all 26303
imp 26304 89
= 25714 5
imp 26306 89
all 26307
imp 26308 89
imp 123 26309
imp 26305 26310
all 26311
spec 140 26282 2084
spec 26312 843 26313
spec 26301 17 26314
= 26275 163
imp 26316 89
all 26317
imp 26318 89
imp 201 26319
imp 1863 26320
* 277 17
+ 26322 1
= 26323 472
imp 26324 89
all 26325
imp 26326 89
imp 123 26327
imp 11049 26328
all 26329
* 572 17
+ 26331 1
= 26332 163
imp 26333 89
all 26334
imp 26335 89
imp 123 26336
imp 1227 26337
all 26338
all 26339
spec 172 208 2084
spec 26340 5 26341
spec 26330 208 26342
spec 26321 5 26343
mp 349 26344 2084
mp 349 26345 2084
mp 26295 26315 26346
mp 1258 26347 2084
mp 26270 26291 26348
mp 26264 26265 26349
intro 26350
mp 1131 26260 26351
intro 26352
intro 26353
gen 26354
gen 26355
gen 26356
mp 1274 26258 26357
intro 26358
imp 1269 299
imp 25083 26360
spec 1249 5 2084
spec 26361 1 26362
mp 835 26363 2084
mp 1188 26364 2084
intro 26365
gen 26366
intro 26367
gen 26368
mp 1253 26359 26369
intro 26370
= 1254 17
imp 26372 89
all 26373
imp 26374 89
= 184 1028
imp 26376 89
all 26377
imp 26378 89
= 594 1027
imp 26380 89
all 26381
imp 26382 89
imp 26049 11057
imp 26383 26384
spec 11070 843 11071
spec 26385 5 26386
spec 1245 5 2084
mp 835 26388 2084
mp 26379 26387 26389
= 1254 843
imp 26391 89
all 26392
imp 26393 89
= 2738 1028
imp 26395 89
all 26396
imp 26397 89
imp 25768 26049
imp 26398 26399
spec 26062 863 26063
spec 26400 5 26401
= 2738 69
imp 26403 89
all 26404
imp 26405 89
imp 136 26406
imp 132 26407
spec 26099 1 26100
spec 170 5 26409
spec 26408 1 26410
mp 123 26411 2084
mp 123 26412 2084
mp 26394 26402 26413
mp 1181 2084 2084
intro 26415
intro 26416
mp 1187 2084 26417
intro 26418
dne 26419
mp 1181 26414 26420
mp 26375 26390 26421
mp 11154 11155 26422
intro 26423
mp 215 11192 26424
intro 26425
intro 26426
gen 26427
gen 26428
mp 1250 26371 26429
intro 26430
s 12537
+ 26432 1
= 26433 843
imp 26434 89
all 26435
imp 26436 89
= 7 26432
imp 26438 89
all 26439
imp 26440 89
s 12764
= 184 26442
imp 26443 89
all 26444
imp 26445 89
+ 26442 1
= 26447 5
imp 26448 89
all 26449
imp 26450 89
imp 26451 201
imp 26446 26452
s 55
spec 11131 26454 11132
spec 26453 863 26455
= 208 26454
= 6 1
imp 26458 201
spec 125 208 2084
spec 26459 26454 26460
= 1 26432
= 26432 1
spec 15 1 2084
spec 14 51 26464
+ 5 51
= 1 26466
= 26466 1
s 8628
s 2271
= 26470 208
refl 26469
law 26472
subst 26471 8628 1 12419 26473
addS 1 0
law 26475
subst 26468 26469 208 26474 26476
refl 9596
law 26478
subst 26467 9596 208 26477 26479
= 26432 208
refl 26454
law 26482
subst 26481 55 1 20614 26483
subst 26463 208 9596 26480 26484
subst 26463 9596 265 26465 26485
subst 26462 26454 265 26486 26483
subst 26458 9596 265 26465 26480
subst 26458 265 26454 26487 26488
mp 26457 26461 26489
mp 26441 26456 26490
= 26447 1028
imp 26492 89
all 26493
imp 26494 89
imp 25768 26451
imp 26495 26496
s 14592
+ 26498 1
= 26499 17
imp 26500 89
all 26501
imp 26502 89
= 26499 5
imp 26504 89
all 26505
imp 26506 89
imp 123 26507
imp 26503 26508
all 26509
spec 140 26454 2084
spec 26510 863 26511
spec 26497 863 26512
= 26447 69
imp 26514 89
all 26515
imp 26516 89
imp 123 26517
imp 345 26518
imp 835 26519
= 26447 163
imp 26521 89
all 26522
imp 26523 89
imp 123 26524
imp 345 26525
imp 25083 26526
all 26527
all 26528
spec 1239 51 2084
spec 26529 1 26530
spec 26528 1 26531
spec 26520 1 26532
mp 1105 26533 2084
spec 25970 1 25975
mp 25968 26535 25977
mp 1105 26536 2084
mp 269 26534 26537
spec 107 1 2084
mp 107 26538 26539
mp 26437 26513 26540
= 863 863
= 843 1
imp 26543 25768
spec 125 863 2084
spec 26544 863 26545
refl 863
law 26547
mp 26542 26546 26548
mp 1173 26541 26549
mp 26437 26491 26550
intro 26551
gen 26552
mp 1246 26431 26553
intro 26554
= 1229 26331
imp 26556 89
all 26557
imp 26558 89
s 1498
+ 26560 1
* 574 127
= 26561 26562
imp 26563 89
all 26564
imp 26565 89
+ 26562 1
= 26567 5
imp 26568 89
all 26569
imp 26570 89
= 26561 5
imp 26572 89
all 26573
imp 26574 89
imp 26571 26575
imp 26566 26576
s 7014
+ 26578 1
= 26579 17
imp 26580 89
all 26581
imp 26582 89
= 26579 5
imp 26584 89
all 26585
imp 26586 89
imp 123 26587
imp 26583 26588
all 26589
* 277 5
s 163
spec 140 26592 2084
spec 26590 26591 26593
spec 26577 70 26594
+ 161 51
+ 26596 1
= 26597 26331
imp 26598 89
all 26599
imp 26600 89
= 1229 26596
imp 26602 89
all 26603
imp 26604 89
+ 1498 51
= 26561 26606
imp 26607 89
all 26608
imp 26609 89
+ 26606 1
= 26611 5
imp 26612 89
all 26613
imp 26614 89
imp 26615 26575
imp 26610 26616
+ 163 51
spec 26590 26618 26593
spec 26617 26591 26619
= 26592 26618
= 1228 1
imp 26622 26575
spec 125 26592 2084
spec 26623 26618 26624
+ 51 21477
= 1 26596
= 26596 1
+ 21477 51
+ 749 1
+ 1 749
= 26630 26631
spec 15 21477 2084
spec 26632 51 26633
= 26596 9596
spec 5306 5 5307
refl 26618
law 26637
subst 26635 163 21477 26636 26638
subst 26628 26629 26626 26634 26639
subst 26627 26618 26626 26640 26638
s 21477
+ 749 51
= 1 26643
= 26643 1
+ 21477 0
s 26646
+ 749 0
s 26648
= 26649 208
add0 21477
law 26651
refl 26647
law 26653
subst 26650 26646 21477 26652 26654
addS 21477 0
law 26656
subst 26645 26647 26642 26655 26657
refl 26629
law 26659
subst 26644 26629 26642 26658 26660
= 1228 208
refl 26592
law 26663
subst 26662 163 21477 26636 26664
subst 26622 26642 26629 26661 26665
subst 26622 26629 26626 26634 26666
subst 26622 26626 26618 26641 26667
mp 26621 26625 26668
mp 26605 26620 26669
+ 161 17
+ 26671 1
= 26672 26331
imp 26673 89
all 26674
imp 26675 89
= 26597 26671
imp 26677 89
all 26678
imp 26679 89
+ 1498 127
= 26611 26681
imp 26682 89
all 26683
imp 26684 89
+ 26681 1
= 26686 5
imp 26687 89
all 26688
imp 26689 89
imp 26690 26615
imp 26685 26691
+ 7014 51
+ 26693 1
= 26694 17
imp 26695 89
all 26696
imp 26697 89
= 26694 5
imp 26699 89
all 26700
imp 26701 89
imp 123 26702
imp 26698 26703
all 26704
+ 163 5
spec 140 26618 2084
spec 26705 26706 26707
spec 26692 26591 26708
= 162 161
imp 26710 89
all 26711
imp 26712 89
+ 1498 1
= 26714 1498
imp 26715 89
all 26716
imp 26717 89
+ 1498 5
= 26611 26719
imp 26720 89
all 26721
imp 26722 89
imp 269 26723
imp 26718 26724
+ 7014 1
= 26726 7014
imp 26727 89
all 26728
imp 26729 89
+ 7014 17
+ 26731 1
+ 7014 5
= 26732 26733
imp 26734 89
all 26735
imp 26736 89
imp 123 26737
imp 26730 26738
all 26739
+ 22504 1
= 26741 127
imp 26742 89
all 26743
imp 26744 89
+ 22504 17
+ 26746 1
= 26747 150
imp 26748 89
all 26749
imp 26750 89
imp 123 26751
imp 26745 26752
all 26753
all 26754
spec 159 163 2084
spec 26755 163 26756
spec 26740 51 26757
spec 26725 5 26758
spec 107 163 2084
mp 26713 26759 26760
mp 345 26761 2084
mp 26680 26709 26762
= 26706 26591
= 26671 1
imp 26765 26690
spec 125 26706 2084
spec 26766 26591 26767
+ 5 21477
= 1 26331
= 26331 1
* 8401 5
+ 51 142
* 26773 17
= 26774 1
+ 12537 163
+ 12764 161
= 26777 1
+ 5 163
+ 17 161
= 26780 25
refl 26779
law 26782
subst 26781 163 21477 26636 26783
+ 1 161
= 26777 26785
refl 26776
law 26787
subst 26786 12537 5 12778 26788
subst 26778 26779 26769 26784 26789
* 26773 1
+ 55 474
= 26791 26792
spec 9363 127 9364
spec 26793 5 26794
subst 26775 26776 26769 26790 26795
= 26331 2696
= 572 1
+ 127 51
spec 10161 51 10162
+ 142 51
= 1 26801
= 26801 1
s 2255
s 2250
= 26805 208
add0 127
law 26807
refl 26804
law 26809
subst 26806 2255 127 26808 26810
addS 127 0
law 26812
subst 26803 26804 277 26811 26813
refl 26799
law 26815
subst 26802 26799 277 26814 26816
subst 26798 26799 8401 26800 26817
refl 26591
law 26819
subst 26797 277 8401 26818 26820
subst 26771 26772 26769 26796 26821
subst 26770 26591 26769 26822 26820
+ 21477 5
spec 26632 5 26633
= 26671 42
refl 26706
law 26827
subst 26826 163 21477 26636 26828
subst 26765 26824 26769 26825 26829
subst 26765 26769 26591 26823 26830
mp 26764 26768 26831
mp 26676 26763 26832
mp 26601 26670 26833
mp 26559 26595 26834
= 25723 142
imp 26836 89
all 26837
imp 26838 89
= 26567 472
imp 26840 89
all 26841
imp 26842 89
imp 136 26843
imp 26839 26844
= 25740 438
imp 26846 89
all 26847
imp 26848 89
= 25811 439
imp 26850 89
all 26851
imp 26852 89
imp 123 26853
imp 26849 26854
all 26855
s 989
+ 26857 1
= 26858 127
imp 26859 89
all 26860
imp 26861 89
* 26857 17
+ 26863 1
= 26864 163
imp 26865 89
all 26866
imp 26867 89
imp 123 26868
imp 26862 26869
all 26870
all 26871
spec 172 277 2084
spec 26872 17 26873
spec 26856 5 26874
spec 26845 1 26875
mp 1227 26876 2084
mp 123 26877 2084
mp 26336 26835 26878
intro 26879
intro 26880
intro 26881
gen 26882
gen 26883
gen 26884
gen 26885
mp 1240 26555 26886
intro 26887
= 17 51
imp 26889 89
imp 616 1113
imp 26890 26891
imp 411 26892
spec 1217 5 2084
spec 26893 1 26894
mp 434 26895 2084
= 51 5
spec 8599 5 8600
mp 835 26898 2084
subst 340 5 51 2084 2528
mp 26897 26899 26900
intro 26901
mp 1213 26896 26902
spec 25988 1 25989
mp 201 26904 2084
mp 202 26903 26905
intro 26906
intro 26907
intro 26908
gen 26909
gen 26910
mp 1223 26888 26911
intro 26912
mp 1109 2084 2084
intro 26914
intro 26915
mp 1111 2084 26916
intro 26917
dne 26918
spec 1108 5 26919
mp 434 26920 2084
mp 1213 26921 2084
mp 119 2084 26922
intro 26923
intro 26924
intro 26925
intro 26926
gen 26927
gen 26928
mp 1218 26913 26929
intro 26930
= 1169 183
imp 26932 89
all 26933
imp 26934 89
s 183
+ 26936 1
= 26937 1163
imp 26938 89
all 26939
imp 26940 89
imp 26941 89
imp 26935 26942
imp 26943 89
imp 26944 89
all 26945
imp 26946 89
imp 1210 26947
all 26948
= 1169 0
imp 26950 89
all 26951
imp 26952 89
= 265 1163
imp 26954 89
all 26955
imp 26956 89
imp 26957 89
imp 26953 26958
imp 26959 89
imp 26960 89
all 26961
imp 26962 89
ind 1210
spec 26961 0 2084
mp 1156 26965 2084
intro 26966
mp 26963 26964 26967
= 1169 572
imp 26969 89
all 26970
imp 26971 89
s 572
+ 26973 1
= 26974 1163
imp 26975 89
all 26976
imp 26977 89
imp 26978 89
imp 26972 26979
imp 26980 89
imp 26981 89
all 26982
imp 26983 89
imp 1269 26984
spec 1206 5 2084
spec 26985 1 26986
mp 1188 26987 2084
mp 1204 2084 26988
intro 26989
gen 26990
mp 1209 2084 26991
intro 26992
dne 26993
intro 26994
gen 26995
mp 26949 26968 26996
mp 1211 26931 26997
intro 26998
= 26266 183
imp 27000 89
all 27001
imp 27002 89
s 6
* 27004 27004
= 26937 27005
imp 27006 89
all 27007
imp 27008 89
imp 27009 89
imp 27003 27010
imp 27011 89
spec 1202 208 2084
* 26936 26936
= 7 27014
imp 27015 89
all 27016
imp 27017 89
imp 27018 89
imp 26279 27019
imp 27020 89
= 8 25752
imp 27022 89
all 27023
imp 27024 89
= 1163 1
imp 27025 27026
imp 26279 27027
spec 229 26282 2084
spec 27028 6 27029
= 1194 5
imp 27031 89
all 27032
imp 27033 89
imp 27034 89
= 8 277
imp 27036 89
all 27037
imp 27038 89
imp 27035 27039
spec 1159 6 2084
spec 27040 26282 27041
mp 26942 27042 2084
mp 27003 27030 27043
mp 1185 2084 2084
intro 27045
intro 27046
mp 1187 2084 27047
intro 27048
dne 27049
mp 1185 27044 27050
spec 1176 208 2084
subst 27021 26282 6 27051 27052
mp 27012 27013 27053
intro 27054
mp 1204 2084 27055
intro 27056
spec 1202 1 2084
imp 136 25768
imp 1258 27059
= 2738 17
imp 27061 89
all 27062
imp 27063 89
imp 123 26049
imp 27064 27065
all 27066
spec 140 863 2084
spec 27067 5 27068
spec 27060 6 27069
mp 1181 27070 26420
mp 11209 27071 11226
mp 26935 2084 27072
mp 26941 27073 2084
intro 27074
mp 26944 27058 27075
intro 27076
mp 1204 2084 27077
intro 27078
mp 26942 27057 27079
intro 27080
dne 27081
intro 27082
gen 27083
gen 27084
mp 1207 26999 27085
intro 27086
spec 107 863 2084
mp 1173 2084 27088
spec 1167 1 2084
mp 1167 27089 27090
intro 27091
gen 27092
mp 1177 27087 27093
intro 27094
s 863
+ 27096 20367
= 27097 26282
spec 1165 20367 2084
+ 1161 12750
= 27100 1
+ 1 863
+ 1 27102
+ 51 27103
= 1 1163
* 265 265
* 8817 8817
= 27107 1
+ 265 27102
spec 8821 1 8822
spec 8820 27102 27110
* 1 265
+ 12533 27112
* 51 8817
* 5 8817
+ 27114 27115
= 27116 1
+ 265 27112
+ 8817 27115
= 27119 8818
= 27115 1
+ 52 863
+ 12407 843
= 27123 2611
refl 27122
law 27125
subst 27124 52 1 12412 27126
* 5 265
+ 12407 59
= 27128 27129
spec 73 51 20703
spec 27130 1 27131
subst 27121 27122 27102 27127 27132
refl 27118
law 27134
subst 27120 27112 27102 27133 27135
+ 1 27115
= 27116 27137
= 27114 1
+ 1149 12537
= 27140 1
+ 51 55
+ 51 12537
= 27143 265
refl 27142
law 27145
subst 27144 55 1 20614 27146
= 27140 20618
refl 12534
law 27149
subst 27148 1149 51 9347 27150
subst 27141 27142 265 27147 27151
spec 12535 1 12542
subst 27139 12534 265 27152 27153
refl 27113
law 27155
subst 27138 12533 265 27154 27156
subst 27117 27118 27109 27136 27157
spec 9363 1 9364
spec 9362 265 27159
subst 27108 27113 27109 27158 27160
subst 27108 27109 27104 27111 27161
* 265 208
* 8817 6
= 27164 9360
refl 27163
law 27166
subst 27165 208 265 26488 27167
* 1 6
= 1163 27169
refl 26282
law 27171
subst 27170 208 265 26488 27172
subst 27026 27163 27106 27168 27173
subst 27026 27106 27104 27162 27174
subst 27105 26282 27104 27175 27172
+ 51 863
+ 27177 20367
+ 51 843
+ 27179 12750
= 27180 1
+ 863 20367
+ 51 27182
+ 843 12750
+ 51 27184
= 27185 265
= 27184 1
+ 863 1
+ 1 27188
+ 843 5
+ 5 27190
= 27191 8
= 1169 2611
spec 15 863 2084
spec 27193 1 27194
refl 27189
law 27196
subst 27192 27188 27102 27195 27197
+ 843 8
+ 5 1169
= 27199 27200
+ 5 1254
= 20659 27202
all 27203
spec 34 863 2084
spec 27204 1 27205
spec 27201 1 27206
subst 27187 27189 27103 27198 27207
refl 27183
law 27209
subst 27186 27182 27103 27208 27210
+ 27179 1
+ 51 1169
= 27212 27213
spec 8821 863 8822
spec 27214 20367 27215
subst 27181 27183 27104 27211 27216
+ 1 12750
= 27100 27218
= 1161 1
+ 863 51
spec 27193 51 27194
+ 843 51
= 1 27223
= 27223 1
+ 863 0
s 27226
s 2677
= 27228 208
add0 863
law 27230
refl 27227
law 27232
subst 27229 27226 863 27231 27233
addS 863 0
law 27235
subst 27225 27227 27096 27234 27236
refl 27221
law 27238
subst 27224 27221 27096 27237 27239
subst 27220 27221 27177 27222 27240
refl 27097
law 27242
subst 27219 27096 27177 27241 27243
subst 27101 27178 27104 27217 27244
subst 27101 27104 26282 27176 27245
mp 27098 27099 27246
intro 27247
gen 27248
mp 1168 27095 27249
intro 27250
imp 219 89
spec 570 1 2084
spec 569 5 27253
mp 27252 27254 2084
mp 201 2084 27255
intro 27256
dne 27257
intro 27258
gen 27259
gen 27260
mp 1160 27251 27261
intro 27262
+ 1143 0
= 27264 0
spec 1146 0 2084
= 27264 1
= 27264 8628
refl 27264
law 27269
subst 27268 1143 0 2614 27270
subst 27267 2631 0 2633 27271
mp 27265 27266 27272
intro 27273
mp 1148 2084 27274
= 8608 1149
spec 1151 0 2084
= 8608 1
= 1 1149
refl 1149
law 27280
subst 27279 1149 51 9347 27281
subst 27278 51 1149 27282 8612
mp 27276 27277 27283
intro 27284
mp 1153 27275 27285
intro 27286
mp 1156 27263 27287
intro 27288
spec 1125 1 2084
mp 1105 27290 2084
mp 1113 27291 2084
imp 299 89
imp 1105 27293
imp 27294 89
imp 27295 89
imp 373 27296
imp 27297 89
imp 27298 89
all 27299
imp 27300 89
spec 27299 1 2084
spec 1128 5 25950
mp 254 27303 2084
= 0 5
spec 2805 5 2806
spec 25970 5 25975
mp 25968 27307 25977
mp 835 27308 2084
mp 345 27306 27309
mp 27305 27310 2529
intro 27311
mp 886 27304 27312
mp 206 27313 4046
intro 27314
mp 2804 4022 27315
mp 269 21392 27316
mp 8598 27317 21401
mp 1105 2084 27318
spec 225 1 2084
spec 224 5 27320
mp 886 23624 27312
mp 219 27321 27322
mp 1114 27323 2084
mp 349 27319 27324
intro 27325
mp 1133 2123 27326
intro 27327
mp 1136 27302 27328
intro 27329
intro 27330
mp 1114 2084 2084
intro 27332
intro 27333
mp 1116 2084 27334
intro 27335
dne 27336
mp 1114 27331 27337
intro 27338
mp 836 2084 2084
intro 27340
intro 27341
mp 1116 2084 27342
intro 27343
dne 27344
mp 836 27339 27345
intro 27346
mp 1117 2084 2084
intro 27348
intro 27349
mp 1119 2084 27350
intro 27351
dne 27352
mp 1117 27347 27353
intro 27354
mp 1119 2084 2125
intro 27356
dne 27357
mp 254 27355 27358
intro 27359
mp 1120 27360 2084
mp 27301 2084 27361
intro 27362
gen 27363
mp 1122 27292 27364
intro 27365
dne 27366
intro 27367
intro 27368
gen 27369
mp 1142 27289 27370
intro 27371
mp 206 2084 23651
intro 27373
intro 27374
intro 27375
gen 27376
gen 27377
mp 1130 27372 27378
intro 27379
imp 340 89
imp 27381 89
imp 836 27382
imp 27383 89
imp 27384 89
imp 373 27385
imp 27386 89
imp 27387 89
all 27388
imp 27389 89
spec 27388 1 2084
mp 1114 27340 2084
intro 27392
mp 1117 2123 27393
intro 27394
mp 1120 27391 27395
intro 27396
mp 27390 2084 27397
intro 27398
dne 27399
intro 27400
intro 27401
gen 27402
mp 1109 25405 27403
intro 27404
mp 1112 2084 27405
intro 27406
dne 27407
intro 27408
intro 27409
gen 27410
mp 1126 27380 27411
intro 27412
mp 1090 2084 23678
= 8 1081
imp 27415 89
all 27416
imp 27417 89
spec 228 1081 21383
= 1081 0
imp 27420 89
spec 1071 1081 23622
mp 1094 27422 2084
= 0 1081
spec 2805 1081 2806
mp 12445 27425 12459
subst 1095 1081 0 2084 9003
mp 27424 27426 27427
intro 27428
mp 27421 27423 27429
mp 27418 27419 27430
imp 9131 9130
imp 1105 27432
spec 225 830 2084
spec 27433 1 27434
= 48 1081
imp 27436 89
all 27437
imp 27438 89
spec 1078 1081 2084
subst 1094 1 0 2084 2084
mp 27439 27440 27441
mp 27420 27429 27442
intro 27443
mp 206 27444 4046
intro 27445
mp 2804 4022 27446
mp 269 21392 27447
mp 8598 27448 21401
mp 1105 27435 27449
subst 1094 1 830 2084 2084
mp 1085 2084 27451
intro 27452
subst 1306 830 1 2084 8623
mp 1306 27453 27454
intro 27455
mp 9131 27450 27456
mp 9130 27431 27457
intro 27458
intro 27459
gen 27460
mp 1098 27414 27461
intro 27462
mp 1101 27413 27463
intro 27464
+ 1681 1
= 27466 1081
imp 27467 89
all 27468
imp 27469 89
spec 196 1081 2084
= 27466 1681
imp 27472 89
all 27473
imp 27474 89
= 27466 5
imp 27476 89
all 27477
imp 27478 89
imp 27479 27479
imp 27475 27480
= 27466 17
imp 27482 89
all 27483
imp 27484 89
imp 123 27479
imp 27485 27486
all 27487
spec 140 1681 2084
spec 27488 1681 27489
spec 27481 1081 27490
+ 1681 0
= 27492 1681
spec 27473 0 2084
= 27492 1
= 1 1681
subst 27496 1681 8779 9011 9008
= 27492 8628
refl 27492
law 27499
subst 27498 1681 8779 9011 27500
subst 27495 8953 8779 8957 27501
subst 27495 8779 1681 27497 27502
mp 27493 27494 27503
intro 27504
mp 27475 27491 27505
+ 12480 1
= 27507 1081
imp 27508 89
all 27509
imp 27510 89
= 27466 12480
imp 27512 89
all 27513
imp 27514 89
= 27507 5
imp 27516 89
all 27517
imp 27518 89
imp 27519 27479
imp 27515 27520
spec 27488 12480 27489
spec 27521 1081 27522
= 1681 12480
imp 8968 27479
spec 125 1681 2084
spec 27525 12480 27526
subst 8968 8779 12480 25635 9011
mp 27524 27527 27528
mp 27515 27523 27529
* 830 5
+ 27531 1
= 27532 1081
imp 27533 89
all 27534
imp 27535 89
= 27507 27531
imp 27537 89
all 27538
imp 27539 89
* 830 17
= 27507 27541
imp 27542 89
all 27543
imp 27544 89
+ 27541 1
= 27546 5
imp 27547 89
all 27548
imp 27549 89
imp 27550 27519
imp 27545 27551
= 27507 17
imp 27553 89
all 27554
imp 27555 89
imp 123 27519
imp 27556 27557
all 27558
spec 140 12480 2084
spec 27559 1080 27560
spec 27552 1081 27561
imp 1105 27540
imp 1301 27563
= 27546 27531
imp 27565 89
all 27566
imp 27567 89
imp 123 27568
imp 1301 27569
all 27570
= 27546 163
imp 27572 89
all 27573
imp 27574 89
imp 123 27575
imp 25083 27576
all 27577
all 27578
spec 172 830 2084
spec 27579 830 27580
spec 27571 830 27581
spec 27564 1 27582
spec 107 830 2084
mp 1301 27583 27584
mp 269 21392 2084
mp 8598 27586 21401
mp 1105 27585 27587
mp 27540 27562 27588
= 27531 1
imp 27590 27550
spec 125 1080 2084
spec 27591 1081 27592
mp 1082 27593 2084
mp 27536 27589 27594
mp 27511 27530 27595
mp 27470 27506 27596
mp 27470 27471 27597
mp 89 2084 27598
intro 27599
= 830 1081
= 8642 1081
imp 27602 89
all 27603
imp 27604 89
spec 9132 1081 9133
+ 1081 0
= 27607 1081
spec 27603 0 2084
= 27607 1
= 27607 8628
refl 27607
law 27612
subst 27611 1081 8778 9006 27613
subst 27610 8971 8778 8975 27614
subst 27610 8778 1081 12452 27615
mp 27608 27609 27616
intro 27617
mp 27605 27606 27618
= 830 1080
* 830 51
= 1 27621
= 27621 1
= 27621 52
refl 27621
law 27625
subst 27624 830 2018 8621 27626
subst 27623 9337 2018 9367 27627
subst 27622 27621 2018 27628 27626
subst 8666 2018 27621 27629 8621
subst 27620 51 1 25412 27630
subst 8666 1080 1081 2084 27631
mp 27601 27619 27632
mp 89 2084 27633
intro 27634
mp 836 27600 27635
intro 27636
dne 27637
intro 27638
= 0 1080
* 830 0
= 1 27641
= 27641 1
* 2018 0
mul0 2018
law 27645
= 27641 2233
refl 27641
law 27648
subst 27647 830 2018 8621 27649
subst 27643 27644 0 27646 27650
subst 27642 27641 0 27651 27649
subst 27640 0 1 2550 27652
subst 2803 1080 1081 2084 27653
mp 27424 27426 27654
intro 27655
mp 206 27656 4046
intro 27657
mp 2804 4022 27658
mp 269 27639 27659
mp 89 2084 27660
intro 27661
gen 27662
mp 1084 2084 27663
intro 27664
dne 27665
intro 27666
mp 1086 27465 27667
intro 27668
= 1 2225
refl 48
law 27671
subst 27670 48 5 2084 27672
subst 615 48 0 2493 27673
mp 339 2084 27674
intro 27675
gen 27676
mp 1076 2084 27677
intro 27678
dne 27679
intro 27680
gen 27681
mp 1079 27669 27682
intro 27683
+ 163 1
= 27685 17
imp 27686 89
all 27687
imp 27688 89
= 128 163
imp 27690 89
all 27691
imp 27692 89
= 143 161
imp 27694 89
all 27695
imp 27696 89
= 162 5
imp 27698 89
all 27699
imp 27700 89
imp 27701 11053
imp 27697 27702
= 10010 17
imp 27704 89
all 27705
imp 27706 89
imp 123 11286
imp 27707 27708
all 27709
spec 140 17 2084
spec 27710 70 27711
spec 27703 5 27712
= 143 472
imp 27714 89
all 27715
imp 27716 89
imp 269 27717
spec 1068 17 2084
spec 27718 1 27719
mp 269 27720 21395
mp 27693 27713 27721
= 163 1
imp 27723 27701
spec 125 70 2084
spec 27724 5 27725
mp 431 27726 2084
mp 27689 27722 27727
intro 27728
= 163 321
refl 70
law 27731
subst 27730 1 0 2084 27732
subst 27723 2219 0 2488 27733
= 1 163
subst 27735 70 5 2084 27732
subst 615 70 0 27734 27736
mp 339 2084 27737
intro 27738
mp 207 27729 27739
mp 132 2084 27740
intro 27741
gen 27742
mp 433 2084 27743
intro 27744
dne 27745
intro 27746
intro 27747
gen 27748
gen 27749
mp 1073 27684 27750
intro 27751
+ 21848 1
= 27753 69
imp 27754 89
all 27755
imp 27756 89
= 25 21848
imp 27758 89
all 27759
imp 27760 89
= 128 21836
imp 27762 89
all 27763
imp 27764 89
+ 21836 1
= 27766 5
imp 27767 89
all 27768
imp 27769 89
imp 27770 136
imp 27765 27771
spec 11222 12407 11223
spec 27772 59 27773
= 5 12407
imp 615 136
spec 125 5 2084
spec 27776 12407 27777
= 1 21848
refl 12407
law 27780
subst 27779 12407 5 21960 27781
mp 27775 27778 27782
mp 27761 27774 27783
= 27766 163
imp 27785 89
all 27786
imp 27787 89
imp 269 27788
imp 11278 27789
= 162 472
imp 27791 89
all 27792
imp 27793 89
imp 123 27794
imp 11282 27795
all 27796
spec 26099 5 26100
spec 27797 51 27798
spec 27790 1 27799
mp 26069 27800 26115
mp 269 27801 2084
mp 27757 27784 27802
intro 27803
gen 27804
gen 27805
mp 1069 27752 27806
intro 27807
= 1008 20765
imp 27809 89
all 27810
imp 27811 89
= 831 994
imp 27813 89
all 27814
imp 27815 89
imp 836 22790
imp 1581 27817
all 27818
imp 27819 89
imp 27816 27820
imp 27821 89
= 1490 844
imp 27823 89
all 27824
imp 27825 89
= 1490 5
imp 27827 89
all 27828
imp 27829 89
imp 27826 27830
imp 27822 27831
spec 851 730 2084
spec 27832 8 27833
mp 1005 27834 2084
+ 871 868
+ 4300 4295
= 27837 1
+ 7611 7615
* 25 25
* 27840 25
= 27839 27841
spec 876 5 2084
spec 27842 1 27843
+ 4295 4300
= 1 27845
= 27845 1
+ 5706 4324
+ 5720 4337
= 27849 1
+ 5705 4324
+ 5689 27851
+ 5719 4337
+ 5717 27853
= 27854 5738
= 27853 1
+ 5704 4324
+ 5689 27857
+ 5718 4337
+ 5717 27859
= 27860 5738
= 27859 1
+ 2908 4324
+ 5689 27863
+ 2910 4337
+ 5717 27865
= 27866 5738
= 27865 1
+ 2585 21073
+ 2908 21074
= 27870 4355
refl 27869
law 27872
subst 27871 21073 20769 21100 27873
+ 2910 4355
+ 2908 3612
= 27875 27876
spec 6283 2585 6284
spec 27877 4323 27878
subst 27868 27869 20816 27874 27879
refl 27864
law 27881
subst 27867 27863 20816 27880 27882
spec 6292 4324 6299
subst 27862 27864 20817 27883 27884
subst 27862 20817 20807 20818 27885
refl 27858
law 27887
subst 27861 27857 20807 27886 27888
spec 7298 4324 7299
subst 27856 27858 20808 27889 27890
subst 27856 20808 20789 20809 27891
refl 27852
law 27893
subst 27855 27851 20789 27892 27894
spec 7307 4324 7308
subst 27850 27852 20790 27895 27896
subst 27850 20790 20773 20800 27897
+ 5706 871
+ 5720 4300
= 27900 7305
refl 27899
law 27902
subst 27901 871 4324 5676 27903
= 27845 5680
refl 872
law 27906
subst 27905 868 5706 6377 27907
subst 27847 27899 27848 27904 27908
subst 27847 27848 20773 27898 27909
subst 27846 872 20773 27910 27907
+ 4324 5706
+ 4337 5720
= 27913 1
+ 4323 5706
+ 2585 27915
+ 4336 5720
+ 2908 27917
= 27918 4355
= 27917 1
+ 4322 5706
+ 4303 27921
+ 4335 5720
+ 4334 27923
= 27924 4362
= 27923 1
+ 4303 21000
+ 4334 21001
= 27928 4362
refl 27927
law 27930
subst 27929 21000 20965 21024 27931
spec 5633 5706 5639
subst 27926 27927 20966 27932 27933
subst 27926 20966 20924 20993 27934
refl 27922
law 27936
subst 27925 27921 20924 27935 27937
spec 7171 5706 7172
subst 27920 27922 20925 27938 27939
subst 27920 20925 20772 20956 27940
refl 27916
law 27942
subst 27919 27915 20772 27941 27943
spec 7180 5706 7181
subst 27914 27916 20773 27944 27945
+ 4324 868
+ 4337 4295
= 27948 7178
refl 27947
law 27950
subst 27949 868 5706 6377 27951
= 27837 6381
refl 27836
law 27954
subst 27953 871 4324 5676 27955
subst 27838 27947 27912 27952 27956
subst 27838 27912 20773 27946 27957
subst 27838 20773 872 27911 27958
subst 27838 872 874 27844 27959
* 871 868
= 27961 0
= 1008 4104
imp 27963 89
all 27964
imp 27965 89
= 1008 4112
imp 27967 89
all 27968
imp 27969 89
imp 27970 89
imp 27966 27971
imp 27972 89
= 1490 4136
imp 27974 89
all 27975
imp 27976 89
= 1490 4141
imp 27978 89
all 27979
imp 27980 89
imp 27981 89
imp 27977 27982
imp 27983 89
* 4300 1
= 27985 0
+ 4104 1
= 27987 4301
+ 1041 5
= 1490 27989
imp 27990 89
all 27991
imp 27992 89
imp 27988 27993
imp 27986 27994
imp 27984 27995
= 3825 8003
imp 27997 89
all 27998
imp 27999 89
= 3825 8005
imp 28001 89
all 28002
imp 28003 89
imp 28004 89
imp 28000 28005
imp 28006 89
+ 4136 1
+ 4141 5
= 28008 28009
= 3825 18
imp 28011 89
all 28012
imp 28013 89
imp 28010 28014
imp 99 28015
imp 28007 28016
all 28017
= 22404 8051
imp 28019 89
all 28020
imp 28021 89
= 22404 127
imp 28023 89
all 28024
imp 28025 89
imp 28026 89
imp 28022 28027
imp 28028 89
+ 8003 1
= 28030 18
= 22404 18
imp 28032 89
all 28033
imp 28034 89
imp 28031 28035
imp 99 28036
imp 28029 28037
all 28038
all 28039
= 22424 142
imp 28041 89
all 28042
imp 28043 89
= 22424 127
imp 28045 89
all 28046
imp 28047 89
imp 28048 89
imp 28044 28049
imp 28050 89
= 22424 18
imp 28052 89
all 28053
imp 28054 89
imp 902 28055
imp 99 28056
imp 28051 28057
all 28058
all 28059
all 28060
spec 913 730 2084
spec 28061 1034 28062
spec 28040 1042 28063
spec 28018 871 28064
spec 27996 868 28065
= 1008 4103
imp 28067 89
all 28068
imp 28069 89
= 1008 4111
imp 28071 89
all 28072
imp 28073 89
imp 28074 89
imp 28070 28075
imp 28076 89
= 1008 4098
imp 28078 89
all 28079
imp 28080 89
= 1008 4108
imp 28082 89
all 28083
imp 28084 89
imp 28085 89
imp 28081 28086
imp 28087 89
= 1490 4135
imp 28089 89
all 28090
imp 28091 89
= 1490 4140
imp 28093 89
all 28094
imp 28095 89
imp 28096 89
imp 28092 28097
imp 28098 89
= 1490 1026
imp 28100 89
all 28101
imp 28102 89
imp 27830 89
imp 28103 28104
imp 28105 89
+ 4140 5
= 1490 28107
imp 28108 89
all 28109
imp 28110 89
imp 28111 89
imp 27977 28112
imp 28113 89
imp 28106 28114
imp 28099 28115
= 3825 4166
imp 28117 89
all 28118
imp 28119 89
= 3825 4177
imp 28121 89
all 28122
imp 28123 89
imp 28124 89
imp 28120 28125
imp 28126 89
= 3825 17
imp 28128 89
all 28129
imp 28130 89
= 3825 5
imp 28132 89
all 28133
imp 28134 89
imp 28135 89
imp 28131 28136
imp 28137 89
+ 4166 17
= 3825 28139
imp 28140 89
all 28141
imp 28142 89
+ 4177 5
= 3825 28144
imp 28145 89
all 28146
imp 28147 89
imp 28148 89
imp 28143 28149
imp 28150 89
imp 28138 28151
imp 28127 28152
all 28153
= 22404 4206
imp 28155 89
all 28156
imp 28157 89
imp 28158 28027
imp 28159 89
= 22404 17
imp 28161 89
all 28162
imp 28163 89
= 22404 5
imp 28165 89
all 28166
imp 28167 89
imp 28168 89
imp 28164 28169
imp 28170 89
+ 4206 17
= 22404 28172
imp 28173 89
all 28174
imp 28175 89
= 22404 150
imp 28177 89
all 28178
imp 28179 89
imp 28180 89
imp 28176 28181
imp 28182 89
imp 28171 28183
imp 28160 28184
all 28185
all 28186
= 22424 17
imp 28188 89
all 28189
imp 28190 89
= 22424 5
imp 28192 89
all 28193
imp 28194 89
imp 28195 89
imp 28191 28196
imp 28197 89
= 22424 148
imp 28199 89
all 28200
imp 28201 89
= 22424 150
imp 28203 89
all 28204
imp 28205 89
imp 28206 89
imp 28202 28207
imp 28208 89
imp 28198 28209
imp 28051 28210
all 28211
all 28212
all 28213
spec 947 730 2084
spec 28214 1026 28215
spec 28187 1038 28216
spec 28154 1033 28217
spec 28116 1041 28218
= 1008 4093
imp 28220 89
all 28221
imp 28222 89
= 1008 4096
imp 28224 89
all 28225
imp 28226 89
imp 28227 89
imp 28223 28228
imp 28229 89
= 1490 4130
imp 28231 89
all 28232
imp 28233 89
= 1490 4133
imp 28235 89
all 28236
imp 28237 89
imp 28238 89
imp 28234 28239
imp 28240 89
* 4133 5
+ 4131 28242
= 1490 28243
imp 28244 89
all 28245
imp 28246 89
* 4130 5
+ 4138 28248
= 1490 28249
imp 28250 89
all 28251
imp 28252 89
imp 28253 89
imp 28247 28254
imp 28255 89
imp 28241 28256
= 3825 4161
imp 28258 89
all 28259
imp 28260 89
= 3825 4164
imp 28262 89
all 28263
imp 28264 89
imp 28265 89
imp 28261 28266
imp 28267 89
* 4161 17
* 4164 5
+ 28269 28270
= 3825 28271
imp 28272 89
all 28273
imp 28274 89
* 4164 17
* 4161 5
+ 28276 28277
= 3825 28278
imp 28279 89
all 28280
imp 28281 89
imp 28282 89
imp 28275 28283
imp 28284 89
imp 28268 28285
all 28286
= 22404 4201
imp 28288 89
all 28289
imp 28290 89
imp 28291 28027
imp 28292 89
* 4201 17
+ 28294 163
= 22404 28295
imp 28296 89
all 28297
imp 28298 89
* 4201 5
+ 541 28300
= 22404 28301
imp 28302 89
all 28303
imp 28304 89
imp 28305 89
imp 28299 28306
imp 28307 89
imp 28293 28308
all 28309
all 28310
= 22424 949
imp 28312 89
all 28313
imp 28314 89
= 22424 954
imp 28316 89
all 28317
imp 28318 89
imp 28319 89
imp 28315 28320
imp 28321 89
imp 28051 28322
all 28323
all 28324
all 28325
spec 966 730 2084
spec 28326 1021 28327
spec 28311 1024 28328
spec 28287 438 28329
spec 28257 142 28330
= 1008 730
imp 28332 89
all 28333
imp 28334 89
= 1008 438
imp 28336 89
all 28337
imp 28338 89
imp 28339 89
imp 28335 28340
imp 28341 89
= 1490 989
imp 28343 89
all 28344
imp 28345 89
= 1490 730
imp 28347 89
all 28348
imp 28349 89
imp 28350 89
imp 28346 28351
imp 28352 89
+ 2453 1523
= 1490 28354
imp 28355 89
all 28356
imp 28357 89
+ 4132 1501
= 1490 28359
imp 28360 89
all 28361
imp 28362 89
imp 28363 89
imp 28358 28364
imp 28365 89
imp 28353 28366
= 3825 994
imp 28368 89
all 28369
imp 28370 89
= 3825 989
imp 28372 89
all 28373
imp 28374 89
imp 28375 89
imp 28371 28376
imp 28377 89
+ 1488 1501
= 3825 28379
imp 28380 89
all 28381
imp 28382 89
+ 21549 10788
= 3825 28384
imp 28385 89
all 28386
imp 28387 89
imp 28388 89
imp 28383 28389
imp 28390 89
imp 28378 28391
all 28392
= 22404 1577
imp 28394 89
all 28395
imp 28396 89
imp 28397 28027
imp 28398 89
+ 22095 163
= 22404 28400
imp 28401 89
all 28402
imp 28403 89
+ 541 10817
= 22404 28405
imp 28406 89
all 28407
imp 28408 89
imp 28409 89
imp 28404 28410
imp 28411 89
imp 28399 28412
all 28413
all 28414
spec 28326 438 28327
spec 28415 142 28416
spec 28393 438 28417
spec 28367 142 28418
= 1490 8492
imp 28420 89
all 28421
imp 28422 89
imp 28346 28104
imp 28424 89
imp 28423 28425
imp 7477 28426
imp 28014 28138
imp 99 28428
all 28429
spec 974 730 2084
spec 28430 438 28431
spec 28427 142 28432
mp 1007 28433 2084
mp 1013 28434 2084
mp 28342 28419 28435
mp 28230 28331 28436
mp 28088 28219 28437
= 1008 4099
imp 28439 89
all 28440
imp 28441 89
= 1008 4101
imp 28443 89
all 28444
imp 28445 89
imp 28446 89
imp 28442 28447
imp 28448 89
= 1490 1021
imp 28450 89
all 28451
imp 28452 89
= 1490 1024
imp 28454 89
all 28455
imp 28456 89
imp 28457 89
imp 28453 28458
imp 28459 89
* 1024 5
+ 1022 28461
= 1490 28462
imp 28463 89
all 28464
imp 28465 89
* 1021 5
+ 1036 28467
= 1490 28468
imp 28469 89
all 28470
imp 28471 89
imp 28472 89
imp 28466 28473
imp 28474 89
imp 28460 28475
= 3825 4093
imp 28477 89
all 28478
imp 28479 89
= 3825 4096
imp 28481 89
all 28482
imp 28483 89
imp 28484 89
imp 28480 28485
imp 28486 89
* 4093 17
* 4096 5
+ 28488 28489
= 3825 28490
imp 28491 89
all 28492
imp 28493 89
* 4096 17
* 4093 5
+ 28495 28496
= 3825 28497
imp 28498 89
all 28499
imp 28500 89
imp 28501 89
imp 28494 28502
imp 28503 89
imp 28487 28504
all 28505
= 22404 4130
imp 28507 89
all 28508
imp 28509 89
imp 28510 28027
imp 28511 89
* 4130 17
+ 28513 163
= 22404 28514
imp 28515 89
all 28516
imp 28517 89
+ 541 28248
= 22404 28519
imp 28520 89
all 28521
imp 28522 89
imp 28523 89
imp 28518 28524
imp 28525 89
imp 28512 28526
all 28527
all 28528
spec 28326 1029 28327
spec 28529 1031 28530
spec 28506 127 28531
spec 28476 17 28532
= 1008 142
imp 28534 89
all 28535
imp 28536 89
= 1008 127
imp 28538 89
all 28539
imp 28540 89
imp 28541 89
imp 28537 28542
imp 28543 89
= 1490 438
imp 28545 89
all 28546
imp 28547 89
= 1490 142
imp 28549 89
all 28550
imp 28551 89
imp 28552 89
imp 28548 28553
imp 28554 89
+ 1019 472
= 1490 28556
imp 28557 89
all 28558
imp 28559 89
+ 1023 439
= 1490 28561
imp 28562 89
all 28563
imp 28564 89
imp 28565 89
imp 28560 28566
imp 28567 89
imp 28555 28568
= 3825 730
imp 28570 89
all 28571
imp 28572 89
= 3825 438
imp 28574 89
all 28575
imp 28576 89
imp 28577 89
imp 28573 28578
imp 28579 89
+ 3814 439
= 3825 28581
imp 28582 89
all 28583
imp 28584 89
+ 1521 1523
= 3825 28586
imp 28587 89
all 28588
imp 28589 89
imp 28590 89
imp 28585 28591
imp 28592 89
imp 28580 28593
all 28594
= 22404 989
imp 28596 89
all 28597
imp 28598 89
imp 28599 28027
imp 28600 89
+ 21549 163
= 22404 28602
imp 28603 89
all 28604
imp 28605 89
+ 541 1501
= 22404 28607
imp 28608 89
all 28609
imp 28610 89
imp 28611 89
imp 28606 28612
imp 28613 89
imp 28601 28614
all 28615
all 28616
spec 28326 127 28327
spec 28617 17 28618
spec 28595 127 28619
spec 28569 17 28620
= 1490 8333
imp 28622 89
all 28623
imp 28624 89
imp 28548 28104
imp 28626 89
imp 28625 28627
imp 2503 28628
spec 28430 127 28431
spec 28629 17 28630
mp 980 28631 2084
mp 1018 28632 2084
mp 28544 28621 28633
mp 28449 28533 28634
mp 28077 28438 28635
mp 27973 28066 28636
* 868 871
= 28638 0
* 4295 1
= 28640 0
* 1 4295
= 28642 0
imp 28641 28643
spec 978 868 2084
spec 28644 871 28645
* 864 866
= 28647 0
* 4291 4293
= 28649 0
* 4293 1
+ 4292 28651
* 4291 1
+ 4298 28653
* 28652 28654
= 28655 0
imp 4265 28656
imp 28650 28657
* 1029 1031
= 28659 0
* 1029 5
* 1031 1
+ 28661 28662
* 1031 5
* 1029 1
+ 28664 28665
* 28663 28666
= 28667 0
imp 99 28668
imp 28660 28669
all 28670
* 4099 17
= 28672 0
* 4099 5
+ 28674 70
* 4099 1
+ 69 28676
* 28675 28677
= 28678 0
imp 99 28679
imp 28673 28680
all 28681
all 28682
spec 987 864 2084
spec 28683 866 28684
spec 28671 5 28685
spec 28658 1 28686
+ 1028 59
+ 4283 70
* 28688 28689
= 28690 0
imp 4265 28691
imp 6905 28692
+ 472 70
+ 69 474
* 28694 28695
= 28696 0
imp 99 28697
imp 2352 28698
all 28699
all 28700
spec 987 5 2084
spec 28701 1 28702
spec 985 5 28703
spec 28693 1 28704
mp 99 28705 2084
mp 99 28706 2084
mp 28648 28687 28707
mp 99 28708 2084
mp 28639 28646 28709
mp 27962 28637 28710
mp 1044 28711 2084
subst 27830 27836 874 27960 28712
mp 27812 27835 28713
intro 28714
intro 28715
intro 28716
intro 28717
intro 28718
intro 28719
intro 28720
gen 28721
gen 28722
gen 28723
gen 28724
gen 28725
gen 28726
gen 28727
mp 1062 27808 28728
intro 28729
* 949 954
= 28731 1
* 541 864
* 59 1029
+ 28733 28734
* 1 4291
* 69 4099
+ 28736 28737
= 28738 0
subst 2510 541 0 2084 2512
* 0 4291
* 1 4099
+ 28741 28742
= 28743 0
subst 25955 59 0 2084 25957
* 0 4099
+ 28741 28746
= 28747 1
* 0 1029
+ 0 28749
+ 0 28746
= 28751 2
= 28746 1
* 0 1364
spec 49 1364 2084
= 28746 48
refl 28749
law 28757
subst 28756 1029 1364 5356 28758
subst 28753 28754 0 28755 28759
refl 28750
law 28761
subst 28752 28749 0 28760 28762
+ 1 28746
= 28747 28764
* 0 864
= 28741 1
* 0 1369
spec 49 1369 2084
= 28741 48
refl 28766
law 28771
subst 28770 864 1369 5651 28772
subst 28767 28768 0 28769 28773
+ 28766 28749
refl 28775
law 28776
subst 28765 28766 0 28774 28777
subst 28748 28750 2631 28763 28778
subst 28748 2631 0 2633 28779
subst 28744 0 59 28745 28780
subst 28739 0 541 28740 28781
* 1 754
* 1 28783
* 1 4334
* 5 1027
* 1 28786
* 5 754
* 5 28788
+ 28787 28789
+ 28785 28790
+ 28784 28791
* 599 4291
+ 28793 28737
= 1 28794
= 28794 1
+ 28784 28789
+ 28785 28787
+ 28797 28798
* 5 3279
* 5 28800
* 17 3279
* 17 28802
+ 28801 28803
* 5 4304
* 5 3141
+ 28805 28806
+ 28804 28807
= 28808 1
+ 28789 28798
+ 28784 28810
+ 28803 28807
+ 28801 28812
+ 28801 1
= 28813 28814
= 28812 1
+ 28789 28787
+ 28785 28817
+ 28803 28806
+ 28805 28819
+ 28805 1
= 28820 28821
+ 28803 1
+ 1 28803
= 28823 28824
spec 15 28789 2084
spec 28825 28787 28826
refl 28818
law 28828
subst 28822 28817 28790 28827 28829
+ 28803 28821
+ 28805 28823
= 28831 28832
* 127 1023
* 127 28834
+ 28835 8
+ 28835 1
+ 5 28837
= 28836 28838
all 28839
spec 34 28789 2084
spec 28840 28785 28841
spec 28833 28787 28842
subst 28816 28818 28791 28830 28843
refl 28811
law 28845
subst 28815 28810 28791 28844 28846
+ 28804 1
+ 28801 28823
= 28848 28849
* 17 1023
* 17 28851
+ 28852 5
+ 28853 1
+ 28852 8
= 28854 28855
all 28856
spec 23 28784 2084
spec 28857 28789 28858
spec 28850 28798 28859
subst 28809 28811 28792 28847 28860
+ 28797 28734
+ 28804 28737
= 28863 28848
= 28737 1
* 64 1364
* 4283 5283
= 28867 1
* 64 1028
* 64 1027
+ 28869 28870
* 4283 1027
* 4283 1020
+ 28872 28873
= 28874 1
+ 28785 28870
+ 28805 28873
= 28877 28821
spec 4914 1027 4915
refl 28876
law 28880
subst 28878 28870 28787 28879 28881
+ 1 28873
= 28874 28883
spec 4914 1028 4915
refl 28871
law 28886
subst 28884 28869 28785 28885 28887
subst 28875 28876 28798 28882 28888
* 4283 2738
+ 28872 4912
= 28890 28891
spec 21234 1028 21235
spec 28892 1027 28893
subst 28868 28871 28798 28889 28894
* 64 1029
* 4283 4099
= 28897 4912
refl 28896
law 28899
subst 28898 1029 1364 5356 28900
= 28737 28742
refl 28734
law 28903
subst 28902 59 64 4944 28904
subst 28865 28896 28866 28901 28905
subst 28865 28866 28798 28895 28906
refl 28862
law 28908
subst 28864 28734 28798 28907 28909
+ 1 28737
= 28794 28911
= 28793 1
* 754 1369
* 3279 4286
= 28915 1
* 754 863
* 754 843
+ 28917 28918
* 3279 843
* 3279 1028
+ 28920 28921
= 28922 1
+ 28784 28918
+ 28801 28921
= 28925 28814
= 28921 1
* 5 21477
* 17 28928
* 17 749
* 127 28930
= 28931 1
* 5 21478
* 127 749
* 17 28934
= 28935 70
= 28934 1
* 4283 127
spec 21500 127 21501
* 541 142
= 28940 5304
refl 21483
law 28942
subst 28941 69 4283 21452 28943
= 1 28940
* 127 70
= 707 28946
spec 3171 5 3172
spec 28947 127 28948
subst 28945 21483 21478 28949 28943
subst 28937 21483 28938 28944 28950
subst 28937 28938 28788 28939 28951
refl 28933
law 28953
subst 28936 21478 28788 28952 28954
* 4283 21477
spec 21500 21477 21501
* 69 21477
* 541 749
* 1 749
= 28959 28960
refl 28958
law 28962
subst 28961 69 4283 21452 28963
= 1 28959
spec 28947 21477 28948
subst 28965 28958 28929 28966 28963
subst 28932 28958 28956 28964 28967
subst 28932 28956 28933 28957 28968
subst 28932 28933 28789 28955 28969
* 127 843
* 17 28971
* 142 1028
* 127 28973
= 28974 321
= 28973 1
* 5 163
* 17 161
= 28978 70
refl 28977
law 28980
subst 28979 163 21477 26636 28981
* 21477 5
* 749 1
* 17 474
= 28984 28985
spec 2925 127 2926
spec 28986 5 28987
* 163 5
* 161 17
= 28990 2696
refl 28989
law 28992
subst 28991 163 21477 26636 28993
= 1 28990
* 161 1
* 142 70
= 28996 28997
spec 3307 5 3308
spec 28998 5 28999
subst 28995 28989 28971 29000 28993
subst 28976 28989 28983 28994 29001
subst 28976 28983 28977 28988 29002
subst 28976 28977 28928 28982 29003
refl 28972
law 29005
subst 28975 28971 28928 29004 29006
spec 5300 843 5301
subst 28927 28972 28929 29007 29008
subst 28927 28929 28789 28970 29009
refl 28924
law 29011
subst 28926 28918 28789 29010 29012
+ 1 28921
= 28922 29014
= 28920 1
* 1 2755
* 17 29017
* 5 2965
* 127 29019
= 29020 1
* 17 2755
* 1 29022
* 127 2965
* 5 29024
= 29025 59
= 29024 1
* 2696 127
* 21477 1
* 5 321
= 29029 29030
spec 85 17 2604
spec 29031 127 29032
* 70 127
* 163 142
= 29035 5304
refl 29034
law 29037
subst 29036 70 2696 21495 29038
= 1 29035
spec 3171 1 3172
spec 2924 127 29041
subst 29040 29034 29022 29042 29038
subst 29027 29034 29028 29039 29043
subst 29027 29028 28783 29033 29044
refl 29023
law 29046
subst 29026 29022 28783 29045 29047
* 2696 2755
spec 29031 2755 29032
* 70 2755
* 163 2965
* 1 2965
= 29052 29053
refl 29051
law 29055
subst 29054 70 2696 21495 29056
= 1 29052
spec 2924 2755 29041
subst 29058 29051 29018 29059 29056
subst 29021 29051 29049 29057 29060
subst 29021 29049 29023 29050 29061
subst 29021 29023 28784 29048 29062
* 127 863
* 17 29064
* 142 843
* 127 29066
= 29067 321
= 29066 1
* 1 321
* 5 472
= 29071 59
spec 5306 1 5307
refl 29070
law 29074
subst 29072 321 2755 29073 29075
* 2755 1
* 2965 1
* 5 474
= 29078 29079
spec 85 127 2604
spec 29080 1 29081
* 321 1
* 472 5
= 29084 64
refl 29083
law 29086
subst 29085 321 2755 29073 29087
= 1 29084
spec 3307 1 3308
spec 3170 1 29090
subst 29089 29083 29064 29091 29087
subst 29069 29083 29077 29088 29092
subst 29069 29077 29070 29082 29093
subst 29069 29070 29017 29076 29094
refl 29065
law 29096
subst 29068 29064 29017 29095 29097
spec 5300 863 5301
subst 29016 29065 29018 29098 29099
subst 29016 29018 28784 29063 29100
refl 28919
law 29102
subst 29015 28917 28784 29101 29103
subst 28923 28924 28797 29013 29104
* 3279 1169
+ 28920 5298
= 29106 29107
* 1023 8
* 1023 5
+ 29110 3301
= 29109 29111
all 29112
spec 74 754 2084
spec 29113 863 29114
spec 29108 843 29115
subst 28916 28919 28797 29105 29116
* 754 864
* 3279 4291
= 29119 5298
refl 29118
law 29121
subst 29120 864 1369 5651 29122
= 28793 28736
refl 28733
law 29125
subst 29124 541 754 5308 29126
subst 28913 29118 28914 29123 29127
subst 28913 28914 28797 29117 29128
refl 28735
law 29130
subst 28912 28733 28797 29129 29131
subst 28796 28862 28799 28910 29132
subst 28796 28799 28792 28861 29133
subst 28795 28735 28792 29134 29131
+ 2696 21477
+ 2755 4283
* 29136 29137
+ 21477 749
+ 2965 754
* 29139 29140
= 29141 1
+ 28784 28785
+ 29143 28790
+ 28801 28805
+ 29145 1
+ 28801 28821
= 29146 29147
spec 28857 28785 28858
spec 29148 28790 29149
* 2696 29137
* 21477 29137
+ 29151 29152
* 21477 29140
* 749 29140
+ 29154 29155
= 29156 1
+ 29143 29152
+ 29145 29155
= 29159 29146
= 29155 1
* 21477 2755
* 21477 4283
+ 29162 29163
* 749 2965
* 749 754
+ 29165 29166
= 29167 1
+ 28787 29163
+ 28806 29166
+ 28806 1
= 29170 29171
= 29166 1
* 127 4283
* 5 29174
* 142 754
* 17 29176
= 29177 70
= 29176 1
* 17 599
= 29180 70
refl 21470
law 29182
subst 29181 541 754 5308 29183
* 21477 17
spec 28986 17 28987
* 163 17
* 161 127
= 29188 2755
refl 29187
law 29190
subst 29189 163 21477 26636 29191
= 1 29188
spec 28998 17 28999
subst 29193 29187 29174 29194 29191
subst 29179 29187 29185 29192 29195
subst 29179 29185 21470 29186 29196
subst 29179 21470 28788 29184 29197
refl 29175
law 29199
subst 29178 29174 28788 29198 29200
spec 28986 4283 28987
subst 29173 29175 28789 29201 29202
refl 29169
law 29204
subst 29172 29163 28789 29203 29205
+ 1 29166
= 29167 29207
= 29165 1
* 1 1027
* 5 29210
* 17 2963
= 29212 1
* 59 1027
* 69 1020
* 1 1020
= 29215 29216
refl 29214
law 29218
subst 29217 59 64 4944 29219
= 1 29215
spec 84 1027 4976
subst 29221 29214 29211 29222 29219
subst 29213 29214 28870 29220 29223
subst 29213 28870 28787 28879 29224
* 127 2755
* 5 29226
* 17 3012
= 29228 70
= 3012 1
* 2755 127
spec 29080 127 29081
* 321 127
= 3020 5304
refl 29233
law 29235
subst 29234 321 2755 29073 29236
= 1 3020
spec 3170 127 29090
subst 29238 29233 29226 29239 29236
subst 29230 29233 29231 29237 29240
subst 29230 29231 29210 29232 29241
refl 29227
law 29243
subst 29229 29226 29210 29242 29244
spec 28986 2755 28987
subst 29209 29227 29211 29245 29246
subst 29209 29211 28787 29225 29247
refl 29164
law 29249
subst 29208 29162 28787 29248 29250
subst 29168 29169 28790 29206 29251
+ 2965 1
* 749 29253
+ 29165 28984
= 29254 29255
* 3146 8
* 3146 5
+ 29258 3165
= 29257 29259
all 29260
spec 74 21477 2084
spec 29261 2755 29262
spec 29256 4283 29263
subst 29161 29164 28790 29252 29264
refl 29158
law 29266
subst 29160 29152 28790 29265 29267
+ 1 29155
= 29156 29269
= 29154 1
* 2696 4283
+ 29049 29272
* 21477 2965
* 21477 754
+ 29274 29275
= 29276 1
+ 28784 29272
+ 28801 29275
= 29279 28814
= 29275 1
* 1 4967
* 5 5295
= 29283 59
= 5295 1
spec 21500 17 21501
= 5303 2755
refl 4970
law 29288
subst 29287 69 4283 21452 29289
= 1 5303
spec 28947 17 28948
subst 29291 4970 4967 29292 29289
subst 29285 4970 4906 29290 29293
subst 29285 4906 4334 29286 29294
refl 29282
law 29296
subst 29284 4967 4334 29295 29297
spec 29031 4283 29032
subst 29281 29282 28785 29298 29299
refl 29278
law 29301
subst 29280 29272 28785 29300 29302
+ 1 29275
= 29276 29304
= 29274 1
subst 29306 29023 28784 29048 29050
refl 29273
law 29308
subst 29305 29049 28784 29307 29309
subst 29277 29278 29143 29303 29310
* 21477 29253
+ 29274 29029
= 29312 29313
* 749 8
* 749 5
+ 29316 28984
= 29315 29317
all 29318
spec 74 2696 2084
spec 29319 2755 29320
spec 29314 4283 29321
subst 29271 29273 29143 29311 29322
refl 29153
law 29324
subst 29270 29151 29143 29323 29325
subst 29157 29158 29144 29268 29326
* 29139 1
+ 29029 28984
= 29328 29329
+ 749 5
* 29331 1
+ 28984 59
= 29332 29333
all 29334
spec 80 2696 2084
spec 29335 21477 29336
spec 29330 29137 29337
subst 29142 29153 29144 29327 29338
subst 29142 29144 28792 29150 29339
* 29136 854
* 29139 954
= 29342 29328
= 954 1
+ 4283 2755
+ 754 1
+ 1 754
= 29346 29347
spec 15 4283 2084
spec 29348 2755 29349
+ 4283 321
+ 754 472
= 29352 29346
refl 29351
law 29354
subst 29353 321 2755 29073 29355
+ 1 472
= 954 29357
refl 854
law 29359
subst 29358 69 4283 21452 29360
subst 29344 29351 29345 29356 29361
subst 29344 29345 29137 29350 29362
refl 29341
law 29364
subst 29343 854 29137 29363 29365
* 1 954
= 28731 29367
= 949 1
+ 21477 2696
spec 26632 2696 26633
+ 21477 70
+ 749 163
= 29373 26630
refl 29372
law 29375
subst 29374 70 2696 21495 29376
+ 1 163
= 949 29378
refl 853
law 29380
subst 29379 163 21477 26636 29381
subst 29369 29372 29370 29377 29382
subst 29369 29370 29136 29371 29383
refl 981
law 29385
subst 29368 853 29136 29384 29386
subst 28732 29341 29138 29366 29387
subst 28732 29138 28792 29340 29388
subst 28732 28792 28735 29135 29389
subst 28732 28735 0 28782 29390
intro 29391
intro 29392
gen 29393
gen 29394
gen 29395
gen 29396
mp 988 28730 29397
intro 29398
subst 25954 59 0 2084 25958
intro 29400
gen 29401
gen 29402
mp 979 29399 29403
intro 29404
= 17 25
subst 29406 0 1 2550 2524
subst 340 5 8 29407 2528
subst 2148 8 5 29408 2084
mp 403 2084 29409
spec 102 17 2084
subst 2148 0 1 2550 29411
mp 411 29410 29412
intro 29413
intro 29414
mp 206 29415 11891
mp 970 2084 29416
intro 29417
subst 2148 0 5 2529 29411
mp 403 2084 29419
= 5 13
subst 29421 0 5 2529 2545
subst 1106 1 8 29422 2549
subst 2148 8 1 29423 2084
mp 411 29420 29424
intro 29425
mp 970 2084 29426
intro 29427
mp 886 29418 29428
intro 29429
dne 29430
intro 29431
mp 887 29432 12268
intro 29433
intro 29434
gen 29435
gen 29436
gen 29437
mp 975 29405 29438
intro 29439
= 441 163
imp 29441 89
all 29442
imp 29443 89
= 441 161
imp 29445 89
all 29446
imp 29447 89
= 1881 1498
imp 29449 89
all 29450
imp 29451 89
= 1881 26719
imp 29453 89
all 29454
imp 29455 89
imp 11365 29456
imp 29452 29457
= 1008 17
imp 29459 89
all 29460
imp 29461 89
= 1008 5
imp 29463 89
all 29464
imp 29465 89
imp 29466 1048
imp 29462 29467
all 29468
spec 918 142 2084
spec 29469 163 29470
spec 29458 70 29471
= 1881 438
imp 29473 89
all 29474
imp 29475 89
= 1881 439
imp 29477 89
all 29478
imp 29479 89
imp 29476 29480
= 1008 69
imp 29482 89
all 29483
imp 29484 89
imp 29462 29485
all 29486
spec 800 142 2084
spec 29487 127 29488
spec 29481 5 29489
mp 894 29490 2084
mp 29448 29472 29491
= 1881 142
imp 29493 89
all 29494
imp 29495 89
= 1881 472
imp 29497 89
all 29498
imp 29499 89
imp 29496 29500
spec 29487 17 29488
spec 29501 1 29502
mp 898 29503 2084
mp 29444 29492 29504
mp 953 2084 29505
= 441 472
imp 29507 89
all 29508
imp 29509 89
= 441 541
imp 29511 89
all 29512
imp 29513 89
= 1881 599
imp 29515 89
all 29516
imp 29517 89
+ 599 5
= 1881 29519
imp 29520 89
all 29521
imp 29522 89
imp 11365 29523
imp 29518 29524
spec 29469 69 29470
spec 29525 321 29526
spec 29501 5 29502
mp 898 29528 2084
mp 29514 29527 29529
spec 29481 1 29489
mp 894 29531 2084
mp 29510 29530 29532
mp 958 29506 29533
intro 29534
intro 29535
mp 898 2084 2084
intro 29537
intro 29538
mp 900 2084 29539
intro 29540
dne 29541
mp 898 29536 29542
intro 29543
mp 894 2084 2084
intro 29545
intro 29546
mp 900 2084 29547
intro 29548
dne 29549
mp 894 29544 29550
intro 29551
mp 901 29552 2084
intro 29553
gen 29554
gen 29555
gen 29556
gen 29557
gen 29558
mp 967 29440 29559
intro 29560
= 1881 8333
imp 29562 89
all 29563
imp 29564 89
imp 11365 29565
imp 29476 29566
spec 29469 127 29470
spec 29567 5 29568
mp 894 29569 2084
mp 923 29570 2084
mp 934 2084 29571
= 1881 9989
imp 29573 89
all 29574
imp 29575 89
imp 11365 29576
imp 29496 29577
spec 29469 17 29470
spec 29578 1 29579
mp 898 29580 2084
mp 927 29581 2084
mp 938 29572 29582
intro 29583
intro 29584
mp 927 2084 2084
intro 29586
intro 29587
mp 929 2084 29588
intro 29589
dne 29590
mp 927 29585 29591
intro 29592
mp 923 2084 2084
intro 29594
intro 29595
mp 929 2084 29596
intro 29597
dne 29598
mp 923 29593 29599
intro 29600
mp 930 29601 2084
intro 29602
mp 898 29603 29542
intro 29604
mp 894 29605 29550
intro 29606
mp 901 29607 2084
intro 29608
intro 29609
gen 29610
gen 29611
gen 29612
gen 29613
gen 29614
mp 948 29561 29615
intro 29616
= 474 856
imp 29618 89
all 29619
imp 29620 89
* 142 8
= 29622 856
spec 25152 8 2084
* 438 18
= 29625 1
+ 472 474
+ 1521 439
= 29628 1
= 440 143
refl 484
law 29631
subst 29630 474 17 2084 29632
+ 1 439
= 29628 29634
refl 29627
law 29636
subst 29635 472 127 2084 29637
subst 29629 484 856 29633 29638
* 438 25
+ 1521 441
= 29640 29641
* 730 8
+ 1523 1881
= 29643 29644
all 29645
spec 74 142 2084
spec 29646 5 29647
spec 29642 1 29648
subst 29626 29627 856 29639 29649
mp 29623 29624 29650
intro 29651
mp 25154 2084 29652
intro 29653
gen 29654
mp 2153 2084 29655
intro 29656
dne 29657
mp 29621 2084 29658
intro 29659
gen 29660
mp 402 2084 29661
intro 29662
dne 29663
intro 29664
intro 29665
gen 29666
gen 29667
gen 29668
mp 919 29617 29669
intro 29670
= 1881 150
imp 29672 89
all 29673
imp 29674 89
= 441 856
imp 29676 89
all 29677
imp 29678 89
imp 29576 11365
imp 29496 29680
imp 1048 29466
imp 29462 29682
all 29683
spec 415 142 2084
spec 29684 17 29685
spec 29681 5 29686
mp 898 29687 2084
= 142 1
= 1 9989
subst 11279 0 1 2550 26808
refl 128
law 29692
subst 29690 128 127 29691 29693
subst 29689 128 18 2084 29694
subst 11365 127 18 29695 2084
mp 29679 29688 29696
subst 11365 5 2271 2524 29697
subst 29675 0 1 2550 29698
intro 29699
mp 206 29700 11891
mp 906 2084 29701
intro 29702
= 1881 4076
imp 29704 89
all 29705
imp 29706 89
= 441 9989
imp 29708 89
all 29709
imp 29710 89
imp 29565 11365
imp 29476 29712
spec 29684 127 29685
spec 29713 1 29714
mp 894 29715 2084
subst 29690 128 18 2084 29693
= 1 856
subst 11275 0 5 2529 2497
refl 18
law 29720
subst 29718 18 17 29719 29721
subst 11405 18 128 29717 29722
subst 11365 17 128 29723 2084
mp 29711 29716 29724
subst 11365 1 2 2545 29725
subst 29707 0 5 2529 29726
mp 906 2084 29727
intro 29728
mp 886 29703 29729
intro 29730
dne 29731
intro 29732
mp 887 29733 12268
intro 29734
mp 898 29735 29542
intro 29736
mp 894 29737 29550
intro 29738
mp 901 29739 2084
intro 29740
intro 29741
intro 29742
gen 29743
gen 29744
gen 29745
gen 29746
gen 29747
mp 914 29671 29748
intro 29749
= 0 59
spec 2805 59 2806
= 265 163
imp 29753 89
all 29754
imp 29755 89
imp 269 29756
imp 320 29757
spec 884 5 2084
spec 29758 1 29759
imp 27305 89
= 2 17
imp 29762 89
all 29763
imp 29764 89
spec 4018 5 4019
spec 112 5 2084
mp 29765 29766 29767
subst 206 0 5 2084 4045
mp 339 2084 29769
intro 29770
mp 29761 29768 29771
mp 345 29760 29772
mp 269 29773 21395
mp 881 29752 29774
mp 29751 29775 28745
intro 29776
dne 29777
mp 206 2084 29778
intro 29779
mp 339 2084 2084
intro 29781
dne 29782
mp 206 2084 29783
intro 29784
mp 886 29780 29785
intro 29786
dne 29787
intro 29788
intro 29789
gen 29790
gen 29791
mp 890 29750 29792
intro 29793
+ 1149 1
= 29795 69
imp 29796 89
all 29797
imp 29798 89
= 29795 5
imp 29800 89
all 29801
imp 29802 89
imp 29803 269
imp 1153 29804
spec 25973 1149 25974
spec 29805 59 29806
= 51 1149
imp 8597 269
spec 125 51 2084
spec 29809 1149 29810
mp 29808 29811 27282
mp 1153 29807 29812
= 29795 163
imp 29814 89
all 29815
imp 29816 89
imp 269 29817
imp 320 29818
+ 12764 1
= 29820 472
imp 29821 89
all 29822
imp 29823 89
imp 123 29824
imp 658 29825
all 29826
= 29820 163
imp 29828 89
all 29829
imp 29830 89
imp 123 29831
imp 320 29832
all 29833
all 29834
spec 172 51 2084
spec 29835 5 29836
spec 29827 51 29837
spec 29819 1 29838
mp 345 29839 2084
mp 269 29840 2084
mp 29799 29813 29841
intro 29842
intro 29843
gen 29844
gen 29845
mp 885 29794 29846
intro 29847
+ 864 866
* 29849 8
= 21306 20765
+ 4291 4293
= 1 29852
+ 28688 28689
* 18 25
= 29854 29855
+ 28694 28695
* 148 8
= 29857 29858
all 29859
all 29860
spec 861 5 2084
spec 29861 1 29862
spec 859 5 29863
spec 29856 1 29864
refl 29849
law 29866
subst 29853 29849 873 29865 29867
subst 29851 873 29849 29868 21370
+ 28652 28654
* 29852 25
= 29870 29871
+ 28663 28666
+ 1029 1031
* 29874 8
= 29873 29875
all 29876
+ 28675 28677
+ 4099 17
* 29879 8
= 29878 29880
all 29881
all 29882
spec 861 864 2084
spec 29883 866 29884
spec 29877 5 29885
spec 29872 1 29886
subst 27847 29850 874 29869 29887
gen 29888
gen 29889
mp 877 29848 29890
intro 29891
+ 949 954
= 29893 1
+ 4283 21477
+ 2755 29895
+ 2696 29896
* 1014 18
= 1 29898
= 29898 1
* 1805 13
* 11229 4076
= 29902 1
+ 2696 4283
+ 2755 21477
+ 29904 29905
+ 21477 754
+ 2965 749
+ 29907 29908
= 29909 1
+ 4283 29905
+ 2696 29911
+ 754 29908
+ 21477 29913
+ 21477 1
= 29914 29915
+ 754 29253
+ 2965 29346
= 29917 29918
+ 3279 8
+ 5 5400
= 29920 29921
all 29922
spec 34 4283 2084
spec 29923 2755 29924
spec 29919 21477 29925
refl 29912
law 29927
subst 29916 29911 29896 29926 29928
+ 29907 1
+ 21477 29346
= 29930 29931
+ 29331 1
+ 749 8
= 29933 29934
all 29935
spec 23 2696 2084
spec 29936 4283 29937
spec 29932 29905 29938
subst 29910 29912 29897 29929 29939
* 17 13
* 127 13
+ 29941 29942
* 127 4076
* 142 4076
+ 29944 29945
= 29946 1
+ 29904 29942
+ 29907 29945
= 29949 29930
= 29945 1
+ 321 163
+ 472 161
= 29953 1
+ 2755 163
+ 2965 161
= 29956 29253
refl 29955
law 29958
subst 29957 163 21477 26636 29959
= 29953 26785
refl 29952
law 29962
subst 29961 321 2755 29073 29963
subst 29954 29955 29905 29960 29964
= 29622 29627
* 438 8
+ 439 441
= 29967 29968
all 29969
spec 74 127 2084
spec 29970 1 29971
spec 29966 5 29972
subst 29951 29952 29905 29965 29973
refl 29948
law 29975
subst 29950 29942 29905 29974 29976
+ 1 29945
= 29946 29978
= 29944 1
+ 70 69
+ 163 541
= 29982 1
+ 2696 69
+ 21477 541
= 29985 29915
refl 29984
law 29987
subst 29986 69 4283 21452 29988
+ 1 541
= 29982 29990
refl 29981
law 29992
subst 29991 70 2696 21495 29993
subst 29983 29984 29904 29989 29994
all 29966
spec 74 17 2084
spec 29996 1 29997
spec 19855 5 29998
subst 29980 29981 29904 29995 29999
refl 29943
law 30001
subst 29979 29941 29904 30000 30002
subst 29947 29948 29906 29977 30003
* 11229 1
+ 321 474
= 30005 30006
* 9989 1
+ 474 59
= 30008 30009
all 30010
spec 80 17 2084
spec 30011 127 30012
spec 30007 13 30013
subst 29903 29943 29906 30004 30014
subst 29903 29906 29897 29940 30015
* 1805 8
* 11229 18
= 30018 30005
refl 30017
law 30020
subst 30019 8 13 4280 30021
= 29898 21306
refl 857
law 30024
subst 30023 856 1805 12294 30025
subst 29900 30017 29901 30022 30026
subst 29900 29901 29897 30016 30027
subst 29899 857 29897 30028 30025
+ 29136 29137
+ 29139 29140
= 30031 1
+ 21477 29137
+ 2696 30033
+ 749 29140
+ 21477 30035
= 30036 29915
= 30035 1
+ 21477 4283
+ 2755 30039
+ 749 754
+ 2965 30041
= 30042 29253
spec 26632 4283 26633
refl 30040
law 30045
subst 30043 30039 29895 30044 30046
+ 749 29253
+ 2965 26630
= 30048 30049
+ 3146 8
+ 3146 1
+ 5 30052
= 30051 30053
all 30054
spec 34 21477 2084
spec 30055 2755 30056
spec 30050 4283 30057
subst 30038 30040 29896 30047 30058
refl 30034
law 30060
subst 30037 30033 29896 30059 30061
+ 29139 1
+ 21477 26630
= 30063 30064
spec 29936 21477 29937
spec 30065 29137 30066
subst 30032 30034 29897 30062 30067
+ 29136 854
+ 29139 954
= 30070 30063
refl 30069
law 30072
subst 30071 854 29137 29363 30073
+ 1 954
= 29893 30075
refl 855
law 30077
subst 30076 853 29136 29384 30078
subst 29894 30069 30030 30074 30079
subst 29894 30030 29897 30068 30080
subst 29894 29897 857 30029 30081
gen 30082
gen 30083
gen 30084
gen 30085
mp 862 29892 30086
intro 30087
= 70 843
imp 30089 89
all 30090
imp 30091 89
imp 30092 434
imp 434 30092
imp 30094 89
imp 30093 30095
= 59 1028
imp 30097 89
all 30098
imp 30099 89
imp 30100 254
imp 254 30100
imp 30102 89
imp 30101 30103
imp 30104 89
imp 804 30105
spec 828 1 2084
spec 827 1 30107
spec 30106 5 30108
mp 25086 2084 2084
intro 30110
intro 30111
mp 25088 2084 30112
intro 30113
dne 30114
spec 25085 1 30115
mp 373 30116 2084
mp 836 30117 2084
subst 373 1 17 30118 2084
mp 403 2084 30119
intro 30120
dne 30121
intro 30122
intro 30123
gen 30124
mp 773 30109 30125
mp 30093 2084 2084
intro 30127
intro 30128
mp 30096 30126 30129
intro 30130
dne 30131
= 70 2908
imp 30133 89
all 30134
imp 30135 89
imp 30136 30092
imp 30092 30136
imp 30138 89
imp 30137 30139
= 59 2910
imp 30141 89
all 30142
imp 30143 89
imp 30144 30100
imp 30100 30144
imp 30146 89
imp 30145 30147
imp 30148 89
imp 804 30149
spec 827 863 30107
spec 30150 5 30151
mp 773 30152 30125
mp 30137 2084 2084
intro 30154
intro 30155
mp 30140 30153 30156
intro 30157
dne 30158
subst 411 1674 2585 2606 2084
mp 30136 30159 30160
mp 30092 30132 30161
mp 434 2084 30162
intro 30163
dne 30164
intro 30165
intro 30166
gen 30167
gen 30168
mp 852 30088 30169
intro 30170
imp 758 254
imp 254 758
imp 30173 89
imp 30172 30174
imp 512 770
imp 254 30176
all 30177
= 59 3279
imp 30179 89
all 30180
imp 30181 89
imp 30182 373
imp 373 30182
imp 30184 89
imp 30183 30185
imp 30186 89
imp 30178 30187
= 59 161
imp 30189 89
all 30190
imp 30191 89
imp 30192 377
imp 377 30192
imp 30194 89
imp 30193 30195
imp 30196 89
imp 804 30197
all 30198
spec 816 5 2084
spec 30199 17 30200
spec 30188 1 30201
mp 820 30202 2084
mp 30172 2084 2084
intro 30204
intro 30205
mp 30175 30203 30206
intro 30207
dne 30208
subst 434 69 4283 21452 2084
mp 758 30209 30210
intro 30211
mp 821 2084 30212
= 70 163
imp 30214 89
all 30215
imp 30216 89
imp 1469 30217
spec 800 1 2084
spec 799 5 30219
spec 30218 17 30220
mp 254 30221 2084
subst 434 4283 69 21455 30222
intro 30223
mp 822 30213 30224
intro 30225
intro 30226
gen 30227
gen 30228
gen 30229
mp 829 30171 30230
intro 30231
spec 53 17 2084
= 59 163
imp 30234 89
all 30235
imp 30236 89
imp 373 781
imp 254 30238
all 30239
imp 30240 89
imp 777 30241
imp 30242 89
imp 30243 89
imp 97 30244
imp 30245 89
imp 377 781
imp 373 30247
all 30248
imp 30249 89
imp 21706 30250
imp 30251 89
imp 30252 89
imp 777 30253
imp 30254 89
= 59 599
imp 30256 89
all 30257
imp 30258 89
= 59 21575
imp 30260 89
all 30261
imp 30262 89
imp 30259 30263
imp 30192 30264
imp 30255 30265
= 55 142
imp 30267 89
all 30268
imp 30269 89
imp 512 781
imp 377 30271
all 30272
imp 30273 89
imp 30270 30274
imp 30275 89
imp 30276 89
imp 21706 30277
imp 30278 89
= 59 21848
imp 30280 89
all 30281
imp 30282 89
imp 753 30283
imp 758 30284
imp 30279 30285
all 30286
imp 748 758
imp 753 30288
imp 22162 30289
all 30290
all 30291
spec 765 1 2084
spec 764 5 30293
spec 30292 51 30294
spec 30287 17 30295
spec 30266 1 30296
spec 792 1 2084
spec 791 5 30298
mp 804 30299 2084
mp 30246 30297 30300
= 2696 70
spec 30235 17 2084
subst 27735 70 2696 21495 27732
mp 30302 30303 30304
intro 30305
mp 30237 30301 30306
mp 808 30307 2084
subst 434 21848 17 30233 30308
intro 30309
mp 809 2084 30310
= 70 472
imp 30312 89
all 30313
imp 30314 89
imp 1465 30315
spec 799 17 30219
spec 30316 5 30317
mp 373 30318 2084
intro 30319
mp 810 30311 30320
intro 30321
intro 30322
gen 30323
gen 30324
gen 30325
mp 817 30232 30326
intro 30327
= 474 541
imp 30329 89
all 30330
imp 30331 89
* 127 64
= 30333 69
spec 30330 64 2084
* 142 4283
= 30336 1
* 321 5
* 472 17
= 30339 2696
refl 30338
law 30341
subst 30340 321 17 2084 30342
= 1 30339
spec 3170 5 29090
subst 30344 30338 30333 30345 30342
subst 30337 30338 69 30343 30346
mp 30334 30335 30347
intro 30348
mp 30332 2084 30349
intro 30350
gen 30351
mp 402 2084 30352
intro 30353
dne 30354
intro 30355
gen 30356
gen 30357
gen 30358
mp 801 30328 30359
intro 30360
spec 768 1 2084
spec 767 51 30362
mp 770 30363 21730
intro 30364
intro 30365
gen 30366
mp 784 21727 30367
intro 30368
mp 787 21726 30369
intro 30370
intro 30371
gen 30372
gen 30373
mp 793 30361 30374
intro 30375
spec 92 5 2084
subst 411 5 1 2084 30377
intro 30378
gen 30379
gen 30380
mp 769 30376 30381
intro 30382
= 59 22876
imp 30384 89
all 30385
imp 30386 89
= 59 3146
imp 30388 89
all 30389
imp 30390 89
= 59 2456
imp 30392 89
all 30393
imp 30394 89
= 59 7030
imp 30396 89
all 30397
imp 30398 89
imp 30399 254
imp 30395 30400
all 30401
imp 30402 89
imp 30391 30403
imp 30404 89
imp 30405 89
imp 30387 30406
imp 30407 89
imp 30408 89
all 30409
= 59 22818
imp 30411 89
all 30412
imp 30413 89
imp 30414 378
all 30415
imp 30416 89
imp 254 30417
imp 30418 89
imp 30419 89
imp 30395 30420
imp 30421 89
imp 30422 89
all 30423
imp 30424 89
spec 700 2965 2084
spec 30425 21477 30426
= 70 3279
imp 30428 89
all 30429
imp 30430 89
= 321 3146
imp 30432 89
all 30433
imp 30434 89
= 321 22876
imp 30436 89
all 30437
imp 30438 89
mp 30405 2084 2084
intro 30440
intro 30441
mp 30407 2084 30442
intro 30443
dne 30444
mp 30402 2084 2084
intro 30446
intro 30447
mp 30404 30445 30448
intro 30449
dne 30450
spec 30401 17 30451
= 744 744
spec 30437 438 2084
refl 744
law 30455
mp 30453 30454 30456
intro 30457
mp 30439 30452 30458
= 749 749
spec 30433 142 2084
refl 749
law 30462
mp 30460 30461 30463
intro 30464
mp 30435 30459 30465
= 321 1023
imp 30467 89
all 30468
imp 30469 89
= 70 1023
imp 30471 89
all 30472
imp 30473 89
imp 411 2148
imp 499 30475
imp 434 927
imp 923 30477
all 30478
spec 705 17 2084
spec 30479 5 30480
spec 30476 3279 30481
= 321 7030
imp 30483 89
all 30484
imp 30485 89
= 321 2456
imp 30487 89
all 30488
imp 30489 89
* 438 989
= 59 30491
imp 30492 89
all 30493
imp 30494 89
imp 30495 373
imp 30414 30496
= 70 7030
imp 30498 89
all 30499
imp 30500 89
all 30497
imp 30502 89
imp 30501 30503
= 70 2456
imp 30505 89
all 30506
imp 30507 89
imp 30504 89
imp 30509 89
imp 30508 30510
mp 30509 2084 2084
intro 30512
intro 30513
mp 30511 2084 30514
intro 30515
dne 30516
mp 30502 2084 2084
intro 30518
intro 30519
mp 30504 30517 30520
intro 30521
dne 30522
spec 30497 17 30523
mp 30490 30524 2084
mp 30486 30525 2084
mp 403 30482 30526
= 59 4095
imp 30528 89
all 30529
imp 30530 89
= 3004 439
imp 30532 89
all 30533
imp 30534 89
imp 434 30535
all 21623
spec 714 127 2084
spec 30537 1 30538
spec 30536 142 30539
imp 1602 734
imp 998 30541
all 30542
imp 30543 89
imp 3707 30544
imp 30545 89
imp 30546 89
imp 1576 30547
mp 30546 2084 2084
intro 30549
intro 30550
mp 30548 2084 30551
intro 30552
dne 30553
mp 30543 2084 2084
intro 30555
intro 30556
mp 30545 30554 30557
intro 30558
dne 30559
spec 30542 1 30560
= 3168 2456
imp 30562 89
all 30563
imp 30564 89
imp 652 89
imp 30535 434
imp 21539 30567
all 21547
spec 720 127 2084
spec 30569 1 30570
spec 30568 730 30571
mp 30566 30572 2084
subst 2552 321 5 2084 2554
mp 30508 2084 2084
intro 30575
intro 30576
mp 30511 2084 30577
intro 30578
dne 30579
subst 30414 5 321 30574 30580
mp 30565 30573 30581
mp 1602 30561 30582
= 3168 7030
imp 30584 89
all 30585
imp 30586 89
spec 30568 438 30571
mp 30566 30588 2084
mp 30501 2084 2084
intro 30590
intro 30591
mp 30504 30517 30592
intro 30593
dne 30594
subst 30495 5 321 30574 30595
mp 30587 30589 30596
mp 734 30583 30597
mp 512 30540 30598
subst 30531 321 5 2084 30599
mp 30474 30527 30600
mp 30470 2084 30601
intro 30602
gen 30603
mp 410 30466 30604
intro 30605
dne 30606
mp 30431 2084 30607
intro 30608
gen 30609
mp 30410 30427 30610
intro 30611
dne 30612
mp 758 2084 30613
intro 30614
= 1 754
= 2755 0
subst 30617 0 5 2529 2754
refl 4283
law 30619
subst 30616 4283 0 30618 30620
spec 102 1 2084
subst 434 0 4283 30621 30622
mp 758 2084 30623
intro 30624
mp 886 30615 30625
intro 30626
dne 30627
intro 30628
intro 30629
intro 30630
gen 30631
gen 30632
gen 30633
gen 30634
gen 30635
mp 766 30383 30636
intro 30637
spec 401 1 2084
= 142 208
imp 30640 89
all 30641
spec 213 127 2084
mp 30566 30643 2084
= 163 17
* 163 208
= 30646 235
* 161 208
* 127 208
= 30648 30649
= 161 127
imp 30650 30651
* 1498 208
= 30653 236
= 1498 5
imp 30654 30655
all 30656
spec 244 163 2084
spec 30657 17 30658
spec 30652 1 30659
= 28996 321
* 161 438
= 30662 1
* 1006 17
= 30664 1
subst 30665 161 749 3178 2084
= 1 30664
* 3279 5
* 1023 17
= 30669 1
* 142 744
= 30671 1
* 21477 142
spec 28986 142 28987
= 30662 2996
refl 29035
law 30676
subst 30675 163 21477 26636 30677
= 1 30662
spec 28998 142 28999
subst 30679 29035 29024 30680 30677
subst 30672 29035 30673 30678 30681
subst 30672 30673 28800 30674 30682
* 127 472
* 142 1521
= 30685 474
refl 30684
law 30687
subst 30686 472 2965 2999 30688
spec 3303 5 3309
subst 30670 30684 29024 30689 30690
subst 30670 29024 28800 30683 30691
= 30664 2696
refl 21418
law 30694
subst 30693 599 3279 3314 30695
subst 30665 30668 28800 30692 30696
subst 30667 21418 28800 30697 30695
subst 30663 30673 28800 30674 30678
subst 30663 28800 21418 30698 30699
subst 30663 21418 749 30666 30700
subst 30661 142 208 2084 30701
mp 30647 30660 30702
mp 30645 2084 30703
intro 30704
gen 30705
mp 30642 30644 30706
intro 30707
dne 30708
mp 431 30639 30709
intro 30710
mp 403 2084 30711
intro 30712
gen 30713
mp 710 2084 30714
intro 30715
dne 30716
intro 30717
intro 30718
gen 30719
gen 30720
gen 30721
mp 721 30638 30722
intro 30723
= 5313 161
imp 30725 89
all 30726
imp 30727 89
spec 30726 1 2084
= 21418 1
* 142 163
= 30731 474
refl 28946
law 30733
subst 30732 70 5 2084 30734
= 1 30731
= 30731 1
* 127 2696
* 142 21477
= 30739 1
* 1 541
* 5 599
= 30742 59
refl 30741
law 30744
subst 30743 541 754 5308 30745
* 2755 17
spec 29080 17 29081
* 321 17
* 472 127
= 30750 2755
refl 30749
law 30752
subst 30751 321 2755 29073 30753
= 1 30750
spec 3170 17 29090
subst 30755 30749 30738 30756 30753
subst 30740 30749 30747 30754 30757
subst 30740 30747 30741 30748 30758
subst 30740 30741 28783 30746 30759
subst 30732 70 2696 21495 30734
subst 30737 30738 28783 30760 30761
subst 30736 28946 28783 30762 30734
= 30668 1
= 30684 321
refl 21499
law 30766
subst 30765 321 2755 29073 30767
spec 5300 1 5301
subst 30764 21499 29022 30768 30769
subst 30764 29022 28783 29045 30770
= 21418 64
refl 707
law 30773
subst 30772 541 754 5308 30774
subst 30730 4931 28783 30771 30775
subst 30730 28783 28946 30763 30776
subst 30730 28946 163 30735 30777
mp 708 30729 30778
intro 30779
mp 30728 2084 30780
intro 30781
gen 30782
mp 433 2084 30783
intro 30784
dne 30785
intro 30786
gen 30787
gen 30788
gen 30789
mp 715 30724 30790
intro 30791
= 3169 17
spec 896 59 2084
* 438 69
= 30795 1
* 1521 5
= 30797 1
= 30797 64
refl 3168
law 30800
subst 30799 472 127 2084 30801
subst 30798 321 17 2084 30802
= 1 30797
spec 3006 1 3007
subst 30804 3168 3169 30805 30801
subst 30796 3168 17 30803 30806
mp 30793 30794 30807
intro 30808
mp 898 2084 30809
intro 30810
gen 30811
mp 402 2084 30812
intro 30813
dne 30814
mp 2154 2084 30815
intro 30816
gen 30817
mp 402 2084 30818
intro 30819
dne 30820
intro 30821
intro 30822
gen 30823
gen 30824
gen 30825
mp 706 30792 30826
intro 30827
imp 21680 89
all 30829
imp 30830 89
imp 11278 30831
= 25 142
imp 30833 89
all 30834
imp 30835 89
imp 30836 695
all 30837
spec 698 5 2084
spec 30838 5 30839
spec 30832 1 30840
mp 26069 30841 26115
gen 30842
gen 30843
mp 701 30828 30844
intro 30845
= 25 277
imp 30847 89
all 30848
imp 30849 89
imp 30850 695
all 30851
all 30852
imp 698 30853
all 30854
= 25 0
imp 30856 89
all 30857
imp 30858 89
imp 30859 695
all 30860
all 30861
ind 698
imp 373 255
all 30864
imp 30865 89
imp 92 30866
imp 30867 89
imp 30868 89
imp 254 30869
imp 30870 89
spec 693 1 2084
imp 254 21869
all 30873
imp 30874 89
imp 21868 30875
imp 30876 89
imp 30877 89
imp 434 30878
imp 30879 89
spec 249 5 2084
mp 30859 30881 2084
subst 340 5 0 30882 2528
spec 263 1 2084
subst 30880 0 5 30883 30884
mp 30871 30872 30885
intro 30886
intro 30887
gen 30888
gen 30889
mp 30862 30863 30890
imp 314 1106
= 322 17
imp 30893 89
all 30894
imp 30895 89
imp 30896 89
imp 299 30897
imp 30898 89
imp 320 30899
imp 30900 89
imp 30892 30901
imp 30902 89
imp 30903 89
all 30904
spec 365 1 2084
spec 364 5 30906
imp 2096 89
imp 529 89
all 30909
= 25 438
imp 30911 89
all 30912
imp 30913 89
imp 30914 695
imp 22081 695
all 30916
spec 30917 1 2084
spec 30915 17 30918
= 7 572
imp 30920 89
all 30921
imp 30922 89
spec 367 127 21385
spec 11124 277 11133
mp 30900 2084 2084
intro 30926
intro 30927
mp 30902 2084 30928
intro 30929
dne 30930
imp 25963 89
= 2 127
imp 30933 89
all 30934
imp 30935 89
spec 4018 17 4019
spec 112 17 2084
mp 30936 30937 30938
subst 206 0 17 2084 4045
mp 314 2084 30940
intro 30941
mp 30932 30939 30942
mp 320 30931 30943
mp 299 2084 2084
intro 30945
intro 30946
mp 30898 30944 30947
intro 30948
dne 30949
mp 299 30925 30950
mp 21807 30951 2084
mp 30923 30924 30952
mp 26109 30919 30953
imp 21886 89
all 30955
imp 30956 89
spec 30955 1 2084
= 17 127
imp 21538 30959
+ 441 127
= 30961 142
imp 30962 89
all 30963
imp 30964 89
imp 30965 89
imp 598 30966
imp 30967 89
imp 2828 30968
imp 30969 89
imp 30960 30970
imp 30971 89
imp 377 22339
all 30973
imp 30974 89
imp 512 30975
imp 30976 89
imp 30977 89
imp 373 30978
imp 30979 89
imp 30980 21886
imp 30972 30981
= 5 142
imp 2546 30983
= 184 730
imp 30985 89
all 30986
imp 30987 89
+ 1881 17
= 30989 438
imp 30990 89
all 30991
imp 30992 89
imp 30993 89
imp 30988 30994
imp 30995 89
imp 3764 30996
imp 30997 89
imp 30984 30998
imp 30999 89
imp 373 22086
all 31001
imp 31002 89
imp 734 31003
imp 31004 89
imp 31005 89
imp 254 31006
imp 31007 89
imp 31008 22347
imp 31000 31009
all 31010
imp 2525 653
= 184 989
imp 31013 89
all 31014
imp 31015 89
+ 1008 17
= 31017 127
imp 31018 89
all 31019
imp 31020 89
imp 31021 89
imp 31016 31022
imp 31023 89
imp 3813 31024
imp 31025 89
imp 31012 31026
imp 31027 89
imp 998 387
all 31029
imp 31030 89
imp 373 31031
imp 31032 89
imp 31033 89
imp 1602 31034
imp 31035 89
imp 22204 31036
imp 31028 31037
all 31038
all 31039
spec 687 127 2084
spec 31040 17 31041
spec 31011 5 31042
spec 30982 1 31043
mp 674 31044 2084
mp 529 31045 2084
mp 682 30958 31046
intro 31047
mp 30957 2084 31048
intro 31049
gen 31050
mp 30910 30954 31051
intro 31052
dne 31053
mp 30908 2084 31054
intro 31055
gen 31056
mp 30905 30907 31057
intro 31058
dne 31059
mp 695 2084 31060
intro 31061
subst 30880 0 5 2529 30884
mp 30871 30872 31063
intro 31064
mp 695 2084 31065
intro 31066
mp 886 31062 31067
intro 31068
dne 31069
intro 31070
gen 31071
gen 31072
intro 31073
gen 31074
mp 30855 30891 31075
mp 699 30846 31076
intro 31077
imp 512 22339
all 31079
imp 31080 89
imp 512 31081
imp 31082 89
imp 31083 89
imp 377 31084
imp 31085 89
imp 31086 21886
imp 373 22339
all 31088
imp 31089 89
imp 512 31090
imp 31091 89
imp 31092 89
imp 254 31093
imp 31094 89
imp 2104 31095
all 31096
spec 398 17 2084
spec 31097 127 31098
spec 31087 1 31099
= 450 11094
imp 31101 89
all 31102
imp 31103 89
imp 31104 89
all 31105
imp 31106 89
= 11486 22233
imp 31108 89
all 31109
imp 31110 89
imp 31111 89
all 31112
imp 31113 89
imp 30980 31086
imp 31114 31115
+ 438 1501
= 31117 10908
imp 31118 89
all 31119
imp 31120 89
imp 31121 89
all 31122
imp 31123 89
imp 512 22086
all 31125
imp 31126 89
imp 734 31127
imp 31128 89
imp 31129 89
imp 377 31130
imp 31131 89
imp 31132 31008
imp 31124 31133
all 31134
+ 142 10788
= 31136 10790
imp 31137 89
all 31138
imp 31139 89
imp 31140 89
all 31141
imp 31142 89
imp 377 22188
all 31144
imp 31145 89
imp 1602 31146
imp 31147 89
imp 31148 89
imp 373 31149
imp 31150 89
imp 31151 22204
imp 31143 31152
all 31153
all 31154
spec 534 127 2084
spec 31155 5 31156
spec 31135 17 31157
spec 31116 1 31158
imp 21538 315
+ 441 5
= 31161 142
imp 31162 89
all 31163
imp 31164 89
imp 31165 89
imp 608 31166
imp 31167 89
imp 2828 31168
imp 31169 89
imp 31160 31170
imp 31171 89
= 11103 22233
imp 31173 89
all 31174
imp 31175 89
imp 31176 89
all 31177
imp 31178 89
imp 31172 31179
imp 339 22284
= 350 438
imp 31182 89
all 31183
imp 31184 89
imp 31185 89
imp 349 31186
imp 31187 89
imp 345 31188
imp 31189 89
imp 31181 31190
imp 31191 89
+ 730 321
= 422 31193
imp 31194 89
all 31195
imp 31196 89
imp 31197 89
all 31198
imp 31199 89
imp 31192 31200
all 31201
spec 650 17 2084
spec 31202 127 31203
spec 31180 5 31204
mp 674 31205 2084
mp 31107 31159 31206
mp 529 31207 2084
mp 521 31100 31208
intro 31209
intro 31210
gen 31211
gen 31212
gen 31213
gen 31214
mp 688 31078 31215
intro 31216
imp 314 206
= 27685 142
imp 31219 89
imp 540 31220
imp 31221 89
imp 31222 89
all 31223
imp 31224 89
imp 320 31225
imp 31226 89
imp 31218 31227
imp 31228 89
imp 31229 89
all 31230
= 300 438
imp 31232 89
imp 299 31233
imp 31234 89
imp 31235 89
all 31236
imp 31237 89
imp 345 31238
imp 31239 89
imp 559 31240
imp 31241 89
imp 31242 89
all 31243
imp 31244 89
spec 567 17 2084
spec 31245 5 31246
+ 438 474
= 473 31248
imp 31249 89
all 31250
imp 31251 89
imp 31252 89
all 31253
imp 31254 89
spec 31253 1 2084
+ 5 70
+ 127 2219
= 31257 31258
spec 642 0 2084
= 422 1
+ 163 17
= 31262 1
+ 142 2279
= 1 31264
= 31264 1
= 31264 143
refl 31258
law 31268
subst 31267 2219 0 2488 31269
subst 31266 2255 127 26808 31270
subst 31265 31258 127 31271 31269
imp 314 22270
+ 321 17
= 31274 142
imp 31275 89
all 31276
imp 31277 89
imp 31278 89
imp 1863 31279
imp 31280 89
imp 320 31281
imp 31282 89
imp 31273 31283
imp 31284 89
imp 652 339
= 162 438
imp 31287 89
imp 608 31288
imp 31289 89
imp 31290 89
all 31291
imp 31292 89
imp 658 31293
imp 31294 89
imp 31286 31295
imp 31296 89
imp 652 22284
= 21988 438
imp 31299 89
all 31300
imp 31301 89
imp 31302 89
imp 540 31303
imp 31304 89
imp 658 31305
imp 31306 89
imp 31298 31307
imp 31308 89
imp 31309 31219
imp 31297 31310
imp 21538 339
= 26091 730
imp 31313 89
imp 22289 31314
imp 31315 89
imp 31316 89
all 31317
imp 31318 89
imp 2828 31319
imp 31320 89
imp 31312 31321
imp 31322 89
imp 21538 21564
= 31161 730
imp 31325 89
all 31326
imp 31327 89
imp 31328 89
imp 608 31329
imp 31330 89
imp 2828 31331
imp 31332 89
imp 31324 31333
imp 31334 89
imp 31335 610
imp 31323 31336
all 31337
= 542 989
imp 31339 89
imp 540 31340
imp 31341 89
imp 31342 89
all 31343
imp 31344 89
imp 320 31345
imp 31346 89
imp 536 31347
imp 31348 89
imp 314 25169
= 322 989
imp 31351 89
all 31352
imp 31353 89
imp 31354 89
imp 299 31355
imp 31356 89
imp 320 31357
imp 31358 89
imp 31350 31359
imp 31360 89
= 300 730
imp 31361 31362
imp 31349 31363
all 31364
all 31365
spec 638 127 2084
spec 31366 17 31367
spec 31338 1 31368
spec 31311 5 31369
mp 31229 31370 2084
mp 31285 31371 2084
subst 31263 127 31258 31272 31372
+ 2696 5
= 1 31262
= 31262 42
refl 350
law 31377
subst 31376 70 2696 21495 31378
subst 31375 350 31374 31379 31378
+ 5 2696
spec 4278 2696 4279
= 422 25
refl 31257
law 31384
subst 31383 70 2696 21495 31385
subst 31261 31381 31374 31382 31386
subst 31261 31374 350 31380 31387
subst 31261 350 31258 31373 31388
mp 31259 31260 31389
intro 31390
mp 644 31256 31391
intro 31392
mp 31255 2084 31393
intro 31394
gen 31395
mp 31231 31247 31396
intro 31397
dne 31398
intro 31399
gen 31400
gen 31401
gen 31402
mp 651 31217 31403
intro 31404
imp 652 314
= 26041 438
imp 31407 89
imp 608 31408
imp 31409 89
imp 31410 89
all 31411
imp 31412 89
imp 658 31413
imp 31414 89
imp 31406 31415
imp 31416 89
imp 31309 546
imp 31417 31418
imp 658 31419
imp 31335 613
imp 31323 31421
imp 2828 31422
all 31423
imp 31362 89
imp 299 31425
imp 31426 89
imp 31361 31427
imp 31349 31428
imp 320 31429
all 31430
all 31431
spec 632 127 2084
spec 31432 17 31433
spec 31424 5 31434
spec 31420 1 31435
mp 320 31436 30943
mp 553 31437 2084
mp 333 31438 2084
mp 301 2084 2084
intro 31440
intro 31441
mp 303 31439 31442
intro 31443
dne 31444
mp 301 2084 31445
intro 31446
+ 541 5
= 31448 1
mp 316 2084 2084
intro 31450
intro 31451
mp 332 2084 31452
intro 31453
dne 31454
mp 314 31455 2084
= 31448 13
= 541 2696
subst 31458 17 0 2084 21454
subst 26119 2225 0 2695 31459
refl 300
law 31461
subst 31457 69 0 31460 31462
subst 31449 2 1 2542 31463
subst 31449 1 127 31456 31464
mp 301 2084 31465
intro 31466
mp 716 31447 31467
intro 31468
dne 31469
intro 31470
intro 31471
gen 31472
gen 31473
gen 31474
gen 31475
mp 639 31405 31476
intro 31477
mp 550 2084 2084
intro 31479
intro 31480
mp 552 2084 31481
intro 31482
dne 31483
mp 320 31484 2084
= 31448 142
imp 31486 89
imp 662 31487
imp 31488 89
= 663 438
imp 31490 89
all 31491
imp 31492 89
imp 31493 89
imp 662 31494
imp 31495 89
imp 598 31491
imp 31497 89
+ 1006 1
= 31499 730
imp 31500 89
imp 22289 31501
imp 31502 89
imp 653 89
imp 11405 31504
= 29519 438
imp 31506 89
imp 22052 31507
imp 31508 89
+ 1006 17
= 31510 730
imp 31511 89
imp 22149 31512
imp 31513 89
+ 439 1
= 31515 730
imp 31516 89
imp 22289 31517
imp 31518 89
= 142 5
imp 31520 616
imp 31521 89
imp 31519 31522
imp 31514 31523
= 573 989
imp 31525 89
all 31526
imp 31527 89
+ 4083 127
= 31529 989
imp 31530 89
imp 31528 31531
imp 31532 89
= 7 989
imp 31534 89
all 31535
imp 31536 89
+ 1523 1
= 31538 989
imp 31539 89
imp 31537 31540
imp 31541 89
= 438 5
imp 31543 11406
imp 31544 89
imp 31542 31545
imp 31533 31546
all 31547
= 594 994
imp 31549 89
all 31550
imp 31551 89
+ 4120 17
= 31553 994
imp 31554 89
imp 31552 31555
imp 31556 89
= 7 994
imp 31558 89
all 31559
imp 31560 89
+ 1501 1
= 31562 994
imp 31563 89
imp 31561 31564
imp 31565 89
= 730 5
imp 31567 616
imp 31568 89
imp 31566 31569
imp 31557 31570
all 31571
all 31572
= 594 1577
imp 31574 89
all 31575
imp 31576 89
+ 21765 17
= 31578 1577
imp 31579 89
imp 31577 31580
imp 31581 89
= 7 1577
imp 31583 89
all 31584
imp 31585 89
+ 10788 1
= 31587 1577
imp 31588 89
imp 31586 31589
imp 31590 89
imp 31591 618
imp 31582 31592
all 31593
all 31594
all 31595
= 600 1916
imp 31597 89
imp 598 31598
imp 31599 89
= 609 1916
imp 31601 89
imp 608 31602
imp 31603 89
imp 31604 618
imp 31600 31605
all 31606
all 31607
all 31608
all 31609
spec 625 438 2084
spec 31610 142 31611
spec 31596 127 31612
spec 31573 5 31613
spec 31548 1 31614
spec 31524 17 31615
mp 31509 31616 2084
mp 31498 31617 2084
mp 653 2084 2084
intro 31619
intro 31620
mp 31505 31618 31621
intro 31622
dne 31623
subst 31503 5 17 31624 2084
intro 31625
mp 598 2084 2084
mp 31490 31627 2084
intro 31628
mp 31498 31626 31629
mp 604 2084 31630
intro 31631
gen 31632
mp 31492 2084 31633
intro 31634
dne 31635
intro 31636
mp 31493 2084 2084
intro 31638
intro 31639
mp 31495 2084 31640
intro 31641
dne 31642
mp 31493 31637 31643
intro 31644
mp 662 2084 2084
intro 31646
intro 31647
mp 31495 2084 31648
intro 31649
dne 31650
mp 662 31645 31651
intro 31652
imp 652 30983
imp 658 31496
imp 31655 89
imp 31654 31656
mp 31655 2084 2084
intro 31658
intro 31659
mp 31657 2084 31660
intro 31661
dne 31662
mp 658 31663 2084
mp 31496 31653 31664
intro 31665
mp 543 2084 2084
intro 31667
intro 31668
mp 545 2084 31669
intro 31670
dne 31671
mp 543 31666 31672
intro 31673
mp 545 2084 22720
intro 31675
dne 31676
mp 540 31674 31677
intro 31678
mp 546 31679 2084
mp 31489 2084 31680
intro 31681
gen 31682
mp 548 31485 31683
intro 31684
dne 31685
intro 31686
intro 31687
intro 31688
gen 31689
gen 31690
gen 31691
gen 31692
mp 633 31478 31693
intro 31694
= 438 208
imp 31696 89
all 31697
spec 270 142 2084
= 265 277
imp 31700 89
all 31701
imp 31702 89
= 265 572
imp 31704 89
all 31705
imp 31706 89
imp 11067 269
imp 31707 31708
spec 25973 183 25974
spec 31709 142 31710
imp 112 275
spec 190 0 2084
spec 31712 17 31713
mp 30936 31714 30938
mp 31703 31711 31715
intro 31627
intro 31717
mp 603 2084 31718
intro 31719
dne 31720
mp 598 31716 31721
mp 2828 31699 31722
= 142 17
imp 614 89
imp 31724 31725
imp 31726 89
= 573 6
imp 31728 89
all 31729
imp 31730 89
* 208 142
+ 31732 127
= 31733 730
imp 31734 89
imp 31731 31735
imp 31736 89
* 208 17
+ 31738 5
= 31739 730
imp 31740 89
imp 188 31741
imp 31742 89
= 128 438
imp 31744 89
all 31745
imp 31746 89
= 8 730
imp 31748 89
all 31749
imp 31750 89
= 438 1
imp 31751 31752
imp 22153 31753
spec 229 142 2084
spec 31754 17 31755
* 6 127
+ 31757 17
= 31758 989
+ 58 142
= 31760 989
imp 31761 26109
imp 31759 31762
imp 25902 31763
= 573 277
imp 31765 89
all 31766
imp 31767 89
* 183 5
+ 31769 127
= 31770 994
* 183 1
+ 31772 438
= 31773 994
imp 31774 219
imp 31771 31775
imp 31768 31776
all 31777
= 25723 572
imp 31779 89
all 31780
imp 31781 89
+ 26591 142
= 31783 1577
+ 282 17
= 31785 1577
imp 31786 219
imp 31784 31787
imp 31782 31788
all 31789
all 31790
= 580 1916
= 583 1916
imp 31793 219
imp 31792 31794
imp 578 31795
all 31796
all 31797
all 31798
= 580 3735
= 583 3735
imp 31801 219
imp 31800 31802
imp 578 31803
all 31804
all 31805
all 31806
all 31807
spec 592 730 2084
spec 31808 1 31809
spec 31799 5 31810
spec 31791 127 31811
spec 31778 17 31812
spec 31764 142 31813
mp 188 31814 2084
mp 31740 31815 2084
mp 31734 31816 2084
mp 26090 31756 31817
= 25723 183
imp 31819 89
all 31820
imp 31821 89
* 6 438
+ 31823 142
= 31824 989
+ 58 17
= 31826 989
imp 31827 31751
imp 31825 31828
imp 31822 31829
= 25740 277
imp 31831 89
all 31832
imp 31833 89
+ 31769 438
= 31835 994
+ 31772 127
= 31837 994
imp 31838 219
imp 31836 31839
imp 31834 31840
all 31841
= 26858 572
imp 31843 89
all 31844
imp 31845 89
+ 26591 730
= 31847 1577
imp 31848 31787
imp 31846 31849
all 31850
all 31851
spec 31799 127 31810
spec 31852 5 31853
spec 31842 142 31854
spec 31830 17 31855
mp 31731 31856 2084
mp 31734 31857 2084
mp 31740 31858 2084
mp 31747 31818 31859
mp 31724 2084 31860
+ 31732 5
= 31733 31862
= 10096 42
imp 31864 31724
= 11674 13
imp 31866 31543
all 31867
spec 46 127 2084
spec 31868 5 31869
spec 31865 31732 31870
= 31824 1
= 31758 31826
subst 21564 142 17 31860 21566
refl 31739
law 31875
subst 31873 17 142 31874 31876
= 1 31758
subst 31878 31739 730 2084 31876
subst 2526 31739 31862 31877 31879
subst 31872 730 31862 31880 2084
mp 31863 31871 31881
mp 614 31861 31882
intro 31883
intro 31884
mp 31740 2084 2084
intro 31886
intro 31887
mp 31742 2084 31888
intro 31889
dne 31890
mp 31740 31885 31891
intro 31892
mp 188 2084 2084
intro 31894
intro 31895
mp 31742 2084 31896
intro 31897
dne 31898
mp 188 31893 31899
intro 31900
+ 2755 17
= 31902 989
imp 31903 89
imp 11057 31904
imp 31905 89
subst 31906 438 208 2084 2084
mp 31743 31901 31907
intro 31908
mp 31734 2084 2084
intro 31910
intro 31911
mp 31736 2084 31912
intro 31913
dne 31914
mp 31734 31909 31915
intro 31916
mp 31731 2084 2084
intro 31918
intro 31919
mp 31736 2084 31920
intro 31921
dne 31922
mp 31731 31917 31923
intro 31924
+ 2996 142
= 31926 989
imp 31927 89
imp 25737 31928
imp 31929 89
subst 31930 438 208 2084 2084
mp 31737 31925 31931
mp 31727 2084 31932
intro 31933
gen 31934
mp 31698 31723 31935
intro 31936
dne 31937
intro 31938
intro 31939
gen 31940
gen 31941
gen 31942
gen 31943
gen 31944
gen 31945
mp 626 31695 31946
intro 31947
+ 25797 142
s 31949
+ 31950 1
= 31951 31949
imp 31952 89
all 31953
imp 31954 89
spec 196 580 2084
* 574 5
+ 31957 127
+ 31958 1
= 31959 31949
imp 31960 89
all 31961
imp 31962 89
= 31951 31958
imp 31964 89
all 31965
imp 31966 89
* 22130 127
+ 31968 438
s 31969
+ 31970 1
+ 25810 142
= 31971 31972
imp 31973 89
all 31974
imp 31975 89
+ 31972 1
= 31977 5
imp 31978 89
all 31979
imp 31980 89
= 31971 5
imp 31982 89
all 31983
imp 31984 89
imp 31981 31985
imp 31976 31986
* 26857 142
+ 31988 730
s 31989
+ 31990 1
= 31991 17
imp 31992 89
all 31993
imp 31994 89
= 31991 5
imp 31996 89
all 31997
imp 31998 89
imp 123 31999
imp 31995 32000
all 32001
s 580
spec 140 32003 2084
spec 32002 583 32004
spec 31987 580 32005
+ 25797 574
+ 32007 1
= 32008 31958
imp 32009 89
all 32010
imp 32011 89
= 31951 32007
imp 32013 89
all 32014
imp 32015 89
+ 31968 22130
= 31971 32017
imp 32018 89
all 32019
imp 32020 89
+ 32017 1
= 32022 5
imp 32023 89
all 32024
imp 32025 89
imp 32026 31985
imp 32021 32027
+ 579 572
spec 32002 32029 32004
spec 32028 583 32030
+ 25797 572
+ 32032 1
= 32033 32007
imp 32034 89
all 32035
imp 32036 89
= 31951 32032
imp 32038 89
all 32039
imp 32040 89
+ 31968 574
= 31971 32042
imp 32043 89
all 32044
imp 32045 89
+ 32042 1
= 32047 5
imp 32048 89
all 32049
imp 32050 89
imp 32051 31985
imp 32046 32052
+ 579 277
spec 32002 32054 32004
spec 32053 32029 32055
= 32003 32054
= 31950 1
imp 32058 31985
spec 125 32003 2084
spec 32059 32054 32060
= 1 32032
addS 579 127
law 32063
refl 32054
law 32065
subst 32062 32054 32003 32064 32066
mp 32057 32061 32067
mp 32041 32056 32068
= 25798 25797
imp 32070 89
all 32071
imp 32072 89
+ 31968 1
= 32074 31968
imp 32075 89
all 32076
imp 32077 89
+ 31968 5
= 32047 32079
imp 32080 89
all 32081
imp 32082 89
imp 25737 32083
imp 32078 32084
+ 31988 1
= 32086 31988
imp 32087 89
all 32088
imp 32089 89
+ 31988 17
+ 32091 1
+ 31988 5
= 32092 32093
imp 32094 89
all 32095
imp 32096 89
imp 123 32097
imp 32090 32098
all 32099
s 994
* 32101 438
+ 32102 1
= 32103 127
imp 32104 89
all 32105
imp 32106 89
+ 32102 17
+ 32108 1
= 32109 150
imp 32110 89
all 32111
imp 32112 89
imp 123 32113
imp 32107 32114
all 32115
all 32116
spec 159 579 2084
spec 32117 579 32118
spec 32100 277 32119
spec 32085 572 32120
spec 107 579 2084
mp 32073 32121 32122
mp 578 32123 2084
mp 32037 32069 32124
mp 32016 32031 32125
+ 31957 1
= 32127 31958
imp 32128 89
all 32129
imp 32130 89
= 32008 31957
imp 32132 89
all 32133
imp 32134 89
= 32022 25810
imp 32136 89
all 32137
imp 32138 89
= 25811 5
imp 32140 89
all 32141
imp 32142 89
imp 32143 32026
imp 32139 32144
+ 31988 26857
+ 32146 1
= 32147 17
imp 32148 89
all 32149
imp 32150 89
= 32147 5
imp 32152 89
all 32153
imp 32154 89
imp 123 32155
imp 32151 32156
all 32157
spec 140 32029 2084
spec 32158 582 32159
spec 32145 583 32160
* 574 183
+ 32162 1
= 32163 31957
imp 32164 89
all 32165
imp 32166 89
= 32008 32162
imp 32168 89
all 32169
imp 32170 89
* 22130 277
= 32022 32172
imp 32173 89
all 32174
imp 32175 89
+ 32172 1
= 32177 5
imp 32178 89
all 32179
imp 32180 89
imp 32181 32026
imp 32176 32182
* 572 6
spec 32158 32184 32159
spec 32183 582 32185
= 32029 32184
= 32007 1
imp 32188 32026
spec 125 32029 2084
spec 32189 32184 32190
= 1 32162
mulS 572 5
law 32193
refl 32184
law 32195
subst 32192 32184 32029 32194 32196
mp 32187 32191 32197
mp 32171 32186 32198
= 25723 574
imp 32200 89
all 32201
imp 32202 89
= 25740 22130
imp 32204 89
all 32205
imp 32206 89
* 22130 5
= 32177 32208
imp 32209 89
all 32210
imp 32211 89
imp 11057 32212
imp 32207 32213
= 26858 26857
imp 32215 89
all 32216
imp 32217 89
* 26857 5
= 26864 32219
imp 32220 89
all 32221
imp 32222 89
imp 123 32223
imp 32218 32224
all 32225
+ 32101 1
= 32227 127
imp 32228 89
all 32229
imp 32230 89
* 32101 17
+ 32232 1
= 32233 163
imp 32234 89
all 32235
imp 32236 89
imp 123 32237
imp 32231 32238
all 32239
all 32240
spec 172 572 2084
spec 32241 572 32242
spec 32226 6 32243
spec 32214 1 32244
spec 107 572 2084
mp 32203 32245 32246
mp 201 32247 2084
mp 32167 32199 32248
mp 32135 32161 32249
= 583 583
spec 32129 17 2084
refl 583
law 32253
mp 32251 32252 32254
intro 32255
mp 32131 32250 32256
mp 32012 32126 32257
mp 31967 32006 32258
= 583 580
= 31958 1
imp 32261 31981
spec 125 583 2084
spec 32262 580 32263
= 1 31949
refl 580
law 32266
subst 32265 580 438 2084 32267
subst 32261 438 580 32268 2084
mp 32260 32264 32269
mp 31963 32259 32270
mp 31955 31956 32271
intro 32272
mp 201 32273 27255
intro 32274
dne 32275
intro 32276
intro 32277
intro 32278
gen 32279
gen 32280
gen 32281
gen 32282
gen 32283
gen 32284
mp 593 31948 32285
intro 32286
imp 11189 11020
spec 221 5 2084
spec 32288 1 32289
mp 215 32290 2084
mp 219 27321 32291
spec 27776 1 27777
subst 1106 1 5 2084 2549
mp 119 32293 32294
mp 123 2084 32295
intro 32296
mp 1114 32292 32297
intro 32298
gen 32299
gen 32300
mp 571 32287 32301
intro 32302
= 300 142
imp 32304 89
imp 299 32305
imp 32306 89
imp 32307 89
all 32308
imp 32309 89
imp 32310 89
all 32311
imp 32312 89
imp 269 32313
spec 312 5 2084
spec 32314 1 32315
mp 269 32316 21395
imp 31231 89
imp 652 206
imp 613 89
all 32320
imp 32321 89
imp 658 32322
imp 32323 89
imp 32319 32324
imp 32325 89
imp 32326 89
all 32327
imp 32328 89
spec 32327 5 2084
imp 546 31417
imp 613 31323
all 32332
imp 31427 31349
all 32334
all 32335
spec 557 127 2084
spec 32336 17 32337
spec 32333 5 32338
spec 32331 1 32339
mp 304 32340 2084
mp 553 32330 32341
intro 32342
mp 32329 2084 32343
intro 32344
gen 32345
mp 306 2084 32346
intro 32347
dne 32348
mp 32318 2084 32349
intro 32350
gen 32351
mp 309 32317 32352
intro 32353
dne 32354
mp 566 2084 32355
intro 32356
= 0 0
imp 206 32358
+ 2226 1
= 32360 17
imp 32361 89
imp 349 32362
imp 32363 89
imp 32364 89
all 32365
imp 32366 89
imp 269 32367
imp 32368 89
imp 32359 32369
imp 32370 89
spec 564 0 2084
intro 4045
mp 32359 2084 32373
spec 2805 1 2806
mp 269 32375 2084
mp 2803 32376 2550
intro 32377
dne 32378
intro 32379
mp 32368 32374 32380
intro 32381
mp 32371 32372 32382
intro 32383
mp 566 2084 32384
intro 32385
mp 207 32357 32386
intro 32387
dne 32388
gen 32389
gen 32390
mp 568 32303 32391
intro 32392
= 265 183
imp 32394 89
all 32395
imp 32396 89
imp 201 269
imp 32397 32398
spec 25973 208 25974
spec 32399 17 32400
spec 31712 1 31713
mp 112 32402 4021
mp 275 32401 32403
mp 303 2084 30947
intro 32405
dne 32406
mp 299 32404 32407
mp 320 25964 32408
mp 25963 32409 2506
intro 32410
dne 32411
intro 32412
mp 536 2084 32413
spec 547 1 2084
mp 304 32415 2084
intro 32416
intro 32417
mp 550 32414 32418
intro 32419
intro 32420
gen 32421
gen 32422
gen 32423
gen 32424
mp 558 32393 32425
intro 32426
+ 127 69
= 32428 1754
imp 32429 89
all 32430
imp 32431 89
imp 32432 89
all 32433
imp 32434 89
spec 436 1 2084
spec 435 5 32436
+ 142 69
= 32438 1754
imp 32439 89
all 32440
imp 32441 89
imp 32442 89
all 32443
imp 32444 89
+ 142 70
= 32428 32446
imp 32447 89
all 32448
imp 32449 89
imp 32450 89
all 32451
imp 32452 89
+ 142 163
+ 438 321
= 32454 32455
imp 32456 89
all 32457
imp 32458 89
imp 32459 89
all 32460
imp 32461 89
+ 438 163
+ 17 321
= 32463 32464
imp 32465 89
all 32466
imp 32467 89
imp 32468 89
all 32469
imp 32470 89
= 32454 32464
imp 32472 89
all 32473
imp 32474 89
imp 32475 89
all 32476
imp 32477 89
imp 32471 32478
imp 32462 32479
+ 438 472
= 32481 484
imp 32482 89
all 32483
imp 32484 89
imp 32485 89
all 32486
imp 32487 89
= 32481 475
imp 32489 89
all 32490
imp 32491 89
imp 32492 89
all 32493
imp 32494 89
imp 482 32495
imp 32488 32496
all 32497
spec 470 1 2084
spec 469 5 32499
spec 32498 17 32500
spec 32480 0 32501
+ 127 70
= 32438 32503
imp 32504 89
all 32505
imp 32506 89
imp 32507 89
all 32508
imp 32509 89
= 422 32455
imp 32511 89
all 32512
imp 32513 89
imp 32514 89
all 32515
imp 32516 89
imp 32471 32517
spec 494 1 2084
spec 493 17 32519
spec 32518 5 32520
imp 11387 32471
imp 2117 32522
= 11353 10771
imp 32524 89
all 32525
imp 32526 89
imp 32527 89
all 32528
imp 32529 89
imp 32530 482
imp 2183 32531
all 32532
spec 504 1 2084
spec 503 127 32534
spec 32533 17 32535
spec 32523 5 32536
mp 518 2084 2084
intro 32538
intro 32539
mp 520 2084 32540
intro 32541
dne 32542
mp 517 32543 23597
intro 32544
dne 32545
mp 377 32537 32546
mp 449 32547 2084
mp 32510 32521 32548
mp 32453 32502 32549
spec 507 1 2084
spec 506 17 32551
mp 520 2084 4036
intro 32553
dne 32554
mp 373 32552 32555
mp 32445 32550 32556
mp 32435 32437 32557
mp 254 2084 32558
mp 377 2084 32546
imp 734 373
imp 512 32561
all 32562
imp 32563 89
imp 2117 32564
imp 32565 89
imp 32566 89
imp 1465 32567
mp 32566 2084 2084
intro 32569
intro 32570
mp 32568 2084 32571
intro 32572
dne 32573
mp 32563 2084 2084
intro 32575
intro 32576
mp 32565 32574 32577
intro 32578
dne 32579
spec 32562 1 32580
+ 438 69
= 32582 1754
imp 32583 89
all 32584
imp 32585 89
imp 32586 89
all 32587
imp 32588 89
spec 435 127 32436
= 32582 32446
imp 32591 89
all 32592
imp 32593 89
imp 32594 89
all 32595
imp 32596 89
+ 730 163
= 32598 32455
imp 32599 89
all 32600
imp 32601 89
imp 32602 89
all 32603
imp 32604 89
= 32598 32464
imp 32606 89
all 32607
imp 32608 89
imp 32609 89
all 32610
imp 32611 89
imp 32471 32612
imp 32605 32613
+ 989 472
= 32615 484
imp 32616 89
all 32617
imp 32618 89
imp 32619 89
all 32620
imp 32621 89
= 32615 475
imp 32623 89
all 32624
imp 32625 89
imp 32626 89
all 32627
imp 32628 89
imp 482 32629
imp 32622 32630
all 32631
spec 469 127 32499
spec 32632 17 32633
spec 32614 0 32634
+ 438 70
= 32438 32636
imp 32637 89
all 32638
imp 32639 89
imp 32640 89
all 32641
imp 32642 89
spec 32518 127 32520
= 31117 10771
imp 32645 89
all 32646
imp 32647 89
imp 32648 89
all 32649
imp 32650 89
imp 32651 32471
imp 21893 32652
= 321 989
imp 32654 89
all 32655
imp 32656 89
imp 10806 482
imp 32657 32658
all 32659
spec 503 142 32534
spec 32660 17 32661
spec 32653 127 32662
mp 512 32663 2084
= 10851 10771
imp 32665 89
all 32666
imp 32667 89
imp 32668 89
all 32669
imp 32670 89
imp 32671 22309
spec 22266 127 22267
spec 32672 17 32673
mp 1889 32674 2084
mp 31114 32664 32675
mp 32643 32644 32676
mp 32597 32635 32677
mp 373 32552 2084
mp 32445 32678 32679
mp 32589 32590 32680
mp 377 32581 32681
mp 512 32682 2084
intro 32683
intro 32684
gen 32685
mp 523 32560 32686
intro 32687
mp 526 32559 32688
intro 32689
intro 32690
intro 32691
gen 32692
gen 32693
gen 32694
gen 32695
mp 535 32427 32696
intro 32697
= 473 11432
imp 32699 89
all 32700
imp 32701 89
imp 32702 89
all 32703
imp 32704 89
+ 17 2279
= 32706 423
imp 32707 89
all 32708
imp 32709 89
spec 32703 0 2084
+ 5 2219
= 32712 1754
spec 32708 1 2084
= 32706 1
+ 0 163
= 1 32716
= 32716 1
+ 0 2696
spec 3 2696 2084
= 32716 2
refl 1754
law 32722
subst 32721 70 2696 21495 32723
subst 32718 32719 2696 32720 32724
subst 32717 1754 2696 32725 32723
subst 27723 2696 1754 32726 21495
subst 615 70 1754 32727 27736
= 32706 25
refl 32712
law 32730
subst 32729 2219 0 2488 32731
subst 32715 2271 5 2521 32732
subst 32715 5 1754 32728 32733
mp 32713 32714 32734
intro 32735
mp 32710 32711 32736
intro 32737
mp 32705 2084 32738
intro 32739
gen 32740
mp 433 2084 32741
intro 32742
dne 32743
intro 32744
gen 32745
gen 32746
mp 508 32698 32747
intro 32748
= 31117 22170
imp 32750 89
all 32751
imp 32752 89
imp 32753 89
all 32754
imp 32755 89
+ 730 10788
+ 438 1490
= 32757 32758
imp 32759 89
all 32760
imp 32761 89
imp 32762 89
all 32763
imp 32764 89
* 989 541
+ 438 32766
= 32767 22170
imp 32768 89
all 32769
imp 32770 89
spec 32763 69 2084
* 730 69
+ 142 32773
+ 127 22988
= 32774 32775
spec 32769 70 2084
= 32767 1
* 3814 5
+ 142 32779
* 1496 17
+ 438 32781
= 32782 1
+ 127 21541
* 1496 5
+ 142 32785
= 32786 1
* 1 4169
+ 32788 127
* 989 163
+ 142 32790
= 1 32791
= 32791 1
+ 127 32788
spec 10161 32788 10162
= 32791 143
= 32790 1
* 730 2696
* 989 21477
= 32799 1
* 1 3814
* 5 1496
= 32802 59
* 1 989
= 1008 32804
spec 66 730 2084
spec 32805 17 32806
refl 32801
law 32808
subst 32803 3814 4169 32807 32809
* 5471 17
* 5 989
* 32812 1
* 5 1008
= 32813 32814
spec 85 730 2604
spec 32815 17 32816
* 1881 17
* 1501 127
= 32819 2755
spec 32805 1 32806
refl 32818
law 32822
subst 32820 1881 5471 32821 32823
= 1 32819
* 10788 1
* 994 59
= 32826 32827
all 32828
spec 86 730 2084
spec 32829 1 32830
spec 5485 17 32831
subst 32825 32818 32798 32832 32823
subst 32800 32818 32811 32824 32833
subst 32800 32811 32801 32817 32834
subst 32800 32801 32788 32810 32835
= 32790 1008
refl 22988
law 32838
subst 32837 70 2696 21495 32839
subst 32797 32798 32788 32836 32840
refl 32775
law 32842
subst 32796 22988 32788 32841 32843
subst 32793 32794 32789 32795 32844
subst 32792 32775 32789 32845 32843
= 32786 143
= 32785 1
* 12350 5
= 32849 1
* 17 5471
* 127 32812
= 32852 1
* 2696 730
spec 29031 730 29032
* 70 730
* 163 989
= 32857 32804
refl 32856
law 32859
subst 32858 70 2696 21495 32860
= 1 32857
spec 2924 730 29041
subst 32862 32856 32851 32863 32860
subst 32853 32856 32854 32861 32864
subst 32853 32854 32788 32855 32865
* 127 1501
= 32867 321
refl 22976
law 32869
subst 32868 1881 5471 32821 32870
* 12350 1
* 127 1008
= 32872 32873
spec 3171 730 3172
spec 32874 1 32875
subst 32850 22976 32851 32871 32876
subst 32850 32851 32788 32866 32877
= 32785 64
refl 21541
law 32880
subst 32879 3814 4169 32807 32881
subst 32848 22975 32788 32878 32882
refl 32784
law 32884
subst 32847 21541 32788 32883 32885
subst 32787 32794 32789 32795 32886
subst 32787 32789 32775 32846 32887
+ 142 64
= 11486 32889
= 1 1496
refl 3814
law 32892
subst 32891 3814 438 2084 32893
subst 32890 438 3814 32894 11648
subst 11645 32784 32775 32888 32895
subst 11672 442 32775 32896 2084
+ 438 2696
= 32782 32898
refl 32780
law 32900
subst 32899 3814 438 2084 32901
subst 32783 440 32775 32897 32902
* 5 4169
+ 32904 142
= 1 32782
+ 142 32904
spec 11675 32904 11676
= 32782 10010
= 32781 1
* 4169 5
* 12350 17
= 32912 1
* 17 11612
* 127 12314
= 32915 1
* 4283 730
spec 21500 730 21501
* 69 730
* 541 989
= 32920 32804
refl 32919
law 32922
subst 32921 69 4283 21452 32923
= 1 32920
spec 28947 730 28948
subst 32925 32919 32914 32926 32923
subst 32916 32919 32917 32924 32927
subst 32916 32917 32904 32918 32928
* 17 1523
* 127 21549
= 32931 321
spec 32805 5 32806
refl 32930
law 32934
subst 32932 1523 11612 32933 32935
spec 32874 5 32875
subst 32913 32930 32914 32936 32937
subst 32913 32914 32904 32929 32938
= 32781 2696
refl 32779
law 32941
subst 32940 3814 4169 32807 32942
subst 32910 32911 32904 32939 32943
subst 32909 32779 32904 32944 32901
subst 32783 32907 32905 32908 32945
subst 32906 32780 32905 32946 32901
= 32767 10010
= 32766 1
* 730 4283
* 989 754
= 32951 1
* 5 3814
* 17 1496
= 32954 70
refl 32953
law 32956
subst 32955 3814 4169 32807 32957
* 11612 17
* 12314 1
* 17 1008
= 32960 32961
spec 2925 730 2926
spec 32962 17 32963
* 1523 17
* 21549 127
= 32966 2755
refl 32965
law 32968
subst 32967 1523 11612 32933 32969
= 1 32966
* 989 70
= 21550 32972
spec 32829 5 32830
spec 32973 17 32974
subst 32971 32965 32950 32975 32969
subst 32952 32965 32959 32970 32976
subst 32952 32959 32953 32964 32977
subst 32952 32953 32904 32958 32978
= 32766 1008
refl 32773
law 32981
subst 32980 69 4283 21452 32982
subst 32949 32950 32904 32979 32983
refl 32774
law 32985
subst 32948 32773 32904 32984 32986
subst 32778 32907 32905 32908 32987
subst 32778 32905 32780 32947 32988
subst 32778 32780 32775 32903 32989
mp 32776 32777 32990
intro 32991
mp 32771 32772 32992
intro 32993
mp 32765 2084 32994
intro 32995
gen 32996
mp 445 2084 32997
intro 32998
dne 32999
mp 32756 2084 33000
intro 33001
gen 33002
mp 448 2084 33003
intro 33004
dne 33005
mp 11493 2084 33006
intro 33007
gen 33008
mp 498 2084 33009
intro 33010
dne 33011
intro 33012
intro 33013
gen 33014
gen 33015
gen 33016
gen 33017
mp 505 32749 33018
intro 33019
spec 31112 1 2084
= 475 473
spec 31102 5 2084
+ 142 1521
= 1 33024
refl 473
law 33026
subst 33025 473 475 2084 33027
mp 33022 33023 33028
intro 33029
mp 31104 33021 33030
intro 33031
mp 31114 2084 33032
intro 33033
gen 33034
mp 478 2084 33035
intro 33036
dne 33037
mp 31107 2084 33038
intro 33039
gen 33040
mp 481 2084 33041
intro 33042
dne 33043
intro 33044
gen 33045
gen 33046
gen 33047
mp 495 33020 33048
intro 33049
= 10870 32758
imp 33051 89
all 33052
imp 33053 89
imp 33054 89
all 33055
imp 33056 89
+ 994 10817
+ 730 3825
= 33058 33059
imp 33060 89
all 33061
imp 33062 89
imp 33063 89
all 33064
imp 33065 89
* 994 148
+ 989 33067
= 33068 32758
imp 33069 89
all 33070
imp 33071 89
spec 33064 150 2084
* 989 150
+ 730 33074
* 989 25
+ 142 33076
= 33075 33077
spec 33070 25 2084
= 33068 1
+ 11746 1501
+ 989 7551
+ 33082 1488
= 33083 1
+ 438 21549
+ 33085 1501
+ 730 21765
+ 33087 1488
= 33088 1
+ 31117 21549
+ 730 1488
+ 33091 21765
= 33092 1
+ 22170 21549
+ 10926 21765
= 33095 1
+ 12314 142
+ 32804 33097
* 994 150
+ 438 33099
= 1 33100
= 33100 1
+ 32804 12314
+ 142 33103
+ 22969 23074
+ 438 33105
= 33106 1
+ 142 12314
+ 32804 33108
+ 438 23074
+ 22969 33110
+ 22969 1
= 33111 33112
spec 11675 12314 11676
refl 33109
law 33115
subst 33113 33108 33097 33114 33116
+ 438 33112
+ 22969 10010
= 33118 33119
all 10028
spec 34 142 2084
spec 33121 32804 33122
spec 33120 12314 33123
subst 33107 33109 33098 33117 33124
= 33100 10010
= 33099 1
* 989 42
* 994 1850
= 33129 1
+ 1008 21549
+ 10788 21765
= 33132 1
+ 32804 21549
+ 22969 21765
= 33135 33112
= 1490 22817
spec 66 989 2084
spec 33137 17 33138
refl 33134
law 33140
subst 33136 21549 12314 33139 33141
= 33132 22549
spec 33137 1 33138
refl 33131
law 33145
subst 33143 1008 32804 33144 33146
subst 33133 33134 33103 33142 33147
* 994 8
+ 10788 1490
= 33149 33150
all 23117
spec 74 989 2084
spec 33152 1 33153
spec 33151 17 33154
subst 33130 33131 33103 33148 33155
= 33099 1490
refl 33076
law 33158
subst 33157 25 42 11076 33159
subst 33127 33128 33103 33156 33160
refl 33077
law 33162
subst 33126 33076 33103 33161 33163
subst 33102 33104 33098 33125 33164
subst 33101 33077 33098 33165 33163
+ 32804 142
+ 33167 12314
+ 22969 438
+ 33169 23074
= 33170 1
+ 33169 1
= 33172 33119
+ 22971 5
+ 33174 1
+ 22971 8
= 33175 33176
all 33177
spec 23 32804 2084
spec 33178 142 33179
spec 33173 12314 33180
subst 33171 33109 33098 33117 33181
+ 33167 21549
+ 33169 21765
= 33184 33172
refl 33183
law 33186
subst 33185 21549 12314 33139 33187
= 33095 22549
= 10926 1
+ 142 32804
spec 11675 32804 11676
= 10926 10010
refl 22170
law 33194
subst 33193 1008 32804 33144 33195
subst 33190 33191 33167 33192 33196
refl 33094
law 33198
subst 33189 22170 33167 33197 33199
subst 33096 33183 33168 33188 33200
subst 33096 33168 33098 33182 33201
subst 33096 33098 33077 33166 33202
= 33092 22549
refl 33090
law 33205
subst 33204 31117 22170 2084 33206
subst 33093 33094 33077 33203 33207
+ 12314 438
+ 32812 33209
= 1 33092
+ 32812 438
+ 33212 12314
+ 6992 730
+ 33214 23074
= 33215 1
+ 438 12314
+ 32812 33217
+ 730 23074
+ 6992 33219
+ 6992 1
= 33220 33221
spec 10389 12314 10390
refl 33218
law 33224
subst 33222 33217 33209 33223 33225
+ 33214 1
+ 6992 10026
= 33227 33228
+ 23342 5
+ 33230 1
+ 23342 8
= 33231 33232
all 33233
spec 23 32812 2084
spec 33234 438 33235
spec 33229 12314 33236
subst 33216 33218 33210 33226 33237
+ 33212 21549
+ 33214 21765
= 33240 33227
refl 33239
law 33242
subst 33241 21549 12314 33139 33243
= 33091 1
+ 438 32812
spec 10389 32812 10390
= 33091 10026
spec 33137 5 33138
refl 31117
law 33250
subst 33248 1501 32812 33249 33251
subst 33245 33246 33212 33247 33252
subst 33204 31117 33212 33253 33206
subst 33093 33239 33213 33244 33254
subst 33093 33213 33210 33238 33255
subst 33211 33090 33210 33256 33206
+ 33209 32812
+ 23074 730
+ 33259 6992
= 33260 1
+ 12314 33212
+ 23074 33221
+ 23074 1
+ 6992 33264
= 33263 33265
+ 23076 8
+ 23076 1
+ 5 33268
= 33267 33269
all 33270
spec 34 12314 2084
spec 33271 32812 33272
spec 33266 438 33273
+ 12314 33246
+ 730 6992
+ 23074 33276
= 33277 33264
refl 33275
law 33279
subst 33278 33246 33212 33247 33280
+ 33259 1
+ 23074 10026
= 33282 33283
+ 23076 5
+ 33285 1
= 33286 33267
all 33287
spec 23 12314 2084
spec 33288 438 33289
spec 33284 32812 33290
subst 33261 33275 33262 33281 33291
subst 33261 33262 33210 33274 33292
+ 33209 1501
+ 33259 1488
= 33295 33282
refl 33294
law 33297
subst 33296 1501 32812 33249 33298
+ 1 1488
= 33088 33300
= 33087 1
= 33087 10026
refl 33085
law 33304
subst 33303 21549 12314 33139 33305
subst 33302 33217 33209 33223 33306
refl 33086
law 33308
subst 33301 33085 33209 33307 33309
subst 33089 33294 33258 33299 33310
subst 33089 33258 33210 33293 33311
subst 33089 33210 33090 33257 33312
subst 33089 33090 33077 33208 33313
= 33083 33300
refl 33081
law 33316
subst 33315 11746 33085 2084 33317
subst 33084 33086 33077 33314 33318
+ 12350 730
+ 32812 33320
= 1 33083
+ 33320 32812
+ 7570 989
+ 33324 6992
= 33325 1
+ 32812 730
+ 12350 33327
+ 7570 33221
+ 7570 1
+ 6992 33330
= 33329 33331
* 438 1577
+ 33333 8
+ 33333 1
+ 5 33335
= 33334 33336
all 33337
spec 34 12350 2084
spec 33338 32812 33339
spec 33332 730 33340
+ 730 32812
+ 12350 33342
+ 989 6992
+ 7570 33344
= 33345 33330
spec 23171 32812 23172
refl 33343
law 33348
subst 33346 33342 33327 33347 33349
+ 33324 1
+ 7570 10030
= 33351 33352
+ 33333 5
+ 33354 1
= 33355 33334
all 33356
spec 23 12350 2084
spec 33357 730 33358
spec 33353 32812 33359
subst 33326 33343 33328 33350 33360
subst 33326 33328 33321 33341 33361
+ 33320 1501
+ 33324 1488
= 33364 33351
refl 33363
law 33366
subst 33365 1501 32812 33249 33367
= 33082 1
+ 730 12350
spec 23171 12350 23172
= 33082 10030
spec 33137 127 33138
refl 11746
law 33374
subst 33372 1496 12350 33373 33375
subst 33369 33370 33320 33371 33376
subst 33315 11746 33320 33377 33317
subst 33084 33363 33323 33368 33378
subst 33084 33323 33321 33362 33379
subst 33322 33081 33321 33380 33317
+ 32812 12350
+ 730 33382
+ 6992 7570
+ 989 33384
= 33385 1
+ 32812 33370
+ 989 7570
+ 6992 33388
= 33389 33221
refl 33387
law 33391
subst 33390 33370 33320 33371 33392
+ 989 33221
+ 6992 10030
= 33394 33395
spec 23180 32812 23181
spec 33396 12350 33397
subst 33386 33387 33321 33393 33398
= 33068 10030
= 33067 1
* 989 1850
* 994 1803
= 33403 1
+ 1501 1496
+ 1488 7551
= 33406 1
+ 32812 1496
+ 6992 7551
= 33409 33221
refl 33408
law 33411
subst 33410 1496 12350 33373 33412
+ 1 7551
= 33406 33414
refl 33405
law 33416
subst 33415 1501 32812 33249 33417
subst 33407 33408 33382 33413 33418
* 994 25
+ 1488 1490
= 33420 33421
spec 33152 5 33153
spec 33422 127 33423
subst 33404 33405 33382 33419 33424
= 33067 1490
refl 33074
law 33427
subst 33426 150 1850 14740 33428
subst 33401 33402 33382 33425 33429
refl 33075
law 33431
subst 33400 33074 33382 33430 33432
subst 33080 33383 33321 33399 33433
subst 33080 33321 33081 33381 33434
subst 33080 33081 33077 33319 33435
mp 33078 33079 33436
intro 33437
mp 33072 33073 33438
intro 33439
mp 33066 2084 33440
intro 33441
gen 33442
mp 32752 2084 33443
intro 33444
dne 33445
mp 33057 2084 33446
intro 33447
gen 33448
mp 32755 2084 33449
intro 33450
dne 33451
mp 22177 2084 33452
intro 33453
gen 33454
mp 445 2084 33455
intro 33456
dne 33457
mp 22169 2084 33458
intro 33459
gen 33460
mp 448 2084 33461
intro 33462
dne 33463
intro 33464
intro 33465
gen 33466
gen 33467
gen 33468
gen 33469
mp 471 33050 33470
intro 33471
+ 127 161
= 474 33473
imp 33474 89
all 33475
imp 33476 89
= 474 161
imp 33478 89
all 33479
imp 33480 89
imp 29711 894
imp 927 33482
= 1881 17
imp 33484 89
all 33485
imp 33486 89
imp 25187 33487
imp 11365 33488
all 33489
spec 420 127 2084
spec 33490 17 33491
spec 33483 163 33492
= 163 163
spec 33479 5 2084
mp 33494 33495 2533
intro 33496
mp 33481 33493 33497
= 321 422
spec 33475 1 2084
= 472 1
= 1 33473
refl 422
law 33503
subst 33502 422 423 2084 33504
+ 0 472
= 1 33506
= 33506 1
+ 0 2755
spec 3 2755 2084
= 33506 2
refl 423
law 33512
subst 33511 321 2755 29073 33513
subst 33508 33509 2755 33510 33514
subst 33507 423 2755 33515 33513
subst 33501 2755 423 33516 29073
subst 33501 423 422 33505 33517
mp 33499 33500 33518
intro 33519
mp 33477 33498 33520
mp 499 2084 33521
intro 33522
gen 33523
mp 426 2084 33524
intro 33525
dne 33526
mp 403 2084 33527
intro 33528
gen 33529
mp 429 2084 33530
intro 33531
dne 33532
intro 33533
gen 33534
gen 33535
mp 437 33472 33536
intro 33537
= 321 4076
imp 33539 89
all 33540
imp 33541 89
imp 25127 2148
imp 2154 33543
imp 906 927
imp 923 33545
all 33546
spec 415 17 2084
spec 33547 1 33548
spec 33544 5 33549
mp 411 33550 2084
subst 2148 8 13 4280 2084
mp 33542 33551 33552
intro 33553
intro 33554
gen 33555
gen 33556
gen 33557
mp 421 33538 33558
intro 33559
+ 1014 1
= 33561 142
imp 33562 89
all 33563
imp 33564 89
spec 102 142 2084
subst 11365 0 17 2506 33566
intro 33567
+ 0 142
= 11230 33569
imp 33570 89
all 33571
imp 33572 89
= 10325 2540
imp 33574 89
all 33575
imp 33576 89
= 143 0
imp 33578 89
all 33579
imp 33580 89
imp 33577 33581
= 10066 18
imp 33583 89
all 33584
imp 33585 89
imp 33586 27707
all 33587
spec 181 17 2084
spec 33588 0 33589
spec 33582 127 33590
= 33561 33569
imp 33592 89
all 33593
imp 33594 89
= 11230 1014
imp 33596 89
all 33597
imp 33598 89
= 11244 1339
imp 33600 89
all 33601
imp 33602 89
+ 1339 1
= 33604 5
imp 33605 89
all 33606
imp 33607 89
imp 33608 11256
imp 33603 33609
+ 0 127
spec 11271 856 11272
spec 33610 33611 33612
= 1805 856
= 11229 1
imp 33615 11256
spec 125 1805 2084
spec 33616 856 33617
= 1 1014
refl 856
law 33620
subst 33619 856 1805 12294 33621
mp 33614 33618 33622
mp 33599 33613 33623
= 143 33569
imp 33625 89
all 33626
imp 33627 89
= 33604 438
imp 33629 89
all 33630
imp 33631 89
imp 11286 33608
imp 33632 33633
+ 1009 1
= 33635 17
imp 33636 89
all 33637
imp 33638 89
= 33635 5
imp 33640 89
all 33641
imp 33642 89
imp 123 33643
imp 33639 33644
all 33645
spec 140 856 2084
spec 33646 127 33647
spec 33634 33611 33648
mp 33565 33649 2084
= 127 33611
imp 29689 11286
spec 125 127 2084
spec 33652 33611 33653
= 1 33569
spec 3 127 2084
refl 33611
law 33657
subst 33655 33611 127 33656 33658
mp 33651 33654 33659
mp 33628 33650 33660
mp 33595 33624 33661
mp 33573 33591 33662
mp 21817 21932 33663
mp 314 33568 33664
intro 33665
= 31515 142
imp 33667 89
all 33668
imp 33669 89
= 33561 439
imp 33671 89
all 33672
imp 33673 89
= 33604 3814
imp 33675 89
all 33676
imp 33677 89
= 26186 5
imp 33679 89
all 33680
imp 33681 89
imp 33682 33608
imp 33678 33683
spec 33646 474 33647
spec 33684 127 33685
= 856 474
= 1014 1
imp 33688 33608
spec 125 856 2084
spec 33689 474 33690
= 1 439
refl 474
law 33693
subst 33692 474 856 2084 33694
mp 33687 33691 33695
mp 33674 33686 33696
= 26091 142
imp 33698 89
all 33699
imp 33700 89
= 31515 1521
imp 33702 89
all 33703
imp 33704 89
= 26186 1520
imp 33706 89
all 33707
imp 33708 89
+ 1520 1
= 33710 5
imp 33711 89
all 33712
imp 33713 89
imp 33714 33682
imp 33709 33715
+ 1496 1
= 33717 17
imp 33718 89
all 33719
imp 33720 89
= 33717 5
imp 33722 89
all 33723
imp 33724 89
imp 123 33725
imp 33721 33726
all 33727
spec 140 474 2084
spec 33728 472 33729
spec 33716 127 33730
= 10026 730
imp 33732 89
all 33733
imp 33734 89
= 26186 1523
imp 33736 89
all 33737
imp 33738 89
imp 123 33739
imp 33735 33740
= 10030 989
imp 33742 89
all 33743
imp 33744 89
+ 21549 1
= 33746 1501
imp 33747 89
all 33748
imp 33749 89
imp 123 33750
imp 33745 33751
all 33752
= 10041 127
imp 33754 89
all 33755
imp 33756 89
+ 1488 1
= 33758 163
imp 33759 89
all 33760
imp 33761 89
imp 123 33762
imp 33757 33763
all 33764
all 33765
spec 172 142 2084
spec 33766 142 33767
spec 33753 1 33768
spec 33741 5 33769
spec 107 142 2084
mp 11296 33770 33771
mp 219 33772 32291
mp 33705 33731 33773
= 472 127
= 1521 1
imp 33776 33714
spec 125 472 2084
spec 33777 127 33778
mp 33775 33779 2084
mp 33701 33774 33780
mp 33670 33697 33781
mp 33565 33666 33782
mp 898 2084 33783
intro 33784
spec 29494 1 2084
= 11094 1014
= 12292 10096
= 1523 142
imp 33788 33789
+ 1 21549
= 33791 13
= 21549 5
imp 33792 33793
all 33794
spec 46 441 2084
spec 33795 127 33796
spec 33790 142 33797
= 1880 1
+ 1520 1523
= 33800 1
* 730 150
= 33802 1
= 33802 1881
refl 29640
law 33805
subst 33804 25 5 2084 33806
subst 33803 439 1014 2084 33807
= 1 33802
* 730 128
+ 1520 1881
= 33810 33811
* 989 8
+ 1501 1008
= 33813 33814
all 33815
spec 74 438 2084
spec 33816 17 33817
spec 33812 1 33818
subst 33809 29640 29641 33819 33806
subst 33801 29640 1014 33808 33820
= 1880 12292
= 1 1520
refl 1521
law 33824
subst 33823 1521 142 2084 33825
refl 11094
law 33827
subst 33822 142 1521 33826 33828
subst 33799 29641 1014 33821 33829
mp 33787 33798 33830
mp 895 33786 33831
intro 33832
mp 29496 2084 33833
intro 33834
gen 33835
mp 122 2084 33836
intro 33837
dne 33838
mp 898 2084 33839
intro 33840
mp 215 33785 33841
intro 33842
dne 33843
mp 898 2084 33844
intro 33845
gen 33846
mp 29620 2084 33847
intro 33848
dne 33849
mp 2154 2084 33850
intro 33851
gen 33852
mp 402 2084 33853
intro 33854
dne 33855
intro 33856
intro 33857
gen 33858
gen 33859
gen 33860
mp 416 33560 33861
intro 33862
mp 383 2084 2084
intro 33864
intro 33865
mp 385 2084 33866
intro 33867
dne 33868
mp 382 33869 2125
intro 33870
dne 33871
mp 254 2084 33872
mp 385 2084 4036
intro 33874
dne 33875
mp 373 2084 33876
mp 377 23594 2084
mp 373 33878 2084
intro 33879
intro 33880
gen 33881
mp 389 33877 33882
intro 33883
mp 392 33873 33884
intro 33885
intro 33886
gen 33887
gen 33888
gen 33889
mp 399 33863 33890
intro 33891
+ 17 51
+ 33893 1
= 33894 26466
imp 33895 89
all 33896
imp 33897 89
= 10325 18
imp 33899 89
all 33900
imp 33901 89
imp 33902 11219
all 33903
spec 181 5 2084
spec 33904 1 33905
spec 179 51 33906
= 184 26466
imp 33908 89
all 33909
imp 33910 89
= 33894 183
imp 33912 89
all 33913
imp 33914 89
+ 26799 1
= 33916 277
imp 33917 89
all 33918
imp 33919 89
= 33916 5
imp 33921 89
all 33922
imp 33923 89
imp 11057 33924
imp 33920 33925
+ 26801 1
= 33927 17
imp 33928 89
all 33929
imp 33930 89
= 33927 5
imp 33932 89
all 33933
imp 33934 89
imp 123 33935
imp 33931 33936
all 33937
spec 140 26466 2084
spec 33938 6 33939
spec 33926 9596 33940
= 26466 6
= 33893 1
imp 33943 33924
spec 125 26466 2084
spec 33944 6 33945
= 1 183
= 183 1
spec 4278 51 4279
= 1 33893
s 2274
= 33951 208
refl 26470
law 33953
subst 33952 2271 5 2521 33954
addS 5 0
law 33956
subst 33943 26470 6 33955 33957
refl 26466
law 33959
subst 33950 26466 6 33958 33960
subst 33948 26466 8817 33949 33961
refl 6
law 33963
subst 33947 6 8817 33962 33964
subst 33943 8817 6 33965 33949
mp 33942 33946 33966
mp 33915 33941 33967
= 7 26466
imp 33969 89
all 33970
imp 33971 89
spec 25904 9596 25905
mp 188 33973 2084
= 208 9596
spec 26459 9596 26460
subst 26467 9596 265 26465 26479
subst 26458 265 9596 33977 26488
mp 33975 33976 33978
mp 33972 33974 33979
mp 33911 33968 33980
mp 33898 33907 33981
intro 33982
gen 33983
gen 33984
mp 369 33892 33985
intro 33986
imp 333 89
all 33988
imp 33989 89
imp 31309 89
all 33991
imp 33992 89
spec 33991 1 2084
imp 546 31309
imp 613 31335
all 33996
imp 31427 31361
all 33998
all 33999
spec 337 127 2084
spec 34000 17 34001
spec 33997 5 34002
spec 33995 1 34003
mp 304 34004 2084
mp 333 33994 34005
intro 34006
mp 33993 2084 34007
intro 34008
gen 34009
mp 306 2084 34010
intro 34011
dne 34012
mp 33990 2084 34013
intro 34014
gen 34015
mp 309 32317 34016
intro 34017
dne 34018
mp 364 2084 34019
intro 34020
= 5 5
imp 206 34022
+ 59 17
= 34024 17
imp 34025 89
all 34026
imp 34027 89
imp 34028 89
imp 201 34029
imp 34030 89
imp 269 34031
imp 34032 89
imp 34023 34033
imp 34034 89
spec 362 5 2084
intro 2528
mp 34023 2084 34037
mp 34032 34038 32380
intro 34039
mp 34035 34036 34040
intro 34041
mp 364 2084 34042
intro 34043
mp 207 34021 34044
intro 34045
dne 34046
gen 34047
gen 34048
mp 366 33987 34049
intro 34050
mp 316 2084 32413
mp 299 2084 32407
spec 324 5 2084
mp 303 2084 31442
intro 34055
dne 34056
mp 301 34054 34057
intro 34058
mp 326 34053 34059
intro 34060
intro 34061
mp 330 34052 34062
intro 34063
intro 34064
gen 34065
gen 34066
gen 34067
gen 34068
mp 338 34051 34069
intro 34070
spec 270 1 2084
mp 269 34072 2084
imp 31225 89
all 34074
imp 34075 89
imp 31238 89
all 34077
imp 34078 89
subst 340 5 208 2084 2528
+ 31772 5
= 34081 142
imp 34082 89
all 34083
imp 34084 89
imp 34085 89
imp 25429 34086
imp 34087 89
imp 34088 89
all 34089
spec 294 1 2084
spec 293 17 34091
+ 26591 1
= 34093 438
imp 34094 89
imp 30923 34095
imp 34096 89
imp 34097 89
all 34098
imp 34099 89
imp 34100 89
all 34101
imp 34102 89
= 7 574
imp 34104 89
all 34105
imp 34106 89
+ 579 1
= 34108 730
imp 34109 89
imp 34107 34110
imp 34111 89
imp 34112 89
all 34113
imp 34114 89
imp 34115 89
all 34116
imp 34117 89
spec 34116 1 2084
imp 25589 34083
imp 34120 89
spec 34098 5 2084
mp 25589 2084 2084
mp 34082 34123 2084
intro 34124
mp 34121 34122 34125
intro 34126
mp 34100 34119 34127
intro 34128
mp 34118 2084 34129
intro 34130
gen 34131
mp 34084 2084 34132
intro 34133
dne 34134
intro 34135
mp 34085 2084 2084
intro 34137
intro 34138
mp 34087 2084 34139
intro 34140
dne 34141
mp 34085 34136 34142
intro 34143
mp 25429 2084 2084
intro 34145
intro 34146
mp 34087 2084 34147
intro 34148
dne 34149
mp 25429 34144 34150
intro 34151
mp 34088 34152 2084
mp 34103 2084 34153
intro 34154
gen 34155
mp 34090 34092 34156
intro 34157
dne 34158
subst 34079 208 5 34080 34159
mp 34076 2084 34160
intro 34161
gen 34162
mp 211 34073 34163
intro 34164
dne 34165
intro 34166
gen 34167
gen 34168
mp 313 34071 34169
intro 34170
= 283 183
imp 34172 89
all 34173
imp 34174 89
imp 34175 89
imp 281 34176
imp 34177 89
imp 34178 89
all 34179
imp 34180 89
imp 293 34181
all 34182
= 34081 0
imp 34184 89
all 34185
imp 34186 89
imp 34187 89
imp 25429 34188
imp 34189 89
imp 34190 89
all 34191
imp 34192 89
ind 293
+ 58 0
= 34195 0
imp 34196 89
all 34197
imp 34198 89
imp 34199 89
imp 275 34200
imp 34201 89
spec 34191 0 2084
spec 275 1 2084
mp 275 2084 34204
* 208 0
+ 34206 0
= 34207 0
spec 34197 0 2084
* 6 0
+ 34210 0
= 34211 1
mul0 208
law 34213
add0 34206
law 34215
subst 34212 34206 0 34214 34216
mp 34208 34209 34217
intro 34218
mp 34199 34205 34219
intro 34220
mp 34202 34203 34221
intro 34222
mp 34193 34194 34223
+ 582 5
= 34225 277
imp 34226 89
all 34227
imp 34228 89
imp 34229 89
imp 30923 34230
imp 34231 89
imp 34232 89
all 34233
imp 34234 89
mp 287 2084 2084
intro 34236
intro 34237
mp 289 2084 34238
intro 34239
dne 34240
* 574 1
+ 34242 5
= 34243 572
imp 34244 89
all 34245
imp 34246 89
imp 34247 89
imp 34107 34248
imp 34249 89
imp 34250 89
all 34251
imp 34252 89
= 6 277
imp 34254 89
= 26937 572
imp 34256 89
all 34257
imp 34258 89
+ 582 183
= 34260 277
imp 34261 89
all 34262
imp 34263 89
imp 34264 89
imp 34259 34265
imp 34266 89
spec 34251 6 2084
= 184 572
imp 34269 89
all 34270
imp 34271 89
imp 33948 89
imp 34273 27034
imp 11057 34274
spec 225 6 2084
spec 34275 277 34276
mp 34272 34277 2084
mp 34255 34278 2084
mp 34259 2084 34279
+ 282 6
= 34281 183
spec 34262 1 2084
+ 579 183
= 34284 1
s 283
+ 579 17
s 34287
= 34288 208
refl 34286
law 34290
subst 34289 283 17 2084 34291
addS 282 5
law 34293
subst 34285 34286 183 34292 34294
mp 34282 34283 34295
intro 34296
mp 34264 34280 34297
intro 34298
mp 34267 34268 34299
intro 34300
mp 34253 2084 34301
intro 34302
+ 582 0
= 34304 277
imp 34305 89
all 34306
imp 34307 89
imp 34308 89
imp 31707 34309
imp 34310 89
spec 34251 0 2084
spec 275 127 2084
mp 31707 2084 34313
* 277 208
+ 34315 0
= 34316 183
spec 34306 208 2084
+ 32184 0
= 34319 1
+ 282 277
= 32029 1
+ 64 1
+ 64 183
= 34323 34324
= 1 572
subst 33947 6 277 2084 33964
refl 277
law 34328
subst 34326 277 6 34327 34329
+ 58 6
refl 34331
law 34332
subst 34325 6 277 34330 34333
subst 34322 34281 183 34295 34334
mulS 277 1
law 34336
add0 34315
law 34338
subst 34320 34315 34321 34337 34339
subst 34320 34321 183 34335 34340
mp 34317 34318 34341
intro 34342
mp 34308 34314 34343
intro 34344
mp 34311 34312 34345
intro 34346
mp 34253 2084 34347
intro 34348
mp 34255 34303 34349
intro 34350
dne 34351
mp 34253 2084 34352
intro 34353
gen 34354
mp 286 34241 34355
intro 34356
dne 34357
intro 34358
mp 281 2084 2084
intro 34360
intro 34361
mp 289 2084 34362
intro 34363
dne 34364
mp 281 34359 34365
mp 34235 2084 34366
intro 34367
gen 34368
mp 292 2084 34369
intro 34370
dne 34371
intro 34372
gen 34373
mp 34183 34224 34374
gen 34375
mp 295 34171 34376
intro 34377
gen 32403
mp 276 34378 34379
intro 34380
spec 213 1 2084
mp 207 34382 32378
intro 34383
gen 34384
mp 271 34381 34385
intro 34386
mp 102 2084 30622
mp 92 2084 25545
intro 2084
intro 34390
gen 34391
mp 257 34389 34392
intro 34393
mp 260 34388 34394
intro 34395
gen 34396
mp 264 34387 34397
intro 34398
spec 228 0 21383
mp 248 34400 2084
mp 112 34401 4021
intro 34402
gen 34403
mp 250 34399 34404
intro 34405
= 236 235
= 235 30649
imp 34408 30959
imp 1519 34409
= 30649 236
imp 34411 614
imp 11219 34412
all 34413
spec 241 5 2084
spec 34414 17 34415
spec 34410 1 34416
mp 692 34417 26113
* 127 6
= 1 34419
refl 235
law 34421
subst 34420 235 236 2084 34422
mp 34407 34418 34423
subst 340 5 17 34424 2528
mp 37 2084 34425
intro 34426
= 30649 235
= 127 17
imp 34428 34429
imp 147 34430
* 142 208
= 34432 236
imp 34433 31520
imp 27707 34434
all 34435
spec 241 17 2084
spec 34436 5 34437
spec 34431 1 34438
mp 132 34439 2084
mp 237 34440 2084
mp 37 2084 34441
intro 34442
mp 26104 34427 34443
intro 34444
dne 34445
intro 34446
gen 34447
gen 34448
gen 34449
mp 245 34406 34450
intro 34451
= 27169 0
= 142 143
= 1 2250
refl 2255
law 34456
subst 34455 2255 127 26808 34457
subst 34454 0 1 2550 34458
subst 29689 128 17 2084 34459
intro 34460
= 34323 0
= 5663 0
imp 34463 206
spec 233 64 2084
spec 34464 1 34465
+ 4283 5
= 34467 1
* 5 183
= 1 34469
mulS 1 5
law 34471
refl 27169
law 34473
subst 34470 27169 34323 34472 34474
subst 34468 27169 0 2084 34475
mp 34462 34466 34476
mp 206 34461 34477
intro 34478
+ 34419 27169
+ 34419 0
= 34480 34481
+ 1 34469
= 34483 8628
= 34469 0
imp 34484 34485
* 17 277
+ 1 34487
= 34488 13
= 34487 5
imp 34489 34490
all 34491
spec 46 27169 2084
spec 34492 0 34493
spec 34486 34419 34494
* 142 183
+ 34496 34469
= 34497 1
* 128 6
* 9989 183
= 34500 1
* 17 6
* 127 183
= 34503 1
+ 34496 0
= 1 34505
add0 34419
law 34507
refl 34481
law 34509
subst 34506 34481 34419 34508 34510
= 1 34496
refl 34419
law 34513
subst 34512 34419 34502 2084 34514
subst 34504 34419 34481 34511 34515
* 1 183
= 34500 34517
refl 34499
law 34519
subst 34518 128 17 2084 34520
subst 34501 34502 34481 34516 34521
+ 21477 127
+ 64 34523
+ 1 34524
= 1 34500
* 10108 8817
* 10110 12221
= 34528 1
+ 1 64
+ 34530 34523
+ 5 4283
+ 34532 1
+ 5 5663
= 34533 34534
spec 23 1 2084
spec 22 64 34536
spec 34535 34523 34537
* 1 8817
* 127 8817
+ 34539 34540
* 5 12221
* 142 12221
+ 34542 34543
= 34544 1
+ 34530 34540
+ 34532 34543
= 34547 34533
= 34543 1
+ 127 21477
spec 10161 21477 10162
+ 21836 163
+ 21575 161
= 34553 1
+ 127 163
+ 142 161
= 34556 143
refl 34555
law 34558
subst 34557 163 21477 26636 34559
= 34553 26785
spec 53 127 2084
refl 34552
law 34563
subst 34561 21836 127 34562 34564
subst 34554 34555 34550 34560 34565
* 142 265
+ 21575 474
= 34567 34568
spec 29970 51 29971
spec 34569 5 34570
subst 34549 34552 34550 34566 34571
subst 34549 34550 34523 34551 34572
refl 34546
law 34574
subst 34548 34540 34523 34573 34575
+ 1 34543
= 34544 34577
= 34542 1
+ 52 64
+ 12407 4283
= 34581 4940
refl 34580
law 34583
subst 34582 52 1 12412 34584
spec 27130 5 27131
subst 34579 34580 34530 34585 34586
refl 34541
law 34588
subst 34578 34539 34530 34587 34589
subst 34545 34546 34531 34576 34590
* 10110 1
+ 59 474
= 34592 34593
spec 79 127 20723
spec 34594 8817 34595
subst 34529 34541 34531 34591 34596
subst 34529 34531 34525 34538 34597
* 10108 6
* 10110 183
= 34600 34592
refl 34599
law 34602
subst 34601 6 8817 33962 34603
subst 34518 128 10108 10163 34520
subst 34501 34599 34527 34604 34605
subst 34501 34527 34525 34598 34606
subst 34526 34499 34525 34607 34520
+ 34523 34530
+ 749 142
+ 34610 34532
= 34611 1
+ 64 127
+ 1 34613
+ 21477 34614
+ 4283 142
+ 5 34616
+ 749 34617
= 34618 1
+ 21477 34613
+ 1 34620
+ 749 34616
+ 5 34622
= 34623 8
+ 749 5663
+ 4283 26630
= 34625 34626
spec 30055 64 30056
spec 34627 127 34628
refl 34621
law 34630
subst 34624 34620 34524 34629 34631
+ 5 26630
= 29934 34633
spec 30055 1 30056
spec 34634 34613 34635
subst 34619 34621 34525 34632 34636
+ 127 34530
+ 21477 34638
+ 142 34532
+ 749 34640
= 34641 26630
= 34640 1
+ 127 64
+ 1 34644
+ 142 4283
+ 5 34646
= 34647 8
spec 10161 64 10162
refl 34645
law 34650
subst 34648 34644 34613 34649 34651
spec 10008 64 10015
subst 34643 34645 34614 34652 34653
refl 34639
law 34655
subst 34642 34638 34614 34654 34656
+ 34610 1
+ 749 143
= 34658 34659
+ 3146 5
+ 34661 1
= 34662 30051
all 34663
spec 23 21477 2084
spec 34664 127 34665
spec 34660 34530 34666
subst 34612 34639 34615 34657 34667
subst 34612 34615 34525 34637 34668
+ 34523 27169
+ 34610 34469
= 34671 34658
= 34469 1
= 34469 59
subst 34674 6 8817 33962 34474
subst 34673 34539 34530 34587 34675
refl 34670
law 34677
subst 34672 27169 34530 34676 34678
= 34497 34483
= 34496 1
= 34496 474
subst 34682 6 8817 33962 34514
subst 34681 34540 34523 34573 34683
refl 34480
law 34685
subst 34680 34419 34523 34684 34686
subst 34498 34670 34609 34679 34687
subst 34498 34609 34525 34669 34688
subst 34498 34525 34499 34608 34689
subst 34498 34499 34481 34522 34690
mp 34482 34495 34691
mp 34453 34479 34692
mp 34429 2084 34693
intro 34694
gen 34695
mp 131 2084 34696
intro 34697
dne 34698
intro 34699
intro 34700
gen 34701
gen 34702
gen 34703
mp 242 34452 34704
intro 34705
+ 5 208
= 34707 0
= 208 0
imp 34708 34709
imp 232 34710
all 34711
= 8628 0
imp 34713 32358
ind 232
mp 34714 34715 32373
= 9 0
nz 8
law 34718
s 18
= 34720 1
+ 17 6
= 1 34722
addS 5 1
law 34724
refl 34707
law 34726
subst 34723 34707 9 34725 34727
subst 34721 34707 0 2084 34728
mp 34717 34719 34729
intro 34730
dne 34731
intro 34732
intro 34733
gen 34734
mp 34712 34716 34735
gen 34736
mp 234 34706 34737
intro 34738
spec 11070 1 11071
spec 11130 5 34740
imp 616 11057
imp 136 34742
spec 225 5 2084
spec 34743 1 34744
mp 123 34745 2084
mp 202 34746 2084
mp 201 34741 34747
mp 219 34748 2084
mp 11154 11155 34749
intro 34750
dne 34751
intro 34752
intro 34753
gen 34754
gen 34755
mp 230 34739 34756
intro 34757
mp 207 34382 2084
spec 1225 1 2084
+ 572 5
= 34761 1
= 1 148
refl 150
law 34764
subst 34763 150 17 2084 34765
subst 315 17 150 34766 2505
= 34761 143
+ 51 10108
+ 127 208
+ 142 6
= 1 34771
= 34771 1
+ 127 265
+ 142 8817
= 34775 1
+ 51 128
+ 51 9989
= 34778 265
refl 34777
law 34780
subst 34779 128 10108 10163 34781
+ 142 265
+ 51 143
= 34783 34784
spec 10013 51 10014
spec 34785 1 34786
subst 34776 34777 34769 34782 34787
= 34771 143
refl 34770
law 34790
subst 34789 208 265 26488 34791
subst 34773 34774 34769 34788 34792
subst 34772 34770 34769 34793 34791
+ 8401 1
+ 26773 5
= 34796 1
+ 26773 1
= 34798 34784
spec 8821 127 8822
spec 34799 1 34800
subst 34797 34777 34769 34782 34801
= 34761 13
refl 594
law 34804
subst 34803 277 8401 26818 34805
subst 34762 34795 34769 34802 34806
subst 34762 34769 34770 34794 34807
subst 34768 208 5 34080 34808
subst 34762 150 17 34767 34809
mp 11125 34760 34810
intro 34811
mp 1227 2084 34812
intro 34813
gen 34814
mp 211 34759 34815
intro 34816
dne 34817
mp 11128 2084 34818
intro 34819
= 127 128
subst 34821 0 1 2550 2500
subst 11405 25 5 2084 34822
mp 37 2084 34823
intro 34824
dne 34825
mp 11128 2084 34826
intro 34827
mp 207 34820 34828
intro 34829
dne 34830
mp 11128 2084 34831
intro 34832
gen 34833
mp 122 2084 34834
intro 34835
dne 34836
intro 34837
intro 34838
gen 34839
gen 34840
mp 226 34758 34841
intro 34842
= 8 183
imp 34844 89
all 34845
imp 34846 89
imp 1157 34847
all 34848
imp 221 34849
all 34850
imp 112 89
imp 34852 248
all 34853
ind 221
mp 112 2084 4021
intro 34856
dne 34857
intro 34858
gen 34859
mp 34854 34855 34860
= 8 572
imp 34862 89
all 34863
imp 34864 89
spec 190 1 2084
spec 189 17 34866
spec 26110 1 2084
imp 11053 31731
spec 190 17 2084
spec 34869 1 34870
mp 136 34871 2084
subst 11067 208 5 34080 34872
mp 11128 2084 34873
intro 34874
mp 11189 34868 34875
mp 11020 34867 34876
subst 34865 208 5 34080 34877
mp 30850 2084 34878
intro 34879
gen 34880
mp 211 34759 34881
intro 34882
dne 34883
mp 34847 2084 34884
intro 34885
spec 112 6 2084
subst 27039 0 1 2550 34887
mp 34847 2084 34888
intro 34889
mp 207 34886 34890
intro 34891
dne 34892
intro 34893
gen 34894
intro 34895
gen 34896
mp 34851 34861 34897
mp 222 34843 34898
intro 34899
imp 34709 89
= 6 208
imp 34902 89
all 34903
imp 34904 89
imp 34901 34905
imp 213 34906
all 34907
imp 32358 89
= 0 208
imp 34910 89
all 34911
imp 34912 89
imp 34909 34913
ind 213
mp 32358 2084 4045
intro 34916
dne 34917
intro 34918
mp 34914 34915 34919
= 208 208
spec 34903 1 2084
refl 208
law 34923
mp 34921 34922 34924
intro 34925
intro 34926
intro 34927
gen 34928
mp 34908 34920 34929
mp 214 34900 34930
intro 34931
mp 201 34741 2084
spec 125 1 2084
spec 124 5 34934
subst 340 5 1 2084 2528
mp 1106 34935 34936
mp 219 34933 34937
mp 11154 11155 34938
intro 34939
intro 34940
gen 34941
gen 34942
mp 205 34932 34943
intro 34944
nz 1
law 34946
= 34707 2271
+ 1 6
= 34949 8628
= 6 0
imp 34950 34951
+ 1 183
= 34953 13
= 183 5
imp 34954 34955
all 34956
spec 46 208 2084
spec 34957 0 34958
spec 34952 5 34959
= 34722 1
+ 183 5
= 34962 1
subst 34963 5 2271 2524 2084
+ 51 13
= 1 34962
+ 12221 5
= 34967 1
+ 51 18
= 34969 265
refl 8819
law 34971
subst 34970 8 13 4280 34972
+ 12221 1
+ 51 25
= 34974 34975
spec 8821 5 8822
spec 34976 1 34977
subst 34968 8819 34965 34973 34978
= 34962 13
refl 7
law 34981
subst 34980 6 8817 33962 34982
subst 34963 8818 34965 34979 34983
subst 34966 7 34965 34984 34982
+ 5 265
+ 17 8817
= 34987 1
+ 17 265
= 34989 34975
spec 14783 51 14784
spec 34990 1 34991
subst 34988 8819 34965 34973 34992
= 34722 25
subst 34994 208 265 26488 34727
subst 34961 34986 34965 34993 34995
subst 34961 34965 7 34985 34996
subst 34961 7 2271 34964 34997
mp 34948 34960 34998
mp 34709 34947 34999
mp 89 2084 35000
intro 35001
gen 35002
mp 194 2084 35003
intro 35004
dne 35005
intro 35006
gen 35007
mp 197 34945 35008
intro 35009
spec 25900 1 2084
+ 277 5
= 35012 208
subst 340 5 25 11391 2528
= 35012 1
+ 51 42
s 25
s 150
= 1 35018
= 35018 1
+ 42 51
+ 1850 51
= 35022 1
+ 1 12221
= 34986 8819
spec 34 1 2084
spec 33 51 35026
spec 35025 17 35027
+ 1 33893
+ 5 26799
= 35030 8
spec 10293 51 10294
refl 35029
law 35033
subst 35031 33893 12221 35032 35034
= 11156 14781
spec 22 17 34536
spec 35036 51 35037
subst 35023 35029 35024 35035 35038
subst 35023 35024 35016 35028 35039
s 42
= 1 35022
+ 42 0
s 35043
+ 1850 0
s 35045
= 35046 208
add0 42
law 35048
refl 35044
law 35050
subst 35047 35043 42 35049 35051
addS 42 0
law 35053
subst 35023 35044 35041 35052 35054
refl 35021
law 35056
subst 35042 35021 35041 35055 35057
= 35018 208
refl 35017
law 35060
subst 35059 25 42 11076 35061
subst 35020 35041 35021 35058 35062
subst 35020 35021 35016 35040 35063
subst 35019 35017 35016 35064 35061
+ 8401 5
= 35066 1
+ 51 150
= 35068 265
refl 34975
law 35070
subst 35069 25 42 11076 35071
= 34795 34777
spec 8821 17 8822
spec 35073 1 35074
subst 35067 34975 35016 35072 35075
= 35012 13
= 277 1
= 1 26799
= 26799 1
= 26804 208
refl 33951
law 35082
subst 35081 2274 17 2497 35083
addS 17 0
law 35085
subst 35080 33951 183 35084 35086
refl 33893
law 35088
subst 35079 33893 183 35087 35089
subst 35078 33893 12221 35032 35090
refl 184
law 35092
subst 35077 183 12221 35091 35093
subst 35015 34974 35016 35076 35094
subst 35015 35016 35017 35065 35095
subst 35013 25 5 35014 35096
mp 185 35011 35097
intro 35098
mp 25902 2084 35099
intro 35100
gen 35101
mp 122 2084 35102
intro 35103
dne 35104
intro 35105
gen 35106
gen 35107
mp 191 35010 35108
intro 35109
spec 145 1 2084
+ 128 5
= 35112 18
= 10325 128
= 9989 127
imp 35114 35115
= 11297 8
= 1938 5
imp 35117 35118
all 35119
spec 40 128 2084
spec 35120 17 35121
spec 35116 5 35122
+ 9989 17
= 35124 1
+ 1 1850
+ 148 5
= 1 35127
= 35127 1
+ 1803 5
= 35130 1
+ 5 10108
spec 32 127 14785
+ 17 9989
= 35134 25
refl 14781
law 35136
subst 35135 128 10108 10163 35137
= 11165 10222
spec 10340 127 10341
spec 35139 1 35140
subst 35131 14781 35132 35138 35141
subst 35131 35132 35126 35133 35142
= 35127 13
refl 174
law 35145
subst 35144 150 1850 14740 35146
subst 35129 11156 35126 35143 35147
subst 35128 174 35126 35148 35146
+ 10108 5
+ 10110 17
= 35151 1
+ 1 150
+ 5 148
= 35154 8
refl 35153
law 35156
subst 35155 150 1850 14740 35157
+ 10110 1
= 35159 10007
spec 22 127 34536
spec 35160 5 35161
subst 35152 35153 35126 35158 35162
= 35124 42
refl 35112
law 35165
subst 35164 128 10108 10163 35166
subst 35125 35150 35126 35163 35167
subst 35125 35126 174 35149 35168
subst 35125 174 18 2084 35169
mp 35113 35123 35170
mp 129 35111 35171
intro 35172
mp 147 2084 35173
intro 35174
gen 35175
mp 177 2084 35176
intro 35177
dne 35178
intro 35179
gen 35180
gen 35181
gen 35182
mp 182 35110 35183
intro 35184
= 26714 161
imp 35186 89
all 35187
imp 35188 89
= 26726 1498
imp 35190 89
all 35191
imp 35192 89
+ 21477 474
+ 1498 35194
= 35195 161
spec 35191 35194 2084
+ 749 64
+ 7014 35198
= 35199 2755
= 1 6916
refl 8333
law 35202
subst 35201 8333 142 2084 35203
subst 21564 142 8333 35204 21566
* 6916 5
+ 749 35206
+ 7014 35207
* 6916 1
= 35208 35209
subst 29690 128 17 2084 29693
subst 315 17 128 35211 2505
= 35208 1
+ 21477 3146
+ 2996 35214
+ 64 35215
* 8333 128
* 6916 9989
= 1 35218
= 35218 1
* 10347 10108
* 10349 10110
= 35222 1
+ 64 21477
+ 2996 3146
+ 35224 35225
+ 4283 749
+ 11612 7030
+ 35227 35228
= 35229 1
+ 21477 35225
+ 64 35231
+ 749 35228
+ 4283 35233
= 35234 5663
+ 749 11617
+ 11612 26630
= 35236 35237
spec 30055 2996 30056
spec 35238 3146 35239
refl 35232
law 35241
subst 35235 35231 35215 35240 35242
+ 35227 1
= 35244 34626
+ 4929 1
+ 754 8
= 35246 35247
all 35248
spec 23 64 2084
spec 35249 21477 35250
spec 35245 35225 35251
subst 35230 35232 35216 35243 35252
* 5 10108
* 438 10108
+ 35254 35255
* 17 10110
* 730 10110
+ 35257 35258
= 35259 1
+ 35224 35255
+ 35227 35258
= 35262 35244
= 35258 1
+ 441 1498
+ 1523 7014
= 35266 1
+ 2996 1498
+ 11612 7014
= 35269 11617
refl 35268
law 35271
subst 35270 1498 3146 23128 35272
+ 1 7014
= 35266 35274
refl 35265
law 35276
subst 35275 441 2996 11638 35277
subst 35267 35268 35225 35273 35278
spec 33816 1 33817
spec 29645 127 35280
subst 35264 35265 35225 35279 35281
refl 35261
law 35283
subst 35263 35255 35225 35282 35284
+ 1 35258
= 35259 35286
= 35257 1
+ 59 21477
+ 69 749
= 35290 26631
refl 35289
law 35292
subst 35291 59 64 4944 35293
spec 72 127 21337
subst 35288 35289 35224 35294 35295
refl 35256
law 35297
subst 35287 35254 35224 35296 35298
subst 35260 35261 35226 35285 35299
* 10349 1
+ 70 1881
= 35301 35302
spec 18781 438 18782
spec 35303 10108 35304
subst 35223 35256 35226 35300 35305
subst 35223 35226 35216 35253 35306
* 10347 128
* 10349 9989
= 35309 35301
refl 35308
law 35311
subst 35310 128 10108 10163 35312
* 1 9989
= 35218 35314
refl 35217
law 35316
subst 35315 8333 10347 10391 35317
subst 35220 35308 35221 35313 35318
subst 35220 35221 35216 35307 35319
subst 35219 35217 35216 35320 35317
+ 2996 21477
+ 64 35322
+ 3146 35323
+ 11612 749
+ 4283 35325
+ 7030 35326
= 35327 1
+ 3146 35322
+ 64 35329
+ 7030 35325
+ 4283 35331
= 35332 5663
= 35331 1
+ 3146 21477
+ 2996 35335
+ 7030 749
+ 11612 35337
= 35338 11617
+ 7030 1
+ 1 7030
= 35340 35341
spec 15 3146 2084
spec 35342 21477 35343
refl 35336
law 35345
subst 35339 35335 35214 35344 35346
+ 7030 11617
+ 11612 35340
= 35348 35349
+ 30491 8
+ 30491 1
+ 5 35352
= 35351 35353
all 35354
spec 34 3146 2084
spec 35355 2996 35356
spec 35350 21477 35357
subst 35334 35336 35215 35347 35358
refl 35330
law 35360
subst 35333 35329 35215 35359 35361
+ 7030 5663
+ 4283 35340
= 35363 35364
spec 35355 64 35356
spec 35365 35322 35366
subst 35328 35330 35216 35362 35367
* 8333 1
+ 21477 35369
+ 3146 35370
+ 7030 35207
= 35372 35340
= 35207 1
+ 64 2996
+ 21477 35375
+ 4283 11612
+ 749 35377
= 35378 1
+ 21477 2996
+ 64 35380
+ 749 11612
+ 4283 35382
= 35383 5663
spec 26632 2996 26633
refl 35381
law 35386
subst 35384 35380 35322 35385 35387
spec 34627 2996 34628
subst 35379 35381 35323 35388 35389
= 35207 26630
= 35206 1
* 10347 1
* 10349 5
= 35394 1
+ 59 441
+ 69 1523
= 35397 1
+ 64 441
+ 4283 1523
= 35400 5663
refl 35399
law 35402
subst 35401 441 2996 11638 35403
= 35397 12292
refl 35396
law 35406
subst 35405 59 64 4944 35407
subst 35398 35399 35375 35404 35408
spec 35303 1 35304
subst 35395 35396 35375 35409 35410
= 35206 64
refl 35369
law 35413
subst 35412 8333 10347 10391 35414
subst 35392 35393 35375 35411 35415
refl 35370
law 35417
subst 35391 35369 35375 35416 35418
subst 35374 35376 35323 35390 35419
refl 35371
law 35421
subst 35373 35370 35323 35420 35422
+ 1 35207
= 35208 35424
+ 1498 35370
refl 35426
law 35427
subst 35425 1498 3146 23128 35428
subst 35213 35371 35324 35423 35429
subst 35213 35324 35216 35368 35430
subst 35213 35216 35217 35321 35431
subst 35210 128 17 35212 35432
subst 35200 8333 142 35205 35433
mp 35196 35197 35434
intro 35435
mp 35193 2084 35436
intro 35437
gen 35438
mp 131 2084 35439
intro 35440
dne 35441
mp 35189 2084 35442
intro 35443
gen 35444
mp 146 2084 35445
intro 35446
dne 35447
intro 35448
intro 35449
gen 35450
gen 35451
gen 35452
gen 35453
mp 173 35185 35454
intro 35455
+ 1899 1
= 35457 148
imp 35458 89
all 35459
imp 35460 89
+ 2362 1
= 35462 1899
imp 35463 89
all 35464
imp 35465 89
+ 1899 8
= 35467 148
spec 35464 8 2084
+ 2362 18
= 35470 10108
= 35470 11309
= 35470 1
+ 5 11572
+ 1 35474
+ 8333 128
+ 6916 9989
= 1 35477
= 35477 1
+ 10347 10108
+ 10349 10110
= 35481 1
+ 1 11572
+ 5 35483
spec 32 11572 14785
+ 438 10108
+ 5 35486
+ 730 10110
+ 17 35488
= 35489 25
= 35488 1
+ 1 1899
+ 5 2362
= 35493 8
spec 10389 127 10390
refl 35492
law 35496
subst 35494 1899 11572 35495 35497
spec 10028 127 10035
subst 35491 35492 35483 35498 35499
refl 35487
law 35501
subst 35490 35486 35483 35500 35502
+ 10349 1
= 35504 10254
spec 10340 438 10341
spec 35505 10108 35506
subst 35482 35487 35484 35503 35507
subst 35482 35484 35475 35485 35508
+ 10347 128
+ 10349 9989
= 35511 35504
refl 35510
law 35513
subst 35512 128 10108 10163 35514
= 35477 10167
refl 35476
law 35517
subst 35516 8333 10347 10391 35518
subst 35479 35510 35480 35515 35519
subst 35479 35480 35475 35509 35520
subst 35478 35476 35475 35521 35518
+ 11572 13
+ 11582 4076
= 35524 1
+ 1 10347
+ 127 35526
+ 5 10349
+ 142 35528
= 35529 1
+ 127 10347
+ 1 35531
+ 142 10349
+ 5 35533
= 35534 8
spec 10223 438 10224
refl 35532
law 35537
subst 35535 35531 35474 35536 35538
spec 10008 10347 10015
subst 35530 35532 35475 35539 35540
+ 438 13
+ 127 35542
+ 730 4076
+ 142 35544
= 35545 143
= 35544 1
+ 1 8333
+ 5 6916
= 35549 8
refl 35548
law 35551
subst 35550 8333 10347 10391 35552
spec 10028 5 10035
subst 35547 35548 35526 35553 35554
refl 35543
law 35556
subst 35546 35542 35526 35555 35557
+ 11582 1
= 35559 10082
spec 10068 438 10069
spec 35560 13 35561
subst 35525 35543 35527 35558 35562
subst 35525 35527 35475 35541 35563
+ 11572 8
+ 11582 18
= 35566 35559
refl 35565
law 35568
subst 35567 8 13 4280 35569
+ 1 18
= 35470 35571
refl 35467
law 35573
subst 35572 1899 11572 35495 35574
subst 35473 35565 35523 35570 35575
subst 35473 35523 35475 35564 35576
subst 35473 35475 35476 35522 35577
subst 35472 128 17 35212 35578
subst 35471 8333 142 35205 35579
mp 35468 35469 35580
intro 35581
mp 35466 2084 35582
intro 35583
gen 35584
mp 131 2084 35585
intro 35586
dne 35587
mp 35461 2084 35588
intro 35589
gen 35590
mp 146 2084 35591
intro 35592
dne 35593
intro 35594
intro 35595
gen 35596
gen 35597
gen 35598
gen 35599
mp 160 35456 35600
intro 35601
= 10006 17
spec 26088 8 2084
+ 438 18
= 35605 1
= 35605 13
= 1 1938
refl 9989
law 35609
subst 35608 9989 127 2084 35610
refl 127
law 35612
subst 22284 127 9989 35611 35613
+ 1 10110
+ 1938 5
= 1 35616
= 35616 1
+ 10934 5
= 35619 1
+ 5 10096
spec 32 142 14785
+ 17 8333
= 35623 25
spec 11675 1 11676
refl 10007
law 35626
subst 35624 143 10096 35625 35627
+ 17 10010
= 11177 35629
spec 10340 142 10341
spec 35630 1 35631
subst 35620 10007 35621 35628 35632
subst 35620 35621 35615 35622 35633
= 35616 13
spec 11675 5 11676
refl 10325
law 35637
subst 35635 9989 10110 35636 35638
subst 35618 35159 35615 35634 35639
subst 35617 10325 35615 35640 35638
+ 142 13
+ 438 4076
= 35643 1
+ 5 1938
= 35645 8
refl 10167
law 35647
subst 35646 9989 10110 35636 35648
spec 33121 1 33122
spec 10012 5 35650
subst 35644 10167 35615 35649 35651
= 35605 10010
refl 10006
law 35654
subst 35653 8 13 4280 35655
subst 35606 35642 35615 35652 35656
subst 35606 35615 10325 35641 35657
subst 35607 9989 127 35614 35658
subst 35606 128 17 35212 35659
mp 35603 35604 35660
intro 35661
mp 26090 2084 35662
intro 35663
gen 35664
mp 131 2084 35665
intro 35666
dne 35667
mp 11219 2084 35668
intro 35669
gen 35670
mp 131 2084 35671
intro 35672
dne 35673
intro 35674
intro 35675
gen 35676
gen 35677
gen 35678
mp 141 35602 35679
intro 35680
= 2271 1
spec 121 0 2084
= 2274 1
subst 35684 5 1 2084 2521
mp 35682 35683 35685
intro 35686
intro 35687
gen 35688
gen 35689
mp 126 35681 35690
intro 35691
= 9596 208
spec 115 51 2084
= 1 6
subst 35695 208 265 26488 34924
subst 26468 265 208 35696 26465
mp 35693 35694 35697
intro 35698
gen 35699
mp 118 35692 35700
intro 35701
spec 110 1 2084
mp 3 35703 2542
intro 35704
gen 35705
mp 113 35702 35706
intro 35707
= 8628 1
spec 105 0 2084
mp 35709 35710 12419
intro 35711
gen 35712
mp 108 35708 35713
intro 35714
= 2233 0
spec 100 0 2084
mp 35716 35717 2643
intro 35718
gen 35719
mp 103 35715 35720
intro 35721
spec 95 1 2084
mp 56 35723 20614
intro 35724
gen 35725
mp 98 35722 35726
intro 35727
gen 21733
mp 93 35728 35729
intro 35730
* 69 208
* 17 236
= 35732 35733
imp 84 35734
all 35735
* 59 0
* 5 2233
= 35737 35738
ind 84
* 69 0
= 35741 1
= 2219 70
= 1 2226
refl 2233
law 35745
subst 35744 2233 0 2643 35746
refl 2226
law 35748
subst 35743 0 2233 35747 35749
= 1 2219
subst 35751 2226 0 2491 35749
subst 2803 2226 35738 35750 35752
mul0 59
law 35754
subst 35742 0 35738 35753 35755
mp 35739 35740 35756
* 541 6
= 35758 1
+ 82 69
+ 1630 541
= 35761 1
+ 83 69
* 127 69
+ 35764 541
= 35765 1
+ 59 5
* 17 35767
+ 69 17
* 127 35769
= 35770 321
= 1 34502
mulS 5 1
law 35773
refl 236
law 35775
subst 35772 236 35767 35774 35776
refl 35768
law 35778
subst 35771 35767 236 35777 35779
= 1 35770
* 127 300
+ 35764 321
= 35782 35783
spec 29996 59 29997
spec 35784 5 35785
subst 35781 35768 35763 35786 35779
subst 35766 35768 35733 35780 35787
= 35761 29990
refl 35760
law 35790
subst 35789 82 83 2084 35791
subst 35762 35763 35733 35788 35792
mulS 69 1
law 35794
subst 35759 35760 35733 35793 35795
intro 35796
gen 35797
mp 35736 35757 35798
gen 35799
gen 35800
mp 87 35731 35801
intro 35802
* 856 5
= 35804 1
* 5 856
= 35806 1
+ 2696 64
= 30039 1
+ 70 64
+ 163 4283
= 35811 27685
spec 66 1 2084
spec 65 5 35813
refl 35810
law 35815
subst 35812 64 59 35814 35816
= 30039 4940
spec 65 17 35813
refl 35808
law 35820
subst 35818 2696 70 35819 35821
subst 35809 35810 77 35817 35822
* 5 128
+ 21477 59
= 35824 35825
spec 73 17 20703
spec 35826 5 35827
subst 35807 35808 77 35823 35828
* 856 1
* 1 856
= 35830 35831
spec 66 18 2084
spec 35832 1 35833
subst 35805 21306 77 35829 35834
gen 35835
gen 35836
gen 35837
mp 81 35803 35838
intro 35839
* 17 34707
+ 69 235
= 35841 35842
imp 72 35843
all 35844
* 5 8628
+ 59 2226
= 35846 35847
ind 72
* 17 2271
= 35850 1
= 69 1
+ 59 0
+ 69 0
= 35854 300
refl 35853
law 35856
subst 35855 0 2226 35752 35857
= 1 35854
add0 59
law 35860
subst 35859 35853 59 35861 35857
subst 35852 35853 35847 35858 35862
= 35850 70
refl 35846
law 35865
subst 35864 8628 1 12419 35866
subst 35851 59 35847 35863 35867
mp 35848 35849 35868
* 127 34722
= 35870 1
* 17 9
* 127 34720
= 35873 1
+ 68 17
* 127 18
+ 35876 127
= 35877 1
+ 71 17
+ 541 163
+ 35880 127
= 35881 1
+ 70 17
+ 69 35883
+ 163 127
+ 541 35885
= 35886 542
mulS 17 1
law 35888
subst 34420 235 35883 35889 34422
refl 35884
law 35891
subst 35887 35883 235 35890 35892
+ 35880 1
+ 541 27685
= 35894 35895
+ 29519 1
+ 599 8
= 35897 35898
all 35899
spec 23 69 2084
spec 35900 70 35901
spec 35896 17 35902
subst 35882 35884 35842 35893 35903
= 35877 10108
refl 35875
law 35906
subst 35905 68 71 2084 35907
subst 35878 35879 35842 35904 35908
mulS 17 8
law 35910
subst 35874 35875 35842 35909 35911
= 35870 321
refl 35841
law 35914
subst 35913 34707 9 34725 35915
subst 35871 35872 35842 35912 35916
intro 35917
gen 35918
mp 35845 35869 35919
gen 35920
gen 35921
mp 75 35840 35922
intro 35923
* 208 5
= 236 35925
imp 65 35926
all 35927
= 2233 48
ind 65
= 2226 1
subst 27670 48 0 2493 27672
subst 35931 0 48 35932 2643
mp 35929 35930 35933
= 34502 1
= 35769 1
+ 64 5
* 6 17
= 1 35938
spec 62 1 2084
spec 61 5 35940
refl 35925
law 35942
subst 35939 35925 35937 35941 35943
= 35769 42
refl 35767
law 35946
subst 35945 59 64 2084 35947
subst 35936 35937 35925 35944 35948
subst 35935 35767 35925 35949 35774
intro 35950
gen 35951
mp 35928 35934 35952
gen 35953
mp 67 35924 35954
intro 35955
* 6 208
+ 236 208
= 35957 35958
imp 61 35959
all 35960
+ 2233 0
= 34206 35962
ind 61
= 34210 1
+ 2226 0
= 1 35966
add0 2233
law 35968
refl 35962
law 35970
subst 35967 35962 2233 35969 35971
subst 2803 2233 35962 35972 35747
subst 35965 0 35962 35973 34214
mp 35963 35964 35974
* 183 6
= 35976 1
+ 31769 183
= 35978 1
+ 60 6
+ 69 5
+ 35981 183
= 35982 1
+ 60 5
s 35984
+ 35981 17
s 35986
= 35987 1
+ 35767 1
s 35989
+ 35769 5
s 35991
= 35992 1
+ 35767 208
+ 35769 6
= 35995 34949
refl 35994
law 35997
subst 35996 35767 236 35777 35998
= 1 35995
addS 35767 1
law 36001
subst 36000 35994 35990 36002 35998
subst 35993 35994 35958 35999 36003
= 35987 208
+ 35981 1
+ 300 5
= 36006 36007
+ 31448 1
+ 542 5
= 36009 36010
all 36011
spec 29 59 2084
spec 36012 1 36013
spec 36008 5 36014
refl 35985
law 36016
subst 36005 35984 35989 36015 36017
subst 35988 35990 35958 36004 36018
addS 60 5
law 36020
subst 35983 35985 35958 36019 36021
= 35978 34953
subst 36023 58 60 2084 34333
subst 35979 35980 35958 36022 36024
mulS 6 1
law 36026
subst 35977 34331 35958 36025 36027
intro 36028
gen 36029
mp 35961 35975 36030
gen 36031
mp 63 35956 36032
intro 36033
* 51 208
= 36035 208
imp 56 36036
all 36037
* 51 0
= 36039 0
ind 56
mul0 51
law 36042
mp 36040 36041 36043
* 51 6
= 36045 1
+ 55 51
+ 12537 51
= 36048 1
+ 55 0
s 36050
+ 12537 0
s 36052
= 36053 1
subst 26481 55 1 2084 26483
= 36053 208
add0 55
law 36057
refl 36051
law 36059
subst 36056 36050 55 36058 36060
subst 36054 26454 208 36055 36061
addS 55 0
law 36063
subst 36049 36051 208 36062 36064
mulS 51 1
law 36066
subst 36046 36047 208 36065 36067
intro 36068
gen 36069
mp 36038 36044 36070
mp 57 36034 36071
intro 36072
= 12407 1
+ 2233 1
+ 2226 5
= 36076 1
= 36076 13
refl 36075
law 36079
subst 36078 2233 0 2643 36080
subst 36077 2 1 2542 36081
mulS 1 0
law 36083
subst 36074 36075 1 36082 36084
gen 36085
mp 54 36073 36086
intro 36087
* 0 208
= 36089 0
imp 49 36090
all 36091
= 1143 0
ind 49
mp 36093 36094 2614
* 0 6
= 36096 1
+ 48 0
+ 2225 0
= 36099 1
add0 48
law 36101
subst 36100 48 0 2084 36102
mulS 0 1
law 36104
subst 36097 36098 0 36103 36105
intro 36106
gen 36107
mp 36092 36095 36108
mp 50 36088 36109
intro 36110
= 128 25
imp 36112 34429
= 143 8
imp 36114 31520
all 36115
spec 40 17 2084
spec 36116 5 36117
spec 36113 1 36118
= 1850 1
spec 14 5 26464
subst 36120 13 8 36121 2084
subst 11398 42 8 36122 11076
mp 36 36119 36123
intro 36124
gen 36125
gen 36126
gen 36127
mp 47 36111 36128
intro 36129
+ 17 208
= 36131 34707
imp 36132 37
imp 38 36133
all 36134
= 2271 8628
imp 36136 119
ind 38
subst 35684 8628 1 12419 2084
subst 615 2271 1 36139 2524
intro 36140
mp 36137 36138 36141
= 35017 9
inj 25 8
law 36144
+ 127 6
= 36146 1
subst 36147 34707 9 34725 2084
= 1 36146
addS 17 1
law 36150
refl 36131
law 36152
subst 36149 36131 35017 36151 36153
subst 35020 36131 9 36148 36154
mp 36143 36145 36155
mp 36 2084 36156
intro 36157
intro 36158
gen 36159
mp 36135 36142 36160
gen 36161
gen 36162
mp 41 36130 36163
intro 36164
+ 127 18
= 36166 1
= 1711 1
+ 4076 1
= 1840 10355
spec 10340 17 10341
spec 36170 1 36171
= 1711 13
refl 19
law 36174
subst 36173 18 4076 10295 36175
subst 36168 36169 31 36172 36176
= 1 1711
+ 856 1
= 36179 10354
spec 10327 5 10328
spec 36180 1 36181
subst 36178 19 20 36182 36175
subst 36167 19 31 36177 36183
gen 36184
gen 36185
gen 36186
mp 35 36165 36187
intro 36188
+ 17 13
+ 150 17
= 1 36191
spec 10327 1 10328
spec 10339 5 36193
refl 26
law 36195
subst 36192 26 36190 36194 36196
= 36166 128
refl 20
law 36199
subst 36198 8 13 4280 36200
subst 36167 36190 26 36197 36201
subst 36168 20 26 36202 36182
gen 36203
gen 36204
gen 36205
mp 30 36189 36206
intro 36207
+ 18 208
+ 17 34707
= 36209 36210
imp 21 36211
all 36212
+ 8 0
+ 5 8628
= 36214 36215
ind 21
+ 18 0
= 36218 1
= 18 25
= 1 2271
refl 8628
law 36222
subst 36221 8628 1 12419 36223
subst 36220 1 8628 36224 11512
add0 8
law 36226
subst 36219 8 36215 36225 36227
mp 36216 36217 36228
+ 856 6
= 36230 1
s 19
s 1711
= 36233 1
s 20
s 36166
= 36236 1
+ 17 9
+ 127 34720
= 36239 128
refl 36238
law 36241
subst 36240 9 34707 34728 36242
= 1 36239
addS 17 8
law 36245
subst 36244 36238 36235 36246 36242
subst 36237 36238 36210 36243 36247
= 36233 208
refl 36232
law 36250
subst 36249 19 20 2084 36251
subst 36234 36235 36210 36248 36252
addS 18 1
law 36254
subst 36231 36232 36210 36253 36255
intro 36256
gen 36257
mp 36213 36229 36258
gen 36259
gen 36260
mp 24 36208 36261
intro 36262
+ 208 5
= 34707 36264
imp 14 36265
all 36266
= 8628 2
ind 14
subst 35682 1 2 2545 12419
mp 36268 36269 36270
s 13
+ 6 17
= 1 36273
spec 11 1 2084
spec 10 5 36275
refl 36264
law 36277
subst 36274 36264 36272 36276 36278
= 34720 208
refl 9
law 36281
subst 36280 8 13 2084 36282
subst 34721 36272 36264 36279 36283
subst 34961 9 36264 36284 34725
intro 36285
gen 36286
mp 36267 36271 36287
gen 36288
mp 16 36263 36289
intro 36290
+ 6 208
s 34707
= 36292 36293
imp 10 36294
all 36295
+ 208 0
= 36297 26469
ind 10
+ 6 0
= 36300 1
subst 34902 1 8628 36224 34924
add0 208
law 36303
subst 36301 208 26469 36302 36304
mp 36298 36299 36305
+ 183 6
= 36307 1
s 7
s 34962
= 36310 1
s 9
s 34720
= 36313 208
refl 36312
law 36315
subst 36314 9 34707 34728 36316
= 36310 208
refl 36309
law 36319
subst 36318 7 9 2084 36320
subst 36311 36312 36293 36317 36321
addS 6 1
law 36323
subst 36308 36309 36293 36322 36324
intro 36325
gen 36326
mp 36296 36306 36327
gen 36328
mp 12 36291 36329
intro 36330
+ 0 208
= 36332 208
imp 3 36333
all 36334
= 2631 0
ind 3
mp 36336 36337 2633
+ 0 6
= 36339 1
s 2
s 2540
= 36342 208
refl 36341
law 36344
subst 36343 2 1 2084 36345
addS 0 1
law 36347
subst 36340 36341 208 36346 36348
intro 36349
gen 36350
mp 36335 36338 36351
mp 4 36331 36352"
run_cmd FLT3Case2PA.PeanisMeta.Checked.install ``target ``certificate `FLT3Case2Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ FLT3Case2PA.Peanis.Derives .pa [] target :=
  (FLT3Case2PA.Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : FLT3Case2PA.Peanis.Env) : FLT3Case2PA.Peanis.Holds ρ target :=
  FLT3Case2PA.Peanis.accept_sound verified ρ
theorem paConsistent : ¬ FLT3Case2PA.Peanis.Derives .pa [] .bot := FLT3Case2PA.Peanis.consistent .pa
theorem exportedNegative :
    (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n4 + n5)) → False)) → False) → (n6 = (Nat.succ 0)))))) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7)) → False)) → False) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9)) → False)) → False) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n6 + n7)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 + n9)) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → ((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3)) → False)) → False))))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n4 + n5)) → False)) → False) → (n6 = (Nat.succ 0)))))) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7)) → False)) → False) → False) → ((((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9)) → False)) → False) → False) → (((∀ n12 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11)) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((n12 * n13) = (n6 + n7)) → False)) → False) → (((∀ n13 : Nat, (((n12 * n13) = (n8 + n9)) → False)) → False) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → False)))))))))))))) → ((((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, (((∀ n3 : Nat, (((n2 * n3) = n0) → False)) → False) → (((∀ n3 : Nat, (((n2 * n3) = n1) → False)) → False) → (n2 = (Nat.succ 0))))) → ((∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, ((((n0 * n2) + (n1 * n3)) = (((n0 * n4) + (n1 * n5)) + (Nat.succ 0))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))) → (((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1)) → False)) → False) → False) → ((((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3)) → False)) → False) → False) → (((∀ n6 : Nat, ((((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((n6 * n7) = (n0 + n1)) → False)) → False) → (((∀ n7 : Nat, (((n6 * n7) = (n2 + n3)) → False)) → False) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((n0 * n0) * n0) + ((n1 * n1) * n1)) = ((n2 * n2) * n2)) → False)))))))) → False)) → False) → False)) → False) → False)) → False) :=
  FLT3Case2PA.Peanis.export_negative verified FLT3Case2PA.Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → ((∃ n7 : Nat, ((n6 * n7) = (n4 + n5))) → (n6 = (Nat.succ 0)))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7))) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9))) → False) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n6 + n7))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 + n9))) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → (∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3))))))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n0 + n1) = 0) → False) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → ((∃ n7 : Nat, ((n6 * n7) = (n4 + n5))) → (n6 = (Nat.succ 0)))))) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → ((∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((n6 * n7) = 0) → (((n8 * n9) = 0) → (((n10 * n11) = 0) → ((((n10 + n11) = 0) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n6 + n7))) → False) → (((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n8 + n9))) → False) → ((∃ n12 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n12) = (n10 + n11))) → ((∀ n12 : Nat, ((∃ n13 : Nat, ((n12 * n13) = (n6 + n7))) → ((∃ n13 : Nat, ((n12 * n13) = (n8 + n9))) → (n12 = (Nat.succ 0))))) → ((((((((n6 * n6) + (n7 * n7)) * n6) + (((n7 * n6) + (n6 * n7)) * n7)) + ((((n8 * n8) + (n9 * n9)) * n8) + (((n9 * n8) + (n8 * n9)) * n9))) + ((((n11 * n10) + (n10 * n11)) * n10) + (((n10 * n10) + (n11 * n11)) * n11))) = ((((((n7 * n6) + (n6 * n7)) * n6) + (((n6 * n6) + (n7 * n7)) * n7)) + ((((n9 * n8) + (n8 * n9)) * n8) + (((n8 * n8) + (n9 * n9)) * n9))) + ((((n10 * n10) + (n11 * n11)) * n10) + (((n11 * n10) + (n10 * n11)) * n11)))) → False))))))))))))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5)))) → False)))))))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, ((∀ n2 : Nat, ((∃ n3 : Nat, ((n2 * n3) = n0)) → ((∃ n3 : Nat, ((n2 * n3) = n1)) → (n2 = (Nat.succ 0))))) → (∃ n2 : Nat, (∃ n3 : Nat, (∃ n4 : Nat, (∃ n5 : Nat, (((n0 * n2) + (n1 * n3)) = (((n0 * n4) + (n1 * n5)) + (Nat.succ 0)))))))))) ∧ ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((n0 * n1) = 0) → (((n2 * n3) = 0) → (((n4 * n5) = 0) → ((((n4 + n5) = 0) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n0 + n1))) → False) → (((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n2 + n3))) → False) → ((∃ n6 : Nat, (((Nat.succ (Nat.succ (Nat.succ 0))) * n6) = (n4 + n5))) → ((∀ n6 : Nat, ((∃ n7 : Nat, ((n6 * n7) = (n0 + n1))) → ((∃ n7 : Nat, ((n6 * n7) = (n2 + n3))) → (n6 = (Nat.succ 0))))) → ((((((((n0 * n0) + (n1 * n1)) * n0) + (((n1 * n0) + (n0 * n1)) * n1)) + ((((n2 * n2) + (n3 * n3)) * n2) + (((n3 * n2) + (n2 * n3)) * n3))) + ((((n5 * n4) + (n4 * n5)) * n4) + (((n4 * n4) + (n5 * n5)) * n5))) = ((((((n1 * n0) + (n0 * n1)) * n0) + (((n0 * n0) + (n1 * n1)) * n1)) + ((((n3 * n2) + (n2 * n3)) * n2) + (((n2 * n2) + (n3 * n3)) * n3))) + ((((n4 * n4) + (n5 * n5)) * n4) + (((n5 * n4) + (n4 * n5)) * n5)))) → False))))))))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((n0 = 0) → False) → (((n1 = 0) → False) → (((n2 = 0) → False) → (((((n0 * n0) * n0) + ((n1 * n1) * n1)) = ((n2 * n2) * n2)) → False))))))))))) :=
  FLT3Case2PA.Peanis.export_correct verified FLT3Case2PA.Peanis.emptyEnv em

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
end FLT3Case2Replay
