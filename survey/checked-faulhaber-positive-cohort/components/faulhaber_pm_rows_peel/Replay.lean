-- Self-contained certificate-specific stock PA proof. Use Lean 4.33.1.
-- Receipt schema peanis/checked-pa/v1: exact Replay.verified and all legacy semantic outputs.
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import Std.Data.HashMap

/- Two independent de Bruijn indices. Index 0 names the nearest binder
   of the same sort. Free indices stand for parameters in subderivations. -/
namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis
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

end Peanis



namespace Peanis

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

end Peanis



namespace Peanis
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

end Peanis



/- A table of shared subexpressions for replaying large certificates.
   Each line contains a constructor and indices into earlier lines, or
   a decimal natural prefixed with n. This elaborator only builds syntax.
   The kernel checks the declaration and computes accept independently. -/
namespace Peanis.Export
open Lean

private def constructorName : String → Option Name
  | "v" => some ``Peanis.Term.var
  | "z" => some ``Peanis.Term.zero
  | "s" => some ``Peanis.Term.succ
  | "+" => some ``Peanis.Term.add
  | "*" => some ``Peanis.Term.mul
  | "bot" => some ``Peanis.Form.bot
  | "=" => some ``Peanis.Form.eq
  | "in" => some ``Peanis.Form.mem
  | "imp" => some ``Peanis.Form.imp
  | "all" => some ``Peanis.Form.allN
  | "allS" => some ``Peanis.Form.allS
  | "refl" => some ``Peanis.Law.refl
  | "inj" => some ``Peanis.Law.injective
  | "nz" => some ``Peanis.Law.nonzero
  | "add0" => some ``Peanis.Law.addZero
  | "addS" => some ``Peanis.Law.addSucc
  | "mul0" => some ``Peanis.Law.mulZero
  | "mulS" => some ``Peanis.Law.mulSucc
  | "?" => some ``Peanis.Proof.hole
  | "hyp" => some ``Peanis.Proof.hyp
  | "law" => some ``Peanis.Proof.law
  | "intro" => some ``Peanis.Proof.intro
  | "mp" => some ``Peanis.Proof.app
  | "dne" => some ``Peanis.Proof.dne
  | "gen" => some ``Peanis.Proof.genN
  | "genS" => some ``Peanis.Proof.genS
  | "spec" => some ``Peanis.Proof.specN
  | "specS" => some ``Peanis.Proof.specS
  | "subst" => some ``Peanis.Proof.subst
  | "ind" => some ``Peanis.Proof.ind
  | "comp" => some ``Peanis.Proof.comp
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

elab "peanis_table% " table:str : term => readTable constructorName table.getString

end Peanis.Export



namespace PeanisMeta.Direct
open Peanis Lean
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
  | term (t : Peanis.Term)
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

def termM : Peanis.Term → M Expr
  | .var n => do aM ``Peanis.Term.var #[← natM n]
  | .zero => cM ``Peanis.Term.zero
  | .succ x => do aM ``Peanis.Term.succ #[← termM x]
  | .add x y => do aM ``Peanis.Term.add #[← termM x,← termM y]
  | .mul x y => do aM ``Peanis.Term.mul #[← termM x,← termM y]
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

end PeanisMeta.Direct

open Peanis Lean
namespace PeanisMeta.Checked
open PeanisMeta.Direct
set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem both {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  cases ha
  cases hb
  rfl

theorem hypOk (g : List Form) (p : Form) (h : p ∈ g) : check .pa g p .hyp = true := by
  unfold check
  exact @decide_eq_true _ (Peanis.decHyp p g) h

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

theorem specOk (g : List Form) (q : Form) (t : Peanis.Term) (d : Proof)
    (hq : Theory.pa.permits q = true) (h : check .pa g (.allN q) d = true) :
    check .pa g (q.atN t) (.specN q t d) = true := both (both hq (decide_eq_true rfl)) h

theorem substOk (g : List Form) (q : Form) (x y : Peanis.Term) (e d : Proof)
    (hq : Theory.pa.permits q = true) (he : check .pa g (.eq x y) e = true)
    (hd : check .pa g (q.atN x) d = true) :
    check .pa g (q.atN y) (.subst q x y e d) = true := both (both (both hq (decide_eq_true rfl)) he) hd

theorem indOk (g : List Form) (p : Form)
    (hp : Theory.pa.permits p = true) (ha : p.arith = true) :
    check .pa g p.inductionAx (.ind p) = true := both (both hp ha) (decide_eq_true rfl)

theorem acceptOk (p : Form) (d : Proof)
    (hs : p.scoped 0 0 = true) (hp : Theory.pa.permits p = true) (h : check .pa [] p d = true) :
    accept .pa p d = true := both (both hs hp) h

end PeanisMeta.Checked

namespace PeanisMeta.Checked
open Peanis Lean Direct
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
end PeanisMeta.Checked



namespace Replay
set_option Elab.async false
set_option maxRecDepth 16384
set_option maxHeartbeats 32000000
def target : Peanis.Form :=
  peanis_table% "z
s 0
v n0
+ 1 2
v n1
* 1 4
s 5
= 3 6
bot
imp 7 8
all 9
imp 10 8
v n2
* 2 6
+ 13 0
= 12 14
imp 15 8
all 16
imp 17 8
imp 18 8
imp 11 19
imp 20 8
v n3
s 22
+ 23 2
v n4
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n5
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
* 23 25
s 53
= 52 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 45 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n10
s 68
* 69 4
s 70
= 24 71
imp 72 8
all 73
imp 74 8
* 2 71
+ 76 22
= 12 77
imp 78 8
all 79
imp 80 8
imp 81 8
imp 75 82
imp 83 8
v n11
= 44 85
imp 86 8
all 87
imp 88 8
v n8
+ 90 22
s 91
+ 92 2
v n15
= 93 94
imp 95 8
all 96
imp 97 8
v n13
+ 99 2
v n20
= 100 101
imp 102 8
all 103
imp 104 8
v n12
+ 106 25
v n19
= 107 108
imp 105 109
+ 101 2
= 111 99
imp 112 8
all 113
imp 114 8
= 25 0
imp 115 116
imp 117 8
imp 110 118
imp 119 8
s 101
+ 121 2
= 122 99
imp 123 8
all 124
imp 125 8
= 22 0
imp 126 127
v n16
+ 129 22
v n23
= 130 131
s 1
+ 133 2
= 134 6
imp 135 8
all 136
imp 137 8
+ 13 1
= 12 139
imp 140 8
all 141
imp 142 8
imp 143 8
imp 138 144
imp 145 8
v n28
= 52 147
imp 148 8
all 149
imp 150 8
* 51 22
s 152
= 44 153
imp 154 8
all 155
imp 156 8
* 2 153
+ 158 4
= 25 159
imp 160 8
all 161
imp 162 8
imp 163 8
imp 157 164
imp 165 8
* 51 4
s 167
+ 168 2
s 51
* 170 22
s 171
= 169 172
imp 173 8
all 174
imp 175 8
* 2 172
+ 177 167
= 25 178
imp 179 8
all 180
imp 181 8
imp 182 8
imp 176 183
imp 184 8
imp 166 185
imp 151 186
all 187
all 188
+ 46 2
v n26
s 191
* 192 4
s 193
= 190 194
imp 195 8
all 196
imp 197 8
* 2 194
+ 199 45
= 12 200
imp 201 8
all 202
imp 203 8
imp 204 8
imp 198 205
imp 206 8
imp 207 8
imp 189 208
imp 209 8
imp 210 8
imp 146 211
imp 212 8
imp 213 8
all 214
imp 215 8
imp 216 8
all 217
imp 218 8
v n21
= 52 220
imp 221 8
all 222
imp 223 8
imp 224 186
all 225
all 226
+ 26 2
s 108
* 229 4
s 230
= 228 231
imp 232 8
all 233
imp 234 8
* 2 231
+ 236 25
= 12 237
imp 238 8
all 239
imp 240 8
imp 241 8
imp 235 242
imp 243 8
imp 244 8
imp 227 245
imp 246 8
imp 247 8
imp 146 248
imp 249 8
imp 250 8
all 251
imp 252 8
imp 253 8
all 254
imp 255 8
= 52 90
imp 257 8
all 258
imp 259 8
imp 260 186
all 261
all 262
v n6
s 264
* 265 4
s 266
= 24 267
imp 268 8
all 269
imp 270 8
* 2 267
+ 272 22
= 12 273
imp 274 8
all 275
imp 276 8
imp 277 8
imp 271 278
imp 279 8
imp 280 8
imp 263 281
imp 282 8
imp 283 8
imp 146 284
imp 285 8
imp 286 8
all 287
imp 288 8
imp 289 8
all 290
imp 291 8
* 4 2
v n7
* 293 294
= 295 12
imp 296 8
imp 292 297
imp 298 8
imp 299 8
imp 256 300
imp 301 8
imp 302 8
imp 219 303
imp 304 8
imp 305 8
imp 132 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 311 8
all 312
imp 313 8
imp 314 8
all 315
imp 316 8
imp 317 8
all 318
imp 319 8
imp 105 320
imp 321 8
imp 128 322
imp 323 8
= 190 90
imp 325 8
all 326
imp 327 8
= 12 0
imp 328 329
+ 90 2
= 331 45
imp 332 8
all 333
imp 334 8
+ 85 22
= 336 90
= 52 99
imp 338 8
all 339
imp 340 8
imp 341 186
all 342
all 343
s 85
* 345 4
s 346
= 190 347
imp 348 8
all 349
imp 350 8
* 2 347
+ 352 45
= 12 353
imp 354 8
all 355
imp 356 8
imp 357 8
imp 351 358
imp 359 8
imp 360 8
imp 344 361
imp 362 8
imp 363 8
imp 146 364
imp 365 8
imp 366 8
all 367
imp 368 8
imp 369 8
all 370
imp 371 8
= 52 129
imp 373 8
all 374
imp 375 8
imp 376 186
all 377
all 378
v n14
s 380
* 381 4
s 382
= 228 383
imp 384 8
all 385
imp 386 8
* 2 383
+ 388 25
= 12 389
imp 390 8
all 391
imp 392 8
imp 393 8
imp 387 394
imp 395 8
imp 396 8
imp 379 397
imp 398 8
imp 399 8
imp 146 400
imp 401 8
imp 402 8
all 403
imp 404 8
imp 405 8
all 406
imp 407 8
* 293 264
= 409 12
imp 410 8
imp 292 411
imp 412 8
imp 413 8
imp 408 414
imp 415 8
imp 416 8
imp 372 417
imp 418 8
imp 419 8
imp 337 420
imp 421 8
imp 422 8
all 423
imp 424 8
imp 425 8
all 426
imp 427 8
imp 428 8
all 429
imp 430 8
imp 431 8
all 432
imp 433 8
imp 335 434
imp 435 8
imp 330 436
imp 437 8
= 52 106
imp 439 8
all 440
imp 441 8
* 4 131
s 443
+ 444 2
= 445 172
imp 446 8
all 447
imp 448 8
+ 177 443
= 25 450
imp 451 8
all 452
imp 453 8
imp 454 8
imp 449 455
imp 456 8
imp 166 457
imp 442 458
all 459
all 460
= 228 71
imp 462 8
all 463
imp 464 8
+ 76 25
= 12 466
imp 467 8
all 468
imp 469 8
imp 470 8
imp 465 471
imp 472 8
imp 473 8
imp 461 474
imp 475 8
imp 476 8
imp 146 477
imp 478 8
imp 479 8
all 480
imp 481 8
imp 482 8
all 483
imp 484 8
s 99
* 486 220
s 487
= 44 488
imp 489 8
all 490
imp 491 8
v n22
* 2 488
+ 494 4
= 493 495
imp 496 8
all 497
imp 498 8
imp 499 8
imp 492 500
imp 501 8
* 22 12
* 503 4
* 504 2
= 45 505
imp 506 8
imp 502 507
imp 508 8
imp 509 8
imp 485 510
imp 511 8
imp 512 8
imp 438 513
imp 514 8
imp 515 8
imp 324 516
imp 517 8
imp 518 8
imp 120 519
imp 520 8
imp 521 8
all 522
imp 523 8
imp 524 8
all 525
imp 526 8
imp 527 8
all 528
imp 529 8
imp 530 8
all 531
imp 532 8
imp 533 8
all 534
imp 535 8
imp 98 536
imp 98 8
= 2 0
imp 538 539
imp 540 8
imp 537 541
imp 542 8
+ 12 4
s 544
+ 545 2
s 23
* 547 25
s 548
= 546 549
imp 550 8
all 551
imp 552 8
* 2 549
+ 554 544
= 45 555
imp 556 8
all 557
imp 558 8
imp 559 8
imp 553 560
imp 561 8
imp 562 8
imp 543 563
imp 564 8
imp 565 8
imp 67 566
imp 567 8
imp 568 8
all 569
imp 570 8
imp 571 8
all 572
imp 573 8
imp 89 574
all 575
imp 576 8
imp 84 577
imp 578 8
imp 579 8
imp 21 580
imp 581 8
imp 582 8
all 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 588 563
imp 589 8
imp 590 8
imp 67 591
imp 592 8
imp 593 8
all 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 50 599
all 600
imp 601 8
imp 42 602
imp 603 8
imp 604 8
imp 21 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 8
all 611
imp 612 8
= 228 267
imp 614 8
all 615
imp 616 8
+ 272 25
= 12 618
imp 619 8
all 620
imp 621 8
imp 622 8
imp 617 623
imp 624 8
= 44 294
imp 626 8
all 627
imp 628 8
s 106
* 630 4
s 631
= 24 632
imp 633 8
all 634
imp 635 8
* 2 632
+ 637 22
= 12 638
imp 639 8
all 640
imp 641 8
imp 642 8
imp 636 643
imp 644 8
= 44 99
imp 646 8
all 647
imp 648 8
v n17
= 93 650
imp 651 8
all 652
imp 653 8
= 100 493
imp 655 8
all 656
imp 657 8
= 107 220
imp 658 659
+ 493 2
= 661 99
imp 662 8
all 663
imp 664 8
imp 665 116
imp 666 8
imp 660 667
imp 668 8
s 493
+ 670 2
= 671 99
imp 672 8
all 673
imp 674 8
imp 675 127
v n25
= 130 677
v n30
= 52 679
imp 680 8
all 681
imp 682 8
imp 683 186
all 684
all 685
s 147
* 687 4
s 688
= 190 689
imp 690 8
all 691
imp 692 8
* 2 689
+ 694 45
= 12 695
imp 696 8
all 697
imp 698 8
imp 699 8
imp 693 700
imp 701 8
imp 702 8
imp 686 703
imp 704 8
imp 705 8
imp 146 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 8
all 712
imp 713 8
imp 714 303
imp 715 8
imp 716 8
imp 678 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 8
all 723
imp 724 8
imp 725 8
all 726
imp 727 8
imp 728 8
all 729
imp 730 8
imp 658 731
imp 732 8
imp 676 733
imp 734 8
* 4 677
s 736
+ 737 2
= 738 172
imp 739 8
all 740
imp 741 8
+ 177 736
= 25 743
imp 744 8
all 745
imp 746 8
imp 747 8
imp 742 748
imp 749 8
imp 166 750
imp 442 751
all 752
all 753
imp 754 474
imp 755 8
imp 756 8
imp 146 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 8
all 763
imp 764 8
* 486 131
s 766
= 44 767
imp 768 8
all 769
imp 770 8
v n24
* 2 767
+ 773 4
= 772 774
imp 775 8
all 776
imp 777 8
imp 778 8
imp 771 779
imp 780 8
imp 781 507
imp 782 8
imp 783 8
imp 765 784
imp 785 8
imp 786 8
imp 438 787
imp 788 8
imp 789 8
imp 735 790
imp 791 8
imp 792 8
imp 669 793
imp 794 8
imp 795 8
all 796
imp 797 8
imp 798 8
all 799
imp 800 8
imp 801 8
all 802
imp 803 8
imp 804 8
all 805
imp 806 8
imp 807 8
all 808
imp 809 8
imp 654 810
imp 654 8
imp 812 539
imp 813 8
imp 811 814
imp 815 8
imp 816 563
imp 817 8
imp 818 8
imp 67 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 824 8
all 825
imp 826 8
imp 649 827
all 828
imp 829 8
imp 645 830
imp 831 8
imp 832 8
imp 21 833
imp 834 8
imp 835 8
all 836
imp 837 8
imp 838 8
all 839
imp 840 8
imp 841 563
imp 842 8
imp 843 8
imp 67 844
imp 845 8
imp 846 8
all 847
imp 848 8
imp 849 8
all 850
imp 851 8
imp 629 852
all 853
imp 854 8
imp 625 855
imp 856 8
imp 857 8
imp 21 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
s 294
* 867 4
s 868
= 24 869
imp 870 8
all 871
imp 872 8
* 2 869
+ 874 22
= 12 875
imp 876 8
all 877
imp 878 8
imp 879 8
imp 873 880
imp 881 8
= 44 90
imp 883 8
all 884
imp 885 8
v n9
+ 887 22
s 888
+ 889 2
= 890 106
imp 891 8
all 892
imp 893 8
+ 380 2
= 895 650
imp 896 8
all 897
imp 898 8
+ 99 25
= 900 129
imp 899 901
+ 650 2
= 903 380
imp 904 8
all 905
imp 906 8
imp 907 116
imp 908 8
imp 902 909
imp 910 8
s 650
+ 912 2
= 913 380
imp 914 8
all 915
imp 916 8
imp 917 127
+ 650 22
= 919 101
= 52 677
imp 921 8
all 922
imp 923 8
imp 924 186
all 925
all 926
s 131
* 928 4
s 929
= 190 930
imp 931 8
all 932
imp 933 8
* 2 930
+ 935 45
= 12 936
imp 937 8
all 938
imp 939 8
imp 940 8
imp 934 941
imp 942 8
imp 943 8
imp 927 944
imp 945 8
imp 946 8
imp 146 947
imp 948 8
imp 949 8
all 950
imp 951 8
imp 952 8
all 953
imp 954 8
= 52 493
imp 956 8
all 957
imp 958 8
imp 959 186
all 960
all 961
* 121 4
s 963
= 228 964
imp 965 8
all 966
imp 967 8
* 2 964
+ 969 25
= 12 970
imp 971 8
all 972
imp 973 8
imp 974 8
imp 968 975
imp 976 8
imp 977 8
imp 962 978
imp 979 8
imp 980 8
imp 146 981
imp 982 8
imp 983 8
all 984
imp 985 8
imp 986 8
all 987
imp 988 8
imp 989 300
imp 990 8
imp 991 8
imp 955 992
imp 993 8
imp 994 8
imp 920 995
imp 996 8
imp 997 8
all 998
imp 999 8
imp 1000 8
all 1001
imp 1002 8
imp 1003 8
all 1004
imp 1005 8
imp 1006 8
all 1007
imp 1008 8
imp 899 1009
imp 1010 8
imp 918 1011
imp 1012 8
* 4 101
s 1014
+ 1015 2
= 1016 172
imp 1017 8
all 1018
imp 1019 8
+ 177 1014
= 25 1021
imp 1022 8
all 1023
imp 1024 8
imp 1025 8
imp 1020 1026
imp 1027 8
imp 166 1028
imp 442 1029
all 1030
all 1031
imp 1032 474
imp 1033 8
imp 1034 8
imp 146 1035
imp 1036 8
imp 1037 8
all 1038
imp 1039 8
imp 1040 8
all 1041
imp 1042 8
v n18
* 381 1044
s 1045
= 44 1046
imp 1047 8
all 1048
imp 1049 8
* 2 1046
+ 1051 4
= 108 1052
imp 1053 8
all 1054
imp 1055 8
imp 1056 8
imp 1050 1057
imp 1058 8
imp 1059 507
imp 1060 8
imp 1061 8
imp 1043 1062
imp 1063 8
imp 1064 8
imp 438 1065
imp 1066 8
imp 1067 8
imp 1013 1068
imp 1069 8
imp 1070 8
imp 911 1071
imp 1072 8
imp 1073 8
all 1074
imp 1075 8
imp 1076 8
all 1077
imp 1078 8
imp 1079 8
all 1080
imp 1081 8
imp 1082 8
all 1083
imp 1084 8
imp 1085 8
all 1086
imp 1087 8
imp 894 1088
imp 894 8
imp 1090 539
imp 1091 8
imp 1089 1092
imp 1093 8
imp 1094 563
imp 1095 8
imp 1096 8
imp 67 1097
imp 1098 8
imp 1099 8
all 1100
imp 1101 8
imp 1102 8
all 1103
imp 1104 8
imp 886 1105
all 1106
imp 1107 8
imp 882 1108
imp 1109 8
imp 1110 8
imp 21 1111
imp 1112 8
imp 1113 8
all 1114
imp 1115 8
imp 1116 8
all 1117
imp 1118 8
+ 4 2
= 12 1120
imp 1121 8
imp 1119 1122
imp 1123 8
imp 1124 8
imp 866 1125
imp 1126 8
imp 1127 8
all 1128
imp 1129 8
imp 1130 8
all 1131
imp 1132 8
imp 613 1133
all 1134
all 1135
all 1136
all 1137
all 1138
all 1139
all 1140"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "z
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
= 8 5
bot
imp 88 89
all 90
imp 91 89
all 92
= 2 5
imp 94 89
all 95
imp 96 89
all 97
= 8 6
imp 99 89
all 100
imp 101 89
all 102
= 5 1
= 25 5
imp 105 89
all 106
imp 107 89
imp 104 108
all 109
all 110
v n3
+ 112 1
= 113 17
imp 114 89
all 115
imp 116 89
= 113 5
imp 118 89
all 119
imp 120 89
imp 108 121
imp 117 122
all 123
all 124
all 125
v n4
+ 127 1
= 128 112
imp 129 89
all 130
imp 131 89
+ 127 17
+ 133 1
+ 112 5
= 134 135
imp 136 89
all 137
imp 138 89
imp 108 139
imp 132 140
all 141
all 142
all 143
all 144
* 127 17
+ 146 1
* 112 5
= 147 148
imp 149 89
all 150
imp 151 89
imp 108 152
imp 132 153
all 154
all 155
all 156
all 157
s 17
+ 159 1
= 160 6
imp 161 89
all 162
imp 163 89
imp 108 164
all 165
all 166
= 7 5
imp 168 89
all 169
imp 170 89
imp 171 89
all 172
= 1 0
imp 174 89
s 1
= 5 176
imp 177 89
all 178
imp 179 89
imp 175 180
all 181
imp 108 89
= 8 17
imp 184 89
all 185
imp 186 89
imp 183 187
all 188
all 189
imp 104 89
= 160 5
imp 192 89
all 193
imp 194 89
imp 191 195
imp 108 196
all 197
all 198
imp 187 104
imp 108 200
all 201
all 202
= 7 17
imp 204 89
all 205
imp 206 89
imp 183 207
all 208
all 209
s 127
+ 211 1
v n5
s 213
= 212 214
imp 215 89
all 216
imp 217 89
* 211 5
+ 219 112
= 220 213
* 211 1
+ 222 17
= 223 213
imp 224 187
imp 221 225
imp 218 226
all 227
all 228
all 229
all 230
all 231
all 232
s 112
= 160 234
imp 235 89
all 236
imp 237 89
* 234 1
+ 239 17
= 240 127
imp 241 89
all 242
imp 243 89
imp 244 89
imp 238 245
imp 246 89
= 7 234
imp 248 89
all 249
imp 250 89
+ 239 5
= 252 127
imp 253 89
all 254
imp 255 89
imp 256 89
imp 251 257
imp 258 89
imp 259 104
imp 247 260
all 261
all 262
all 263
all 264
* 159 112
s 266
= 7 267
imp 268 89
all 269
imp 270 89
* 1 267
+ 272 5
= 127 273
imp 274 89
all 275
imp 276 89
imp 277 89
imp 271 278
imp 279 89
* 267 1
+ 281 5
= 282 127
imp 283 89
all 284
imp 285 89
imp 286 89
imp 271 287
imp 288 89
imp 280 289
all 290
all 291
all 292
all 293
* 234 127
s 295
= 160 296
imp 297 89
all 298
imp 299 89
* 1 296
+ 301 17
= 213 302
imp 303 89
all 304
imp 305 89
imp 306 89
imp 300 307
imp 308 89
= 7 296
imp 310 89
all 311
imp 312 89
+ 301 5
= 213 314
imp 315 89
all 316
imp 317 89
imp 318 89
imp 313 319
imp 320 89
imp 321 104
imp 309 322
all 323
all 324
all 325
all 326
all 327
+ 51 1
* 51 5
s 330
= 329 331
imp 332 89
all 333
imp 334 89
* 1 331
+ 336 0
= 17 337
imp 338 89
all 339
imp 340 89
imp 341 89
imp 335 342
imp 343 89
+ 234 1
s 211
* 346 5
s 347
= 345 348
imp 349 89
all 350
imp 351 89
* 1 348
+ 353 112
= 17 354
imp 355 89
all 356
imp 357 89
imp 358 89
imp 352 359
imp 360 89
= 7 214
imp 362 89
all 363
imp 364 89
v n10
s 366
* 367 5
s 368
= 345 369
imp 370 89
all 371
imp 372 89
* 1 369
+ 374 112
= 17 375
imp 376 89
all 377
imp 378 89
imp 379 89
imp 373 380
imp 381 89
v n11
= 7 383
imp 384 89
all 385
imp 386 89
v n8
+ 388 112
s 389
+ 390 1
v n15
= 391 392
imp 393 89
all 394
imp 395 89
v n13
+ 397 1
v n20
= 398 399
imp 400 89
all 401
imp 402 89
v n12
+ 404 127
v n19
= 405 406
imp 403 407
+ 399 1
= 409 397
imp 410 89
all 411
imp 412 89
= 127 0
imp 413 414
imp 415 89
imp 408 416
imp 417 89
s 399
+ 419 1
= 420 397
imp 421 89
all 422
imp 423 89
= 112 0
imp 424 425
v n16
+ 427 112
v n23
= 428 429
s 51
+ 431 1
= 432 331
imp 433 89
all 434
imp 435 89
+ 336 51
= 17 437
imp 438 89
all 439
imp 440 89
imp 441 89
imp 436 442
imp 443 89
v n28
= 160 445
imp 446 89
all 447
imp 448 89
* 159 5
s 450
+ 451 1
s 159
* 453 112
s 454
= 452 455
imp 456 89
all 457
imp 458 89
* 1 455
+ 460 450
= 127 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
imp 280 468
imp 449 469
all 470
all 471
+ 214 1
v n26
s 474
* 475 5
s 476
= 473 477
imp 478 89
all 479
imp 480 89
* 1 477
+ 482 213
= 17 483
imp 484 89
all 485
imp 486 89
imp 487 89
imp 481 488
imp 489 89
imp 490 89
imp 472 491
imp 492 89
imp 493 89
imp 444 494
imp 495 89
imp 496 89
all 497
imp 498 89
imp 499 89
all 500
imp 501 89
v n21
= 160 503
imp 504 89
all 505
imp 506 89
imp 507 469
all 508
all 509
s 406
* 511 5
s 512
= 212 513
imp 514 89
all 515
imp 516 89
* 1 513
+ 518 127
= 17 519
imp 520 89
all 521
imp 522 89
imp 523 89
imp 517 524
imp 525 89
imp 526 89
imp 510 527
imp 528 89
imp 529 89
imp 444 530
imp 531 89
imp 532 89
all 533
imp 534 89
imp 535 89
all 536
imp 537 89
= 160 388
imp 539 89
all 540
imp 541 89
imp 542 469
all 543
all 544
v n6
s 546
* 547 5
s 548
= 345 549
imp 550 89
all 551
imp 552 89
* 1 549
+ 554 112
= 17 555
imp 556 89
all 557
imp 558 89
imp 559 89
imp 553 560
imp 561 89
imp 562 89
imp 545 563
imp 564 89
imp 565 89
imp 444 566
imp 567 89
imp 568 89
all 569
imp 570 89
imp 571 89
all 572
imp 573 89
v n7
* 59 575
= 576 17
imp 577 89
imp 574 578
imp 579 89
imp 580 89
imp 538 581
imp 582 89
imp 583 89
imp 502 584
imp 585 89
imp 586 89
imp 430 587
imp 588 89
imp 589 89
all 590
imp 591 89
imp 592 89
all 593
imp 594 89
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 403 601
imp 602 89
imp 426 603
imp 604 89
= 473 388
imp 606 89
all 607
imp 608 89
= 17 0
imp 609 610
+ 388 1
= 612 213
imp 613 89
all 614
imp 615 89
+ 383 112
= 617 388
= 160 397
imp 619 89
all 620
imp 621 89
imp 622 469
all 623
all 624
s 383
* 626 5
s 627
= 473 628
imp 629 89
all 630
imp 631 89
* 1 628
+ 633 213
= 17 634
imp 635 89
all 636
imp 637 89
imp 638 89
imp 632 639
imp 640 89
imp 641 89
imp 625 642
imp 643 89
imp 644 89
imp 444 645
imp 646 89
imp 647 89
all 648
imp 649 89
imp 650 89
all 651
imp 652 89
= 160 427
imp 654 89
all 655
imp 656 89
imp 657 469
all 658
all 659
v n14
s 661
* 662 5
s 663
= 212 664
imp 665 89
all 666
imp 667 89
* 1 664
+ 669 127
= 17 670
imp 671 89
all 672
imp 673 89
imp 674 89
imp 668 675
imp 676 89
imp 677 89
imp 660 678
imp 679 89
imp 680 89
imp 444 681
imp 682 89
imp 683 89
all 684
imp 685 89
imp 686 89
all 687
imp 688 89
* 59 546
= 690 17
imp 691 89
imp 574 692
imp 693 89
imp 694 89
imp 689 695
imp 696 89
imp 697 89
imp 653 698
imp 699 89
imp 700 89
imp 618 701
imp 702 89
imp 703 89
all 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
imp 712 89
all 713
imp 714 89
imp 616 715
imp 716 89
imp 611 717
imp 718 89
= 160 404
imp 720 89
all 721
imp 722 89
* 5 429
s 724
+ 725 1
= 726 455
imp 727 89
all 728
imp 729 89
+ 460 724
= 127 731
imp 732 89
all 733
imp 734 89
imp 735 89
imp 730 736
imp 737 89
imp 280 738
imp 723 739
all 740
all 741
= 212 369
imp 743 89
all 744
imp 745 89
+ 374 127
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 746 752
imp 753 89
imp 754 89
imp 742 755
imp 756 89
imp 757 89
imp 444 758
imp 759 89
imp 760 89
all 761
imp 762 89
imp 763 89
all 764
imp 765 89
s 397
* 767 503
s 768
= 7 769
imp 770 89
all 771
imp 772 89
v n22
* 1 769
+ 775 5
= 774 776
imp 777 89
all 778
imp 779 89
imp 780 89
imp 773 781
imp 782 89
* 112 17
* 784 5
* 785 1
= 213 786
imp 787 89
imp 783 788
imp 789 89
imp 790 89
imp 766 791
imp 792 89
imp 793 89
imp 719 794
imp 795 89
imp 796 89
imp 605 797
imp 798 89
imp 799 89
imp 418 800
imp 801 89
imp 802 89
all 803
imp 804 89
imp 805 89
all 806
imp 807 89
imp 808 89
all 809
imp 810 89
imp 811 89
all 812
imp 813 89
imp 814 89
all 815
imp 816 89
imp 396 817
imp 396 89
imp 819 174
imp 820 89
imp 818 821
imp 822 89
s 18
+ 824 1
s 234
* 826 127
s 827
= 825 828
imp 829 89
all 830
imp 831 89
* 1 828
+ 833 18
= 213 834
imp 835 89
all 836
imp 837 89
imp 838 89
imp 832 839
imp 840 89
imp 841 89
imp 823 842
imp 843 89
imp 844 89
imp 309 845
imp 846 89
imp 847 89
all 848
imp 849 89
imp 850 89
all 851
imp 852 89
imp 387 853
all 854
imp 855 89
imp 382 856
imp 857 89
imp 858 89
imp 344 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 867 842
imp 868 89
imp 869 89
imp 309 870
imp 871 89
imp 872 89
all 873
imp 874 89
imp 875 89
all 876
imp 877 89
imp 365 878
all 879
imp 880 89
imp 361 881
imp 882 89
imp 883 89
imp 344 884
imp 885 89
imp 886 89
all 887
imp 888 89
imp 889 89
all 890
hyp
s 575
* 893 5
s 894
= 212 895
imp 896 89
all 897
imp 898 89
* 1 895
+ 900 127
= 17 901
imp 902 89
all 903
imp 904 89
imp 905 89
imp 899 906
imp 907 89
= 7 388
imp 909 89
all 910
imp 911 89
* 767 5
s 913
= 345 914
imp 915 89
all 916
imp 917 89
* 1 914
+ 919 112
= 17 920
imp 921 89
all 922
imp 923 89
imp 924 89
imp 918 925
imp 926 89
= 7 661
imp 928 89
all 929
imp 930 89
v n18
= 391 932
imp 933 89
all 934
imp 935 89
= 398 429
imp 937 89
all 938
imp 939 89
= 405 774
imp 940 941
+ 429 1
= 943 397
imp 944 89
all 945
imp 946 89
imp 947 414
imp 948 89
imp 942 949
imp 950 89
s 429
+ 952 1
= 953 397
imp 954 89
all 955
imp 956 89
imp 957 425
= 428 474
v n31
= 160 960
imp 961 89
all 962
imp 963 89
imp 964 469
all 965
all 966
v n29
s 968
* 969 5
s 970
= 473 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 213
= 17 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 984 89
imp 967 985
imp 986 89
imp 987 89
imp 444 988
imp 989 89
imp 990 89
all 991
imp 992 89
imp 993 89
all 994
imp 995 89
imp 996 584
imp 997 89
imp 998 89
imp 959 999
imp 1000 89
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
all 1005
imp 1006 89
imp 1007 89
all 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 940 1013
imp 1014 89
imp 958 1015
imp 1016 89
* 5 474
s 1018
+ 1019 1
= 1020 455
imp 1021 89
all 1022
imp 1023 89
+ 460 1018
= 127 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1024 1030
imp 1031 89
imp 280 1032
imp 723 1033
all 1034
all 1035
imp 1036 755
imp 1037 89
imp 1038 89
imp 444 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 89
all 1045
imp 1046 89
v n24
* 767 1048
s 1049
= 7 1050
imp 1051 89
all 1052
imp 1053 89
v n25
* 1 1050
+ 1056 5
= 1055 1057
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
imp 1054 1062
imp 1063 89
imp 1064 788
imp 1065 89
imp 1066 89
imp 1047 1067
imp 1068 89
imp 1069 89
imp 719 1070
imp 1071 89
imp 1072 89
imp 1017 1073
imp 1074 89
imp 1075 89
imp 951 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
imp 1090 89
all 1091
imp 1092 89
imp 936 1093
imp 936 89
imp 1095 174
imp 1096 89
imp 1094 1097
imp 1098 89
imp 1099 842
imp 1100 89
imp 1101 89
imp 309 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 931 1110
all 1111
imp 1112 89
imp 927 1113
imp 1114 89
imp 1115 89
imp 344 1116
imp 1117 89
imp 1118 89
all 1119
imp 1120 89
imp 1121 89
all 1122
imp 1123 89
imp 1124 842
imp 1125 89
imp 1126 89
imp 309 1127
imp 1128 89
imp 1129 89
all 1130
imp 1131 89
imp 1132 89
all 1133
imp 1134 89
imp 912 1135
all 1136
imp 1137 89
imp 908 1138
imp 1139 89
imp 1140 89
imp 344 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
imp 1146 89
all 1147
imp 1148 89
s 388
* 1150 5
s 1151
= 345 1152
imp 1153 89
all 1154
imp 1155 89
* 1 1152
+ 1157 112
= 17 1158
imp 1159 89
all 1160
imp 1161 89
imp 1162 89
imp 1156 1163
imp 1164 89
v n9
= 7 1166
imp 1167 89
all 1168
imp 1169 89
+ 366 112
s 1171
+ 1172 1
= 1173 397
imp 1174 89
all 1175
imp 1176 89
+ 392 1
= 1178 932
imp 1179 89
all 1180
imp 1181 89
+ 661 127
v n17
= 1183 1184
imp 1182 1185
+ 932 1
= 1187 392
imp 1188 89
all 1189
imp 1190 89
imp 1191 414
imp 1192 89
imp 1186 1193
imp 1194 89
s 932
+ 1196 1
= 1197 392
imp 1198 89
all 1199
imp 1200 89
imp 1201 425
+ 932 112
= 1203 503
= 160 474
imp 1205 89
all 1206
imp 1207 89
imp 1208 469
all 1209
all 1210
s 1048
* 1212 5
s 1213
= 473 1214
imp 1215 89
all 1216
imp 1217 89
* 1 1214
+ 1219 213
= 17 1220
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
imp 1218 1225
imp 1226 89
imp 1227 89
imp 1211 1228
imp 1229 89
imp 1230 89
imp 444 1231
imp 1232 89
imp 1233 89
all 1234
imp 1235 89
imp 1236 89
all 1237
imp 1238 89
= 160 429
imp 1240 89
all 1241
imp 1242 89
imp 1243 469
all 1244
all 1245
s 503
* 1247 5
s 1248
= 212 1249
imp 1250 89
all 1251
imp 1252 89
* 1 1249
+ 1254 127
= 17 1255
imp 1256 89
all 1257
imp 1258 89
imp 1259 89
imp 1253 1260
imp 1261 89
imp 1262 89
imp 1246 1263
imp 1264 89
imp 1265 89
imp 444 1266
imp 1267 89
imp 1268 89
all 1269
imp 1270 89
imp 1271 89
all 1272
imp 1273 89
imp 1274 581
imp 1275 89
imp 1276 89
imp 1239 1277
imp 1278 89
imp 1279 89
imp 1204 1280
imp 1281 89
imp 1282 89
all 1283
imp 1284 89
imp 1285 89
all 1286
imp 1287 89
imp 1288 89
all 1289
imp 1290 89
imp 1291 89
all 1292
imp 1293 89
imp 1182 1294
imp 1295 89
imp 1202 1296
imp 1297 89
* 5 503
s 1299
+ 1300 1
= 1301 455
imp 1302 89
all 1303
imp 1304 89
+ 460 1299
= 127 1306
imp 1307 89
all 1308
imp 1309 89
imp 1310 89
imp 1305 1311
imp 1312 89
imp 280 1313
imp 723 1314
all 1315
all 1316
imp 1317 755
imp 1318 89
imp 1319 89
imp 444 1320
imp 1321 89
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
all 1326
imp 1327 89
s 392
* 1329 406
s 1330
= 7 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 5
= 399 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 788
imp 1345 89
imp 1346 89
imp 1328 1347
imp 1348 89
imp 1349 89
imp 719 1350
imp 1351 89
imp 1352 89
imp 1298 1353
imp 1354 89
imp 1355 89
imp 1195 1356
imp 1357 89
imp 1358 89
all 1359
imp 1360 89
imp 1361 89
all 1362
imp 1363 89
imp 1364 89
all 1365
imp 1366 89
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
all 1371
imp 1372 89
imp 1177 1373
imp 1177 89
imp 1375 174
imp 1376 89
imp 1374 1377
imp 1378 89
imp 1379 842
imp 1380 89
imp 1381 89
imp 309 1382
imp 1383 89
imp 1384 89
all 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1170 1390
all 1391
imp 1392 89
imp 1165 1393
imp 1394 89
imp 1395 89
imp 344 1396
imp 1397 89
imp 1398 89
all 1399
imp 1400 89
imp 1401 89
all 1402
imp 1403 89
= 112 8
imp 1405 89
imp 1404 1406
imp 1407 89
imp 1408 89
imp 1149 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
= 212 1152
imp 1418 89
all 1419
imp 1420 89
+ 1157 127
= 17 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1421 1427
imp 1428 89
= 345 664
imp 1430 89
all 1431
imp 1432 89
+ 669 112
= 17 1434
imp 1435 89
all 1436
imp 1437 89
imp 1438 89
imp 1433 1439
imp 1440 89
= 7 392
imp 1442 89
all 1443
imp 1444 89
= 391 406
imp 1446 89
all 1447
imp 1448 89
= 398 1048
imp 1450 89
all 1451
imp 1452 89
= 405 429
imp 1453 1454
+ 1048 1
= 1456 397
imp 1457 89
all 1458
imp 1459 89
imp 1460 414
imp 1461 89
imp 1455 1462
imp 1463 89
+ 1212 1
= 1465 397
imp 1466 89
all 1467
imp 1468 89
imp 1469 425
v n27
= 428 1471
v n32
= 160 1473
imp 1474 89
all 1475
imp 1476 89
imp 1477 469
all 1478
all 1479
v n30
s 1481
* 1482 5
s 1483
= 473 1484
imp 1485 89
all 1486
imp 1487 89
* 1 1484
+ 1489 213
= 17 1490
imp 1491 89
all 1492
imp 1493 89
imp 1494 89
imp 1488 1495
imp 1496 89
imp 1497 89
imp 1480 1498
imp 1499 89
imp 1500 89
imp 444 1501
imp 1502 89
imp 1503 89
all 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 1509 584
imp 1510 89
imp 1511 89
imp 1472 1512
imp 1513 89
imp 1514 89
all 1515
imp 1516 89
imp 1517 89
all 1518
imp 1519 89
imp 1520 89
all 1521
imp 1522 89
imp 1523 89
all 1524
imp 1525 89
imp 1453 1526
imp 1527 89
imp 1470 1528
imp 1529 89
* 5 1471
s 1531
+ 1532 1
= 1533 455
imp 1534 89
all 1535
imp 1536 89
+ 460 1531
= 127 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1537 1543
imp 1544 89
imp 280 1545
imp 723 1546
all 1547
all 1548
imp 1549 755
imp 1550 89
imp 1551 89
imp 444 1552
imp 1553 89
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
all 1558
imp 1559 89
* 767 1055
s 1561
= 7 1562
imp 1563 89
all 1564
imp 1565 89
* 1 1562
+ 1567 5
= 474 1568
imp 1569 89
all 1570
imp 1571 89
imp 1572 89
imp 1566 1573
imp 1574 89
imp 1575 788
imp 1576 89
imp 1577 89
imp 1560 1578
imp 1579 89
imp 1580 89
imp 719 1581
imp 1582 89
imp 1583 89
imp 1530 1584
imp 1585 89
imp 1586 89
imp 1464 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1449 1604
imp 1449 89
imp 1606 174
imp 1607 89
imp 1605 1608
imp 1609 89
imp 1610 842
imp 1611 89
imp 1612 89
imp 309 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
imp 1620 89
imp 1445 1621
all 1622
imp 1623 89
imp 1441 1624
imp 1625 89
imp 1626 89
imp 344 1627
imp 1628 89
imp 1629 89
all 1630
imp 1631 89
imp 1632 89
all 1633
imp 1634 89
imp 1635 842
imp 1636 89
imp 1637 89
imp 309 1638
imp 1639 89
imp 1640 89
all 1641
imp 1642 89
imp 1643 89
all 1644
imp 1645 89
imp 1170 1646
all 1647
imp 1648 89
imp 1429 1649
imp 1650 89
imp 1651 89
imp 344 1652
imp 1653 89
imp 1654 89
all 1655
imp 1656 89
imp 1657 89
all 1658
imp 1659 89
s 1166
* 1661 5
s 1662
= 345 1663
imp 1664 89
all 1665
imp 1666 89
* 1 1663
+ 1668 112
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1667 1674
imp 1675 89
= 7 366
imp 1677 89
all 1678
imp 1679 89
s 617
+ 1681 1
= 1682 661
imp 1683 89
all 1684
imp 1685 89
+ 427 1
= 1687 406
imp 1688 89
all 1689
imp 1690 89
+ 392 127
= 1692 932
imp 1691 1693
+ 406 1
= 1695 427
imp 1696 89
all 1697
imp 1698 89
imp 1699 414
imp 1700 89
imp 1694 1701
imp 1702 89
+ 511 1
= 1704 427
imp 1705 89
all 1706
imp 1707 89
imp 1708 425
+ 406 112
= 1710 774
= 160 1471
imp 1712 89
all 1713
imp 1714 89
imp 1715 469
all 1716
all 1717
s 1055
* 1719 5
s 1720
= 473 1721
imp 1722 89
all 1723
imp 1724 89
* 1 1721
+ 1726 213
= 17 1727
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
imp 1725 1732
imp 1733 89
imp 1734 89
imp 1718 1735
imp 1736 89
imp 1737 89
imp 444 1738
imp 1739 89
imp 1740 89
all 1741
imp 1742 89
imp 1743 89
all 1744
imp 1745 89
= 160 1048
imp 1747 89
all 1748
imp 1749 89
imp 1750 469
all 1751
all 1752
s 774
* 1754 5
s 1755
= 212 1756
imp 1757 89
all 1758
imp 1759 89
* 1 1756
+ 1761 127
= 17 1762
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
imp 1760 1767
imp 1768 89
imp 1769 89
imp 1753 1770
imp 1771 89
imp 1772 89
imp 444 1773
imp 1774 89
imp 1775 89
all 1776
imp 1777 89
imp 1778 89
all 1779
imp 1780 89
imp 1781 581
imp 1782 89
imp 1783 89
imp 1746 1784
imp 1785 89
imp 1786 89
imp 1711 1787
imp 1788 89
imp 1789 89
all 1790
imp 1791 89
imp 1792 89
all 1793
imp 1794 89
imp 1795 89
all 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1691 1801
imp 1802 89
imp 1709 1803
imp 1804 89
* 5 774
s 1806
+ 1807 1
= 1808 455
imp 1809 89
all 1810
imp 1811 89
+ 460 1806
= 127 1813
imp 1814 89
all 1815
imp 1816 89
imp 1817 89
imp 1812 1818
imp 1819 89
imp 280 1820
imp 723 1821
all 1822
all 1823
imp 1824 755
imp 1825 89
imp 1826 89
imp 444 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
s 427
* 1836 399
s 1837
= 7 1838
imp 1839 89
all 1840
imp 1841 89
* 1 1838
+ 1843 5
= 503 1844
imp 1845 89
all 1846
imp 1847 89
imp 1848 89
imp 1842 1849
imp 1850 89
imp 1851 788
imp 1852 89
imp 1853 89
imp 1835 1854
imp 1855 89
imp 1856 89
imp 719 1857
imp 1858 89
imp 1859 89
imp 1805 1860
imp 1861 89
imp 1862 89
imp 1703 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1871 89
all 1872
imp 1873 89
imp 1874 89
all 1875
imp 1876 89
imp 1877 89
all 1878
imp 1879 89
imp 1686 1880
imp 1686 89
imp 1882 174
imp 1883 89
imp 1881 1884
imp 1885 89
imp 1886 842
imp 1887 89
imp 1888 89
imp 309 1889
imp 1890 89
imp 1891 89
all 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1680 1897
all 1898
imp 1899 89
imp 1676 1900
imp 1901 89
imp 1902 89
imp 344 1903
imp 1904 89
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
all 1909
imp 1910 89
= 127 8
imp 1912 89
imp 1911 1913
imp 1914 89
imp 1915 89
imp 1660 1916
imp 1917 89
imp 1918 89
all 1919
imp 1920 89
imp 1921 89
all 1922
imp 1923 89
* 547 112
s 1925
= 160 1926
imp 1927 89
all 1928
imp 1929 89
* 1 1926
+ 1931 17
= 127 1932
imp 1933 89
all 1934
imp 1935 89
imp 1936 89
imp 1930 1937
imp 1938 89
s 547
* 1940 112
s 1941
= 825 1942
imp 1943 89
all 1944
imp 1945 89
* 1 1942
+ 1947 18
= 127 1948
imp 1949 89
all 1950
imp 1951 89
imp 1952 89
imp 1946 1953
imp 1954 89
imp 1955 89
imp 1911 1956
imp 1957 89
imp 1958 89
imp 1939 1959
imp 1960 89
imp 1961 89
all 1962
imp 1963 89
imp 1964 89
all 1965
= 212 211
imp 1967 89
all 1968
imp 1969 89
spec 879 112 892
spec 92 234 892
mp 1970 1971 1972
= 212 1663
imp 1974 89
all 1975
imp 1976 89
+ 1668 127
= 17 1978
imp 1979 89
all 1980
imp 1981 89
imp 1982 89
imp 1977 1983
imp 1984 89
* 1329 5
s 1986
= 345 1987
imp 1988 89
all 1989
imp 1990 89
* 1 1987
+ 1992 112
= 17 1993
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
imp 1991 1998
imp 1999 89
= 7 427
imp 2001 89
all 2002
imp 2003 89
= 391 399
imp 2005 89
all 2006
imp 2007 89
= 398 1055
imp 2009 89
all 2010
imp 2011 89
= 405 1048
imp 2012 2013
+ 1055 1
= 2015 397
imp 2016 89
all 2017
imp 2018 89
imp 2019 414
imp 2020 89
imp 2014 2021
imp 2022 89
+ 1719 1
= 2024 397
imp 2025 89
all 2026
imp 2027 89
imp 2028 425
= 428 445
v n33
= 160 2031
imp 2032 89
all 2033
imp 2034 89
imp 2035 469
all 2036
all 2037
s 960
* 2039 5
s 2040
= 473 2041
imp 2042 89
all 2043
imp 2044 89
* 1 2041
+ 2046 213
= 17 2047
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
imp 2045 2052
imp 2053 89
imp 2054 89
imp 2038 2055
imp 2056 89
imp 2057 89
imp 444 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 584
imp 2067 89
imp 2068 89
imp 2030 2069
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
imp 2012 2083
imp 2084 89
imp 2029 2085
imp 2086 89
* 5 445
s 2088
+ 2089 1
= 2090 455
imp 2091 89
all 2092
imp 2093 89
+ 460 2088
= 127 2095
imp 2096 89
all 2097
imp 2098 89
imp 2099 89
imp 2094 2100
imp 2101 89
imp 280 2102
imp 723 2103
all 2104
all 2105
imp 2106 755
imp 2107 89
imp 2108 89
imp 444 2109
imp 2110 89
imp 2111 89
all 2112
imp 2113 89
imp 2114 89
all 2115
imp 2116 89
* 767 474
s 2118
= 7 2119
imp 2120 89
all 2121
imp 2122 89
* 1 2119
+ 2124 5
= 1471 2125
imp 2126 89
all 2127
imp 2128 89
imp 2129 89
imp 2123 2130
imp 2131 89
imp 2132 788
imp 2133 89
imp 2134 89
imp 2117 2135
imp 2136 89
imp 2137 89
imp 719 2138
imp 2139 89
imp 2140 89
imp 2087 2141
imp 2142 89
imp 2143 89
imp 2023 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
imp 2154 89
imp 2155 89
all 2156
imp 2157 89
imp 2158 89
all 2159
imp 2160 89
imp 2008 2161
imp 2008 89
imp 2163 174
imp 2164 89
imp 2162 2165
imp 2166 89
imp 2167 842
imp 2168 89
imp 2169 89
imp 309 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
imp 2004 2178
all 2179
imp 2180 89
imp 2000 2181
imp 2182 89
imp 2183 89
imp 344 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 842
imp 2193 89
imp 2194 89
imp 309 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 1680 2203
all 2204
imp 2205 89
imp 1985 2206
imp 2207 89
imp 2208 89
imp 344 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
+ 404 112
s 2218
+ 2219 1
= 2220 392
imp 2221 89
all 2222
imp 2223 89
+ 1184 1
= 2225 399
imp 2226 89
all 2227
imp 2228 89
+ 427 127
= 2230 406
imp 2229 2231
= 409 1184
imp 2233 89
all 2234
imp 2235 89
imp 2236 414
imp 2237 89
imp 2232 2238
imp 2239 89
= 420 1184
imp 2241 89
all 2242
imp 2243 89
imp 2244 425
+ 399 112
= 2246 429
= 160 1055
imp 2248 89
all 2249
imp 2250 89
imp 2251 469
all 2252
all 2253
* 952 5
s 2255
= 212 2256
imp 2257 89
all 2258
imp 2259 89
* 1 2256
+ 2261 127
= 17 2262
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
imp 2260 2267
imp 2268 89
imp 2269 89
imp 2254 2270
imp 2271 89
imp 2272 89
imp 444 2273
imp 2274 89
imp 2275 89
all 2276
imp 2277 89
imp 2278 89
all 2279
imp 2280 89
imp 2281 581
imp 2282 89
imp 2283 89
imp 502 2284
imp 2285 89
imp 2286 89
imp 2247 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
all 2293
imp 2294 89
imp 2295 89
all 2296
imp 2297 89
imp 2298 89
all 2299
imp 2300 89
imp 2229 2301
imp 2302 89
imp 2245 2303
imp 2304 89
s 1184
* 2306 503
s 2307
= 7 2308
imp 2309 89
all 2310
imp 2311 89
* 1 2308
+ 2313 5
= 774 2314
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
imp 2312 2319
imp 2320 89
imp 2321 788
imp 2322 89
imp 2323 89
imp 766 2324
imp 2325 89
imp 2326 89
imp 719 2327
imp 2328 89
imp 2329 89
imp 2305 2330
imp 2331 89
imp 2332 89
imp 2240 2333
imp 2334 89
imp 2335 89
all 2336
imp 2337 89
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 89
all 2348
imp 2349 89
imp 2224 2350
imp 2224 89
imp 2352 174
imp 2353 89
imp 2351 2354
imp 2355 89
imp 2356 842
imp 2357 89
imp 2358 89
imp 309 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 387 2367
all 2368
imp 2369 89
imp 382 2370
imp 2371 89
imp 2372 89
imp 344 2373
imp 2374 89
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
all 2379
imp 2380 89
= 213 8
imp 2382 89
imp 2381 2383
imp 2384 89
imp 2385 89
imp 2217 2386
imp 2387 89
imp 2388 89
all 2389
imp 2390 89
imp 2391 89
all 2392
imp 2393 89
* 1836 5
s 2395
= 345 2396
imp 2397 89
all 2398
imp 2399 89
* 1 2396
+ 2401 112
= 17 2402
imp 2403 89
all 2404
imp 2405 89
imp 2406 89
imp 2400 2407
imp 2408 89
= 7 1184
imp 2410 89
all 2411
imp 2412 89
= 391 503
imp 2414 89
all 2415
imp 2416 89
= 398 474
imp 2418 89
all 2419
imp 2420 89
= 405 1055
imp 2421 2422
+ 474 1
= 2424 397
imp 2425 89
all 2426
imp 2427 89
imp 2428 414
imp 2429 89
imp 2423 2430
imp 2431 89
+ 475 1
= 2433 397
imp 2434 89
all 2435
imp 2436 89
imp 2437 425
= 428 968
v n34
= 160 2440
imp 2441 89
all 2442
imp 2443 89
imp 2444 469
all 2445
all 2446
s 1473
* 2448 5
s 2449
= 473 2450
imp 2451 89
all 2452
imp 2453 89
* 1 2450
+ 2455 213
= 17 2456
imp 2457 89
all 2458
imp 2459 89
imp 2460 89
imp 2454 2461
imp 2462 89
imp 2463 89
imp 2447 2464
imp 2465 89
imp 2466 89
imp 444 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2475 584
imp 2476 89
imp 2477 89
imp 2439 2478
imp 2479 89
imp 2480 89
all 2481
imp 2482 89
imp 2483 89
all 2484
imp 2485 89
imp 2486 89
all 2487
imp 2488 89
imp 2489 89
all 2490
imp 2491 89
imp 2421 2492
imp 2493 89
imp 2438 2494
imp 2495 89
* 5 968
s 2497
+ 2498 1
= 2499 455
imp 2500 89
all 2501
imp 2502 89
+ 460 2497
= 127 2504
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
imp 2503 2509
imp 2510 89
imp 280 2511
imp 723 2512
all 2513
all 2514
imp 2515 755
imp 2516 89
imp 2517 89
imp 444 2518
imp 2519 89
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
all 2524
imp 2525 89
* 767 1471
s 2527
= 7 2528
imp 2529 89
all 2530
imp 2531 89
* 1 2528
+ 2533 5
= 445 2534
imp 2535 89
all 2536
imp 2537 89
imp 2538 89
imp 2532 2539
imp 2540 89
imp 2541 788
imp 2542 89
imp 2543 89
imp 2526 2544
imp 2545 89
imp 2546 89
imp 719 2547
imp 2548 89
imp 2549 89
imp 2496 2550
imp 2551 89
imp 2552 89
imp 2432 2553
imp 2554 89
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
all 2559
imp 2560 89
imp 2561 89
all 2562
imp 2563 89
imp 2564 89
all 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2417 2570
imp 2417 89
imp 2572 174
imp 2573 89
imp 2571 2574
imp 2575 89
imp 2576 842
imp 2577 89
imp 2578 89
imp 309 2579
imp 2580 89
imp 2581 89
all 2582
imp 2583 89
imp 2584 89
all 2585
imp 2586 89
imp 2413 2587
all 2588
imp 2589 89
imp 2409 2590
imp 2591 89
imp 2592 89
imp 344 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
imp 2601 842
imp 2602 89
imp 2603 89
imp 309 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 89
all 2610
imp 2611 89
imp 387 2612
all 2613
imp 2614 89
imp 754 2615
imp 2616 89
imp 2617 89
imp 344 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
= 345 628
imp 2627 89
all 2628
imp 2629 89
+ 633 112
= 17 2631
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
imp 2630 2636
imp 2637 89
= 7 404
imp 2639 89
all 2640
imp 2641 89
+ 397 112
s 2643
+ 2644 1
= 2645 427
imp 2646 89
all 2647
imp 2648 89
= 1187 503
imp 2650 89
all 2651
imp 2652 89
+ 1184 127
= 2654 399
imp 2653 2655
+ 503 1
= 2657 932
imp 2658 89
all 2659
imp 2660 89
imp 2661 414
imp 2662 89
imp 2656 2663
imp 2664 89
+ 1247 1
= 2666 932
imp 2667 89
all 2668
imp 2669 89
imp 2670 425
+ 503 112
= 2672 1048
= 160 968
imp 2674 89
all 2675
imp 2676 89
imp 2677 469
all 2678
all 2679
s 1471
* 2681 5
s 2682
= 473 2683
imp 2684 89
all 2685
imp 2686 89
* 1 2683
+ 2688 213
= 17 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2687 2694
imp 2695 89
imp 2696 89
imp 2680 2697
imp 2698 89
imp 2699 89
imp 444 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
imp 2705 89
all 2706
imp 2707 89
= 212 1214
imp 2709 89
all 2710
imp 2711 89
+ 1219 127
= 17 2713
imp 2714 89
all 2715
imp 2716 89
imp 2717 89
imp 2712 2718
imp 2719 89
imp 2720 89
imp 1211 2721
imp 2722 89
imp 2723 89
imp 444 2724
imp 2725 89
imp 2726 89
all 2727
imp 2728 89
imp 2729 89
all 2730
imp 2731 89
imp 2732 581
imp 2733 89
imp 2734 89
imp 2708 2735
imp 2736 89
imp 2737 89
imp 2673 2738
imp 2739 89
imp 2740 89
all 2741
imp 2742 89
imp 2743 89
all 2744
imp 2745 89
imp 2746 89
all 2747
imp 2748 89
imp 2749 89
all 2750
imp 2751 89
imp 2653 2752
imp 2753 89
imp 2671 2754
imp 2755 89
* 5 1048
s 2757
+ 2758 1
= 2759 455
imp 2760 89
all 2761
imp 2762 89
+ 460 2757
= 127 2764
imp 2765 89
all 2766
imp 2767 89
imp 2768 89
imp 2763 2769
imp 2770 89
imp 280 2771
imp 723 2772
all 2773
all 2774
imp 2775 755
imp 2776 89
imp 2777 89
imp 444 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
* 1196 774
s 2787
= 7 2788
imp 2789 89
all 2790
imp 2791 89
* 1 2788
+ 2793 5
= 429 2794
imp 2795 89
all 2796
imp 2797 89
imp 2798 89
imp 2792 2799
imp 2800 89
imp 2801 788
imp 2802 89
imp 2803 89
imp 2786 2804
imp 2805 89
imp 2806 89
imp 719 2807
imp 2808 89
imp 2809 89
imp 2756 2810
imp 2811 89
imp 2812 89
imp 2665 2813
imp 2814 89
imp 2815 89
all 2816
imp 2817 89
imp 2818 89
all 2819
imp 2820 89
imp 2821 89
all 2822
imp 2823 89
imp 2824 89
all 2825
imp 2826 89
imp 2827 89
all 2828
imp 2829 89
imp 2649 2830
imp 2649 89
imp 2832 174
imp 2833 89
imp 2831 2834
imp 2835 89
imp 2836 842
imp 2837 89
imp 2838 89
imp 309 2839
imp 2840 89
imp 2841 89
all 2842
imp 2843 89
imp 2844 89
all 2845
imp 2846 89
imp 2642 2847
all 2848
imp 2849 89
imp 2638 2850
imp 2851 89
imp 2852 89
imp 344 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
= 546 8
imp 2862 89
imp 2861 2863
imp 2864 89
imp 2865 89
imp 2626 2866
imp 2867 89
imp 2868 89
all 2869
imp 2870 89
imp 2871 89
all 2872
imp 2873 89
= 473 1663
imp 2875 89
all 2876
imp 2877 89
+ 1668 213
= 17 2879
imp 2880 89
all 2881
imp 2882 89
imp 2883 89
imp 2878 2884
imp 2885 89
imp 2886 2206
imp 2887 89
imp 2888 89
imp 344 2889
imp 2890 89
imp 2891 89
all 2892
imp 2893 89
imp 2894 89
all 2895
imp 2896 89
= 213 25
imp 2898 89
imp 2381 2899
imp 2900 89
imp 2901 89
imp 2897 2902
imp 2903 89
imp 2904 89
all 2905
imp 2906 89
spec 2872 5 892
spec 2905 1 892
= 213 337
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
imp 335 2914
imp 2915 89
= 345 895
imp 2917 89
all 2918
imp 2919 89
+ 900 112
= 213 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 89
imp 2920 2926
imp 2927 89
= 388 302
imp 2929 89
all 2930
imp 2931 89
imp 2932 89
imp 300 2933
imp 2934 89
= 388 834
imp 2936 89
all 2937
imp 2938 89
imp 2939 89
imp 832 2940
imp 2941 89
imp 2942 89
imp 1124 2943
imp 2944 89
imp 2945 89
imp 2935 2946
imp 2947 89
imp 2948 89
all 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 912 2954
all 2955
imp 2956 89
imp 2928 2957
imp 2958 89
imp 2959 89
imp 2916 2960
imp 2961 89
imp 2962 89
all 2963
imp 2964 89
spec 1658 112 892
* 51 112
s 2967
= 329 2968
imp 2969 89
all 2970
imp 2971 89
* 1 2968
+ 2973 0
= 127 2974
imp 2975 89
all 2976
imp 2977 89
imp 2978 89
imp 2972 2979
imp 2980 89
= 7 575
imp 2982 89
all 2983
imp 2984 89
* 234 546
s 2986
= 160 2987
imp 2988 89
all 2989
imp 2990 89
* 1 2987
+ 2992 17
= 575 2993
imp 2994 89
all 2995
imp 2996 89
imp 2997 89
imp 2991 2998
imp 2999 89
s 404
* 3001 5
s 3002
= 345 3003
imp 3004 89
all 3005
imp 3006 89
* 1 3003
+ 3008 112
= 17 3009
imp 3010 89
all 3011
imp 3012 89
imp 3013 89
imp 3007 3014
imp 3015 89
= 7 397
imp 3017 89
all 3018
imp 3019 89
= 391 1184
imp 3021 89
all 3022
imp 3023 89
= 398 774
imp 3025 89
all 3026
imp 3027 89
= 405 503
imp 3028 3029
+ 774 1
= 3031 397
imp 3032 89
all 3033
imp 3034 89
imp 3035 414
imp 3036 89
imp 3030 3037
imp 3038 89
+ 1754 1
= 3040 397
imp 3041 89
all 3042
imp 3043 89
imp 3044 425
= 428 1055
= 160 1481
imp 3047 89
all 3048
imp 3049 89
imp 3050 469
all 3051
all 3052
s 445
* 3054 5
s 3055
= 473 3056
imp 3057 89
all 3058
imp 3059 89
* 1 3056
+ 3061 213
= 17 3062
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
imp 3060 3067
imp 3068 89
imp 3069 89
imp 3053 3070
imp 3071 89
imp 3072 89
imp 444 3073
imp 3074 89
imp 3075 89
all 3076
imp 3077 89
imp 3078 89
all 3079
imp 3080 89
imp 3081 584
imp 3082 89
imp 3083 89
imp 3046 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3028 3098
imp 3099 89
imp 3045 3100
imp 3101 89
* 5 1055
s 3103
+ 3104 1
= 3105 455
imp 3106 89
all 3107
imp 3108 89
+ 460 3103
= 127 3110
imp 3111 89
all 3112
imp 3113 89
imp 3114 89
imp 3109 3115
imp 3116 89
imp 280 3117
imp 723 3118
all 3119
all 3120
imp 3121 755
imp 3122 89
imp 3123 89
imp 444 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
* 767 429
s 3133
= 7 3134
imp 3135 89
all 3136
imp 3137 89
* 1 3134
+ 3139 5
= 1048 3140
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
imp 3138 3145
imp 3146 89
imp 3147 788
imp 3148 89
imp 3149 89
imp 3132 3150
imp 3151 89
imp 3152 89
imp 719 3153
imp 3154 89
imp 3155 89
imp 3102 3156
imp 3157 89
imp 3158 89
imp 3039 3159
imp 3160 89
imp 3161 89
all 3162
imp 3163 89
imp 3164 89
all 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3024 3176
imp 3024 89
imp 3178 174
imp 3179 89
imp 3177 3180
imp 3181 89
imp 3182 842
imp 3183 89
imp 3184 89
imp 309 3185
imp 3186 89
imp 3187 89
all 3188
imp 3189 89
imp 3190 89
all 3191
imp 3192 89
imp 3020 3193
all 3194
imp 3195 89
imp 3016 3196
imp 3197 89
imp 3198 89
imp 344 3199
imp 3200 89
imp 3201 89
all 3202
imp 3203 89
imp 3204 89
all 3205
imp 3206 89
* 826 546
s 3208
= 825 3209
imp 3210 89
all 3211
imp 3212 89
* 1 3209
+ 3214 18
= 575 3215
imp 3216 89
all 3217
imp 3218 89
imp 3219 89
imp 3213 3220
imp 3221 89
imp 3222 89
imp 3207 3223
imp 3224 89
imp 3225 89
imp 3000 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 2985 3234
all 3235
imp 3236 89
imp 1939 3237
imp 3238 89
imp 3239 89
imp 2981 3240
imp 3241 89
spec 2963 17 892
mp 2981 892 892
mp 1939 892 892
= 7 893
imp 3246 89
all 3247
imp 3248 89
= 7 1150
imp 3250 89
all 3251
imp 3252 89
* 234 575
s 3254
= 160 3255
imp 3256 89
all 3257
imp 3258 89
* 1 3255
+ 3260 17
= 388 3261
imp 3262 89
all 3263
imp 3264 89
imp 3265 89
imp 3259 3266
imp 3267 89
* 826 575
s 3269
= 825 3270
imp 3271 89
all 3272
imp 3273 89
* 1 3270
+ 3275 18
= 388 3276
imp 3277 89
all 3278
imp 3279 89
imp 3280 89
imp 3274 3281
imp 3282 89
imp 3283 89
imp 1124 3284
imp 3285 89
imp 3286 89
imp 3268 3287
imp 3288 89
imp 3289 89
all 3290
imp 3291 89
imp 3292 89
all 3293
imp 3294 89
imp 3253 3295
spec 3296 1 892
+ 575 1
= 3298 893
imp 3299 89
all 3300
imp 3301 89
= 612 5
imp 3303 89
all 3304
imp 3305 89
imp 3306 195
imp 542 3307
= 345 17
imp 3309 89
all 3310
imp 3311 89
= 345 5
imp 3313 89
all 3314
imp 3315 89
imp 108 3316
imp 3312 3317
all 3318
spec 125 176 892
spec 3319 546 3320
spec 3308 547 3321
mp 2985 3322 892
spec 102 546 892
mp 3302 3323 3324
mp 3249 3297 3325
intro 3326
gen 3327
mp 3236 3245 3328
intro 3329
mp 3239 3244 3330
intro 3331
mp 3242 3243 3332
intro 3333
mp 2965 2966 3334
intro 3335
mp 1660 892 3336
mp 1911 892 892
= 473 1942
imp 3339 89
all 3340
imp 3341 89
+ 1947 213
= 127 3343
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 3342 3348
imp 3349 89
+ 547 1
s 893
* 3352 127
s 3353
= 3351 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 546
= 213 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
= 7 3354
imp 3368 89
all 3369
imp 3370 89
+ 3359 5
= 213 3372
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
imp 3371 3377
imp 3378 89
= 213 1
imp 3379 3380
imp 3367 3381
s 1150
* 3383 213
s 3384
= 160 3385
imp 3386 89
all 3387
imp 3388 89
* 1 3385
+ 3390 17
= 546 3391
imp 3392 89
all 3393
imp 3394 89
imp 3395 89
imp 3389 3396
imp 3397 89
= 7 3385
imp 3399 89
all 3400
imp 3401 89
+ 3390 5
= 546 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 89
imp 3402 3408
imp 3409 89
imp 3410 104
imp 3398 3411
all 3412
= 7 2987
imp 3414 89
all 3415
imp 3416 89
+ 2992 5
= 575 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3417 3423
imp 3424 89
imp 3425 104
imp 3000 3426
all 3427
all 3428
= 388 314
imp 3430 89
all 3431
imp 3432 89
imp 3433 89
imp 313 3434
imp 3435 89
imp 3436 104
imp 2935 3437
all 3438
all 3439
all 3440
spec 327 112 892
spec 3441 17 3442
spec 3429 214 3443
spec 3413 127 3444
spec 3382 8 3445
mp 3350 3446 892
mp 1955 3447 892
mp 1912 3338 3448
intro 3449
mp 1915 3337 3450
intro 3451
mp 1918 2909 3452
intro 3453
mp 2907 2908 3454
intro 3455
intro 3456
mp 1955 892 892
intro 3458
intro 3459
mp 1957 892 3460
intro 3461
dne 3462
mp 1955 3457 3463
intro 3464
intro 3338
intro 3466
mp 1957 892 3467
intro 3468
dne 3469
mp 1911 3465 3470
intro 3471
mp 1958 892 892
intro 3473
intro 3474
mp 1960 892 3475
intro 3476
dne 3477
mp 1958 3472 3478
intro 3479
intro 3245
intro 3481
mp 1960 892 3482
intro 3483
dne 3484
mp 1939 3480 3485
intro 3486
mp 1961 3487 892
mp 2874 892 3488
intro 3489
gen 3490
mp 1963 892 3491
intro 3492
dne 3493
mp 2394 892 3494
intro 3495
gen 3496
mp 1966 1973 3497
intro 3498
dne 3499
intro 3500
mp 880 892 892
intro 3502
intro 3503
mp 882 892 3504
intro 3505
dne 3506
mp 880 3501 3507
intro 3508
mp 361 892 892
intro 3510
intro 3511
mp 882 892 3512
intro 3513
dne 3514
mp 361 3509 3515
intro 3516
mp 883 892 892
intro 3518
intro 3519
mp 885 892 3520
intro 3521
dne 3522
mp 883 3517 3523
intro 3524
mp 344 892 892
intro 3526
intro 3527
mp 885 892 3528
intro 3529
dne 3530
mp 344 3525 3531
intro 3532
mp 886 3533 892
mp 1924 892 3534
intro 3535
gen 3536
mp 888 892 3537
intro 3538
dne 3539
mp 1417 892 3540
intro 3541
gen 3542
mp 891 892 3543
intro 3544
dne 3545
intro 3546
gen 3547
gen 3548
gen 3549
gen 3550
gen 3551
gen 3552
gen 3553
intro 3554
* 296 1
+ 3556 5
= 3557 213
imp 3558 89
all 3559
imp 3560 89
imp 3561 89
imp 313 3562
imp 3563 89
+ 3556 17
= 3565 213
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 300 3570
imp 3571 89
* 211 213
s 3573
= 345 3574
imp 3575 89
all 3576
imp 3577 89
* 3574 1
+ 3579 112
= 3580 546
imp 3581 89
all 3582
imp 3583 89
imp 3584 89
imp 3578 3585
imp 3586 89
= 7 3574
imp 3588 89
all 3589
imp 3590 89
+ 3579 5
= 3592 546
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
imp 3591 3597
imp 3598 89
= 17 1
imp 3599 3600
imp 3587 3601
* 214 546
s 3603
= 160 3604
imp 3605 89
all 3606
imp 3607 89
* 3604 1
+ 3609 17
= 3610 575
imp 3611 89
all 3612
imp 3613 89
imp 3614 89
imp 3608 3615
imp 3616 89
= 7 3604
imp 3618 89
all 3619
imp 3620 89
+ 3609 5
= 3622 575
imp 3623 89
all 3624
imp 3625 89
imp 3626 89
imp 3621 3627
imp 3628 89
imp 3629 104
imp 3617 3630
all 3631
= 240 388
imp 3633 89
all 3634
imp 3635 89
imp 3636 89
imp 238 3637
imp 3638 89
= 252 388
imp 3640 89
all 3641
imp 3642 89
imp 3643 89
imp 251 3644
imp 3645 89
imp 3646 104
imp 3639 3647
all 3648
all 3649
spec 264 127 892
spec 3650 266 3651
spec 3632 5 3652
spec 3602 1 3653
* 1 3574
+ 3655 5
= 546 3656
imp 3657 89
all 3658
imp 3659 89
imp 3660 89
imp 3591 3661
imp 3662 89
imp 3663 3599
* 159 546
s 3665
= 7 3666
imp 3667 89
all 3668
imp 3669 89
* 1 3666
+ 3671 5
= 575 3672
imp 3673 89
all 3674
imp 3675 89
imp 3676 89
imp 3670 3677
imp 3678 89
* 3666 1
+ 3680 5
= 3681 575
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3670 3686
imp 3687 89
imp 3679 3688
all 3689
= 388 273
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
imp 271 3695
imp 3696 89
= 282 388
imp 3698 89
all 3699
imp 3700 89
imp 3701 89
imp 271 3702
imp 3703 89
imp 3697 3704
all 3705
all 3706
spec 293 127 892
spec 3707 112 3708
spec 3690 17 3709
spec 3664 5 3710
mp 309 3711 892
mp 3572 3654 3712
spec 3664 1 3710
mp 321 3714 892
mp 3564 3713 3715
intro 3716
intro 3717
gen 3718
gen 3719
gen 3720
gen 3721
gen 3722
mp 328 3555 3723
intro 3724
mp 271 892 892
intro 3726
intro 3727
mp 279 892 3728
intro 3729
dne 3730
mp 271 892 3731
mp 277 892 892
intro 3733
intro 3734
mp 279 892 3735
intro 3736
dne 3737
spec 3567 1 892
* 296 5
+ 3740 17
= 3741 1
= 1 213
refl 127
law 3744
subst 3743 127 273 892 3745
= 3741 42
= 3556 301
spec 66 267 892
spec 3748 1 3749
refl 282
law 3751
subst 3747 281 272 3750 3752
subst 3742 273 127 3746 3753
mp 283 3739 3754
intro 3755
mp 3569 892 3756
intro 3757
gen 3758
mp 276 3738 3759
intro 3760
dne 3761
mp 286 3732 3762
intro 3763
intro 3764
gen 3765
gen 3766
gen 3767
gen 3768
mp 294 3725 3769
intro 3770
imp 224 89
all 3772
= 112 17
+ 219 17
= 220 3775
+ 1 127
+ 1 112
= 3777 3778
= 127 112
imp 3779 3780
+ 1 213
= 3782 13
= 213 5
imp 3783 3784
all 3785
spec 46 112 892
spec 3786 17 3787
spec 3781 219 3788
* 214 17
+ 3790 127
= 3791 1
= 546 1
* 214 1
+ 3794 112
+ 3790 112
= 3795 3796
= 1 5
= 1 17
= 8 112
imp 3800 89
all 3801
imp 3802 89
imp 3803 3600
imp 121 3804
spec 202 5 892
spec 3805 1 3806
= 345 214
imp 3808 89
all 3809
imp 3810 89
= 212 547
imp 3812 89
all 3813
imp 3814 89
* 214 5
+ 3816 112
= 3817 546
+ 3794 127
= 3819 546
imp 3820 187
imp 3818 3821
imp 3815 3822
= 473 893
imp 3824 89
all 3825
imp 3826 89
+ 548 127
= 3828 575
* 547 1
+ 3830 213
= 3831 575
imp 3832 187
imp 3829 3833
imp 3827 3834
all 3835
= 3351 1150
imp 3837 89
all 3838
imp 3839 89
+ 894 213
= 3841 388
* 893 1
+ 3843 17
= 3844 388
imp 3845 187
imp 3842 3846
imp 3840 3847
all 3848
all 3849
= 212 1661
imp 3851 89
all 3852
imp 3853 89
+ 1151 112
= 3855 1166
* 1150 1
+ 3857 17
= 3858 1166
imp 3859 187
imp 3856 3860
imp 3854 3861
all 3862
all 3863
all 3864
= 220 366
= 223 366
imp 3867 187
imp 3866 3868
imp 218 3869
all 3870
all 3871
all 3872
all 3873
spec 232 213 892
spec 3874 127 3875
spec 3865 17 3876
spec 3850 112 3877
spec 3836 1 3878
spec 3823 5 3879
mp 3811 3880 892
mp 224 3881 892
mp 221 3882 892
mp 108 3807 3883
= 473 547
imp 3885 89
all 3886
imp 3887 89
= 3791 546
= 3795 546
imp 3890 3803
imp 3889 3891
imp 3888 3892
= 3351 893
imp 3894 89
all 3895
imp 3896 89
+ 548 213
= 3898 575
+ 3830 127
= 3900 575
imp 3901 187
imp 3899 3902
imp 3897 3903
all 3904
+ 893 1
= 3906 1150
imp 3907 89
all 3908
imp 3909 89
+ 894 546
= 3911 388
imp 3912 3846
imp 3910 3913
all 3914
all 3915
spec 3865 112 3876
spec 3916 17 3917
spec 3905 5 3918
spec 3893 1 3919
mp 218 3920 892
mp 221 3921 892
mp 224 3922 892
mp 187 3884 3923
refl 5
law 3925
subst 3799 5 1 3924 3926
refl 1
law 3928
subst 3798 1 5 3927 3929
refl 3775
law 3931
subst 3797 5 1 3930 3932
= 1 3817
refl 223
law 3935
subst 3934 223 213 892 3936
subst 3793 223 3775 3933 3937
subst 3792 213 3775 3938 892
mp 3776 3789 3939
mp 3774 892 3940
intro 3941
gen 3942
mp 3773 892 3943
intro 3944
dne 3945
mp 37 892 3946
intro 3947
gen 3948
mp 243 892 3949
intro 3950
dne 3951
intro 3952
mp 256 892 892
intro 3954
intro 3955
mp 258 892 3956
intro 3957
dne 3958
mp 256 3953 3959
intro 3960
mp 251 892 892
intro 3962
intro 3963
mp 258 892 3964
intro 3965
dne 3966
mp 251 3961 3967
intro 3968
mp 259 3969 892
intro 3970
mp 244 892 892
intro 3972
intro 3973
mp 246 892 3974
intro 3975
dne 3976
mp 244 3971 3977
intro 3978
mp 238 892 892
intro 3980
intro 3981
mp 246 892 3982
intro 3983
dne 3984
mp 238 3979 3985
intro 3986
mp 247 3987 892
intro 3988
intro 3989
gen 3990
gen 3991
gen 3992
gen 3993
mp 265 3771 3994
intro 3995
s 3791
+ 3997 1
= 3998 3791
imp 3999 89
all 4000
imp 4001 89
spec 172 220 892
+ 3817 1
= 4004 3791
imp 4005 89
all 4006
imp 4007 89
= 3998 3817
imp 4009 89
all 4010
imp 4011 89
+ 1925 213
s 4013
+ 4014 1
* 547 17
+ 4016 127
= 4015 4017
imp 4018 89
all 4019
imp 4020 89
+ 4017 1
= 4022 5
imp 4023 89
all 4024
imp 4025 89
= 4015 5
imp 4027 89
all 4028
imp 4029 89
imp 4026 4030
imp 4021 4031
* 893 127
+ 4033 546
s 4034
+ 4035 1
= 4036 17
imp 4037 89
all 4038
imp 4039 89
= 4036 5
imp 4041 89
all 4042
imp 4043 89
imp 108 4044
imp 4040 4045
all 4046
s 220
spec 125 4048 892
spec 4047 223 4049
spec 4032 220 4050
+ 3790 214
+ 4052 1
= 4053 3817
imp 4054 89
all 4055
imp 4056 89
= 3998 4052
imp 4058 89
all 4059
imp 4060 89
+ 1925 547
= 4015 4062
imp 4063 89
all 4064
imp 4065 89
+ 4062 1
= 4067 5
imp 4068 89
all 4069
imp 4070 89
imp 4071 4030
imp 4066 4072
+ 219 211
spec 4047 4074 4049
spec 4073 223 4075
+ 3790 211
+ 4077 1
= 4078 4052
imp 4079 89
all 4080
imp 4081 89
= 3998 4077
imp 4083 89
all 4084
imp 4085 89
+ 1925 214
= 4015 4087
imp 4088 89
all 4089
imp 4090 89
+ 4087 1
= 4092 5
imp 4093 89
all 4094
imp 4095 89
imp 4096 4030
imp 4091 4097
+ 219 234
spec 4047 4099 4049
spec 4098 4074 4100
= 4048 4099
= 3997 1
imp 4103 4030
spec 110 4048 892
spec 4104 4099 4105
= 1 4077
addS 219 112
law 4108
refl 4099
law 4110
subst 4107 4099 4048 4109 4111
mp 4102 4106 4112
mp 4086 4101 4113
+ 3790 1
= 4115 3790
imp 4116 89
all 4117
imp 4118 89
+ 1925 1
= 4120 1925
imp 4121 89
all 4122
imp 4123 89
= 473 5
imp 4125 89
all 4126
imp 4127 89
+ 1925 5
= 4092 4129
imp 4130 89
all 4131
imp 4132 89
imp 4128 4133
imp 4124 4134
+ 4033 1
= 4136 4033
imp 4137 89
all 4138
imp 4139 89
+ 4033 17
+ 4141 1
+ 4033 5
= 4142 4143
imp 4144 89
all 4145
imp 4146 89
imp 108 4147
imp 4140 4148
all 4149
* 1150 213
+ 4151 1
= 4152 112
imp 4153 89
all 4154
imp 4155 89
+ 4151 17
+ 4157 1
= 4158 135
imp 4159 89
all 4160
imp 4161 89
imp 108 4162
imp 4156 4163
all 4164
all 4165
spec 144 219 892
spec 4166 219 4167
spec 4150 234 4168
spec 4135 211 4169
spec 92 219 892
mp 4119 4170 4171
mp 218 4172 892
mp 4082 4114 4173
mp 4061 4076 4174
+ 3816 1
= 4176 3817
imp 4177 89
all 4178
imp 4179 89
= 4053 3816
imp 4181 89
all 4182
imp 4183 89
= 4067 4016
imp 4185 89
all 4186
imp 4187 89
+ 4016 1
= 4189 5
imp 4190 89
all 4191
imp 4192 89
imp 4193 4071
imp 4188 4194
+ 4033 893
+ 4196 1
= 4197 17
imp 4198 89
all 4199
imp 4200 89
= 4197 5
imp 4202 89
all 4203
imp 4204 89
imp 108 4205
imp 4201 4206
all 4207
spec 125 4074 892
spec 4208 222 4209
spec 4195 223 4210
* 214 159
+ 4212 1
= 4213 3816
imp 4214 89
all 4215
imp 4216 89
= 4053 4212
imp 4218 89
all 4219
imp 4220 89
* 547 234
= 4067 4222
imp 4223 89
all 4224
imp 4225 89
+ 4222 1
= 4227 5
imp 4228 89
all 4229
imp 4230 89
imp 4231 4071
imp 4226 4232
* 211 6
spec 4208 4234 4209
spec 4233 222 4235
= 4074 4234
= 4052 1
imp 4238 4071
spec 110 4074 892
spec 4239 4234 4240
= 1 4212
mulS 211 5
law 4243
refl 4234
law 4245
subst 4242 4234 4074 4244 4246
mp 4237 4241 4247
mp 4221 4236 4248
= 473 214
imp 4250 89
all 4251
imp 4252 89
= 3351 547
imp 4254 89
all 4255
imp 4256 89
= 4227 548
imp 4258 89
all 4259
imp 4260 89
imp 3316 4261
imp 4257 4262
= 3906 893
imp 4264 89
all 4265
imp 4266 89
* 893 17
+ 4268 1
= 4269 894
imp 4270 89
all 4271
imp 4272 89
imp 108 4273
imp 4267 4274
all 4275
+ 1150 1
= 4277 112
imp 4278 89
all 4279
imp 4280 89
* 1150 17
+ 4282 1
= 4283 148
imp 4284 89
all 4285
imp 4286 89
imp 108 4287
imp 4281 4288
all 4289
all 4290
spec 157 211 892
spec 4291 211 4292
spec 4276 6 4293
spec 4263 1 4294
spec 92 211 892
mp 4253 4295 4296
mp 195 4297 892
mp 4217 4249 4298
mp 4184 4211 4299
= 223 223
spec 4178 17 892
mp 4301 4302 3936
intro 4303
mp 4180 4300 4304
mp 4057 4175 4305
mp 4012 4051 4306
= 223 220
= 3817 1
imp 4309 4026
spec 110 223 892
spec 4310 220 4311
= 1 3791
refl 220
law 4314
subst 4313 220 213 892 4315
subst 4309 213 220 4316 892
mp 4308 4312 4317
mp 4008 4307 4318
mp 4002 4003 4319
intro 4320
imp 187 89
spec 209 1 892
spec 208 5 4323
mp 4322 4324 892
mp 195 4321 4325
intro 4326
dne 4327
intro 4328
intro 4329
intro 4330
gen 4331
gen 4332
gen 4333
gen 4334
gen 4335
gen 4336
mp 233 3996 4337
intro 4338
imp 3798 89
spec 198 1 892
spec 197 5 4341
imp 121 89
imp 4343 3803
spec 189 5 892
spec 4344 1 4345
mp 183 4346 892
mp 187 4342 4347
imp 3600 121
spec 110 5 892
spec 4349 1 4350
subst 3798 1 5 892 3929
mp 104 4351 4352
mp 108 892 4353
intro 4354
mp 4340 4348 4355
intro 4356
gen 4357
gen 4358
mp 210 4339 4359
intro 4360
= 160 17
imp 4362 89
all 4363
imp 4364 89
spec 172 5 892
= 212 17
imp 4367 89
all 4368
imp 4369 89
= 212 5
imp 4371 89
all 4372
imp 4373 89
imp 108 4374
imp 4370 4375
all 4376
spec 125 6 892
spec 4377 1 4378
spec 3318 5 4379
imp 3600 89
imp 4381 3316
imp 121 4382
spec 198 5 892
spec 4383 1 4384
mp 108 4385 892
mp 191 4386 892
mp 195 4380 4387
mp 187 4388 892
mp 4365 4366 4389
intro 4390
dne 4391
intro 4392
intro 4393
gen 4394
gen 4395
mp 203 4361 4396
intro 4397
spec 181 1 892
mp 175 4399 892
= 212 112
imp 4401 89
all 4402
imp 4403 89
spec 4402 1 892
+ 211 5
= 4406 1
= 1 112
= 1 133
refl 135
law 4410
subst 4409 135 17 892 4411
refl 17
law 4413
subst 4408 17 135 4412 4414
= 4406 128
subst 3799 5 176 892 3926
+ 51 3778
+ 112 176
+ 127 6
= 1 4420
= 4420 1
+ 112 329
+ 51 5
+ 127 4424
= 4425 1
+ 51 113
+ 127 5
+ 51 4428
= 4429 329
= 128 3777
spec 15 112 892
spec 4431 1 4432
refl 4427
law 4434
subst 4430 113 3778 4433 4435
+ 127 329
+ 51 128
= 4437 4438
+ 213 8
+ 213 1
+ 5 4441
= 4440 4442
all 4443
spec 34 112 892
spec 4444 51 4445
spec 4439 1 4446
subst 4426 4427 4418 4436 4447
= 4420 128
= 6 1
+ 1 51
spec 15 1 892
spec 14 51 4452
+ 5 51
= 1 4454
= 4454 1
+ 1 0
s 4457
+ 5 0
s 4459
= 4460 176
add0 1
law 4462
refl 4458
law 4464
subst 4461 4457 1 4463 4465
addS 1 0
law 4467
subst 4456 4458 176 4466 4468
refl 4451
law 4470
subst 4455 4451 176 4469 4471
subst 4450 4451 329 4453 4472
refl 4419
law 4474
subst 4449 176 329 4473 4475
subst 4422 4423 4418 4448 4476
subst 4421 4419 4418 4477 4475
+ 51 112
+ 4479 1
+ 51 127
+ 4481 5
= 4482 1
+ 4481 1
= 4484 4438
+ 4424 1
+ 51 8
= 4486 4487
all 4488
spec 23 51 892
spec 4489 112 4490
spec 4485 1 4491
subst 4483 4427 4418 4436 4492
= 4406 13
= 211 1
+ 112 51
spec 4431 51 4432
+ 127 51
= 1 4498
= 4498 1
+ 112 0
s 4501
+ 127 0
s 4503
= 4504 176
add0 112
law 4506
refl 4502
law 4508
subst 4505 4501 112 4507 4509
addS 112 0
law 4511
subst 4500 4502 234 4510 4512
refl 4496
law 4514
subst 4499 4496 234 4513 4515
subst 4495 4496 4479 4497 4516
refl 345
law 4518
subst 4494 234 4479 4517 4519
subst 4407 4480 4418 4493 4520
subst 4407 4418 4419 4478 4521
subst 4416 176 5 4417 4522
subst 4407 135 17 4415 4523
mp 3309 4405 4524
intro 4525
mp 4404 892 4526
intro 4527
gen 4528
mp 179 4400 4529
intro 4530
dne 4531
mp 3312 892 4532
intro 4533
= 112 1
= 112 113
subst 3798 1 0 892 3929
= 1 4501
+ 17 0
add0 17
law 4540
refl 4539
law 4542
subst 4538 4539 17 4541 4543
subst 4536 0 1 4537 4544
subst 4535 25 5 892 4545
mp 37 892 4546
intro 4547
dne 4548
mp 3312 892 4549
intro 4550
mp 175 4534 4551
intro 4552
dne 4553
mp 3312 892 4554
intro 4555
gen 4556
mp 107 892 4557
intro 4558
dne 4559
intro 4560
intro 4561
gen 4562
gen 4563
mp 199 4398 4564
intro 4565
imp 195 89
= 8 159
imp 4568 89
all 4569
imp 4570 89
imp 4567 4571
all 4572
imp 189 4573
all 4574
imp 97 89
= 8 0
imp 4577 89
all 4578
imp 4579 89
imp 4576 4580
all 4581
ind 189
spec 97 1 892
mp 97 892 4584
intro 4585
dne 4586
intro 4587
gen 4588
mp 4582 4583 4589
= 25 234
imp 4591 89
all 4592
imp 4593 89
= 8 211
imp 4595 89
all 4596
imp 4597 89
spec 166 1 892
spec 165 17 4599
= 128 5
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
= 8 127
imp 4606 89
all 4607
imp 4608 89
imp 4605 4609
spec 4610 1 892
= 212 6
imp 4612 89
all 4613
imp 4614 89
imp 4604 4615
spec 166 17 892
spec 4616 1 4617
mp 121 4618 892
subst 4374 176 5 4417 4619
mp 3312 892 4620
intro 4621
mp 4343 4611 4622
mp 3803 4600 4623
subst 4598 176 5 4417 4624
mp 4594 892 4625
intro 4626
gen 4627
mp 179 4400 4628
intro 4629
dne 4630
mp 4571 892 4631
intro 4632
= 8 234
imp 4634 89
all 4635
imp 4636 89
spec 97 6 892
subst 4637 0 1 4537 4638
mp 4571 892 4639
intro 4640
mp 175 4633 4641
intro 4642
dne 4643
intro 4644
gen 4645
intro 4646
gen 4647
mp 4575 4590 4648
mp 190 4566 4649
intro 4650
= 176 0
imp 4652 89
= 6 176
imp 4654 89
all 4655
imp 4656 89
imp 4653 4657
imp 181 4658
all 4659
= 0 0
imp 4661 89
= 0 176
imp 4663 89
all 4664
imp 4665 89
imp 4662 4666
ind 181
refl 0
law 4669
mp 4661 892 4670
intro 4671
dne 4672
intro 4673
mp 4667 4668 4674
= 176 176
spec 4655 1 892
refl 176
law 4678
mp 4676 4677 4679
intro 4680
intro 4681
intro 4682
gen 4683
mp 4660 4675 4684
mp 182 4651 4685
intro 4686
nz 1
law 4688
+ 5 176
= 4690 4459
+ 1 6
= 4692 4457
= 6 0
imp 4693 4694
+ 1 159
= 4696 13
= 159 5
imp 4697 4698
all 4699
spec 46 176 892
spec 4700 0 4701
spec 4695 5 4702
+ 17 6
= 4704 1
+ 159 5
= 4706 1
= 1 4539
add0 5
law 4709
refl 4459
law 4711
subst 4708 4459 5 4710 4712
subst 4707 5 4459 4713 892
+ 51 13
= 1 4706
+ 51 17
+ 4717 5
= 4718 1
+ 51 18
= 4720 329
= 25 42
spec 15 5 892
spec 4722 1 4723
refl 4487
law 4725
subst 4721 8 13 4724 4726
+ 4717 1
+ 51 25
= 4728 4729
spec 4489 5 4490
spec 4730 1 4731
subst 4719 4487 4715 4727 4732
= 4706 13
= 159 1
spec 4722 51 4723
+ 17 51
= 1 4737
= 4737 1
s 4539
= 4740 176
refl 4460
law 4742
subst 4741 4459 5 4710 4743
addS 5 0
law 4745
subst 4739 4460 6 4744 4746
refl 4454
law 4748
subst 4738 4454 6 4747 4749
subst 4735 4454 4424 4736 4750
refl 7
law 4752
subst 4734 6 4424 4751 4753
subst 4707 4486 4715 4733 4754
subst 4716 7 4715 4755 4753
+ 5 329
+ 17 4424
= 4758 1
+ 17 329
= 4760 4729
+ 112 8
+ 5 113
= 4762 4763
all 4764
spec 34 5 892
spec 4765 51 4766
spec 4761 1 4767
subst 4759 4487 4715 4727 4768
= 4704 25
refl 4690
law 4771
subst 4770 176 329 4473 4772
subst 4705 4757 4715 4769 4773
subst 4705 4715 7 4756 4774
subst 4705 7 4459 4714 4775
mp 4691 4703 4776
mp 4652 4689 4777
mp 89 892 4778
intro 4779
gen 4780
mp 170 892 4781
intro 4782
dne 4783
intro 4784
gen 4785
mp 173 4687 4786
intro 4787
= 345 159
imp 4789 89
all 4790
imp 4791 89
spec 4790 1 892
+ 234 5
= 4794 176
= 1 135
refl 25
law 4797
subst 4796 25 5 892 4798
subst 3799 5 25 4799 3926
= 4794 1
+ 51 42
s 25
s 135
= 1 4804
= 4804 1
+ 42 51
+ 5 112
+ 4808 51
= 4809 1
+ 1 4717
= 4757 4487
spec 34 1 892
spec 33 51 4813
spec 4812 17 4814
+ 1 4737
+ 5 4496
= 4817 8
= 113 3778
spec 15 17 892
spec 4819 51 4820
refl 4816
law 4822
subst 4818 4737 4717 4821 4823
+ 4808 1
= 4825 4763
spec 23 1 892
spec 22 17 4827
spec 4826 51 4828
subst 4810 4816 4811 4824 4829
subst 4810 4811 4802 4815 4830
s 42
= 1 4809
+ 42 0
s 4834
+ 4808 0
s 4836
= 4837 176
add0 42
law 4839
refl 4835
law 4841
subst 4838 4834 42 4840 4842
addS 42 0
law 4844
subst 4810 4835 4832 4843 4845
refl 4807
law 4847
subst 4833 4807 4832 4846 4848
= 4804 176
spec 4819 1 4820
refl 4803
law 4852
subst 4850 25 42 4851 4853
subst 4806 4832 4807 4849 4854
subst 4806 4807 4802 4831 4855
subst 4805 4803 4802 4856 4853
+ 4479 5
= 4858 1
+ 51 135
= 4860 329
refl 4729
law 4862
subst 4861 25 42 4851 4863
= 4480 4427
spec 4489 17 4490
spec 4865 1 4866
subst 4859 4729 4802 4864 4867
= 4794 13
= 234 1
= 1 4496
= 4496 1
= 4502 176
refl 4740
law 4874
subst 4873 4539 17 4541 4875
addS 17 0
law 4877
subst 4872 4740 159 4876 4878
refl 4737
law 4880
subst 4871 4737 159 4879 4881
subst 4870 4737 4717 4821 4882
refl 160
law 4884
subst 4869 159 4717 4883 4885
subst 4801 4728 4802 4868 4886
subst 4801 4802 4803 4857 4887
subst 4795 25 5 4800 4888
mp 161 4793 4889
intro 4890
mp 4792 892 4891
intro 4892
gen 4893
mp 107 892 4894
intro 4895
dne 4896
intro 4897
gen 4898
gen 4899
mp 167 4788 4900
intro 4901
* 213 112
+ 4903 1
= 4904 146
imp 4905 89
all 4906
imp 4907 89
* 546 127
+ 4909 1
= 4910 4903
imp 4911 89
all 4912
imp 4913 89
* 5 112
* 127 1
+ 4915 4916
+ 4903 4917
= 4918 146
spec 4912 4917 892
* 17 127
+ 4921 64
+ 4909 4922
* 1 112
= 4923 4924
+ 213 5
+ 546 17
= 1 4927
refl 4926
law 4929
subst 4928 4926 127 892 4930
subst 3743 127 4926 4931 3745
* 4927 5
+ 4921 4933
+ 4909 4934
* 4927 1
= 4935 4936
= 1 4428
refl 113
law 4939
subst 4938 113 17 892 4940
subst 4408 17 113 4941 4414
= 4935 1
* 1 213
* 112 213
+ 4915 4945
+ 4944 4946
+ 64 4947
* 4926 113
* 4927 4428
= 1 4950
= 4950 1
+ 5 213
* 4953 3778
+ 17 546
+ 5 127
* 4955 4956
= 4957 1
+ 64 4915
+ 4944 4945
+ 4959 4960
* 5 17
+ 4962 4921
* 5 546
* 127 546
+ 4964 4965
+ 4963 4966
= 4967 1
+ 4915 4960
+ 64 4969
+ 4921 4966
+ 4962 4971
+ 4962 1
= 4972 4973
+ 4964 1
+ 4921 4975
+ 4921 1
+ 4964 4977
= 4976 4978
+ 4945 8
+ 4945 1
+ 5 4981
= 4980 4982
all 4983
spec 34 4915 892
spec 4984 4944 4985
spec 4979 4945 4986
refl 4970
law 4988
subst 4974 4969 4947 4987 4989
+ 4963 1
+ 4962 4977
= 4991 4992
* 17 112
+ 4994 5
+ 4995 1
+ 4994 8
= 4996 4997
all 4998
spec 23 64 892
spec 4999 4915 5000
spec 4993 4960 5001
subst 4968 4970 4948 4990 5002
* 5 3778
* 213 3778
+ 5004 5005
* 17 4956
* 546 4956
+ 5007 5008
= 5009 1
+ 4959 5005
+ 4963 5008
= 5012 4991
= 5008 1
* 213 1
+ 5015 4903
* 546 5
+ 5017 4909
= 5018 1
+ 4944 4903
+ 4964 4909
= 5021 4975
* 546 1
* 1 546
= 5023 5024
spec 66 213 892
spec 5025 112 5026
refl 5020
law 5028
subst 5022 4903 4945 5027 5029
+ 1 4909
= 5018 5031
spec 5025 1 5026
refl 5016
law 5034
subst 5032 5015 4944 5033 5035
subst 5019 5020 4960 5030 5036
* 546 8
+ 5017 5023
= 5038 5039
* 575 8
* 575 5
* 575 1
+ 5042 5043
= 5041 5044
all 5045
spec 74 213 892
spec 5046 1 5047
spec 5040 112 5048
subst 5014 5016 4960 5037 5049
refl 5011
law 5051
subst 5013 5005 4960 5050 5052
+ 1 5008
= 5009 5054
= 5007 1
+ 59 4915
+ 69 4921
+ 1 4921
= 5058 5059
* 1 17
= 70 5061
spec 66 5 892
spec 5062 1 5063
refl 5057
law 5065
subst 5060 59 64 5064 5066
* 112 8
* 112 1
+ 148 5069
= 5068 5070
all 5071
spec 74 5 892
spec 5072 1 5073
spec 72 112 5074
subst 5056 5057 4959 5067 5075
refl 5006
law 5077
subst 5055 5004 4959 5076 5078
subst 5010 5011 4961 5053 5079
* 4955 1
+ 70 5023
= 5081 5082
* 135 1
+ 5069 59
= 5084 5085
all 5086
spec 80 5 892
spec 5087 213 5088
spec 5083 3778 5089
subst 4958 5006 4961 5080 5090
subst 4958 4961 4948 5003 5091
* 4953 113
* 4955 4428
= 5094 5081
refl 5093
law 5096
subst 5095 113 3778 4433 5097
* 1 4428
= 4950 5099
+ 546 1
+ 1 546
= 5101 5102
spec 15 213 892
spec 5103 5 5104
refl 4949
law 5106
subst 5100 4926 4953 5105 5107
subst 4952 5093 4954 5098 5108
subst 4952 4954 4948 5092 5109
subst 4951 4949 4948 5110 5107
+ 4944 4915
+ 64 5112
+ 4945 5113
+ 4964 4921
+ 4962 5115
+ 4965 5116
= 5117 1
+ 4945 5112
+ 64 5119
+ 4965 5115
+ 4962 5121
= 5122 4973
= 5121 1
+ 4945 4915
+ 4944 5125
+ 4965 4921
+ 4964 5127
= 5128 4975
+ 4965 1
+ 1 4965
= 5130 5131
spec 15 4945 892
spec 5132 4915 5133
refl 5126
law 5135
subst 5129 5125 4946 5134 5136
+ 4965 4975
+ 4964 5130
= 5138 5139
* 213 575
+ 5141 8
+ 5141 1
+ 5 5143
= 5142 5144
all 5145
spec 34 4945 892
spec 5146 4944 5147
spec 5140 4915 5148
subst 5124 5126 4947 5137 5149
refl 5120
law 5151
subst 5123 5119 4947 5150 5152
+ 4965 4973
+ 4962 5130
= 5154 5155
spec 5146 64 5147
spec 5156 5112 5157
subst 5118 5120 4948 5153 5158
* 4926 1
+ 4915 5160
+ 4945 5161
+ 4965 4934
= 5163 5130
= 4934 1
+ 64 4944
+ 4915 5166
+ 4962 4964
+ 4921 5168
= 5169 1
+ 4915 4944
+ 64 5171
+ 4921 4964
+ 4962 5173
= 5174 4973
= 4977 5059
spec 15 4915 892
spec 5176 4944 5177
refl 5172
law 5179
subst 5175 5171 5112 5178 5180
+ 4921 4973
= 5182 4992
spec 4984 64 4985
spec 5183 4944 5184
subst 5170 5172 5113 5181 5185
= 4934 4977
= 4933 1
* 4953 1
* 4955 5
= 5190 1
+ 59 5015
+ 69 5017
= 5193 1
+ 64 5015
+ 4962 5017
= 5196 4973
refl 5195
law 5198
subst 5197 5015 4944 5033 5199
+ 1 5017
= 5193 5201
refl 5192
law 5203
subst 5202 59 64 5064 5204
subst 5194 5195 5166 5200 5205
spec 5083 1 5089
subst 5191 5192 5166 5206 5207
= 4933 64
refl 5160
law 5210
subst 5209 4926 4953 5105 5211
subst 5188 5189 5166 5208 5212
refl 5161
law 5214
subst 5187 5160 5166 5213 5215
subst 5165 5167 5113 5186 5216
refl 5162
law 5218
subst 5164 5161 5113 5217 5219
+ 1 4934
= 4935 5221
+ 4903 5161
refl 5223
law 5224
subst 5222 4903 4945 5027 5225
subst 4943 5162 5114 5220 5226
subst 4943 5114 4948 5159 5227
subst 4943 4948 4949 5111 5228
subst 4937 113 17 4942 5229
subst 4925 4926 127 4932 5230
mp 4919 4920 5231
intro 5232
mp 4914 892 5233
intro 5234
gen 5235
mp 116 892 5236
intro 5237
dne 5238
mp 4908 892 5239
intro 5240
gen 5241
mp 131 892 5242
intro 5243
dne 5244
intro 5245
intro 5246
gen 5247
gen 5248
gen 5249
gen 5250
mp 158 4902 5251
intro 5252
+ 213 112
+ 5254 1
= 5255 133
imp 5256 89
all 5257
imp 5258 89
+ 546 127
+ 5260 1
= 5261 5254
imp 5262 89
all 5263
imp 5264 89
+ 5254 8
= 5266 133
spec 5263 8 892
+ 5260 18
= 5269 3778
+ 4927 1
= 5269 5271
= 5269 1
+ 112 213
+ 5 5274
+ 1 5275
+ 4926 113
+ 4927 4428
= 1 5278
= 5278 1
+ 4953 3778
+ 4955 4956
= 5282 1
+ 1 5274
+ 5 5284
spec 4765 1 4766
spec 32 5274 5286
+ 213 3778
+ 5 5288
+ 546 4956
+ 17 5290
= 5291 25
= 5290 1
+ 1 5254
+ 5 5260
= 5295 8
spec 5103 112 5104
refl 5294
law 5298
subst 5296 5254 5274 5297 5299
+ 546 8
+ 5 5101
= 5301 5302
+ 575 8
+ 5 3298
= 5304 5305
all 5306
spec 34 213 892
spec 5307 1 5308
spec 5303 112 5309
subst 5293 5294 5284 5300 5310
refl 5289
law 5312
subst 5292 5288 5284 5311 5313
+ 4955 1
+ 17 5101
= 5315 5316
+ 135 1
= 5318 4762
all 5319
spec 23 5 892
spec 5320 213 5321
spec 5317 3778 5322
subst 5283 5289 5285 5314 5323
subst 5283 5285 5276 5287 5324
+ 4953 113
+ 4955 4428
= 5327 5315
refl 5326
law 5329
subst 5328 113 3778 4433 5330
+ 1 4428
= 5278 5332
refl 5277
law 5334
subst 5333 4926 4953 5105 5335
subst 5280 5326 5281 5331 5336
subst 5280 5281 5276 5325 5337
subst 5279 5277 5276 5338 5335
+ 5274 13
+ 127 546
+ 5 17
+ 5341 5342
= 5343 1
+ 1 4953
+ 112 5345
+ 5 4955
+ 127 5347
= 5348 1
+ 112 4953
+ 1 5350
+ 127 4955
+ 5 5352
= 5353 8
+ 127 25
+ 17 128
= 5355 5356
spec 4444 5 4445
spec 5357 213 5358
refl 5351
law 5360
subst 5354 5350 5275 5359 5361
+ 127 8
+ 5 128
= 5363 5364
spec 4444 1 4445
spec 5365 4953 5366
subst 5349 5351 5276 5362 5367
+ 213 13
+ 112 5369
+ 546 5342
+ 127 5371
= 5372 128
= 5371 1
+ 1 4926
+ 5 4927
= 5376 8
refl 5375
law 5378
subst 5377 4926 4953 5105 5379
spec 5303 5 5309
subst 5374 5375 5345 5380 5381
refl 5370
law 5383
subst 5373 5369 5345 5382 5384
+ 5341 1
+ 127 5101
= 5386 5387
+ 4926 1
= 5389 4440
all 5390
spec 23 112 892
spec 5391 213 5392
spec 5388 13 5393
subst 5344 5370 5346 5385 5394
subst 5344 5346 5276 5368 5395
+ 5274 8
+ 5341 18
= 5398 5386
refl 5397
law 5400
subst 5399 8 13 4724 5401
+ 1 18
= 5269 5403
refl 5266
law 5405
subst 5404 5254 5274 5297 5406
subst 5273 5397 5340 5402 5407
subst 5273 5340 5276 5396 5408
subst 5273 5276 5277 5339 5409
subst 5272 113 17 4942 5410
subst 5270 4926 127 4932 5411
mp 5267 5268 5412
intro 5413
mp 5265 892 5414
intro 5415
gen 5416
mp 116 892 5417
intro 5418
dne 5419
mp 5259 892 5420
intro 5421
gen 5422
mp 131 892 5423
intro 5424
dne 5425
intro 5426
intro 5427
gen 5428
gen 5429
gen 5430
gen 5431
mp 145 5253 5432
intro 5433
= 128 17
imp 5435 89
all 5436
imp 5437 89
= 4441 112
imp 5439 89
all 5440
imp 5441 89
= 5363 17
spec 5440 8 892
+ 213 18
= 5445 1
= 5445 13
= 1 127
+ 213 17
= 1 5449
refl 4428
law 5451
subst 5450 4428 112 892 5452
refl 112
law 5454
subst 5448 112 4428 5453 5455
+ 1 4956
+ 4428 1
+ 5449 5
= 1 5459
= 5459 1
+ 4956 1
+ 17 213
+ 5463 5
= 5464 1
+ 5 3777
spec 32 127 5286
+ 17 4926
= 5468 25
= 4441 3782
spec 15 127 892
spec 5470 1 5471
refl 5364
law 5473
subst 5469 128 3777 5472 5474
+ 5463 1
+ 17 4441
= 5476 5477
spec 5320 127 5321
spec 5478 1 5479
subst 5465 5364 5466 5475 5480
subst 5465 5466 5457 5467 5481
= 5459 13
spec 5470 5 5471
refl 5458
law 5485
subst 5483 4428 4956 5484 5486
subst 5461 5462 5457 5482 5487
subst 5460 5458 5457 5488 5486
+ 127 13
+ 213 5342
= 5491 1
+ 5 5449
= 5493 8
refl 5332
law 5495
subst 5494 4428 4956 5484 5496
all 5303
spec 34 127 892
spec 5498 1 5499
spec 4443 5 5500
subst 5492 5332 5457 5497 5501
= 5445 4441
refl 5363
law 5504
subst 5503 8 13 4724 5505
subst 5446 5490 5457 5502 5506
subst 5446 5457 5458 5489 5507
subst 5447 4428 112 5456 5508
subst 5446 113 17 4942 5509
mp 5443 5444 5510
intro 5511
mp 5442 892 5512
intro 5513
gen 5514
mp 116 892 5515
intro 5516
dne 5517
mp 5438 892 5518
intro 5519
gen 5520
mp 116 892 5521
intro 5522
dne 5523
intro 5524
intro 5525
gen 5526
gen 5527
gen 5528
mp 126 5434 5529
intro 5530
= 4459 1
spec 106 0 892
= 4539 1
subst 5534 5 1 892 4710
mp 5532 5533 5535
intro 5536
intro 5537
gen 5538
gen 5539
mp 111 5531 5540
intro 5541
= 4451 176
spec 100 51 892
= 1 6
subst 5545 176 329 4473 4679
subst 4456 329 176 5546 4453
mp 5543 5544 5547
intro 5548
gen 5549
mp 103 5542 5550
intro 5551
spec 95 1 892
spec 3 1 892
mp 3 5553 5554
intro 5555
gen 5556
mp 98 5552 5557
intro 5558
= 4457 1
spec 90 0 892
mp 5560 5561 4463
intro 5562
gen 5563
mp 93 5559 5564
intro 5565
* 69 176
* 5 176
* 17 5568
= 5567 5569
imp 84 5570
all 5571
* 59 0
* 1 0
* 5 5574
= 5573 5575
ind 84
* 69 0
= 5578 1
= 0 1
* 5 0
* 17 0
= 5582 70
= 1 5581
mul0 1
law 5585
refl 5574
law 5587
subst 5584 5574 0 5586 5588
refl 5581
law 5590
subst 5583 0 5574 5589 5591
= 1 5582
mul0 5
law 5594
subst 5593 5581 0 5595 5591
subst 5580 5581 5575 5592 5596
mul0 59
law 5598
subst 5579 0 5575 5597 5599
mp 5576 5577 5600
* 784 6
= 5602 1
+ 82 69
+ 785 784
= 5605 1
+ 83 69
* 112 69
+ 5608 784
= 5609 1
+ 59 5
* 17 5611
+ 69 17
* 112 5613
= 5614 5069
* 17 6
= 1 5616
mulS 5 1
law 5618
refl 5568
law 5620
subst 5617 5568 5611 5619 5621
refl 5612
law 5623
subst 5615 5611 5568 5622 5624
= 1 5614
+ 69 1
* 112 5627
+ 5608 5069
= 5628 5629
* 127 8
* 127 5
+ 5632 4916
= 5631 5633
all 5634
spec 74 17 892
spec 5635 59 5636
spec 5630 5 5637
subst 5626 5612 5607 5638 5624
subst 5610 5612 5569 5625 5639
+ 1 784
= 5605 5641
refl 5604
law 5643
subst 5642 82 83 892 5644
subst 5606 5607 5569 5640 5645
mulS 69 1
law 5647
subst 5603 5604 5569 5646 5648
intro 5649
gen 5650
mp 5572 5601 5651
gen 5652
gen 5653
mp 87 5566 5654
intro 5655
+ 112 17
* 5657 5
= 5658 1
* 1 18
* 5 5657
= 5661 1
+ 5061 64
+ 4915 4962
= 5664 1
+ 70 64
+ 148 4962
+ 148 1
= 5667 5668
spec 66 1 892
spec 65 5 5670
refl 5666
law 5672
subst 5669 64 59 5671 5673
+ 1 4962
= 5664 5675
spec 65 17 5670
refl 5663
law 5678
subst 5676 5061 70 5677 5679
subst 5665 5666 77 5674 5680
* 5 113
+ 4915 59
= 5682 5683
spec 74 1 892
spec 73 17 5685
spec 5684 5 5686
subst 5662 5663 77 5681 5687
* 5657 1
* 1 5657
= 5689 5690
spec 66 18 892
spec 5691 1 5692
subst 5659 5660 77 5688 5693
gen 5694
gen 5695
gen 5696
mp 81 5656 5697
intro 5698
* 17 4690
* 17 176
+ 69 5701
= 5700 5702
imp 72 5703
all 5704
* 5 4457
+ 59 5581
= 5706 5707
ind 72
* 17 4459
= 5710 1
= 69 1
+ 59 0
+ 69 0
= 5714 5627
refl 5713
law 5716
subst 5715 0 5581 5596 5717
= 1 5714
add0 59
law 5720
subst 5719 5713 59 5721 5717
subst 5712 5713 5707 5718 5722
= 5710 70
refl 5706
law 5725
subst 5724 4457 1 4463 5726
subst 5711 59 5707 5723 5727
mp 5708 5709 5728
* 112 4704
= 5730 1
* 17 9
* 112 824
= 5733 1
+ 68 17
* 112 18
+ 5736 112
= 5737 1
+ 71 17
+ 784 148
+ 5740 112
= 5741 1
+ 70 17
+ 69 5743
+ 148 112
+ 784 5745
+ 784 1
= 5746 5747
* 112 6
= 1 5749
mulS 17 1
law 5751
refl 5701
law 5753
subst 5750 5701 5743 5752 5754
refl 5744
law 5756
subst 5748 5743 5701 5755 5757
+ 5740 1
+ 784 5668
= 5759 5760
* 127 112
+ 5762 5
+ 5763 1
+ 5762 8
= 5764 5765
all 5766
spec 23 69 892
spec 5767 70 5768
spec 5761 17 5769
subst 5742 5744 5702 5758 5770
= 5737 3778
refl 5735
law 5773
subst 5772 68 71 892 5774
subst 5738 5739 5702 5771 5775
mulS 17 8
law 5777
subst 5734 5735 5702 5776 5778
= 5730 5069
addS 5 1
law 5781
refl 5700
law 5783
subst 5780 4690 9 5782 5784
subst 5731 5732 5702 5779 5785
intro 5786
gen 5787
mp 5705 5729 5788
gen 5789
gen 5790
mp 75 5699 5791
intro 5792
* 176 5
= 5568 5794
imp 65 5795
all 5796
= 5574 48
ind 65
= 5581 1
* 0 5
= 1 5801
spec 49 1 892
refl 48
law 5804
subst 5802 48 0 5803 5805
subst 5800 0 48 5806 5586
mp 5798 5799 5807
= 5616 1
= 5613 1
+ 64 5
* 6 17
= 1 5812
spec 62 1 892
spec 61 5 5814
refl 5794
law 5816
subst 5813 5794 5811 5815 5817
= 5613 42
refl 5611
law 5820
subst 5819 59 64 892 5821
subst 5810 5811 5794 5818 5822
subst 5809 5611 5794 5823 5619
intro 5824
gen 5825
mp 5797 5808 5826
gen 5827
mp 67 5793 5828
intro 5829
* 6 176
+ 5568 176
= 5831 5832
imp 61 5833
all 5834
* 176 0
+ 5574 0
= 5836 5837
ind 61
* 6 0
= 5840 1
+ 5581 0
= 1 5842
add0 5574
law 5844
refl 5837
law 5846
subst 5843 5837 5574 5845 5847
subst 5580 5574 5837 5848 5589
mul0 176
law 5850
subst 5841 0 5837 5849 5851
mp 5838 5839 5852
* 159 6
= 5854 1
+ 58 6
+ 450 159
= 5857 1
+ 60 6
+ 69 5
+ 5860 159
= 5861 1
+ 60 5
s 5863
+ 5860 17
s 5865
= 5866 1
+ 5611 1
s 5868
+ 5613 5
s 5870
= 5871 1
+ 5611 176
+ 5613 6
= 5874 4692
refl 5873
law 5876
subst 5875 5611 5568 5622 5877
= 1 5874
addS 5611 1
law 5880
subst 5879 5873 5869 5881 5877
subst 5872 5873 5832 5878 5882
= 5866 176
+ 5860 1
+ 5627 5
= 5885 5886
+ 784 5
+ 5888 1
+ 5747 5
= 5889 5890
all 5891
spec 29 59 892
spec 5892 1 5893
spec 5887 5 5894
refl 5864
law 5896
subst 5884 5863 5868 5895 5897
subst 5867 5869 5832 5883 5898
addS 60 5
law 5900
subst 5862 5864 5832 5899 5901
= 5857 4696
refl 5856
law 5904
subst 5903 58 60 892 5905
subst 5858 5859 5832 5902 5906
mulS 6 1
law 5908
subst 5855 5856 5832 5907 5909
intro 5910
gen 5911
mp 5835 5853 5912
gen 5913
mp 63 5830 5914
intro 5915
* 51 176
= 5917 176
imp 56 5918
all 5919
* 51 0
= 5921 0
ind 56
mul0 51
law 5924
mp 5922 5923 5925
* 51 6
= 5927 1
+ 55 51
+ 330 51
= 5930 1
+ 55 0
s 5932
+ 330 0
s 5934
= 5935 1
s 55
= 331 176
refl 5937
law 5939
subst 5938 55 1 892 5940
= 5935 176
add0 55
law 5943
refl 5933
law 5945
subst 5942 5932 55 5944 5946
subst 5936 5937 176 5941 5947
addS 55 0
law 5949
subst 5931 5933 176 5948 5950
mulS 51 1
law 5952
subst 5928 5929 176 5951 5953
intro 5954
gen 5955
mp 5920 5926 5956
mp 57 5916 5957
intro 5958
* 5 51
= 5960 1
+ 5574 1
+ 5581 5
= 5963 1
= 5963 13
refl 5962
law 5966
subst 5965 5574 0 5586 5967
subst 5964 2 1 5554 5968
mulS 1 0
law 5970
subst 5961 5962 1 5969 5971
gen 5972
mp 54 5959 5973
intro 5974
* 0 176
= 5976 0
imp 49 5977
all 5978
* 0 0
= 5980 0
ind 49
mul0 0
law 5983
mp 5981 5982 5984
* 0 6
= 5986 1
+ 48 0
+ 5801 0
= 5989 1
add0 48
law 5991
subst 5990 48 0 892 5992
mulS 0 1
law 5994
subst 5987 5988 0 5993 5995
intro 5996
gen 5997
mp 5979 5985 5998
mp 50 5975 5999
intro 6000
= 113 25
imp 6002 3774
= 128 8
= 127 5
imp 6004 6005
all 6006
spec 40 17 892
spec 6007 5 6008
spec 6003 1 6009
= 135 1
= 4808 1
spec 14 5 4452
subst 6012 13 8 6013 892
subst 6011 42 8 6014 4851
mp 36 6010 6015
intro 6016
gen 6017
gen 6018
gen 6019
mp 47 6001 6020
intro 6021
+ 17 176
= 6023 4690
imp 6024 37
imp 38 6025
all 6026
= 4459 4457
imp 6028 104
ind 38
subst 5534 4457 1 4463 892
subst 3600 4459 1 6031 4713
intro 6032
mp 6029 6030 6033
= 4803 9
inj 25 8
law 6036
+ 112 6
= 6038 1
subst 6039 4690 9 5782 892
= 1 6038
addS 17 1
law 6042
refl 6023
law 6044
subst 6041 6023 4803 6043 6045
subst 4806 6023 9 6040 6046
mp 6035 6037 6047
mp 36 892 6048
intro 6049
intro 6050
gen 6051
mp 6027 6034 6052
gen 6053
gen 6054
mp 41 6022 6055
intro 6056
+ 112 18
= 6058 1
+ 5657 5
= 6060 1
+ 5342 1
+ 17 112
+ 6063 1
+ 17 113
= 6064 6065
spec 5320 17 5321
spec 6066 1 6067
= 6060 13
spec 4819 5 4820
refl 19
law 6071
subst 6069 18 5342 6070 6072
subst 6061 6062 31 6068 6073
= 1 6060
+ 5657 1
+ 112 25
= 6076 6077
= 5458 5363
all 6079
spec 23 17 892
spec 6080 5 6081
spec 6078 1 6082
subst 6075 19 20 6083 6072
subst 6059 19 31 6074 6084
gen 6085
gen 6086
gen 6087
mp 35 6057 6088
intro 6089
+ 17 13
+ 135 17
= 1 6092
spec 6080 1 6081
spec 5319 5 6094
refl 26
law 6096
subst 6093 26 6091 6095 6097
= 6058 113
refl 20
law 6100
subst 6099 8 13 4724 6101
subst 6059 6091 26 6098 6102
subst 6061 20 26 6103 6083
gen 6104
gen 6105
gen 6106
mp 30 6090 6107
intro 6108
+ 18 176
+ 17 4690
= 6110 6111
imp 21 6112
all 6113
+ 8 0
+ 5 4457
= 6115 6116
ind 21
+ 18 0
= 6119 1
= 18 25
= 1 4459
refl 4457
law 6123
subst 6122 4457 1 4463 6124
refl 8
law 6126
subst 6121 1 4457 6125 6127
add0 8
law 6129
subst 6120 8 6116 6128 6130
mp 6117 6118 6131
+ 5657 6
= 6133 1
s 19
s 6060
= 6136 1
s 20
s 6058
= 6139 1
+ 17 9
+ 112 824
= 6142 113
= 1 4704
subst 6144 4690 9 5782 4772
refl 6141
law 6146
subst 6143 9 4690 6145 6147
= 1 6142
addS 17 8
law 6150
subst 6149 6141 6138 6151 6147
subst 6140 6141 6111 6148 6152
= 6136 176
refl 6135
law 6155
subst 6154 19 20 892 6156
subst 6137 6138 6111 6153 6157
addS 18 1
law 6159
subst 6134 6135 6111 6158 6160
intro 6161
gen 6162
mp 6114 6132 6163
gen 6164
gen 6165
mp 24 6109 6166
intro 6167
+ 176 5
= 4690 6169
imp 14 6170
all 6171
= 4457 2
ind 14
+ 0 5
= 1 6175
refl 2
law 6177
subst 6176 2 1 5554 6178
subst 5532 1 2 6179 4463
mp 6173 6174 6180
= 824 1
s 13
+ 6 17
= 1 6184
spec 11 1 892
spec 10 5 6186
refl 6169
law 6188
subst 6185 6169 6183 6187 6189
= 824 176
refl 9
law 6192
subst 6191 8 13 892 6193
subst 6182 6183 6169 6190 6194
subst 4705 9 6169 6195 5782
intro 6196
gen 6197
mp 6172 6181 6198
gen 6199
mp 16 6168 6200
intro 6201
+ 6 176
s 4690
= 6203 6204
imp 10 6205
all 6206
+ 176 0
= 6208 4458
ind 10
+ 6 0
= 6211 1
subst 4654 1 4457 6125 4679
add0 176
law 6214
subst 6212 176 4458 6213 6215
mp 6209 6210 6216
+ 159 6
= 6218 1
s 7
s 4706
= 6221 1
s 9
s 824
= 6224 176
refl 6223
law 6226
subst 6225 9 4690 6145 6227
= 6221 176
refl 6220
law 6230
subst 6229 7 9 892 6231
subst 6222 6223 6204 6228 6232
addS 6 1
law 6234
subst 6219 6220 6204 6233 6235
intro 6236
gen 6237
mp 6207 6217 6238
gen 6239
mp 12 6202 6240
intro 6241
+ 0 176
= 6243 176
imp 3 6244
all 6245
+ 0 0
= 6247 0
ind 3
add0 0
law 6250
mp 6248 6249 6251
+ 0 6
= 6253 1
s 2
s 6175
= 6256 176
refl 6255
law 6258
subst 6257 2 1 892 6259
addS 0 1
law 6261
subst 6254 6255 176 6260 6262
intro 6263
gen 6264
mp 6246 6252 6265
mp 4 6242 6266"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ n5)) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n4) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (n9 + n14)) + n17) = n2) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, ((((((((∀ n22 : Nat, (((n9 + n22) = n2) → False)) → False) → ((n9 + n17) = n2)) → ((((∀ n22 : Nat, (((n2 + n22) = n9) → False)) → False) → (n17 = 0)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n2) + n22) = n9) → False)) → False) → (n18 = 0)) → ((((∀ n22 : Nat, (((n9 + n22) = n2) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n9 + n22) = n2) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n2) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n9) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n9) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n18) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = n14) → False)) → False) → (n19 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = n17) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = n17) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n19) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n14) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ (n25 * n3)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n14) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n14) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n9) * n1))) + n21)) → False)) → False) → False)) → False) → ((n16 = (((n18 * n19) * n20) * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n17 : Nat, ((((Nat.succ (n9 + n14)) + n17) = n2) → False)) → False) → False) → (n16 = 0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n7)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n5) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n13)) → False)) → False) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n4) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (n11 + n16)) + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, ((((((((∀ n24 : Nat, (((n11 + n24) = n2) → False)) → False) → ((n11 + n19) = n2)) → ((((∀ n24 : Nat, (((n2 + n24) = n11) → False)) → False) → (n19 = 0)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ n2) + n24) = n11) → False)) → False) → (n20 = 0)) → ((((∀ n24 : Nat, (((n11 + n24) = n2) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n11 + n24) = n2) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n2) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n2) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n2) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n11) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n11) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n11) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n20) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = n16) → False)) → False) → (n21 = 0)) → ((((∀ n24 : Nat, (((n16 + n24) = n19) → False)) → False) → ((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((∀ n27 : Nat, (((((n16 + n24) = n19) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n19) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n19) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n19) * n29))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n16) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n16) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n16) * n29))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n28 : Nat, (((∀ n29 : Nat, (((((((∀ n30 : Nat, ((((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, (∀ n31 : Nat, (((∀ n32 : Nat, ((((Nat.succ n30) + n32) = n24) → False)) → False) → (((((∀ n32 : Nat, ((((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, ((((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) → False)) → False) → (((∀ n32 : Nat, ((n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))) → False)) → False) → False)) → False))))) → (((((∀ n30 : Nat, ((((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29))) → False)) → False) → (((∀ n30 : Nat, ((n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n26 * n27) * n21) = n25) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n16) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ (n27 * n3)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n16) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n16) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n24 : Nat, ((n0 = ((n24 * (Nat.succ ((Nat.succ n11) * n1))) + n23)) → False)) → False) → False)) → False) → ((n18 = (((n20 * n21) * n22) * n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n19 : Nat, ((((Nat.succ (n11 + n16)) + n19) = n2) → False)) → False) → False) → (n18 = 0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n19 : Nat, ((n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n4) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ (n5 + n11)) + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, ((((((((∀ n19 : Nat, (((n5 + n19) = n2) → False)) → False) → ((n5 + n14) = n2)) → ((((∀ n19 : Nat, (((n2 + n19) = n5) → False)) → False) → (n14 = 0)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n2) + n19) = n5) → False)) → False) → (n15 = 0)) → ((((∀ n19 : Nat, (((n5 + n19) = n2) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n5 + n19) = n2) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n2) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n2) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n2) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n5) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n5) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n5) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n15) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = n11) → False)) → False) → (n16 = 0)) → ((((∀ n19 : Nat, (((n11 + n19) = n14) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n11 + n19) = n14) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n14) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n14) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n11) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n16) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n11) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ (n22 * n3)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n11) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n5) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n5) * n1))) + n18)) → False)) → False) → False)) → False) → ((n13 = (((n15 * n16) * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n14 : Nat, ((((Nat.succ (n5 + n11)) + n14) = n2) → False)) → False) → False) → (n13 = 0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n6 = (n7 + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ n5))) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n4) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n4) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n4)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ (n9 + n14)) + n17) = n2)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, ((n9 + n22) = n2)) → ((n9 + n17) = n2)) ∧ ((∃ n22 : Nat, ((n2 + n22) = n9)) → (n17 = 0))) ∧ ((((∃ n22 : Nat, (((Nat.succ n2) + n22) = n9)) → (n18 = 0)) ∧ ((∃ n22 : Nat, ((n9 + n22) = n2)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n9 + n22) = n2) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n2)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n9)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n9) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n9) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n18) = n23))))))))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n17) + n22) = n14)) → (n19 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = n17)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = n17) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n19) = n23))))))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n14)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ (n25 * n3)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n3))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n14) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n14) * n23))) + n20)))))))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n9) * n1))) + n21)))) ∧ (n16 = (((n18 * n19) * n20) * n21))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n9 + n14)) + n17) = n2)) → False) → (n16 = 0))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n7)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n5)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ 0) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + 0)))) ∧ (((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n13)))) ∧ (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n4)) → (∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) ∧ ((((∃ n19 : Nat, (((Nat.succ (n11 + n16)) + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, ((((∃ n24 : Nat, ((n11 + n24) = n2)) → ((n11 + n19) = n2)) ∧ ((∃ n24 : Nat, ((n2 + n24) = n11)) → (n19 = 0))) ∧ ((((∃ n24 : Nat, (((Nat.succ n2) + n24) = n11)) → (n20 = 0)) ∧ ((∃ n24 : Nat, ((n11 + n24) = n2)) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n11 + n24) = n2) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n2)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n2) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n2) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n11)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n11) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n11) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n20) = n25))))))))))) ∧ ((((∃ n24 : Nat, (((Nat.succ n19) + n24) = n16)) → (n21 = 0)) ∧ ((∃ n24 : Nat, ((n16 + n24) = n19)) → (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (∃ n27 : Nat, (((n16 + n24) = n19) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n19)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n25) + n30) = (Nat.succ ((Nat.succ n19) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n19) * n29))) + n25)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n16)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n26) + n30) = (Nat.succ ((Nat.succ n16) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n16) * n29))) + n26)))))))) ∧ ((∃ n28 : Nat, (∃ n29 : Nat, (((∃ n30 : Nat, (((Nat.succ (Nat.succ 0)) + n30) = (Nat.succ ((Nat.succ 0) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ 0) * n29))) + (Nat.succ 0))))) ∧ ((∀ n30 : Nat, (∀ n31 : Nat, ((∃ n32 : Nat, (((Nat.succ n30) + n32) = n24)) → (((∃ n32 : Nat, (((Nat.succ n31) + n32) = (Nat.succ ((Nat.succ n30) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ n30) * n29))) + n31)))) → ((∃ n32 : Nat, (((Nat.succ ((Nat.succ n30) * n31)) + n32) = (Nat.succ ((Nat.succ (Nat.succ n30)) * n29)))) ∧ (∃ n32 : Nat, (n28 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n30)) * n29))) + ((Nat.succ n30) * n31))))))))) ∧ ((∃ n30 : Nat, (((Nat.succ n27) + n30) = (Nat.succ ((Nat.succ n24) * n29)))) ∧ (∃ n30 : Nat, (n28 = ((n30 * (Nat.succ ((Nat.succ n24) * n29))) + n27)))))))) ∧ (((n26 * n27) * n21) = n25))))))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n16)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ (n27 * n3)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + (n27 * n3))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n16) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n16) * n25))) + n22)))))))) ∧ (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n24 : Nat, (n0 = ((n24 * (Nat.succ ((Nat.succ n11) * n1))) + n23)))) ∧ (n18 = (((n20 * n21) * n22) * n23))))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ (n11 + n16)) + n19) = n2)) → False) → (n18 = 0))) ∧ ((∃ n19 : Nat, (((Nat.succ (n17 + n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n19 : Nat, (n14 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 + n18))))))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n4) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n4) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n4)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ (n5 + n11)) + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((((∃ n19 : Nat, ((n5 + n19) = n2)) → ((n5 + n14) = n2)) ∧ ((∃ n19 : Nat, ((n2 + n19) = n5)) → (n14 = 0))) ∧ ((((∃ n19 : Nat, (((Nat.succ n2) + n19) = n5)) → (n15 = 0)) ∧ ((∃ n19 : Nat, ((n5 + n19) = n2)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n5 + n19) = n2) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n2)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n2) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n2) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n5)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n5) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n5) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n15) = n20))))))))))) ∧ ((((∃ n19 : Nat, (((Nat.succ n14) + n19) = n11)) → (n16 = 0)) ∧ ((∃ n19 : Nat, ((n11 + n19) = n14)) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n11 + n19) = n14) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n14)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ n14) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n14) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n11)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n16) = n20))))))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n11)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ (n22 * n3)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + (n22 * n3))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n11) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n11) * n20))) + n17)))))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n5) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n5) * n1))) + n18)))) ∧ (n13 = (((n15 * n16) * n17) * n18))))))))))))) ∧ (((∃ n14 : Nat, (((Nat.succ (n5 + n11)) + n14) = n2)) → False) → (n13 = 0))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) ∧ (n6 = (n7 + n8)))))))))))))) :=
  Peanis.export_correct verified Peanis.emptyEnv em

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
end Replay
