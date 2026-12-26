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
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
= 24 6
imp 66 8
all 67
imp 68 8
+ 13 22
= 12 70
imp 71 8
all 72
imp 73 8
imp 74 8
imp 69 75
imp 76 8
= 43 0
imp 78 8
all 79
imp 80 8
v n8
+ 22 82
s 83
+ 84 2
v n14
= 85 86
imp 87 8
all 88
imp 89 8
+ 82 2
v n19
= 91 92
imp 93 8
all 94
imp 95 8
v n7
+ 97 25
v n18
= 98 99
imp 96 100
+ 92 2
= 102 82
imp 103 8
all 104
imp 105 8
= 25 0
imp 106 107
imp 108 8
imp 101 109
imp 110 8
s 92
+ 112 2
= 113 82
imp 114 8
all 115
imp 116 8
= 22 0
imp 117 118
v n11
+ 120 22
v n22
= 121 122
s 1
+ 124 2
= 125 6
imp 126 8
all 127
imp 128 8
+ 13 1
= 12 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 129 135
imp 136 8
v n27
= 50 138
imp 139 8
all 140
imp 141 8
* 49 22
s 143
= 43 144
imp 145 8
all 146
imp 147 8
* 2 144
+ 149 4
= 25 150
imp 151 8
all 152
imp 153 8
imp 154 8
imp 148 155
imp 156 8
* 49 4
s 158
+ 159 2
s 49
* 161 22
s 162
= 160 163
imp 164 8
all 165
imp 166 8
* 2 163
+ 168 158
= 25 169
imp 170 8
all 171
imp 172 8
imp 173 8
imp 167 174
imp 175 8
imp 157 176
imp 142 177
all 178
all 179
s 44
+ 181 2
v n25
s 183
* 184 4
s 185
= 182 186
imp 187 8
all 188
imp 189 8
* 2 186
+ 191 44
= 12 192
imp 193 8
all 194
imp 195 8
imp 196 8
imp 190 197
imp 198 8
imp 199 8
imp 180 200
imp 201 8
imp 202 8
imp 137 203
imp 204 8
imp 205 8
all 206
imp 207 8
imp 208 8
all 209
imp 210 8
v n16
= 50 212
imp 213 8
all 214
imp 215 8
imp 216 177
all 217
all 218
+ 26 2
s 86
* 221 4
s 222
= 220 223
imp 224 8
all 225
imp 226 8
* 2 223
+ 228 25
= 12 229
imp 230 8
all 231
imp 232 8
imp 233 8
imp 227 234
imp 235 8
imp 236 8
imp 219 237
imp 238 8
imp 239 8
imp 137 240
imp 241 8
imp 242 8
all 243
imp 244 8
imp 245 8
all 246
imp 247 8
= 50 82
imp 249 8
all 250
imp 251 8
imp 252 177
all 253
all 254
v n6
s 256
* 257 4
s 258
= 24 259
imp 260 8
all 261
imp 262 8
* 2 259
+ 264 22
= 12 265
imp 266 8
all 267
imp 268 8
imp 269 8
imp 263 270
imp 271 8
imp 272 8
imp 255 273
imp 274 8
imp 275 8
imp 137 276
imp 277 8
imp 278 8
all 279
imp 280 8
imp 281 8
all 282
imp 283 8
* 4 2
* 285 97
= 286 12
imp 287 8
imp 284 288
imp 289 8
imp 290 8
imp 248 291
imp 292 8
imp 293 8
imp 211 294
imp 295 8
imp 296 8
imp 123 297
imp 298 8
imp 299 8
all 300
imp 301 8
imp 302 8
all 303
imp 304 8
imp 305 8
all 306
imp 307 8
imp 308 8
all 309
imp 310 8
imp 96 311
imp 312 8
imp 119 313
imp 314 8
v n13
= 182 316
imp 317 8
all 318
imp 319 8
= 12 0
imp 320 321
+ 316 2
= 323 44
imp 324 8
all 325
imp 326 8
+ 212 22
= 328 82
= 50 316
imp 330 8
all 331
imp 332 8
imp 333 177
all 334
all 335
s 120
* 337 4
s 338
= 182 339
imp 340 8
all 341
imp 342 8
* 2 339
+ 344 44
= 12 345
imp 346 8
all 347
imp 348 8
imp 349 8
imp 343 350
imp 351 8
imp 352 8
imp 336 353
imp 354 8
imp 355 8
imp 137 356
imp 357 8
imp 358 8
all 359
imp 360 8
imp 361 8
all 362
imp 363 8
v n21
= 50 365
imp 366 8
all 367
imp 368 8
imp 369 177
all 370
all 371
* 112 4
s 373
= 220 374
imp 375 8
all 376
imp 377 8
* 2 374
+ 379 25
= 12 380
imp 381 8
all 382
imp 383 8
imp 384 8
imp 378 385
imp 386 8
imp 387 8
imp 372 388
imp 389 8
imp 390 8
imp 137 391
imp 392 8
imp 393 8
all 394
imp 395 8
imp 396 8
all 397
imp 398 8
* 285 256
= 400 12
imp 401 8
imp 284 402
imp 403 8
imp 404 8
imp 399 405
imp 406 8
imp 407 8
imp 364 408
imp 409 8
imp 410 8
imp 329 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
all 417
imp 418 8
imp 419 8
all 420
imp 421 8
imp 422 8
all 423
imp 424 8
imp 327 425
imp 426 8
imp 322 427
imp 428 8
v n17
= 50 430
imp 431 8
all 432
imp 433 8
* 4 122
s 435
+ 436 2
= 437 163
imp 438 8
all 439
imp 440 8
+ 168 435
= 25 442
imp 443 8
all 444
imp 445 8
imp 446 8
imp 441 447
imp 448 8
imp 157 449
imp 434 450
all 451
all 452
v n15
s 454
* 455 4
s 456
= 220 457
imp 458 8
all 459
imp 460 8
* 2 457
+ 462 25
= 12 463
imp 464 8
all 465
imp 466 8
imp 467 8
imp 461 468
imp 469 8
imp 470 8
imp 453 471
imp 472 8
imp 473 8
imp 137 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 479 8
all 480
imp 481 8
s 82
v n20
* 483 484
s 485
= 43 486
imp 487 8
all 488
imp 489 8
* 2 486
+ 491 4
= 365 492
imp 493 8
all 494
imp 495 8
imp 496 8
imp 490 497
imp 498 8
* 22 12
* 500 4
* 501 2
= 44 502
imp 503 8
imp 499 504
imp 505 8
imp 506 8
imp 482 507
imp 508 8
imp 509 8
imp 429 510
imp 511 8
imp 512 8
imp 315 513
imp 514 8
imp 515 8
imp 111 516
imp 517 8
imp 518 8
all 519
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
imp 90 533
imp 90 8
= 2 0
imp 535 536
imp 537 8
imp 534 538
imp 539 8
+ 12 4
s 541
+ 542 2
s 23
* 544 25
s 545
= 543 546
imp 547 8
all 548
imp 549 8
* 2 546
+ 551 541
= 44 552
imp 553 8
all 554
imp 555 8
imp 556 8
imp 550 557
imp 558 8
imp 559 8
imp 540 560
imp 561 8
imp 562 8
imp 65 563
imp 564 8
imp 565 8
all 566
imp 567 8
imp 568 8
all 569
imp 570 8
imp 81 571
all 572
imp 573 8
imp 77 574
imp 575 8
imp 576 8
imp 21 577
imp 578 8
imp 579 8
all 580
imp 581 8
imp 582 8
all 583
imp 584 8
imp 585 560
imp 586 8
imp 587 8
imp 65 588
imp 589 8
imp 590 8
all 591
imp 592 8
imp 593 8
all 594
imp 595 8
imp 48 596
all 597
imp 598 8
imp 41 599
imp 600 8
imp 601 8
imp 21 602
imp 603 8
imp 604 8
all 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 536
all 611
all 612
all 613
all 614
all 615
all 616"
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
* 6 1
* 5 1
+ 52 1
= 51 53
all 54
all 55
* 1 5
= 52 57
all 58
all 59
* 17 8
* 17 5
* 17 1
+ 62 63
= 61 64
all 65
all 66
all 67
* 18 1
+ 63 52
= 69 70
all 71
all 72
all 73
= 8 5
bot
imp 75 76
all 77
imp 78 76
all 79
= 2 5
imp 81 76
all 82
imp 83 76
all 84
= 8 6
imp 86 76
all 87
imp 88 76
all 89
= 5 1
= 25 5
imp 92 76
all 93
imp 94 76
imp 91 95
all 96
all 97
v n3
+ 99 1
= 100 17
imp 101 76
all 102
imp 103 76
= 100 5
imp 105 76
all 106
imp 107 76
imp 95 108
imp 104 109
all 110
all 111
all 112
v n4
+ 114 1
= 115 99
imp 116 76
all 117
imp 118 76
+ 114 17
+ 120 1
+ 99 5
= 121 122
imp 123 76
all 124
imp 125 76
imp 95 126
imp 119 127
all 128
all 129
all 130
all 131
* 114 17
+ 133 1
* 99 5
= 134 135
imp 136 76
all 137
imp 138 76
imp 95 139
imp 119 140
all 141
all 142
all 143
all 144
s 17
+ 146 1
= 147 6
imp 148 76
all 149
imp 150 76
imp 95 151
all 152
all 153
= 7 5
imp 155 76
all 156
imp 157 76
imp 158 76
all 159
= 1 0
imp 161 76
s 1
= 5 163
imp 164 76
all 165
imp 166 76
imp 162 167
all 168
imp 95 76
= 8 17
imp 171 76
all 172
imp 173 76
imp 170 174
all 175
all 176
imp 91 76
= 147 5
imp 179 76
all 180
imp 181 76
imp 178 182
imp 95 183
all 184
all 185
imp 174 91
imp 95 187
all 188
all 189
= 7 17
imp 191 76
all 192
imp 193 76
imp 170 194
all 195
all 196
s 114
+ 198 1
v n5
s 200
= 199 201
imp 202 76
all 203
imp 204 76
* 198 5
+ 206 99
= 207 200
* 198 1
+ 209 17
= 210 200
imp 211 174
imp 208 212
imp 205 213
all 214
all 215
all 216
all 217
all 218
all 219
s 99
= 147 221
imp 222 76
all 223
imp 224 76
* 221 1
+ 226 17
= 227 114
imp 228 76
all 229
imp 230 76
imp 231 76
imp 225 232
imp 233 76
= 7 221
imp 235 76
all 236
imp 237 76
+ 226 5
= 239 114
imp 240 76
all 241
imp 242 76
imp 243 76
imp 238 244
imp 245 76
imp 246 91
imp 234 247
all 248
all 249
all 250
all 251
* 146 99
s 253
= 7 254
imp 255 76
all 256
imp 257 76
* 1 254
+ 259 5
= 114 260
imp 261 76
all 262
imp 263 76
imp 264 76
imp 258 265
imp 266 76
* 254 1
+ 268 5
= 269 114
imp 270 76
all 271
imp 272 76
imp 273 76
imp 258 274
imp 275 76
imp 267 276
all 277
all 278
all 279
all 280
* 221 114
s 282
= 147 283
imp 284 76
all 285
imp 286 76
* 1 283
+ 288 17
= 200 289
imp 290 76
all 291
imp 292 76
imp 293 76
imp 287 294
imp 295 76
= 7 283
imp 297 76
all 298
imp 299 76
+ 288 5
= 200 301
imp 302 76
all 303
imp 304 76
imp 305 76
imp 300 306
imp 307 76
imp 308 91
imp 296 309
all 310
all 311
all 312
all 313
all 314
s 0
+ 316 1
* 316 5
s 318
= 317 319
imp 320 76
all 321
imp 322 76
* 1 319
+ 324 0
= 17 325
imp 326 76
all 327
imp 328 76
imp 329 76
imp 323 330
imp 331 76
+ 221 1
= 333 319
imp 334 76
all 335
imp 336 76
+ 324 99
= 17 338
imp 339 76
all 340
imp 341 76
imp 342 76
imp 337 343
imp 344 76
= 7 0
imp 346 76
all 347
imp 348 76
v n9
s 350
* 351 5
s 352
= 333 353
imp 354 76
all 355
imp 356 76
* 1 353
+ 358 99
= 17 359
imp 360 76
all 361
imp 362 76
imp 363 76
imp 357 364
imp 365 76
v n10
= 7 367
imp 368 76
all 369
imp 370 76
v n8
+ 99 372
s 373
+ 374 1
v n14
= 375 376
imp 377 76
all 378
imp 379 76
+ 372 1
v n19
= 381 382
imp 383 76
all 384
imp 385 76
v n7
+ 387 114
v n18
= 388 389
imp 386 390
+ 382 1
= 392 372
imp 393 76
all 394
imp 395 76
= 114 0
imp 396 397
imp 398 76
imp 391 399
imp 400 76
s 382
+ 402 1
= 403 372
imp 404 76
all 405
imp 406 76
= 99 0
imp 407 408
v n11
+ 410 99
v n22
= 411 412
s 316
+ 414 1
= 415 319
imp 416 76
all 417
imp 418 76
+ 324 316
= 17 420
imp 421 76
all 422
imp 423 76
imp 424 76
imp 419 425
imp 426 76
v n27
= 147 428
imp 429 76
all 430
imp 431 76
* 146 5
s 433
+ 434 1
s 146
* 436 99
s 437
= 435 438
imp 439 76
all 440
imp 441 76
* 1 438
+ 443 433
= 114 444
imp 445 76
all 446
imp 447 76
imp 448 76
imp 442 449
imp 450 76
imp 267 451
imp 432 452
all 453
all 454
+ 201 1
v n25
s 457
* 458 5
s 459
= 456 460
imp 461 76
all 462
imp 463 76
* 1 460
+ 465 200
= 17 466
imp 467 76
all 468
imp 469 76
imp 470 76
imp 464 471
imp 472 76
imp 473 76
imp 455 474
imp 475 76
imp 476 76
imp 427 477
imp 478 76
imp 479 76
all 480
imp 481 76
imp 482 76
all 483
imp 484 76
v n16
= 147 486
imp 487 76
all 488
imp 489 76
imp 490 452
all 491
all 492
s 376
* 494 5
s 495
= 199 496
imp 497 76
all 498
imp 499 76
* 1 496
+ 501 114
= 17 502
imp 503 76
all 504
imp 505 76
imp 506 76
imp 500 507
imp 508 76
imp 509 76
imp 493 510
imp 511 76
imp 512 76
imp 427 513
imp 514 76
imp 515 76
all 516
imp 517 76
imp 518 76
all 519
imp 520 76
= 147 372
imp 522 76
all 523
imp 524 76
imp 525 452
all 526
all 527
v n6
s 529
* 530 5
s 531
= 333 532
imp 533 76
all 534
imp 535 76
* 1 532
+ 537 99
= 17 538
imp 539 76
all 540
imp 541 76
imp 542 76
imp 536 543
imp 544 76
imp 545 76
imp 528 546
imp 547 76
imp 548 76
imp 427 549
imp 550 76
imp 551 76
all 552
imp 553 76
imp 554 76
all 555
imp 556 76
* 52 387
= 558 17
imp 559 76
imp 557 560
imp 561 76
imp 562 76
imp 521 563
imp 564 76
imp 565 76
imp 485 566
imp 567 76
imp 568 76
imp 413 569
imp 570 76
imp 571 76
all 572
imp 573 76
imp 574 76
all 575
imp 576 76
imp 577 76
all 578
imp 579 76
imp 580 76
all 581
imp 582 76
imp 386 583
imp 584 76
imp 409 585
imp 586 76
v n13
= 456 588
imp 589 76
all 590
imp 591 76
= 17 0
imp 592 593
+ 588 1
= 595 200
imp 596 76
all 597
imp 598 76
+ 486 99
= 600 372
= 147 588
imp 602 76
all 603
imp 604 76
imp 605 452
all 606
all 607
s 410
* 609 5
s 610
= 456 611
imp 612 76
all 613
imp 614 76
* 1 611
+ 616 200
= 17 617
imp 618 76
all 619
imp 620 76
imp 621 76
imp 615 622
imp 623 76
imp 624 76
imp 608 625
imp 626 76
imp 627 76
imp 427 628
imp 629 76
imp 630 76
all 631
imp 632 76
imp 633 76
all 634
imp 635 76
v n21
= 147 637
imp 638 76
all 639
imp 640 76
imp 641 452
all 642
all 643
* 402 5
s 645
= 199 646
imp 647 76
all 648
imp 649 76
* 1 646
+ 651 114
= 17 652
imp 653 76
all 654
imp 655 76
imp 656 76
imp 650 657
imp 658 76
imp 659 76
imp 644 660
imp 661 76
imp 662 76
imp 427 663
imp 664 76
imp 665 76
all 666
imp 667 76
imp 668 76
all 669
imp 670 76
* 52 529
= 672 17
imp 673 76
imp 557 674
imp 675 76
imp 676 76
imp 671 677
imp 678 76
imp 679 76
imp 636 680
imp 681 76
imp 682 76
imp 601 683
imp 684 76
imp 685 76
all 686
imp 687 76
imp 688 76
all 689
imp 690 76
imp 691 76
all 692
imp 693 76
imp 694 76
all 695
imp 696 76
imp 599 697
imp 698 76
imp 594 699
imp 700 76
v n17
= 147 702
imp 703 76
all 704
imp 705 76
* 5 412
s 707
+ 708 1
= 709 438
imp 710 76
all 711
imp 712 76
+ 443 707
= 114 714
imp 715 76
all 716
imp 717 76
imp 718 76
imp 713 719
imp 720 76
imp 267 721
imp 706 722
all 723
all 724
v n15
s 726
* 727 5
s 728
= 199 729
imp 730 76
all 731
imp 732 76
* 1 729
+ 734 114
= 17 735
imp 736 76
all 737
imp 738 76
imp 739 76
imp 733 740
imp 741 76
imp 742 76
imp 725 743
imp 744 76
imp 745 76
imp 427 746
imp 747 76
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
s 372
v n20
* 755 756
s 757
= 7 758
imp 759 76
all 760
imp 761 76
* 1 758
+ 763 5
= 637 764
imp 765 76
all 766
imp 767 76
imp 768 76
imp 762 769
imp 770 76
* 99 17
* 772 5
* 773 1
= 200 774
imp 775 76
imp 771 776
imp 777 76
imp 778 76
imp 754 779
imp 780 76
imp 781 76
imp 701 782
imp 783 76
imp 784 76
imp 587 785
imp 786 76
imp 787 76
imp 401 788
imp 789 76
imp 790 76
all 791
imp 792 76
imp 793 76
all 794
imp 795 76
imp 796 76
all 797
imp 798 76
imp 799 76
all 800
imp 801 76
imp 802 76
all 803
imp 804 76
imp 380 805
imp 380 76
imp 807 161
imp 808 76
imp 806 809
imp 810 76
s 18
+ 812 1
s 221
* 814 114
s 815
= 813 816
imp 817 76
all 818
imp 819 76
* 1 816
+ 821 18
= 200 822
imp 823 76
all 824
imp 825 76
imp 826 76
imp 820 827
imp 828 76
imp 829 76
imp 811 830
imp 831 76
imp 832 76
imp 296 833
imp 834 76
imp 835 76
all 836
imp 837 76
imp 838 76
all 839
imp 840 76
imp 371 841
all 842
imp 843 76
imp 366 844
imp 845 76
imp 846 76
imp 332 847
imp 848 76
imp 849 76
all 850
imp 851 76
imp 852 76
all 853
imp 854 76
imp 855 830
imp 856 76
imp 857 76
imp 296 858
imp 859 76
imp 860 76
all 861
imp 862 76
imp 863 76
all 864
imp 865 76
imp 349 866
all 867
imp 868 76
imp 345 869
imp 870 76
imp 871 76
imp 332 872
imp 873 76
imp 874 76
all 875
imp 876 76
imp 877 76
all 878
imp 879 76
imp 880 161
all 881
all 882
all 883
all 884
all 885
all 886
s 198
* 888 5
s 889
= 333 890
imp 891 76
all 892
imp 893 76
* 1 890
+ 895 99
= 17 896
imp 897 76
all 898
imp 899 76
imp 900 76
imp 894 901
imp 902 76
= 7 201
imp 904 76
all 905
imp 906 76
s 367
* 908 5
s 909
= 333 910
imp 911 76
all 912
imp 913 76
* 1 910
+ 915 99
= 17 916
imp 917 76
all 918
imp 919 76
imp 920 76
imp 914 921
imp 922 76
= 7 410
imp 924 76
all 925
imp 926 76
= 375 726
imp 928 76
all 929
imp 930 76
= 381 756
imp 932 76
all 933
imp 934 76
= 388 382
imp 935 936
+ 756 1
= 938 372
imp 939 76
all 940
imp 941 76
imp 942 397
imp 943 76
imp 937 944
imp 945 76
s 756
+ 947 1
= 948 372
imp 949 76
all 950
imp 951 76
imp 952 408
v n23
= 411 954
v n28
= 147 956
imp 957 76
all 958
imp 959 76
imp 960 452
all 961
all 962
v n26
s 964
* 965 5
s 966
= 456 967
imp 968 76
all 969
imp 970 76
* 1 967
+ 972 200
= 17 973
imp 974 76
all 975
imp 976 76
imp 977 76
imp 971 978
imp 979 76
imp 980 76
imp 963 981
imp 982 76
imp 983 76
imp 427 984
imp 985 76
imp 986 76
all 987
imp 988 76
imp 989 76
all 990
imp 991 76
imp 992 566
imp 993 76
imp 994 76
imp 955 995
imp 996 76
imp 997 76
all 998
imp 999 76
imp 1000 76
all 1001
imp 1002 76
imp 1003 76
all 1004
imp 1005 76
imp 1006 76
all 1007
imp 1008 76
imp 935 1009
imp 1010 76
imp 953 1011
imp 1012 76
* 5 954
s 1014
+ 1015 1
= 1016 438
imp 1017 76
all 1018
imp 1019 76
+ 443 1014
= 114 1021
imp 1022 76
all 1023
imp 1024 76
imp 1025 76
imp 1020 1026
imp 1027 76
imp 267 1028
imp 706 1029
all 1030
all 1031
imp 1032 743
imp 1033 76
imp 1034 76
imp 427 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
imp 1040 76
all 1041
imp 1042 76
* 755 637
s 1044
= 7 1045
imp 1046 76
all 1047
imp 1048 76
* 1 1045
+ 1050 5
= 412 1051
imp 1052 76
all 1053
imp 1054 76
imp 1055 76
imp 1049 1056
imp 1057 76
imp 1058 776
imp 1059 76
imp 1060 76
imp 1043 1061
imp 1062 76
imp 1063 76
imp 701 1064
imp 1065 76
imp 1066 76
imp 1013 1067
imp 1068 76
imp 1069 76
imp 946 1070
imp 1071 76
imp 1072 76
all 1073
imp 1074 76
imp 1075 76
all 1076
imp 1077 76
imp 1078 76
all 1079
imp 1080 76
imp 1081 76
all 1082
imp 1083 76
imp 1084 76
all 1085
imp 1086 76
imp 931 1087
imp 931 76
imp 1089 161
imp 1090 76
imp 1088 1091
imp 1092 76
imp 1093 830
imp 1094 76
imp 1095 76
imp 296 1096
imp 1097 76
imp 1098 76
all 1099
imp 1100 76
imp 1101 76
all 1102
imp 1103 76
imp 927 1104
all 1105
imp 1106 76
imp 923 1107
imp 1108 76
imp 1109 76
imp 332 1110
imp 1111 76
imp 1112 76
all 1113
imp 1114 76
imp 1115 76
all 1116
imp 1117 76
imp 1118 830
imp 1119 76
imp 1120 76
imp 296 1121
imp 1122 76
imp 1123 76
all 1124
imp 1125 76
imp 1126 76
all 1127
imp 1128 76
imp 907 1129
all 1130
imp 1131 76
imp 903 1132
imp 1133 76
imp 1134 76
imp 332 1135
imp 1136 76
imp 1137 76
all 1138
imp 1139 76
imp 1140 76
all 1141
imp 1142 76
= 199 532
imp 1144 76
all 1145
imp 1146 76
+ 537 114
= 17 1148
imp 1149 76
all 1150
imp 1151 76
imp 1152 76
imp 1147 1153
imp 1154 76
= 7 387
imp 1156 76
all 1157
imp 1158 76
v n12
s 1160
* 1161 5
s 1162
= 333 1163
imp 1164 76
all 1165
imp 1166 76
* 1 1163
+ 1168 99
= 17 1169
imp 1170 76
all 1171
imp 1172 76
imp 1173 76
imp 1167 1174
imp 1175 76
= 7 588
imp 1177 76
all 1178
imp 1179 76
= 375 702
imp 1181 76
all 1182
imp 1183 76
= 381 412
imp 1185 76
all 1186
imp 1187 76
= 388 637
imp 1188 1189
+ 412 1
= 1191 372
imp 1192 76
all 1193
imp 1194 76
imp 1195 397
imp 1196 76
imp 1190 1197
imp 1198 76
s 412
+ 1200 1
= 1201 372
imp 1202 76
all 1203
imp 1204 76
imp 1205 408
= 411 457
v n30
= 147 1208
imp 1209 76
all 1210
imp 1211 76
imp 1212 452
all 1213
all 1214
s 956
* 1216 5
s 1217
= 456 1218
imp 1219 76
all 1220
imp 1221 76
* 1 1218
+ 1223 200
= 17 1224
imp 1225 76
all 1226
imp 1227 76
imp 1228 76
imp 1222 1229
imp 1230 76
imp 1231 76
imp 1215 1232
imp 1233 76
imp 1234 76
imp 427 1235
imp 1236 76
imp 1237 76
all 1238
imp 1239 76
imp 1240 76
all 1241
imp 1242 76
imp 1243 566
imp 1244 76
imp 1245 76
imp 1207 1246
imp 1247 76
imp 1248 76
all 1249
imp 1250 76
imp 1251 76
all 1252
imp 1253 76
imp 1254 76
all 1255
imp 1256 76
imp 1257 76
all 1258
imp 1259 76
imp 1188 1260
imp 1261 76
imp 1206 1262
imp 1263 76
* 5 457
s 1265
+ 1266 1
= 1267 438
imp 1268 76
all 1269
imp 1270 76
+ 443 1265
= 114 1272
imp 1273 76
all 1274
imp 1275 76
imp 1276 76
imp 1271 1277
imp 1278 76
imp 267 1279
imp 706 1280
all 1281
all 1282
imp 1283 743
imp 1284 76
imp 1285 76
imp 427 1286
imp 1287 76
imp 1288 76
all 1289
imp 1290 76
imp 1291 76
all 1292
imp 1293 76
* 755 954
s 1295
= 7 1296
imp 1297 76
all 1298
imp 1299 76
v n24
* 1 1296
+ 1302 5
= 1301 1303
imp 1304 76
all 1305
imp 1306 76
imp 1307 76
imp 1300 1308
imp 1309 76
imp 1310 776
imp 1311 76
imp 1312 76
imp 1294 1313
imp 1314 76
imp 1315 76
imp 701 1316
imp 1317 76
imp 1318 76
imp 1264 1319
imp 1320 76
imp 1321 76
imp 1199 1322
imp 1323 76
imp 1324 76
all 1325
imp 1326 76
imp 1327 76
all 1328
imp 1329 76
imp 1330 76
all 1331
imp 1332 76
imp 1333 76
all 1334
imp 1335 76
imp 1336 76
all 1337
imp 1338 76
imp 1184 1339
imp 1184 76
imp 1341 161
imp 1342 76
imp 1340 1343
imp 1344 76
imp 1345 830
imp 1346 76
imp 1347 76
imp 296 1348
imp 1349 76
imp 1350 76
all 1351
imp 1352 76
imp 1353 76
all 1354
imp 1355 76
imp 1180 1356
all 1357
imp 1358 76
imp 1176 1359
imp 1360 76
imp 1361 76
imp 332 1362
imp 1363 76
imp 1364 76
all 1365
imp 1366 76
imp 1367 76
all 1368
imp 1369 76
imp 1370 830
imp 1371 76
imp 1372 76
imp 296 1373
imp 1374 76
imp 1375 76
all 1376
imp 1377 76
imp 1378 76
all 1379
imp 1380 76
imp 1159 1381
all 1382
imp 1383 76
imp 1155 1384
imp 1385 76
imp 1386 76
imp 332 1387
imp 1388 76
imp 1389 76
all 1390
imp 1391 76
imp 1392 76
all 1393
imp 1394 76
s 387
* 1396 5
s 1397
= 333 1398
imp 1399 76
all 1400
imp 1401 76
* 1 1398
+ 1403 99
= 17 1404
imp 1405 76
all 1406
imp 1407 76
imp 1408 76
imp 1402 1409
imp 1410 76
= 7 372
imp 1412 76
all 1413
imp 1414 76
+ 99 350
s 1416
+ 1417 1
= 1418 1160
imp 1419 76
all 1420
imp 1421 76
= 381 702
imp 1423 76
all 1424
imp 1425 76
= 388 486
imp 1426 1427
+ 702 1
= 1429 372
imp 1430 76
all 1431
imp 1432 76
imp 1433 397
imp 1434 76
imp 1428 1435
imp 1436 76
s 702
+ 1438 1
= 1439 372
imp 1440 76
all 1441
imp 1442 76
imp 1443 408
= 411 756
= 147 457
imp 1446 76
all 1447
imp 1448 76
imp 1449 452
all 1450
all 1451
s 954
* 1453 5
s 1454
= 456 1455
imp 1456 76
all 1457
imp 1458 76
* 1 1455
+ 1460 200
= 17 1461
imp 1462 76
all 1463
imp 1464 76
imp 1465 76
imp 1459 1466
imp 1467 76
imp 1468 76
imp 1452 1469
imp 1470 76
imp 1471 76
imp 427 1472
imp 1473 76
imp 1474 76
all 1475
imp 1476 76
imp 1477 76
all 1478
imp 1479 76
imp 1480 566
imp 1481 76
imp 1482 76
imp 1445 1483
imp 1484 76
imp 1485 76
all 1486
imp 1487 76
imp 1488 76
all 1489
imp 1490 76
imp 1491 76
all 1492
imp 1493 76
imp 1494 76
all 1495
imp 1496 76
imp 1426 1497
imp 1498 76
imp 1444 1499
imp 1500 76
= 456 376
imp 1502 76
all 1503
imp 1504 76
imp 1505 593
+ 376 1
= 1507 200
imp 1508 76
all 1509
imp 1510 76
+ 702 99
= 1512 372
= 147 412
imp 1514 76
all 1515
imp 1516 76
imp 1517 452
all 1518
all 1519
* 947 5
s 1521
= 199 1522
imp 1523 76
all 1524
imp 1525 76
* 1 1522
+ 1527 114
= 17 1528
imp 1529 76
all 1530
imp 1531 76
imp 1532 76
imp 1526 1533
imp 1534 76
imp 1535 76
imp 1520 1536
imp 1537 76
imp 1538 76
imp 427 1539
imp 1540 76
imp 1541 76
all 1542
imp 1543 76
imp 1544 76
all 1545
imp 1546 76
imp 1547 677
imp 1548 76
imp 1549 76
imp 636 1550
imp 1551 76
imp 1552 76
imp 1513 1553
imp 1554 76
imp 1555 76
all 1556
imp 1557 76
imp 1558 76
all 1559
imp 1560 76
imp 1561 76
all 1562
imp 1563 76
imp 1564 76
all 1565
imp 1566 76
imp 1511 1567
imp 1568 76
imp 1506 1569
imp 1570 76
= 147 389
imp 1572 76
all 1573
imp 1574 76
* 5 756
s 1576
+ 1577 1
= 1578 438
imp 1579 76
all 1580
imp 1581 76
+ 443 1576
= 114 1583
imp 1584 76
all 1585
imp 1586 76
imp 1587 76
imp 1582 1588
imp 1589 76
imp 267 1590
imp 1575 1591
all 1592
all 1593
s 486
* 1595 5
s 1596
= 199 1597
imp 1598 76
all 1599
imp 1600 76
* 1 1597
+ 1602 114
= 17 1603
imp 1604 76
all 1605
imp 1606 76
imp 1607 76
imp 1601 1608
imp 1609 76
imp 1610 76
imp 1594 1611
imp 1612 76
imp 1613 76
imp 427 1614
imp 1615 76
imp 1616 76
all 1617
imp 1618 76
imp 1619 76
all 1620
imp 1621 76
* 755 389
s 1623
= 7 1624
imp 1625 76
all 1626
imp 1627 76
* 1 1624
+ 1629 5
= 382 1630
imp 1631 76
all 1632
imp 1633 76
imp 1634 76
imp 1628 1635
imp 1636 76
imp 1637 776
imp 1638 76
imp 1639 76
imp 1622 1640
imp 1641 76
imp 1642 76
imp 1571 1643
imp 1644 76
imp 1645 76
imp 1501 1646
imp 1647 76
imp 1648 76
imp 1437 1649
imp 1650 76
imp 1651 76
all 1652
imp 1653 76
imp 1654 76
all 1655
imp 1656 76
imp 1657 76
all 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1663 76
all 1664
imp 1665 76
imp 1422 1666
imp 1422 76
imp 1668 161
imp 1669 76
imp 1667 1670
imp 1671 76
imp 1672 830
imp 1673 76
imp 1674 76
imp 296 1675
imp 1676 76
imp 1677 76
all 1678
imp 1679 76
imp 1680 76
all 1681
imp 1682 76
imp 1415 1683
all 1684
imp 1685 76
imp 1411 1686
imp 1687 76
imp 1688 76
imp 332 1689
imp 1690 76
imp 1691 76
all 1692
imp 1693 76
imp 1694 76
all 1695
imp 1696 76
= 17 8
imp 1698 76
imp 1697 1699
imp 1700 76
imp 1701 76
imp 1395 1702
imp 1703 76
imp 1704 76
all 1705
imp 1706 76
imp 1707 76
all 1708
imp 1709 76
imp 1143 1710
all 1711
all 1712
all 1713
all 1714
all 1715
all 1716
all 1717
+ 99 387
s 1719
+ 1720 1
= 1721 350
imp 1722 76
all 1723
imp 1724 76
= 381 376
imp 1726 76
all 1727
imp 1728 76
= 388 588
imp 1729 1730
= 1507 372
imp 1732 76
all 1733
imp 1734 76
imp 1735 397
imp 1736 76
imp 1731 1737
imp 1738 76
+ 494 1
= 1740 372
imp 1741 76
all 1742
imp 1743 76
imp 1744 408
= 411 702
= 456 1522
imp 1747 76
all 1748
imp 1749 76
+ 1527 200
= 17 1751
imp 1752 76
all 1753
imp 1754 76
imp 1755 76
imp 1750 1756
imp 1757 76
imp 1758 76
imp 1520 1759
imp 1760 76
imp 1761 76
imp 427 1762
imp 1763 76
imp 1764 76
all 1765
imp 1766 76
imp 1767 76
all 1768
imp 1769 76
imp 1770 566
imp 1771 76
imp 1772 76
imp 1746 1773
imp 1774 76
imp 1775 76
all 1776
imp 1777 76
imp 1778 76
all 1779
imp 1780 76
imp 1781 76
all 1782
imp 1783 76
imp 1784 76
all 1785
imp 1786 76
imp 1729 1787
imp 1788 76
imp 1745 1789
imp 1790 76
= 456 1160
imp 1792 76
all 1793
imp 1794 76
imp 1795 593
+ 1160 1
= 1797 200
imp 1798 76
all 1799
imp 1800 76
+ 726 99
= 1802 372
= 147 756
imp 1804 76
all 1805
imp 1806 76
imp 1807 452
all 1808
all 1809
s 389
* 1811 5
s 1812
= 199 1813
imp 1814 76
all 1815
imp 1816 76
* 1 1813
+ 1818 114
= 17 1819
imp 1820 76
all 1821
imp 1822 76
imp 1823 76
imp 1817 1824
imp 1825 76
imp 1826 76
imp 1810 1827
imp 1828 76
imp 1829 76
imp 427 1830
imp 1831 76
imp 1832 76
all 1833
imp 1834 76
imp 1835 76
all 1836
imp 1837 76
imp 1838 677
imp 1839 76
imp 1840 76
imp 636 1841
imp 1842 76
imp 1843 76
imp 1803 1844
imp 1845 76
imp 1846 76
all 1847
imp 1848 76
imp 1849 76
all 1850
imp 1851 76
imp 1852 76
all 1853
imp 1854 76
imp 1855 76
all 1856
imp 1857 76
imp 1801 1858
imp 1859 76
imp 1796 1860
imp 1861 76
* 5 702
s 1863
+ 1864 1
= 1865 438
imp 1866 76
all 1867
imp 1868 76
+ 443 1863
= 114 1870
imp 1871 76
all 1872
imp 1873 76
imp 1874 76
imp 1869 1875
imp 1876 76
imp 267 1877
imp 490 1878
all 1879
all 1880
imp 1881 510
imp 1882 76
imp 1883 76
imp 427 1884
imp 1885 76
imp 1886 76
all 1887
imp 1888 76
imp 1889 76
all 1890
imp 1891 76
* 755 726
s 1893
= 7 1894
imp 1895 76
all 1896
imp 1897 76
* 1 1894
+ 1899 5
= 486 1900
imp 1901 76
all 1902
imp 1903 76
imp 1904 76
imp 1898 1905
imp 1906 76
imp 1907 776
imp 1908 76
imp 1909 76
imp 1892 1910
imp 1911 76
imp 1912 76
imp 1862 1913
imp 1914 76
imp 1915 76
imp 1791 1916
imp 1917 76
imp 1918 76
imp 1739 1919
imp 1920 76
imp 1921 76
all 1922
imp 1923 76
imp 1924 76
all 1925
imp 1926 76
imp 1927 76
all 1928
imp 1929 76
imp 1930 76
all 1931
imp 1932 76
imp 1933 76
all 1934
imp 1935 76
imp 1725 1936
imp 1725 76
imp 1938 161
imp 1939 76
imp 1937 1940
imp 1941 76
imp 1942 830
imp 1943 76
imp 1944 76
imp 296 1945
imp 1946 76
imp 1947 76
all 1948
imp 1949 76
imp 1950 76
all 1951
imp 1952 76
imp 349 1953
all 1954
imp 1955 76
imp 345 1956
imp 1957 76
imp 1958 76
imp 332 1959
imp 1960 76
imp 1961 76
all 1962
imp 1963 76
imp 1964 76
all 1965
imp 1966 76
imp 1967 161
all 1968
all 1969
all 1970
all 1971
all 1972
all 1973
s 206
= 333 1975
imp 1976 76
all 1977
imp 1978 76
* 1 1975
+ 1980 99
= 17 1981
imp 1982 76
all 1983
imp 1984 76
imp 1985 76
imp 1979 1986
imp 1987 76
= 7 200
imp 1989 76
all 1990
imp 1991 76
imp 349 841
all 1993
imp 1994 76
imp 345 1995
imp 1996 76
imp 1997 76
imp 332 1998
imp 1999 76
imp 2000 76
all 2001
imp 2002 76
imp 2003 76
all 2004
imp 2005 76
imp 2006 830
imp 2007 76
imp 2008 76
imp 296 2009
imp 2010 76
imp 2011 76
all 2012
imp 2013 76
imp 2014 76
all 2015
imp 2016 76
imp 1992 2017
all 2018
imp 2019 76
imp 1988 2020
imp 2021 76
imp 2022 76
imp 332 2023
imp 2024 76
imp 2025 76
all 2026
imp 2027 76
imp 2028 76
all 2029
imp 2030 76
imp 2031 161
all 2032
imp 907 2017
all 2034
imp 2035 76
imp 903 2036
imp 2037 76
imp 2038 76
imp 332 2039
imp 2040 76
imp 2041 76
all 2042
imp 2043 76
imp 2044 76
all 2045
imp 2046 76
imp 2047 161
all 2048
imp 2033 2049
all 2050
= 375 588
imp 2052 76
all 2053
imp 2054 76
= 381 389
imp 2056 76
all 2057
imp 2058 76
= 388 702
imp 2059 2060
+ 389 1
= 2062 372
imp 2063 76
all 2064
imp 2065 76
imp 2066 397
imp 2067 76
imp 2061 2068
imp 2069 76
+ 1811 1
= 2071 372
imp 2072 76
all 2073
imp 2074 76
imp 2075 408
= 411 637
= 147 964
imp 2078 76
all 2079
imp 2080 76
imp 2081 452
all 2082
all 2083
s 1301
* 2085 5
s 2086
= 456 2087
imp 2088 76
all 2089
imp 2090 76
* 1 2087
+ 2092 200
= 17 2093
imp 2094 76
all 2095
imp 2096 76
imp 2097 76
imp 2091 2098
imp 2099 76
imp 2100 76
imp 2084 2101
imp 2102 76
imp 2103 76
imp 427 2104
imp 2105 76
imp 2106 76
all 2107
imp 2108 76
imp 2109 76
all 2110
imp 2111 76
imp 2112 566
imp 2113 76
imp 2114 76
imp 2077 2115
imp 2116 76
imp 2117 76
all 2118
imp 2119 76
imp 2120 76
all 2121
imp 2122 76
imp 2123 76
all 2124
imp 2125 76
imp 2126 76
all 2127
imp 2128 76
imp 2059 2129
imp 2130 76
imp 2076 2131
imp 2132 76
* 5 637
s 2134
+ 2135 1
= 2136 438
imp 2137 76
all 2138
imp 2139 76
+ 443 2134
= 114 2141
imp 2142 76
all 2143
imp 2144 76
imp 2145 76
imp 2140 2146
imp 2147 76
imp 267 2148
imp 706 2149
all 2150
all 2151
imp 2152 743
imp 2153 76
imp 2154 76
imp 427 2155
imp 2156 76
imp 2157 76
all 2158
imp 2159 76
imp 2160 76
all 2161
imp 2162 76
* 755 382
s 2164
= 7 2165
imp 2166 76
all 2167
imp 2168 76
* 1 2165
+ 2170 5
= 756 2171
imp 2172 76
all 2173
imp 2174 76
imp 2175 76
imp 2169 2176
imp 2177 76
imp 2178 776
imp 2179 76
imp 2180 76
imp 2163 2181
imp 2182 76
imp 2183 76
imp 701 2184
imp 2185 76
imp 2186 76
imp 2133 2187
imp 2188 76
imp 2189 76
imp 2070 2190
imp 2191 76
imp 2192 76
all 2193
imp 2194 76
imp 2195 76
all 2196
imp 2197 76
imp 2198 76
all 2199
imp 2200 76
imp 2201 76
all 2202
imp 2203 76
imp 2204 76
all 2205
imp 2206 76
imp 2055 2207
imp 2055 76
imp 2209 161
imp 2210 76
imp 2208 2211
imp 2212 76
imp 2213 830
imp 2214 76
imp 2215 76
imp 296 2216
imp 2217 76
imp 2218 76
all 2219
imp 2220 76
imp 2221 76
all 2222
imp 2223 76
imp 349 2224
all 2225
imp 2226 76
imp 345 2227
imp 2228 76
imp 2229 76
imp 332 2230
imp 2231 76
imp 2232 76
all 2233
imp 2234 76
imp 2235 76
all 2236
imp 2237 76
imp 2238 830
imp 2239 76
imp 2240 76
imp 296 2241
imp 2242 76
imp 2243 76
all 2244
imp 2245 76
imp 2246 76
all 2247
imp 2248 76
imp 349 2249
all 2250
imp 2251 76
imp 345 2252
imp 2253 76
imp 2254 76
imp 332 2255
imp 2256 76
imp 2257 76
all 2258
imp 2259 76
imp 2260 76
all 2261
imp 2262 76
imp 2263 161
all 2264
ind 2033
imp 349 2017
all 2267
imp 2268 76
imp 345 2269
imp 2270 76
imp 2271 76
imp 332 2272
imp 2273 76
imp 2274 76
all 2275
imp 2276 76
imp 2277 76
all 2278
imp 2279 76
imp 2280 161
imp 371 1104
all 2282
imp 2283 76
imp 366 2284
imp 2285 76
imp 2286 76
imp 332 2287
imp 2288 76
imp 2289 76
all 2290
imp 2291 76
imp 2292 76
all 2293
imp 2294 76
imp 2295 830
imp 2296 76
imp 2297 76
imp 296 2298
imp 2299 76
imp 2300 76
all 2301
imp 2302 76
imp 2303 76
all 2304
imp 2305 76
imp 349 2306
all 2307
imp 2308 76
imp 345 2309
imp 2310 76
imp 2311 76
imp 332 2312
imp 2313 76
imp 2314 76
all 2315
imp 2316 76
imp 2317 76
all 2318
imp 2319 76
imp 2320 161
all 2321
= 375 486
imp 2323 76
all 2324
imp 2325 76
= 381 637
imp 2327 76
all 2328
imp 2329 76
= 388 756
imp 2330 2331
+ 637 1
= 2333 372
imp 2334 76
all 2335
imp 2336 76
imp 2337 397
imp 2338 76
imp 2332 2339
imp 2340 76
s 637
+ 2342 1
= 2343 372
imp 2344 76
all 2345
imp 2346 76
imp 2347 408
= 411 1301
v n29
= 147 2350
imp 2351 76
all 2352
imp 2353 76
imp 2354 452
all 2355
all 2356
s 428
* 2358 5
s 2359
= 456 2360
imp 2361 76
all 2362
imp 2363 76
* 1 2360
+ 2365 200
= 17 2366
imp 2367 76
all 2368
imp 2369 76
imp 2370 76
imp 2364 2371
imp 2372 76
imp 2373 76
imp 2357 2374
imp 2375 76
imp 2376 76
imp 427 2377
imp 2378 76
imp 2379 76
all 2380
imp 2381 76
imp 2382 76
all 2383
imp 2384 76
imp 2385 566
imp 2386 76
imp 2387 76
imp 2349 2388
imp 2389 76
imp 2390 76
all 2391
imp 2392 76
imp 2393 76
all 2394
imp 2395 76
imp 2396 76
all 2397
imp 2398 76
imp 2399 76
all 2400
imp 2401 76
imp 2330 2402
imp 2403 76
imp 2348 2404
imp 2405 76
* 755 412
s 2407
= 7 2408
imp 2409 76
all 2410
imp 2411 76
* 1 2408
+ 2413 5
= 954 2414
imp 2415 76
all 2416
imp 2417 76
imp 2418 76
imp 2412 2419
imp 2420 76
imp 2421 776
imp 2422 76
imp 2423 76
imp 754 2424
imp 2425 76
imp 2426 76
imp 701 2427
imp 2428 76
imp 2429 76
imp 2406 2430
imp 2431 76
imp 2432 76
imp 2341 2433
imp 2434 76
imp 2435 76
all 2436
imp 2437 76
imp 2438 76
all 2439
imp 2440 76
imp 2441 76
all 2442
imp 2443 76
imp 2444 76
all 2445
imp 2446 76
imp 2447 76
all 2448
imp 2449 76
imp 2326 2450
imp 2326 76
imp 2452 161
imp 2453 76
imp 2451 2454
imp 2455 76
imp 2456 830
imp 2457 76
imp 2458 76
imp 296 2459
imp 2460 76
imp 2461 76
all 2462
imp 2463 76
imp 2464 76
all 2465
imp 2466 76
imp 371 2467
all 2468
imp 2469 76
imp 366 2470
imp 2471 76
imp 2472 76
imp 332 2473
imp 2474 76
imp 2475 76
all 2476
imp 2477 76
imp 2478 76
all 2479
imp 2480 76
imp 2481 830
imp 2482 76
imp 2483 76
imp 296 2484
imp 2485 76
imp 2486 76
all 2487
imp 2488 76
imp 2489 76
all 2490
imp 2491 76
imp 349 2492
all 2493
imp 2494 76
imp 345 2495
imp 2496 76
imp 2497 76
imp 332 2498
imp 2499 76
imp 2500 76
all 2501
imp 2502 76
imp 2503 76
all 2504
imp 2505 76
imp 2506 161
all 2507
all 2508
imp 754 1313
imp 2510 76
imp 2511 76
imp 701 2512
imp 2513 76
imp 2514 76
imp 587 2515
imp 2516 76
imp 2517 76
imp 401 2518
imp 2519 76
imp 2520 76
all 2521
imp 2522 76
imp 2523 76
all 2524
imp 2525 76
imp 2526 76
all 2527
imp 2528 76
imp 2529 76
all 2530
imp 2531 76
imp 2532 76
all 2533
imp 2534 76
imp 380 2535
imp 2536 809
imp 2537 76
imp 2538 830
imp 2539 76
imp 2540 76
imp 296 2541
imp 2542 76
imp 2543 76
all 2544
imp 2545 76
imp 2546 76
all 2547
imp 2548 76
imp 371 2549
all 2550
imp 2551 76
imp 366 2552
imp 2553 76
imp 2554 76
imp 332 2555
imp 2556 76
imp 2557 76
all 2558
imp 2559 76
imp 2560 76
all 2561
imp 2562 76
imp 2563 830
imp 2564 76
imp 2565 76
imp 296 2566
imp 2567 76
imp 2568 76
all 2569
imp 2570 76
imp 2571 76
all 2572
imp 2573 76
imp 349 2574
all 2575
imp 2576 76
imp 345 2577
imp 2578 76
imp 2579 76
imp 332 2580
imp 2581 76
imp 2582 76
all 2583
imp 2584 76
imp 2585 76
all 2586
imp 2587 76
imp 2588 161
all 2589
all 2590
all 2591
= 457 764
imp 2593 76
all 2594
imp 2595 76
imp 2596 76
imp 762 2597
imp 2598 76
imp 2599 776
imp 2600 76
imp 2601 76
imp 754 2602
imp 2603 76
imp 2604 76
imp 701 2605
imp 2606 76
imp 2607 76
imp 587 2608
imp 2609 76
imp 2610 76
imp 401 2611
imp 2612 76
imp 2613 76
all 2614
imp 2615 76
imp 2616 76
all 2617
imp 2618 76
imp 2619 76
all 2620
imp 2621 76
imp 2622 76
all 2623
imp 2624 76
imp 2625 76
all 2626
imp 2627 76
imp 380 2628
imp 2629 809
imp 2630 76
imp 2631 830
imp 2632 76
imp 2633 76
imp 296 2634
imp 2635 76
imp 2636 76
all 2637
imp 2638 76
imp 2639 76
all 2640
imp 2641 76
imp 371 2642
all 2643
imp 2644 76
imp 366 2645
imp 2646 76
imp 2647 76
imp 332 2648
imp 2649 76
imp 2650 76
all 2651
imp 2652 76
imp 2653 76
all 2654
imp 2655 76
imp 2656 830
imp 2657 76
imp 2658 76
imp 296 2659
imp 2660 76
imp 2661 76
all 2662
imp 2663 76
imp 2664 76
all 2665
imp 2666 76
imp 349 2667
all 2668
imp 2669 76
imp 345 2670
imp 2671 76
imp 2672 76
imp 332 2673
imp 2674 76
imp 2675 76
all 2676
imp 2677 76
imp 2678 76
all 2679
imp 2680 76
imp 2681 161
all 2682
all 2683
all 2684
all 2685
hyp
spec 886 114 2687
spec 2686 99 2688
spec 2592 17 2689
spec 2509 5 2690
spec 2322 0 2691
spec 2281 1 2692
mp 2263 2693 2687
intro 2694
gen 2695
mp 2265 2266 2696
* 5 1301
s 2698
+ 2699 1
= 2700 438
imp 2701 76
all 2702
imp 2703 76
+ 443 2698
= 114 2705
imp 2706 76
all 2707
imp 2708 76
imp 2709 76
imp 2704 2710
imp 2711 76
imp 267 2712
imp 706 2713
all 2714
all 2715
imp 2716 743
imp 2717 76
imp 2718 76
imp 427 2719
imp 2720 76
imp 2721 76
all 2722
imp 2723 76
imp 2724 76
all 2725
imp 2726 76
imp 2727 2424
imp 2728 76
imp 2729 76
imp 701 2730
imp 2731 76
imp 2732 76
imp 2406 2733
imp 2734 76
imp 2735 76
imp 2341 2736
imp 2737 76
imp 2738 76
all 2739
imp 2740 76
imp 2741 76
all 2742
imp 2743 76
imp 2744 76
all 2745
imp 2746 76
imp 2747 76
all 2748
imp 2749 76
imp 2750 76
all 2751
imp 2752 76
imp 2326 2753
imp 2754 2454
imp 2755 76
imp 2756 830
imp 2757 76
imp 2758 76
imp 296 2759
imp 2760 76
imp 2761 76
all 2762
imp 2763 76
imp 2764 76
all 2765
imp 2766 76
imp 349 2767
all 2768
imp 2769 76
imp 345 2770
imp 2771 76
imp 2772 76
imp 332 2773
imp 2774 76
imp 2775 76
all 2776
imp 2777 76
imp 2778 76
all 2779
imp 2780 76
imp 2781 830
imp 2782 76
imp 2783 76
imp 296 2784
imp 2785 76
imp 2786 76
all 2787
imp 2788 76
imp 2789 76
all 2790
imp 2791 76
imp 1159 2792
all 2793
imp 2794 76
imp 1155 2795
imp 2796 76
imp 2797 76
imp 332 2798
imp 2799 76
imp 2800 76
all 2801
imp 2802 76
imp 2803 76
all 2804
imp 2805 76
= 1418 410
imp 2807 76
all 2808
imp 2809 76
= 381 486
imp 2811 76
all 2812
imp 2813 76
= 388 726
imp 2814 2815
+ 486 1
= 2817 372
imp 2818 76
all 2819
imp 2820 76
imp 2821 397
imp 2822 76
imp 2816 2823
imp 2824 76
+ 1595 1
= 2826 372
imp 2827 76
all 2828
imp 2829 76
imp 2830 408
= 411 382
= 147 1301
imp 2833 76
all 2834
imp 2835 76
imp 2836 452
all 2837
all 2838
* 1200 5
s 2840
= 456 2841
imp 2842 76
all 2843
imp 2844 76
* 1 2841
+ 2846 200
= 17 2847
imp 2848 76
all 2849
imp 2850 76
imp 2851 76
imp 2845 2852
imp 2853 76
imp 2854 76
imp 2839 2855
imp 2856 76
imp 2857 76
imp 427 2858
imp 2859 76
imp 2860 76
all 2861
imp 2862 76
imp 2863 76
all 2864
imp 2865 76
imp 2866 566
imp 2867 76
imp 2868 76
imp 2832 2869
imp 2870 76
imp 2871 76
all 2872
imp 2873 76
imp 2874 76
all 2875
imp 2876 76
imp 2877 76
all 2878
imp 2879 76
imp 2880 76
all 2881
imp 2882 76
imp 2814 2883
imp 2884 76
imp 2831 2885
imp 2886 76
* 5 382
s 2888
+ 2889 1
= 2890 438
imp 2891 76
all 2892
imp 2893 76
+ 443 2888
= 114 2895
imp 2896 76
all 2897
imp 2898 76
imp 2899 76
imp 2894 2900
imp 2901 76
imp 267 2902
imp 1575 2903
all 2904
all 2905
imp 2906 1611
imp 2907 76
imp 2908 76
imp 427 2909
imp 2910 76
imp 2911 76
all 2912
imp 2913 76
imp 2914 76
all 2915
imp 2916 76
* 755 702
s 2918
= 7 2919
imp 2920 76
all 2921
imp 2922 76
* 1 2919
+ 2924 5
= 389 2925
imp 2926 76
all 2927
imp 2928 76
imp 2929 76
imp 2923 2930
imp 2931 76
imp 2932 776
imp 2933 76
imp 2934 76
imp 2917 2935
imp 2936 76
imp 2937 76
imp 1571 2938
imp 2939 76
imp 2940 76
imp 2887 2941
imp 2942 76
imp 2943 76
imp 2825 2944
imp 2945 76
imp 2946 76
all 2947
imp 2948 76
imp 2949 76
all 2950
imp 2951 76
imp 2952 76
all 2953
imp 2954 76
imp 2955 76
all 2956
imp 2957 76
imp 2958 76
all 2959
imp 2960 76
imp 2810 2961
imp 2810 76
imp 2963 161
imp 2964 76
imp 2962 2965
imp 2966 76
imp 2967 830
imp 2968 76
imp 2969 76
imp 296 2970
imp 2971 76
imp 2972 76
all 2973
imp 2974 76
imp 2975 76
all 2976
imp 2977 76
imp 349 2978
all 2979
imp 2980 76
imp 345 2981
imp 2982 76
imp 2983 76
imp 332 2984
imp 2985 76
imp 2986 76
all 2987
imp 2988 76
imp 2989 76
all 2990
imp 2991 76
imp 2992 1699
imp 2993 76
imp 2994 76
imp 2806 2995
imp 2996 76
imp 2997 76
all 2998
imp 2999 76
imp 3000 76
all 3001
s 201
* 3003 5
s 3004
= 333 3005
imp 3006 76
all 3007
imp 3008 76
* 1 3005
+ 3010 99
= 17 3011
imp 3012 76
all 3013
imp 3014 76
imp 3015 76
imp 3009 3016
imp 3017 76
= 7 530
imp 3019 76
all 3020
imp 3021 76
imp 349 1104
all 3023
imp 3024 76
imp 345 3025
imp 3026 76
imp 3027 76
imp 332 3028
imp 3029 76
imp 3030 76
all 3031
imp 3032 76
imp 3033 76
all 3034
imp 3035 76
imp 3036 830
imp 3037 76
imp 3038 76
imp 296 3039
imp 3040 76
imp 3041 76
all 3042
imp 3043 76
imp 3044 76
all 3045
imp 3046 76
imp 3022 3047
all 3048
imp 3049 76
imp 3018 3050
imp 3051 76
imp 3052 76
imp 332 3053
imp 3054 76
imp 3055 76
all 3056
imp 3057 76
imp 3058 76
all 3059
imp 3060 76
= 199 1398
imp 3062 76
all 3063
imp 3064 76
+ 1403 114
= 17 3066
imp 3067 76
all 3068
imp 3069 76
imp 3070 76
imp 3065 3071
imp 3072 76
imp 349 1356
all 3074
imp 3075 76
imp 345 3076
imp 3077 76
imp 3078 76
imp 332 3079
imp 3080 76
imp 3081 76
all 3082
imp 3083 76
imp 3084 76
all 3085
imp 3086 76
imp 3087 830
imp 3088 76
imp 3089 76
imp 296 3090
imp 3091 76
imp 3092 76
all 3093
imp 3094 76
imp 3095 76
all 3096
imp 3097 76
imp 1415 3098
all 3099
imp 3100 76
imp 3073 3101
imp 3102 76
imp 3103 76
imp 332 3104
imp 3105 76
imp 3106 76
all 3107
imp 3108 76
imp 3109 76
all 3110
imp 3111 76
+ 99 367
s 3113
+ 3114 1
= 3115 1160
imp 3116 76
all 3117
imp 3118 76
= 456 726
imp 3120 76
all 3121
imp 3122 76
imp 3123 593
+ 726 1
= 3125 200
imp 3126 76
all 3127
imp 3128 76
+ 389 99
= 3130 372
= 147 954
imp 3132 76
all 3133
imp 3134 76
imp 3135 452
all 3136
all 3137
* 2342 5
s 3139
= 199 3140
imp 3141 76
all 3142
imp 3143 76
* 1 3140
+ 3145 114
= 17 3146
imp 3147 76
all 3148
imp 3149 76
imp 3150 76
imp 3144 3151
imp 3152 76
imp 3153 76
imp 3138 3154
imp 3155 76
imp 3156 76
imp 427 3157
imp 3158 76
imp 3159 76
all 3160
imp 3161 76
imp 3162 76
all 3163
imp 3164 76
imp 3165 677
imp 3166 76
imp 3167 76
imp 636 3168
imp 3169 76
imp 3170 76
imp 3131 3171
imp 3172 76
imp 3173 76
all 3174
imp 3175 76
imp 3176 76
all 3177
imp 3178 76
imp 3179 76
all 3180
imp 3181 76
imp 3182 76
all 3183
imp 3184 76
imp 3129 3185
imp 3186 76
imp 3124 3187
imp 3188 76
= 147 382
imp 3190 76
all 3191
imp 3192 76
imp 3193 1591
all 3194
all 3195
* 1438 5
s 3197
= 199 3198
imp 3199 76
all 3200
imp 3201 76
* 1 3198
+ 3203 114
= 17 3204
imp 3205 76
all 3206
imp 3207 76
imp 3208 76
imp 3202 3209
imp 3210 76
imp 3211 76
imp 3196 3212
imp 3213 76
imp 3214 76
imp 427 3215
imp 3216 76
imp 3217 76
all 3218
imp 3219 76
imp 3220 76
all 3221
imp 3222 76
imp 3223 1640
imp 3224 76
imp 3225 76
imp 3189 3226
imp 3227 76
imp 3228 76
imp 1501 3229
imp 3230 76
imp 3231 76
imp 1437 3232
imp 3233 76
imp 3234 76
all 3235
imp 3236 76
imp 3237 76
all 3238
imp 3239 76
imp 3240 76
all 3241
imp 3242 76
imp 3243 76
all 3244
imp 3245 76
imp 3246 76
all 3247
imp 3248 76
imp 3119 3249
imp 3119 76
imp 3251 161
imp 3252 76
imp 3250 3253
imp 3254 76
imp 3255 830
imp 3256 76
imp 3257 76
imp 296 3258
imp 3259 76
imp 3260 76
all 3261
imp 3262 76
imp 3263 76
all 3264
imp 3265 76
imp 349 3266
all 3267
imp 3268 76
imp 345 3269
imp 3270 76
imp 3271 76
imp 332 3272
imp 3273 76
imp 3274 76
all 3275
imp 3276 76
imp 3277 76
all 3278
imp 3279 76
imp 3280 1699
imp 3281 76
imp 3282 76
imp 3112 3283
imp 3284 76
imp 3285 76
all 3286
imp 3287 76
imp 3288 76
all 3289
imp 3290 76
imp 3061 3291
imp 907 2792
all 3293
imp 3294 76
imp 903 3295
imp 3296 76
imp 3297 76
imp 332 3298
imp 3299 76
imp 3300 76
all 3301
imp 3302 76
imp 3303 76
all 3304
imp 3305 76
= 375 389
imp 3307 76
all 3308
imp 3309 76
= 381 954
imp 3311 76
all 3312
imp 3313 76
= 388 412
imp 3314 3315
+ 954 1
= 3317 372
imp 3318 76
all 3319
imp 3320 76
imp 3321 397
imp 3322 76
imp 3316 3323
imp 3324 76
+ 1453 1
= 3326 372
imp 3327 76
all 3328
imp 3329 76
imp 3330 408
= 411 964
v n31
= 147 3333
imp 3334 76
all 3335
imp 3336 76
imp 3337 452
all 3338
all 3339
s 2350
* 3341 5
s 3342
= 456 3343
imp 3344 76
all 3345
imp 3346 76
* 1 3343
+ 3348 200
= 17 3349
imp 3350 76
all 3351
imp 3352 76
imp 3353 76
imp 3347 3354
imp 3355 76
imp 3356 76
imp 3340 3357
imp 3358 76
imp 3359 76
imp 427 3360
imp 3361 76
imp 3362 76
all 3363
imp 3364 76
imp 3365 76
all 3366
imp 3367 76
imp 3368 566
imp 3369 76
imp 3370 76
imp 3332 3371
imp 3372 76
imp 3373 76
all 3374
imp 3375 76
imp 3376 76
all 3377
imp 3378 76
imp 3379 76
all 3380
imp 3381 76
imp 3382 76
all 3383
imp 3384 76
imp 3314 3385
imp 3386 76
imp 3331 3387
imp 3388 76
* 5 964
s 3390
+ 3391 1
= 3392 438
imp 3393 76
all 3394
imp 3395 76
+ 443 3390
= 114 3397
imp 3398 76
all 3399
imp 3400 76
imp 3401 76
imp 3396 3402
imp 3403 76
imp 267 3404
imp 706 3405
all 3406
all 3407
imp 3408 743
imp 3409 76
imp 3410 76
imp 427 3411
imp 3412 76
imp 3413 76
all 3414
imp 3415 76
imp 3416 76
all 3417
imp 3418 76
* 755 1301
s 3420
= 7 3421
imp 3422 76
all 3423
imp 3424 76
* 1 3421
+ 3426 5
= 457 3427
imp 3428 76
all 3429
imp 3430 76
imp 3431 76
imp 3425 3432
imp 3433 76
imp 3434 776
imp 3435 76
imp 3436 76
imp 3419 3437
imp 3438 76
imp 3439 76
imp 701 3440
imp 3441 76
imp 3442 76
imp 3389 3443
imp 3444 76
imp 3445 76
imp 3325 3446
imp 3447 76
imp 3448 76
all 3449
imp 3450 76
imp 3451 76
all 3452
imp 3453 76
imp 3454 76
all 3455
imp 3456 76
imp 3457 76
all 3458
imp 3459 76
imp 3460 76
all 3461
imp 3462 76
imp 3310 3463
imp 3310 76
imp 3465 161
imp 3466 76
imp 3464 3467
imp 3468 76
imp 3469 830
imp 3470 76
imp 3471 76
imp 296 3472
imp 3473 76
imp 3474 76
all 3475
imp 3476 76
imp 3477 76
all 3478
imp 3479 76
imp 349 3480
all 3481
imp 3482 76
imp 345 3483
imp 3484 76
imp 3485 76
imp 332 3486
imp 3487 76
imp 3488 76
all 3489
imp 3490 76
imp 3491 76
all 3492
imp 3493 76
imp 3494 830
imp 3495 76
imp 3496 76
imp 296 3497
imp 3498 76
imp 3499 76
all 3500
imp 3501 76
imp 3502 76
all 3503
imp 3504 76
imp 1159 3505
all 3506
imp 3507 76
imp 1155 3508
imp 3509 76
imp 3510 76
imp 332 3511
imp 3512 76
imp 3513 76
all 3514
imp 3515 76
imp 3516 76
all 3517
imp 3518 76
= 1418 588
imp 3520 76
all 3521
imp 3522 76
imp 1575 2149
all 3524
all 3525
imp 3526 1611
imp 3527 76
imp 3528 76
imp 427 3529
imp 3530 76
imp 3531 76
all 3532
imp 3533 76
imp 3534 76
all 3535
imp 3536 76
imp 3537 2181
imp 3538 76
imp 3539 76
imp 1571 3540
imp 3541 76
imp 3542 76
imp 2133 3543
imp 3544 76
imp 3545 76
imp 2070 3546
imp 3547 76
imp 3548 76
all 3549
imp 3550 76
imp 3551 76
all 3552
imp 3553 76
imp 3554 76
all 3555
imp 3556 76
imp 3557 76
all 3558
imp 3559 76
imp 3560 76
all 3561
imp 3562 76
imp 3523 3563
imp 3523 76
imp 3565 161
imp 3566 76
imp 3564 3567
imp 3568 76
imp 3569 830
imp 3570 76
imp 3571 76
imp 296 3572
imp 3573 76
imp 3574 76
all 3575
imp 3576 76
imp 3577 76
all 3578
imp 3579 76
imp 349 3580
all 3581
imp 3582 76
imp 345 3583
imp 3584 76
imp 3585 76
imp 332 3586
imp 3587 76
imp 3588 76
all 3589
imp 3590 76
imp 3591 76
all 3592
imp 3593 76
imp 3594 1699
imp 3595 76
imp 3596 76
imp 3519 3597
imp 3598 76
imp 3599 76
all 3600
imp 3601 76
imp 3602 76
all 3603
imp 3604 76
imp 3306 3605
all 3606
imp 927 1356
all 3608
imp 3609 76
imp 923 3610
imp 3611 76
imp 3612 76
imp 332 3613
imp 3614 76
imp 3615 76
all 3616
imp 3617 76
imp 3618 76
all 3619
imp 3620 76
imp 3621 830
imp 3622 76
imp 3623 76
imp 296 3624
imp 3625 76
imp 3626 76
all 3627
imp 3628 76
imp 3629 76
all 3630
imp 3631 76
imp 907 3632
all 3633
imp 3634 76
imp 903 3635
imp 3636 76
imp 3637 76
imp 332 3638
imp 3639 76
imp 3640 76
all 3641
imp 3642 76
imp 3643 76
all 3644
imp 3645 76
= 375 382
imp 3647 76
all 3648
imp 3649 76
= 381 1301
imp 3651 76
all 3652
imp 3653 76
= 388 954
imp 3654 3655
+ 1301 1
= 3657 372
imp 3658 76
all 3659
imp 3660 76
imp 3661 397
imp 3662 76
imp 3656 3663
imp 3664 76
+ 2085 1
= 3666 372
imp 3667 76
all 3668
imp 3669 76
imp 3670 408
= 411 428
v n32
= 147 3673
imp 3674 76
all 3675
imp 3676 76
imp 3677 452
all 3678
all 3679
s 1208
* 3681 5
s 3682
= 456 3683
imp 3684 76
all 3685
imp 3686 76
* 1 3683
+ 3688 200
= 17 3689
imp 3690 76
all 3691
imp 3692 76
imp 3693 76
imp 3687 3694
imp 3695 76
imp 3696 76
imp 3680 3697
imp 3698 76
imp 3699 76
imp 427 3700
imp 3701 76
imp 3702 76
all 3703
imp 3704 76
imp 3705 76
all 3706
imp 3707 76
imp 3708 566
imp 3709 76
imp 3710 76
imp 3672 3711
imp 3712 76
imp 3713 76
all 3714
imp 3715 76
imp 3716 76
all 3717
imp 3718 76
imp 3719 76
all 3720
imp 3721 76
imp 3722 76
all 3723
imp 3724 76
imp 3654 3725
imp 3726 76
imp 3671 3727
imp 3728 76
* 5 428
s 3730
+ 3731 1
= 3732 438
imp 3733 76
all 3734
imp 3735 76
+ 443 3730
= 114 3737
imp 3738 76
all 3739
imp 3740 76
imp 3741 76
imp 3736 3742
imp 3743 76
imp 267 3744
imp 706 3745
all 3746
all 3747
imp 3748 743
imp 3749 76
imp 3750 76
imp 427 3751
imp 3752 76
imp 3753 76
all 3754
imp 3755 76
imp 3756 76
all 3757
imp 3758 76
* 755 457
s 3760
= 7 3761
imp 3762 76
all 3763
imp 3764 76
* 1 3761
+ 3766 5
= 964 3767
imp 3768 76
all 3769
imp 3770 76
imp 3771 76
imp 3765 3772
imp 3773 76
imp 3774 776
imp 3775 76
imp 3776 76
imp 3759 3777
imp 3778 76
imp 3779 76
imp 701 3780
imp 3781 76
imp 3782 76
imp 3729 3783
imp 3784 76
imp 3785 76
imp 3665 3786
imp 3787 76
imp 3788 76
all 3789
imp 3790 76
imp 3791 76
all 3792
imp 3793 76
imp 3794 76
all 3795
imp 3796 76
imp 3797 76
all 3798
imp 3799 76
imp 3800 76
all 3801
imp 3802 76
imp 3650 3803
imp 3650 76
imp 3805 161
imp 3806 76
imp 3804 3807
imp 3808 76
imp 3809 830
imp 3810 76
imp 3811 76
imp 296 3812
imp 3813 76
imp 3814 76
all 3815
imp 3816 76
imp 3817 76
all 3818
imp 3819 76
imp 1180 3820
all 3821
imp 3822 76
imp 1176 3823
imp 3824 76
imp 3825 76
imp 332 3826
imp 3827 76
imp 3828 76
all 3829
imp 3830 76
imp 3831 76
all 3832
imp 3833 76
imp 3834 830
imp 3835 76
imp 3836 76
imp 296 3837
imp 3838 76
imp 3839 76
all 3840
imp 3841 76
imp 3842 76
all 3843
imp 3844 76
imp 1159 3845
all 3846
imp 3847 76
imp 1155 3848
imp 3849 76
imp 3850 76
imp 332 3851
imp 3852 76
imp 3853 76
all 3854
imp 3855 76
imp 3856 76
all 3857
imp 3858 76
= 1418 376
imp 3860 76
all 3861
imp 3862 76
imp 1575 722
all 3864
all 3865
imp 3866 1611
imp 3867 76
imp 3868 76
imp 427 3869
imp 3870 76
imp 3871 76
all 3872
imp 3873 76
imp 3874 76
all 3875
imp 3876 76
imp 3877 779
imp 3878 76
imp 3879 76
imp 1571 3880
imp 3881 76
imp 3882 76
imp 587 3883
imp 3884 76
imp 3885 76
imp 401 3886
imp 3887 76
imp 3888 76
all 3889
imp 3890 76
imp 3891 76
all 3892
imp 3893 76
imp 3894 76
all 3895
imp 3896 76
imp 3897 76
all 3898
imp 3899 76
imp 3900 76
all 3901
imp 3902 76
imp 3863 3903
imp 3863 76
imp 3905 161
imp 3906 76
imp 3904 3907
imp 3908 76
imp 3909 830
imp 3910 76
imp 3911 76
imp 296 3912
imp 3913 76
imp 3914 76
all 3915
imp 3916 76
imp 3917 76
all 3918
imp 3919 76
imp 1415 3920
all 3921
imp 3922 76
imp 1411 3923
imp 3924 76
imp 3925 76
imp 332 3926
imp 3927 76
imp 3928 76
all 3929
imp 3930 76
imp 3931 76
all 3932
imp 3933 76
imp 3934 1699
imp 3935 76
imp 3936 76
imp 3859 3937
imp 3938 76
imp 3939 76
all 3940
imp 3941 76
imp 3942 76
all 3943
imp 3944 76
imp 3646 3945
all 3946
all 3947
imp 1043 3437
imp 3949 76
imp 3950 76
imp 701 3951
imp 3952 76
imp 3953 76
imp 3389 3954
imp 3955 76
imp 3956 76
imp 3325 3957
imp 3958 76
imp 3959 76
all 3960
imp 3961 76
imp 3962 76
all 3963
imp 3964 76
imp 3965 76
all 3966
imp 3967 76
imp 3968 76
all 3969
imp 3970 76
imp 3971 76
all 3972
imp 3973 76
imp 3310 3974
imp 3975 3467
imp 3976 76
imp 3977 830
imp 3978 76
imp 3979 76
imp 296 3980
imp 3981 76
imp 3982 76
all 3983
imp 3984 76
imp 3985 76
all 3986
imp 3987 76
imp 927 3988
all 3989
imp 3990 76
imp 923 3991
imp 3992 76
imp 3993 76
imp 332 3994
imp 3995 76
imp 3996 76
all 3997
imp 3998 76
imp 3999 76
all 4000
imp 4001 76
imp 4002 830
imp 4003 76
imp 4004 76
imp 296 4005
imp 4006 76
imp 4007 76
all 4008
imp 4009 76
imp 4010 76
all 4011
imp 4012 76
imp 907 4013
all 4014
imp 4015 76
imp 903 4016
imp 4017 76
imp 4018 76
imp 332 4019
imp 4020 76
imp 4021 76
all 4022
imp 4023 76
imp 4024 76
all 4025
imp 4026 76
= 375 756
imp 4028 76
all 4029
imp 4030 76
= 381 457
imp 4032 76
all 4033
imp 4034 76
= 388 1301
imp 4035 4036
+ 457 1
= 4038 372
imp 4039 76
all 4040
imp 4041 76
imp 4042 397
imp 4043 76
imp 4037 4044
imp 4045 76
+ 458 1
= 4047 372
imp 4048 76
all 4049
imp 4050 76
imp 4051 408
= 411 956
v n33
= 147 4054
imp 4055 76
all 4056
imp 4057 76
imp 4058 452
all 4059
all 4060
s 3333
* 4062 5
s 4063
= 456 4064
imp 4065 76
all 4066
imp 4067 76
* 1 4064
+ 4069 200
= 17 4070
imp 4071 76
all 4072
imp 4073 76
imp 4074 76
imp 4068 4075
imp 4076 76
imp 4077 76
imp 4061 4078
imp 4079 76
imp 4080 76
imp 427 4081
imp 4082 76
imp 4083 76
all 4084
imp 4085 76
imp 4086 76
all 4087
imp 4088 76
imp 4089 566
imp 4090 76
imp 4091 76
imp 4053 4092
imp 4093 76
imp 4094 76
all 4095
imp 4096 76
imp 4097 76
all 4098
imp 4099 76
imp 4100 76
all 4101
imp 4102 76
imp 4103 76
all 4104
imp 4105 76
imp 4035 4106
imp 4107 76
imp 4052 4108
imp 4109 76
* 755 964
s 4111
= 7 4112
imp 4113 76
all 4114
imp 4115 76
* 1 4112
+ 4117 5
= 428 4118
imp 4119 76
all 4120
imp 4121 76
imp 4122 76
imp 4116 4123
imp 4124 76
imp 4125 776
imp 4126 76
imp 4127 76
imp 1294 4128
imp 4129 76
imp 4130 76
imp 701 4131
imp 4132 76
imp 4133 76
imp 4110 4134
imp 4135 76
imp 4136 76
imp 4046 4137
imp 4138 76
imp 4139 76
all 4140
imp 4141 76
imp 4142 76
all 4143
imp 4144 76
imp 4145 76
all 4146
imp 4147 76
imp 4148 76
all 4149
imp 4150 76
imp 4151 76
all 4152
imp 4153 76
imp 4031 4154
imp 4031 76
imp 4156 161
imp 4157 76
imp 4155 4158
imp 4159 76
imp 4160 830
imp 4161 76
imp 4162 76
imp 296 4163
imp 4164 76
imp 4165 76
all 4166
imp 4167 76
imp 4168 76
all 4169
imp 4170 76
imp 1180 4171
all 4172
imp 4173 76
imp 1176 4174
imp 4175 76
imp 4176 76
imp 332 4177
imp 4178 76
imp 4179 76
all 4180
imp 4181 76
imp 4182 76
all 4183
imp 4184 76
imp 4185 830
imp 4186 76
imp 4187 76
imp 296 4188
imp 4189 76
imp 4190 76
all 4191
imp 4192 76
imp 4193 76
all 4194
imp 4195 76
imp 1159 4196
all 4197
imp 4198 76
imp 1155 4199
imp 4200 76
imp 4201 76
imp 332 4202
imp 4203 76
imp 4204 76
all 4205
imp 4206 76
imp 4207 76
all 4208
imp 4209 76
= 1418 726
imp 4211 76
all 4212
imp 4213 76
imp 1622 1061
imp 4215 76
imp 4216 76
imp 1571 4217
imp 4218 76
imp 4219 76
imp 1013 4220
imp 4221 76
imp 4222 76
imp 946 4223
imp 4224 76
imp 4225 76
all 4226
imp 4227 76
imp 4228 76
all 4229
imp 4230 76
imp 4231 76
all 4232
imp 4233 76
imp 4234 76
all 4235
imp 4236 76
imp 4237 76
all 4238
imp 4239 76
imp 4214 4240
imp 4214 76
imp 4242 161
imp 4243 76
imp 4241 4244
imp 4245 76
imp 4246 830
imp 4247 76
imp 4248 76
imp 296 4249
imp 4250 76
imp 4251 76
all 4252
imp 4253 76
imp 4254 76
all 4255
imp 4256 76
imp 1415 4257
all 4258
imp 4259 76
imp 1411 4260
imp 4261 76
imp 4262 76
imp 332 4263
imp 4264 76
imp 4265 76
all 4266
imp 4267 76
imp 4268 76
all 4269
imp 4270 76
imp 4271 1699
imp 4272 76
imp 4273 76
imp 4210 4274
imp 4275 76
imp 4276 76
all 4277
imp 4278 76
imp 4279 76
all 4280
imp 4281 76
imp 4027 4282
all 4283
all 4284
all 4285
imp 1043 3777
imp 4287 76
imp 4288 76
imp 701 4289
imp 4290 76
imp 4291 76
imp 1013 4292
imp 4293 76
imp 4294 76
imp 946 4295
imp 4296 76
imp 4297 76
all 4298
imp 4299 76
imp 4300 76
all 4301
imp 4302 76
imp 4303 76
all 4304
imp 4305 76
imp 4306 76
all 4307
imp 4308 76
imp 4309 76
all 4310
imp 4311 76
imp 931 4312
imp 4313 1091
imp 4314 76
imp 4315 830
imp 4316 76
imp 4317 76
imp 296 4318
imp 4319 76
imp 4320 76
all 4321
imp 4322 76
imp 4323 76
all 4324
imp 4325 76
imp 927 4326
all 4327
imp 4328 76
imp 923 4329
imp 4330 76
imp 4331 76
imp 332 4332
imp 4333 76
imp 4334 76
all 4335
imp 4336 76
imp 4337 76
all 4338
imp 4339 76
imp 4340 830
imp 4341 76
imp 4342 76
imp 296 4343
imp 4344 76
imp 4345 76
all 4346
imp 4347 76
imp 4348 76
all 4349
imp 4350 76
imp 907 4351
all 4352
imp 4353 76
imp 903 4354
imp 4355 76
imp 4356 76
imp 332 4357
imp 4358 76
imp 4359 76
all 4360
imp 4361 76
imp 4362 76
all 4363
imp 4364 76
* 755 428
s 4366
= 7 4367
imp 4368 76
all 4369
imp 4370 76
* 1 4367
+ 4372 5
= 956 4373
imp 4374 76
all 4375
imp 4376 76
imp 4377 76
imp 4371 4378
imp 4379 76
imp 4380 776
imp 4381 76
imp 4382 76
imp 1294 4383
imp 4384 76
imp 4385 76
imp 701 4386
imp 4387 76
imp 4388 76
imp 1264 4389
imp 4390 76
imp 4391 76
imp 1199 4392
imp 4393 76
imp 4394 76
all 4395
imp 4396 76
imp 4397 76
all 4398
imp 4399 76
imp 4400 76
all 4401
imp 4402 76
imp 4403 76
all 4404
imp 4405 76
imp 4406 76
all 4407
imp 4408 76
imp 1184 4409
imp 4410 1343
imp 4411 76
imp 4412 830
imp 4413 76
imp 4414 76
imp 296 4415
imp 4416 76
imp 4417 76
all 4418
imp 4419 76
imp 4420 76
all 4421
imp 4422 76
imp 1180 4423
all 4424
imp 4425 76
imp 1176 4426
imp 4427 76
imp 4428 76
imp 332 4429
imp 4430 76
imp 4431 76
all 4432
imp 4433 76
imp 4434 76
all 4435
imp 4436 76
imp 4437 830
imp 4438 76
imp 4439 76
imp 296 4440
imp 4441 76
imp 4442 76
all 4443
imp 4444 76
imp 4445 76
all 4446
imp 4447 76
imp 1159 4448
all 4449
imp 4450 76
imp 1155 4451
imp 4452 76
imp 4453 76
imp 332 4454
imp 4455 76
imp 4456 76
all 4457
imp 4458 76
imp 4459 76
all 4460
imp 4461 76
imp 1622 2424
imp 4463 76
imp 4464 76
imp 1571 4465
imp 4466 76
imp 4467 76
imp 1501 4468
imp 4469 76
imp 4470 76
imp 1437 4471
imp 4472 76
imp 4473 76
all 4474
imp 4475 76
imp 4476 76
all 4477
imp 4478 76
imp 4479 76
all 4480
imp 4481 76
imp 4482 76
all 4483
imp 4484 76
imp 4485 76
all 4486
imp 4487 76
imp 1422 4488
imp 4489 1670
imp 4490 76
imp 4491 830
imp 4492 76
imp 4493 76
imp 296 4494
imp 4495 76
imp 4496 76
all 4497
imp 4498 76
imp 4499 76
all 4500
imp 4501 76
imp 1415 4502
all 4503
imp 4504 76
imp 1411 4505
imp 4506 76
imp 4507 76
imp 332 4508
imp 4509 76
imp 4510 76
all 4511
imp 4512 76
imp 4513 76
all 4514
imp 4515 76
imp 4516 1699
imp 4517 76
imp 4518 76
imp 4462 4519
imp 4520 76
imp 4521 76
all 4522
imp 4523 76
imp 4524 76
all 4525
imp 4526 76
imp 4365 4527
all 4528
all 4529
all 4530
all 4531
= 428 1051
imp 4533 76
all 4534
imp 4535 76
imp 4536 76
imp 1049 4537
imp 4538 76
imp 4539 776
imp 4540 76
imp 4541 76
imp 1043 4542
imp 4543 76
imp 4544 76
imp 701 4545
imp 4546 76
imp 4547 76
imp 1013 4548
imp 4549 76
imp 4550 76
imp 946 4551
imp 4552 76
imp 4553 76
all 4554
imp 4555 76
imp 4556 76
all 4557
imp 4558 76
imp 4559 76
all 4560
imp 4561 76
imp 4562 76
all 4563
imp 4564 76
imp 4565 76
all 4566
imp 4567 76
imp 931 4568
imp 4569 1091
imp 4570 76
imp 4571 830
imp 4572 76
imp 4573 76
imp 296 4574
imp 4575 76
imp 4576 76
all 4577
imp 4578 76
imp 4579 76
all 4580
imp 4581 76
imp 927 4582
all 4583
imp 4584 76
imp 923 4585
imp 4586 76
imp 4587 76
imp 332 4588
imp 4589 76
imp 4590 76
all 4591
imp 4592 76
imp 4593 76
all 4594
imp 4595 76
imp 4596 830
imp 4597 76
imp 4598 76
imp 296 4599
imp 4600 76
imp 4601 76
all 4602
imp 4603 76
imp 4604 76
all 4605
imp 4606 76
imp 907 4607
all 4608
imp 4609 76
imp 903 4610
imp 4611 76
imp 4612 76
imp 332 4613
imp 4614 76
imp 4615 76
all 4616
imp 4617 76
imp 4618 76
all 4619
imp 4620 76
= 2350 1303
imp 4622 76
all 4623
imp 4624 76
imp 4625 76
imp 1300 4626
imp 4627 76
imp 4628 776
imp 4629 76
imp 4630 76
imp 1294 4631
imp 4632 76
imp 4633 76
imp 701 4634
imp 4635 76
imp 4636 76
imp 1264 4637
imp 4638 76
imp 4639 76
imp 1199 4640
imp 4641 76
imp 4642 76
all 4643
imp 4644 76
imp 4645 76
all 4646
imp 4647 76
imp 4648 76
all 4649
imp 4650 76
imp 4651 76
all 4652
imp 4653 76
imp 4654 76
all 4655
imp 4656 76
imp 1184 4657
imp 4658 1343
imp 4659 76
imp 4660 830
imp 4661 76
imp 4662 76
imp 296 4663
imp 4664 76
imp 4665 76
all 4666
imp 4667 76
imp 4668 76
all 4669
imp 4670 76
imp 1180 4671
all 4672
imp 4673 76
imp 1176 4674
imp 4675 76
imp 4676 76
imp 332 4677
imp 4678 76
imp 4679 76
all 4680
imp 4681 76
imp 4682 76
all 4683
imp 4684 76
imp 4685 830
imp 4686 76
imp 4687 76
imp 296 4688
imp 4689 76
imp 4690 76
all 4691
imp 4692 76
imp 4693 76
all 4694
imp 4695 76
imp 1159 4696
all 4697
imp 4698 76
imp 1155 4699
imp 4700 76
imp 4701 76
imp 332 4702
imp 4703 76
imp 4704 76
all 4705
imp 4706 76
imp 4707 76
all 4708
imp 4709 76
= 1301 1630
imp 4711 76
all 4712
imp 4713 76
imp 4714 76
imp 1628 4715
imp 4716 76
imp 4717 776
imp 4718 76
imp 4719 76
imp 1622 4720
imp 4721 76
imp 4722 76
imp 1571 4723
imp 4724 76
imp 4725 76
imp 1501 4726
imp 4727 76
imp 4728 76
imp 1437 4729
imp 4730 76
imp 4731 76
all 4732
imp 4733 76
imp 4734 76
all 4735
imp 4736 76
imp 4737 76
all 4738
imp 4739 76
imp 4740 76
all 4741
imp 4742 76
imp 4743 76
all 4744
imp 4745 76
imp 1422 4746
imp 4747 1670
imp 4748 76
imp 4749 830
imp 4750 76
imp 4751 76
imp 296 4752
imp 4753 76
imp 4754 76
all 4755
imp 4756 76
imp 4757 76
all 4758
imp 4759 76
imp 1415 4760
all 4761
imp 4762 76
imp 1411 4763
imp 4764 76
imp 4765 76
imp 332 4766
imp 4767 76
imp 4768 76
all 4769
imp 4770 76
imp 4771 76
all 4772
imp 4773 76
imp 4774 1699
imp 4775 76
imp 4776 76
imp 4710 4777
imp 4778 76
imp 4779 76
all 4780
imp 4781 76
imp 4782 76
all 4783
imp 4784 76
imp 4621 4785
all 4786
all 4787
all 4788
all 4789
all 4790
spec 1717 200 2687
spec 4791 114 4792
spec 4532 99 4793
spec 4286 17 4794
spec 3948 0 4795
spec 3607 5 4796
spec 3292 1 4797
mp 2047 4798 2687
= 5 0
= 99 1
= 13 0
= 1 17
imp 1411 3101
imp 4804 76
imp 4805 76
imp 332 4806
imp 4807 76
imp 4808 76
all 4809
imp 4810 76
imp 4811 76
all 4812
imp 4813 76
imp 4814 161
spec 4815 5 2687
mp 2806 4816 2687
refl 5
law 4818
subst 4803 5 0 4817 4819
= 2 0
= 1 5
imp 3280 161
= 1721 588
imp 4824 76
all 4825
imp 4826 76
imp 490 2149
all 4828
all 4829
imp 4830 510
imp 4831 76
imp 4832 76
imp 427 4833
imp 4834 76
imp 4835 76
all 4836
imp 4837 76
imp 4838 76
all 4839
imp 4840 76
imp 4841 2181
imp 4842 76
imp 4843 76
imp 1862 4844
imp 4845 76
imp 4846 76
imp 2133 4847
imp 4848 76
imp 4849 76
imp 2070 4850
imp 4851 76
imp 4852 76
all 4853
imp 4854 76
imp 4855 76
all 4856
imp 4857 76
imp 4858 76
all 4859
imp 4860 76
imp 4861 76
all 4862
imp 4863 76
imp 4864 76
all 4865
imp 4866 76
imp 4827 4867
imp 4827 76
imp 4869 161
imp 4870 76
imp 4868 4871
imp 4872 76
imp 4873 830
imp 4874 76
imp 4875 76
imp 296 4876
imp 4877 76
imp 4878 76
all 4879
imp 4880 76
imp 4881 76
all 4882
imp 4883 76
imp 349 4884
all 4885
imp 4886 76
imp 345 4887
imp 4888 76
imp 4889 76
imp 332 4890
imp 4891 76
imp 4892 76
all 4893
imp 4894 76
imp 4895 76
all 4896
imp 4897 76
imp 4898 161
all 4899
= 1721 376
imp 4901 76
all 4902
imp 4903 76
imp 1892 779
imp 4905 76
imp 4906 76
imp 1862 4907
imp 4908 76
imp 4909 76
imp 587 4910
imp 4911 76
imp 4912 76
imp 401 4913
imp 4914 76
imp 4915 76
all 4916
imp 4917 76
imp 4918 76
all 4919
imp 4920 76
imp 4921 76
all 4922
imp 4923 76
imp 4924 76
all 4925
imp 4926 76
imp 4927 76
all 4928
imp 4929 76
imp 4904 4930
imp 4904 76
imp 4932 161
imp 4933 76
imp 4931 4934
imp 4935 76
imp 4936 830
imp 4937 76
imp 4938 76
imp 296 4939
imp 4940 76
imp 4941 76
all 4942
imp 4943 76
imp 4944 76
all 4945
imp 4946 76
imp 349 4947
all 4948
imp 4949 76
imp 345 4950
imp 4951 76
imp 4952 76
imp 332 4953
imp 4954 76
imp 4955 76
all 4956
imp 4957 76
imp 4958 76
all 4959
imp 4960 76
imp 4961 161
all 4962
all 4963
imp 1892 1061
imp 4965 76
imp 4966 76
imp 1862 4967
imp 4968 76
imp 4969 76
imp 1791 4970
imp 4971 76
imp 4972 76
imp 1739 4973
imp 4974 76
imp 4975 76
all 4976
imp 4977 76
imp 4978 76
all 4979
imp 4980 76
imp 4981 76
all 4982
imp 4983 76
imp 4984 76
all 4985
imp 4986 76
imp 4987 76
all 4988
imp 4989 76
imp 1725 4990
imp 4991 1940
imp 4992 76
imp 4993 830
imp 4994 76
imp 4995 76
imp 296 4996
imp 4997 76
imp 4998 76
all 4999
imp 5000 76
imp 5001 76
all 5002
imp 5003 76
imp 349 5004
all 5005
imp 5006 76
imp 345 5007
imp 5008 76
imp 5009 76
imp 332 5010
imp 5011 76
imp 5012 76
all 5013
imp 5014 76
imp 5015 76
all 5016
imp 5017 76
imp 5018 161
all 5019
all 5020
all 5021
= 954 1900
imp 5023 76
all 5024
imp 5025 76
imp 5026 76
imp 1898 5027
imp 5028 76
imp 5029 776
imp 5030 76
imp 5031 76
imp 1892 5032
imp 5033 76
imp 5034 76
imp 1862 5035
imp 5036 76
imp 5037 76
imp 1791 5038
imp 5039 76
imp 5040 76
imp 1739 5041
imp 5042 76
imp 5043 76
all 5044
imp 5045 76
imp 5046 76
all 5047
imp 5048 76
imp 5049 76
all 5050
imp 5051 76
imp 5052 76
all 5053
imp 5054 76
imp 5055 76
all 5056
imp 5057 76
imp 1725 5058
imp 5059 1940
imp 5060 76
imp 5061 830
imp 5062 76
imp 5063 76
imp 296 5064
imp 5065 76
imp 5066 76
all 5067
imp 5068 76
imp 5069 76
all 5070
imp 5071 76
imp 349 5072
all 5073
imp 5074 76
imp 345 5075
imp 5076 76
imp 5077 76
imp 332 5078
imp 5079 76
imp 5080 76
all 5081
imp 5082 76
imp 5083 76
all 5084
imp 5085 76
imp 5086 161
all 5087
all 5088
all 5089
all 5090
spec 1973 387 2687
spec 5091 529 5092
spec 5022 200 5093
spec 4964 114 5094
spec 4900 99 5095
spec 4823 1 5096
mp 2992 5097 2687
refl 1
law 5099
subst 4822 1 0 5098 5100
add0 0
law 5102
subst 4821 0 1 5101 5103
subst 4802 0 5 4820 5104
subst 4801 8 0 5105 2687
intro 5106
mp 1698 2687 2687
intro 5108
intro 5109
mp 2993 2687 5110
intro 5111
dne 5112
mp 1698 5107 5113
intro 5114
mp 2992 2687 2687
intro 5116
intro 5117
mp 2993 2687 5118
intro 5119
dne 5120
mp 2992 5115 5121
intro 5122
mp 2994 2687 2687
intro 5124
intro 5125
mp 2996 2687 5126
intro 5127
dne 5128
mp 2994 5123 5129
intro 5130
mp 2806 2687 2687
intro 5132
intro 5133
mp 2996 2687 5134
intro 5135
dne 5136
mp 2806 5131 5137
intro 5138
mp 2997 5139 2687
mp 593 2687 5140
intro 5141
gen 5142
mp 2999 2687 5143
intro 5144
dne 5145
mp 4800 2687 5146
intro 5147
gen 5148
mp 3002 4799 5149
intro 5150
dne 5151
intro 5152
gen 5153
intro 5154
gen 5155
mp 2051 2697 5156
gen 5157
gen 5158
gen 5159
gen 5160
intro 5161
* 316 17
s 5163
= 199 5164
imp 5165 76
all 5166
imp 5167 76
* 1 5164
+ 5169 114
= 99 5170
imp 5171 76
all 5172
imp 5173 76
imp 5174 76
imp 5168 5175
imp 5176 76
= 7 5164
imp 5178 76
all 5179
imp 5180 76
+ 5169 5
= 99 5182
imp 5183 76
all 5184
imp 5185 76
imp 5186 76
imp 5181 5187
imp 5188 76
imp 5189 4801
imp 5177 5190
* 316 99
s 5192
= 147 5193
imp 5194 76
all 5195
imp 5196 76
* 1 5193
+ 5198 17
= 114 5199
imp 5200 76
all 5201
imp 5202 76
imp 5203 76
imp 5197 5204
imp 5205 76
= 7 5193
imp 5207 76
all 5208
imp 5209 76
+ 5198 5
= 114 5211
imp 5212 76
all 5213
imp 5214 76
imp 5215 76
imp 5210 5216
imp 5217 76
imp 5218 91
imp 5206 5219
all 5220
= 529 289
imp 5222 76
all 5223
imp 5224 76
imp 5225 76
imp 287 5226
imp 5227 76
= 529 301
imp 5229 76
all 5230
imp 5231 76
imp 5232 76
imp 300 5233
imp 5234 76
imp 5235 91
imp 5228 5236
all 5237
all 5238
all 5239
spec 314 5 2687
spec 5240 1 5241
spec 312 0 5242
spec 5221 17 5243
spec 5191 0 5244
mp 345 5245 2687
mp 332 5246 2687
intro 5247
mp 1955 2687 2687
intro 5249
intro 5250
mp 1957 2687 5251
intro 5252
dne 5253
mp 1955 5248 5254
intro 5255
mp 345 2687 2687
intro 5257
intro 5258
mp 1957 2687 5259
intro 5260
dne 5261
mp 345 5256 5262
intro 5263
mp 1958 2687 2687
intro 5265
intro 5266
mp 1960 2687 5267
intro 5268
dne 5269
mp 1958 5264 5270
intro 5271
mp 332 2687 2687
intro 5273
intro 5274
mp 1960 2687 5275
intro 5276
dne 5277
mp 332 5272 5278
intro 5279
mp 1961 5280 2687
mp 593 2687 5281
intro 5282
gen 5283
mp 1963 2687 5284
intro 5285
dne 5286
mp 4800 2687 5287
intro 5288
gen 5289
mp 1966 2687 5290
intro 5291
dne 5292
intro 5293
gen 5294
gen 5295
gen 5296
gen 5297
gen 5298
gen 5299
mp 1974 5162 5300
intro 5301
s 588
* 5303 5
s 5304
= 333 5305
imp 5306 76
all 5307
imp 5308 76
* 1 5305
+ 5310 99
= 17 5311
imp 5312 76
all 5313
imp 5314 76
imp 5315 76
imp 5309 5316
imp 5317 76
= 7 376
imp 5319 76
all 5320
imp 5321 76
imp 5322 3480
all 5323
imp 5324 76
imp 5318 5325
imp 5326 76
imp 5327 76
imp 332 5328
imp 5329 76
imp 5330 76
all 5331
imp 5332 76
imp 5333 76
all 5334
imp 5335 76
imp 5336 830
imp 5337 76
imp 5338 76
imp 296 5339
imp 5340 76
imp 5341 76
all 5342
imp 5343 76
imp 5344 76
all 5345
imp 5346 76
imp 1415 5347
all 5348
imp 5349 76
imp 3073 5350
imp 5351 76
imp 5352 76
imp 332 5353
imp 5354 76
imp 5355 76
all 5356
imp 5357 76
imp 5358 76
all 5359
imp 5360 76
* 755 5
s 5362
= 333 5363
imp 5364 76
all 5365
imp 5366 76
* 1 5363
+ 5368 99
= 17 5369
imp 5370 76
all 5371
imp 5372 76
imp 5373 76
imp 5367 5374
imp 5375 76
= 7 350
imp 5377 76
all 5378
imp 5379 76
= 3115 588
imp 5381 76
all 5382
imp 5383 76
imp 3193 2149
all 5385
all 5386
imp 5387 3212
imp 5388 76
imp 5389 76
imp 427 5390
imp 5391 76
imp 5392 76
all 5393
imp 5394 76
imp 5395 76
all 5396
imp 5397 76
imp 5398 2181
imp 5399 76
imp 5400 76
imp 3189 5401
imp 5402 76
imp 5403 76
imp 2133 5404
imp 5405 76
imp 5406 76
imp 2070 5407
imp 5408 76
imp 5409 76
all 5410
imp 5411 76
imp 5412 76
all 5413
imp 5414 76
imp 5415 76
all 5416
imp 5417 76
imp 5418 76
all 5419
imp 5420 76
imp 5421 76
all 5422
imp 5423 76
imp 5384 5424
imp 5384 76
imp 5426 161
imp 5427 76
imp 5425 5428
imp 5429 76
imp 5430 830
imp 5431 76
imp 5432 76
imp 296 5433
imp 5434 76
imp 5435 76
all 5436
imp 5437 76
imp 5438 76
all 5439
imp 5440 76
imp 5380 5441
all 5442
imp 5443 76
imp 5376 5444
imp 5445 76
imp 5446 76
imp 332 5447
imp 5448 76
imp 5449 76
all 5450
imp 5451 76
imp 5452 76
all 5453
imp 5454 76
= 99 8
imp 5456 76
imp 5455 5457
imp 5458 76
imp 5459 76
imp 5361 5460
imp 5461 76
imp 5462 76
all 5463
imp 5464 76
imp 5465 76
all 5466
imp 5467 76
= 199 5363
imp 5469 76
all 5470
imp 5471 76
+ 5368 114
= 17 5473
imp 5474 76
all 5475
imp 5476 76
imp 5477 76
imp 5472 5478
imp 5479 76
= 333 496
imp 5481 76
all 5482
imp 5483 76
+ 501 99
= 17 5485
imp 5486 76
all 5487
imp 5488 76
imp 5489 76
imp 5484 5490
imp 5491 76
= 7 726
imp 5493 76
all 5494
imp 5495 76
imp 5496 3820
all 5497
imp 5498 76
imp 5492 5499
imp 5500 76
imp 5501 76
imp 332 5502
imp 5503 76
imp 5504 76
all 5505
imp 5506 76
imp 5507 76
all 5508
imp 5509 76
imp 5510 830
imp 5511 76
imp 5512 76
imp 296 5513
imp 5514 76
imp 5515 76
all 5516
imp 5517 76
imp 5518 76
all 5519
imp 5520 76
imp 5380 5521
all 5522
imp 5523 76
imp 5480 5524
imp 5525 76
imp 5526 76
imp 332 5527
imp 5528 76
imp 5529 76
all 5530
imp 5531 76
imp 5532 76
all 5533
imp 5534 76
+ 99 410
s 5536
+ 5537 1
= 5538 376
imp 5539 76
all 5540
imp 5541 76
= 456 486
imp 5543 76
all 5544
imp 5545 76
imp 5546 593
= 2817 200
imp 5548 76
all 5549
imp 5550 76
+ 382 99
= 5552 372
= 199 2841
imp 5554 76
all 5555
imp 5556 76
+ 2846 114
= 17 5558
imp 5559 76
all 5560
imp 5561 76
imp 5562 76
imp 5557 5563
imp 5564 76
imp 5565 76
imp 2839 5566
imp 5567 76
imp 5568 76
imp 427 5569
imp 5570 76
imp 5571 76
all 5572
imp 5573 76
imp 5574 76
all 5575
imp 5576 76
imp 5577 677
imp 5578 76
imp 5579 76
imp 636 5580
imp 5581 76
imp 5582 76
imp 5553 5583
imp 5584 76
imp 5585 76
all 5586
imp 5587 76
imp 5588 76
all 5589
imp 5590 76
imp 5591 76
all 5592
imp 5593 76
imp 5594 76
all 5595
imp 5596 76
imp 5551 5597
imp 5598 76
imp 5547 5599
imp 5600 76
imp 1807 722
all 5602
all 5603
imp 5604 1827
imp 5605 76
imp 5606 76
imp 427 5607
imp 5608 76
imp 5609 76
all 5610
imp 5611 76
imp 5612 76
all 5613
imp 5614 76
imp 5615 779
imp 5616 76
imp 5617 76
imp 5601 5618
imp 5619 76
imp 5620 76
imp 587 5621
imp 5622 76
imp 5623 76
imp 401 5624
imp 5625 76
imp 5626 76
all 5627
imp 5628 76
imp 5629 76
all 5630
imp 5631 76
imp 5632 76
all 5633
imp 5634 76
imp 5635 76
all 5636
imp 5637 76
imp 5638 76
all 5639
imp 5640 76
imp 5542 5641
imp 5542 76
imp 5643 161
imp 5644 76
imp 5642 5645
imp 5646 76
imp 5647 830
imp 5648 76
imp 5649 76
imp 296 5650
imp 5651 76
imp 5652 76
all 5653
imp 5654 76
imp 5655 76
all 5656
imp 5657 76
imp 371 5658
all 5659
imp 5660 76
imp 366 5661
imp 5662 76
imp 5663 76
imp 332 5664
imp 5665 76
imp 5666 76
all 5667
imp 5668 76
imp 5669 76
all 5670
imp 5671 76
= 114 8
imp 5673 76
imp 5672 5674
imp 5675 76
imp 5676 76
imp 5535 5677
imp 5678 76
imp 5679 76
all 5680
imp 5681 76
imp 5682 76
all 5683
imp 5684 76
* 530 99
s 5686
= 147 5687
imp 5688 76
all 5689
imp 5690 76
* 1 5687
+ 5692 17
= 114 5693
imp 5694 76
all 5695
imp 5696 76
imp 5697 76
imp 5691 5698
imp 5699 76
s 530
* 5701 99
s 5702
= 813 5703
imp 5704 76
all 5705
imp 5706 76
* 1 5703
+ 5708 18
= 114 5709
imp 5710 76
all 5711
imp 5712 76
imp 5713 76
imp 5707 5714
imp 5715 76
imp 5716 76
imp 5672 5717
imp 5718 76
imp 5719 76
imp 5700 5720
imp 5721 76
imp 5722 76
all 5723
imp 5724 76
imp 5725 76
all 5726
= 199 198
imp 5728 76
all 5729
imp 5730 76
spec 1130 99 2687
spec 79 221 2687
mp 5731 5732 5733
= 199 353
imp 5735 76
all 5736
imp 5737 76
+ 358 114
= 17 5739
imp 5740 76
all 5741
imp 5742 76
imp 5743 76
imp 5738 5744
imp 5745 76
= 333 729
imp 5747 76
all 5748
imp 5749 76
+ 734 99
= 17 5751
imp 5752 76
all 5753
imp 5754 76
imp 5755 76
imp 5750 5756
imp 5757 76
= 7 486
imp 5759 76
all 5760
imp 5761 76
* 5 956
s 5763
+ 5764 1
= 5765 438
imp 5766 76
all 5767
imp 5768 76
+ 443 5763
= 114 5770
imp 5771 76
all 5772
imp 5773 76
imp 5774 76
imp 5769 5775
imp 5776 76
imp 267 5777
imp 706 5778
all 5779
all 5780
imp 5781 743
imp 5782 76
imp 5783 76
imp 427 5784
imp 5785 76
imp 5786 76
all 5787
imp 5788 76
imp 5789 76
all 5790
imp 5791 76
imp 5792 4128
imp 5793 76
imp 5794 76
imp 701 5795
imp 5796 76
imp 5797 76
imp 4110 5798
imp 5799 76
imp 5800 76
imp 4046 5801
imp 5802 76
imp 5803 76
all 5804
imp 5805 76
imp 5806 76
all 5807
imp 5808 76
imp 5809 76
all 5810
imp 5811 76
imp 5812 76
all 5813
imp 5814 76
imp 5815 76
all 5816
imp 5817 76
imp 4031 5818
imp 5819 4158
imp 5820 76
imp 5821 830
imp 5822 76
imp 5823 76
imp 296 5824
imp 5825 76
imp 5826 76
all 5827
imp 5828 76
imp 5829 76
all 5830
imp 5831 76
imp 5762 5832
all 5833
imp 5834 76
imp 5758 5835
imp 5836 76
imp 5837 76
imp 332 5838
imp 5839 76
imp 5840 76
all 5841
imp 5842 76
imp 5843 76
all 5844
imp 5845 76
imp 5846 830
imp 5847 76
imp 5848 76
imp 296 5849
imp 5850 76
imp 5851 76
all 5852
imp 5853 76
imp 5854 76
all 5855
imp 5856 76
imp 371 5857
all 5858
imp 5859 76
imp 5746 5860
imp 5861 76
imp 5862 76
imp 332 5863
imp 5864 76
imp 5865 76
all 5866
imp 5867 76
imp 5868 76
all 5869
imp 5870 76
+ 99 1160
s 5872
+ 5873 1
= 5874 726
imp 5875 76
all 5876
imp 5877 76
= 456 702
imp 5879 76
all 5880
imp 5881 76
imp 5882 593
= 1429 200
imp 5884 76
all 5885
imp 5886 76
+ 756 99
= 5888 372
= 199 1455
imp 5890 76
all 5891
imp 5892 76
+ 1460 114
= 17 5894
imp 5895 76
all 5896
imp 5897 76
imp 5898 76
imp 5893 5899
imp 5900 76
imp 5901 76
imp 1452 5902
imp 5903 76
imp 5904 76
imp 427 5905
imp 5906 76
imp 5907 76
all 5908
imp 5909 76
imp 5910 76
all 5911
imp 5912 76
imp 5913 677
imp 5914 76
imp 5915 76
imp 636 5916
imp 5917 76
imp 5918 76
imp 5889 5919
imp 5920 76
imp 5921 76
all 5922
imp 5923 76
imp 5924 76
all 5925
imp 5926 76
imp 5927 76
all 5928
imp 5929 76
imp 5930 76
all 5931
imp 5932 76
imp 5887 5933
imp 5934 76
imp 5883 5935
imp 5936 76
imp 641 1029
all 5938
all 5939
imp 5940 660
imp 5941 76
imp 5942 76
imp 427 5943
imp 5944 76
imp 5945 76
all 5946
imp 5947 76
imp 5948 76
all 5949
imp 5950 76
imp 5951 1061
imp 5952 76
imp 5953 76
imp 5937 5954
imp 5955 76
imp 5956 76
imp 1013 5957
imp 5958 76
imp 5959 76
imp 946 5960
imp 5961 76
imp 5962 76
all 5963
imp 5964 76
imp 5965 76
all 5966
imp 5967 76
imp 5968 76
all 5969
imp 5970 76
imp 5971 76
all 5972
imp 5973 76
imp 5974 76
all 5975
imp 5976 76
imp 5878 5977
imp 5878 76
imp 5979 161
imp 5980 76
imp 5978 5981
imp 5982 76
imp 5983 830
imp 5984 76
imp 5985 76
imp 296 5986
imp 5987 76
imp 5988 76
all 5989
imp 5990 76
imp 5991 76
all 5992
imp 5993 76
imp 927 5994
all 5995
imp 5996 76
imp 923 5997
imp 5998 76
imp 5999 76
imp 332 6000
imp 6001 76
imp 6002 76
all 6003
imp 6004 76
imp 6005 76
all 6006
imp 6007 76
= 200 8
imp 6009 76
imp 6008 6010
imp 6011 76
imp 6012 76
imp 5871 6013
imp 6014 76
imp 6015 76
all 6016
imp 6017 76
imp 6018 76
all 6019
imp 6020 76
= 199 910
imp 6022 76
all 6023
imp 6024 76
+ 915 114
= 17 6026
imp 6027 76
all 6028
imp 6029 76
imp 6030 76
imp 6025 6031
imp 6032 76
= 333 1597
imp 6034 76
all 6035
imp 6036 76
+ 1602 99
= 17 6038
imp 6039 76
all 6040
imp 6041 76
imp 6042 76
imp 6037 6043
imp 6044 76
= 7 702
imp 6046 76
all 6047
imp 6048 76
= 375 637
imp 6050 76
all 6051
imp 6052 76
= 381 964
imp 6054 76
all 6055
imp 6056 76
= 388 457
imp 6057 6058
+ 964 1
= 6060 372
imp 6061 76
all 6062
imp 6063 76
imp 6064 397
imp 6065 76
imp 6059 6066
imp 6067 76
+ 965 1
= 6069 372
imp 6070 76
all 6071
imp 6072 76
imp 6073 408
= 411 2350
v n34
= 147 6076
imp 6077 76
all 6078
imp 6079 76
imp 6080 452
all 6081
all 6082
s 3673
* 6084 5
s 6085
= 456 6086
imp 6087 76
all 6088
imp 6089 76
* 1 6086
+ 6091 200
= 17 6092
imp 6093 76
all 6094
imp 6095 76
imp 6096 76
imp 6090 6097
imp 6098 76
imp 6099 76
imp 6083 6100
imp 6101 76
imp 6102 76
imp 427 6103
imp 6104 76
imp 6105 76
all 6106
imp 6107 76
imp 6108 76
all 6109
imp 6110 76
imp 6111 566
imp 6112 76
imp 6113 76
imp 6075 6114
imp 6115 76
imp 6116 76
all 6117
imp 6118 76
imp 6119 76
all 6120
imp 6121 76
imp 6122 76
all 6123
imp 6124 76
imp 6125 76
all 6126
imp 6127 76
imp 6057 6128
imp 6129 76
imp 6074 6130
imp 6131 76
* 5 2350
s 6133
+ 6134 1
= 6135 438
imp 6136 76
all 6137
imp 6138 76
+ 443 6133
= 114 6140
imp 6141 76
all 6142
imp 6143 76
imp 6144 76
imp 6139 6145
imp 6146 76
imp 267 6147
imp 706 6148
all 6149
all 6150
imp 6151 743
imp 6152 76
imp 6153 76
imp 427 6154
imp 6155 76
imp 6156 76
all 6157
imp 6158 76
imp 6159 76
all 6160
imp 6161 76
imp 6162 4383
imp 6163 76
imp 6164 76
imp 701 6165
imp 6166 76
imp 6167 76
imp 6132 6168
imp 6169 76
imp 6170 76
imp 6068 6171
imp 6172 76
imp 6173 76
all 6174
imp 6175 76
imp 6176 76
all 6177
imp 6178 76
imp 6179 76
all 6180
imp 6181 76
imp 6182 76
all 6183
imp 6184 76
imp 6185 76
all 6186
imp 6187 76
imp 6053 6188
imp 6053 76
imp 6190 161
imp 6191 76
imp 6189 6192
imp 6193 76
imp 6194 830
imp 6195 76
imp 6196 76
imp 296 6197
imp 6198 76
imp 6199 76
all 6200
imp 6201 76
imp 6202 76
all 6203
imp 6204 76
imp 6049 6205
all 6206
imp 6207 76
imp 6045 6208
imp 6209 76
imp 6210 76
imp 332 6211
imp 6212 76
imp 6213 76
all 6214
imp 6215 76
imp 6216 76
all 6217
imp 6218 76
imp 6219 830
imp 6220 76
imp 6221 76
imp 296 6222
imp 6223 76
imp 6224 76
all 6225
imp 6226 76
imp 6227 76
all 6228
imp 6229 76
imp 927 6230
all 6231
imp 6232 76
imp 6033 6233
imp 6234 76
imp 6235 76
imp 332 6236
imp 6237 76
imp 6238 76
all 6239
imp 6240 76
imp 6241 76
all 6242
imp 6243 76
= 333 611
imp 6245 76
all 6246
imp 6247 76
+ 616 99
= 17 6249
imp 6250 76
all 6251
imp 6252 76
imp 6253 76
imp 6248 6254
imp 6255 76
= 7 1160
imp 6257 76
all 6258
imp 6259 76
+ 99 588
s 6261
+ 6262 1
= 6263 486
imp 6264 76
all 6265
imp 6266 76
= 456 389
imp 6268 76
all 6269
imp 6270 76
imp 6271 593
= 2062 200
imp 6273 76
all 6274
imp 6275 76
+ 637 99
= 6277 372
= 199 2087
imp 6279 76
all 6280
imp 6281 76
+ 2092 114
= 17 6283
imp 6284 76
all 6285
imp 6286 76
imp 6287 76
imp 6282 6288
imp 6289 76
imp 6290 76
imp 2084 6291
imp 6292 76
imp 6293 76
imp 427 6294
imp 6295 76
imp 6296 76
all 6297
imp 6298 76
imp 6299 76
all 6300
imp 6301 76
imp 6302 677
imp 6303 76
imp 6304 76
imp 636 6305
imp 6306 76
imp 6307 76
imp 6278 6308
imp 6309 76
imp 6310 76
all 6311
imp 6312 76
imp 6313 76
all 6314
imp 6315 76
imp 6316 76
all 6317
imp 6318 76
imp 6319 76
all 6320
imp 6321 76
imp 6276 6322
imp 6323 76
imp 6272 6324
imp 6325 76
imp 1517 2713
all 6327
all 6328
imp 6329 1536
imp 6330 76
imp 6331 76
imp 427 6332
imp 6333 76
imp 6334 76
all 6335
imp 6336 76
imp 6337 76
all 6338
imp 6339 76
imp 6340 2424
imp 6341 76
imp 6342 76
imp 6326 6343
imp 6344 76
imp 6345 76
imp 2406 6346
imp 6347 76
imp 6348 76
imp 2341 6349
imp 6350 76
imp 6351 76
all 6352
imp 6353 76
imp 6354 76
all 6355
imp 6356 76
imp 6357 76
all 6358
imp 6359 76
imp 6360 76
all 6361
imp 6362 76
imp 6363 76
all 6364
imp 6365 76
imp 6267 6366
imp 6267 76
imp 6368 161
imp 6369 76
imp 6367 6370
imp 6371 76
imp 6372 830
imp 6373 76
imp 6374 76
imp 296 6375
imp 6376 76
imp 6377 76
all 6378
imp 6379 76
imp 6380 76
all 6381
imp 6382 76
imp 6260 6383
all 6384
imp 6385 76
imp 6256 6386
imp 6387 76
imp 6388 76
imp 332 6389
imp 6390 76
imp 6391 76
all 6392
imp 6393 76
imp 6394 76
all 6395
imp 6396 76
= 529 8
imp 6398 76
imp 6397 6399
imp 6400 76
imp 6401 76
imp 6244 6402
imp 6403 76
imp 6404 76
all 6405
imp 6406 76
imp 6407 76
all 6408
imp 6409 76
= 456 353
imp 6411 76
all 6412
imp 6413 76
+ 358 200
= 17 6415
imp 6416 76
all 6417
imp 6418 76
imp 6419 76
imp 6414 6420
imp 6421 76
imp 6422 5860
imp 6423 76
imp 6424 76
imp 332 6425
imp 6426 76
imp 6427 76
all 6428
imp 6429 76
imp 6430 76
all 6431
imp 6432 76
= 200 25
imp 6434 76
imp 6008 6435
imp 6436 76
imp 6437 76
imp 6433 6438
imp 6439 76
imp 6440 76
all 6441
imp 6442 76
spec 6408 5 2687
spec 6441 1 2687
= 200 325
imp 6446 76
all 6447
imp 6448 76
imp 6449 76
imp 323 6450
imp 6451 76
= 200 1404
imp 6453 76
all 6454
imp 6455 76
imp 6456 76
imp 1402 6457
imp 6458 76
= 372 289
imp 6460 76
all 6461
imp 6462 76
imp 6463 76
imp 287 6464
imp 6465 76
= 372 822
imp 6467 76
all 6468
imp 6469 76
imp 6470 76
imp 820 6471
imp 6472 76
imp 6473 76
imp 5336 6474
imp 6475 76
imp 6476 76
imp 6466 6477
imp 6478 76
imp 6479 76
all 6480
imp 6481 76
imp 6482 76
all 6483
imp 6484 76
imp 1415 6485
all 6486
imp 6487 76
imp 6459 6488
imp 6489 76
imp 6490 76
imp 6452 6491
imp 6492 76
imp 6493 76
all 6494
imp 6495 76
spec 5533 99 2687
= 317 5193
imp 6498 76
all 6499
imp 6500 76
+ 5198 0
= 114 6502
imp 6503 76
all 6504
imp 6505 76
imp 6506 76
imp 6501 6507
imp 6508 76
* 221 529
s 6510
= 147 6511
imp 6512 76
all 6513
imp 6514 76
* 1 6511
+ 6516 17
= 387 6517
imp 6518 76
all 6519
imp 6520 76
imp 6521 76
imp 6515 6522
imp 6523 76
* 814 529
s 6525
= 813 6526
imp 6527 76
all 6528
imp 6529 76
* 1 6526
+ 6531 18
= 387 6532
imp 6533 76
all 6534
imp 6535 76
imp 6536 76
imp 6530 6537
imp 6538 76
imp 6539 76
imp 1370 6540
imp 6541 76
imp 6542 76
imp 6524 6543
imp 6544 76
imp 6545 76
all 6546
imp 6547 76
imp 6548 76
all 6549
imp 6550 76
imp 1159 6551
all 6552
imp 6553 76
imp 5700 6554
imp 6555 76
imp 6556 76
imp 6509 6557
imp 6558 76
spec 6494 17 2687
mp 6509 2687 2687
mp 5700 2687 2687
= 7 1396
imp 6563 76
all 6564
imp 6565 76
= 7 755
imp 6567 76
all 6568
imp 6569 76
* 221 387
s 6571
= 147 6572
imp 6573 76
all 6574
imp 6575 76
* 1 6572
+ 6577 17
= 372 6578
imp 6579 76
all 6580
imp 6581 76
imp 6582 76
imp 6576 6583
imp 6584 76
* 814 387
s 6586
= 813 6587
imp 6588 76
all 6589
imp 6590 76
* 1 6587
+ 6592 18
= 372 6593
imp 6594 76
all 6595
imp 6596 76
imp 6597 76
imp 6591 6598
imp 6599 76
imp 6600 76
imp 5336 6601
imp 6602 76
imp 6603 76
imp 6585 6604
imp 6605 76
imp 6606 76
all 6607
imp 6608 76
imp 6609 76
all 6610
imp 6611 76
imp 6570 6612
spec 6613 1 2687
+ 387 1
= 6615 1396
imp 6616 76
all 6617
imp 6618 76
= 381 5
imp 6620 76
all 6621
imp 6622 76
imp 6623 182
imp 525 6624
= 333 17
imp 6626 76
all 6627
imp 6628 76
= 333 5
imp 6630 76
all 6631
imp 6632 76
imp 95 6633
imp 6629 6634
all 6635
spec 112 163 2687
spec 6636 529 6637
spec 6625 530 6638
mp 1159 6639 2687
spec 89 529 2687
mp 6619 6640 6641
mp 6566 6614 6642
intro 6643
gen 6644
mp 6553 6562 6645
intro 6646
mp 6556 6561 6647
intro 6648
mp 6559 6560 6649
intro 6650
mp 6496 6497 6651
intro 6652
mp 5535 2687 6653
mp 5672 2687 2687
= 456 5703
imp 6656 76
all 6657
imp 6658 76
+ 5708 200
= 114 6660
imp 6661 76
all 6662
imp 6663 76
imp 6664 76
imp 6659 6665
imp 6666 76
+ 530 1
s 1396
* 6669 114
s 6670
= 6668 6671
imp 6672 76
all 6673
imp 6674 76
* 1 6671
+ 6676 529
= 200 6677
imp 6678 76
all 6679
imp 6680 76
imp 6681 76
imp 6675 6682
imp 6683 76
= 7 6671
imp 6685 76
all 6686
imp 6687 76
+ 6676 5
= 200 6689
imp 6690 76
all 6691
imp 6692 76
imp 6693 76
imp 6688 6694
imp 6695 76
= 200 1
imp 6696 6697
imp 6684 6698
s 755
* 6700 200
s 6701
= 147 6702
imp 6703 76
all 6704
imp 6705 76
* 1 6702
+ 6707 17
= 529 6708
imp 6709 76
all 6710
imp 6711 76
imp 6712 76
imp 6706 6713
imp 6714 76
= 7 6702
imp 6716 76
all 6717
imp 6718 76
+ 6707 5
= 529 6720
imp 6721 76
all 6722
imp 6723 76
imp 6724 76
imp 6719 6725
imp 6726 76
imp 6727 91
imp 6715 6728
all 6729
= 7 6511
imp 6731 76
all 6732
imp 6733 76
+ 6516 5
= 387 6735
imp 6736 76
all 6737
imp 6738 76
imp 6739 76
imp 6734 6740
imp 6741 76
imp 6742 91
imp 6524 6743
all 6744
all 6745
= 372 301
imp 6747 76
all 6748
imp 6749 76
imp 6750 76
imp 300 6751
imp 6752 76
imp 6753 91
imp 6466 6754
all 6755
all 6756
all 6757
spec 314 99 2687
spec 6758 17 6759
spec 6746 201 6760
spec 6730 114 6761
spec 6699 8 6762
mp 6667 6763 2687
mp 5716 6764 2687
mp 5673 6655 6765
intro 6766
mp 5676 6654 6767
intro 6768
mp 5679 6445 6769
intro 6770
mp 6443 6444 6771
intro 6772
intro 6773
mp 5716 2687 2687
intro 6775
intro 6776
mp 5718 2687 6777
intro 6778
dne 6779
mp 5716 6774 6780
intro 6781
intro 6655
intro 6783
mp 5718 2687 6784
intro 6785
dne 6786
mp 5672 6782 6787
intro 6788
mp 5719 2687 2687
intro 6790
intro 6791
mp 5721 2687 6792
intro 6793
dne 6794
mp 5719 6789 6795
intro 6796
intro 6562
intro 6798
mp 5721 2687 6799
intro 6800
dne 6801
mp 5700 6797 6802
intro 6803
mp 5722 6804 2687
mp 6410 2687 6805
intro 6806
gen 6807
mp 5724 2687 6808
intro 6809
dne 6810
mp 6021 2687 6811
intro 6812
gen 6813
mp 5727 5734 6814
intro 6815
dne 6816
intro 6817
mp 1131 2687 2687
intro 6819
intro 6820
mp 1133 2687 6821
intro 6822
dne 6823
mp 1131 6818 6824
intro 6825
mp 903 2687 2687
intro 6827
intro 6828
mp 1133 2687 6829
intro 6830
dne 6831
mp 903 6826 6832
intro 6833
mp 1134 2687 2687
intro 6835
intro 6836
mp 1136 2687 6837
intro 6838
dne 6839
mp 1134 6834 6840
intro 6841
mp 1136 2687 5275
intro 6843
dne 6844
mp 332 6842 6845
intro 6846
mp 1137 6847 2687
mp 5685 2687 6848
intro 6849
gen 6850
mp 1139 2687 6851
intro 6852
dne 6853
mp 5468 2687 6854
intro 6855
gen 6856
mp 1142 2687 6857
intro 6858
dne 6859
intro 6860
gen 6861
gen 6862
gen 6863
gen 6864
gen 6865
gen 6866
gen 6867
mp 1718 5302 6868
intro 6869
mp 868 2687 2687
intro 6871
intro 6872
mp 870 2687 6873
intro 6874
dne 6875
mp 868 5248 6876
intro 6877
mp 870 2687 5259
intro 6879
dne 6880
mp 345 6878 6881
intro 6882
mp 871 2687 2687
intro 6884
intro 6885
mp 873 2687 6886
intro 6887
dne 6888
mp 871 6883 6889
intro 6890
mp 873 2687 5275
intro 6892
dne 6893
mp 332 6891 6894
intro 6895
mp 874 6896 2687
mp 593 2687 6897
intro 6898
gen 6899
mp 876 2687 6900
intro 6901
dne 6902
mp 4800 2687 6903
intro 6904
gen 6905
mp 879 2687 6906
intro 6907
dne 6908
intro 6909
gen 6910
gen 6911
gen 6912
gen 6913
gen 6914
gen 6915
mp 887 6870 6916
intro 6917
* 283 1
+ 6919 5
= 6920 200
imp 6921 76
all 6922
imp 6923 76
imp 6924 76
imp 300 6925
imp 6926 76
+ 6919 17
= 6928 200
imp 6929 76
all 6930
imp 6931 76
imp 6932 76
imp 287 6933
imp 6934 76
* 198 200
s 6936
= 333 6937
imp 6938 76
all 6939
imp 6940 76
* 6937 1
+ 6942 99
= 6943 529
imp 6944 76
all 6945
imp 6946 76
imp 6947 76
imp 6941 6948
imp 6949 76
= 7 6937
imp 6951 76
all 6952
imp 6953 76
+ 6942 5
= 6955 529
imp 6956 76
all 6957
imp 6958 76
imp 6959 76
imp 6954 6960
imp 6961 76
= 17 1
imp 6962 6963
imp 6950 6964
* 201 529
s 6966
= 147 6967
imp 6968 76
all 6969
imp 6970 76
* 6967 1
+ 6972 17
= 6973 387
imp 6974 76
all 6975
imp 6976 76
imp 6977 76
imp 6971 6978
imp 6979 76
= 7 6967
imp 6981 76
all 6982
imp 6983 76
+ 6972 5
= 6985 387
imp 6986 76
all 6987
imp 6988 76
imp 6989 76
imp 6984 6990
imp 6991 76
imp 6992 91
imp 6980 6993
all 6994
= 227 372
imp 6996 76
all 6997
imp 6998 76
imp 6999 76
imp 225 7000
imp 7001 76
= 239 372
imp 7003 76
all 7004
imp 7005 76
imp 7006 76
imp 238 7007
imp 7008 76
imp 7009 91
imp 7002 7010
all 7011
all 7012
spec 251 114 2687
spec 7013 253 7014
spec 6995 5 7015
spec 6965 1 7016
* 1 6937
+ 7018 5
= 529 7019
imp 7020 76
all 7021
imp 7022 76
imp 7023 76
imp 6954 7024
imp 7025 76
imp 7026 6962
* 146 529
s 7028
= 7 7029
imp 7030 76
all 7031
imp 7032 76
* 1 7029
+ 7034 5
= 387 7035
imp 7036 76
all 7037
imp 7038 76
imp 7039 76
imp 7033 7040
imp 7041 76
* 7029 1
+ 7043 5
= 7044 387
imp 7045 76
all 7046
imp 7047 76
imp 7048 76
imp 7033 7049
imp 7050 76
imp 7042 7051
all 7052
= 372 260
imp 7054 76
all 7055
imp 7056 76
imp 7057 76
imp 258 7058
imp 7059 76
= 269 372
imp 7061 76
all 7062
imp 7063 76
imp 7064 76
imp 258 7065
imp 7066 76
imp 7060 7067
all 7068
all 7069
spec 280 114 2687
spec 7070 99 7071
spec 7053 17 7072
spec 7027 5 7073
mp 296 7074 2687
mp 6935 7017 7075
spec 7027 1 7073
mp 308 7077 2687
mp 6927 7076 7078
intro 7079
intro 7080
gen 7081
gen 7082
gen 7083
gen 7084
gen 7085
mp 315 6918 7086
intro 7087
mp 258 2687 2687
intro 7089
intro 7090
mp 266 2687 7091
intro 7092
dne 7093
mp 258 2687 7094
mp 264 2687 2687
intro 7096
intro 7097
mp 266 2687 7098
intro 7099
dne 7100
spec 6930 1 2687
* 283 5
+ 7103 17
= 7104 1
= 1 200
refl 114
law 7107
subst 7106 114 260 2687 7108
= 7104 42
= 6919 288
spec 59 254 2687
spec 7111 1 7112
refl 269
law 7114
subst 7110 268 259 7113 7115
subst 7105 260 114 7109 7116
mp 270 7102 7117
intro 7118
mp 6932 2687 7119
intro 7120
gen 7121
mp 263 7101 7122
intro 7123
dne 7124
mp 273 7095 7125
intro 7126
intro 7127
gen 7128
gen 7129
gen 7130
gen 7131
mp 281 7088 7132
intro 7133
imp 211 76
all 7135
= 99 17
+ 206 17
= 207 7138
+ 1 114
+ 1 99
= 7140 7141
= 114 99
imp 7142 7143
+ 1 200
= 7145 13
= 200 5
imp 7146 7147
all 7148
spec 46 99 2687
spec 7149 17 7150
spec 7144 206 7151
* 201 17
+ 7153 114
= 7154 1
= 529 1
* 201 1
+ 7157 99
+ 7153 99
= 7158 7159
= 8 99
imp 7161 76
all 7162
imp 7163 76
imp 7164 6963
imp 108 7165
spec 189 5 2687
spec 7166 1 7167
= 333 201
imp 7169 76
all 7170
imp 7171 76
= 199 530
imp 7173 76
all 7174
imp 7175 76
* 201 5
+ 7177 99
= 7178 529
+ 7157 114
= 7180 529
imp 7181 174
imp 7179 7182
imp 7176 7183
= 456 1396
imp 7185 76
all 7186
imp 7187 76
+ 531 114
= 7189 387
* 530 1
+ 7191 200
= 7192 387
imp 7193 174
imp 7190 7194
imp 7188 7195
all 7196
= 6668 755
imp 7198 76
all 7199
imp 7200 76
+ 1397 200
= 7202 372
* 1396 1
+ 7204 17
= 7205 372
imp 7206 174
imp 7203 7207
imp 7201 7208
all 7209
all 7210
= 199 351
imp 7212 76
all 7213
imp 7214 76
+ 5362 99
= 7216 350
* 755 1
+ 7218 17
= 7219 350
imp 7220 174
imp 7217 7221
imp 7215 7222
all 7223
all 7224
all 7225
= 207 367
= 210 367
imp 7228 174
imp 7227 7229
imp 205 7230
all 7231
all 7232
all 7233
all 7234
spec 219 200 2687
spec 7235 114 7236
spec 7226 17 7237
spec 7211 99 7238
spec 7197 1 7239
spec 7184 5 7240
mp 7172 7241 2687
mp 211 7242 2687
mp 208 7243 2687
mp 95 7168 7244
= 456 530
imp 7246 76
all 7247
imp 7248 76
= 7154 529
= 7158 529
imp 7251 7164
imp 7250 7252
imp 7249 7253
= 6668 1396
imp 7255 76
all 7256
imp 7257 76
+ 531 200
= 7259 387
+ 7191 114
= 7261 387
imp 7262 174
imp 7260 7263
imp 7258 7264
all 7265
+ 1396 1
= 7267 755
imp 7268 76
all 7269
imp 7270 76
+ 1397 529
= 7272 372
imp 7273 7207
imp 7271 7274
all 7275
all 7276
spec 7226 99 7237
spec 7277 17 7278
spec 7266 5 7279
spec 7254 1 7280
mp 205 7281 2687
mp 208 7282 2687
mp 211 7283 2687
mp 174 7245 7284
subst 4803 5 1 7285 4819
subst 4822 1 5 7286 5100
refl 7138
law 7288
subst 7160 5 1 7287 7289
= 1 7178
refl 210
law 7292
subst 7291 210 200 2687 7293
subst 7156 210 7138 7290 7294
subst 7155 200 7138 7295 2687
mp 7139 7152 7296
mp 7137 2687 7297
intro 7298
gen 7299
mp 7136 2687 7300
intro 7301
dne 7302
mp 37 2687 7303
intro 7304
gen 7305
mp 230 2687 7306
intro 7307
dne 7308
intro 7309
mp 243 2687 2687
intro 7311
intro 7312
mp 245 2687 7313
intro 7314
dne 7315
mp 243 7310 7316
intro 7317
mp 238 2687 2687
intro 7319
intro 7320
mp 245 2687 7321
intro 7322
dne 7323
mp 238 7318 7324
intro 7325
mp 246 7326 2687
intro 7327
mp 231 2687 2687
intro 7329
intro 7330
mp 233 2687 7331
intro 7332
dne 7333
mp 231 7328 7334
intro 7335
mp 225 2687 2687
intro 7337
intro 7338
mp 233 2687 7339
intro 7340
dne 7341
mp 225 7336 7342
intro 7343
mp 234 7344 2687
intro 7345
intro 7346
gen 7347
gen 7348
gen 7349
gen 7350
mp 252 7134 7351
intro 7352
s 7154
+ 7354 1
= 7355 7154
imp 7356 76
all 7357
imp 7358 76
spec 159 207 2687
+ 7178 1
= 7361 7154
imp 7362 76
all 7363
imp 7364 76
= 7355 7178
imp 7366 76
all 7367
imp 7368 76
+ 5686 200
s 7370
+ 7371 1
* 530 17
+ 7373 114
= 7372 7374
imp 7375 76
all 7376
imp 7377 76
+ 7374 1
= 7379 5
imp 7380 76
all 7381
imp 7382 76
= 7372 5
imp 7384 76
all 7385
imp 7386 76
imp 7383 7387
imp 7378 7388
* 1396 114
+ 7390 529
s 7391
+ 7392 1
= 7393 17
imp 7394 76
all 7395
imp 7396 76
= 7393 5
imp 7398 76
all 7399
imp 7400 76
imp 95 7401
imp 7397 7402
all 7403
s 207
spec 112 7405 2687
spec 7404 210 7406
spec 7389 207 7407
+ 7153 201
+ 7409 1
= 7410 7178
imp 7411 76
all 7412
imp 7413 76
= 7355 7409
imp 7415 76
all 7416
imp 7417 76
+ 5686 530
= 7372 7419
imp 7420 76
all 7421
imp 7422 76
+ 7419 1
= 7424 5
imp 7425 76
all 7426
imp 7427 76
imp 7428 7387
imp 7423 7429
+ 206 198
spec 7404 7431 7406
spec 7430 210 7432
+ 7153 198
+ 7434 1
= 7435 7409
imp 7436 76
all 7437
imp 7438 76
= 7355 7434
imp 7440 76
all 7441
imp 7442 76
+ 5686 201
= 7372 7444
imp 7445 76
all 7446
imp 7447 76
+ 7444 1
= 7449 5
imp 7450 76
all 7451
imp 7452 76
imp 7453 7387
imp 7448 7454
+ 206 221
spec 7404 7456 7406
spec 7455 7431 7457
= 7405 7456
= 7354 1
imp 7460 7387
spec 97 7405 2687
spec 7461 7456 7462
= 1 7434
addS 206 99
law 7465
refl 7456
law 7467
subst 7464 7456 7405 7466 7468
mp 7459 7463 7469
mp 7443 7458 7470
+ 7153 1
= 7472 7153
imp 7473 76
all 7474
imp 7475 76
+ 5686 1
= 7477 5686
imp 7478 76
all 7479
imp 7480 76
= 456 5
imp 7482 76
all 7483
imp 7484 76
+ 5686 5
= 7449 7486
imp 7487 76
all 7488
imp 7489 76
imp 7485 7490
imp 7481 7491
+ 7390 1
= 7493 7390
imp 7494 76
all 7495
imp 7496 76
+ 7390 17
+ 7498 1
+ 7390 5
= 7499 7500
imp 7501 76
all 7502
imp 7503 76
imp 95 7504
imp 7497 7505
all 7506
* 755 200
+ 7508 1
= 7509 99
imp 7510 76
all 7511
imp 7512 76
+ 7508 17
+ 7514 1
= 7515 122
imp 7516 76
all 7517
imp 7518 76
imp 95 7519
imp 7513 7520
all 7521
all 7522
spec 131 206 2687
spec 7523 206 7524
spec 7507 221 7525
spec 7492 198 7526
spec 79 206 2687
mp 7476 7527 7528
mp 205 7529 2687
mp 7439 7471 7530
mp 7418 7433 7531
+ 7177 1
= 7533 7178
imp 7534 76
all 7535
imp 7536 76
= 7410 7177
imp 7538 76
all 7539
imp 7540 76
= 7424 7373
imp 7542 76
all 7543
imp 7544 76
+ 7373 1
= 7546 5
imp 7547 76
all 7548
imp 7549 76
imp 7550 7428
imp 7545 7551
+ 7390 1396
+ 7553 1
= 7554 17
imp 7555 76
all 7556
imp 7557 76
= 7554 5
imp 7559 76
all 7560
imp 7561 76
imp 95 7562
imp 7558 7563
all 7564
spec 112 7431 2687
spec 7565 209 7566
spec 7552 210 7567
* 201 146
+ 7569 1
= 7570 7177
imp 7571 76
all 7572
imp 7573 76
= 7410 7569
imp 7575 76
all 7576
imp 7577 76
* 530 221
= 7424 7579
imp 7580 76
all 7581
imp 7582 76
+ 7579 1
= 7584 5
imp 7585 76
all 7586
imp 7587 76
imp 7588 7428
imp 7583 7589
* 198 6
spec 7565 7591 7566
spec 7590 209 7592
= 7431 7591
= 7409 1
imp 7595 7428
spec 97 7431 2687
spec 7596 7591 7597
= 1 7569
mulS 198 5
law 7600
refl 7591
law 7602
subst 7599 7591 7431 7601 7603
mp 7594 7598 7604
mp 7578 7593 7605
= 456 201
imp 7607 76
all 7608
imp 7609 76
= 6668 530
imp 7611 76
all 7612
imp 7613 76
= 7584 531
imp 7615 76
all 7616
imp 7617 76
imp 6633 7618
imp 7614 7619
= 7267 1396
imp 7621 76
all 7622
imp 7623 76
* 1396 17
+ 7625 1
= 7626 1397
imp 7627 76
all 7628
imp 7629 76
imp 95 7630
imp 7624 7631
all 7632
+ 755 1
= 7634 99
imp 7635 76
all 7636
imp 7637 76
* 755 17
+ 7639 1
= 7640 135
imp 7641 76
all 7642
imp 7643 76
imp 95 7644
imp 7638 7645
all 7646
all 7647
spec 144 198 2687
spec 7648 198 7649
spec 7633 6 7650
spec 7620 1 7651
spec 79 198 2687
mp 7610 7652 7653
mp 182 7654 2687
mp 7574 7606 7655
mp 7541 7568 7656
= 210 210
spec 7535 17 2687
mp 7658 7659 7293
intro 7660
mp 7537 7657 7661
mp 7414 7532 7662
mp 7369 7408 7663
= 210 207
= 7178 1
imp 7666 7383
spec 97 210 2687
spec 7667 207 7668
= 1 7154
refl 207
law 7671
subst 7670 207 200 2687 7672
subst 7666 200 207 7673 2687
mp 7665 7669 7674
mp 7365 7664 7675
mp 7359 7360 7676
intro 7677
imp 174 76
spec 196 1 2687
spec 195 5 7680
mp 7679 7681 2687
mp 182 7678 7682
intro 7683
dne 7684
intro 7685
intro 7686
intro 7687
gen 7688
gen 7689
gen 7690
gen 7691
gen 7692
gen 7693
mp 220 7353 7694
intro 7695
imp 4822 76
spec 185 1 2687
spec 184 5 7698
imp 108 76
imp 7700 7164
spec 176 5 2687
spec 7701 1 7702
mp 170 7703 2687
mp 174 7699 7704
imp 6963 108
spec 97 5 2687
spec 7706 1 7707
subst 4822 1 5 2687 5100
mp 91 7708 7709
mp 95 2687 7710
intro 7711
mp 7697 7705 7712
intro 7713
gen 7714
gen 7715
mp 197 7696 7716
intro 7717
= 147 17
imp 7719 76
all 7720
imp 7721 76
spec 159 5 2687
= 199 17
imp 7724 76
all 7725
imp 7726 76
= 199 5
imp 7728 76
all 7729
imp 7730 76
imp 95 7731
imp 7727 7732
all 7733
spec 112 6 2687
spec 7734 1 7735
spec 6635 5 7736
imp 6963 76
imp 7738 6633
imp 108 7739
spec 185 5 2687
spec 7740 1 7741
mp 95 7742 2687
mp 178 7743 2687
mp 182 7737 7744
mp 174 7745 2687
mp 7722 7723 7746
intro 7747
dne 7748
intro 7749
intro 7750
gen 7751
gen 7752
mp 190 7718 7753
intro 7754
spec 168 1 2687
mp 162 7756 2687
= 199 99
imp 7758 76
all 7759
imp 7760 76
spec 7759 1 2687
+ 198 5
= 7763 1
= 1 99
= 1 120
refl 122
law 7767
subst 7766 122 17 2687 7768
refl 17
law 7770
subst 7765 17 122 7769 7771
= 7763 115
subst 4803 5 163 2687 4819
+ 316 7141
+ 99 163
+ 114 6
= 1 7777
= 7777 1
+ 99 317
+ 316 5
+ 114 7781
= 7782 1
+ 316 100
+ 114 5
+ 316 7785
= 7786 317
= 115 7140
spec 15 99 2687
spec 7788 1 7789
refl 7784
law 7791
subst 7787 100 7141 7790 7792
+ 114 317
+ 316 115
= 7794 7795
+ 200 8
+ 200 1
+ 5 7798
= 7797 7799
all 7800
spec 34 99 2687
spec 7801 316 7802
spec 7796 1 7803
subst 7783 7784 7775 7793 7804
= 7777 115
= 6 1
+ 1 316
spec 15 1 2687
spec 14 316 7809
+ 5 316
= 1 7811
= 7811 1
+ 1 0
s 7814
+ 5 0
s 7816
= 7817 163
add0 1
law 7819
refl 7815
law 7821
subst 7818 7814 1 7820 7822
addS 1 0
law 7824
subst 7813 7815 163 7823 7825
refl 7808
law 7827
subst 7812 7808 163 7826 7828
subst 7807 7808 317 7810 7829
refl 7776
law 7831
subst 7806 163 317 7830 7832
subst 7779 7780 7775 7805 7833
subst 7778 7776 7775 7834 7832
+ 316 99
+ 7836 1
+ 316 114
+ 7838 5
= 7839 1
+ 7838 1
= 7841 7795
+ 7781 1
+ 316 8
= 7843 7844
all 7845
spec 23 316 2687
spec 7846 99 7847
spec 7842 1 7848
subst 7840 7784 7775 7793 7849
= 7763 13
= 198 1
+ 99 316
spec 7788 316 7789
+ 114 316
= 1 7855
= 7855 1
+ 99 0
s 7858
+ 114 0
s 7860
= 7861 163
add0 99
law 7863
refl 7859
law 7865
subst 7862 7858 99 7864 7866
addS 99 0
law 7868
subst 7857 7859 221 7867 7869
refl 7853
law 7871
subst 7856 7853 221 7870 7872
subst 7852 7853 7836 7854 7873
refl 333
law 7875
subst 7851 221 7836 7874 7876
subst 7764 7837 7775 7850 7877
subst 7764 7775 7776 7835 7878
subst 7773 163 5 7774 7879
subst 7764 122 17 7772 7880
mp 6626 7762 7881
intro 7882
mp 7761 2687 7883
intro 7884
gen 7885
mp 166 7757 7886
intro 7887
dne 7888
mp 6629 2687 7889
intro 7890
= 99 100
subst 4822 1 0 2687 5100
= 1 7858
+ 17 0
add0 17
law 7896
refl 7895
law 7898
subst 7894 7895 17 7897 7899
subst 7892 0 1 7893 7900
subst 4801 25 5 2687 7901
mp 37 2687 7902
intro 7903
dne 7904
mp 6629 2687 7905
intro 7906
mp 162 7891 7907
intro 7908
dne 7909
mp 6629 2687 7910
intro 7911
gen 7912
mp 94 2687 7913
intro 7914
dne 7915
intro 7916
intro 7917
gen 7918
gen 7919
mp 186 7755 7920
intro 7921
imp 182 76
= 8 146
imp 7924 76
all 7925
imp 7926 76
imp 7923 7927
all 7928
imp 176 7929
all 7930
imp 84 76
= 8 0
imp 7933 76
all 7934
imp 7935 76
imp 7932 7936
all 7937
ind 176
spec 84 1 2687
mp 84 2687 7940
intro 7941
dne 7942
intro 7943
gen 7944
mp 7938 7939 7945
= 25 221
imp 7947 76
all 7948
imp 7949 76
= 8 198
imp 7951 76
all 7952
imp 7953 76
spec 153 1 2687
spec 152 17 7955
= 115 5
imp 7957 76
all 7958
imp 7959 76
imp 7960 76
= 8 114
imp 7962 76
all 7963
imp 7964 76
imp 7961 7965
spec 7966 1 2687
= 199 6
imp 7968 76
all 7969
imp 7970 76
imp 7960 7971
spec 153 17 2687
spec 7972 1 7973
mp 108 7974 2687
subst 7731 163 5 7774 7975
mp 6629 2687 7976
intro 7977
mp 7700 7967 7978
mp 7164 7956 7979
subst 7954 163 5 7774 7980
mp 7950 2687 7981
intro 7982
gen 7983
mp 166 7757 7984
intro 7985
dne 7986
mp 7927 2687 7987
intro 7988
= 8 221
imp 7990 76
all 7991
imp 7992 76
spec 84 6 2687
subst 7993 0 1 7893 7994
mp 7927 2687 7995
intro 7996
mp 162 7989 7997
intro 7998
dne 7999
intro 8000
gen 8001
intro 8002
gen 8003
mp 7931 7946 8004
mp 177 7922 8005
intro 8006
= 163 0
imp 8008 76
= 6 163
imp 8010 76
all 8011
imp 8012 76
imp 8009 8013
imp 168 8014
all 8015
= 0 0
imp 8017 76
= 0 163
imp 8019 76
all 8020
imp 8021 76
imp 8018 8022
ind 168
refl 0
law 8025
mp 8017 2687 8026
intro 8027
dne 8028
intro 8029
mp 8023 8024 8030
= 163 163
spec 8011 1 2687
refl 163
law 8034
mp 8032 8033 8035
intro 8036
intro 8037
intro 8038
gen 8039
mp 8016 8031 8040
mp 169 8007 8041
intro 8042
nz 1
law 8044
+ 5 163
= 8046 7816
+ 1 6
= 8048 7814
= 6 0
imp 8049 8050
+ 1 146
= 8052 13
= 146 5
imp 8053 8054
all 8055
spec 46 163 2687
spec 8056 0 8057
spec 8051 5 8058
+ 17 6
= 8060 1
+ 146 5
= 8062 1
= 1 7895
add0 5
law 8065
refl 7816
law 8067
subst 8064 7816 5 8066 8068
subst 8063 5 7816 8069 2687
+ 316 13
= 1 8062
+ 316 17
+ 8073 5
= 8074 1
+ 316 18
= 8076 317
= 25 42
spec 15 5 2687
spec 8078 1 8079
refl 7844
law 8081
subst 8077 8 13 8080 8082
+ 8073 1
+ 316 25
= 8084 8085
spec 7846 5 7847
spec 8086 1 8087
subst 8075 7844 8071 8083 8088
= 8062 13
= 146 1
spec 8078 316 8079
+ 17 316
= 1 8093
= 8093 1
s 7895
= 8096 163
refl 7817
law 8098
subst 8097 7816 5 8066 8099
addS 5 0
law 8101
subst 8095 7817 6 8100 8102
refl 7811
law 8104
subst 8094 7811 6 8103 8105
subst 8091 7811 7781 8092 8106
refl 7
law 8108
subst 8090 6 7781 8107 8109
subst 8063 7843 8071 8089 8110
subst 8072 7 8071 8111 8109
+ 5 317
+ 17 7781
= 8114 1
+ 17 317
= 8116 8085
+ 99 8
+ 5 100
= 8118 8119
all 8120
spec 34 5 2687
spec 8121 316 8122
spec 8117 1 8123
subst 8115 7844 8071 8083 8124
= 8060 25
refl 8046
law 8127
subst 8126 163 317 7830 8128
subst 8061 8113 8071 8125 8129
subst 8061 8071 7 8112 8130
subst 8061 7 7816 8070 8131
mp 8047 8059 8132
mp 8008 8045 8133
mp 76 2687 8134
intro 8135
gen 8136
mp 157 2687 8137
intro 8138
dne 8139
intro 8140
gen 8141
mp 160 8043 8142
intro 8143
= 333 146
imp 8145 76
all 8146
imp 8147 76
spec 8146 1 2687
+ 221 5
= 8150 163
= 1 122
refl 25
law 8153
subst 8152 25 5 2687 8154
subst 4803 5 25 8155 4819
= 8150 1
+ 316 42
s 25
s 122
= 1 8160
= 8160 1
+ 42 316
+ 5 99
+ 8164 316
= 8165 1
+ 1 8073
= 8113 7844
spec 34 1 2687
spec 33 316 8169
spec 8168 17 8170
+ 1 8093
+ 5 7853
= 8173 8
= 100 7141
spec 15 17 2687
spec 8175 316 8176
refl 8172
law 8178
subst 8174 8093 8073 8177 8179
+ 8164 1
= 8181 8119
spec 23 1 2687
spec 22 17 8183
spec 8182 316 8184
subst 8166 8172 8167 8180 8185
subst 8166 8167 8158 8171 8186
s 42
= 1 8165
+ 42 0
s 8190
+ 8164 0
s 8192
= 8193 163
add0 42
law 8195
refl 8191
law 8197
subst 8194 8190 42 8196 8198
addS 42 0
law 8200
subst 8166 8191 8188 8199 8201
refl 8163
law 8203
subst 8189 8163 8188 8202 8204
= 8160 163
spec 8175 1 8176
refl 8159
law 8208
subst 8206 25 42 8207 8209
subst 8162 8188 8163 8205 8210
subst 8162 8163 8158 8187 8211
subst 8161 8159 8158 8212 8209
+ 7836 5
= 8214 1
+ 316 122
= 8216 317
refl 8085
law 8218
subst 8217 25 42 8207 8219
= 7837 7784
spec 7846 17 7847
spec 8221 1 8222
subst 8215 8085 8158 8220 8223
= 8150 13
= 221 1
= 1 7853
= 7853 1
= 7859 163
refl 8096
law 8230
subst 8229 7895 17 7897 8231
addS 17 0
law 8233
subst 8228 8096 146 8232 8234
refl 8093
law 8236
subst 8227 8093 146 8235 8237
subst 8226 8093 8073 8177 8238
refl 147
law 8240
subst 8225 146 8073 8239 8241
subst 8157 8084 8158 8224 8242
subst 8157 8158 8159 8213 8243
subst 8151 25 5 8156 8244
mp 148 8149 8245
intro 8246
mp 8148 2687 8247
intro 8248
gen 8249
mp 94 2687 8250
intro 8251
dne 8252
intro 8253
gen 8254
gen 8255
mp 154 8144 8256
intro 8257
* 200 99
+ 8259 1
= 8260 133
imp 8261 76
all 8262
imp 8263 76
* 529 114
+ 8265 1
= 8266 8259
imp 8267 76
all 8268
imp 8269 76
* 5 99
* 114 1
+ 8271 8272
+ 8259 8273
= 8274 133
spec 8268 8273 2687
* 17 114
+ 8277 57
+ 8265 8278
* 1 99
= 8279 8280
+ 200 5
+ 529 17
= 1 8283
refl 8282
law 8285
subst 8284 8282 114 2687 8286
subst 7106 114 8282 8287 7108
* 8283 5
+ 8277 8289
+ 8265 8290
* 8283 1
= 8291 8292
= 1 7785
refl 100
law 8295
subst 8294 100 17 2687 8296
subst 7765 17 100 8297 7771
= 8291 1
* 1 200
* 99 200
+ 8271 8301
+ 8300 8302
+ 57 8303
* 8282 100
* 8283 7785
= 1 8306
= 8306 1
+ 5 200
* 8309 7141
+ 17 529
+ 5 114
* 8311 8312
= 8313 1
+ 57 8271
+ 8300 8301
+ 8315 8316
* 5 17
+ 8318 8277
* 5 529
* 114 529
+ 8320 8321
+ 8319 8322
= 8323 1
+ 8271 8316
+ 57 8325
+ 8277 8322
+ 8318 8327
+ 8318 1
= 8328 8329
+ 8320 1
+ 8277 8331
+ 8277 1
+ 8320 8333
= 8332 8334
+ 8301 8
+ 8301 1
+ 5 8337
= 8336 8338
all 8339
spec 34 8271 2687
spec 8340 8300 8341
spec 8335 8301 8342
refl 8326
law 8344
subst 8330 8325 8303 8343 8345
+ 8319 1
+ 8318 8333
= 8347 8348
* 17 99
+ 8350 5
+ 8351 1
+ 8350 8
= 8352 8353
all 8354
spec 23 57 2687
spec 8355 8271 8356
spec 8349 8316 8357
subst 8324 8326 8304 8346 8358
* 5 7141
* 200 7141
+ 8360 8361
* 17 8312
* 529 8312
+ 8363 8364
= 8365 1
+ 8315 8361
+ 8319 8364
= 8368 8347
= 8364 1
* 200 1
+ 8371 8259
* 529 5
+ 8373 8265
= 8374 1
+ 8300 8259
+ 8320 8265
= 8377 8331
* 529 1
* 1 529
= 8379 8380
spec 59 200 2687
spec 8381 99 8382
refl 8376
law 8384
subst 8378 8259 8301 8383 8385
+ 1 8265
= 8374 8387
spec 8381 1 8382
refl 8372
law 8390
subst 8388 8371 8300 8389 8391
subst 8375 8376 8316 8386 8392
* 529 8
+ 8373 8379
= 8394 8395
* 387 8
* 387 5
* 387 1
+ 8398 8399
= 8397 8400
all 8401
spec 67 200 2687
spec 8402 1 8403
spec 8396 99 8404
subst 8370 8372 8316 8393 8405
refl 8367
law 8407
subst 8369 8361 8316 8406 8408
+ 1 8364
= 8365 8410
= 8363 1
+ 52 8271
+ 62 8277
+ 1 8277
= 8414 8415
* 1 17
= 63 8417
spec 59 5 2687
spec 8418 1 8419
refl 8413
law 8421
subst 8416 52 57 8420 8422
* 99 8
* 99 1
+ 135 8425
= 8424 8426
all 8427
spec 67 5 2687
spec 8428 1 8429
spec 65 99 8430
subst 8412 8413 8315 8423 8431
refl 8362
law 8433
subst 8411 8360 8315 8432 8434
subst 8366 8367 8317 8409 8435
* 8311 1
+ 63 8379
= 8437 8438
* 122 1
+ 8425 52
= 8440 8441
all 8442
spec 73 5 2687
spec 8443 200 8444
spec 8439 7141 8445
subst 8314 8362 8317 8436 8446
subst 8314 8317 8304 8359 8447
* 8309 100
* 8311 7785
= 8450 8437
refl 8449
law 8452
subst 8451 100 7141 7790 8453
* 1 7785
= 8306 8455
+ 529 1
+ 1 529
= 8457 8458
spec 15 200 2687
spec 8459 5 8460
refl 8305
law 8462
subst 8456 8282 8309 8461 8463
subst 8308 8449 8310 8454 8464
subst 8308 8310 8304 8448 8465
subst 8307 8305 8304 8466 8463
+ 8300 8271
+ 57 8468
+ 8301 8469
+ 8320 8277
+ 8318 8471
+ 8321 8472
= 8473 1
+ 8301 8468
+ 57 8475
+ 8321 8471
+ 8318 8477
= 8478 8329
= 8477 1
+ 8301 8271
+ 8300 8481
+ 8321 8277
+ 8320 8483
= 8484 8331
+ 8321 1
+ 1 8321
= 8486 8487
spec 15 8301 2687
spec 8488 8271 8489
refl 8482
law 8491
subst 8485 8481 8302 8490 8492
+ 8321 8331
+ 8320 8486
= 8494 8495
* 200 387
+ 8497 8
+ 8497 1
+ 5 8499
= 8498 8500
all 8501
spec 34 8301 2687
spec 8502 8300 8503
spec 8496 8271 8504
subst 8480 8482 8303 8493 8505
refl 8476
law 8507
subst 8479 8475 8303 8506 8508
+ 8321 8329
+ 8318 8486
= 8510 8511
spec 8502 57 8503
spec 8512 8468 8513
subst 8474 8476 8304 8509 8514
* 8282 1
+ 8271 8516
+ 8301 8517
+ 8321 8290
= 8519 8486
= 8290 1
+ 57 8300
+ 8271 8522
+ 8318 8320
+ 8277 8524
= 8525 1
+ 8271 8300
+ 57 8527
+ 8277 8320
+ 8318 8529
= 8530 8329
= 8333 8415
spec 15 8271 2687
spec 8532 8300 8533
refl 8528
law 8535
subst 8531 8527 8468 8534 8536
+ 8277 8329
= 8538 8348
spec 8340 57 8341
spec 8539 8300 8540
subst 8526 8528 8469 8537 8541
= 8290 8333
= 8289 1
* 8309 1
* 8311 5
= 8546 1
+ 52 8371
+ 62 8373
= 8549 1
+ 57 8371
+ 8318 8373
= 8552 8329
refl 8551
law 8554
subst 8553 8371 8300 8389 8555
+ 1 8373
= 8549 8557
refl 8548
law 8559
subst 8558 52 57 8420 8560
subst 8550 8551 8522 8556 8561
spec 8439 1 8445
subst 8547 8548 8522 8562 8563
= 8289 57
refl 8516
law 8566
subst 8565 8282 8309 8461 8567
subst 8544 8545 8522 8564 8568
refl 8517
law 8570
subst 8543 8516 8522 8569 8571
subst 8521 8523 8469 8542 8572
refl 8518
law 8574
subst 8520 8517 8469 8573 8575
+ 1 8290
= 8291 8577
+ 8259 8517
refl 8579
law 8580
subst 8578 8259 8301 8383 8581
subst 8299 8518 8470 8576 8582
subst 8299 8470 8304 8515 8583
subst 8299 8304 8305 8467 8584
subst 8293 100 17 8298 8585
subst 8281 8282 114 8288 8586
mp 8275 8276 8587
intro 8588
mp 8270 2687 8589
intro 8590
gen 8591
mp 103 2687 8592
intro 8593
dne 8594
mp 8264 2687 8595
intro 8596
gen 8597
mp 118 2687 8598
intro 8599
dne 8600
intro 8601
intro 8602
gen 8603
gen 8604
gen 8605
gen 8606
mp 145 8258 8607
intro 8608
+ 200 99
+ 8610 1
= 8611 120
imp 8612 76
all 8613
imp 8614 76
+ 529 114
+ 8616 1
= 8617 8610
imp 8618 76
all 8619
imp 8620 76
+ 8610 8
= 8622 120
spec 8619 8 2687
+ 8616 18
= 8625 7141
+ 8283 1
= 8625 8627
= 8625 1
+ 99 200
+ 5 8630
+ 1 8631
+ 8282 100
+ 8283 7785
= 1 8634
= 8634 1
+ 8309 7141
+ 8311 8312
= 8638 1
+ 1 8630
+ 5 8640
spec 8121 1 8122
spec 32 8630 8642
+ 200 7141
+ 5 8644
+ 529 8312
+ 17 8646
= 8647 25
= 8646 1
+ 1 8610
+ 5 8616
= 8651 8
spec 8459 99 8460
refl 8650
law 8654
subst 8652 8610 8630 8653 8655
+ 529 8
+ 5 8457
= 8657 8658
+ 387 8
+ 5 6615
= 8660 8661
all 8662
spec 34 200 2687
spec 8663 1 8664
spec 8659 99 8665
subst 8649 8650 8640 8656 8666
refl 8645
law 8668
subst 8648 8644 8640 8667 8669
+ 8311 1
+ 17 8457
= 8671 8672
+ 122 1
= 8674 8118
all 8675
spec 23 5 2687
spec 8676 200 8677
spec 8673 7141 8678
subst 8639 8645 8641 8670 8679
subst 8639 8641 8632 8643 8680
+ 8309 100
+ 8311 7785
= 8683 8671
refl 8682
law 8685
subst 8684 100 7141 7790 8686
+ 1 7785
= 8634 8688
refl 8633
law 8690
subst 8689 8282 8309 8461 8691
subst 8636 8682 8637 8687 8692
subst 8636 8637 8632 8681 8693
subst 8635 8633 8632 8694 8691
+ 8630 13
+ 114 529
+ 5 17
+ 8697 8698
= 8699 1
+ 1 8309
+ 99 8701
+ 5 8311
+ 114 8703
= 8704 1
+ 99 8309
+ 1 8706
+ 114 8311
+ 5 8708
= 8709 8
+ 114 25
+ 17 115
= 8711 8712
spec 7801 5 7802
spec 8713 200 8714
refl 8707
law 8716
subst 8710 8706 8631 8715 8717
+ 114 8
+ 5 115
= 8719 8720
spec 7801 1 7802
spec 8721 8309 8722
subst 8705 8707 8632 8718 8723
+ 200 13
+ 99 8725
+ 529 8698
+ 114 8727
= 8728 115
= 8727 1
+ 1 8282
+ 5 8283
= 8732 8
refl 8731
law 8734
subst 8733 8282 8309 8461 8735
spec 8659 5 8665
subst 8730 8731 8701 8736 8737
refl 8726
law 8739
subst 8729 8725 8701 8738 8740
+ 8697 1
+ 114 8457
= 8742 8743
+ 8282 1
= 8745 7797
all 8746
spec 23 99 2687
spec 8747 200 8748
spec 8744 13 8749
subst 8700 8726 8702 8741 8750
subst 8700 8702 8632 8724 8751
+ 8630 8
+ 8697 18
= 8754 8742
refl 8753
law 8756
subst 8755 8 13 8080 8757
+ 1 18
= 8625 8759
refl 8622
law 8761
subst 8760 8610 8630 8653 8762
subst 8629 8753 8696 8758 8763
subst 8629 8696 8632 8752 8764
subst 8629 8632 8633 8695 8765
subst 8628 100 17 8298 8766
subst 8626 8282 114 8288 8767
mp 8623 8624 8768
intro 8769
mp 8621 2687 8770
intro 8771
gen 8772
mp 103 2687 8773
intro 8774
dne 8775
mp 8615 2687 8776
intro 8777
gen 8778
mp 118 2687 8779
intro 8780
dne 8781
intro 8782
intro 8783
gen 8784
gen 8785
gen 8786
gen 8787
mp 132 8609 8788
intro 8789
= 115 17
imp 8791 76
all 8792
imp 8793 76
= 7798 99
imp 8795 76
all 8796
imp 8797 76
= 8719 17
spec 8796 8 2687
+ 200 18
= 8801 1
= 8801 13
= 1 114
+ 200 17
= 1 8805
refl 7785
law 8807
subst 8806 7785 99 2687 8808
refl 99
law 8810
subst 8804 99 7785 8809 8811
+ 1 8312
+ 7785 1
+ 8805 5
= 1 8815
= 8815 1
+ 8312 1
+ 17 200
+ 8819 5
= 8820 1
+ 5 7140
spec 32 114 8642
+ 17 8282
= 8824 25
= 7798 7145
spec 15 114 2687
spec 8826 1 8827
refl 8720
law 8829
subst 8825 115 7140 8828 8830
+ 8819 1
+ 17 7798
= 8832 8833
spec 8676 114 8677
spec 8834 1 8835
subst 8821 8720 8822 8831 8836
subst 8821 8822 8813 8823 8837
= 8815 13
spec 8826 5 8827
refl 8814
law 8841
subst 8839 7785 8312 8840 8842
subst 8817 8818 8813 8838 8843
subst 8816 8814 8813 8844 8842
+ 114 13
+ 200 8698
= 8847 1
+ 5 8805
= 8849 8
refl 8688
law 8851
subst 8850 7785 8312 8840 8852
all 8659
spec 34 114 2687
spec 8854 1 8855
spec 7800 5 8856
subst 8848 8688 8813 8853 8857
= 8801 7798
refl 8719
law 8860
subst 8859 8 13 8080 8861
subst 8802 8846 8813 8858 8862
subst 8802 8813 8814 8845 8863
subst 8803 7785 99 8812 8864
subst 8802 100 17 8298 8865
mp 8799 8800 8866
intro 8867
mp 8798 2687 8868
intro 8869
gen 8870
mp 103 2687 8871
intro 8872
dne 8873
mp 8794 2687 8874
intro 8875
gen 8876
mp 103 2687 8877
intro 8878
dne 8879
intro 8880
intro 8881
gen 8882
gen 8883
gen 8884
mp 113 8790 8885
intro 8886
= 7816 1
spec 93 0 2687
= 7895 1
subst 8890 5 1 2687 8066
mp 8888 8889 8891
intro 8892
intro 8893
gen 8894
gen 8895
mp 98 8887 8896
intro 8897
= 7808 163
spec 87 316 2687
= 1 6
subst 8901 163 317 7830 8035
subst 7813 317 163 8902 7810
mp 8899 8900 8903
intro 8904
gen 8905
mp 90 8898 8906
intro 8907
spec 82 1 2687
spec 3 1 2687
mp 3 8909 8910
intro 8911
gen 8912
mp 85 8908 8913
intro 8914
= 7814 1
spec 77 0 2687
mp 8916 8917 7820
intro 8918
gen 8919
mp 80 8915 8920
intro 8921
+ 99 17
* 8923 5
= 8924 1
* 1 18
* 5 8923
= 8927 1
+ 8417 57
+ 8271 8318
= 8930 1
+ 63 57
+ 135 8318
+ 135 1
= 8933 8934
spec 59 1 2687
spec 58 5 8936
refl 8932
law 8938
subst 8935 57 52 8937 8939
+ 1 8318
= 8930 8941
spec 58 17 8936
refl 8929
law 8944
subst 8942 8417 63 8943 8945
subst 8931 8932 70 8940 8946
* 5 100
+ 8271 52
= 8948 8949
spec 67 1 2687
spec 66 17 8951
spec 8950 5 8952
subst 8928 8929 70 8947 8953
* 8923 1
* 1 8923
= 8955 8956
spec 59 18 2687
spec 8957 1 8958
subst 8925 8926 70 8954 8959
gen 8960
gen 8961
gen 8962
mp 74 8922 8963
intro 8964
* 17 8046
* 17 163
+ 62 8967
= 8966 8968
imp 65 8969
all 8970
* 5 7814
* 5 0
+ 52 8973
= 8972 8974
ind 65
* 17 7816
= 8977 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 8981 8982
* 17 0
= 1 8984
mul0 5
law 8986
refl 8973
law 8988
subst 8985 8973 0 8987 8989
refl 8980
law 8991
subst 8983 0 8973 8990 8992
= 1 8981
add0 52
law 8995
subst 8994 8980 52 8996 8992
subst 8979 8980 8974 8993 8997
= 8977 63
refl 8972
law 9000
subst 8999 7814 1 7820 9001
subst 8978 52 8974 8998 9002
mp 8975 8976 9003
* 99 8060
= 9005 1
* 17 9
* 99 812
= 9008 1
+ 61 17
* 99 18
+ 9011 99
= 9012 1
+ 64 17
+ 772 135
+ 9015 99
= 9016 1
+ 63 17
+ 62 9018
+ 135 99
+ 772 9020
+ 772 1
= 9021 9022
* 99 6
= 1 9024
mulS 17 1
law 9026
refl 8967
law 9028
subst 9025 8967 9018 9027 9029
refl 9019
law 9031
subst 9023 9018 8967 9030 9032
+ 9015 1
+ 772 8934
= 9034 9035
* 114 99
+ 9037 5
+ 9038 1
+ 9037 8
= 9039 9040
all 9041
spec 23 62 2687
spec 9042 63 9043
spec 9036 17 9044
subst 9017 9019 8968 9033 9045
= 9012 7141
refl 9010
law 9048
subst 9047 61 64 2687 9049
subst 9013 9014 8968 9046 9050
mulS 17 8
law 9052
subst 9009 9010 8968 9051 9053
= 9005 8425
addS 5 1
law 9056
refl 8966
law 9058
subst 9055 8046 9 9057 9059
subst 9006 9007 8968 9054 9060
intro 9061
gen 9062
mp 8971 9004 9063
gen 9064
gen 9065
mp 68 8965 9066
intro 9067
* 5 163
* 163 5
= 9069 9070
imp 58 9071
all 9072
* 1 0
= 9074 48
ind 58
= 8973 1
* 0 5
= 1 9078
spec 49 1 2687
refl 48
law 9081
subst 9079 48 0 9080 9082
mul0 1
law 9084
subst 9077 0 48 9083 9085
mp 9075 9076 9086
* 17 6
= 9088 1
+ 52 5
+ 62 17
= 9091 1
+ 57 5
* 6 17
= 1 9094
spec 55 1 2687
spec 54 5 9096
refl 9070
law 9098
subst 9095 9070 9093 9097 9099
= 9091 42
refl 9090
law 9102
subst 9101 52 57 2687 9103
subst 9092 9093 9070 9100 9104
mulS 5 1
law 9106
subst 9089 9090 9070 9105 9107
intro 9108
gen 9109
mp 9073 9087 9110
gen 9111
mp 60 9068 9112
intro 9113
* 6 163
+ 9069 163
= 9115 9116
imp 54 9117
all 9118
* 163 0
+ 9074 0
= 9120 9121
ind 54
* 6 0
= 9124 1
= 0 1
+ 8973 0
= 1 9127
add0 9074
law 9129
refl 9121
law 9131
subst 9128 9121 9074 9130 9132
= 1 8973
refl 9074
law 9135
subst 9134 9074 0 9085 9136
subst 9126 9074 9121 9133 9137
mul0 163
law 9139
subst 9125 0 9121 9138 9140
mp 9122 9123 9141
* 146 6
= 9143 1
+ 51 6
+ 433 146
= 9146 1
+ 53 6
+ 62 5
+ 9149 146
= 9150 1
+ 53 5
s 9152
+ 9149 17
s 9154
= 9155 1
+ 9090 1
s 9157
+ 9091 5
s 9159
= 9160 1
+ 9090 163
+ 9091 6
= 9163 8048
= 1 9088
refl 9069
law 9166
subst 9165 9069 9090 9107 9167
refl 9162
law 9169
subst 9164 9090 9069 9168 9170
= 1 9163
addS 9090 1
law 9173
subst 9172 9162 9158 9174 9170
subst 9161 9162 9116 9171 9175
= 9155 163
+ 9149 1
+ 8982 5
= 9178 9179
+ 772 5
+ 9181 1
+ 9022 5
= 9182 9183
all 9184
spec 29 52 2687
spec 9185 1 9186
spec 9180 5 9187
refl 9153
law 9189
subst 9177 9152 9157 9188 9190
subst 9156 9158 9116 9176 9191
addS 53 5
law 9193
subst 9151 9153 9116 9192 9194
= 9146 8052
refl 9145
law 9197
subst 9196 51 53 2687 9198
subst 9147 9148 9116 9195 9199
mulS 6 1
law 9201
subst 9144 9145 9116 9200 9202
intro 9203
gen 9204
mp 9119 9142 9205
gen 9206
mp 56 9114 9207
intro 9208
* 0 163
= 9210 0
imp 49 9211
all 9212
* 0 0
= 9214 0
ind 49
mul0 0
law 9217
mp 9215 9216 9218
* 0 6
= 9220 1
+ 48 0
+ 9078 0
= 9223 1
add0 48
law 9225
subst 9224 48 0 2687 9226
mulS 0 1
law 9228
subst 9221 9222 0 9227 9229
intro 9230
gen 9231
mp 9213 9219 9232
mp 50 9209 9233
intro 9234
= 100 25
imp 9236 7137
= 115 8
= 114 5
imp 9238 9239
all 9240
spec 40 17 2687
spec 9241 5 9242
spec 9237 1 9243
= 122 1
= 8164 1
spec 14 5 7809
subst 9246 13 8 9247 2687
subst 9245 42 8 9248 8207
mp 36 9244 9249
intro 9250
gen 9251
gen 9252
gen 9253
mp 47 9235 9254
intro 9255
+ 17 163
= 9257 8046
imp 9258 37
imp 38 9259
all 9260
= 7816 7814
imp 9262 91
ind 38
subst 8890 7814 1 7820 2687
subst 6963 7816 1 9265 8069
intro 9266
mp 9263 9264 9267
= 8159 9
inj 25 8
law 9270
+ 99 6
= 9272 1
subst 9273 8046 9 9057 2687
= 1 9272
addS 17 1
law 9276
refl 9257
law 9278
subst 9275 9257 8159 9277 9279
subst 8162 9257 9 9274 9280
mp 9269 9271 9281
mp 36 2687 9282
intro 9283
intro 9284
gen 9285
mp 9261 9268 9286
gen 9287
gen 9288
mp 41 9256 9289
intro 9290
+ 99 18
= 9292 1
+ 8923 5
= 9294 1
+ 8698 1
+ 17 99
+ 9297 1
+ 17 100
= 9298 9299
spec 8676 17 8677
spec 9300 1 9301
= 9294 13
spec 8175 5 8176
refl 19
law 9305
subst 9303 18 8698 9304 9306
subst 9295 9296 31 9302 9307
= 1 9294
+ 8923 1
+ 99 25
= 9310 9311
= 8814 8719
all 9313
spec 23 17 2687
spec 9314 5 9315
spec 9312 1 9316
subst 9309 19 20 9317 9306
subst 9293 19 31 9308 9318
gen 9319
gen 9320
gen 9321
mp 35 9291 9322
intro 9323
+ 17 13
+ 122 17
= 1 9326
spec 9314 1 9315
spec 8675 5 9328
refl 26
law 9330
subst 9327 26 9325 9329 9331
= 9292 100
refl 20
law 9334
subst 9333 8 13 8080 9335
subst 9293 9325 26 9332 9336
subst 9295 20 26 9337 9317
gen 9338
gen 9339
gen 9340
mp 30 9324 9341
intro 9342
+ 18 163
+ 17 8046
= 9344 9345
imp 21 9346
all 9347
+ 8 0
+ 5 7814
= 9349 9350
ind 21
+ 18 0
= 9353 1
= 18 25
= 1 7816
refl 7814
law 9357
subst 9356 7814 1 7820 9358
refl 8
law 9360
subst 9355 1 7814 9359 9361
add0 8
law 9363
subst 9354 8 9350 9362 9364
mp 9351 9352 9365
+ 8923 6
= 9367 1
s 19
s 9294
= 9370 1
s 20
s 9292
= 9373 1
+ 17 9
+ 99 812
= 9376 100
= 1 8060
subst 9378 8046 9 9057 8128
refl 9375
law 9380
subst 9377 9 8046 9379 9381
= 1 9376
addS 17 8
law 9384
subst 9383 9375 9372 9385 9381
subst 9374 9375 9345 9382 9386
= 9370 163
refl 9369
law 9389
subst 9388 19 20 2687 9390
subst 9371 9372 9345 9387 9391
addS 18 1
law 9393
subst 9368 9369 9345 9392 9394
intro 9395
gen 9396
mp 9348 9366 9397
gen 9398
gen 9399
mp 24 9343 9400
intro 9401
+ 163 5
= 8046 9403
imp 14 9404
all 9405
= 7814 2
ind 14
+ 0 5
= 1 9409
refl 2
law 9411
subst 9410 2 1 8910 9412
subst 8888 1 2 9413 7820
mp 9407 9408 9414
= 812 1
s 13
+ 6 17
= 1 9418
spec 11 1 2687
spec 10 5 9420
refl 9403
law 9422
subst 9419 9403 9417 9421 9423
= 812 163
refl 9
law 9426
subst 9425 8 13 2687 9427
subst 9416 9417 9403 9424 9428
subst 8061 9 9403 9429 9057
intro 9430
gen 9431
mp 9406 9415 9432
gen 9433
mp 16 9402 9434
intro 9435
+ 6 163
s 8046
= 9437 9438
imp 10 9439
all 9440
+ 163 0
= 9442 7815
ind 10
+ 6 0
= 9445 1
subst 8010 1 7814 9359 8035
add0 163
law 9448
subst 9446 163 7815 9447 9449
mp 9443 9444 9450
+ 146 6
= 9452 1
s 7
s 8062
= 9455 1
s 9
s 812
= 9458 163
refl 9457
law 9460
subst 9459 9 8046 9379 9461
= 9455 163
refl 9454
law 9464
subst 9463 7 9 2687 9465
subst 9456 9457 9438 9462 9466
addS 6 1
law 9468
subst 9453 9454 9438 9467 9469
intro 9470
gen 9471
mp 9441 9451 9472
gen 9473
mp 12 9436 9474
intro 9475
+ 0 163
= 9477 163
imp 3 9478
all 9479
+ 0 0
= 9481 0
ind 3
mp 9482 9483 5103
+ 0 6
= 9485 1
s 2
s 9409
= 9488 163
refl 9487
law 9490
subst 9489 2 1 2687 9491
addS 0 1
law 9493
subst 9486 9487 163 9492 9494
intro 9495
gen 9496
mp 9480 9484 9497
mp 4 9476 9498"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n8 : Nat, ((((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7))) → False)) → False) → (((∀ n8 : Nat, ((n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)) → False)) → False) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n8) + n9) = n4) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = 0) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ (n13 + n8)) + n16) = n2) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, ((((((((∀ n21 : Nat, (((n13 + n21) = n2) → False)) → False) → ((n13 + n16) = n2)) → ((((∀ n21 : Nat, (((n2 + n21) = n13) → False)) → False) → (n16 = 0)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n2) + n21) = n13) → False)) → False) → (n17 = 0)) → ((((∀ n21 : Nat, (((n13 + n21) = n2) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n13 + n21) = n2) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n2) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n13) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n13) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n13) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n17) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = n8) → False)) → False) → (n18 = 0)) → ((((∀ n21 : Nat, (((n8 + n21) = n16) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n8 + n21) = n16) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n16) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n16) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n8) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n18) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n8) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ (n24 * n3)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n3))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n13) * n1))) → False)) → False) → (((∀ n21 : Nat, ((n0 = ((n21 * (Nat.succ ((Nat.succ n13) * n1))) + n20)) → False)) → False) → False)) → False) → ((n15 = (((n17 * n18) * n19) * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n16 : Nat, ((((Nat.succ (n13 + n8)) + n16) = n2) → False)) → False) → False) → (n15 = 0)) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, ((((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) → False)) → False) → (((∀ n11 : Nat, ((n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, ((∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ 0) + n8) = (Nat.succ ((Nat.succ 0) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ 0) * n7))) + 0)))) ∧ (((∃ n8 : Nat, (((Nat.succ n5) + n8) = (Nat.succ ((Nat.succ n4) * n7)))) ∧ (∃ n8 : Nat, (n6 = ((n8 * (Nat.succ ((Nat.succ n4) * n7))) + n5)))) ∧ (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n8) + n9) = n4)) → (∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ n9) + n11) = (Nat.succ ((Nat.succ n8) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ n8) * n7))) + n9)))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = 0)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((((∃ n16 : Nat, (((Nat.succ (n13 + n8)) + n16) = n2)) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, ((((∃ n21 : Nat, ((n13 + n21) = n2)) → ((n13 + n16) = n2)) ∧ ((∃ n21 : Nat, ((n2 + n21) = n13)) → (n16 = 0))) ∧ ((((∃ n21 : Nat, (((Nat.succ n2) + n21) = n13)) → (n17 = 0)) ∧ ((∃ n21 : Nat, ((n13 + n21) = n2)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n13 + n21) = n2) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n2)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n2) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n2) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n13)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n13) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n13) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n17) = n22))))))))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n16) + n21) = n8)) → (n18 = 0)) ∧ ((∃ n21 : Nat, ((n8 + n21) = n16)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n8 + n21) = n16) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n16)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n16) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n16) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n8)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n8) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n8) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n18) = n22))))))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n8)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ (n24 * n3)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + (n24 * n3))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n8) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n8) * n22))) + n19)))))))) ∧ (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n13) * n1)))) ∧ (∃ n21 : Nat, (n0 = ((n21 * (Nat.succ ((Nat.succ n13) * n1))) + n20)))) ∧ (n15 = (((n17 * n18) * n19) * n20))))))))))))) ∧ (((∃ n16 : Nat, (((Nat.succ (n13 + n8)) + n16) = n2)) → False) → (n15 = 0))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ (n9 + n10)) + n11) = (Nat.succ ((Nat.succ (Nat.succ n8)) * n7)))) ∧ (∃ n11 : Nat, (n6 = ((n11 * (Nat.succ ((Nat.succ (Nat.succ n8)) * n7))) + (n9 + n10))))))))))))))) → (n5 = 0)))))))) :=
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
