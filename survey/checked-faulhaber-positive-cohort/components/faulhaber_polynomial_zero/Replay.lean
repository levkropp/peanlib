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
  peanis_table% "v n2
s 0
v n0
+ 1 2
v n3
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n6
+ 10 2
v n7
= 11 12
imp 13 6
all 14
imp 15 6
v n5
+ 17 4
= 18 10
imp 16 19
+ 12 2
= 21 10
imp 22 6
all 23
imp 24 6
z
= 4 26
imp 25 27
imp 28 6
imp 20 29
imp 30 6
s 4
+ 32 2
s 10
v n8
* 34 35
s 36
= 33 37
imp 38 6
all 39
imp 40 6
v n9
* 2 37
+ 43 4
= 42 44
imp 45 6
all 46
imp 47 6
imp 48 6
imp 41 49
imp 50 6
s 12
+ 52 2
= 53 10
imp 54 6
all 55
imp 56 6
v n1
= 58 26
imp 57 59
+ 42 4
v n10
= 61 62
s 26
s 64
+ 65 2
* 64 58
s 67
= 66 68
imp 69 6
all 70
imp 71 6
* 2 68
+ 73 64
= 0 74
imp 75 6
all 76
imp 77 6
imp 78 6
imp 72 79
imp 80 6
v n15
= 3 82
imp 83 6
all 84
imp 85 6
s 58
+ 87 2
* 1 4
s 89
= 88 90
imp 91 6
all 92
imp 93 6
v n4
* 2 90
+ 96 58
= 95 97
imp 98 6
all 99
imp 100 6
imp 101 6
imp 94 102
imp 103 6
* 1 58
s 105
+ 106 2
s 1
* 108 4
s 109
= 107 110
imp 111 6
all 112
imp 113 6
* 2 110
+ 115 105
= 95 116
imp 117 6
all 118
imp 119 6
imp 120 6
imp 114 121
imp 122 6
imp 104 123
imp 86 124
all 125
all 126
s 17
+ 128 2
v n13
s 130
* 131 58
s 132
= 129 133
imp 134 6
all 135
imp 136 6
* 2 133
+ 138 17
= 0 139
imp 140 6
all 141
imp 142 6
imp 143 6
imp 137 144
imp 145 6
imp 146 6
imp 127 147
imp 148 6
imp 149 6
imp 81 150
imp 151 6
imp 152 6
all 153
imp 154 6
imp 155 6
all 156
imp 157 6
v n14
= 3 159
imp 160 6
all 161
imp 162 6
imp 163 124
all 164
all 165
s 95
+ 167 2
v n12
s 169
* 170 58
s 171
= 168 172
imp 173 6
all 174
imp 175 6
* 2 172
+ 177 95
= 0 178
imp 179 6
all 180
imp 181 6
imp 182 6
imp 176 183
imp 184 6
imp 185 6
imp 166 186
imp 187 6
imp 188 6
imp 81 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 194 6
all 195
imp 196 6
= 3 35
imp 198 6
all 199
imp 200 6
imp 201 124
all 202
all 203
* 34 58
s 205
= 33 206
imp 207 6
all 208
imp 209 6
* 2 206
+ 211 4
= 0 212
imp 213 6
all 214
imp 215 6
imp 216 6
imp 210 217
imp 218 6
imp 219 6
imp 204 220
imp 221 6
imp 222 6
imp 81 223
imp 224 6
imp 225 6
all 226
imp 227 6
imp 228 6
all 229
imp 230 6
* 58 2
* 232 17
= 233 0
imp 234 6
imp 231 235
imp 236 6
imp 237 6
imp 197 238
imp 239 6
imp 240 6
imp 158 241
imp 242 6
imp 243 6
imp 63 244
imp 245 6
imp 246 6
all 247
imp 248 6
imp 249 6
all 250
imp 251 6
imp 252 6
all 253
imp 254 6
imp 255 6
all 256
imp 257 6
imp 16 258
imp 259 6
imp 60 260
imp 261 6
* 58 26
s 263
+ 264 2
= 265 110
imp 266 6
all 267
imp 268 6
+ 115 263
= 95 270
imp 271 6
all 272
imp 273 6
imp 274 6
imp 269 275
imp 276 6
imp 104 277
imp 201 278
all 279
all 280
imp 281 220
imp 282 6
imp 283 6
imp 81 284
imp 285 6
imp 286 6
all 287
imp 288 6
imp 289 6
all 290
imp 291 6
* 0 58
* 293 2
= 95 294
imp 295 6
imp 292 296
imp 297 6
imp 298 6
imp 262 299
imp 300 6
imp 301 6
imp 51 302
imp 303 6
imp 304 6
imp 31 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 310 6
all 311
imp 312 6
imp 313 6
all 314
imp 315 6
imp 316 6
all 317
imp 318 6
= 2 26
imp 319 320
imp 9 321
all 322
all 323
all 324
all 325
all 326
+ 58 2
= 328 0
imp 329 6
all 330
imp 331 6
+ 64 2
= 333 68
imp 334 6
all 335
imp 336 6
+ 73 26
= 0 338
imp 339 6
all 340
imp 341 6
imp 342 6
imp 337 343
imp 344 6
* 167 58
s 346
= 33 347
imp 348 6
all 349
imp 350 6
* 2 347
+ 352 4
= 0 353
imp 354 6
all 355
imp 356 6
imp 357 6
imp 351 358
imp 359 6
= 88 17
imp 361 6
all 362
imp 363 6
* 32 95
s 365
= 3 366
imp 367 6
all 368
imp 369 6
* 2 366
+ 371 0
= 17 372
imp 373 6
all 374
imp 375 6
imp 376 6
imp 370 377
imp 378 6
= 21 169
imp 380 6
all 381
imp 382 6
+ 10 4
v n11
= 384 385
imp 383 386
+ 169 2
= 388 12
imp 389 6
all 390
imp 391 6
imp 392 27
imp 393 6
imp 387 394
imp 395 6
* 52 130
s 397
= 33 398
imp 399 6
all 400
imp 401 6
* 2 398
+ 403 4
= 159 404
imp 405 6
all 406
imp 407 6
imp 408 6
imp 402 409
imp 410 6
+ 170 2
= 412 12
imp 413 6
all 414
imp 415 6
imp 416 59
+ 62 4
= 418 82
v n20
= 3 420
imp 421 6
all 422
imp 423 6
imp 424 124
all 425
all 426
v n18
s 428
* 429 58
s 430
= 129 431
imp 432 6
all 433
imp 434 6
* 2 431
+ 436 17
= 0 437
imp 438 6
all 439
imp 440 6
imp 441 6
imp 435 442
imp 443 6
imp 444 6
imp 427 445
imp 446 6
imp 447 6
imp 81 448
imp 449 6
imp 450 6
all 451
imp 452 6
imp 453 6
all 454
imp 455 6
= 168 133
imp 457 6
all 458
imp 459 6
+ 138 95
= 0 461
imp 462 6
all 463
imp 464 6
imp 465 6
imp 460 466
imp 467 6
imp 468 6
imp 127 469
imp 470 6
imp 471 6
imp 81 472
imp 473 6
imp 474 6
all 475
imp 476 6
imp 477 6
all 478
imp 479 6
imp 480 238
imp 481 6
imp 482 6
imp 456 483
imp 484 6
imp 485 6
imp 419 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
imp 494 6
all 495
imp 496 6
imp 497 6
all 498
imp 499 6
imp 383 500
imp 501 6
imp 417 502
imp 503 6
imp 504 299
imp 505 6
imp 506 6
imp 411 507
imp 508 6
imp 509 6
imp 396 510
imp 511 6
imp 512 6
all 513
imp 514 6
imp 515 6
all 516
imp 517 6
imp 518 6
all 519
imp 520 6
imp 521 6
all 522
imp 523 6
+ 0 58
s 525
+ 526 2
s 32
* 528 95
s 529
= 527 530
imp 531 6
all 532
imp 533 6
* 2 530
+ 535 525
= 17 536
imp 537 6
all 538
imp 539 6
imp 540 6
imp 534 541
imp 542 6
imp 543 6
imp 524 544
imp 545 6
imp 546 6
imp 379 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
imp 364 555
all 556
imp 557 6
imp 360 558
imp 559 6
imp 560 6
imp 345 561
imp 562 6
imp 563 6
all 564
imp 565 6
imp 566 6
all 567
imp 568 6
imp 569 320
all 570
imp 332 571
all 572
all 573
all 574
all 575
imp 327 576"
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
v n7
+ 350 1
v n12
= 351 352
imp 353 76
all 354
imp 355 76
v n6
+ 357 99
v n11
= 358 359
imp 356 360
+ 352 1
= 362 350
imp 363 76
all 364
imp 365 76
= 99 0
imp 366 367
imp 368 76
imp 361 369
imp 370 76
s 350
v n13
* 372 373
s 374
= 333 375
imp 376 76
all 377
imp 378 76
v n14
* 1 375
+ 381 99
= 380 382
imp 383 76
all 384
imp 385 76
imp 386 76
imp 379 387
imp 388 76
s 352
+ 390 1
= 391 350
imp 392 76
all 393
imp 394 76
= 5 0
imp 395 396
v n10
+ 398 99
v n15
= 399 400
s 316
+ 402 1
= 403 319
imp 404 76
all 405
imp 406 76
+ 324 316
= 17 408
imp 409 76
all 410
imp 411 76
imp 412 76
imp 407 413
imp 414 76
v n20
= 147 416
imp 417 76
all 418
imp 419 76
* 146 5
s 421
+ 422 1
s 146
* 424 99
s 425
= 423 426
imp 427 76
all 428
imp 429 76
* 1 426
+ 431 421
= 114 432
imp 433 76
all 434
imp 435 76
imp 436 76
imp 430 437
imp 438 76
imp 267 439
imp 420 440
all 441
all 442
+ 201 1
v n18
s 445
* 446 5
s 447
= 444 448
imp 449 76
all 450
imp 451 76
* 1 448
+ 453 200
= 17 454
imp 455 76
all 456
imp 457 76
imp 458 76
imp 452 459
imp 460 76
imp 461 76
imp 443 462
imp 463 76
imp 464 76
imp 415 465
imp 466 76
imp 467 76
all 468
imp 469 76
imp 470 76
all 471
imp 472 76
= 147 400
imp 474 76
all 475
imp 476 76
imp 477 440
all 478
all 479
s 373
* 481 5
s 482
= 199 483
imp 484 76
all 485
imp 486 76
* 1 483
+ 488 114
= 17 489
imp 490 76
all 491
imp 492 76
imp 493 76
imp 487 494
imp 495 76
imp 496 76
imp 480 497
imp 498 76
imp 499 76
imp 415 500
imp 501 76
imp 502 76
all 503
imp 504 76
imp 505 76
all 506
imp 507 76
v n8
= 147 509
imp 510 76
all 511
imp 512 76
imp 513 440
all 514
all 515
s 357
* 517 5
s 518
= 333 519
imp 520 76
all 521
imp 522 76
* 1 519
+ 524 99
= 17 525
imp 526 76
all 527
imp 528 76
imp 529 76
imp 523 530
imp 531 76
imp 532 76
imp 516 533
imp 534 76
imp 535 76
imp 415 536
imp 537 76
imp 538 76
all 539
imp 540 76
imp 541 76
all 542
imp 543 76
* 52 200
= 545 17
imp 546 76
imp 544 547
imp 548 76
imp 549 76
imp 508 550
imp 551 76
imp 552 76
imp 473 553
imp 554 76
imp 555 76
imp 401 556
imp 557 76
imp 558 76
all 559
imp 560 76
imp 561 76
all 562
imp 563 76
imp 564 76
all 565
imp 566 76
imp 567 76
all 568
imp 569 76
imp 356 570
imp 571 76
imp 397 572
imp 573 76
* 5 400
s 575
+ 576 1
= 577 426
imp 578 76
all 579
imp 580 76
+ 431 575
= 114 582
imp 583 76
all 584
imp 585 76
imp 586 76
imp 581 587
imp 588 76
imp 267 589
imp 513 590
all 591
all 592
imp 593 533
imp 594 76
imp 595 76
imp 415 596
imp 597 76
imp 598 76
all 599
imp 600 76
imp 601 76
all 602
imp 603 76
* 62 1
= 114 605
imp 606 76
imp 604 607
imp 608 76
imp 609 76
imp 574 610
imp 611 76
imp 612 76
imp 389 613
imp 614 76
imp 615 76
imp 371 616
imp 617 76
imp 618 76
all 619
imp 620 76
imp 621 76
all 622
imp 623 76
imp 624 76
all 625
imp 626 76
imp 627 76
all 628
imp 629 76
s 18
+ 631 1
s 221
* 633 114
s 634
= 632 635
imp 636 76
all 637
imp 638 76
* 1 635
+ 640 18
= 200 641
imp 642 76
all 643
imp 644 76
imp 645 76
imp 639 646
imp 647 76
imp 648 76
imp 630 649
imp 650 76
imp 651 76
imp 296 652
imp 653 76
imp 654 76
all 655
imp 656 76
imp 657 76
all 658
imp 659 76
imp 349 660
all 661
imp 662 76
imp 345 663
imp 664 76
imp 665 76
imp 332 666
imp 667 76
imp 668 76
all 669
imp 670 76
imp 671 76
all 672
imp 673 76
imp 674 161
all 675
all 676
all 677
all 678
all 679
s 198
* 681 5
s 682
= 333 683
imp 684 76
all 685
imp 686 76
* 1 683
+ 688 99
= 17 689
imp 690 76
all 691
imp 692 76
imp 693 76
imp 687 694
imp 695 76
= 7 201
imp 697 76
all 698
imp 699 76
= 351 373
imp 701 76
all 702
imp 703 76
= 358 352
imp 704 705
+ 373 1
= 707 350
imp 708 76
all 709
imp 710 76
imp 711 367
imp 712 76
imp 706 713
imp 714 76
* 372 380
s 716
= 333 717
imp 718 76
all 719
imp 720 76
* 1 717
+ 722 99
= 400 723
imp 724 76
all 725
imp 726 76
imp 727 76
imp 721 728
imp 729 76
+ 481 1
= 731 350
imp 732 76
all 733
imp 734 76
imp 735 396
v n16
= 399 737
v n21
= 147 739
imp 740 76
all 741
imp 742 76
imp 743 440
all 744
all 745
v n19
s 747
* 748 5
s 749
= 444 750
imp 751 76
all 752
imp 753 76
* 1 750
+ 755 200
= 17 756
imp 757 76
all 758
imp 759 76
imp 760 76
imp 754 761
imp 762 76
imp 763 76
imp 746 764
imp 765 76
imp 766 76
imp 415 767
imp 768 76
imp 769 76
all 770
imp 771 76
imp 772 76
all 773
imp 774 76
imp 775 553
imp 776 76
imp 777 76
imp 738 778
imp 779 76
imp 780 76
all 781
imp 782 76
imp 783 76
all 784
imp 785 76
imp 786 76
all 787
imp 788 76
imp 789 76
all 790
imp 791 76
imp 704 792
imp 793 76
imp 736 794
imp 795 76
* 5 737
s 797
+ 798 1
= 799 426
imp 800 76
all 801
imp 802 76
+ 431 797
= 114 804
imp 805 76
all 806
imp 807 76
imp 808 76
imp 803 809
imp 810 76
imp 267 811
imp 513 812
all 813
all 814
imp 815 533
imp 816 76
imp 817 76
imp 415 818
imp 819 76
imp 820 76
all 821
imp 822 76
imp 823 76
all 824
imp 825 76
imp 826 607
imp 827 76
imp 828 76
imp 796 829
imp 830 76
imp 831 76
imp 730 832
imp 833 76
imp 834 76
imp 715 835
imp 836 76
imp 837 76
all 838
imp 839 76
imp 840 76
all 841
imp 842 76
imp 843 76
all 844
imp 845 76
imp 846 76
all 847
imp 848 76
imp 849 649
imp 850 76
imp 851 76
imp 296 852
imp 853 76
imp 854 76
all 855
imp 856 76
imp 857 76
all 858
imp 859 76
imp 700 860
all 861
imp 862 76
imp 696 863
imp 864 76
imp 865 76
imp 332 866
imp 867 76
imp 868 76
all 869
imp 870 76
imp 871 76
all 872
imp 873 76
= 199 519
imp 875 76
all 876
imp 877 76
+ 524 114
= 17 879
imp 880 76
all 881
imp 882 76
imp 883 76
imp 878 884
imp 885 76
= 7 350
imp 887 76
all 888
imp 889 76
= 351 400
imp 891 76
all 892
imp 893 76
= 358 380
imp 894 895
+ 400 1
= 897 350
imp 898 76
all 899
imp 900 76
imp 901 367
imp 902 76
imp 896 903
imp 904 76
* 372 737
s 906
= 333 907
imp 908 76
all 909
imp 910 76
v n17
* 1 907
+ 913 99
= 912 914
imp 915 76
all 916
imp 917 76
imp 918 76
imp 911 919
imp 920 76
s 400
+ 922 1
= 923 350
imp 924 76
all 925
imp 926 76
imp 927 396
= 399 445
v n23
= 147 930
imp 931 76
all 932
imp 933 76
imp 934 440
all 935
all 936
s 739
* 938 5
s 939
= 444 940
imp 941 76
all 942
imp 943 76
* 1 940
+ 945 200
= 17 946
imp 947 76
all 948
imp 949 76
imp 950 76
imp 944 951
imp 952 76
imp 953 76
imp 937 954
imp 955 76
imp 956 76
imp 415 957
imp 958 76
imp 959 76
all 960
imp 961 76
imp 962 76
all 963
imp 964 76
imp 965 553
imp 966 76
imp 967 76
imp 929 968
imp 969 76
imp 970 76
all 971
imp 972 76
imp 973 76
all 974
imp 975 76
imp 976 76
all 977
imp 978 76
imp 979 76
all 980
imp 981 76
imp 894 982
imp 983 76
imp 928 984
imp 985 76
* 5 445
s 987
+ 988 1
= 989 426
imp 990 76
all 991
imp 992 76
+ 431 987
= 114 994
imp 995 76
all 996
imp 997 76
imp 998 76
imp 993 999
imp 1000 76
imp 267 1001
imp 513 1002
all 1003
all 1004
imp 1005 533
imp 1006 76
imp 1007 76
imp 415 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
imp 1013 76
all 1014
imp 1015 76
imp 1016 607
imp 1017 76
imp 1018 76
imp 986 1019
imp 1020 76
imp 1021 76
imp 921 1022
imp 1023 76
imp 1024 76
imp 905 1025
imp 1026 76
imp 1027 76
all 1028
imp 1029 76
imp 1030 76
all 1031
imp 1032 76
imp 1033 76
all 1034
imp 1035 76
imp 1036 76
all 1037
imp 1038 76
imp 1039 649
imp 1040 76
imp 1041 76
imp 296 1042
imp 1043 76
imp 1044 76
all 1045
imp 1046 76
imp 1047 76
all 1048
imp 1049 76
imp 890 1050
all 1051
imp 1052 76
imp 886 1053
imp 1054 76
imp 1055 76
imp 332 1056
imp 1057 76
imp 1058 76
all 1059
imp 1060 76
imp 1061 76
all 1062
imp 1063 76
+ 509 1
= 1065 398
imp 1066 76
all 1067
imp 1068 76
+ 350 99
v n9
= 1070 1071
imp 1069 1072
+ 398 1
= 1074 509
imp 1075 76
all 1076
imp 1077 76
imp 1078 367
imp 1079 76
imp 1073 1080
imp 1081 76
s 509
* 1083 359
s 1084
= 333 1085
imp 1086 76
all 1087
imp 1088 76
* 1 1085
+ 1090 99
= 352 1091
imp 1092 76
all 1093
imp 1094 76
imp 1095 76
imp 1089 1096
imp 1097 76
s 398
+ 1099 1
= 1100 509
imp 1101 76
all 1102
imp 1103 76
imp 1104 396
+ 359 99
= 1106 373
= 147 445
imp 1108 76
all 1109
imp 1110 76
imp 1111 440
all 1112
all 1113
s 737
* 1115 5
s 1116
= 444 1117
imp 1118 76
all 1119
imp 1120 76
* 1 1117
+ 1122 200
= 17 1123
imp 1124 76
all 1125
imp 1126 76
imp 1127 76
imp 1121 1128
imp 1129 76
imp 1130 76
imp 1114 1131
imp 1132 76
imp 1133 76
imp 415 1134
imp 1135 76
imp 1136 76
all 1137
imp 1138 76
imp 1139 76
all 1140
imp 1141 76
= 147 737
imp 1143 76
all 1144
imp 1145 76
imp 1146 440
all 1147
all 1148
s 380
* 1150 5
s 1151
= 199 1152
imp 1153 76
all 1154
imp 1155 76
* 1 1152
+ 1157 114
= 17 1158
imp 1159 76
all 1160
imp 1161 76
imp 1162 76
imp 1156 1163
imp 1164 76
imp 1165 76
imp 1149 1166
imp 1167 76
imp 1168 76
imp 415 1169
imp 1170 76
imp 1171 76
all 1172
imp 1173 76
imp 1174 76
all 1175
imp 1176 76
imp 1177 550
imp 1178 76
imp 1179 76
imp 1142 1180
imp 1181 76
imp 1182 76
imp 1107 1183
imp 1184 76
imp 1185 76
all 1186
imp 1187 76
imp 1188 76
all 1189
imp 1190 76
imp 1191 76
all 1192
imp 1193 76
imp 1194 76
all 1195
imp 1196 76
imp 1069 1197
imp 1198 76
imp 1105 1199
imp 1200 76
* 5 373
s 1202
+ 1203 1
= 1204 426
imp 1205 76
all 1206
imp 1207 76
+ 431 1202
= 114 1209
imp 1210 76
all 1211
imp 1212 76
imp 1213 76
imp 1208 1214
imp 1215 76
imp 267 1216
imp 513 1217
all 1218
all 1219
imp 1220 533
imp 1221 76
imp 1222 76
imp 415 1223
imp 1224 76
imp 1225 76
all 1226
imp 1227 76
imp 1228 76
all 1229
imp 1230 76
imp 1231 607
imp 1232 76
imp 1233 76
imp 1201 1234
imp 1235 76
imp 1236 76
imp 1098 1237
imp 1238 76
imp 1239 76
imp 1082 1240
imp 1241 76
imp 1242 76
all 1243
imp 1244 76
imp 1245 76
all 1246
imp 1247 76
imp 1248 76
all 1249
imp 1250 76
imp 1251 76
all 1252
imp 1253 76
= 17 8
imp 1255 76
imp 1254 1256
imp 1257 76
imp 1258 76
imp 1064 1259
imp 1260 76
imp 1261 76
all 1262
imp 1263 76
imp 1264 76
all 1265
imp 1266 76
imp 874 1267
all 1268
all 1269
all 1270
all 1271
all 1272
all 1273
= 147 99
imp 1275 76
all 1276
imp 1277 76
+ 357 1
= 1279 350
imp 1280 76
all 1281
imp 1282 76
+ 200 99
= 1284 357
imp 1283 1285
= 351 357
imp 1287 76
all 1288
imp 1289 76
imp 1290 367
imp 1291 76
imp 1286 1292
imp 1293 76
* 517 509
s 1295
= 333 1296
imp 1297 76
all 1298
imp 1299 76
* 1 1296
+ 1301 99
= 1071 1302
imp 1303 76
all 1304
imp 1305 76
imp 1306 76
imp 1300 1307
imp 1308 76
+ 372 1
= 1310 357
imp 1311 76
all 1312
imp 1313 76
imp 1314 396
+ 1071 99
= 1316 398
= 444 483
imp 1318 76
all 1319
imp 1320 76
+ 488 200
= 17 1322
imp 1323 76
all 1324
imp 1325 76
imp 1326 76
imp 1321 1327
imp 1328 76
imp 1329 76
imp 480 1330
imp 1331 76
imp 1332 76
imp 415 1333
imp 1334 76
imp 1335 76
all 1336
imp 1337 76
imp 1338 76
all 1339
imp 1340 76
= 147 380
imp 1342 76
all 1343
imp 1344 76
imp 1345 440
all 1346
all 1347
* 390 5
s 1349
= 199 1350
imp 1351 76
all 1352
imp 1353 76
* 1 1350
+ 1355 114
= 17 1356
imp 1357 76
all 1358
imp 1359 76
imp 1360 76
imp 1354 1361
imp 1362 76
imp 1363 76
imp 1348 1364
imp 1365 76
imp 1366 76
imp 415 1367
imp 1368 76
imp 1369 76
all 1370
imp 1371 76
imp 1372 76
all 1373
imp 1374 76
imp 1375 550
imp 1376 76
imp 1377 76
imp 1341 1378
imp 1379 76
imp 1380 76
imp 1317 1381
imp 1382 76
imp 1383 76
all 1384
imp 1385 76
imp 1386 76
all 1387
imp 1388 76
imp 1389 76
all 1390
imp 1391 76
imp 1392 76
all 1393
imp 1394 76
imp 1283 1395
imp 1396 76
imp 1315 1397
imp 1398 76
* 5 0
s 1400
+ 1401 1
= 1402 426
imp 1403 76
all 1404
imp 1405 76
+ 431 1400
= 114 1407
imp 1408 76
all 1409
imp 1410 76
imp 1411 76
imp 1406 1412
imp 1413 76
imp 267 1414
imp 513 1415
all 1416
all 1417
imp 1418 533
imp 1419 76
imp 1420 76
imp 415 1421
imp 1422 76
imp 1423 76
all 1424
imp 1425 76
imp 1426 76
all 1427
imp 1428 76
imp 1429 607
imp 1430 76
imp 1431 76
imp 1399 1432
imp 1433 76
imp 1434 76
imp 1309 1435
imp 1436 76
imp 1437 76
imp 1294 1438
imp 1439 76
imp 1440 76
all 1441
imp 1442 76
imp 1443 76
all 1444
imp 1445 76
imp 1446 76
all 1447
imp 1448 76
imp 1449 76
all 1450
imp 1451 76
imp 1452 161
imp 1278 1453
all 1454
all 1455
all 1456
all 1457
all 1458
imp 1459 1459
s 206
= 333 1461
imp 1462 76
all 1463
imp 1464 76
* 1 1461
+ 1466 99
= 17 1467
imp 1468 76
all 1469
imp 1470 76
imp 1471 76
imp 1465 1472
imp 1473 76
= 7 200
imp 1475 76
all 1476
imp 1477 76
imp 574 1432
imp 1479 76
imp 1480 76
imp 389 1481
imp 1482 76
imp 1483 76
imp 371 1484
imp 1485 76
imp 1486 76
all 1487
imp 1488 76
imp 1489 76
all 1490
imp 1491 76
imp 1492 76
all 1493
imp 1494 76
imp 1495 76
all 1496
imp 1497 76
imp 1498 649
imp 1499 76
imp 1500 76
imp 296 1501
imp 1502 76
imp 1503 76
all 1504
imp 1505 76
imp 1506 76
all 1507
imp 1508 76
imp 1478 1509
all 1510
imp 1511 76
imp 1474 1512
imp 1513 76
imp 1514 76
imp 332 1515
imp 1516 76
imp 1517 76
all 1518
imp 1519 76
imp 1520 76
all 1521
imp 1522 76
imp 1523 161
all 1524
imp 174 1525
imp 700 1509
all 1527
imp 1528 76
imp 696 1529
imp 1530 76
imp 1531 76
imp 332 1532
imp 1533 76
imp 1534 76
all 1535
imp 1536 76
imp 1537 76
all 1538
imp 1539 76
imp 1540 161
all 1541
imp 194 1542
imp 1526 1543
all 1544
= 351 359
imp 1546 76
all 1547
imp 1548 76
= 358 398
imp 1549 1550
+ 359 1
= 1552 350
imp 1553 76
all 1554
imp 1555 76
imp 1556 367
imp 1557 76
imp 1551 1558
imp 1559 76
* 372 352
s 1561
= 333 1562
imp 1563 76
all 1564
imp 1565 76
* 1 1562
+ 1567 99
= 373 1568
imp 1569 76
all 1570
imp 1571 76
imp 1572 76
imp 1566 1573
imp 1574 76
s 359
+ 1576 1
= 1577 350
imp 1578 76
all 1579
imp 1580 76
imp 1581 396
= 399 380
= 147 747
imp 1584 76
all 1585
imp 1586 76
imp 1587 440
all 1588
all 1589
s 912
* 1591 5
s 1592
= 444 1593
imp 1594 76
all 1595
imp 1596 76
* 1 1593
+ 1598 200
= 17 1599
imp 1600 76
all 1601
imp 1602 76
imp 1603 76
imp 1597 1604
imp 1605 76
imp 1606 76
imp 1590 1607
imp 1608 76
imp 1609 76
imp 415 1610
imp 1611 76
imp 1612 76
all 1613
imp 1614 76
imp 1615 76
all 1616
imp 1617 76
imp 1618 553
imp 1619 76
imp 1620 76
imp 1583 1621
imp 1622 76
imp 1623 76
all 1624
imp 1625 76
imp 1626 76
all 1627
imp 1628 76
imp 1629 76
all 1630
imp 1631 76
imp 1632 76
all 1633
imp 1634 76
imp 1549 1635
imp 1636 76
imp 1582 1637
imp 1638 76
imp 1639 1432
imp 1640 76
imp 1641 76
imp 1575 1642
imp 1643 76
imp 1644 76
imp 1560 1645
imp 1646 76
imp 1647 76
all 1648
imp 1649 76
imp 1650 76
all 1651
imp 1652 76
imp 1653 76
all 1654
imp 1655 76
imp 1656 76
all 1657
imp 1658 76
imp 1659 649
imp 1660 76
imp 1661 76
imp 296 1662
imp 1663 76
imp 1664 76
all 1665
imp 1666 76
imp 1667 76
all 1668
imp 1669 76
imp 349 1670
all 1671
imp 1672 76
imp 345 1673
imp 1674 76
imp 1675 76
imp 332 1676
imp 1677 76
imp 1678 76
all 1679
imp 1680 76
imp 1681 76
all 1682
imp 1683 76
imp 1684 161
all 1685
imp 84 1686
ind 1526
imp 349 1509
all 1689
imp 1690 76
imp 345 1691
imp 1692 76
imp 1693 76
imp 332 1694
imp 1695 76
imp 1696 76
all 1697
imp 1698 76
imp 1699 76
all 1700
imp 1701 76
imp 1702 161
imp 796 610
imp 1704 76
imp 1705 76
imp 730 1706
imp 1707 76
imp 1708 76
imp 715 1709
imp 1710 76
imp 1711 76
all 1712
imp 1713 76
imp 1714 76
all 1715
imp 1716 76
imp 1717 76
all 1718
imp 1719 76
imp 1720 76
all 1721
imp 1722 76
imp 1723 649
imp 1724 76
imp 1725 76
imp 296 1726
imp 1727 76
imp 1728 76
all 1729
imp 1730 76
imp 1731 76
all 1732
imp 1733 76
imp 349 1734
all 1735
imp 1736 76
imp 345 1737
imp 1738 76
imp 1739 76
imp 332 1740
imp 1741 76
imp 1742 76
all 1743
imp 1744 76
imp 1745 76
all 1746
imp 1747 76
imp 1748 161
all 1749
* 372 400
s 1751
= 333 1752
imp 1753 76
all 1754
imp 1755 76
* 1 1752
+ 1757 99
= 737 1758
imp 1759 76
all 1760
imp 1761 76
imp 1762 76
imp 1756 1763
imp 1764 76
imp 1765 613
imp 1766 76
imp 1767 76
imp 371 1768
imp 1769 76
imp 1770 76
all 1771
imp 1772 76
imp 1773 76
all 1774
imp 1775 76
imp 1776 76
all 1777
imp 1778 76
imp 1779 76
all 1780
imp 1781 76
imp 1782 649
imp 1783 76
imp 1784 76
imp 296 1785
imp 1786 76
imp 1787 76
all 1788
imp 1789 76
imp 1790 76
all 1791
imp 1792 76
imp 349 1793
all 1794
imp 1795 76
imp 345 1796
imp 1797 76
imp 1798 76
imp 332 1799
imp 1800 76
imp 1801 76
all 1802
imp 1803 76
imp 1804 76
all 1805
imp 1806 76
imp 1807 161
all 1808
all 1809
= 912 382
imp 1811 76
all 1812
imp 1813 76
imp 1814 76
imp 379 1815
imp 1816 76
imp 1817 613
imp 1818 76
imp 1819 76
imp 371 1820
imp 1821 76
imp 1822 76
all 1823
imp 1824 76
imp 1825 76
all 1826
imp 1827 76
imp 1828 76
all 1829
imp 1830 76
imp 1831 76
all 1832
imp 1833 76
imp 1834 649
imp 1835 76
imp 1836 76
imp 296 1837
imp 1838 76
imp 1839 76
all 1840
imp 1841 76
imp 1842 76
all 1843
imp 1844 76
imp 349 1845
all 1846
imp 1847 76
imp 345 1848
imp 1849 76
imp 1850 76
imp 332 1851
imp 1852 76
imp 1853 76
all 1854
imp 1855 76
imp 1856 76
all 1857
imp 1858 76
imp 1859 161
all 1860
all 1861
all 1862
hyp
spec 679 99 1864
spec 1863 17 1865
spec 1810 5 1866
spec 1750 0 1867
spec 1703 1 1868
mp 1684 1869 1864
intro 1870
gen 1871
intro 1872
mp 1687 1688 1873
= 351 380
imp 1875 76
all 1876
imp 1877 76
= 358 373
imp 1878 1879
+ 380 1
= 1881 350
imp 1882 76
all 1883
imp 1884 76
imp 1885 367
imp 1886 76
imp 1880 1887
imp 1888 76
+ 1150 1
= 1890 350
imp 1891 76
all 1892
imp 1893 76
imp 1894 396
= 399 912
v n22
= 147 1897
imp 1898 76
all 1899
imp 1900 76
imp 1901 440
all 1902
all 1903
s 416
* 1905 5
s 1906
= 444 1907
imp 1908 76
all 1909
imp 1910 76
* 1 1907
+ 1912 200
= 17 1913
imp 1914 76
all 1915
imp 1916 76
imp 1917 76
imp 1911 1918
imp 1919 76
imp 1920 76
imp 1904 1921
imp 1922 76
imp 1923 76
imp 415 1924
imp 1925 76
imp 1926 76
all 1927
imp 1928 76
imp 1929 76
all 1930
imp 1931 76
imp 1932 553
imp 1933 76
imp 1934 76
imp 1896 1935
imp 1936 76
imp 1937 76
all 1938
imp 1939 76
imp 1940 76
all 1941
imp 1942 76
imp 1943 76
all 1944
imp 1945 76
imp 1946 76
all 1947
imp 1948 76
imp 1878 1949
imp 1950 76
imp 1895 1951
imp 1952 76
imp 1953 1432
imp 1954 76
imp 1955 76
imp 1765 1956
imp 1957 76
imp 1958 76
imp 1889 1959
imp 1960 76
imp 1961 76
all 1962
imp 1963 76
imp 1964 76
all 1965
imp 1966 76
imp 1967 76
all 1968
imp 1969 76
imp 1970 76
all 1971
imp 1972 76
imp 1973 649
imp 1974 76
imp 1975 76
imp 296 1976
imp 1977 76
imp 1978 76
all 1979
imp 1980 76
imp 1981 76
all 1982
imp 1983 76
imp 890 1984
all 1985
imp 1986 76
imp 886 1987
imp 1988 76
imp 1989 76
imp 332 1990
imp 1991 76
imp 1992 76
all 1993
imp 1994 76
imp 1995 76
all 1996
imp 1997 76
= 1065 1071
imp 1999 76
all 2000
imp 2001 76
= 1070 509
imp 2002 2003
+ 1071 1
= 2005 509
imp 2006 76
all 2007
imp 2008 76
imp 2009 367
imp 2010 76
imp 2004 2011
imp 2012 76
* 1083 398
s 2014
= 333 2015
imp 2016 76
all 2017
imp 2018 76
* 1 2015
+ 2020 99
= 359 2021
imp 2022 76
all 2023
imp 2024 76
imp 2025 76
imp 2019 2026
imp 2027 76
s 1071
+ 2029 1
= 2030 509
imp 2031 76
all 2032
imp 2033 76
imp 2034 396
= 1106 352
= 147 912
imp 2037 76
all 2038
imp 2039 76
imp 2040 440
all 2041
all 2042
* 922 5
s 2044
= 444 2045
imp 2046 76
all 2047
imp 2048 76
* 1 2045
+ 2050 200
= 17 2051
imp 2052 76
all 2053
imp 2054 76
imp 2055 76
imp 2049 2056
imp 2057 76
imp 2058 76
imp 2043 2059
imp 2060 76
imp 2061 76
imp 415 2062
imp 2063 76
imp 2064 76
all 2065
imp 2066 76
imp 2067 76
all 2068
imp 2069 76
imp 2070 1180
imp 2071 76
imp 2072 76
imp 2036 2073
imp 2074 76
imp 2075 76
all 2076
imp 2077 76
imp 2078 76
all 2079
imp 2080 76
imp 2081 76
all 2082
imp 2083 76
imp 2084 76
all 2085
imp 2086 76
imp 2002 2087
imp 2088 76
imp 2035 2089
imp 2090 76
imp 2091 1432
imp 2092 76
imp 2093 76
imp 2028 2094
imp 2095 76
imp 2096 76
imp 2013 2097
imp 2098 76
imp 2099 76
all 2100
imp 2101 76
imp 2102 76
all 2103
imp 2104 76
imp 2105 76
all 2106
imp 2107 76
imp 2108 76
all 2109
imp 2110 76
imp 2111 1256
imp 2112 76
imp 2113 76
imp 1998 2114
imp 2115 76
imp 2116 76
all 2117
imp 2118 76
imp 2119 76
all 2120
s 201
* 2122 5
s 2123
= 333 2124
imp 2125 76
all 2126
imp 2127 76
* 1 2124
+ 2129 99
= 17 2130
imp 2131 76
all 2132
imp 2133 76
imp 2134 76
imp 2128 2135
imp 2136 76
= 7 517
imp 2138 76
all 2139
imp 2140 76
imp 796 1432
imp 2142 76
imp 2143 76
imp 730 2144
imp 2145 76
imp 2146 76
imp 715 2147
imp 2148 76
imp 2149 76
all 2150
imp 2151 76
imp 2152 76
all 2153
imp 2154 76
imp 2155 76
all 2156
imp 2157 76
imp 2158 76
all 2159
imp 2160 76
imp 2161 649
imp 2162 76
imp 2163 76
imp 296 2164
imp 2165 76
imp 2166 76
all 2167
imp 2168 76
imp 2169 76
all 2170
imp 2171 76
imp 2141 2172
all 2173
imp 2174 76
imp 2137 2175
imp 2176 76
imp 2177 76
imp 332 2178
imp 2179 76
imp 2180 76
all 2181
imp 2182 76
imp 2183 76
all 2184
imp 2185 76
* 372 5
s 2187
= 199 2188
imp 2189 76
all 2190
imp 2191 76
* 1 2188
+ 2193 114
= 17 2194
imp 2195 76
all 2196
imp 2197 76
imp 2198 76
imp 2192 2199
imp 2200 76
= 7 509
imp 2202 76
all 2203
imp 2204 76
imp 986 1432
imp 2206 76
imp 2207 76
imp 921 2208
imp 2209 76
imp 2210 76
imp 905 2211
imp 2212 76
imp 2213 76
all 2214
imp 2215 76
imp 2216 76
all 2217
imp 2218 76
imp 2219 76
all 2220
imp 2221 76
imp 2222 76
all 2223
imp 2224 76
imp 2225 649
imp 2226 76
imp 2227 76
imp 296 2228
imp 2229 76
imp 2230 76
all 2231
imp 2232 76
imp 2233 76
all 2234
imp 2235 76
imp 2205 2236
all 2237
imp 2238 76
imp 2201 2239
imp 2240 76
imp 2241 76
imp 332 2242
imp 2243 76
imp 2244 76
all 2245
imp 2246 76
imp 2247 76
all 2248
imp 2249 76
= 2005 398
imp 2251 76
all 2252
imp 2253 76
+ 509 99
= 2255 1071
imp 2254 2256
= 1074 1071
imp 2258 76
all 2259
imp 2260 76
imp 2261 367
imp 2262 76
imp 2257 2263
imp 2264 76
* 2029 359
s 2266
= 333 2267
imp 2268 76
all 2269
imp 2270 76
* 1 2267
+ 2272 99
= 352 2273
imp 2274 76
all 2275
imp 2276 76
imp 2277 76
imp 2271 2278
imp 2279 76
= 1100 1071
imp 2281 76
all 2282
imp 2283 76
imp 2284 396
+ 352 99
= 2286 373
= 199 2045
imp 2288 76
all 2289
imp 2290 76
+ 2050 114
= 17 2292
imp 2293 76
all 2294
imp 2295 76
imp 2296 76
imp 2291 2297
imp 2298 76
imp 2299 76
imp 2043 2300
imp 2301 76
imp 2302 76
imp 415 2303
imp 2304 76
imp 2305 76
all 2306
imp 2307 76
imp 2308 76
all 2309
imp 2310 76
imp 2311 550
imp 2312 76
imp 2313 76
imp 1142 2314
imp 2315 76
imp 2316 76
imp 2287 2317
imp 2318 76
imp 2319 76
all 2320
imp 2321 76
imp 2322 76
all 2323
imp 2324 76
imp 2325 76
all 2326
imp 2327 76
imp 2328 76
all 2329
imp 2330 76
imp 2254 2331
imp 2332 76
imp 2285 2333
imp 2334 76
imp 2335 1432
imp 2336 76
imp 2337 76
imp 2280 2338
imp 2339 76
imp 2340 76
imp 2265 2341
imp 2342 76
imp 2343 76
all 2344
imp 2345 76
imp 2346 76
all 2347
imp 2348 76
imp 2349 76
all 2350
imp 2351 76
imp 2352 76
all 2353
imp 2354 76
imp 2355 1256
imp 2356 76
imp 2357 76
imp 2250 2358
imp 2359 76
imp 2360 76
all 2361
imp 2362 76
imp 2363 76
all 2364
imp 2365 76
imp 2186 2366
imp 700 1984
all 2368
imp 2369 76
imp 696 2370
imp 2371 76
imp 2372 76
imp 332 2373
imp 2374 76
imp 2375 76
all 2376
imp 2377 76
imp 2378 76
all 2379
imp 2380 76
= 351 737
imp 2382 76
all 2383
imp 2384 76
= 358 400
imp 2385 2386
+ 737 1
= 2388 350
imp 2389 76
all 2390
imp 2391 76
imp 2392 367
imp 2393 76
imp 2387 2394
imp 2395 76
* 372 912
s 2397
= 333 2398
imp 2399 76
all 2400
imp 2401 76
* 1 2398
+ 2403 99
= 445 2404
imp 2405 76
all 2406
imp 2407 76
imp 2408 76
imp 2402 2409
imp 2410 76
+ 1115 1
= 2412 350
imp 2413 76
all 2414
imp 2415 76
imp 2416 396
= 399 747
v n24
= 147 2419
imp 2420 76
all 2421
imp 2422 76
imp 2423 440
all 2424
all 2425
s 1897
* 2427 5
s 2428
= 444 2429
imp 2430 76
all 2431
imp 2432 76
* 1 2429
+ 2434 200
= 17 2435
imp 2436 76
all 2437
imp 2438 76
imp 2439 76
imp 2433 2440
imp 2441 76
imp 2442 76
imp 2426 2443
imp 2444 76
imp 2445 76
imp 415 2446
imp 2447 76
imp 2448 76
all 2449
imp 2450 76
imp 2451 76
all 2452
imp 2453 76
imp 2454 553
imp 2455 76
imp 2456 76
imp 2418 2457
imp 2458 76
imp 2459 76
all 2460
imp 2461 76
imp 2462 76
all 2463
imp 2464 76
imp 2465 76
all 2466
imp 2467 76
imp 2468 76
all 2469
imp 2470 76
imp 2385 2471
imp 2472 76
imp 2417 2473
imp 2474 76
imp 2475 1432
imp 2476 76
imp 2477 76
imp 2411 2478
imp 2479 76
imp 2480 76
imp 2396 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
imp 2486 76
all 2487
imp 2488 76
imp 2489 76
all 2490
imp 2491 76
imp 2492 76
all 2493
imp 2494 76
imp 2495 649
imp 2496 76
imp 2497 76
imp 296 2498
imp 2499 76
imp 2500 76
all 2501
imp 2502 76
imp 2503 76
all 2504
imp 2505 76
imp 890 2506
all 2507
imp 2508 76
imp 886 2509
imp 2510 76
imp 2511 76
imp 332 2512
imp 2513 76
imp 2514 76
all 2515
imp 2516 76
imp 2517 76
all 2518
imp 2519 76
= 1065 359
imp 2521 76
all 2522
imp 2523 76
= 1070 398
imp 2524 2525
= 1552 509
imp 2527 76
all 2528
imp 2529 76
imp 2530 367
imp 2531 76
imp 2526 2532
imp 2533 76
* 1083 352
s 2535
= 333 2536
imp 2537 76
all 2538
imp 2539 76
* 1 2536
+ 2541 99
= 373 2542
imp 2543 76
all 2544
imp 2545 76
imp 2546 76
imp 2540 2547
imp 2548 76
= 1577 509
imp 2550 76
all 2551
imp 2552 76
imp 2553 396
= 1106 380
imp 1618 1180
imp 2556 76
imp 2557 76
imp 2555 2558
imp 2559 76
imp 2560 76
all 2561
imp 2562 76
imp 2563 76
all 2564
imp 2565 76
imp 2566 76
all 2567
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
imp 2524 2572
imp 2573 76
imp 2554 2574
imp 2575 76
imp 2576 1432
imp 2577 76
imp 2578 76
imp 2549 2579
imp 2580 76
imp 2581 76
imp 2534 2582
imp 2583 76
imp 2584 76
all 2585
imp 2586 76
imp 2587 76
all 2588
imp 2589 76
imp 2590 76
all 2591
imp 2592 76
imp 2593 76
all 2594
imp 2595 76
imp 2596 1256
imp 2597 76
imp 2598 76
imp 2520 2599
imp 2600 76
imp 2601 76
all 2602
imp 2603 76
imp 2604 76
all 2605
imp 2606 76
imp 2381 2607
all 2608
imp 986 829
imp 2610 76
imp 2611 76
imp 921 2612
imp 2613 76
imp 2614 76
imp 905 2615
imp 2616 76
imp 2617 76
all 2618
imp 2619 76
imp 2620 76
all 2621
imp 2622 76
imp 2623 76
all 2624
imp 2625 76
imp 2626 76
all 2627
imp 2628 76
imp 2629 649
imp 2630 76
imp 2631 76
imp 296 2632
imp 2633 76
imp 2634 76
all 2635
imp 2636 76
imp 2637 76
all 2638
imp 2639 76
imp 700 2640
all 2641
imp 2642 76
imp 696 2643
imp 2644 76
imp 2645 76
imp 332 2646
imp 2647 76
imp 2648 76
all 2649
imp 2650 76
imp 2651 76
all 2652
imp 2653 76
= 351 912
imp 2655 76
all 2656
imp 2657 76
= 358 737
imp 2658 2659
+ 912 1
= 2661 350
imp 2662 76
all 2663
imp 2664 76
imp 2665 367
imp 2666 76
imp 2660 2667
imp 2668 76
* 372 445
s 2670
= 333 2671
imp 2672 76
all 2673
imp 2674 76
* 1 2671
+ 2676 99
= 747 2677
imp 2678 76
all 2679
imp 2680 76
imp 2681 76
imp 2675 2682
imp 2683 76
+ 1591 1
= 2685 350
imp 2686 76
all 2687
imp 2688 76
imp 2689 396
= 399 416
v n25
= 147 2692
imp 2693 76
all 2694
imp 2695 76
imp 2696 440
all 2697
all 2698
s 930
* 2700 5
s 2701
= 444 2702
imp 2703 76
all 2704
imp 2705 76
* 1 2702
+ 2707 200
= 17 2708
imp 2709 76
all 2710
imp 2711 76
imp 2712 76
imp 2706 2713
imp 2714 76
imp 2715 76
imp 2699 2716
imp 2717 76
imp 2718 76
imp 415 2719
imp 2720 76
imp 2721 76
all 2722
imp 2723 76
imp 2724 76
all 2725
imp 2726 76
imp 2727 553
imp 2728 76
imp 2729 76
imp 2691 2730
imp 2731 76
imp 2732 76
all 2733
imp 2734 76
imp 2735 76
all 2736
imp 2737 76
imp 2738 76
all 2739
imp 2740 76
imp 2741 76
all 2742
imp 2743 76
imp 2658 2744
imp 2745 76
imp 2690 2746
imp 2747 76
imp 2748 1019
imp 2749 76
imp 2750 76
imp 2684 2751
imp 2752 76
imp 2753 76
imp 2669 2754
imp 2755 76
imp 2756 76
all 2757
imp 2758 76
imp 2759 76
all 2760
imp 2761 76
imp 2762 76
all 2763
imp 2764 76
imp 2765 76
all 2766
imp 2767 76
imp 2768 649
imp 2769 76
imp 2770 76
imp 296 2771
imp 2772 76
imp 2773 76
all 2774
imp 2775 76
imp 2776 76
all 2777
imp 2778 76
imp 890 2779
all 2780
imp 2781 76
imp 886 2782
imp 2783 76
imp 2784 76
imp 332 2785
imp 2786 76
imp 2787 76
all 2788
imp 2789 76
imp 2790 76
all 2791
imp 2792 76
= 1065 352
imp 2794 76
all 2795
imp 2796 76
= 1070 359
imp 2797 2798
= 362 509
imp 2800 76
all 2801
imp 2802 76
imp 2803 367
imp 2804 76
imp 2799 2805
imp 2806 76
* 1083 373
s 2808
= 333 2809
imp 2810 76
all 2811
imp 2812 76
* 1 2809
+ 2814 99
= 380 2815
imp 2816 76
all 2817
imp 2818 76
imp 2819 76
imp 2813 2820
imp 2821 76
= 391 509
imp 2823 76
all 2824
imp 2825 76
imp 2826 396
= 1106 400
imp 473 1180
imp 2829 76
imp 2830 76
imp 2828 2831
imp 2832 76
imp 2833 76
all 2834
imp 2835 76
imp 2836 76
all 2837
imp 2838 76
imp 2839 76
all 2840
imp 2841 76
imp 2842 76
all 2843
imp 2844 76
imp 2797 2845
imp 2846 76
imp 2827 2847
imp 2848 76
imp 2849 1234
imp 2850 76
imp 2851 76
imp 2822 2852
imp 2853 76
imp 2854 76
imp 2807 2855
imp 2856 76
imp 2857 76
all 2858
imp 2859 76
imp 2860 76
all 2861
imp 2862 76
imp 2863 76
all 2864
imp 2865 76
imp 2866 76
all 2867
imp 2868 76
imp 2869 1256
imp 2870 76
imp 2871 76
imp 2793 2872
imp 2873 76
imp 2874 76
all 2875
imp 2876 76
imp 2877 76
all 2878
imp 2879 76
imp 2654 2880
all 2881
all 2882
imp 2411 832
imp 2884 76
imp 2885 76
imp 715 2886
imp 2887 76
imp 2888 76
all 2889
imp 2890 76
imp 2891 76
all 2892
imp 2893 76
imp 2894 76
all 2895
imp 2896 76
imp 2897 76
all 2898
imp 2899 76
imp 2900 649
imp 2901 76
imp 2902 76
imp 296 2903
imp 2904 76
imp 2905 76
all 2906
imp 2907 76
imp 2908 76
all 2909
imp 2910 76
imp 700 2911
all 2912
imp 2913 76
imp 696 2914
imp 2915 76
imp 2916 76
imp 332 2917
imp 2918 76
imp 2919 76
all 2920
imp 2921 76
imp 2922 76
all 2923
imp 2924 76
* 372 747
s 2926
= 333 2927
imp 2928 76
all 2929
imp 2930 76
* 1 2927
+ 2932 99
= 416 2933
imp 2934 76
all 2935
imp 2936 76
imp 2937 76
imp 2931 2938
imp 2939 76
imp 2940 1022
imp 2941 76
imp 2942 76
imp 905 2943
imp 2944 76
imp 2945 76
all 2946
imp 2947 76
imp 2948 76
all 2949
imp 2950 76
imp 2951 76
all 2952
imp 2953 76
imp 2954 76
all 2955
imp 2956 76
imp 2957 649
imp 2958 76
imp 2959 76
imp 296 2960
imp 2961 76
imp 2962 76
all 2963
imp 2964 76
imp 2965 76
all 2966
imp 2967 76
imp 890 2968
all 2969
imp 2970 76
imp 886 2971
imp 2972 76
imp 2973 76
imp 332 2974
imp 2975 76
imp 2976 76
all 2977
imp 2978 76
imp 2979 76
all 2980
imp 2981 76
* 1083 380
s 2983
= 333 2984
imp 2985 76
all 2986
imp 2987 76
* 1 2984
+ 2989 99
= 400 2990
imp 2991 76
all 2992
imp 2993 76
imp 2994 76
imp 2988 2995
imp 2996 76
imp 2997 1237
imp 2998 76
imp 2999 76
imp 1082 3000
imp 3001 76
imp 3002 76
all 3003
imp 3004 76
imp 3005 76
all 3006
imp 3007 76
imp 3008 76
all 3009
imp 3010 76
imp 3011 76
all 3012
imp 3013 76
imp 3014 1256
imp 3015 76
imp 3016 76
imp 2982 3017
imp 3018 76
imp 3019 76
all 3020
imp 3021 76
imp 3022 76
all 3023
imp 3024 76
imp 2925 3025
all 3026
all 3027
all 3028
= 747 723
imp 3030 76
all 3031
imp 3032 76
imp 3033 76
imp 721 3034
imp 3035 76
imp 3036 832
imp 3037 76
imp 3038 76
imp 715 3039
imp 3040 76
imp 3041 76
all 3042
imp 3043 76
imp 3044 76
all 3045
imp 3046 76
imp 3047 76
all 3048
imp 3049 76
imp 3050 76
all 3051
imp 3052 76
imp 3053 649
imp 3054 76
imp 3055 76
imp 296 3056
imp 3057 76
imp 3058 76
all 3059
imp 3060 76
imp 3061 76
all 3062
imp 3063 76
imp 700 3064
all 3065
imp 3066 76
imp 696 3067
imp 3068 76
imp 3069 76
imp 332 3070
imp 3071 76
imp 3072 76
all 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
= 739 914
imp 3079 76
all 3080
imp 3081 76
imp 3082 76
imp 911 3083
imp 3084 76
imp 3085 1022
imp 3086 76
imp 3087 76
imp 905 3088
imp 3089 76
imp 3090 76
all 3091
imp 3092 76
imp 3093 76
all 3094
imp 3095 76
imp 3096 76
all 3097
imp 3098 76
imp 3099 76
all 3100
imp 3101 76
imp 3102 649
imp 3103 76
imp 3104 76
imp 296 3105
imp 3106 76
imp 3107 76
all 3108
imp 3109 76
imp 3110 76
all 3111
imp 3112 76
imp 890 3113
all 3114
imp 3115 76
imp 886 3116
imp 3117 76
imp 3118 76
imp 332 3119
imp 3120 76
imp 3121 76
all 3122
imp 3123 76
imp 3124 76
all 3125
imp 3126 76
= 737 1091
imp 3128 76
all 3129
imp 3130 76
imp 3131 76
imp 1089 3132
imp 3133 76
imp 3134 1237
imp 3135 76
imp 3136 76
imp 1082 3137
imp 3138 76
imp 3139 76
all 3140
imp 3141 76
imp 3142 76
all 3143
imp 3144 76
imp 3145 76
all 3146
imp 3147 76
imp 3148 76
all 3149
imp 3150 76
imp 3151 1256
imp 3152 76
imp 3153 76
imp 3127 3154
imp 3155 76
imp 3156 76
all 3157
imp 3158 76
imp 3159 76
all 3160
imp 3161 76
imp 3078 3162
all 3163
all 3164
all 3165
all 3166
spec 1273 114 1864
spec 3167 99 3168
spec 3029 17 3169
spec 2883 0 3170
spec 2609 5 3171
spec 2367 1 3172
mp 1540 3173 1864
= 17 0
= 99 1
= 13 0
= 1 17
= 333 2188
imp 3179 76
all 3180
imp 3181 76
+ 2193 99
= 17 3183
imp 3184 76
all 3185
imp 3186 76
imp 3187 76
imp 3182 3188
imp 3189 76
imp 3190 2239
imp 3191 76
imp 3192 76
imp 332 3193
imp 3194 76
imp 3195 76
all 3196
imp 3197 76
imp 3198 76
all 3199
imp 3200 76
imp 3201 161
= 115 200
imp 3203 76
all 3204
imp 3205 76
= 199 200
imp 3207 76
all 3208
imp 3209 76
= 115 198
imp 3211 76
all 3212
imp 3213 76
+ 200 1
= 3215 201
imp 3216 76
all 3217
imp 3218 76
= 444 5
imp 3220 76
all 3221
imp 3222 76
= 3215 5
imp 3224 76
all 3225
imp 3226 76
imp 3223 3227
imp 3219 3228
= 1279 17
imp 3230 76
all 3231
imp 3232 76
= 1279 5
imp 3234 76
all 3235
imp 3236 76
imp 95 3237
imp 3233 3238
all 3239
spec 112 99 1864
spec 3240 221 3241
spec 3229 114 3242
spec 89 99 1864
mp 3214 3243 3244
mp 3210 3245 1864
mp 3206 1864 3246
spec 3202 5 3247
mp 1998 3248 1864
refl 5
law 3250
subst 3178 5 0 3249 3251
= 2 0
= 1 5
= 444 357
imp 3255 76
all 3256
imp 3257 76
imp 2355 161
imp 3258 3259
= 147 350
imp 3261 76
all 3262
imp 3263 76
= 1279 359
imp 3265 76
all 3266
imp 3267 76
= 1284 398
imp 3268 3269
= 1552 357
imp 3271 76
all 3272
imp 3273 76
imp 3274 367
imp 3275 76
imp 3270 3276
imp 3277 76
* 517 352
s 3279
= 333 3280
imp 3281 76
all 3282
imp 3283 76
* 1 3280
+ 3285 99
= 373 3286
imp 3287 76
all 3288
imp 3289 76
imp 3290 76
imp 3284 3291
imp 3292 76
= 1577 357
imp 3294 76
all 3295
imp 3296 76
imp 3297 396
= 1316 380
imp 1618 1378
imp 3300 76
imp 3301 76
imp 3299 3302
imp 3303 76
imp 3304 76
all 3305
imp 3306 76
imp 3307 76
all 3308
imp 3309 76
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
all 3314
imp 3315 76
imp 3268 3316
imp 3317 76
imp 3298 3318
imp 3319 76
imp 3320 1432
imp 3321 76
imp 3322 76
imp 3293 3323
imp 3324 76
imp 3325 76
imp 3278 3326
imp 3327 76
imp 3328 76
all 3329
imp 3330 76
imp 3331 76
all 3332
imp 3333 76
imp 3334 76
all 3335
imp 3336 76
imp 3337 76
all 3338
imp 3339 76
imp 3340 161
imp 3264 3341
all 3342
* 517 373
s 3344
= 333 3345
imp 3346 76
all 3347
imp 3348 76
* 1 3345
+ 3350 99
= 380 3351
imp 3352 76
all 3353
imp 3354 76
imp 3355 76
imp 3349 3356
imp 3357 76
imp 3358 1435
imp 3359 76
imp 3360 76
imp 1294 3361
imp 3362 76
imp 3363 76
all 3364
imp 3365 76
imp 3366 76
all 3367
imp 3368 76
imp 3369 76
all 3370
imp 3371 76
imp 3372 76
all 3373
imp 3374 76
imp 3375 161
imp 1278 3376
all 3377
all 3378
= 400 1302
imp 3380 76
all 3381
imp 3382 76
imp 3383 76
imp 1300 3384
imp 3385 76
imp 3386 1435
imp 3387 76
imp 3388 76
imp 1294 3389
imp 3390 76
imp 3391 76
all 3392
imp 3393 76
imp 3394 76
all 3395
imp 3396 76
imp 3397 76
all 3398
imp 3399 76
imp 3400 76
all 3401
imp 3402 76
imp 3403 161
imp 1278 3404
all 3405
all 3406
all 3407
mp 1459 1864 1864
spec 1458 357 3409
spec 3408 200 3410
spec 3379 114 3411
spec 3343 99 3412
spec 3260 1 3413
mp 3210 3414 1864
mp 2111 3415 1864
refl 1
law 3417
subst 3254 1 0 3416 3418
add0 0
law 3420
subst 3253 0 1 3419 3421
subst 3177 0 5 3252 3422
subst 3176 8 0 3423 1864
intro 3424
mp 1255 1864 1864
intro 3426
intro 3427
mp 2112 1864 3428
intro 3429
dne 3430
mp 1255 3425 3431
intro 3432
mp 2111 1864 1864
intro 3434
intro 3435
mp 2112 1864 3436
intro 3437
dne 3438
mp 2111 3433 3439
intro 3440
mp 2113 1864 1864
intro 3442
intro 3443
mp 2115 1864 3444
intro 3445
dne 3446
mp 2113 3441 3447
intro 3448
mp 1998 1864 1864
intro 3450
intro 3451
mp 2115 1864 3452
intro 3453
dne 3454
mp 1998 3449 3455
intro 3456
mp 2116 3457 1864
mp 3175 1864 3458
intro 3459
gen 3460
mp 2118 1864 3461
intro 3462
dne 3463
mp 396 1864 3464
intro 3465
gen 3466
mp 2121 3174 3467
intro 3468
dne 3469
intro 3470
gen 3471
intro 3472
intro 3473
gen 3474
mp 1545 1874 3475
gen 3476
gen 3477
gen 3478
intro 3479
intro 3480
intro 1864
mp 1460 3481 3482
intro 3483
* 5 747
s 3485
+ 3486 1
= 3487 426
imp 3488 76
all 3489
imp 3490 76
+ 431 3485
= 114 3492
imp 3493 76
all 3494
imp 3495 76
imp 3496 76
imp 3491 3497
imp 3498 76
imp 267 3499
imp 513 3500
all 3501
all 3502
imp 3503 533
imp 3504 76
imp 3505 76
imp 415 3506
imp 3507 76
imp 3508 76
all 3509
imp 3510 76
imp 3511 76
all 3512
imp 3513 76
imp 3514 607
imp 3515 76
imp 3516 76
imp 2475 3517
imp 3518 76
imp 3519 76
imp 2411 3520
imp 3521 76
imp 3522 76
imp 2396 3523
imp 3524 76
imp 3525 76
all 3526
imp 3527 76
imp 3528 76
all 3529
imp 3530 76
imp 3531 76
all 3532
imp 3533 76
imp 3534 76
all 3535
imp 3536 76
imp 3537 649
imp 3538 76
imp 3539 76
imp 296 3540
imp 3541 76
imp 3542 76
all 3543
imp 3544 76
imp 3545 76
all 3546
imp 3547 76
imp 2205 3548
all 3549
imp 3550 76
imp 2201 3551
imp 3552 76
imp 3553 76
imp 332 3554
imp 3555 76
imp 3556 76
all 3557
imp 3558 76
imp 3559 76
all 3560
imp 3561 76
= 2005 359
imp 3563 76
all 3564
imp 3565 76
= 2255 398
imp 3566 3567
= 1552 1071
imp 3569 76
all 3570
imp 3571 76
imp 3572 367
imp 3573 76
imp 3568 3574
imp 3575 76
* 2029 352
s 3577
= 333 3578
imp 3579 76
all 3580
imp 3581 76
* 1 3578
+ 3583 99
= 373 3584
imp 3585 76
all 3586
imp 3587 76
imp 3588 76
imp 3582 3589
imp 3590 76
= 1577 1071
imp 3592 76
all 3593
imp 3594 76
imp 3595 396
= 2286 380
imp 1618 2314
imp 3598 76
imp 3599 76
imp 3597 3600
imp 3601 76
imp 3602 76
all 3603
imp 3604 76
imp 3605 76
all 3606
imp 3607 76
imp 3608 76
all 3609
imp 3610 76
imp 3611 76
all 3612
imp 3613 76
imp 3566 3614
imp 3615 76
imp 3596 3616
imp 3617 76
* 5 380
s 3619
+ 3620 1
= 3621 426
imp 3622 76
all 3623
imp 3624 76
+ 431 3619
= 114 3626
imp 3627 76
all 3628
imp 3629 76
imp 3630 76
imp 3625 3631
imp 3632 76
imp 267 3633
imp 513 3634
all 3635
all 3636
imp 3637 533
imp 3638 76
imp 3639 76
imp 415 3640
imp 3641 76
imp 3642 76
all 3643
imp 3644 76
imp 3645 76
all 3646
imp 3647 76
imp 3648 607
imp 3649 76
imp 3650 76
imp 3618 3651
imp 3652 76
imp 3653 76
imp 3591 3654
imp 3655 76
imp 3656 76
imp 3576 3657
imp 3658 76
imp 3659 76
all 3660
imp 3661 76
imp 3662 76
all 3663
imp 3664 76
imp 3665 76
all 3666
imp 3667 76
imp 3668 76
all 3669
imp 3670 76
= 99 8
imp 3672 76
imp 3671 3673
imp 3674 76
imp 3675 76
imp 3562 3676
imp 3677 76
imp 3678 76
all 3679
imp 3680 76
imp 3681 76
all 3682
imp 3683 76
* 1083 5
s 3685
= 199 3686
imp 3687 76
all 3688
imp 3689 76
* 1 3686
+ 3691 114
= 17 3692
imp 3693 76
all 3694
imp 3695 76
imp 3696 76
imp 3690 3697
imp 3698 76
= 7 1071
imp 3700 76
all 3701
imp 3702 76
* 5 416
s 3704
+ 3705 1
= 3706 426
imp 3707 76
all 3708
imp 3709 76
+ 431 3704
= 114 3711
imp 3712 76
all 3713
imp 3714 76
imp 3715 76
imp 3710 3716
imp 3717 76
imp 267 3718
imp 513 3719
all 3720
all 3721
imp 3722 533
imp 3723 76
imp 3724 76
imp 415 3725
imp 3726 76
imp 3727 76
all 3728
imp 3729 76
imp 3730 76
all 3731
imp 3732 76
imp 3733 607
imp 3734 76
imp 3735 76
imp 2748 3736
imp 3737 76
imp 3738 76
imp 2684 3739
imp 3740 76
imp 3741 76
imp 2669 3742
imp 3743 76
imp 3744 76
all 3745
imp 3746 76
imp 3747 76
all 3748
imp 3749 76
imp 3750 76
all 3751
imp 3752 76
imp 3753 76
all 3754
imp 3755 76
imp 3756 649
imp 3757 76
imp 3758 76
imp 296 3759
imp 3760 76
imp 3761 76
all 3762
imp 3763 76
imp 3764 76
all 3765
imp 3766 76
imp 3703 3767
all 3768
imp 3769 76
imp 3699 3770
imp 3771 76
imp 3772 76
imp 332 3773
imp 3774 76
imp 3775 76
all 3776
imp 3777 76
imp 3778 76
all 3779
imp 3780 76
= 1074 352
imp 3782 76
all 3783
imp 3784 76
= 1316 359
imp 3785 3786
= 362 398
imp 3788 76
all 3789
imp 3790 76
imp 3791 367
imp 3792 76
imp 3787 3793
imp 3794 76
* 1099 373
s 3796
= 333 3797
imp 3798 76
all 3799
imp 3800 76
* 1 3797
+ 3802 99
= 380 3803
imp 3804 76
all 3805
imp 3806 76
imp 3807 76
imp 3801 3808
imp 3809 76
= 391 398
imp 3811 76
all 3812
imp 3813 76
imp 3814 396
+ 373 99
= 3816 400
= 199 1117
imp 3818 76
all 3819
imp 3820 76
+ 1122 114
= 17 3822
imp 3823 76
all 3824
imp 3825 76
imp 3826 76
imp 3821 3827
imp 3828 76
imp 3829 76
imp 1114 3830
imp 3831 76
imp 3832 76
imp 415 3833
imp 3834 76
imp 3835 76
all 3836
imp 3837 76
imp 3838 76
all 3839
imp 3840 76
imp 3841 550
imp 3842 76
imp 3843 76
imp 473 3844
imp 3845 76
imp 3846 76
imp 3817 3847
imp 3848 76
imp 3849 76
all 3850
imp 3851 76
imp 3852 76
all 3853
imp 3854 76
imp 3855 76
all 3856
imp 3857 76
imp 3858 76
all 3859
imp 3860 76
imp 3785 3861
imp 3862 76
imp 3815 3863
imp 3864 76
imp 3865 610
imp 3866 76
imp 3867 76
imp 3810 3868
imp 3869 76
imp 3870 76
imp 3795 3871
imp 3872 76
imp 3873 76
all 3874
imp 3875 76
imp 3876 76
all 3877
imp 3878 76
imp 3879 76
all 3880
imp 3881 76
imp 3882 76
all 3883
imp 3884 76
= 114 8
imp 3886 76
imp 3885 3887
imp 3888 76
imp 3889 76
imp 3781 3890
imp 3891 76
imp 3892 76
all 3893
imp 3894 76
imp 3895 76
all 3896
imp 3897 76
* 517 99
s 3899
= 147 3900
imp 3901 76
all 3902
imp 3903 76
* 1 3900
+ 3905 17
= 114 3906
imp 3907 76
all 3908
imp 3909 76
imp 3910 76
imp 3904 3911
imp 3912 76
s 517
* 3914 99
s 3915
= 632 3916
imp 3917 76
all 3918
imp 3919 76
* 1 3916
+ 3921 18
= 114 3922
imp 3923 76
all 3924
imp 3925 76
imp 3926 76
imp 3920 3927
imp 3928 76
imp 3929 76
imp 3885 3930
imp 3931 76
imp 3932 76
imp 3913 3933
imp 3934 76
imp 3935 76
all 3936
imp 3937 76
imp 3938 76
all 3939
= 199 198
imp 3941 76
all 3942
imp 3943 76
spec 861 99 1864
spec 79 221 1864
mp 3944 3945 3946
* 2029 5
s 3948
= 199 3949
imp 3950 76
all 3951
imp 3952 76
* 1 3949
+ 3954 114
= 17 3955
imp 3956 76
all 3957
imp 3958 76
imp 3959 76
imp 3953 3960
imp 3961 76
= 7 398
imp 3963 76
all 3964
imp 3965 76
= 351 445
imp 3967 76
all 3968
imp 3969 76
= 358 912
imp 3970 3971
+ 445 1
= 3973 350
imp 3974 76
all 3975
imp 3976 76
imp 3977 367
imp 3978 76
imp 3972 3979
imp 3980 76
+ 446 1
= 3982 350
imp 3983 76
all 3984
imp 3985 76
imp 3986 396
= 399 739
v n26
= 147 3989
imp 3990 76
all 3991
imp 3992 76
imp 3993 440
all 3994
all 3995
s 2419
* 3997 5
s 3998
= 444 3999
imp 4000 76
all 4001
imp 4002 76
* 1 3999
+ 4004 200
= 17 4005
imp 4006 76
all 4007
imp 4008 76
imp 4009 76
imp 4003 4010
imp 4011 76
imp 4012 76
imp 3996 4013
imp 4014 76
imp 4015 76
imp 415 4016
imp 4017 76
imp 4018 76
all 4019
imp 4020 76
imp 4021 76
all 4022
imp 4023 76
imp 4024 553
imp 4025 76
imp 4026 76
imp 3988 4027
imp 4028 76
imp 4029 76
all 4030
imp 4031 76
imp 4032 76
all 4033
imp 4034 76
imp 4035 76
all 4036
imp 4037 76
imp 4038 76
all 4039
imp 4040 76
imp 3970 4041
imp 4042 76
imp 3987 4043
imp 4044 76
* 5 739
s 4046
+ 4047 1
= 4048 426
imp 4049 76
all 4050
imp 4051 76
+ 431 4046
= 114 4053
imp 4054 76
all 4055
imp 4056 76
imp 4057 76
imp 4052 4058
imp 4059 76
imp 267 4060
imp 513 4061
all 4062
all 4063
imp 4064 533
imp 4065 76
imp 4066 76
imp 415 4067
imp 4068 76
imp 4069 76
all 4070
imp 4071 76
imp 4072 76
all 4073
imp 4074 76
imp 4075 607
imp 4076 76
imp 4077 76
imp 4045 4078
imp 4079 76
imp 4080 76
imp 2940 4081
imp 4082 76
imp 4083 76
imp 3981 4084
imp 4085 76
imp 4086 76
all 4087
imp 4088 76
imp 4089 76
all 4090
imp 4091 76
imp 4092 76
all 4093
imp 4094 76
imp 4095 76
all 4096
imp 4097 76
imp 4098 649
imp 4099 76
imp 4100 76
imp 296 4101
imp 4102 76
imp 4103 76
all 4104
imp 4105 76
imp 4106 76
all 4107
imp 4108 76
imp 3966 4109
all 4110
imp 4111 76
imp 3962 4112
imp 4113 76
imp 4114 76
imp 332 4115
imp 4116 76
imp 4117 76
all 4118
imp 4119 76
imp 4120 76
all 4121
imp 4122 76
= 1552 373
imp 4124 76
all 4125
imp 4126 76
= 399 352
imp 4127 4128
= 707 359
imp 4130 76
all 4131
imp 4132 76
imp 4133 367
imp 4134 76
imp 4129 4135
imp 4136 76
* 1576 380
s 4138
= 333 4139
imp 4140 76
all 4141
imp 4142 76
* 1 4139
+ 4144 99
= 400 4145
imp 4146 76
all 4147
imp 4148 76
imp 4149 76
imp 4143 4150
imp 4151 76
= 731 359
imp 4153 76
all 4154
imp 4155 76
imp 4156 396
+ 380 99
= 4158 737
= 199 1593
imp 4160 76
all 4161
imp 4162 76
+ 1598 114
= 17 4164
imp 4165 76
all 4166
imp 4167 76
imp 4168 76
imp 4163 4169
imp 4170 76
imp 4171 76
imp 1590 4172
imp 4173 76
imp 4174 76
imp 415 4175
imp 4176 76
imp 4177 76
all 4178
imp 4179 76
imp 4180 76
all 4181
imp 4182 76
imp 4183 550
imp 4184 76
imp 4185 76
imp 775 4186
imp 4187 76
imp 4188 76
imp 4159 4189
imp 4190 76
imp 4191 76
all 4192
imp 4193 76
imp 4194 76
all 4195
imp 4196 76
imp 4197 76
all 4198
imp 4199 76
imp 4200 76
all 4201
imp 4202 76
imp 4127 4203
imp 4204 76
imp 4157 4205
imp 4206 76
imp 4207 829
imp 4208 76
imp 4209 76
imp 4152 4210
imp 4211 76
imp 4212 76
imp 4137 4213
imp 4214 76
imp 4215 76
all 4216
imp 4217 76
imp 4218 76
all 4219
imp 4220 76
imp 4221 76
all 4222
imp 4223 76
imp 4224 76
all 4225
imp 4226 76
= 200 8
imp 4228 76
imp 4227 4229
imp 4230 76
imp 4231 76
imp 4123 4232
imp 4233 76
imp 4234 76
all 4235
imp 4236 76
imp 4237 76
all 4238
imp 4239 76
* 1099 5
s 4241
= 199 4242
imp 4243 76
all 4244
imp 4245 76
* 1 4242
+ 4247 114
= 17 4248
imp 4249 76
all 4250
imp 4251 76
imp 4252 76
imp 4246 4253
imp 4254 76
= 7 359
imp 4256 76
all 4257
imp 4258 76
= 351 747
imp 4260 76
all 4261
imp 4262 76
= 358 445
imp 4263 4264
+ 747 1
= 4266 350
imp 4267 76
all 4268
imp 4269 76
imp 4270 367
imp 4271 76
imp 4265 4272
imp 4273 76
* 372 416
s 4275
= 333 4276
imp 4277 76
all 4278
imp 4279 76
* 1 4276
+ 4281 99
= 739 4282
imp 4283 76
all 4284
imp 4285 76
imp 4286 76
imp 4280 4287
imp 4288 76
+ 748 1
= 4290 350
imp 4291 76
all 4292
imp 4293 76
imp 4294 396
= 399 1897
v n27
= 147 4297
imp 4298 76
all 4299
imp 4300 76
imp 4301 440
all 4302
all 4303
s 2692
* 4305 5
s 4306
= 444 4307
imp 4308 76
all 4309
imp 4310 76
* 1 4307
+ 4312 200
= 17 4313
imp 4314 76
all 4315
imp 4316 76
imp 4317 76
imp 4311 4318
imp 4319 76
imp 4320 76
imp 4304 4321
imp 4322 76
imp 4323 76
imp 415 4324
imp 4325 76
imp 4326 76
all 4327
imp 4328 76
imp 4329 76
all 4330
imp 4331 76
imp 4332 553
imp 4333 76
imp 4334 76
imp 4296 4335
imp 4336 76
imp 4337 76
all 4338
imp 4339 76
imp 4340 76
all 4341
imp 4342 76
imp 4343 76
all 4344
imp 4345 76
imp 4346 76
all 4347
imp 4348 76
imp 4263 4349
imp 4350 76
imp 4295 4351
imp 4352 76
* 5 1897
s 4354
+ 4355 1
= 4356 426
imp 4357 76
all 4358
imp 4359 76
+ 431 4354
= 114 4361
imp 4362 76
all 4363
imp 4364 76
imp 4365 76
imp 4360 4366
imp 4367 76
imp 267 4368
imp 513 4369
all 4370
all 4371
imp 4372 533
imp 4373 76
imp 4374 76
imp 415 4375
imp 4376 76
imp 4377 76
all 4378
imp 4379 76
imp 4380 76
all 4381
imp 4382 76
imp 4383 607
imp 4384 76
imp 4385 76
imp 4353 4386
imp 4387 76
imp 4388 76
imp 4289 4389
imp 4390 76
imp 4391 76
imp 4274 4392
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
imp 4406 649
imp 4407 76
imp 4408 76
imp 296 4409
imp 4410 76
imp 4411 76
all 4412
imp 4413 76
imp 4414 76
all 4415
imp 4416 76
imp 4259 4417
all 4418
imp 4419 76
imp 4255 4420
imp 4421 76
imp 4422 76
imp 332 4423
imp 4424 76
imp 4425 76
all 4426
imp 4427 76
imp 4428 76
all 4429
imp 4430 76
= 362 380
imp 4432 76
all 4433
imp 4434 76
imp 4435 1107
= 1881 352
imp 4437 76
all 4438
imp 4439 76
imp 4440 367
imp 4441 76
imp 4436 4442
imp 4443 76
* 390 400
s 4445
= 333 4446
imp 4447 76
all 4448
imp 4449 76
* 1 4446
+ 4451 99
= 737 4452
imp 4453 76
all 4454
imp 4455 76
imp 4456 76
imp 4450 4457
imp 4458 76
= 1890 352
imp 4460 76
all 4461
imp 4462 76
imp 4463 396
+ 400 99
= 4465 912
= 199 448
imp 4467 76
all 4468
imp 4469 76
+ 453 114
= 17 4471
imp 4472 76
all 4473
imp 4474 76
imp 4475 76
imp 4470 4476
imp 4477 76
imp 4478 76
imp 443 4479
imp 4480 76
imp 4481 76
imp 415 4482
imp 4483 76
imp 4484 76
all 4485
imp 4486 76
imp 4487 76
all 4488
imp 4489 76
imp 4490 550
imp 4491 76
imp 4492 76
imp 1932 4493
imp 4494 76
imp 4495 76
imp 4466 4496
imp 4497 76
imp 4498 76
all 4499
imp 4500 76
imp 4501 76
all 4502
imp 4503 76
imp 4504 76
all 4505
imp 4506 76
imp 4507 76
all 4508
imp 4509 76
imp 4435 4510
imp 4511 76
imp 4464 4512
imp 4513 76
* 5 912
s 4515
+ 4516 1
= 4517 426
imp 4518 76
all 4519
imp 4520 76
+ 431 4515
= 114 4522
imp 4523 76
all 4524
imp 4525 76
imp 4526 76
imp 4521 4527
imp 4528 76
imp 267 4529
imp 513 4530
all 4531
all 4532
imp 4533 533
imp 4534 76
imp 4535 76
imp 415 4536
imp 4537 76
imp 4538 76
all 4539
imp 4540 76
imp 4541 76
all 4542
imp 4543 76
imp 4544 607
imp 4545 76
imp 4546 76
imp 4514 4547
imp 4548 76
imp 4549 76
imp 4459 4550
imp 4551 76
imp 4552 76
imp 4444 4553
imp 4554 76
imp 4555 76
all 4556
imp 4557 76
imp 4558 76
all 4559
imp 4560 76
imp 4561 76
all 4562
imp 4563 76
imp 4564 76
all 4565
imp 4566 76
= 357 8
imp 4568 76
imp 4567 4569
imp 4570 76
imp 4571 76
imp 4431 4572
imp 4573 76
imp 4574 76
all 4575
imp 4576 76
imp 4577 76
all 4578
imp 4579 76
= 444 3949
imp 4581 76
all 4582
imp 4583 76
+ 3954 200
= 17 4585
imp 4586 76
all 4587
imp 4588 76
imp 4589 76
imp 4584 4590
imp 4591 76
imp 4592 4112
imp 4593 76
imp 4594 76
imp 332 4595
imp 4596 76
imp 4597 76
all 4598
imp 4599 76
imp 4600 76
all 4601
imp 4602 76
= 200 25
imp 4604 76
imp 4227 4605
imp 4606 76
imp 4607 76
imp 4603 4608
imp 4609 76
imp 4610 76
all 4611
imp 4612 76
spec 4578 5 1864
spec 4611 1 1864
= 200 325
imp 4616 76
all 4617
imp 4618 76
imp 4619 76
imp 323 4620
imp 4621 76
= 200 3183
imp 4623 76
all 4624
imp 4625 76
imp 4626 76
imp 3182 4627
imp 4628 76
= 509 289
imp 4630 76
all 4631
imp 4632 76
imp 4633 76
imp 287 4634
imp 4635 76
= 509 641
imp 4637 76
all 4638
imp 4639 76
imp 4640 76
imp 639 4641
imp 4642 76
imp 4643 76
imp 3537 4644
imp 4645 76
imp 4646 76
imp 4636 4647
imp 4648 76
imp 4649 76
all 4650
imp 4651 76
imp 4652 76
all 4653
imp 4654 76
imp 2205 4655
all 4656
imp 4657 76
imp 4629 4658
imp 4659 76
imp 4660 76
imp 4622 4661
imp 4662 76
imp 4663 76
all 4664
imp 4665 76
spec 3779 99 1864
* 316 99
s 4668
= 317 4669
imp 4670 76
all 4671
imp 4672 76
* 1 4669
+ 4674 0
= 114 4675
imp 4676 76
all 4677
imp 4678 76
imp 4679 76
imp 4673 4680
imp 4681 76
* 221 357
s 4683
= 147 4684
imp 4685 76
all 4686
imp 4687 76
* 1 4684
+ 4689 17
= 350 4690
imp 4691 76
all 4692
imp 4693 76
imp 4694 76
imp 4688 4695
imp 4696 76
* 633 357
s 4698
= 632 4699
imp 4700 76
all 4701
imp 4702 76
* 1 4699
+ 4704 18
= 350 4705
imp 4706 76
all 4707
imp 4708 76
imp 4709 76
imp 4703 4710
imp 4711 76
imp 4712 76
imp 1039 4713
imp 4714 76
imp 4715 76
imp 4697 4716
imp 4717 76
imp 4718 76
all 4719
imp 4720 76
imp 4721 76
all 4722
imp 4723 76
imp 890 4724
all 4725
imp 4726 76
imp 3913 4727
imp 4728 76
imp 4729 76
imp 4682 4730
imp 4731 76
spec 4664 17 1864
mp 4682 1864 1864
mp 3913 1864 1864
= 7 372
imp 4736 76
all 4737
imp 4738 76
= 7 1083
imp 4740 76
all 4741
imp 4742 76
* 221 350
s 4744
= 147 4745
imp 4746 76
all 4747
imp 4748 76
* 1 4745
+ 4750 17
= 509 4751
imp 4752 76
all 4753
imp 4754 76
imp 4755 76
imp 4749 4756
imp 4757 76
* 633 350
s 4759
= 632 4760
imp 4761 76
all 4762
imp 4763 76
* 1 4760
+ 4765 18
= 509 4766
imp 4767 76
all 4768
imp 4769 76
imp 4770 76
imp 4764 4771
imp 4772 76
imp 4773 76
imp 3537 4774
imp 4775 76
imp 4776 76
imp 4758 4777
imp 4778 76
imp 4779 76
all 4780
imp 4781 76
imp 4782 76
all 4783
imp 4784 76
imp 4743 4785
spec 4786 1 1864
= 351 372
imp 4788 76
all 4789
imp 4790 76
= 1065 5
imp 4792 76
all 4793
imp 4794 76
imp 4795 182
imp 513 4796
= 333 17
imp 4798 76
all 4799
imp 4800 76
= 333 5
imp 4802 76
all 4803
imp 4804 76
imp 95 4805
imp 4801 4806
all 4807
spec 112 163 1864
spec 4808 357 4809
spec 4797 517 4810
mp 890 4811 1864
spec 89 357 1864
mp 4791 4812 4813
mp 4739 4787 4814
intro 4815
gen 4816
mp 4726 4735 4817
intro 4818
mp 4729 4734 4819
intro 4820
mp 4732 4733 4821
intro 4822
mp 4666 4667 4823
intro 4824
mp 3781 1864 4825
mp 3885 1864 1864
= 444 3916
imp 4828 76
all 4829
imp 4830 76
+ 3921 200
= 114 4832
imp 4833 76
all 4834
imp 4835 76
imp 4836 76
imp 4831 4837
imp 4838 76
+ 517 1
s 372
* 4841 114
s 4842
= 4840 4843
imp 4844 76
all 4845
imp 4846 76
* 1 4843
+ 4848 357
= 200 4849
imp 4850 76
all 4851
imp 4852 76
imp 4853 76
imp 4847 4854
imp 4855 76
= 7 4843
imp 4857 76
all 4858
imp 4859 76
+ 4848 5
= 200 4861
imp 4862 76
all 4863
imp 4864 76
imp 4865 76
imp 4860 4866
imp 4867 76
= 200 1
imp 4868 4869
imp 4856 4870
s 1083
* 4872 200
s 4873
= 147 4874
imp 4875 76
all 4876
imp 4877 76
* 1 4874
+ 4879 17
= 357 4880
imp 4881 76
all 4882
imp 4883 76
imp 4884 76
imp 4878 4885
imp 4886 76
= 7 4874
imp 4888 76
all 4889
imp 4890 76
+ 4879 5
= 357 4892
imp 4893 76
all 4894
imp 4895 76
imp 4896 76
imp 4891 4897
imp 4898 76
imp 4899 91
imp 4887 4900
all 4901
= 7 4684
imp 4903 76
all 4904
imp 4905 76
+ 4689 5
= 350 4907
imp 4908 76
all 4909
imp 4910 76
imp 4911 76
imp 4906 4912
imp 4913 76
imp 4914 91
imp 4697 4915
all 4916
all 4917
= 509 301
imp 4919 76
all 4920
imp 4921 76
imp 4922 76
imp 300 4923
imp 4924 76
imp 4925 91
imp 4636 4926
all 4927
all 4928
all 4929
spec 314 99 1864
spec 4930 17 4931
spec 4918 201 4932
spec 4902 114 4933
spec 4871 8 4934
mp 4839 4935 1864
mp 3929 4936 1864
mp 3886 4827 4937
intro 4938
mp 3889 4826 4939
intro 4940
mp 3892 4615 4941
intro 4942
mp 4613 4614 4943
intro 4944
intro 4945
mp 3929 1864 1864
intro 4947
intro 4948
mp 3931 1864 4949
intro 4950
dne 4951
mp 3929 4946 4952
intro 4953
intro 4827
intro 4955
mp 3931 1864 4956
intro 4957
dne 4958
mp 3885 4954 4959
intro 4960
mp 3932 1864 1864
intro 4962
intro 4963
mp 3934 1864 4964
intro 4965
dne 4966
mp 3932 4961 4967
intro 4968
intro 4735
intro 4970
mp 3934 1864 4971
intro 4972
dne 4973
mp 3913 4969 4974
intro 4975
mp 3935 4976 1864
mp 4580 1864 4977
intro 4978
gen 4979
mp 3937 1864 4980
intro 4981
dne 4982
mp 4240 1864 4983
intro 4984
gen 4985
mp 3940 3947 4986
intro 4987
dne 4988
intro 4989
mp 862 1864 1864
intro 4991
intro 4992
mp 864 1864 4993
intro 4994
dne 4995
mp 862 4990 4996
intro 4997
mp 696 1864 1864
intro 4999
intro 5000
mp 864 1864 5001
intro 5002
dne 5003
mp 696 4998 5004
intro 5005
mp 865 1864 1864
intro 5007
intro 5008
mp 867 1864 5009
intro 5010
dne 5011
mp 865 5006 5012
intro 5013
mp 332 1864 1864
intro 5015
intro 5016
mp 867 1864 5017
intro 5018
dne 5019
mp 332 5014 5020
intro 5021
mp 868 5022 1864
mp 3898 1864 5023
intro 5024
gen 5025
mp 870 1864 5026
intro 5027
dne 5028
mp 3684 1864 5029
intro 5030
gen 5031
mp 873 1864 5032
intro 5033
dne 5034
intro 5035
gen 5036
gen 5037
gen 5038
gen 5039
gen 5040
gen 5041
mp 1274 3484 5042
intro 5043
* 316 17
s 5045
= 199 5046
imp 5047 76
all 5048
imp 5049 76
* 1 5046
+ 5051 114
= 99 5052
imp 5053 76
all 5054
imp 5055 76
imp 5056 76
imp 5050 5057
imp 5058 76
= 7 5046
imp 5060 76
all 5061
imp 5062 76
+ 5051 5
= 99 5064
imp 5065 76
all 5066
imp 5067 76
imp 5068 76
imp 5063 5069
imp 5070 76
imp 5071 3176
imp 5059 5072
= 147 4669
imp 5074 76
all 5075
imp 5076 76
+ 4674 17
= 114 5078
imp 5079 76
all 5080
imp 5081 76
imp 5082 76
imp 5077 5083
imp 5084 76
= 7 4669
imp 5086 76
all 5087
imp 5088 76
+ 4674 5
= 114 5090
imp 5091 76
all 5092
imp 5093 76
imp 5094 76
imp 5089 5095
imp 5096 76
imp 5097 91
imp 5085 5098
all 5099
= 357 289
imp 5101 76
all 5102
imp 5103 76
imp 5104 76
imp 287 5105
imp 5106 76
= 357 301
imp 5108 76
all 5109
imp 5110 76
imp 5111 76
imp 300 5112
imp 5113 76
imp 5114 91
imp 5107 5115
all 5116
all 5117
all 5118
spec 314 5 1864
spec 5119 1 5120
spec 312 0 5121
spec 5100 17 5122
spec 5073 0 5123
mp 345 5124 1864
mp 332 5125 1864
intro 5126
mp 662 1864 1864
intro 5128
intro 5129
mp 664 1864 5130
intro 5131
dne 5132
mp 662 5127 5133
intro 5134
mp 345 1864 1864
intro 5136
intro 5137
mp 664 1864 5138
intro 5139
dne 5140
mp 345 5135 5141
intro 5142
mp 665 1864 1864
intro 5144
intro 5145
mp 667 1864 5146
intro 5147
dne 5148
mp 665 5143 5149
intro 5150
mp 667 1864 5017
intro 5152
dne 5153
mp 332 5151 5154
intro 5155
mp 668 5156 1864
mp 3175 1864 5157
intro 5158
gen 5159
mp 670 1864 5160
intro 5161
dne 5162
mp 396 1864 5163
intro 5164
gen 5165
mp 673 1864 5166
intro 5167
dne 5168
intro 5169
gen 5170
gen 5171
gen 5172
gen 5173
gen 5174
mp 680 5044 5175
intro 5176
* 283 1
+ 5178 5
= 5179 200
imp 5180 76
all 5181
imp 5182 76
imp 5183 76
imp 300 5184
imp 5185 76
+ 5178 17
= 5187 200
imp 5188 76
all 5189
imp 5190 76
imp 5191 76
imp 287 5192
imp 5193 76
* 198 200
s 5195
= 333 5196
imp 5197 76
all 5198
imp 5199 76
* 5196 1
+ 5201 99
= 5202 357
imp 5203 76
all 5204
imp 5205 76
imp 5206 76
imp 5200 5207
imp 5208 76
= 7 5196
imp 5210 76
all 5211
imp 5212 76
+ 5201 5
= 5214 357
imp 5215 76
all 5216
imp 5217 76
imp 5218 76
imp 5213 5219
imp 5220 76
= 17 1
imp 5221 5222
imp 5209 5223
* 201 357
s 5225
= 147 5226
imp 5227 76
all 5228
imp 5229 76
* 5226 1
+ 5231 17
= 5232 350
imp 5233 76
all 5234
imp 5235 76
imp 5236 76
imp 5230 5237
imp 5238 76
= 7 5226
imp 5240 76
all 5241
imp 5242 76
+ 5231 5
= 5244 350
imp 5245 76
all 5246
imp 5247 76
imp 5248 76
imp 5243 5249
imp 5250 76
imp 5251 91
imp 5239 5252
all 5253
= 227 509
imp 5255 76
all 5256
imp 5257 76
imp 5258 76
imp 225 5259
imp 5260 76
= 239 509
imp 5262 76
all 5263
imp 5264 76
imp 5265 76
imp 238 5266
imp 5267 76
imp 5268 91
imp 5261 5269
all 5270
all 5271
spec 251 114 1864
spec 5272 253 5273
spec 5254 5 5274
spec 5224 1 5275
* 1 5196
+ 5277 5
= 357 5278
imp 5279 76
all 5280
imp 5281 76
imp 5282 76
imp 5213 5283
imp 5284 76
imp 5285 5221
* 146 357
s 5287
= 7 5288
imp 5289 76
all 5290
imp 5291 76
* 1 5288
+ 5293 5
= 350 5294
imp 5295 76
all 5296
imp 5297 76
imp 5298 76
imp 5292 5299
imp 5300 76
* 5288 1
+ 5302 5
= 5303 350
imp 5304 76
all 5305
imp 5306 76
imp 5307 76
imp 5292 5308
imp 5309 76
imp 5301 5310
all 5311
= 509 260
imp 5313 76
all 5314
imp 5315 76
imp 5316 76
imp 258 5317
imp 5318 76
= 269 509
imp 5320 76
all 5321
imp 5322 76
imp 5323 76
imp 258 5324
imp 5325 76
imp 5319 5326
all 5327
all 5328
spec 280 114 1864
spec 5329 99 5330
spec 5312 17 5331
spec 5286 5 5332
mp 296 5333 1864
mp 5194 5276 5334
spec 5286 1 5332
mp 308 5336 1864
mp 5186 5335 5337
intro 5338
intro 5339
gen 5340
gen 5341
gen 5342
gen 5343
gen 5344
mp 315 5177 5345
intro 5346
mp 258 1864 1864
intro 5348
intro 5349
mp 266 1864 5350
intro 5351
dne 5352
mp 258 1864 5353
mp 264 1864 1864
intro 5355
intro 5356
mp 266 1864 5357
intro 5358
dne 5359
spec 5189 1 1864
* 283 5
+ 5362 17
= 5363 1
= 1 200
refl 114
law 5366
subst 5365 114 260 1864 5367
= 5363 42
= 5178 288
spec 59 254 1864
spec 5370 1 5371
refl 269
law 5373
subst 5369 268 259 5372 5374
subst 5364 260 114 5368 5375
mp 270 5361 5376
intro 5377
mp 5191 1864 5378
intro 5379
gen 5380
mp 263 5360 5381
intro 5382
dne 5383
mp 273 5354 5384
intro 5385
intro 5386
gen 5387
gen 5388
gen 5389
gen 5390
mp 281 5347 5391
intro 5392
imp 211 76
all 5394
= 99 17
+ 206 17
= 207 5397
+ 1 114
+ 1 99
= 5399 5400
= 114 99
imp 5401 5402
+ 1 200
= 5404 13
= 200 5
imp 5405 5406
all 5407
spec 46 99 1864
spec 5408 17 5409
spec 5403 206 5410
* 201 17
+ 5412 114
= 5413 1
= 357 1
* 201 1
+ 5416 99
+ 5412 99
= 5417 5418
= 8 99
imp 5420 76
all 5421
imp 5422 76
imp 5423 5222
imp 108 5424
spec 189 5 1864
spec 5425 1 5426
= 333 201
imp 5428 76
all 5429
imp 5430 76
= 199 517
imp 5432 76
all 5433
imp 5434 76
* 201 5
+ 5436 99
= 5437 357
+ 5416 114
= 5439 357
imp 5440 174
imp 5438 5441
imp 5435 5442
= 444 372
imp 5444 76
all 5445
imp 5446 76
+ 518 114
= 5448 350
* 517 1
+ 5450 200
= 5451 350
imp 5452 174
imp 5449 5453
imp 5447 5454
all 5455
= 4840 1083
imp 5457 76
all 5458
imp 5459 76
+ 2187 200
= 5461 509
* 372 1
+ 5463 17
= 5464 509
imp 5465 174
imp 5462 5466
imp 5460 5467
all 5468
all 5469
= 199 2029
imp 5471 76
all 5472
imp 5473 76
+ 3685 99
= 5475 1071
* 1083 1
+ 5477 17
= 5478 1071
imp 5479 174
imp 5476 5480
imp 5474 5481
all 5482
all 5483
all 5484
= 207 398
= 210 398
imp 5487 174
imp 5486 5488
imp 205 5489
all 5490
all 5491
all 5492
all 5493
spec 219 200 1864
spec 5494 114 5495
spec 5485 17 5496
spec 5470 99 5497
spec 5456 1 5498
spec 5443 5 5499
mp 5431 5500 1864
mp 211 5501 1864
mp 208 5502 1864
mp 95 5427 5503
= 444 517
imp 5505 76
all 5506
imp 5507 76
= 5413 357
= 5417 357
imp 5510 5423
imp 5509 5511
imp 5508 5512
= 4840 372
imp 5514 76
all 5515
imp 5516 76
+ 518 200
= 5518 350
+ 5450 114
= 5520 350
imp 5521 174
imp 5519 5522
imp 5517 5523
all 5524
= 1310 1083
imp 5526 76
all 5527
imp 5528 76
+ 2187 357
= 5530 509
imp 5531 5466
imp 5529 5532
all 5533
all 5534
spec 5485 99 5496
spec 5535 17 5536
spec 5525 5 5537
spec 5513 1 5538
mp 205 5539 1864
mp 208 5540 1864
mp 211 5541 1864
mp 174 5504 5542
subst 3178 5 1 5543 3251
subst 3254 1 5 5544 3418
refl 5397
law 5546
subst 5419 5 1 5545 5547
= 1 5437
refl 210
law 5550
subst 5549 210 200 1864 5551
subst 5415 210 5397 5548 5552
subst 5414 200 5397 5553 1864
mp 5398 5411 5554
mp 5396 1864 5555
intro 5556
gen 5557
mp 5395 1864 5558
intro 5559
dne 5560
mp 37 1864 5561
intro 5562
gen 5563
mp 230 1864 5564
intro 5565
dne 5566
intro 5567
mp 243 1864 1864
intro 5569
intro 5570
mp 245 1864 5571
intro 5572
dne 5573
mp 243 5568 5574
intro 5575
mp 238 1864 1864
intro 5577
intro 5578
mp 245 1864 5579
intro 5580
dne 5581
mp 238 5576 5582
intro 5583
mp 246 5584 1864
intro 5585
mp 231 1864 1864
intro 5587
intro 5588
mp 233 1864 5589
intro 5590
dne 5591
mp 231 5586 5592
intro 5593
mp 225 1864 1864
intro 5595
intro 5596
mp 233 1864 5597
intro 5598
dne 5599
mp 225 5594 5600
intro 5601
mp 234 5602 1864
intro 5603
intro 5604
gen 5605
gen 5606
gen 5607
gen 5608
mp 252 5393 5609
intro 5610
s 5413
+ 5612 1
= 5613 5413
imp 5614 76
all 5615
imp 5616 76
spec 159 207 1864
+ 5437 1
= 5619 5413
imp 5620 76
all 5621
imp 5622 76
= 5613 5437
imp 5624 76
all 5625
imp 5626 76
+ 3899 200
s 5628
+ 5629 1
* 517 17
+ 5631 114
= 5630 5632
imp 5633 76
all 5634
imp 5635 76
+ 5632 1
= 5637 5
imp 5638 76
all 5639
imp 5640 76
= 5630 5
imp 5642 76
all 5643
imp 5644 76
imp 5641 5645
imp 5636 5646
* 372 114
+ 5648 357
s 5649
+ 5650 1
= 5651 17
imp 5652 76
all 5653
imp 5654 76
= 5651 5
imp 5656 76
all 5657
imp 5658 76
imp 95 5659
imp 5655 5660
all 5661
s 207
spec 112 5663 1864
spec 5662 210 5664
spec 5647 207 5665
+ 5412 201
+ 5667 1
= 5668 5437
imp 5669 76
all 5670
imp 5671 76
= 5613 5667
imp 5673 76
all 5674
imp 5675 76
+ 3899 517
= 5630 5677
imp 5678 76
all 5679
imp 5680 76
+ 5677 1
= 5682 5
imp 5683 76
all 5684
imp 5685 76
imp 5686 5645
imp 5681 5687
+ 206 198
spec 5662 5689 5664
spec 5688 210 5690
+ 5412 198
+ 5692 1
= 5693 5667
imp 5694 76
all 5695
imp 5696 76
= 5613 5692
imp 5698 76
all 5699
imp 5700 76
+ 3899 201
= 5630 5702
imp 5703 76
all 5704
imp 5705 76
+ 5702 1
= 5707 5
imp 5708 76
all 5709
imp 5710 76
imp 5711 5645
imp 5706 5712
+ 206 221
spec 5662 5714 5664
spec 5713 5689 5715
= 5663 5714
= 5612 1
imp 5718 5645
spec 97 5663 1864
spec 5719 5714 5720
= 1 5692
addS 206 99
law 5723
refl 5714
law 5725
subst 5722 5714 5663 5724 5726
mp 5717 5721 5727
mp 5701 5716 5728
+ 5412 1
= 5730 5412
imp 5731 76
all 5732
imp 5733 76
+ 3899 1
= 5735 3899
imp 5736 76
all 5737
imp 5738 76
+ 3899 5
= 5707 5740
imp 5741 76
all 5742
imp 5743 76
imp 3223 5744
imp 5739 5745
+ 5648 1
= 5747 5648
imp 5748 76
all 5749
imp 5750 76
+ 5648 17
+ 5752 1
+ 5648 5
= 5753 5754
imp 5755 76
all 5756
imp 5757 76
imp 95 5758
imp 5751 5759
all 5760
* 1083 200
+ 5762 1
= 5763 99
imp 5764 76
all 5765
imp 5766 76
+ 5762 17
+ 5768 1
= 5769 122
imp 5770 76
all 5771
imp 5772 76
imp 95 5773
imp 5767 5774
all 5775
all 5776
spec 131 206 1864
spec 5777 206 5778
spec 5761 221 5779
spec 5746 198 5780
spec 79 206 1864
mp 5734 5781 5782
mp 205 5783 1864
mp 5697 5729 5784
mp 5676 5691 5785
+ 5436 1
= 5787 5437
imp 5788 76
all 5789
imp 5790 76
= 5668 5436
imp 5792 76
all 5793
imp 5794 76
= 5682 5631
imp 5796 76
all 5797
imp 5798 76
+ 5631 1
= 5800 5
imp 5801 76
all 5802
imp 5803 76
imp 5804 5686
imp 5799 5805
+ 5648 372
+ 5807 1
= 5808 17
imp 5809 76
all 5810
imp 5811 76
= 5808 5
imp 5813 76
all 5814
imp 5815 76
imp 95 5816
imp 5812 5817
all 5818
spec 112 5689 1864
spec 5819 209 5820
spec 5806 210 5821
* 201 146
+ 5823 1
= 5824 5436
imp 5825 76
all 5826
imp 5827 76
= 5668 5823
imp 5829 76
all 5830
imp 5831 76
* 517 221
= 5682 5833
imp 5834 76
all 5835
imp 5836 76
+ 5833 1
= 5838 5
imp 5839 76
all 5840
imp 5841 76
imp 5842 5686
imp 5837 5843
* 198 6
spec 5819 5845 5820
spec 5844 209 5846
= 5689 5845
= 5667 1
imp 5849 5686
spec 97 5689 1864
spec 5850 5845 5851
= 1 5823
mulS 198 5
law 5854
refl 5845
law 5856
subst 5853 5845 5689 5855 5857
mp 5848 5852 5858
mp 5832 5847 5859
= 444 201
imp 5861 76
all 5862
imp 5863 76
= 4840 517
imp 5865 76
all 5866
imp 5867 76
= 5838 518
imp 5869 76
all 5870
imp 5871 76
imp 4805 5872
imp 5868 5873
= 1310 372
imp 5875 76
all 5876
imp 5877 76
* 372 17
+ 5879 1
= 5880 2187
imp 5881 76
all 5882
imp 5883 76
imp 95 5884
imp 5878 5885
all 5886
+ 1083 1
= 5888 99
imp 5889 76
all 5890
imp 5891 76
* 1083 17
+ 5893 1
= 5894 135
imp 5895 76
all 5896
imp 5897 76
imp 95 5898
imp 5892 5899
all 5900
all 5901
spec 144 198 1864
spec 5902 198 5903
spec 5887 6 5904
spec 5874 1 5905
spec 79 198 1864
mp 5864 5906 5907
mp 182 5908 1864
mp 5828 5860 5909
mp 5795 5822 5910
= 210 210
spec 5789 17 1864
mp 5912 5913 5551
intro 5914
mp 5791 5911 5915
mp 5672 5786 5916
mp 5627 5666 5917
= 210 207
= 5437 1
imp 5920 5641
spec 97 210 1864
spec 5921 207 5922
= 1 5413
refl 207
law 5925
subst 5924 207 200 1864 5926
subst 5920 200 207 5927 1864
mp 5919 5923 5928
mp 5623 5918 5929
mp 5617 5618 5930
intro 5931
imp 174 76
spec 196 1 1864
spec 195 5 5934
mp 5933 5935 1864
mp 182 5932 5936
intro 5937
dne 5938
intro 5939
intro 5940
intro 5941
gen 5942
gen 5943
gen 5944
gen 5945
gen 5946
gen 5947
mp 220 5611 5948
intro 5949
imp 3254 76
spec 185 1 1864
spec 184 5 5952
imp 108 76
imp 5954 5423
spec 176 5 1864
spec 5955 1 5956
mp 170 5957 1864
mp 174 5953 5958
imp 5222 108
spec 97 5 1864
spec 5960 1 5961
subst 3254 1 5 1864 3418
mp 91 5962 5963
mp 95 1864 5964
intro 5965
mp 5951 5959 5966
intro 5967
gen 5968
gen 5969
mp 197 5950 5970
intro 5971
= 147 17
imp 5973 76
all 5974
imp 5975 76
spec 159 5 1864
= 199 17
imp 5978 76
all 5979
imp 5980 76
= 199 5
imp 5982 76
all 5983
imp 5984 76
imp 95 5985
imp 5981 5986
all 5987
spec 112 6 1864
spec 5988 1 5989
spec 4807 5 5990
imp 5222 76
imp 5992 4805
imp 108 5993
spec 185 5 1864
spec 5994 1 5995
mp 95 5996 1864
mp 178 5997 1864
mp 182 5991 5998
mp 174 5999 1864
mp 5976 5977 6000
intro 6001
dne 6002
intro 6003
intro 6004
gen 6005
gen 6006
mp 190 5972 6007
intro 6008
spec 168 1 1864
mp 162 6010 1864
= 199 99
imp 6012 76
all 6013
imp 6014 76
spec 6013 1 1864
+ 198 5
= 6017 1
= 1 99
= 1 120
refl 122
law 6021
subst 6020 122 17 1864 6022
refl 17
law 6024
subst 6019 17 122 6023 6025
= 6017 115
subst 3178 5 163 1864 3251
+ 316 5400
+ 99 163
+ 114 6
= 1 6031
= 6031 1
+ 99 317
+ 316 5
+ 114 6035
= 6036 1
+ 316 100
+ 114 5
+ 316 6039
= 6040 317
= 115 5399
spec 15 99 1864
spec 6042 1 6043
refl 6038
law 6045
subst 6041 100 5400 6044 6046
+ 114 317
+ 316 115
= 6048 6049
+ 200 8
+ 5 3215
= 6051 6052
all 6053
spec 34 99 1864
spec 6054 316 6055
spec 6050 1 6056
subst 6037 6038 6029 6047 6057
= 6031 115
= 6 1
+ 1 316
spec 15 1 1864
spec 14 316 6062
+ 5 316
= 1 6064
= 6064 1
+ 1 0
s 6067
+ 5 0
s 6069
= 6070 163
add0 1
law 6072
refl 6068
law 6074
subst 6071 6067 1 6073 6075
addS 1 0
law 6077
subst 6066 6068 163 6076 6078
refl 6061
law 6080
subst 6065 6061 163 6079 6081
subst 6060 6061 317 6063 6082
refl 6030
law 6084
subst 6059 163 317 6083 6085
subst 6033 6034 6029 6058 6086
subst 6032 6030 6029 6087 6085
+ 316 99
+ 6089 1
+ 316 114
+ 6091 5
= 6092 1
+ 6091 1
= 6094 6049
+ 6035 1
+ 316 8
= 6096 6097
all 6098
spec 23 316 1864
spec 6099 99 6100
spec 6095 1 6101
subst 6093 6038 6029 6047 6102
= 6017 13
= 198 1
+ 99 316
spec 6042 316 6043
+ 114 316
= 1 6108
= 6108 1
+ 99 0
s 6111
+ 114 0
s 6113
= 6114 163
add0 99
law 6116
refl 6112
law 6118
subst 6115 6111 99 6117 6119
addS 99 0
law 6121
subst 6110 6112 221 6120 6122
refl 6106
law 6124
subst 6109 6106 221 6123 6125
subst 6105 6106 6089 6107 6126
refl 333
law 6128
subst 6104 221 6089 6127 6129
subst 6018 6090 6029 6103 6130
subst 6018 6029 6030 6088 6131
subst 6027 163 5 6028 6132
subst 6018 122 17 6026 6133
mp 4798 6016 6134
intro 6135
mp 6015 1864 6136
intro 6137
gen 6138
mp 166 6011 6139
intro 6140
dne 6141
mp 4801 1864 6142
intro 6143
= 99 100
subst 3254 1 0 1864 3418
= 1 6111
+ 17 0
add0 17
law 6149
refl 6148
law 6151
subst 6147 6148 17 6150 6152
subst 6145 0 1 6146 6153
subst 3176 25 5 1864 6154
mp 37 1864 6155
intro 6156
dne 6157
mp 4801 1864 6158
intro 6159
mp 162 6144 6160
intro 6161
dne 6162
mp 4801 1864 6163
intro 6164
gen 6165
mp 94 1864 6166
intro 6167
dne 6168
intro 6169
intro 6170
gen 6171
gen 6172
mp 186 6009 6173
intro 6174
imp 182 76
= 8 146
imp 6177 76
all 6178
imp 6179 76
imp 6176 6180
all 6181
imp 176 6182
all 6183
imp 84 76
= 8 0
imp 6186 76
all 6187
imp 6188 76
imp 6185 6189
all 6190
ind 176
spec 84 1 1864
mp 84 1864 6193
intro 6194
dne 6195
intro 6196
gen 6197
mp 6191 6192 6198
= 25 221
imp 6200 76
all 6201
imp 6202 76
= 8 198
imp 6204 76
all 6205
imp 6206 76
spec 153 1 1864
spec 152 17 6208
= 115 5
imp 6210 76
all 6211
imp 6212 76
imp 6213 76
= 8 114
imp 6215 76
all 6216
imp 6217 76
imp 6214 6218
spec 6219 1 1864
= 199 6
imp 6221 76
all 6222
imp 6223 76
imp 6213 6224
spec 153 17 1864
spec 6225 1 6226
mp 108 6227 1864
subst 5985 163 5 6028 6228
mp 4801 1864 6229
intro 6230
mp 5954 6220 6231
mp 5423 6209 6232
subst 6207 163 5 6028 6233
mp 6203 1864 6234
intro 6235
gen 6236
mp 166 6011 6237
intro 6238
dne 6239
mp 6180 1864 6240
intro 6241
= 8 221
imp 6243 76
all 6244
imp 6245 76
spec 84 6 1864
subst 6246 0 1 6146 6247
mp 6180 1864 6248
intro 6249
mp 162 6242 6250
intro 6251
dne 6252
intro 6253
gen 6254
intro 6255
gen 6256
mp 6184 6199 6257
mp 177 6175 6258
intro 6259
= 163 0
imp 6261 76
= 6 163
imp 6263 76
all 6264
imp 6265 76
imp 6262 6266
imp 168 6267
all 6268
= 0 0
imp 6270 76
= 0 163
imp 6272 76
all 6273
imp 6274 76
imp 6271 6275
ind 168
refl 0
law 6278
mp 6270 1864 6279
intro 6280
dne 6281
intro 6282
mp 6276 6277 6283
= 163 163
spec 6264 1 1864
refl 163
law 6287
mp 6285 6286 6288
intro 6289
intro 6290
intro 6291
gen 6292
mp 6269 6284 6293
mp 169 6260 6294
intro 6295
nz 1
law 6297
+ 5 163
= 6299 6069
+ 1 6
= 6301 6067
= 6 0
imp 6302 6303
+ 1 146
= 6305 13
= 146 5
imp 6306 6307
all 6308
spec 46 163 1864
spec 6309 0 6310
spec 6304 5 6311
+ 17 6
= 6313 1
+ 146 5
= 6315 1
= 1 6148
add0 5
law 6318
refl 6069
law 6320
subst 6317 6069 5 6319 6321
subst 6316 5 6069 6322 1864
+ 316 13
= 1 6315
+ 316 17
+ 6326 5
= 6327 1
+ 316 18
= 6329 317
= 25 42
spec 15 5 1864
spec 6331 1 6332
refl 6097
law 6334
subst 6330 8 13 6333 6335
+ 6326 1
+ 316 25
= 6337 6338
spec 6099 5 6100
spec 6339 1 6340
subst 6328 6097 6324 6336 6341
= 6315 13
= 146 1
spec 6331 316 6332
+ 17 316
= 1 6346
= 6346 1
s 6148
= 6349 163
refl 6070
law 6351
subst 6350 6069 5 6319 6352
addS 5 0
law 6354
subst 6348 6070 6 6353 6355
refl 6064
law 6357
subst 6347 6064 6 6356 6358
subst 6344 6064 6035 6345 6359
refl 7
law 6361
subst 6343 6 6035 6360 6362
subst 6316 6096 6324 6342 6363
subst 6325 7 6324 6364 6362
+ 5 317
+ 17 6035
= 6367 1
+ 17 317
= 6369 6338
+ 99 8
+ 5 100
= 6371 6372
all 6373
spec 34 5 1864
spec 6374 316 6375
spec 6370 1 6376
subst 6368 6097 6324 6336 6377
= 6313 25
refl 6299
law 6380
subst 6379 163 317 6083 6381
subst 6314 6366 6324 6378 6382
subst 6314 6324 7 6365 6383
subst 6314 7 6069 6323 6384
mp 6300 6312 6385
mp 6261 6298 6386
mp 76 1864 6387
intro 6388
gen 6389
mp 157 1864 6390
intro 6391
dne 6392
intro 6393
gen 6394
mp 160 6296 6395
intro 6396
= 333 146
imp 6398 76
all 6399
imp 6400 76
spec 6399 1 1864
+ 221 5
= 6403 163
= 1 122
refl 25
law 6406
subst 6405 25 5 1864 6407
subst 3178 5 25 6408 3251
= 6403 1
+ 316 42
s 25
s 122
= 1 6413
= 6413 1
+ 42 316
+ 5 99
+ 6417 316
= 6418 1
+ 1 6326
= 6366 6097
spec 34 1 1864
spec 33 316 6422
spec 6421 17 6423
+ 1 6346
+ 5 6106
= 6426 8
= 100 5400
spec 15 17 1864
spec 6428 316 6429
refl 6425
law 6431
subst 6427 6346 6326 6430 6432
+ 6417 1
= 6434 6372
spec 23 1 1864
spec 22 17 6436
spec 6435 316 6437
subst 6419 6425 6420 6433 6438
subst 6419 6420 6411 6424 6439
s 42
= 1 6418
+ 42 0
s 6443
+ 6417 0
s 6445
= 6446 163
add0 42
law 6448
refl 6444
law 6450
subst 6447 6443 42 6449 6451
addS 42 0
law 6453
subst 6419 6444 6441 6452 6454
refl 6416
law 6456
subst 6442 6416 6441 6455 6457
= 6413 163
spec 6428 1 6429
refl 6412
law 6461
subst 6459 25 42 6460 6462
subst 6415 6441 6416 6458 6463
subst 6415 6416 6411 6440 6464
subst 6414 6412 6411 6465 6462
+ 6089 5
= 6467 1
+ 316 122
= 6469 317
refl 6338
law 6471
subst 6470 25 42 6460 6472
= 6090 6038
spec 6099 17 6100
spec 6474 1 6475
subst 6468 6338 6411 6473 6476
= 6403 13
= 221 1
= 1 6106
= 6106 1
= 6112 163
refl 6349
law 6483
subst 6482 6148 17 6150 6484
addS 17 0
law 6486
subst 6481 6349 146 6485 6487
refl 6346
law 6489
subst 6480 6346 146 6488 6490
subst 6479 6346 6326 6430 6491
refl 147
law 6493
subst 6478 146 6326 6492 6494
subst 6410 6337 6411 6477 6495
subst 6410 6411 6412 6466 6496
subst 6404 25 5 6409 6497
mp 148 6402 6498
intro 6499
mp 6401 1864 6500
intro 6501
gen 6502
mp 94 1864 6503
intro 6504
dne 6505
intro 6506
gen 6507
gen 6508
mp 154 6397 6509
intro 6510
* 200 99
+ 6512 1
= 6513 133
imp 6514 76
all 6515
imp 6516 76
* 357 114
+ 6518 1
= 6519 6512
imp 6520 76
all 6521
imp 6522 76
* 5 99
* 114 1
+ 6524 6525
+ 6512 6526
= 6527 133
spec 6521 6526 1864
* 17 114
+ 6530 57
+ 6518 6531
* 1 99
= 6532 6533
+ 200 5
+ 357 17
= 1 6536
refl 6535
law 6538
subst 6537 6535 114 1864 6539
subst 5365 114 6535 6540 5367
* 6536 5
+ 6530 6542
+ 6518 6543
* 6536 1
= 6544 6545
= 1 6039
refl 100
law 6548
subst 6547 100 17 1864 6549
subst 6019 17 100 6550 6025
= 6544 1
* 1 200
* 99 200
+ 6524 6554
+ 6553 6555
+ 57 6556
* 6535 100
* 6536 6039
= 1 6559
= 6559 1
+ 5 200
* 6562 5400
+ 17 357
+ 5 114
* 6564 6565
= 6566 1
+ 57 6524
+ 6553 6554
+ 6568 6569
* 5 17
+ 6571 6530
* 5 357
* 114 357
+ 6573 6574
+ 6572 6575
= 6576 1
+ 6524 6569
+ 57 6578
+ 6530 6575
+ 6571 6580
+ 6571 1
= 6581 6582
+ 6573 1
+ 6530 6584
+ 6530 1
+ 6573 6586
= 6585 6587
+ 6554 8
+ 6554 1
+ 5 6590
= 6589 6591
all 6592
spec 34 6524 1864
spec 6593 6553 6594
spec 6588 6554 6595
refl 6579
law 6597
subst 6583 6578 6556 6596 6598
+ 6572 1
+ 6571 6586
= 6600 6601
* 17 99
+ 6603 5
+ 6604 1
+ 6603 8
= 6605 6606
all 6607
spec 23 57 1864
spec 6608 6524 6609
spec 6602 6569 6610
subst 6577 6579 6557 6599 6611
* 5 5400
* 200 5400
+ 6613 6614
* 17 6565
* 357 6565
+ 6616 6617
= 6618 1
+ 6568 6614
+ 6572 6617
= 6621 6600
= 6617 1
* 200 1
+ 6624 6512
* 357 5
+ 6626 6518
= 6627 1
+ 6553 6512
+ 6573 6518
= 6630 6584
* 357 1
* 1 357
= 6632 6633
spec 59 200 1864
spec 6634 99 6635
refl 6629
law 6637
subst 6631 6512 6554 6636 6638
+ 1 6518
= 6627 6640
spec 6634 1 6635
refl 6625
law 6643
subst 6641 6624 6553 6642 6644
subst 6628 6629 6569 6639 6645
* 357 8
+ 6626 6632
= 6647 6648
* 350 8
* 350 5
* 350 1
+ 6651 6652
= 6650 6653
all 6654
spec 67 200 1864
spec 6655 1 6656
spec 6649 99 6657
subst 6623 6625 6569 6646 6658
refl 6620
law 6660
subst 6622 6614 6569 6659 6661
+ 1 6617
= 6618 6663
= 6616 1
+ 52 6524
+ 62 6530
+ 1 6530
= 6667 6668
* 1 17
= 63 6670
spec 59 5 1864
spec 6671 1 6672
refl 6666
law 6674
subst 6669 52 57 6673 6675
* 99 8
* 99 1
+ 135 6678
= 6677 6679
all 6680
spec 67 5 1864
spec 6681 1 6682
spec 65 99 6683
subst 6665 6666 6568 6676 6684
refl 6615
law 6686
subst 6664 6613 6568 6685 6687
subst 6619 6620 6570 6662 6688
* 6564 1
+ 63 6632
= 6690 6691
* 122 1
+ 6678 52
= 6693 6694
all 6695
spec 73 5 1864
spec 6696 200 6697
spec 6692 5400 6698
subst 6567 6615 6570 6689 6699
subst 6567 6570 6557 6612 6700
* 6562 100
* 6564 6039
= 6703 6690
refl 6702
law 6705
subst 6704 100 5400 6044 6706
* 1 6039
= 6559 6708
+ 1 357
= 1279 6710
spec 15 200 1864
spec 6711 5 6712
refl 6558
law 6714
subst 6709 6535 6562 6713 6715
subst 6561 6702 6563 6707 6716
subst 6561 6563 6557 6701 6717
subst 6560 6558 6557 6718 6715
+ 6553 6524
+ 57 6720
+ 6554 6721
+ 6573 6530
+ 6571 6723
+ 6574 6724
= 6725 1
+ 6554 6720
+ 57 6727
+ 6574 6723
+ 6571 6729
= 6730 6582
= 6729 1
+ 6554 6524
+ 6553 6733
+ 6574 6530
+ 6573 6735
= 6736 6584
+ 6574 1
+ 1 6574
= 6738 6739
spec 15 6554 1864
spec 6740 6524 6741
refl 6734
law 6743
subst 6737 6733 6555 6742 6744
+ 6574 6584
+ 6573 6738
= 6746 6747
* 200 350
+ 6749 8
+ 6749 1
+ 5 6751
= 6750 6752
all 6753
spec 34 6554 1864
spec 6754 6553 6755
spec 6748 6524 6756
subst 6732 6734 6556 6745 6757
refl 6728
law 6759
subst 6731 6727 6556 6758 6760
+ 6574 6582
+ 6571 6738
= 6762 6763
spec 6754 57 6755
spec 6764 6720 6765
subst 6726 6728 6557 6761 6766
* 6535 1
+ 6524 6768
+ 6554 6769
+ 6574 6543
= 6771 6738
= 6543 1
+ 57 6553
+ 6524 6774
+ 6571 6573
+ 6530 6776
= 6777 1
+ 6524 6553
+ 57 6779
+ 6530 6573
+ 6571 6781
= 6782 6582
= 6586 6668
spec 15 6524 1864
spec 6784 6553 6785
refl 6780
law 6787
subst 6783 6779 6720 6786 6788
+ 6530 6582
= 6790 6601
spec 6593 57 6594
spec 6791 6553 6792
subst 6778 6780 6721 6789 6793
= 6543 6586
= 6542 1
* 6562 1
* 6564 5
= 6798 1
+ 52 6624
+ 62 6626
= 6801 1
+ 57 6624
+ 6571 6626
= 6804 6582
refl 6803
law 6806
subst 6805 6624 6553 6642 6807
+ 1 6626
= 6801 6809
refl 6800
law 6811
subst 6810 52 57 6673 6812
subst 6802 6803 6774 6808 6813
spec 6692 1 6698
subst 6799 6800 6774 6814 6815
= 6542 57
refl 6768
law 6818
subst 6817 6535 6562 6713 6819
subst 6796 6797 6774 6816 6820
refl 6769
law 6822
subst 6795 6768 6774 6821 6823
subst 6773 6775 6721 6794 6824
refl 6770
law 6826
subst 6772 6769 6721 6825 6827
+ 1 6543
= 6544 6829
+ 6512 6769
refl 6831
law 6832
subst 6830 6512 6554 6636 6833
subst 6552 6770 6722 6828 6834
subst 6552 6722 6557 6767 6835
subst 6552 6557 6558 6719 6836
subst 6546 100 17 6551 6837
subst 6534 6535 114 6541 6838
mp 6528 6529 6839
intro 6840
mp 6523 1864 6841
intro 6842
gen 6843
mp 103 1864 6844
intro 6845
dne 6846
mp 6517 1864 6847
intro 6848
gen 6849
mp 118 1864 6850
intro 6851
dne 6852
intro 6853
intro 6854
gen 6855
gen 6856
gen 6857
gen 6858
mp 145 6511 6859
intro 6860
+ 1284 1
= 6862 120
imp 6863 76
all 6864
imp 6865 76
+ 357 114
+ 6867 1
= 6868 1284
imp 6869 76
all 6870
imp 6871 76
+ 1284 8
= 6873 120
spec 6870 8 1864
+ 6867 18
= 6876 5400
+ 6536 1
= 6876 6878
= 6876 1
+ 99 200
+ 5 6881
+ 1 6882
+ 6535 100
+ 6536 6039
= 1 6885
= 6885 1
+ 6562 5400
+ 6564 6565
= 6889 1
+ 1 6881
+ 5 6891
spec 6374 1 6375
spec 32 6881 6893
+ 200 5400
+ 5 6895
+ 357 6565
+ 17 6897
= 6898 25
= 6897 1
+ 1 1284
+ 5 6867
= 6902 8
spec 6711 99 6712
refl 6901
law 6905
subst 6903 1284 6881 6904 6906
+ 357 8
+ 5 1279
= 6908 6909
+ 350 8
+ 5 351
= 6911 6912
all 6913
spec 34 200 1864
spec 6914 1 6915
spec 6910 99 6916
subst 6900 6901 6891 6907 6917
refl 6896
law 6919
subst 6899 6895 6891 6918 6920
+ 6564 1
+ 17 1279
= 6922 6923
+ 122 1
= 6925 6371
all 6926
spec 23 5 1864
spec 6927 200 6928
spec 6924 5400 6929
subst 6890 6896 6892 6921 6930
subst 6890 6892 6883 6894 6931
+ 6562 100
+ 6564 6039
= 6934 6922
refl 6933
law 6936
subst 6935 100 5400 6044 6937
+ 1 6039
= 6885 6939
refl 6884
law 6941
subst 6940 6535 6562 6713 6942
subst 6887 6933 6888 6938 6943
subst 6887 6888 6883 6932 6944
subst 6886 6884 6883 6945 6942
+ 6881 13
+ 114 357
+ 5 17
+ 6948 6949
= 6950 1
+ 1 6562
+ 99 6952
+ 5 6564
+ 114 6954
= 6955 1
+ 99 6562
+ 1 6957
+ 114 6564
+ 5 6959
= 6960 8
+ 114 25
+ 17 115
= 6962 6963
spec 6054 5 6055
spec 6964 200 6965
refl 6958
law 6967
subst 6961 6957 6882 6966 6968
+ 114 8
+ 5 115
= 6970 6971
spec 6054 1 6055
spec 6972 6562 6973
subst 6956 6958 6883 6969 6974
+ 200 13
+ 99 6976
+ 357 6949
+ 114 6978
= 6979 115
= 6978 1
+ 1 6535
+ 5 6536
= 6983 8
refl 6982
law 6985
subst 6984 6535 6562 6713 6986
spec 6910 5 6916
subst 6981 6982 6952 6987 6988
refl 6977
law 6990
subst 6980 6976 6952 6989 6991
+ 6948 1
+ 114 1279
= 6993 6994
+ 6535 1
= 6996 6051
all 6997
spec 23 99 1864
spec 6998 200 6999
spec 6995 13 7000
subst 6951 6977 6953 6992 7001
subst 6951 6953 6883 6975 7002
+ 6881 8
+ 6948 18
= 7005 6993
refl 7004
law 7007
subst 7006 8 13 6333 7008
+ 1 18
= 6876 7010
refl 6873
law 7012
subst 7011 1284 6881 6904 7013
subst 6880 7004 6947 7009 7014
subst 6880 6947 6883 7003 7015
subst 6880 6883 6884 6946 7016
subst 6879 100 17 6551 7017
subst 6877 6535 114 6541 7018
mp 6874 6875 7019
intro 7020
mp 6872 1864 7021
intro 7022
gen 7023
mp 103 1864 7024
intro 7025
dne 7026
mp 6866 1864 7027
intro 7028
gen 7029
mp 118 1864 7030
intro 7031
dne 7032
intro 7033
intro 7034
gen 7035
gen 7036
gen 7037
gen 7038
mp 132 6861 7039
intro 7040
= 115 17
imp 7042 76
all 7043
imp 7044 76
= 3215 99
imp 7046 76
all 7047
imp 7048 76
= 6970 17
spec 7047 8 1864
+ 200 18
= 7052 1
= 7052 13
= 1 114
+ 200 17
= 1 7056
refl 6039
law 7058
subst 7057 6039 99 1864 7059
refl 99
law 7061
subst 7055 99 6039 7060 7062
+ 1 6565
+ 6039 1
+ 7056 5
= 1 7066
= 7066 1
+ 6565 1
+ 17 200
+ 7070 5
= 7071 1
+ 5 5399
spec 32 114 6893
+ 17 6535
= 7075 25
= 3215 5404
spec 15 114 1864
spec 7077 1 7078
refl 6971
law 7080
subst 7076 115 5399 7079 7081
+ 7070 1
+ 17 3215
= 7083 7084
spec 6927 114 6928
spec 7085 1 7086
subst 7072 6971 7073 7082 7087
subst 7072 7073 7064 7074 7088
= 7066 13
spec 7077 5 7078
refl 7065
law 7092
subst 7090 6039 6565 7091 7093
subst 7068 7069 7064 7089 7094
subst 7067 7065 7064 7095 7093
+ 114 13
+ 200 6949
= 7098 1
+ 5 7056
= 7100 8
refl 6939
law 7102
subst 7101 6039 6565 7091 7103
all 6910
spec 34 114 1864
spec 7105 1 7106
spec 6053 5 7107
subst 7099 6939 7064 7104 7108
= 7052 3215
refl 6970
law 7111
subst 7110 8 13 6333 7112
subst 7053 7097 7064 7109 7113
subst 7053 7064 7065 7096 7114
subst 7054 6039 99 7063 7115
subst 7053 100 17 6551 7116
mp 7050 7051 7117
intro 7118
mp 7049 1864 7119
intro 7120
gen 7121
mp 103 1864 7122
intro 7123
dne 7124
mp 7045 1864 7125
intro 7126
gen 7127
mp 103 1864 7128
intro 7129
dne 7130
intro 7131
intro 7132
gen 7133
gen 7134
gen 7135
mp 113 7041 7136
intro 7137
= 6069 1
spec 93 0 1864
= 6148 1
subst 7141 5 1 1864 6319
mp 7139 7140 7142
intro 7143
intro 7144
gen 7145
gen 7146
mp 98 7138 7147
intro 7148
= 6061 163
spec 87 316 1864
= 1 6
subst 7152 163 317 6083 6288
subst 6066 317 163 7153 6063
mp 7150 7151 7154
intro 7155
gen 7156
mp 90 7149 7157
intro 7158
spec 82 1 1864
spec 3 1 1864
mp 3 7160 7161
intro 7162
gen 7163
mp 85 7159 7164
intro 7165
= 6067 1
spec 77 0 1864
mp 7167 7168 6073
intro 7169
gen 7170
mp 80 7166 7171
intro 7172
+ 99 17
* 7174 5
= 7175 1
* 1 18
* 5 7174
= 7178 1
+ 6670 57
+ 6524 6571
= 7181 1
+ 63 57
+ 135 6571
+ 135 1
= 7184 7185
spec 59 1 1864
spec 58 5 7187
refl 7183
law 7189
subst 7186 57 52 7188 7190
+ 1 6571
= 7181 7192
spec 58 17 7187
refl 7180
law 7195
subst 7193 6670 63 7194 7196
subst 7182 7183 70 7191 7197
* 5 100
+ 6524 52
= 7199 7200
spec 67 1 1864
spec 66 17 7202
spec 7201 5 7203
subst 7179 7180 70 7198 7204
* 7174 1
* 1 7174
= 7206 7207
spec 59 18 1864
spec 7208 1 7209
subst 7176 7177 70 7205 7210
gen 7211
gen 7212
gen 7213
mp 74 7173 7214
intro 7215
* 17 6299
* 17 163
+ 62 7218
= 7217 7219
imp 65 7220
all 7221
* 5 6067
+ 52 1400
= 7223 7224
ind 65
* 17 6069
= 7227 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 7231 7232
* 17 0
= 1 7234
mul0 5
law 7236
refl 1400
law 7238
subst 7235 1400 0 7237 7239
refl 7230
law 7241
subst 7233 0 1400 7240 7242
= 1 7231
add0 52
law 7245
subst 7244 7230 52 7246 7242
subst 7229 7230 7224 7243 7247
= 7227 63
refl 7223
law 7250
subst 7249 6067 1 6073 7251
subst 7228 52 7224 7248 7252
mp 7225 7226 7253
* 99 6313
= 7255 1
* 17 9
* 99 631
= 7258 1
+ 61 17
* 99 18
+ 7261 99
= 7262 1
+ 64 17
* 99 17
+ 7265 135
+ 7266 99
= 7267 1
+ 63 17
+ 62 7269
+ 135 99
+ 7265 7271
+ 7265 1
= 7272 7273
* 99 6
= 1 7275
mulS 17 1
law 7277
refl 7218
law 7279
subst 7276 7218 7269 7278 7280
refl 7270
law 7282
subst 7274 7269 7218 7281 7283
+ 7266 1
+ 7265 7185
= 7285 7286
* 114 99
+ 7288 5
+ 7289 1
+ 7288 8
= 7290 7291
all 7292
spec 23 62 1864
spec 7293 63 7294
spec 7287 17 7295
subst 7268 7270 7219 7284 7296
= 7262 5400
refl 7260
law 7299
subst 7298 61 64 1864 7300
subst 7263 7264 7219 7297 7301
mulS 17 8
law 7303
subst 7259 7260 7219 7302 7304
= 7255 6678
addS 5 1
law 7307
refl 7217
law 7309
subst 7306 6299 9 7308 7310
subst 7256 7257 7219 7305 7311
intro 7312
gen 7313
mp 7222 7254 7314
gen 7315
gen 7316
mp 68 7216 7317
intro 7318
* 5 163
* 163 5
= 7320 7321
imp 58 7322
all 7323
* 1 0
= 7325 48
ind 58
= 1400 1
* 0 5
= 1 7329
spec 49 1 1864
refl 48
law 7332
subst 7330 48 0 7331 7333
mul0 1
law 7335
subst 7328 0 48 7334 7336
mp 7326 7327 7337
* 17 6
= 7339 1
+ 52 5
+ 62 17
= 7342 1
+ 57 5
* 6 17
= 1 7345
spec 55 1 1864
spec 54 5 7347
refl 7321
law 7349
subst 7346 7321 7344 7348 7350
= 7342 42
refl 7341
law 7353
subst 7352 52 57 1864 7354
subst 7343 7344 7321 7351 7355
mulS 5 1
law 7357
subst 7340 7341 7321 7356 7358
intro 7359
gen 7360
mp 7324 7338 7361
gen 7362
mp 60 7319 7363
intro 7364
* 6 163
+ 7320 163
= 7366 7367
imp 54 7368
all 7369
* 163 0
+ 7325 0
= 7371 7372
ind 54
* 6 0
= 7375 1
= 0 1
+ 1400 0
= 1 7378
add0 7325
law 7380
refl 7372
law 7382
subst 7379 7372 7325 7381 7383
= 1 1400
refl 7325
law 7386
subst 7385 7325 0 7336 7387
subst 7377 7325 7372 7384 7388
mul0 163
law 7390
subst 7376 0 7372 7389 7391
mp 7373 7374 7392
* 146 6
= 7394 1
+ 51 6
+ 421 146
= 7397 1
+ 53 6
+ 62 5
+ 7400 146
= 7401 1
+ 53 5
s 7403
+ 7400 17
s 7405
= 7406 1
+ 7341 1
s 7408
+ 7342 5
s 7410
= 7411 1
+ 7341 163
+ 7342 6
= 7414 6301
= 1 7339
refl 7320
law 7417
subst 7416 7320 7341 7358 7418
refl 7413
law 7420
subst 7415 7341 7320 7419 7421
= 1 7414
addS 7341 1
law 7424
subst 7423 7413 7409 7425 7421
subst 7412 7413 7367 7422 7426
= 7406 163
+ 7400 1
+ 7232 5
= 7429 7430
+ 7265 5
+ 7432 1
+ 7273 5
= 7433 7434
all 7435
spec 29 52 1864
spec 7436 1 7437
spec 7431 5 7438
refl 7404
law 7440
subst 7428 7403 7408 7439 7441
subst 7407 7409 7367 7427 7442
addS 53 5
law 7444
subst 7402 7404 7367 7443 7445
= 7397 6305
refl 7396
law 7448
subst 7447 51 53 1864 7449
subst 7398 7399 7367 7446 7450
mulS 6 1
law 7452
subst 7395 7396 7367 7451 7453
intro 7454
gen 7455
mp 7370 7393 7456
gen 7457
mp 56 7365 7458
intro 7459
* 0 163
= 7461 0
imp 49 7462
all 7463
* 0 0
= 7465 0
ind 49
mul0 0
law 7468
mp 7466 7467 7469
* 0 6
= 7471 1
+ 48 0
+ 7329 0
= 7474 1
add0 48
law 7476
subst 7475 48 0 1864 7477
mulS 0 1
law 7479
subst 7472 7473 0 7478 7480
intro 7481
gen 7482
mp 7464 7470 7483
mp 50 7460 7484
intro 7485
= 100 25
imp 7487 5396
= 115 8
= 114 5
imp 7489 7490
all 7491
spec 40 17 1864
spec 7492 5 7493
spec 7488 1 7494
= 122 1
= 6417 1
spec 14 5 6062
subst 7497 13 8 7498 1864
subst 7496 42 8 7499 6460
mp 36 7495 7500
intro 7501
gen 7502
gen 7503
gen 7504
mp 47 7486 7505
intro 7506
+ 17 163
= 7508 6299
imp 7509 37
imp 38 7510
all 7511
= 6069 6067
imp 7513 91
ind 38
subst 7141 6067 1 6073 1864
subst 5222 6069 1 7516 6322
intro 7517
mp 7514 7515 7518
= 6412 9
inj 25 8
law 7521
+ 99 6
= 7523 1
subst 7524 6299 9 7308 1864
= 1 7523
addS 17 1
law 7527
refl 7508
law 7529
subst 7526 7508 6412 7528 7530
subst 6415 7508 9 7525 7531
mp 7520 7522 7532
mp 36 1864 7533
intro 7534
intro 7535
gen 7536
mp 7512 7519 7537
gen 7538
gen 7539
mp 41 7507 7540
intro 7541
+ 99 18
= 7543 1
+ 7174 5
= 7545 1
+ 6949 1
+ 17 99
+ 7548 1
+ 17 100
= 7549 7550
spec 6927 17 6928
spec 7551 1 7552
= 7545 13
spec 6428 5 6429
refl 19
law 7556
subst 7554 18 6949 7555 7557
subst 7546 7547 31 7553 7558
= 1 7545
+ 7174 1
+ 99 25
= 7561 7562
= 7065 6970
all 7564
spec 23 17 1864
spec 7565 5 7566
spec 7563 1 7567
subst 7560 19 20 7568 7557
subst 7544 19 31 7559 7569
gen 7570
gen 7571
gen 7572
mp 35 7542 7573
intro 7574
+ 17 13
+ 122 17
= 1 7577
spec 7565 1 7566
spec 6926 5 7579
refl 26
law 7581
subst 7578 26 7576 7580 7582
= 7543 100
refl 20
law 7585
subst 7584 8 13 6333 7586
subst 7544 7576 26 7583 7587
subst 7546 20 26 7588 7568
gen 7589
gen 7590
gen 7591
mp 30 7575 7592
intro 7593
+ 18 163
+ 17 6299
= 7595 7596
imp 21 7597
all 7598
+ 8 0
+ 5 6067
= 7600 7601
ind 21
+ 18 0
= 7604 1
= 18 25
= 1 6069
refl 6067
law 7608
subst 7607 6067 1 6073 7609
refl 8
law 7611
subst 7606 1 6067 7610 7612
add0 8
law 7614
subst 7605 8 7601 7613 7615
mp 7602 7603 7616
+ 7174 6
= 7618 1
s 19
s 7545
= 7621 1
s 20
s 7543
= 7624 1
+ 17 9
+ 99 631
= 7627 100
= 1 6313
subst 7629 6299 9 7308 6381
refl 7626
law 7631
subst 7628 9 6299 7630 7632
= 1 7627
addS 17 8
law 7635
subst 7634 7626 7623 7636 7632
subst 7625 7626 7596 7633 7637
= 7621 163
refl 7620
law 7640
subst 7639 19 20 1864 7641
subst 7622 7623 7596 7638 7642
addS 18 1
law 7644
subst 7619 7620 7596 7643 7645
intro 7646
gen 7647
mp 7599 7617 7648
gen 7649
gen 7650
mp 24 7594 7651
intro 7652
+ 163 5
= 6299 7654
imp 14 7655
all 7656
= 6067 2
ind 14
+ 0 5
= 1 7660
refl 2
law 7662
subst 7661 2 1 7161 7663
subst 7139 1 2 7664 6073
mp 7658 7659 7665
= 631 1
s 13
+ 6 17
= 1 7669
spec 11 1 1864
spec 10 5 7671
refl 7654
law 7673
subst 7670 7654 7668 7672 7674
= 631 163
refl 9
law 7677
subst 7676 8 13 1864 7678
subst 7667 7668 7654 7675 7679
subst 6314 9 7654 7680 7308
intro 7681
gen 7682
mp 7657 7666 7683
gen 7684
mp 16 7653 7685
intro 7686
+ 6 163
s 6299
= 7688 7689
imp 10 7690
all 7691
+ 163 0
= 7693 6068
ind 10
+ 6 0
= 7696 1
subst 6263 1 6067 7610 6288
add0 163
law 7699
subst 7697 163 6068 7698 7700
mp 7694 7695 7701
+ 146 6
= 7703 1
s 7
s 6315
= 7706 1
s 9
s 631
= 7709 163
refl 7708
law 7711
subst 7710 9 6299 7630 7712
= 7706 163
refl 7705
law 7715
subst 7714 7 9 1864 7716
subst 7707 7708 7689 7713 7717
addS 6 1
law 7719
subst 7704 7705 7689 7718 7720
intro 7721
gen 7722
mp 7692 7702 7723
gen 7724
mp 12 7687 7725
intro 7726
+ 0 163
= 7728 163
imp 3 7729
all 7730
+ 0 0
= 7732 0
ind 3
mp 7733 7734 3421
+ 0 6
= 7736 1
s 2
s 7660
= 7739 163
refl 7738
law 7741
subst 7740 2 1 1864 7742
addS 0 1
law 7744
subst 7737 7738 163 7743 7745
intro 7746
gen 7747
mp 7731 7735 7748
mp 4 7727 7749"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((n3 + n5) = n2)) → ((((∀ n9 : Nat, (((n2 + n9) = n3) → False)) → False) → (n5 = 0)) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * 0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = ((n6 * n7) * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∀ n4 : Nat, (((n3 + n4) = n2) → False)) → False) → (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, (((n7 + n14) = n2) → False)) → False) → ((n7 + n10) = n2)) → ((((∀ n14 : Nat, (((n2 + n14) = n7) → False)) → False) → (n10 = 0)) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n11)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n7) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n7 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n7 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n7) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n7) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n7) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * 0)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = ((n11 * n12) * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((∃ n9 : Nat, ((n3 + n9) = n2)) → ((n3 + n5) = n2)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n3)) → (n5 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * 0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * 0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (n4 = ((n6 * n7) * n8)))))))))) → (n4 = 0)))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∃ n4 : Nat, ((n3 + n4) = n2)) → (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n3) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n3) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, ((n7 + n14) = n2)) → ((n7 + n10) = n2)) ∧ ((∃ n14 : Nat, ((n2 + n14) = n7)) → (n10 = 0))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n7) * n1))) + n11)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n7)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n7 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n7 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n7)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n7) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n7) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * 0)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * 0))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (n9 = ((n11 * n12) * n13)))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n4 = 0))))))))) :=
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
