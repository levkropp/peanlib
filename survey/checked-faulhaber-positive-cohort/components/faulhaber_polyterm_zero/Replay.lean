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
all 326"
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
s 0
+ 191 1
= 192 6
imp 193 76
all 194
imp 195 76
all 196
s 99
= 7 198
imp 199 76
all 200
imp 201 76
* 198 1
+ 203 5
= 204 17
imp 205 76
all 206
imp 207 76
imp 208 76
imp 202 209
imp 210 76
imp 211 76
all 212
imp 213 76
all 214
all 215
* 146 99
s 217
= 7 218
imp 219 76
all 220
imp 221 76
* 218 1
+ 223 5
= 224 114
imp 225 76
all 226
imp 227 76
imp 228 76
imp 222 229
imp 230 76
* 1 218
+ 232 5
= 114 233
imp 234 76
all 235
imp 236 76
imp 237 76
imp 222 238
imp 239 76
imp 231 240
all 241
all 242
all 243
all 244
imp 240 76
all 246
imp 247 76
all 248
all 249
all 250
= 7 17
imp 252 76
all 253
imp 254 76
imp 170 255
all 256
all 257
s 114
+ 259 1
v n5
s 261
= 260 262
imp 263 76
all 264
imp 265 76
* 259 5
+ 267 99
= 268 261
* 259 1
+ 270 17
= 271 261
imp 272 174
imp 269 273
imp 266 274
all 275
all 276
all 277
all 278
all 279
all 280
= 147 198
imp 282 76
all 283
imp 284 76
+ 203 17
= 286 114
imp 287 76
all 288
imp 289 76
imp 290 76
imp 285 291
imp 292 76
= 204 114
imp 294 76
all 295
imp 296 76
imp 297 76
imp 202 298
imp 299 76
imp 300 91
imp 293 301
all 302
all 303
all 304
all 305
imp 240 231
all 307
all 308
all 309
all 310
* 198 114
s 312
= 147 313
imp 314 76
all 315
imp 316 76
* 1 313
+ 318 17
= 261 319
imp 320 76
all 321
imp 322 76
imp 323 76
imp 317 324
imp 325 76
= 7 313
imp 327 76
all 328
imp 329 76
+ 318 5
= 261 331
imp 332 76
all 333
imp 334 76
imp 335 76
imp 330 336
imp 337 76
imp 338 91
imp 326 339
all 340
all 341
all 342
all 343
all 344
s 191
+ 346 1
* 191 5
s 348
= 347 349
imp 350 76
all 351
imp 352 76
* 1 349
+ 354 191
= 17 355
imp 356 76
all 357
imp 358 76
imp 359 76
imp 353 360
imp 361 76
v n6
s 363
= 147 364
imp 365 76
all 366
imp 367 76
v n7
* 5 369
s 370
+ 371 1
s 146
* 373 99
s 374
= 372 375
imp 376 76
all 377
imp 378 76
* 1 375
+ 380 370
= 114 381
imp 382 76
all 383
imp 384 76
imp 385 76
imp 379 386
imp 387 76
imp 240 388
imp 368 389
all 390
all 391
+ 198 1
s 259
* 394 5
s 395
= 393 396
imp 397 76
all 398
imp 399 76
* 1 396
+ 401 99
= 17 402
imp 403 76
all 404
imp 405 76
imp 406 76
imp 400 407
imp 408 76
imp 409 76
imp 392 410
imp 411 76
imp 412 76
imp 362 413
imp 414 76
imp 415 76
all 416
imp 417 76
imp 418 76
all 419
imp 420 76
= 147 369
imp 422 76
all 423
imp 424 76
v n8
* 5 426
s 427
+ 428 1
= 429 375
imp 430 76
all 431
imp 432 76
+ 380 427
= 114 434
imp 435 76
all 436
imp 437 76
imp 438 76
imp 433 439
imp 440 76
imp 240 441
imp 425 442
all 443
all 444
* 262 5
s 446
= 393 447
imp 448 76
all 449
imp 450 76
* 1 447
+ 452 99
= 17 453
imp 454 76
all 455
imp 456 76
imp 457 76
imp 451 458
imp 459 76
imp 460 76
imp 445 461
imp 462 76
imp 463 76
imp 362 464
imp 465 76
imp 466 76
all 467
imp 468 76
imp 469 76
all 470
imp 471 76
* 1 99
= 5 473
imp 474 76
imp 472 475
imp 476 76
imp 477 76
all 478
imp 479 76
imp 421 480
all 481
all 482
all 483
* 5 0
s 485
+ 486 1
= 487 375
imp 488 76
all 489
imp 490 76
+ 380 485
= 114 492
imp 493 76
all 494
imp 495 76
imp 496 76
imp 491 497
imp 498 76
imp 240 499
imp 368 500
all 501
all 502
imp 503 410
imp 504 76
imp 505 76
imp 362 506
imp 507 76
imp 508 76
all 509
imp 510 76
imp 511 76
all 512
imp 513 76
imp 514 161
all 515
all 516
+ 363 1
= 518 369
imp 519 76
all 520
imp 521 76
+ 261 99
= 523 363
imp 522 524
+ 369 1
= 526 363
imp 527 76
all 528
imp 529 76
= 99 0
imp 530 531
imp 532 76
imp 525 533
imp 534 76
* 364 426
s 536
= 393 537
imp 538 76
all 539
imp 540 76
v n9
* 1 537
+ 543 99
= 542 544
imp 545 76
all 546
imp 547 76
imp 548 76
imp 541 549
imp 550 76
s 369
+ 552 1
= 553 363
imp 554 76
all 555
imp 556 76
= 5 0
imp 557 558
+ 542 99
v n10
= 560 561
v n15
= 147 563
imp 564 76
all 565
imp 566 76
* 146 5
s 568
+ 569 1
= 570 375
imp 571 76
all 572
imp 573 76
+ 380 568
= 114 575
imp 576 76
all 577
imp 578 76
imp 579 76
imp 574 580
imp 581 76
imp 240 582
imp 567 583
all 584
all 585
+ 262 1
v n13
s 588
* 589 5
s 590
= 587 591
imp 592 76
all 593
imp 594 76
* 1 591
+ 596 261
= 17 597
imp 598 76
all 599
imp 600 76
imp 601 76
imp 595 602
imp 603 76
imp 604 76
imp 586 605
imp 606 76
imp 607 76
imp 362 608
imp 609 76
imp 610 76
all 611
imp 612 76
imp 613 76
all 614
imp 615 76
v n14
= 147 617
imp 618 76
all 619
imp 620 76
imp 621 583
all 622
all 623
v n12
s 625
* 626 5
s 627
= 260 628
imp 629 76
all 630
imp 631 76
* 1 628
+ 633 114
= 17 634
imp 635 76
all 636
imp 637 76
imp 638 76
imp 632 639
imp 640 76
imp 641 76
imp 624 642
imp 643 76
imp 644 76
imp 362 645
imp 646 76
imp 647 76
all 648
imp 649 76
imp 650 76
all 651
imp 652 76
= 147 426
imp 654 76
all 655
imp 656 76
imp 657 583
all 658
all 659
* 364 5
s 661
= 393 662
imp 663 76
all 664
imp 665 76
* 1 662
+ 667 99
= 17 668
imp 669 76
all 670
imp 671 76
imp 672 76
imp 666 673
imp 674 76
imp 675 76
imp 660 676
imp 677 76
imp 678 76
imp 362 679
imp 680 76
imp 681 76
all 682
imp 683 76
imp 684 76
all 685
imp 686 76
* 52 261
= 688 17
imp 689 76
imp 687 690
imp 691 76
imp 692 76
imp 653 693
imp 694 76
imp 695 76
imp 616 696
imp 697 76
imp 698 76
imp 562 699
imp 700 76
imp 701 76
all 702
imp 703 76
imp 704 76
all 705
imp 706 76
imp 707 76
all 708
imp 709 76
imp 710 76
all 711
imp 712 76
imp 522 713
imp 714 76
imp 559 715
imp 716 76
imp 657 500
all 718
all 719
imp 720 676
imp 721 76
imp 722 76
imp 362 723
imp 724 76
imp 725 76
all 726
imp 727 76
imp 728 76
all 729
imp 730 76
* 62 1
= 114 732
imp 733 76
imp 731 734
imp 735 76
imp 736 76
imp 717 737
imp 738 76
imp 739 76
imp 551 740
imp 741 76
imp 742 76
imp 535 743
imp 744 76
imp 745 76
all 746
imp 747 76
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
imp 754 76
all 755
hyp
= 17 0
= 114 0
= 261 1
* 99 17
* 761 1
= 762 0
= 1 5
+ 364 1
= 765 369
imp 766 76
all 767
= 114 163
= 147 262
imp 770 76
all 771
imp 772 76
imp 773 500
all 774
all 775
s 198
* 777 5
s 778
= 260 779
imp 780 76
all 781
imp 782 76
* 1 779
+ 784 114
= 17 785
imp 786 76
all 787
imp 788 76
imp 789 76
imp 783 790
imp 791 76
imp 792 76
imp 776 793
imp 794 76
imp 795 76
imp 362 796
imp 797 76
imp 798 76
all 799
imp 800 76
imp 801 76
all 802
imp 803 76
spec 516 1 757
spec 515 5 805
= 147 261
imp 807 76
all 808
imp 809 76
imp 810 500
all 811
all 812
* 198 5
s 814
= 587 815
imp 816 76
all 817
imp 818 76
* 1 815
+ 820 261
= 17 821
imp 822 76
all 823
imp 824 76
imp 825 76
imp 819 826
imp 827 76
imp 828 76
imp 813 829
imp 830 76
imp 831 76
imp 362 832
imp 833 76
imp 834 76
all 835
imp 836 76
imp 837 76
all 838
imp 839 76
subst 840 114 163 757 757
mp 804 806 841
intro 842
+ 363 114
+ 363 163
= 844 845
+ 1 261
+ 1 6
= 847 848
= 261 6
imp 849 850
+ 1 363
= 852 13
= 363 5
imp 853 854
all 855
spec 46 114 757
spec 856 163 857
spec 851 363 858
+ 369 261
= 860 1
= 426 1
+ 552 5
= 863 1
+ 191 852
+ 369 6
= 1 866
= 866 1
+ 363 192
+ 191 5
+ 369 870
= 871 1
+ 191 518
+ 369 5
+ 191 874
= 875 192
+ 1 369
= 526 877
spec 15 363 757
spec 878 1 879
refl 873
law 881
subst 876 518 852 880 882
+ 369 192
+ 191 526
= 884 885
+ 426 8
+ 426 1
+ 5 888
= 887 889
all 890
spec 34 363 757
spec 891 191 892
spec 886 1 893
subst 872 873 865 883 894
= 866 526
= 6 1
+ 1 191
spec 15 1 757
spec 14 191 899
+ 5 191
= 1 901
= 901 1
+ 1 0
s 904
+ 5 0
s 906
= 907 163
add0 1
law 909
refl 905
law 911
subst 908 904 1 910 912
addS 1 0
law 914
subst 903 905 163 913 915
refl 898
law 917
subst 902 898 163 916 918
subst 897 898 192 900 919
refl 845
law 921
subst 896 163 192 920 922
subst 868 869 865 895 923
subst 867 845 865 924 922
+ 191 363
+ 926 1
+ 191 369
+ 928 5
= 929 1
+ 928 1
= 931 885
+ 870 1
+ 191 8
= 933 934
all 935
spec 23 191 757
spec 936 363 937
spec 932 1 938
subst 930 873 865 883 939
= 863 13
= 552 1
+ 363 191
spec 878 191 879
+ 369 191
= 1 945
= 945 1
+ 363 0
s 948
+ 369 0
s 950
= 951 163
add0 363
law 953
refl 949
law 955
subst 952 948 363 954 956
addS 363 0
law 958
subst 947 949 364 957 959
refl 943
law 961
subst 946 943 364 960 962
subst 942 943 926 944 963
refl 765
law 965
subst 941 364 926 964 966
subst 864 927 865 940 967
subst 864 865 845 925 968
= 1 863
subst 970 765 369 757 966
subst 862 765 845 969 971
subst 861 369 845 972 757
mp 846 859 973
mp 769 843 974
mp 558 757 975
intro 976
gen 977
mp 768 757 978
intro 979
dne 980
intro 981
mp 525 757 757
intro 983
intro 984
mp 534 757 985
intro 986
dne 987
imp 768 76
= 518 364
imp 990 76
all 991
imp 992 76
= 526 552
imp 994 76
all 995
imp 996 76
= 553 5
imp 998 76
all 999
imp 1000 76
= 526 5
imp 1002 76
all 1003
imp 1004 76
imp 1001 1005
imp 997 1006
= 888 17
imp 1008 76
all 1009
imp 1010 76
= 888 5
imp 1012 76
all 1013
imp 1014 76
imp 95 1015
imp 1011 1016
all 1017
spec 112 261 757
spec 1018 262 1019
spec 1007 363 1020
spec 89 261 757
mp 993 1021 1022
mp 989 1023 757
mp 522 988 1024
mp 524 982 1025
refl 1
law 1027
subst 764 1 0 1026 1028
* 761 0
= 1030 1
* 5 17
* 1032 0
mul0 1032
law 1034
* 1 0
= 1030 1036
* 99 1
= 1038 473
spec 59 17 757
spec 1039 5 1040
* 62 0
refl 1042
law 1043
subst 1037 62 1032 1041 1044
subst 1031 1033 0 1035 1045
subst 763 0 1 1029 1046
subst 760 732 0 1047 757
intro 1048
mp 733 757 757
intro 1050
intro 1051
mp 735 757 1052
intro 1053
dne 1054
mp 733 1049 1055
intro 1056
mp 731 757 757
intro 1058
intro 1059
mp 735 757 1060
intro 1061
dne 1062
mp 731 1057 1063
intro 1064
mp 736 757 757
intro 1066
intro 1067
mp 738 757 1068
intro 1069
dne 1070
mp 736 1065 1071
intro 1072
mp 717 757 757
intro 1074
intro 1075
mp 738 757 1076
intro 1077
dne 1078
mp 717 1073 1079
intro 1080
mp 739 757 757
intro 1082
intro 1083
mp 741 757 1084
intro 1085
dne 1086
mp 739 1081 1087
intro 1088
mp 551 757 757
intro 1090
intro 1091
mp 741 757 1092
intro 1093
dne 1094
mp 551 1089 1095
intro 1096
mp 742 757 757
intro 1098
intro 1099
mp 744 757 1100
intro 1101
dne 1102
mp 742 1097 1103
intro 1104
mp 535 757 757
intro 1106
intro 1107
mp 744 757 1108
intro 1109
dne 1110
mp 535 1105 1111
intro 1112
mp 745 1113 757
mp 759 757 1114
intro 1115
gen 1116
mp 747 757 1117
intro 1118
dne 1119
mp 531 757 1120
intro 1121
gen 1122
mp 750 757 1123
intro 1124
dne 1125
mp 758 757 1126
intro 1127
gen 1128
mp 753 757 1129
intro 1130
dne 1131
mp 558 757 1132
intro 1133
gen 1134
mp 756 757 1135
intro 1136
dne 1137
intro 1138
intro 1139
gen 1140
gen 1141
gen 1142
gen 1143
gen 1144
intro 1145
imp 425 500
all 1147
all 1148
imp 1149 461
imp 1150 76
imp 1151 76
imp 362 1152
imp 1153 76
imp 1154 76
all 1155
imp 1156 76
imp 1157 76
all 1158
imp 1159 76
= 5 1036
imp 1161 76
imp 1160 1162
imp 1163 76
imp 1164 76
all 1165
= 147 552
imp 1167 76
all 1168
imp 1169 76
imp 1170 500
all 1171
all 1172
s 262
* 1174 5
s 1175
= 393 1176
imp 1177 76
all 1178
imp 1179 76
* 1 1176
+ 1181 99
= 17 1182
imp 1183 76
all 1184
imp 1185 76
imp 1186 76
imp 1180 1187
imp 1188 76
imp 1189 76
imp 1173 1190
imp 1191 76
imp 1192 76
imp 362 1193
imp 1194 76
imp 1195 76
all 1196
imp 1197 76
imp 1198 76
all 1199
imp 1200 76
imp 731 1162
imp 1202 76
imp 1203 76
all 1204
imp 1205 76
imp 1201 1206
imp 1166 76
imp 514 1208
all 1209
spec 483 0 757
spec 1210 5 1211
spec 1207 1 1212
mp 514 1213 757
= 17 1
mul0 1
law 1216
subst 1215 1036 0 1217 757
intro 1218
mp 1161 757 757
intro 1220
intro 1221
mp 1163 757 1222
intro 1223
dne 1224
mp 1161 1219 1225
intro 1226
mp 1160 757 757
intro 1228
intro 1229
mp 1163 757 1230
intro 1231
dne 1232
mp 1160 1227 1233
intro 1234
mp 1164 1235 757
mp 558 757 1236
intro 1237
gen 1238
mp 1166 1214 1239
intro 1240
dne 1241
intro 1242
gen 1243
gen 1244
mp 517 1146 1245
intro 1246
* 5 542
s 1248
+ 1249 1
= 1250 375
imp 1251 76
all 1252
imp 1253 76
+ 380 1248
= 114 1255
imp 1256 76
all 1257
imp 1258 76
imp 1259 76
imp 1254 1260
imp 1261 76
imp 240 1262
imp 657 1263
all 1264
all 1265
imp 1266 676
imp 1267 76
imp 1268 76
imp 362 1269
imp 1270 76
imp 1271 76
all 1272
imp 1273 76
imp 1274 76
all 1275
imp 1276 76
* 1 114
= 17 1278
imp 1279 76
imp 1277 1280
imp 1281 76
imp 1282 76
all 1283
imp 1284 76
= 147 542
imp 1286 76
all 1287
imp 1288 76
* 5 561
s 1290
+ 1291 1
= 1292 375
imp 1293 76
all 1294
imp 1295 76
+ 380 1290
= 114 1297
imp 1298 76
all 1299
imp 1300 76
imp 1301 76
imp 1296 1302
imp 1303 76
imp 240 1304
imp 1289 1305
all 1306
all 1307
* 552 5
s 1309
= 393 1310
imp 1311 76
all 1312
imp 1313 76
* 1 1310
+ 1315 99
= 17 1316
imp 1317 76
all 1318
imp 1319 76
imp 1320 76
imp 1314 1321
imp 1322 76
imp 1323 76
imp 1308 1324
imp 1325 76
imp 1326 76
imp 362 1327
imp 1328 76
imp 1329 76
all 1330
imp 1331 76
imp 1332 76
all 1333
imp 1334 76
* 1 261
= 99 1336
imp 1337 76
imp 1335 1338
imp 1339 76
imp 1340 76
all 1341
imp 1342 76
* 262 17
s 1344
= 7 1345
imp 1346 76
all 1347
imp 1348 76
* 1 1345
+ 1350 5
= 99 1351
imp 1352 76
all 1353
imp 1354 76
imp 1355 76
imp 1349 1356
imp 1357 76
imp 1358 76
all 1359
= 261 233
imp 1361 76
all 1362
imp 1363 76
imp 1364 76
imp 222 1365
imp 1366 76
imp 1367 76
all 1368
imp 1369 76
all 1370
spec 250 5 757
spec 1371 1 1372
spec 248 99 1373
= 147 561
imp 1375 76
all 1376
imp 1377 76
v n11
* 5 1379
s 1380
+ 1381 1
= 1382 375
imp 1383 76
all 1384
imp 1385 76
+ 380 1380
= 114 1387
imp 1388 76
all 1389
imp 1390 76
imp 1391 76
imp 1386 1392
imp 1393 76
imp 240 1394
imp 1378 1395
all 1396
all 1397
s 426
* 1399 5
s 1400
= 393 1401
imp 1402 76
all 1403
imp 1404 76
* 1 1401
+ 1406 99
= 17 1407
imp 1408 76
all 1409
imp 1410 76
imp 1411 76
imp 1405 1412
imp 1413 76
imp 1414 76
imp 1398 1415
imp 1416 76
imp 1417 76
imp 362 1418
imp 1419 76
imp 1420 76
all 1421
imp 1422 76
imp 1423 76
all 1424
imp 1425 76
* 1 363
= 114 1427
imp 1428 76
imp 1426 1429
imp 1430 76
imp 1431 76
all 1432
imp 1433 76
spec 1432 1 757
= 114 355
imp 1436 76
all 1437
imp 1438 76
imp 1439 76
imp 353 1440
imp 1441 76
= 363 233
imp 1443 76
all 1444
imp 1445 76
imp 1446 76
imp 222 1447
imp 1448 76
= 363 1255
imp 1450 76
all 1451
imp 1452 76
imp 1453 76
imp 1254 1454
imp 1455 76
imp 1449 1456
imp 657 1457
all 1458
all 1459
= 147 662
imp 1461 76
all 1462
imp 1463 76
+ 667 17
= 114 1465
imp 1466 76
all 1467
imp 1468 76
imp 1469 76
imp 1464 1470
imp 1471 76
imp 1472 76
imp 1460 1473
imp 1474 76
imp 1475 76
imp 1442 1476
imp 1477 76
imp 1478 76
all 1479
imp 1480 76
spec 1333 17 757
* 191 17
s 1483
= 347 1484
imp 1485 76
all 1486
imp 1487 76
* 1 1484
+ 1489 191
= 99 1490
imp 1491 76
all 1492
imp 1493 76
imp 1494 76
imp 1488 1495
imp 1496 76
* 146 114
s 1498
= 7 1499
imp 1500 76
all 1501
imp 1502 76
* 1 1499
+ 1504 5
= 261 1505
imp 1506 76
all 1507
imp 1508 76
imp 1509 76
imp 1503 1510
imp 1511 76
* 373 114
s 1513
= 429 1514
imp 1515 76
all 1516
imp 1517 76
* 1 1514
+ 1519 427
= 261 1520
imp 1521 76
all 1522
imp 1523 76
imp 1524 76
imp 1518 1525
imp 1526 76
imp 1512 1527
imp 425 1528
all 1529
all 1530
imp 1531 1359
imp 1532 76
imp 1533 76
imp 1497 1534
imp 1535 76
spec 1479 5 757
mp 1497 757 757
= 393 1399
imp 1539 76
all 1540
imp 1541 76
* 198 261
s 1543
= 7 1544
imp 1545 76
all 1546
imp 1547 76
* 1 1544
+ 1549 5
= 363 1550
imp 1551 76
all 1552
imp 1553 76
imp 1554 76
imp 1548 1555
imp 1556 76
* 777 261
s 1558
= 1250 1559
imp 1560 76
all 1561
imp 1562 76
* 1 1559
+ 1564 1248
= 363 1565
imp 1566 76
all 1567
imp 1568 76
imp 1569 76
imp 1563 1570
imp 1571 76
imp 1557 1572
imp 1542 1573
s 542
= 147 1575
imp 1576 76
all 1577
imp 1578 76
* 146 363
s 1580
= 7 1581
imp 1582 76
all 1583
imp 1584 76
* 1 1581
+ 1586 5
= 369 1587
imp 1588 76
all 1589
imp 1590 76
imp 1591 76
imp 1585 1592
imp 1593 76
* 373 363
s 1595
= 1292 1596
imp 1597 76
all 1598
imp 1599 76
* 1 1596
+ 1601 1290
= 369 1602
imp 1603 76
all 1604
imp 1605 76
imp 1606 76
imp 1600 1607
imp 1608 76
imp 1594 1609
imp 1579 1610
all 1611
spec 1612 5 757
spec 1574 1 1613
= 393 426
imp 1615 76
all 1616
imp 1617 76
= 393 5
imp 1619 76
all 1620
imp 1621 76
imp 1015 1622
imp 1618 1623
= 260 17
imp 1625 76
all 1626
imp 1627 76
= 260 5
imp 1629 76
all 1630
imp 1631 76
imp 95 1632
imp 1628 1633
all 1634
spec 112 6 757
spec 1635 363 1636
spec 1624 364 1637
mp 425 1638 757
spec 89 363 757
mp 997 1639 1640
mp 1170 1614 1641
mp 1512 1642 757
intro 1643
intro 1644
gen 1645
gen 1646
mp 1531 757 1647
mp 1358 1648 757
intro 1649
mp 1533 1538 1650
intro 1651
mp 1536 1537 1652
intro 1653
mp 1481 1482 1654
intro 1655
mp 1335 757 1656
* 5 363
s 1658
+ 1659 1
* 1174 17
s 1661
= 1660 1662
imp 1663 76
all 1664
imp 1665 76
* 1 1662
+ 1667 1658
= 99 1668
imp 1669 76
all 1670
imp 1671 76
imp 1672 76
imp 1666 1673
imp 1674 76
= 260 1662
imp 1676 76
all 1677
imp 1678 76
+ 1667 114
= 99 1680
imp 1681 76
all 1682
imp 1683 76
imp 1684 76
imp 1679 1685
imp 1686 76
s 364
* 1688 99
s 1689
= 587 1690
imp 1691 76
all 1692
imp 1693 76
* 1 1690
+ 1695 261
= 114 1696
imp 1697 76
all 1698
imp 1699 76
imp 1700 76
imp 1694 1701
imp 1702 76
= 7 1690
imp 1704 76
all 1705
imp 1706 76
+ 1695 5
= 114 1708
imp 1709 76
all 1710
imp 1711 76
imp 1712 76
imp 1707 1713
imp 1714 76
= 114 1
imp 1715 1716
imp 1703 1717
s 552
* 1719 114
s 1720
= 147 1721
imp 1722 76
all 1723
imp 1724 76
* 1 1721
+ 1726 17
= 261 1727
imp 1728 76
all 1729
imp 1730 76
imp 1731 76
imp 1725 1732
imp 1733 76
= 7 1721
imp 1735 76
all 1736
imp 1737 76
+ 1726 5
= 261 1739
imp 1740 76
all 1741
imp 1742 76
imp 1743 76
imp 1738 1744
imp 1745 76
imp 1746 91
imp 1734 1747
all 1748
= 147 1544
imp 1750 76
all 1751
imp 1752 76
+ 1549 17
= 363 1754
imp 1755 76
all 1756
imp 1757 76
imp 1758 76
imp 1753 1759
imp 1760 76
imp 1557 91
imp 1761 1762
all 1763
all 1764
= 369 319
imp 1766 76
all 1767
imp 1768 76
imp 1769 76
imp 317 1770
imp 1771 76
= 369 331
imp 1773 76
all 1774
imp 1775 76
imp 1776 76
imp 330 1777
imp 1778 76
imp 1779 91
imp 1772 1780
all 1781
all 1782
all 1783
spec 344 17 757
spec 1784 5 1785
spec 1765 259 1786
spec 1749 99 1787
spec 1718 1336 1788
mp 1687 1789 757
= 587 262
imp 1791 76
all 1792
imp 1793 76
= 765 364
imp 1795 76
all 1796
imp 1797 76
* 364 99
s 1799
= 7 1800
imp 1801 76
all 1802
imp 1803 76
* 1 1800
+ 1805 5
= 114 1806
imp 1807 76
all 1808
imp 1809 76
imp 1810 76
imp 1804 1811
imp 1812 76
= 372 1690
imp 1814 76
all 1815
imp 1816 76
+ 1695 370
= 114 1818
imp 1819 76
all 1820
imp 1821 76
imp 1822 76
imp 1817 1823
imp 1824 76
imp 1813 1825
imp 1798 1826
imp 1170 1528
all 1828
spec 1829 114 757
spec 1827 1 1830
spec 79 259 757
mp 1794 1831 1832
mp 1358 1833 757
mp 1675 1790 1834
mp 1337 1657 1835
intro 1836
mp 1340 1435 1837
intro 1838
mp 1434 757 1839
intro 1840
gen 1841
mp 1360 1374 1842
intro 1843
dne 1844
intro 1845
mp 409 757 757
intro 1847
intro 1848
mp 411 757 1849
intro 1850
dne 1851
mp 409 1846 1852
intro 1853
mp 392 757 757
intro 1855
intro 1856
mp 411 757 1857
intro 1858
dne 1859
mp 392 1854 1860
intro 1861
mp 412 757 757
intro 1863
intro 1864
mp 414 757 1865
intro 1866
dne 1867
mp 412 1862 1868
intro 1869
mp 362 757 757
intro 1871
intro 1872
mp 414 757 1873
intro 1874
dne 1875
mp 362 1870 1876
intro 1877
mp 415 1878 757
mp 1343 757 1879
intro 1880
gen 1881
mp 417 757 1882
intro 1883
dne 1884
mp 1285 757 1885
intro 1886
gen 1887
mp 420 757 1888
intro 1889
dne 1890
intro 1891
gen 1892
gen 1893
gen 1894
mp 484 1247 1895
intro 1896
* 313 1
+ 1898 5
= 1899 261
imp 1900 76
all 1901
imp 1902 76
imp 1903 76
imp 330 1904
imp 1905 76
+ 1898 17
= 1907 261
imp 1908 76
all 1909
imp 1910 76
imp 1911 76
imp 317 1912
imp 1913 76
* 259 261
s 1915
= 393 1916
imp 1917 76
all 1918
imp 1919 76
* 1916 1
+ 1921 99
= 1922 363
imp 1923 76
all 1924
imp 1925 76
imp 1926 76
imp 1920 1927
imp 1928 76
= 7 1916
imp 1930 76
all 1931
imp 1932 76
+ 1921 5
= 1934 363
imp 1935 76
all 1936
imp 1937 76
imp 1938 76
imp 1933 1939
imp 1940 76
imp 1941 1215
imp 1929 1942
* 262 363
s 1944
= 147 1945
imp 1946 76
all 1947
imp 1948 76
* 1945 1
+ 1950 17
= 1951 369
imp 1952 76
all 1953
imp 1954 76
imp 1955 76
imp 1949 1956
imp 1957 76
= 7 1945
imp 1959 76
all 1960
imp 1961 76
+ 1950 5
= 1963 369
imp 1964 76
all 1965
imp 1966 76
imp 1967 76
imp 1962 1968
imp 1969 76
imp 1970 91
imp 1958 1971
all 1972
= 286 426
imp 1974 76
all 1975
imp 1976 76
imp 1977 76
imp 285 1978
imp 1979 76
= 204 426
imp 1981 76
all 1982
imp 1983 76
imp 1984 76
imp 202 1985
imp 1986 76
imp 1987 91
imp 1980 1988
all 1989
all 1990
spec 305 114 757
spec 1991 217 1992
spec 1973 5 1993
spec 1943 1 1994
* 1 1916
+ 1996 5
= 363 1997
imp 1998 76
all 1999
imp 2000 76
imp 2001 76
imp 1933 2002
imp 2003 76
imp 2004 1941
* 1581 1
+ 2006 5
= 2007 369
imp 2008 76
all 2009
imp 2010 76
imp 2011 76
imp 1585 2012
imp 2013 76
imp 1594 2014
all 2015
= 426 233
imp 2017 76
all 2018
imp 2019 76
imp 2020 76
imp 222 2021
imp 2022 76
= 224 426
imp 2024 76
all 2025
imp 2026 76
imp 2027 76
imp 222 2028
imp 2029 76
imp 2023 2030
all 2031
all 2032
spec 310 114 757
spec 2033 99 2034
spec 2016 17 2035
spec 2005 5 2036
mp 326 2037 757
mp 1914 1995 2038
spec 2005 1 2036
mp 338 2040 757
mp 1906 2039 2041
intro 2042
intro 2043
gen 2044
gen 2045
gen 2046
gen 2047
gen 2048
mp 345 1897 2049
intro 2050
mp 222 757 757
intro 2052
intro 2053
mp 239 757 2054
intro 2055
dne 2056
mp 222 757 2057
mp 237 757 757
intro 2059
intro 2060
mp 239 757 2061
intro 2062
dne 2063
spec 1909 1 757
* 313 5
+ 2066 17
= 2067 1
= 1 261
refl 114
law 2070
subst 2069 114 233 757 2071
= 2067 42
= 1898 318
spec 59 218 757
spec 2074 1 2075
refl 224
law 2077
subst 2073 223 232 2076 2078
subst 2068 233 114 2072 2079
mp 225 2065 2080
intro 2081
mp 1911 757 2082
intro 2083
gen 2084
mp 236 2064 2085
intro 2086
dne 2087
mp 228 2058 2088
intro 2089
intro 2090
gen 2091
gen 2092
gen 2093
gen 2094
mp 311 2051 2095
intro 2096
imp 272 76
all 2098
= 99 17
+ 267 17
= 268 2101
+ 1 114
+ 1 99
= 2103 2104
= 114 99
imp 2105 2106
= 847 13
= 261 5
imp 2108 2109
all 2110
spec 46 99 757
spec 2111 17 2112
spec 2107 267 2113
+ 1344 114
= 2115 1
= 363 1
* 262 1
+ 2118 99
+ 1344 99
= 2119 2120
= 1 17
= 8 99
imp 2123 76
all 2124
imp 2125 76
imp 2126 1215
imp 108 2127
spec 189 5 757
spec 2128 1 2129
= 393 262
imp 2131 76
all 2132
imp 2133 76
= 260 364
imp 2135 76
all 2136
imp 2137 76
+ 446 99
= 2139 363
+ 2118 114
= 2141 363
imp 2142 174
imp 2140 2143
imp 2138 2144
= 587 552
imp 2146 76
all 2147
imp 2148 76
+ 661 114
= 2150 369
* 364 1
+ 2152 261
= 2153 369
imp 2154 174
imp 2151 2155
imp 2149 2156
all 2157
= 765 1399
imp 2159 76
all 2160
imp 2161 76
+ 1309 261
= 2163 426
* 552 1
+ 2165 17
= 2166 426
imp 2167 174
imp 2164 2168
imp 2162 2169
all 2170
all 2171
= 260 1575
imp 2173 76
all 2174
imp 2175 76
+ 1400 99
= 2177 542
* 1399 1
+ 2179 17
= 2180 542
imp 2181 174
imp 2178 2182
imp 2176 2183
all 2184
all 2185
all 2186
= 268 561
= 271 561
imp 2189 174
imp 2188 2190
imp 266 2191
all 2192
all 2193
all 2194
all 2195
spec 280 261 757
spec 2196 114 2197
spec 2187 17 2198
spec 2172 99 2199
spec 2158 1 2200
spec 2145 5 2201
mp 2134 2202 757
mp 272 2203 757
mp 269 2204 757
mp 95 2130 2205
= 587 364
imp 2207 76
all 2208
imp 2209 76
= 2115 363
= 2119 363
imp 2212 2126
imp 2211 2213
imp 2210 2214
= 765 552
imp 2216 76
all 2217
imp 2218 76
+ 661 261
= 2220 369
+ 2152 114
= 2222 369
imp 2223 174
imp 2221 2224
imp 2219 2225
all 2226
= 553 1399
imp 2228 76
all 2229
imp 2230 76
+ 1309 363
= 2232 426
imp 2233 2168
imp 2231 2234
all 2235
all 2236
spec 2187 99 2198
spec 2237 17 2238
spec 2227 5 2239
spec 2215 1 2240
mp 266 2241 757
mp 269 2242 757
mp 272 2243 757
mp 174 2206 2244
refl 5
law 2246
subst 2122 5 1 2245 2247
subst 764 1 5 2248 1028
refl 2101
law 2250
subst 2121 5 1 2249 2251
= 1 2139
refl 271
law 2254
subst 2253 271 261 757 2255
subst 2117 271 2101 2252 2256
subst 2116 261 2101 2257 757
mp 2102 2114 2258
mp 2100 757 2259
intro 2260
gen 2261
mp 2099 757 2262
intro 2263
dne 2264
mp 37 757 2265
intro 2266
gen 2267
mp 289 757 2268
intro 2269
dne 2270
intro 2271
mp 297 757 757
intro 2273
intro 2274
mp 299 757 2275
intro 2276
dne 2277
mp 297 2272 2278
intro 2279
mp 202 757 757
intro 2281
intro 2282
mp 299 757 2283
intro 2284
dne 2285
mp 202 2280 2286
intro 2287
mp 300 2288 757
intro 2289
mp 290 757 757
intro 2291
intro 2292
mp 292 757 2293
intro 2294
dne 2295
mp 290 2290 2296
intro 2297
mp 285 757 757
intro 2299
intro 2300
mp 292 757 2301
intro 2302
dne 2303
mp 285 2298 2304
intro 2305
mp 293 2306 757
intro 2307
intro 2308
gen 2309
gen 2310
gen 2311
gen 2312
mp 306 2097 2313
intro 2314
s 2115
+ 2316 1
= 2317 2115
imp 2318 76
all 2319
imp 2320 76
spec 159 268 757
+ 2139 1
= 2323 2115
imp 2324 76
all 2325
imp 2326 76
= 2317 2139
imp 2328 76
all 2329
imp 2330 76
+ 1799 261
s 2332
+ 2333 1
* 364 17
+ 2335 114
= 2334 2336
imp 2337 76
all 2338
imp 2339 76
+ 2336 1
= 2341 5
imp 2342 76
all 2343
imp 2344 76
= 2334 5
imp 2346 76
all 2347
imp 2348 76
imp 2345 2349
imp 2340 2350
* 552 114
+ 2352 363
s 2353
+ 2354 1
= 2355 17
imp 2356 76
all 2357
imp 2358 76
= 2355 5
imp 2360 76
all 2361
imp 2362 76
imp 95 2363
imp 2359 2364
all 2365
s 268
spec 112 2367 757
spec 2366 271 2368
spec 2351 268 2369
+ 1344 262
+ 2371 1
= 2372 2139
imp 2373 76
all 2374
imp 2375 76
= 2317 2371
imp 2377 76
all 2378
imp 2379 76
+ 1799 364
= 2334 2381
imp 2382 76
all 2383
imp 2384 76
+ 2381 1
= 2386 5
imp 2387 76
all 2388
imp 2389 76
imp 2390 2349
imp 2385 2391
+ 267 259
spec 2366 2393 2368
spec 2392 271 2394
+ 1344 259
+ 2396 1
= 2397 2371
imp 2398 76
all 2399
imp 2400 76
= 2317 2396
imp 2402 76
all 2403
imp 2404 76
+ 1799 262
= 2334 2406
imp 2407 76
all 2408
imp 2409 76
+ 2406 1
= 2411 5
imp 2412 76
all 2413
imp 2414 76
imp 2415 2349
imp 2410 2416
+ 267 198
spec 2366 2418 2368
spec 2417 2393 2419
= 2367 2418
= 2316 1
imp 2422 2349
spec 97 2367 757
spec 2423 2418 2424
= 1 2396
addS 267 99
law 2427
refl 2418
law 2429
subst 2426 2418 2367 2428 2430
mp 2421 2425 2431
mp 2405 2420 2432
+ 1344 1
= 2434 1344
imp 2435 76
all 2436
imp 2437 76
+ 1799 1
= 2439 1799
imp 2440 76
all 2441
imp 2442 76
= 587 5
imp 2444 76
all 2445
imp 2446 76
+ 1799 5
= 2411 2448
imp 2449 76
all 2450
imp 2451 76
imp 2447 2452
imp 2443 2453
+ 2352 1
= 2455 2352
imp 2456 76
all 2457
imp 2458 76
+ 2352 17
+ 2460 1
+ 2352 5
= 2461 2462
imp 2463 76
all 2464
imp 2465 76
imp 95 2466
imp 2459 2467
all 2468
* 1399 261
+ 2470 1
= 2471 99
imp 2472 76
all 2473
imp 2474 76
+ 2470 17
+ 2476 1
= 2477 122
imp 2478 76
all 2479
imp 2480 76
imp 95 2481
imp 2475 2482
all 2483
all 2484
spec 131 267 757
spec 2485 267 2486
spec 2469 198 2487
spec 2454 259 2488
spec 79 267 757
mp 2438 2489 2490
mp 266 2491 757
mp 2401 2433 2492
mp 2380 2395 2493
+ 446 1
= 2495 2139
imp 2496 76
all 2497
imp 2498 76
= 2372 446
imp 2500 76
all 2501
imp 2502 76
= 2386 2335
imp 2504 76
all 2505
imp 2506 76
+ 2335 1
= 2508 5
imp 2509 76
all 2510
imp 2511 76
imp 2512 2390
imp 2507 2513
+ 2352 552
+ 2515 1
= 2516 17
imp 2517 76
all 2518
imp 2519 76
= 2516 5
imp 2521 76
all 2522
imp 2523 76
imp 95 2524
imp 2520 2525
all 2526
spec 112 2393 757
spec 2527 270 2528
spec 2514 271 2529
* 262 146
+ 2531 1
= 2532 446
imp 2533 76
all 2534
imp 2535 76
= 2372 2531
imp 2537 76
all 2538
imp 2539 76
* 364 198
= 2386 2541
imp 2542 76
all 2543
imp 2544 76
+ 2541 1
= 2546 5
imp 2547 76
all 2548
imp 2549 76
imp 2550 2390
imp 2545 2551
* 259 6
spec 2527 2553 2528
spec 2552 270 2554
= 2393 2553
= 2371 1
imp 2557 2390
spec 97 2393 757
spec 2558 2553 2559
= 1 2531
mulS 259 5
law 2562
refl 2553
law 2564
subst 2561 2553 2393 2563 2565
mp 2556 2560 2566
mp 2540 2555 2567
= 2546 661
imp 2569 76
all 2570
imp 2571 76
imp 1622 2572
imp 1798 2573
= 553 552
imp 2575 76
all 2576
imp 2577 76
* 552 17
+ 2579 1
= 2580 1309
imp 2581 76
all 2582
imp 2583 76
imp 95 2584
imp 2578 2585
all 2586
+ 1399 1
= 2588 99
imp 2589 76
all 2590
imp 2591 76
* 1399 17
+ 2593 1
= 2594 135
imp 2595 76
all 2596
imp 2597 76
imp 95 2598
imp 2592 2599
all 2600
all 2601
spec 144 259 757
spec 2602 259 2603
spec 2587 6 2604
spec 2574 1 2605
mp 1794 2606 1832
mp 182 2607 757
mp 2536 2568 2608
mp 2503 2530 2609
= 271 271
spec 2497 17 757
mp 2611 2612 2255
intro 2613
mp 2499 2610 2614
mp 2376 2494 2615
mp 2331 2370 2616
= 271 268
= 2139 1
imp 2619 2345
spec 97 271 757
spec 2620 268 2621
= 1 2115
refl 268
law 2624
subst 2623 268 261 757 2625
subst 2619 261 268 2626 757
mp 2618 2622 2627
mp 2327 2617 2628
mp 2321 2322 2629
intro 2630
imp 174 76
spec 257 1 757
spec 256 5 2633
mp 2632 2634 757
mp 182 2631 2635
intro 2636
dne 2637
intro 2638
intro 2639
intro 2640
gen 2641
gen 2642
gen 2643
gen 2644
gen 2645
gen 2646
mp 281 2315 2647
intro 2648
imp 764 76
spec 185 1 757
spec 184 5 2651
imp 108 76
imp 2653 2126
spec 176 5 757
spec 2654 1 2655
mp 170 2656 757
mp 174 2652 2657
imp 1215 108
spec 97 5 757
spec 2659 1 2660
subst 764 1 5 757 1028
mp 91 2661 2662
mp 95 757 2663
intro 2664
mp 2650 2658 2665
intro 2666
gen 2667
gen 2668
mp 258 2649 2669
intro 2670
imp 231 76
all 2672
= 1899 17
imp 2674 76
all 2675
imp 2676 76
imp 2677 76
imp 330 2678
imp 2679 76
imp 2680 76
all 2681
imp 2682 76
* 163 5
spec 215 2684 757
spec 2683 17 2685
imp 338 76
all 2687
imp 2688 76
spec 2687 1 757
imp 1906 338
* 146 261
s 2692
= 7 2693
imp 2694 76
all 2695
imp 2696 76
* 2693 1
+ 2698 5
= 2699 363
imp 2700 76
all 2701
imp 2702 76
imp 2703 76
imp 2697 2704
imp 2705 76
* 1 2693
+ 2707 5
= 363 2708
imp 2709 76
all 2710
imp 2711 76
imp 2712 76
imp 2697 2713
imp 2714 76
imp 2706 2715
all 2716
= 224 369
imp 2718 76
all 2719
imp 2720 76
imp 2721 76
imp 222 2722
imp 2723 76
= 369 233
imp 2725 76
all 2726
imp 2727 76
imp 2728 76
imp 222 2729
imp 2730 76
imp 2724 2731
all 2732
all 2733
spec 244 99 757
spec 2734 17 2735
spec 2717 5 2736
spec 2691 1 2737
mp 231 2738 757
mp 240 2690 2739
intro 2740
mp 2689 757 2741
intro 2742
gen 2743
mp 2673 2686 2744
intro 2745
dne 2746
gen 2747
gen 2748
gen 2749
mp 251 2671 2750
intro 2751
mp 230 757 2054
intro 2753
dne 2754
mp 222 757 2755
mp 228 757 757
intro 2757
intro 2758
mp 230 757 2759
intro 2760
dne 2761
spec 321 1 757
= 1 2067
subst 2764 224 114 757 2078
subst 760 224 233 2079 2765
mp 234 2763 2766
intro 2767
mp 323 757 2768
intro 2769
gen 2770
mp 227 2762 2771
intro 2772
dne 2773
mp 237 2756 2774
intro 2775
intro 2776
gen 2777
gen 2778
gen 2779
gen 2780
mp 245 2752 2781
intro 2782
= 204 146
imp 2784 76
all 2785
imp 2786 76
imp 2787 76
imp 202 2788
imp 2789 76
imp 2790 76
all 2791
imp 2792 76
imp 214 2793
all 2794
= 7 146
imp 2796 76
all 2797
imp 2798 76
* 146 1
+ 2800 5
= 2801 0
imp 2802 76
all 2803
imp 2804 76
imp 2805 76
imp 2799 2806
imp 2807 76
imp 2808 76
all 2809
imp 2810 76
ind 214
+ 51 0
= 2813 0
imp 2814 76
all 2815
imp 2816 76
imp 2817 76
imp 196 2818
imp 2819 76
spec 2809 0 757
spec 196 1 757
mp 196 757 2822
* 163 0
+ 2824 0
= 2825 0
spec 2815 0 757
* 6 0
+ 2828 0
= 2829 1
mul0 163
law 2831
add0 2824
law 2833
subst 2830 2824 0 2832 2834
mp 2826 2827 2835
intro 2836
mp 2817 2823 2837
intro 2838
mp 2820 2821 2839
intro 2840
mp 2811 2812 2841
= 7 259
imp 2843 76
all 2844
imp 2845 76
+ 270 5
= 2847 198
imp 2848 76
all 2849
imp 2850 76
imp 2851 76
imp 2846 2852
imp 2853 76
imp 2854 76
all 2855
imp 2856 76
mp 208 757 757
intro 2858
intro 2859
mp 210 757 2860
intro 2861
dne 2862
= 7 262
imp 2864 76
all 2865
imp 2866 76
+ 2118 5
= 2868 259
imp 2869 76
all 2870
imp 2871 76
imp 2872 76
imp 2867 2873
imp 2874 76
imp 2875 76
all 2876
imp 2877 76
= 6 198
imp 2879 76
+ 373 1
= 2881 259
imp 2882 76
all 2883
imp 2884 76
+ 270 146
= 2886 198
imp 2887 76
all 2888
imp 2889 76
imp 2890 76
imp 2885 2891
imp 2892 76
spec 2876 6 757
= 147 259
imp 2895 76
all 2896
imp 2897 76
= 146 1
imp 2899 76
+ 777 1
= 2901 5
imp 2902 76
all 2903
imp 2904 76
imp 2900 2905
imp 1622 2906
spec 185 6 757
spec 2907 198 2908
mp 2898 2909 757
mp 2880 2910 757
mp 2885 757 2911
+ 203 6
= 2913 146
spec 2888 1 757
+ 267 146
= 2916 1
s 204
s 2101
= 2919 163
refl 2918
law 2921
subst 2920 204 17 757 2922
addS 203 5
law 2924
subst 2917 2918 146 2923 2925
mp 2914 2915 2926
intro 2927
mp 2890 2912 2928
intro 2929
mp 2893 2894 2930
intro 2931
mp 2878 757 2932
intro 2933
= 192 259
imp 2935 76
all 2936
imp 2937 76
+ 270 0
= 2939 198
imp 2940 76
all 2941
imp 2942 76
imp 2943 76
imp 2938 2944
imp 2945 76
spec 2876 0 757
spec 196 99 757
mp 2938 757 2948
* 198 163
+ 2950 0
= 2951 146
spec 2941 163 757
+ 2553 0
= 2954 1
+ 203 198
= 2393 1
+ 57 1
+ 57 146
= 2958 2959
= 1 259
= 1 146
refl 6
law 2963
subst 2962 6 198 757 2964
refl 198
law 2966
subst 2961 198 6 2965 2967
+ 51 6
refl 2969
law 2970
subst 2960 6 198 2968 2971
subst 2957 2913 146 2926 2972
mulS 198 1
law 2974
add0 2950
law 2976
subst 2955 2950 2956 2975 2977
subst 2955 2956 146 2973 2978
mp 2952 2953 2979
intro 2980
mp 2943 2949 2981
intro 2982
mp 2946 2947 2983
intro 2984
mp 2878 757 2985
intro 2986
mp 2880 2934 2987
intro 2988
dne 2989
mp 2878 757 2990
intro 2991
gen 2992
mp 207 2863 2993
intro 2994
dne 2995
intro 2996
mp 210 757 2283
intro 2998
dne 2999
mp 202 2997 3000
mp 2857 757 3001
intro 3002
gen 3003
mp 213 757 3004
intro 3005
dne 3006
intro 3007
gen 3008
mp 2795 2842 3009
gen 3010
mp 216 2783 3011
intro 3012
imp 84 196
spec 153 0 757
spec 3014 1 3015
spec 84 1 757
mp 84 3016 3017
gen 3018
mp 197 3013 3019
intro 3020
= 147 17
imp 3022 76
all 3023
imp 3024 76
spec 159 5 757
= 393 17
imp 3027 76
all 3028
imp 3029 76
imp 95 1622
imp 3030 3031
spec 1635 1 1636
spec 3032 5 3033
imp 1215 76
imp 3035 1622
imp 108 3036
spec 185 5 757
spec 3037 1 3038
mp 95 3039 757
mp 178 3040 757
mp 182 3034 3041
mp 174 3042 757
mp 3025 3026 3043
intro 3044
dne 3045
intro 3046
intro 3047
gen 3048
gen 3049
mp 190 3021 3050
intro 3051
spec 168 1 757
mp 162 3053 757
= 260 99
imp 3055 76
all 3056
imp 3057 76
spec 3056 1 757
+ 259 5
= 3060 1
= 1 99
= 1 120
refl 122
law 3064
subst 3063 122 17 757 3065
refl 17
law 3067
subst 3062 17 122 3066 3068
= 3060 115
subst 2122 5 163 757 2247
+ 191 2104
+ 99 163
+ 114 6
= 1 3074
= 3074 1
+ 99 192
+ 114 870
= 3078 1
+ 191 100
+ 114 5
+ 191 3081
= 3082 192
= 115 2103
spec 15 99 757
spec 3084 1 3085
refl 3080
law 3087
subst 3083 100 2104 3086 3088
+ 114 192
+ 191 115
= 3090 3091
+ 261 8
+ 261 1
+ 5 3094
= 3093 3095
all 3096
spec 34 99 757
spec 3097 191 3098
spec 3092 1 3099
subst 3079 3080 3072 3089 3100
= 3074 115
refl 3073
law 3103
subst 3102 163 192 920 3104
subst 3076 3077 3072 3101 3105
subst 3075 3073 3072 3106 3104
+ 191 99
+ 3108 1
+ 191 114
+ 3110 5
= 3111 1
+ 3110 1
= 3113 3091
spec 936 99 937
spec 3114 1 3115
subst 3112 3080 3072 3089 3116
= 3060 13
= 259 1
+ 99 191
spec 3084 191 3085
+ 114 191
= 1 3122
= 3122 1
+ 99 0
s 3125
+ 114 0
s 3127
= 3128 163
add0 99
law 3130
refl 3126
law 3132
subst 3129 3125 99 3131 3133
addS 99 0
law 3135
subst 3124 3126 198 3134 3136
refl 3120
law 3138
subst 3123 3120 198 3137 3139
subst 3119 3120 3108 3121 3140
refl 393
law 3142
subst 3118 198 3108 3141 3143
subst 3061 3109 3072 3117 3144
subst 3061 3072 3073 3107 3145
subst 3070 163 5 3071 3146
subst 3061 122 17 3069 3147
mp 3027 3059 3148
intro 3149
mp 3058 757 3150
intro 3151
gen 3152
mp 166 3054 3153
intro 3154
dne 3155
mp 3030 757 3156
intro 3157
= 99 1
= 99 100
subst 764 1 0 757 1028
= 1 3125
+ 17 0
add0 17
law 3164
refl 3163
law 3166
subst 3162 3163 17 3165 3167
subst 3160 0 1 3161 3168
subst 3159 25 5 757 3169
mp 37 757 3170
intro 3171
dne 3172
mp 3030 757 3173
intro 3174
mp 162 3158 3175
intro 3176
dne 3177
mp 3030 757 3178
intro 3179
gen 3180
mp 94 757 3181
intro 3182
dne 3183
intro 3184
intro 3185
gen 3186
gen 3187
mp 186 3052 3188
intro 3189
imp 182 76
= 8 146
imp 3192 76
all 3193
imp 3194 76
imp 3191 3195
all 3196
imp 176 3197
all 3198
imp 84 76
= 8 0
imp 3201 76
all 3202
imp 3203 76
imp 3200 3204
all 3205
ind 176
mp 84 757 3017
intro 3208
dne 3209
intro 3210
gen 3211
mp 3206 3207 3212
= 25 198
imp 3214 76
all 3215
imp 3216 76
= 8 259
imp 3218 76
all 3219
imp 3220 76
spec 153 1 757
spec 152 17 3222
= 115 5
imp 3224 76
all 3225
imp 3226 76
imp 3227 76
= 8 114
imp 3229 76
all 3230
imp 3231 76
imp 3228 3232
spec 3233 1 757
= 260 6
imp 3235 76
all 3236
imp 3237 76
imp 3227 3238
spec 153 17 757
spec 3239 1 3240
mp 108 3241 757
subst 1632 163 5 3071 3242
mp 3030 757 3243
intro 3244
mp 2653 3234 3245
mp 2126 3223 3246
subst 3221 163 5 3071 3247
mp 3217 757 3248
intro 3249
gen 3250
mp 166 3054 3251
intro 3252
dne 3253
mp 3195 757 3254
intro 3255
= 8 198
imp 3257 76
all 3258
imp 3259 76
spec 84 6 757
subst 3260 0 1 3161 3261
mp 3195 757 3262
intro 3263
mp 162 3256 3264
intro 3265
dne 3266
intro 3267
gen 3268
intro 3269
gen 3270
mp 3199 3213 3271
mp 177 3190 3272
intro 3273
= 163 0
imp 3275 76
= 6 163
imp 3277 76
all 3278
imp 3279 76
imp 3276 3280
imp 168 3281
all 3282
= 0 0
imp 3284 76
= 0 163
imp 3286 76
all 3287
imp 3288 76
imp 3285 3289
ind 168
refl 0
law 3292
mp 3284 757 3293
intro 3294
dne 3295
intro 3296
mp 3290 3291 3297
= 163 163
spec 3278 1 757
refl 163
law 3301
mp 3299 3300 3302
intro 3303
intro 3304
intro 3305
gen 3306
mp 3283 3298 3307
mp 169 3274 3308
intro 3309
nz 1
law 3311
+ 5 163
= 3313 906
= 848 904
= 6 0
imp 3315 3316
+ 1 146
= 3318 13
= 146 5
imp 3319 3320
all 3321
spec 46 163 757
spec 3322 0 3323
spec 3317 5 3324
+ 17 6
= 3326 1
+ 146 5
= 3328 1
= 1 3163
add0 5
law 3331
refl 906
law 3333
subst 3330 906 5 3332 3334
subst 3329 5 906 3335 757
+ 191 13
= 1 3328
+ 191 17
+ 3339 5
= 3340 1
+ 191 18
= 3342 192
= 25 42
spec 15 5 757
spec 3344 1 3345
refl 934
law 3347
subst 3343 8 13 3346 3348
+ 3339 1
+ 191 25
= 3350 3351
spec 936 5 937
spec 3352 1 3353
subst 3341 934 3337 3349 3354
= 3328 13
spec 3344 191 3345
+ 17 191
= 1 3358
= 3358 1
s 3163
= 3361 163
refl 907
law 3363
subst 3362 906 5 3332 3364
addS 5 0
law 3366
subst 3360 907 6 3365 3367
refl 901
law 3369
subst 3359 901 6 3368 3370
subst 2899 901 870 3357 3371
refl 7
law 3373
subst 3356 6 870 3372 3374
subst 3329 933 3337 3355 3375
subst 3338 7 3337 3376 3374
+ 5 192
+ 17 870
= 3379 1
+ 17 192
= 3381 3351
+ 99 8
+ 5 100
= 3383 3384
all 3385
spec 34 5 757
spec 3386 191 3387
spec 3382 1 3388
subst 3380 934 3337 3349 3389
= 3326 25
refl 3313
law 3392
subst 3391 163 192 920 3393
subst 3327 3378 3337 3390 3394
subst 3327 3337 7 3377 3395
subst 3327 7 906 3336 3396
mp 3314 3325 3397
mp 3275 3312 3398
mp 76 757 3399
intro 3400
gen 3401
mp 157 757 3402
intro 3403
dne 3404
intro 3405
gen 3406
mp 160 3310 3407
intro 3408
= 393 146
imp 3410 76
all 3411
imp 3412 76
spec 3411 1 757
+ 198 5
= 3415 163
= 1 122
refl 25
law 3418
subst 3417 25 5 757 3419
subst 2122 5 25 3420 2247
= 3415 1
+ 191 42
s 25
s 122
= 1 3425
= 3425 1
+ 42 191
+ 5 99
+ 3429 191
= 3430 1
+ 1 3339
= 3378 934
spec 34 1 757
spec 33 191 3434
spec 3433 17 3435
+ 1 3358
+ 5 3120
= 3438 8
= 100 2104
spec 15 17 757
spec 3440 191 3441
refl 3437
law 3443
subst 3439 3358 3339 3442 3444
+ 3429 1
= 3446 3384
spec 23 1 757
spec 22 17 3448
spec 3447 191 3449
subst 3431 3437 3432 3445 3450
subst 3431 3432 3423 3436 3451
s 42
= 1 3430
+ 42 0
s 3455
+ 3429 0
s 3457
= 3458 163
add0 42
law 3460
refl 3456
law 3462
subst 3459 3455 42 3461 3463
addS 42 0
law 3465
subst 3431 3456 3453 3464 3466
refl 3428
law 3468
subst 3454 3428 3453 3467 3469
= 3425 163
spec 3440 1 3441
refl 3424
law 3473
subst 3471 25 42 3472 3474
subst 3427 3453 3428 3470 3475
subst 3427 3428 3423 3452 3476
subst 3426 3424 3423 3477 3474
+ 3108 5
= 3479 1
+ 191 122
= 3481 192
refl 3351
law 3483
subst 3482 25 42 3472 3484
= 3109 3080
spec 936 17 937
spec 3486 1 3487
subst 3480 3351 3423 3485 3488
= 3415 13
= 198 1
= 1 3120
= 3120 1
= 3126 163
refl 3361
law 3495
subst 3494 3163 17 3165 3496
addS 17 0
law 3498
subst 3493 3361 146 3497 3499
refl 3358
law 3501
subst 3492 3358 146 3500 3502
subst 3491 3358 3339 3442 3503
refl 147
law 3505
subst 3490 146 3339 3504 3506
subst 3422 3350 3423 3489 3507
subst 3422 3423 3424 3478 3508
subst 3416 25 5 3421 3509
mp 148 3414 3510
intro 3511
mp 3413 757 3512
intro 3513
gen 3514
mp 94 757 3515
intro 3516
dne 3517
intro 3518
gen 3519
gen 3520
mp 154 3409 3521
intro 3522
* 261 99
+ 3524 1
= 3525 133
imp 3526 76
all 3527
imp 3528 76
* 363 114
+ 3530 1
= 3531 3524
imp 3532 76
all 3533
imp 3534 76
* 5 99
* 114 1
+ 3536 3537
+ 3524 3538
= 3539 133
spec 3533 3538 757
* 17 114
+ 3542 57
+ 3530 3543
= 3544 473
+ 261 5
+ 363 17
= 1 3547
refl 3546
law 3549
subst 3548 3546 114 757 3550
subst 2069 114 3546 3551 2071
* 3547 5
+ 3542 3553
+ 3530 3554
* 3547 1
= 3555 3556
= 1 3081
refl 100
law 3559
subst 3558 100 17 757 3560
subst 3062 17 100 3561 3068
= 3555 1
* 99 261
+ 3536 3564
+ 1336 3565
+ 57 3566
* 3546 100
* 3547 3081
= 1 3569
= 3569 1
+ 5 261
* 3572 2104
+ 17 363
+ 5 114
* 3574 3575
= 3576 1
+ 57 3536
+ 1336 3564
+ 3578 3579
+ 1032 3542
* 114 363
+ 1658 3582
+ 3581 3583
= 3584 1
+ 3536 3579
+ 57 3586
+ 3542 3583
+ 1032 3588
+ 1032 1
= 3589 3590
+ 1658 1
+ 3542 3592
+ 3542 1
+ 1658 3594
= 3593 3595
+ 3564 8
+ 3564 1
+ 5 3598
= 3597 3599
all 3600
spec 34 3536 757
spec 3601 1336 3602
spec 3596 3564 3603
refl 3587
law 3605
subst 3591 3586 3566 3604 3606
+ 3581 1
+ 1032 3594
= 3608 3609
* 17 99
+ 3611 5
+ 3612 1
+ 3611 8
= 3613 3614
all 3615
spec 23 57 757
spec 3616 3536 3617
spec 3610 3579 3618
subst 3585 3587 3567 3607 3619
* 5 2104
* 261 2104
+ 3621 3622
* 17 3575
* 363 3575
+ 3624 3625
= 3626 1
+ 3578 3622
+ 3581 3625
= 3629 3608
= 3625 1
* 261 1
+ 3632 3524
* 363 5
+ 3634 3530
= 3635 1
+ 1336 3524
+ 1658 3530
= 3638 3592
* 363 1
= 3640 1427
spec 59 261 757
spec 3641 99 3642
refl 3637
law 3644
subst 3639 3524 3564 3643 3645
+ 1 3530
= 3635 3647
spec 3641 1 3642
refl 3633
law 3650
subst 3648 3632 1336 3649 3651
subst 3636 3637 3579 3646 3652
* 363 8
+ 3634 3640
= 3654 3655
* 369 8
* 369 5
* 369 1
+ 3658 3659
= 3657 3660
all 3661
spec 67 261 757
spec 3662 1 3663
spec 3656 99 3664
subst 3631 3633 3579 3653 3665
refl 3628
law 3667
subst 3630 3622 3579 3666 3668
+ 1 3625
= 3626 3670
= 3624 1
+ 52 3536
+ 62 3542
+ 1 3542
= 3674 3675
* 1 17
= 63 3677
spec 59 5 757
spec 3678 1 3679
refl 3673
law 3681
subst 3676 52 57 3680 3682
* 99 8
+ 135 1038
= 3684 3685
all 3686
spec 67 5 757
spec 3687 1 3688
spec 65 99 3689
subst 3672 3673 3578 3683 3690
refl 3623
law 3692
subst 3671 3621 3578 3691 3693
subst 3627 3628 3580 3669 3694
* 3574 1
+ 63 3640
= 3696 3697
* 122 1
+ 1038 52
= 3699 3700
all 3701
spec 73 5 757
spec 3702 261 3703
spec 3698 2104 3704
subst 3577 3623 3580 3695 3705
subst 3577 3580 3567 3620 3706
* 3572 100
* 3574 3081
= 3709 3696
refl 3708
law 3711
subst 3710 100 2104 3086 3712
* 1 3081
= 3569 3714
= 518 852
spec 15 261 757
spec 3716 5 3717
refl 3568
law 3719
subst 3715 3546 3572 3718 3720
subst 3571 3708 3573 3713 3721
subst 3571 3573 3567 3707 3722
subst 3570 3568 3567 3723 3720
+ 1336 3536
+ 57 3725
+ 3564 3726
+ 1658 3542
+ 1032 3728
+ 3582 3729
= 3730 1
+ 3564 3725
+ 57 3732
+ 3582 3728
+ 1032 3734
= 3735 3590
= 3734 1
+ 3564 3536
+ 1336 3738
+ 3582 3542
+ 1658 3740
= 3741 3592
+ 3582 1
+ 1 3582
= 3743 3744
spec 15 3564 757
spec 3745 3536 3746
refl 3739
law 3748
subst 3742 3738 3565 3747 3749
+ 3582 3592
+ 1658 3743
= 3751 3752
* 261 369
+ 3754 8
+ 3754 1
+ 5 3756
= 3755 3757
all 3758
spec 34 3564 757
spec 3759 1336 3760
spec 3753 3536 3761
subst 3737 3739 3566 3750 3762
refl 3733
law 3764
subst 3736 3732 3566 3763 3765
+ 3582 3590
+ 1032 3743
= 3767 3768
spec 3759 57 3760
spec 3769 3725 3770
subst 3731 3733 3567 3766 3771
* 3546 1
+ 3536 3773
+ 3564 3774
+ 3582 3554
= 3776 3743
= 3554 1
+ 57 1336
+ 3536 3779
+ 1032 1658
+ 3542 3781
= 3782 1
+ 3536 1336
+ 57 3784
+ 3542 1658
+ 1032 3786
= 3787 3590
= 3594 3675
spec 15 3536 757
spec 3789 1336 3790
refl 3785
law 3792
subst 3788 3784 3725 3791 3793
+ 3542 3590
= 3795 3609
spec 3601 57 3602
spec 3796 1336 3797
subst 3783 3785 3726 3794 3798
= 3554 3594
= 3553 1
* 3572 1
* 3574 5
= 3803 1
+ 52 3632
+ 62 3634
= 3806 1
+ 57 3632
+ 1032 3634
= 3809 3590
refl 3808
law 3811
subst 3810 3632 1336 3649 3812
+ 1 3634
= 3806 3814
refl 3805
law 3816
subst 3815 52 57 3680 3817
subst 3807 3808 3779 3813 3818
spec 3698 1 3704
subst 3804 3805 3779 3819 3820
= 3553 57
refl 3773
law 3823
subst 3822 3546 3572 3718 3824
subst 3801 3802 3779 3821 3825
refl 3774
law 3827
subst 3800 3773 3779 3826 3828
subst 3778 3780 3726 3799 3829
refl 3775
law 3831
subst 3777 3774 3726 3830 3832
+ 1 3554
= 3555 3834
+ 3524 3774
refl 3836
law 3837
subst 3835 3524 3564 3643 3838
subst 3563 3775 3727 3833 3839
subst 3563 3727 3567 3772 3840
subst 3563 3567 3568 3724 3841
subst 3557 100 17 3562 3842
subst 3545 3546 114 3552 3843
mp 3540 3541 3844
intro 3845
mp 3535 757 3846
intro 3847
gen 3848
mp 103 757 3849
intro 3850
dne 3851
mp 3529 757 3852
intro 3853
gen 3854
mp 118 757 3855
intro 3856
dne 3857
intro 3858
intro 3859
gen 3860
gen 3861
gen 3862
gen 3863
mp 145 3523 3864
intro 3865
+ 523 1
= 3867 120
imp 3868 76
all 3869
imp 3870 76
+ 844 1
= 3872 523
imp 3873 76
all 3874
imp 3875 76
+ 523 8
= 3877 120
spec 3874 8 757
+ 844 18
= 3880 2104
+ 3547 1
= 3880 3882
= 3880 1
+ 99 261
+ 5 3885
+ 1 3886
+ 3546 100
+ 3547 3081
= 1 3889
= 3889 1
+ 3572 2104
+ 3574 3575
= 3893 1
+ 1 3885
+ 5 3895
spec 3386 1 3387
spec 32 3885 3897
+ 261 2104
+ 5 3899
+ 363 3575
+ 17 3901
= 3902 25
= 3901 1
+ 1 523
+ 5 844
= 3906 8
spec 3716 99 3717
refl 3905
law 3909
subst 3907 523 3885 3908 3910
+ 363 8
+ 5 518
= 3912 3913
+ 369 8
+ 5 526
= 3915 3916
all 3917
spec 34 261 757
spec 3918 1 3919
spec 3914 99 3920
subst 3904 3905 3895 3911 3921
refl 3900
law 3923
subst 3903 3899 3895 3922 3924
+ 3574 1
+ 17 518
= 3926 3927
+ 122 1
= 3929 3383
all 3930
spec 23 5 757
spec 3931 261 3932
spec 3928 2104 3933
subst 3894 3900 3896 3925 3934
subst 3894 3896 3887 3898 3935
+ 3572 100
+ 3574 3081
= 3938 3926
refl 3937
law 3940
subst 3939 100 2104 3086 3941
+ 1 3081
= 3889 3943
refl 3888
law 3945
subst 3944 3546 3572 3718 3946
subst 3891 3937 3892 3942 3947
subst 3891 3892 3887 3936 3948
subst 3890 3888 3887 3949 3946
+ 3885 13
+ 114 363
+ 5 17
+ 3952 3953
= 3954 1
+ 1 3572
+ 99 3956
+ 5 3574
+ 114 3958
= 3959 1
+ 99 3572
+ 1 3961
+ 114 3574
+ 5 3963
= 3964 8
+ 114 25
+ 17 115
= 3966 3967
spec 3097 5 3098
spec 3968 261 3969
refl 3962
law 3971
subst 3965 3961 3886 3970 3972
+ 114 8
+ 5 115
= 3974 3975
spec 3097 1 3098
spec 3976 3572 3977
subst 3960 3962 3887 3973 3978
+ 261 13
+ 99 3980
+ 363 3953
+ 114 3982
= 3983 115
= 3982 1
+ 1 3546
+ 5 3547
= 3987 8
refl 3986
law 3989
subst 3988 3546 3572 3718 3990
spec 3914 5 3920
subst 3985 3986 3956 3991 3992
refl 3981
law 3994
subst 3984 3980 3956 3993 3995
+ 3952 1
+ 114 518
= 3997 3998
+ 3546 1
= 4000 3093
all 4001
spec 23 99 757
spec 4002 261 4003
spec 3999 13 4004
subst 3955 3981 3957 3996 4005
subst 3955 3957 3887 3979 4006
+ 3885 8
+ 3952 18
= 4009 3997
refl 4008
law 4011
subst 4010 8 13 3346 4012
+ 1 18
= 3880 4014
refl 3877
law 4016
subst 4015 523 3885 3908 4017
subst 3884 4008 3951 4013 4018
subst 3884 3951 3887 4007 4019
subst 3884 3887 3888 3950 4020
subst 3883 100 17 3562 4021
subst 3881 3546 114 3552 4022
mp 3878 3879 4023
intro 4024
mp 3876 757 4025
intro 4026
gen 4027
mp 103 757 4028
intro 4029
dne 4030
mp 3871 757 4031
intro 4032
gen 4033
mp 118 757 4034
intro 4035
dne 4036
intro 4037
intro 4038
gen 4039
gen 4040
gen 4041
gen 4042
mp 132 3866 4043
intro 4044
= 115 17
imp 4046 76
all 4047
imp 4048 76
= 3094 99
imp 4050 76
all 4051
imp 4052 76
= 3974 17
spec 4051 8 757
+ 261 18
= 4056 1
= 4056 13
= 1 114
+ 261 17
= 1 4060
refl 3081
law 4062
subst 4061 3081 99 757 4063
refl 99
law 4065
subst 4059 99 3081 4064 4066
+ 1 3575
+ 3081 1
+ 4060 5
= 1 4070
= 4070 1
+ 3575 1
+ 17 261
+ 4074 5
= 4075 1
+ 5 2103
spec 32 114 3897
+ 17 3546
= 4079 25
= 3094 847
spec 15 114 757
spec 4081 1 4082
refl 3975
law 4084
subst 4080 115 2103 4083 4085
+ 4074 1
+ 17 3094
= 4087 4088
spec 3931 114 3932
spec 4089 1 4090
subst 4076 3975 4077 4086 4091
subst 4076 4077 4068 4078 4092
= 4070 13
spec 4081 5 4082
refl 4069
law 4096
subst 4094 3081 3575 4095 4097
subst 4072 4073 4068 4093 4098
subst 4071 4069 4068 4099 4097
+ 114 13
+ 261 3953
= 4102 1
+ 5 4060
= 4104 8
refl 3943
law 4106
subst 4105 3081 3575 4095 4107
all 3914
spec 34 114 757
spec 4109 1 4110
spec 3096 5 4111
subst 4103 3943 4068 4108 4112
= 4056 3094
refl 3974
law 4115
subst 4114 8 13 3346 4116
subst 4057 4101 4068 4113 4117
subst 4057 4068 4069 4100 4118
subst 4058 3081 99 4067 4119
subst 4057 100 17 3562 4120
mp 4054 4055 4121
intro 4122
mp 4053 757 4123
intro 4124
gen 4125
mp 103 757 4126
intro 4127
dne 4128
mp 4049 757 4129
intro 4130
gen 4131
mp 103 757 4132
intro 4133
dne 4134
intro 4135
intro 4136
gen 4137
gen 4138
gen 4139
mp 113 4045 4140
intro 4141
= 906 1
spec 93 0 757
= 3163 1
subst 4145 5 1 757 3332
mp 4143 4144 4146
intro 4147
intro 4148
gen 4149
gen 4150
mp 98 4142 4151
intro 4152
= 898 163
spec 87 191 757
= 1 6
subst 4156 163 192 920 3302
subst 903 192 163 4157 900
mp 4154 4155 4158
intro 4159
gen 4160
mp 90 4153 4161
intro 4162
spec 82 1 757
spec 3 1 757
mp 3 4164 4165
intro 4166
gen 4167
mp 85 4163 4168
intro 4169
= 904 1
spec 77 0 757
mp 4171 4172 910
intro 4173
gen 4174
mp 80 4170 4175
intro 4176
+ 99 17
* 4178 5
= 4179 1
* 1 18
* 5 4178
= 4182 1
+ 3677 57
+ 3536 1032
= 4185 1
+ 63 57
+ 135 1032
+ 135 1
= 4188 4189
spec 59 1 757
spec 58 5 4191
refl 4187
law 4193
subst 4190 57 52 4192 4194
+ 1 1032
= 4185 4196
spec 58 17 4191
refl 4184
law 4199
subst 4197 3677 63 4198 4200
subst 4186 4187 70 4195 4201
* 5 100
+ 3536 52
= 4203 4204
spec 67 1 757
spec 66 17 4206
spec 4205 5 4207
subst 4183 4184 70 4202 4208
* 4178 1
* 1 4178
= 4210 4211
spec 59 18 757
spec 4212 1 4213
subst 4180 4181 70 4209 4214
gen 4215
gen 4216
gen 4217
mp 74 4177 4218
intro 4219
* 17 3313
* 17 163
+ 62 4222
= 4221 4223
imp 65 4224
all 4225
* 5 904
+ 52 485
= 4227 4228
ind 65
* 17 906
= 4231 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4235 4236
* 17 0
= 1 4238
mul0 5
law 4240
refl 485
law 4242
subst 4239 485 0 4241 4243
refl 4234
law 4245
subst 4237 0 485 4244 4246
= 1 4235
add0 52
law 4249
subst 4248 4234 52 4250 4246
subst 4233 4234 4228 4247 4251
= 4231 63
refl 4227
law 4254
subst 4253 904 1 910 4255
subst 4232 52 4228 4252 4256
mp 4229 4230 4257
* 99 3326
= 4259 1
* 17 9
s 18
* 99 4262
= 4263 1
+ 61 17
* 99 18
+ 4266 99
= 4267 1
+ 64 17
+ 761 135
+ 4270 99
= 4271 1
+ 63 17
+ 62 4273
+ 135 99
+ 761 4275
+ 761 1
= 4276 4277
* 99 6
= 1 4279
mulS 17 1
law 4281
refl 4222
law 4283
subst 4280 4222 4273 4282 4284
refl 4274
law 4286
subst 4278 4273 4222 4285 4287
+ 4270 1
+ 761 4189
= 4289 4290
* 114 99
+ 4292 5
+ 4293 1
+ 4292 8
= 4294 4295
all 4296
spec 23 62 757
spec 4297 63 4298
spec 4291 17 4299
subst 4272 4274 4223 4288 4300
= 4267 2104
refl 4265
law 4303
subst 4302 61 64 757 4304
subst 4268 4269 4223 4301 4305
mulS 17 8
law 4307
subst 4264 4265 4223 4306 4308
= 4259 1038
addS 5 1
law 4311
refl 4221
law 4313
subst 4310 3313 9 4312 4314
subst 4260 4261 4223 4309 4315
intro 4316
gen 4317
mp 4226 4258 4318
gen 4319
gen 4320
mp 68 4220 4321
intro 4322
* 5 163
= 4324 2684
imp 58 4325
all 4326
= 1036 48
ind 58
= 485 1
* 0 5
= 1 4331
spec 49 1 757
refl 48
law 4334
subst 4332 48 0 4333 4335
subst 4330 0 48 4336 1217
mp 4328 4329 4337
* 17 6
= 4339 1
+ 52 5
+ 62 17
= 4342 1
+ 57 5
* 6 17
= 1 4345
spec 55 1 757
spec 54 5 4347
refl 2684
law 4349
subst 4346 2684 4344 4348 4350
= 4342 42
refl 4341
law 4353
subst 4352 52 57 757 4354
subst 4343 4344 2684 4351 4355
mulS 5 1
law 4357
subst 4340 4341 2684 4356 4358
intro 4359
gen 4360
mp 4327 4338 4361
gen 4362
mp 60 4323 4363
intro 4364
* 6 163
+ 4324 163
= 4366 4367
imp 54 4368
all 4369
+ 1036 0
= 2824 4371
ind 54
= 2828 1
= 0 1
+ 485 0
= 1 4376
add0 1036
law 4378
refl 4371
law 4380
subst 4377 4371 1036 4379 4381
= 1 485
refl 1036
law 4384
subst 4383 1036 0 1217 4385
subst 4375 1036 4371 4382 4386
subst 4374 0 4371 4387 2832
mp 4372 4373 4388
* 146 6
= 4390 1
+ 568 146
= 4392 1
+ 53 6
+ 62 5
+ 4395 146
= 4396 1
+ 53 5
s 4398
+ 4395 17
s 4400
= 4401 1
+ 4341 1
s 4403
+ 4342 5
s 4405
= 4406 1
+ 4341 163
+ 4342 6
= 4409 848
= 1 4339
refl 4324
law 4412
subst 4411 4324 4341 4358 4413
refl 4408
law 4415
subst 4410 4341 4324 4414 4416
= 1 4409
addS 4341 1
law 4419
subst 4418 4408 4404 4420 4416
subst 4407 4408 4367 4417 4421
= 4401 163
+ 4395 1
+ 4236 5
= 4424 4425
+ 761 5
+ 4427 1
+ 4277 5
= 4428 4429
all 4430
spec 29 52 757
spec 4431 1 4432
spec 4426 5 4433
refl 4399
law 4435
subst 4423 4398 4403 4434 4436
subst 4402 4404 4367 4422 4437
addS 53 5
law 4439
subst 4397 4399 4367 4438 4440
= 4392 3318
subst 4442 51 53 757 2971
subst 4393 4394 4367 4441 4443
mulS 6 1
law 4445
subst 4391 2969 4367 4444 4446
intro 4447
gen 4448
mp 4370 4389 4449
gen 4450
mp 56 4365 4451
intro 4452
* 0 163
= 4454 0
imp 49 4455
all 4456
* 0 0
= 4458 0
ind 49
mul0 0
law 4461
mp 4459 4460 4462
* 0 6
= 4464 1
+ 48 0
+ 4331 0
= 4467 1
add0 48
law 4469
subst 4468 48 0 757 4470
mulS 0 1
law 4472
subst 4465 4466 0 4471 4473
intro 4474
gen 4475
mp 4457 4463 4476
mp 50 4453 4477
intro 4478
= 100 25
imp 4480 2100
= 115 8
= 114 5
imp 4482 4483
all 4484
spec 40 17 757
spec 4485 5 4486
spec 4481 1 4487
= 122 1
= 3429 1
spec 14 5 899
subst 4490 13 8 4491 757
subst 4489 42 8 4492 3472
mp 36 4488 4493
intro 4494
gen 4495
gen 4496
gen 4497
mp 47 4479 4498
intro 4499
+ 17 163
= 4501 3313
imp 4502 37
imp 38 4503
all 4504
= 906 904
imp 4506 91
ind 38
subst 4145 904 1 910 757
subst 1215 906 1 4509 3335
intro 4510
mp 4507 4508 4511
= 3424 9
inj 25 8
law 4514
+ 99 6
= 4516 1
subst 4517 3313 9 4312 757
= 1 4516
addS 17 1
law 4520
refl 4501
law 4522
subst 4519 4501 3424 4521 4523
subst 3427 4501 9 4518 4524
mp 4513 4515 4525
mp 36 757 4526
intro 4527
intro 4528
gen 4529
mp 4505 4512 4530
gen 4531
gen 4532
mp 41 4500 4533
intro 4534
+ 99 18
= 4536 1
+ 4178 5
= 4538 1
+ 3953 1
+ 17 99
+ 4541 1
+ 17 100
= 4542 4543
spec 3931 17 3932
spec 4544 1 4545
= 4538 13
spec 3440 5 3441
refl 19
law 4549
subst 4547 18 3953 4548 4550
subst 4539 4540 31 4546 4551
= 1 4538
+ 4178 1
+ 99 25
= 4554 4555
= 4069 3974
all 4557
spec 23 17 757
spec 4558 5 4559
spec 4556 1 4560
subst 4553 19 20 4561 4550
subst 4537 19 31 4552 4562
gen 4563
gen 4564
gen 4565
mp 35 4535 4566
intro 4567
+ 17 13
+ 122 17
= 1 4570
spec 4558 1 4559
spec 3930 5 4572
refl 26
law 4574
subst 4571 26 4569 4573 4575
= 4536 100
refl 20
law 4578
subst 4577 8 13 3346 4579
subst 4537 4569 26 4576 4580
subst 4539 20 26 4581 4561
gen 4582
gen 4583
gen 4584
mp 30 4568 4585
intro 4586
+ 18 163
+ 17 3313
= 4588 4589
imp 21 4590
all 4591
+ 8 0
+ 5 904
= 4593 4594
ind 21
+ 18 0
= 4597 1
= 18 25
= 1 906
refl 904
law 4601
subst 4600 904 1 910 4602
refl 8
law 4604
subst 4599 1 904 4603 4605
add0 8
law 4607
subst 4598 8 4594 4606 4608
mp 4595 4596 4609
+ 4178 6
= 4611 1
s 19
s 4538
= 4614 1
s 20
s 4536
= 4617 1
+ 17 9
+ 99 4262
= 4620 100
= 1 3326
subst 4622 3313 9 4312 3393
refl 4619
law 4624
subst 4621 9 3313 4623 4625
= 1 4620
addS 17 8
law 4628
subst 4627 4619 4616 4629 4625
subst 4618 4619 4589 4626 4630
= 4614 163
refl 4613
law 4633
subst 4632 19 20 757 4634
subst 4615 4616 4589 4631 4635
addS 18 1
law 4637
subst 4612 4613 4589 4636 4638
intro 4639
gen 4640
mp 4592 4610 4641
gen 4642
gen 4643
mp 24 4587 4644
intro 4645
+ 163 5
= 3313 4647
imp 14 4648
all 4649
= 904 2
ind 14
+ 0 5
= 1 4653
refl 2
law 4655
subst 4654 2 1 4165 4656
subst 4143 1 2 4657 910
mp 4651 4652 4658
= 4262 1
s 13
+ 6 17
= 1 4662
spec 11 1 757
spec 10 5 4664
refl 4647
law 4666
subst 4663 4647 4661 4665 4667
= 4262 163
refl 9
law 4670
subst 4669 8 13 757 4671
subst 4660 4661 4647 4668 4672
subst 3327 9 4647 4673 4312
intro 4674
gen 4675
mp 4650 4659 4676
gen 4677
mp 16 4646 4678
intro 4679
+ 6 163
s 3313
= 4681 4682
imp 10 4683
all 4684
+ 163 0
= 4686 905
ind 10
+ 6 0
= 4689 1
subst 3277 1 904 4603 3302
add0 163
law 4692
subst 4690 163 905 4691 4693
mp 4687 4688 4694
+ 146 6
= 4696 1
s 7
s 3328
= 4699 1
s 9
s 4262
= 4702 163
refl 4701
law 4704
subst 4703 9 3313 4623 4705
= 4699 163
refl 4698
law 4708
subst 4707 7 9 757 4709
subst 4700 4701 4682 4706 4710
addS 6 1
law 4712
subst 4697 4698 4682 4711 4713
intro 4714
gen 4715
mp 4685 4695 4716
gen 4717
mp 12 4680 4718
intro 4719
+ 0 163
= 4721 163
imp 3 4722
all 4723
+ 0 0
= 4725 0
ind 3
add0 0
law 4728
mp 4726 4727 4729
+ 0 6
= 4731 1
s 2
s 4653
= 4734 163
refl 4733
law 4736
subst 4735 2 1 757 4737
addS 0 1
law 4739
subst 4732 4733 163 4738 4740
intro 4741
gen 4742
mp 4724 4730 4743
mp 4 4720 4744"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n3) + n5) = n2) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, ((((((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((n3 + n5) = n2)) → ((((∀ n9 : Nat, (((n2 + n9) = n3) → False)) → False) → (n5 = 0)) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n1))) → False)) → False) → (((∀ n9 : Nat, ((n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n6)) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ n2) + n9) = n3) → False)) → False) → (n7 = 0)) → ((((∀ n9 : Nat, (((n3 + n9) = n2) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n3 + n9) = n2) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n2) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n3) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n7) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n11) + n13) = n5) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, ((((Nat.succ (n12 * 0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n13 : Nat, ((n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * 0))) → False)) → False) → False)) → False))))) → (((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n4 = ((n6 * n7) * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n3) + n5) = n2)) → ((∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, ((((∃ n9 : Nat, ((n3 + n9) = n2)) → ((n3 + n5) = n2)) ∧ ((∃ n9 : Nat, ((n2 + n9) = n3)) → (n5 = 0))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n1)))) ∧ (∃ n9 : Nat, (n0 = ((n9 * (Nat.succ ((Nat.succ n3) * n1))) + n6)))) ∧ ((((∃ n9 : Nat, (((Nat.succ n2) + n9) = n3)) → (n7 = 0)) ∧ ((∃ n9 : Nat, ((n3 + n9) = n2)) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n3 + n9) = n2) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n2)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ n2) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n2) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n3)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n3) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n3) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n7) = n10))))))))))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ (Nat.succ 0)) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + (Nat.succ 0))))) ∧ ((∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n11) + n13) = n5)) → (((∃ n13 : Nat, (((Nat.succ n12) + n13) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) → ((∃ n13 : Nat, (((Nat.succ (n12 * 0)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n13 : Nat, (n9 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 * 0))))))))) ∧ ((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n5) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n5) * n10))) + n8)))))))) ∧ (n4 = ((n6 * n7) * n8)))))))))) → (n4 = 0)))))))) :=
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
