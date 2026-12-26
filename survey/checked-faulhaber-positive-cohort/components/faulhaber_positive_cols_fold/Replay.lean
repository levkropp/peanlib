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
  peanis_table% "v n4
s 0
v n0
+ 1 2
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
+ 11 2
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n2
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 4
+ 30 2
v n10
s 32
s 33
* 34 13
s 35
= 31 36
imp 37 6
all 38
imp 39 6
* 2 36
+ 41 4
= 20 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 40 47
imp 48 6
s 13
+ 50 2
v n11
s 52
= 51 53
imp 54 6
all 55
imp 56 6
s 20
+ 58 2
v n3
s 60
* 61 0
s 62
= 59 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 20
= 4 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
v n9
+ 60 77
s 78
+ 79 2
v n13
s 81
= 80 82
imp 83 6
all 84
imp 85 6
v n8
+ 87 2
v n18
s 89
= 88 90
imp 91 6
all 92
imp 93 6
v n7
+ 95 0
v n17
s 97
= 96 98
imp 94 99
+ 90 2
= 101 87
imp 102 6
all 103
imp 104 6
= 0 10
imp 105 106
imp 107 6
imp 100 108
imp 109 6
s 90
+ 111 2
= 112 87
imp 113 6
all 114
imp 115 6
= 60 10
imp 116 117
+ 52 60
v n21
s 120
= 119 121
s 11
+ 123 2
= 124 15
imp 125 6
all 126
imp 127 6
+ 21 11
= 20 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 128 134
imp 135 6
v n26
s 137
= 59 138
imp 139 6
all 140
imp 141 6
* 58 60
s 143
= 51 144
imp 145 6
all 146
imp 147 6
* 2 144
+ 149 13
= 0 150
imp 151 6
all 152
imp 153 6
imp 154 6
imp 148 155
imp 156 6
* 58 13
s 158
+ 159 2
s 58
* 161 60
s 162
= 160 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 158
= 0 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
imp 157 176
imp 142 177
all 178
all 179
v n24
s 181
s 182
* 183 13
s 184
= 31 185
imp 186 6
all 187
imp 188 6
* 2 185
+ 190 4
= 20 191
imp 192 6
all 193
imp 194 6
imp 195 6
imp 189 196
imp 197 6
imp 198 6
imp 180 199
imp 200 6
imp 201 6
imp 136 202
imp 203 6
imp 204 6
all 205
imp 206 6
imp 207 6
all 208
imp 209 6
v n16
= 59 211
imp 212 6
all 213
imp 214 6
imp 215 177
all 216
all 217
v n14
s 219
* 220 13
s 221
= 3 222
imp 223 6
all 224
imp 225 6
* 2 222
+ 227 0
= 20 228
imp 229 6
all 230
imp 231 6
imp 232 6
imp 226 233
imp 234 6
imp 235 6
imp 218 236
imp 237 6
imp 238 6
imp 136 239
imp 240 6
imp 241 6
all 242
imp 243 6
imp 244 6
all 245
imp 246 6
= 59 87
imp 248 6
all 249
imp 250 6
imp 251 177
all 252
all 253
+ 61 2
v n6
s 256
* 257 13
s 258
= 255 259
imp 260 6
all 261
imp 262 6
* 2 259
+ 264 60
= 20 265
imp 266 6
all 267
imp 268 6
imp 269 6
imp 263 270
imp 271 6
imp 272 6
imp 254 273
imp 274 6
imp 275 6
imp 136 276
imp 277 6
imp 278 6
all 279
imp 280 6
imp 281 6
all 282
imp 283 6
* 13 2
* 285 95
= 286 20
imp 287 6
imp 284 288
imp 289 6
imp 290 6
imp 247 291
imp 292 6
imp 293 6
imp 210 294
imp 295 6
imp 296 6
imp 122 297
imp 298 6
imp 299 6
all 300
imp 301 6
imp 302 6
all 303
imp 304 6
imp 305 6
all 306
imp 307 6
imp 308 6
all 309
imp 310 6
imp 94 311
imp 312 6
imp 118 313
imp 314 6
= 31 219
imp 316 6
all 317
imp 318 6
= 20 10
imp 319 320
+ 219 2
= 322 4
imp 323 6
all 324
imp 325 6
+ 97 60
= 327 87
= 59 81
imp 329 6
all 330
imp 331 6
imp 332 177
all 333
all 334
* 53 13
s 336
= 31 337
imp 338 6
all 339
imp 340 6
* 2 337
+ 342 4
= 20 343
imp 344 6
all 345
imp 346 6
imp 347 6
imp 341 348
imp 349 6
imp 350 6
imp 335 351
imp 352 6
imp 353 6
imp 136 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
v n22
= 59 363
imp 364 6
all 365
imp 366 6
imp 367 177
all 368
all 369
v n20
s 371
* 372 13
s 373
= 3 374
imp 375 6
all 376
imp 377 6
* 2 374
+ 379 0
= 20 380
imp 381 6
all 382
imp 383 6
imp 384 6
imp 378 385
imp 386 6
imp 387 6
imp 370 388
imp 389 6
imp 390 6
imp 136 391
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 6
all 397
imp 398 6
* 285 256
= 400 20
imp 401 6
imp 284 402
imp 403 6
imp 404 6
imp 399 405
imp 406 6
imp 407 6
imp 362 408
imp 409 6
imp 410 6
imp 328 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 416 6
all 417
imp 418 6
imp 419 6
all 420
imp 421 6
imp 422 6
all 423
imp 424 6
imp 326 425
imp 426 6
imp 321 427
imp 428 6
= 59 89
imp 430 6
all 431
imp 432 6
* 13 120
s 434
+ 435 2
= 436 163
imp 437 6
all 438
imp 439 6
+ 168 434
= 0 441
imp 442 6
all 443
imp 444 6
imp 445 6
imp 440 446
imp 447 6
imp 157 448
imp 433 449
all 450
all 451
s 211
* 453 13
s 454
= 3 455
imp 456 6
all 457
imp 458 6
* 2 455
+ 460 0
= 20 461
imp 462 6
all 463
imp 464 6
imp 465 6
imp 459 466
imp 467 6
imp 468 6
imp 452 469
imp 470 6
imp 471 6
imp 136 472
imp 473 6
imp 474 6
all 475
imp 476 6
imp 477 6
all 478
imp 479 6
s 87
* 481 120
s 482
= 51 483
imp 484 6
all 485
imp 486 6
* 2 483
+ 488 13
= 363 489
imp 490 6
all 491
imp 492 6
imp 493 6
imp 487 494
imp 495 6
* 60 20
* 497 13
* 498 2
= 4 499
imp 500 6
imp 496 501
imp 502 6
imp 503 6
imp 480 504
imp 505 6
imp 506 6
imp 429 507
imp 508 6
imp 509 6
imp 315 510
imp 511 6
imp 512 6
imp 110 513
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
imp 524 6
all 525
imp 526 6
imp 527 6
all 528
imp 529 6
imp 86 530
imp 86 6
= 2 10
imp 532 533
imp 534 6
imp 531 535
imp 536 6
+ 20 13
s 538
+ 539 2
s 61
* 541 0
s 542
= 540 543
imp 544 6
all 545
imp 546 6
* 2 543
+ 548 538
= 4 549
imp 550 6
all 551
imp 552 6
imp 553 6
imp 547 554
imp 555 6
imp 556 6
imp 537 557
imp 558 6
imp 559 6
imp 76 560
imp 561 6
imp 562 6
all 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 57 568
all 569
imp 570 6
imp 49 571
imp 572 6
imp 573 6
imp 29 574
imp 575 6
imp 576 6
all 577
imp 578 6
imp 579 6
all 580
imp 581 6
= 3 36
imp 583 6
all 584
imp 585 6
+ 41 0
= 20 587
imp 588 6
all 589
imp 590 6
imp 591 6
imp 586 592
imp 593 6
v n19
* 481 595
s 596
= 51 597
imp 598 6
all 599
imp 600 6
* 2 597
+ 602 13
= 371 603
imp 604 6
all 605
imp 606 6
imp 607 6
imp 601 608
imp 609 6
imp 610 501
imp 611 6
imp 612 6
imp 480 613
imp 614 6
imp 615 6
imp 429 616
imp 617 6
imp 618 6
imp 315 619
imp 620 6
imp 621 6
imp 110 622
imp 623 6
imp 624 6
all 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
all 637
imp 638 6
imp 86 639
imp 640 535
imp 641 6
imp 642 557
imp 643 6
imp 644 6
imp 76 645
imp 646 6
imp 647 6
all 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 57 653
all 654
imp 655 6
imp 594 656
imp 657 6
imp 658 6
imp 29 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
+ 33 2
= 668 256
imp 669 6
all 670
imp 671 6
= 13 10
imp 672 673
+ 256 2
= 675 32
imp 676 6
all 677
imp 678 6
+ 77 60
= 680 81
imp 433 177
all 682
all 683
= 31 455
imp 685 6
all 686
imp 687 6
+ 460 4
= 20 689
imp 690 6
all 691
imp 692 6
imp 693 6
imp 688 694
imp 695 6
imp 696 6
imp 684 697
imp 698 6
imp 699 6
imp 136 700
imp 701 6
imp 702 6
all 703
imp 704 6
imp 705 6
all 706
imp 707 6
= 59 219
imp 709 6
all 710
imp 711 6
imp 712 177
all 713
all 714
v n12
s 716
* 717 13
s 718
= 3 719
imp 720 6
all 721
imp 722 6
* 2 719
+ 724 0
= 20 725
imp 726 6
all 727
imp 728 6
imp 729 6
imp 723 730
imp 731 6
imp 732 6
imp 715 733
imp 734 6
imp 735 6
imp 136 736
imp 737 6
imp 738 6
all 739
imp 740 6
imp 741 6
all 742
imp 743 6
* 285 4
= 745 20
imp 746 6
imp 284 747
imp 748 6
imp 749 6
imp 744 750
imp 751 6
imp 752 6
imp 708 753
imp 754 6
imp 755 6
imp 681 756
imp 757 6
imp 758 6
all 759
imp 760 6
imp 761 6
all 762
imp 763 6
imp 764 6
all 765
imp 766 6
imp 767 6
all 768
imp 769 6
imp 679 770
imp 771 6
imp 674 772
imp 773 6
= 59 32
imp 775 6
all 776
imp 777 6
* 13 81
s 779
+ 780 2
= 781 163
imp 782 6
all 783
imp 784 6
+ 168 779
= 0 786
imp 787 6
all 788
imp 789 6
imp 790 6
imp 785 791
imp 792 6
imp 157 793
imp 778 794
all 795
all 796
* 481 13
s 798
= 255 799
imp 800 6
all 801
imp 802 6
* 2 799
+ 804 60
= 20 805
imp 806 6
all 807
imp 808 6
imp 809 6
imp 803 810
imp 811 6
imp 812 6
imp 797 813
imp 814 6
imp 815 6
imp 136 816
imp 817 6
imp 818 6
all 819
imp 820 6
imp 821 6
all 822
imp 823 6
= 20 285
imp 825 6
imp 824 826
imp 827 6
imp 828 6
imp 774 829
imp 830 6
imp 831 6
all 832
imp 833 6
imp 834 6
all 835
imp 836 6
s 95
* 838 4
* 839 2
+ 13 840
= 20 841
imp 837 842
imp 667 843
imp 582 844
imp 9 845
all 846
all 847
all 848
all 849
= 31 259
imp 851 6
all 852
imp 853 6
+ 264 4
= 20 855
imp 856 6
all 857
imp 858 6
imp 859 6
imp 854 860
imp 861 6
= 51 95
imp 863 6
all 864
imp 865 6
s 220
* 867 13
s 868
= 255 869
imp 870 6
all 871
imp 872 6
* 2 869
+ 874 60
= 20 875
imp 876 6
all 877
imp 878 6
imp 879 6
imp 873 880
imp 881 6
v n15
s 883
= 51 884
imp 885 6
all 886
imp 887 6
+ 60 87
s 889
+ 890 2
= 891 98
imp 892 6
all 893
imp 894 6
s 363
= 88 896
imp 897 6
all 898
imp 899 6
= 96 121
imp 900 901
+ 896 2
= 903 87
imp 904 6
all 905
imp 906 6
imp 907 106
imp 908 6
imp 902 909
imp 910 6
s 896
+ 912 2
= 913 87
imp 914 6
all 915
imp 916 6
imp 917 117
v n25
s 919
= 119 920
v n30
s 922
= 59 923
imp 924 6
all 925
imp 926 6
imp 927 177
all 928
all 929
v n28
s 931
s 932
* 933 13
s 934
= 31 935
imp 936 6
all 937
imp 938 6
* 2 935
+ 940 4
= 20 941
imp 942 6
all 943
imp 944 6
imp 945 6
imp 939 946
imp 947 6
imp 948 6
imp 930 949
imp 950 6
imp 951 6
imp 136 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 960 294
imp 961 6
imp 962 6
imp 921 963
imp 964 6
imp 965 6
all 966
imp 967 6
imp 968 6
all 969
imp 970 6
imp 971 6
all 972
imp 973 6
imp 974 6
all 975
imp 976 6
imp 900 977
imp 978 6
imp 918 979
imp 980 6
= 31 81
imp 982 6
all 983
imp 984 6
imp 985 320
+ 81 2
= 987 4
imp 988 6
all 989
imp 990 6
+ 211 60
= 992 87
= 59 120
imp 994 6
all 995
imp 996 6
imp 997 177
all 998
all 999
s 595
* 1001 13
s 1002
= 3 1003
imp 1004 6
all 1005
imp 1006 6
* 2 1003
+ 1008 0
= 20 1009
imp 1010 6
all 1011
imp 1012 6
imp 1013 6
imp 1007 1014
imp 1015 6
imp 1016 6
imp 1000 1017
imp 1018 6
imp 1019 6
imp 136 1020
imp 1021 6
imp 1022 6
all 1023
imp 1024 6
imp 1025 6
all 1026
imp 1027 6
imp 1028 405
imp 1029 6
imp 1030 6
imp 362 1031
imp 1032 6
imp 1033 6
imp 993 1034
imp 1035 6
imp 1036 6
all 1037
imp 1038 6
imp 1039 6
all 1040
imp 1041 6
imp 1042 6
all 1043
imp 1044 6
imp 1045 6
all 1046
imp 1047 6
imp 991 1048
imp 1049 6
imp 986 1050
imp 1051 6
= 59 97
imp 1053 6
all 1054
imp 1055 6
* 13 919
s 1057
+ 1058 2
= 1059 163
imp 1060 6
all 1061
imp 1062 6
+ 168 1057
= 0 1064
imp 1065 6
all 1066
imp 1067 6
imp 1068 6
imp 1063 1069
imp 1070 6
imp 157 1071
imp 1056 1072
all 1073
all 1074
* 884 13
s 1076
= 3 1077
imp 1078 6
all 1079
imp 1080 6
* 2 1077
+ 1082 0
= 20 1083
imp 1084 6
all 1085
imp 1086 6
imp 1087 6
imp 1081 1088
imp 1089 6
imp 1090 6
imp 1075 1091
imp 1092 6
imp 1093 6
imp 136 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
* 481 919
s 1103
= 51 1104
imp 1105 6
all 1106
imp 1107 6
* 2 1104
+ 1109 13
= 137 1110
imp 1111 6
all 1112
imp 1113 6
imp 1114 6
imp 1108 1115
imp 1116 6
imp 1117 501
imp 1118 6
imp 1119 6
imp 1102 1120
imp 1121 6
imp 1122 6
imp 1052 1123
imp 1124 6
imp 1125 6
imp 981 1126
imp 1127 6
imp 1128 6
imp 911 1129
imp 1130 6
imp 1131 6
all 1132
imp 1133 6
imp 1134 6
all 1135
imp 1136 6
imp 1137 6
all 1138
imp 1139 6
imp 1140 6
all 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 895 1146
imp 895 6
imp 1148 533
imp 1149 6
imp 1147 1150
imp 1151 6
imp 1152 557
imp 1153 6
imp 1154 6
imp 76 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
imp 888 1163
all 1164
imp 1165 6
imp 882 1166
imp 1167 6
imp 1168 6
imp 29 1169
imp 1170 6
imp 1171 6
all 1172
imp 1173 6
imp 1174 6
all 1175
imp 1176 6
imp 1177 557
imp 1178 6
imp 1179 6
imp 76 1180
imp 1181 6
imp 1182 6
all 1183
imp 1184 6
imp 1185 6
all 1186
imp 1187 6
imp 866 1188
all 1189
imp 1190 6
imp 862 1191
imp 1192 6
imp 1193 6
imp 29 1194
imp 1195 6
imp 1196 6
all 1197
imp 1198 6
imp 1199 6
all 1200
imp 1201 6
= 3 259
imp 1203 6
all 1204
imp 1205 6
+ 264 0
= 20 1207
imp 1208 6
all 1209
imp 1210 6
imp 1211 6
imp 1206 1212
imp 1213 6
v n23
* 481 1215
s 1216
= 51 1217
imp 1218 6
all 1219
imp 1220 6
* 2 1217
+ 1222 13
= 181 1223
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
imp 1221 1228
imp 1229 6
imp 1230 501
imp 1231 6
imp 1232 6
imp 1102 1233
imp 1234 6
imp 1235 6
imp 1052 1236
imp 1237 6
imp 1238 6
imp 981 1239
imp 1240 6
imp 1241 6
imp 911 1242
imp 1243 6
imp 1244 6
all 1245
imp 1246 6
imp 1247 6
all 1248
imp 1249 6
imp 1250 6
all 1251
imp 1252 6
imp 1253 6
all 1254
imp 1255 6
imp 1256 6
all 1257
imp 1258 6
imp 895 1259
imp 1260 1150
imp 1261 6
imp 1262 557
imp 1263 6
imp 1264 6
imp 76 1265
imp 1266 6
imp 1267 6
all 1268
imp 1269 6
imp 1270 6
all 1271
imp 1272 6
imp 888 1273
all 1274
imp 1275 6
imp 882 1276
imp 1277 6
imp 1278 6
imp 29 1279
imp 1280 6
imp 1281 6
all 1282
imp 1283 6
imp 1284 6
all 1285
imp 1286 6
imp 1287 557
imp 1288 6
imp 1289 6
imp 76 1290
imp 1291 6
imp 1292 6
all 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
imp 866 1298
all 1299
imp 1300 6
imp 1214 1301
imp 1302 6
imp 1303 6
imp 29 1304
imp 1305 6
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
all 1310
imp 1311 6
+ 220 2
= 1313 4
imp 1314 6
all 1315
imp 1316 6
imp 1317 673
+ 4 2
= 1319 219
imp 1320 6
all 1321
imp 1322 6
+ 87 60
= 1324 97
= 31 374
imp 1326 6
all 1327
imp 1328 6
+ 379 4
= 20 1330
imp 1331 6
all 1332
imp 1333 6
imp 1334 6
imp 1329 1335
imp 1336 6
imp 1337 6
imp 370 1338
imp 1339 6
imp 1340 6
imp 136 1341
imp 1342 6
imp 1343 6
all 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
= 3 337
imp 1350 6
all 1351
imp 1352 6
+ 342 0
= 20 1354
imp 1355 6
all 1356
imp 1357 6
imp 1358 6
imp 1353 1359
imp 1360 6
imp 1361 6
imp 335 1362
imp 1363 6
imp 1364 6
imp 136 1365
imp 1366 6
imp 1367 6
all 1368
imp 1369 6
imp 1370 6
all 1371
imp 1372 6
imp 1373 750
imp 1374 6
imp 1375 6
imp 1349 1376
imp 1377 6
imp 1378 6
imp 1325 1379
imp 1380 6
imp 1381 6
all 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 1387 6
all 1388
imp 1389 6
imp 1390 6
all 1391
imp 1392 6
imp 1323 1393
imp 1394 6
imp 1318 1395
imp 1396 6
= 59 77
imp 1398 6
all 1399
imp 1400 6
* 13 97
s 1402
+ 1403 2
= 1404 163
imp 1405 6
all 1406
imp 1407 6
+ 168 1402
= 0 1409
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
imp 1408 1414
imp 1415 6
imp 157 1416
imp 1401 1417
all 1418
all 1419
* 838 13
s 1421
= 255 1422
imp 1423 6
all 1424
imp 1425 6
* 2 1422
+ 1427 60
= 20 1428
imp 1429 6
all 1430
imp 1431 6
imp 1432 6
imp 1426 1433
imp 1434 6
imp 1435 6
imp 1420 1436
imp 1437 6
imp 1438 6
imp 136 1439
imp 1440 6
imp 1441 6
all 1442
imp 1443 6
imp 1444 6
all 1445
imp 1446 6
imp 1447 826
imp 1448 6
imp 1449 6
imp 1397 1450
imp 1451 6
imp 1452 6
all 1453
imp 1454 6
imp 1455 6
all 1456
imp 1457 6
imp 1458 557
imp 1459 6
imp 1460 6
imp 76 1461
imp 1462 6
imp 1463 6
all 1464
imp 1465 6
imp 1466 6
all 1467
imp 1468 6
imp 866 1469
all 1470
imp 1471 6
imp 272 1472
imp 1473 6
imp 1474 6
imp 29 1475
imp 1476 6
imp 1477 6
all 1478
imp 1479 6
imp 1480 6
all 1481
imp 1482 6
* 257 0
* 1484 2
+ 13 1485
= 20 1486
imp 1483 1487
imp 1312 1488
imp 1202 1489
all 1490
all 1491
all 1492
imp 850 1493
all 1494
all 1495
all 1496
all 1497
all 1498
all 1499
all 1500
all 1501"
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
* 66 1
* 17 56
= 79 80
all 81
all 82
all 83
= 8 5
bot
imp 85 86
all 87
imp 88 86
all 89
= 2 5
imp 91 86
all 92
imp 93 86
all 94
= 8 6
imp 96 86
all 97
imp 98 86
all 99
= 5 1
= 25 5
imp 102 86
all 103
imp 104 86
imp 101 105
all 106
all 107
v n3
+ 109 1
= 110 17
imp 111 86
all 112
imp 113 86
= 110 5
imp 115 86
all 116
imp 117 86
imp 105 118
imp 114 119
all 120
all 121
all 122
v n4
+ 124 1
= 125 109
imp 126 86
all 127
imp 128 86
+ 124 17
+ 130 1
+ 109 5
= 131 132
imp 133 86
all 134
imp 135 86
imp 105 136
imp 129 137
all 138
all 139
all 140
all 141
* 124 17
+ 143 1
* 109 5
= 144 145
imp 146 86
all 147
imp 148 86
imp 105 149
imp 129 150
all 151
all 152
all 153
all 154
s 17
+ 156 1
= 157 6
imp 158 86
all 159
imp 160 86
imp 105 161
all 162
all 163
= 7 5
imp 165 86
all 166
imp 167 86
imp 168 86
all 169
= 1 0
imp 171 86
s 1
= 5 173
imp 174 86
all 175
imp 176 86
imp 172 177
all 178
imp 105 86
= 8 17
imp 181 86
all 182
imp 183 86
imp 180 184
all 185
all 186
imp 101 86
= 157 5
imp 189 86
all 190
imp 191 86
imp 188 192
imp 105 193
all 194
all 195
imp 184 101
imp 105 197
all 198
all 199
= 7 17
imp 201 86
all 202
imp 203 86
imp 180 204
all 205
all 206
s 124
+ 208 1
v n5
s 210
= 209 211
imp 212 86
all 213
imp 214 86
* 208 5
+ 216 109
= 217 210
* 208 1
+ 219 17
= 220 210
imp 221 184
imp 218 222
imp 215 223
all 224
all 225
all 226
all 227
all 228
all 229
s 109
= 157 231
imp 232 86
all 233
imp 234 86
* 231 1
+ 236 17
= 237 124
imp 238 86
all 239
imp 240 86
imp 241 86
imp 235 242
imp 243 86
= 7 231
imp 245 86
all 246
imp 247 86
+ 236 5
= 249 124
imp 250 86
all 251
imp 252 86
imp 253 86
imp 248 254
imp 255 86
imp 256 101
imp 244 257
all 258
all 259
all 260
all 261
* 156 109
s 263
= 7 264
imp 265 86
all 266
imp 267 86
* 1 264
+ 269 5
= 124 270
imp 271 86
all 272
imp 273 86
imp 274 86
imp 268 275
imp 276 86
* 264 1
+ 278 5
= 279 124
imp 280 86
all 281
imp 282 86
imp 283 86
imp 268 284
imp 285 86
imp 277 286
all 287
all 288
all 289
all 290
* 231 124
s 292
= 157 293
imp 294 86
all 295
imp 296 86
* 1 293
+ 298 17
= 210 299
imp 300 86
all 301
imp 302 86
imp 303 86
imp 297 304
imp 305 86
= 7 293
imp 307 86
all 308
imp 309 86
+ 298 5
= 210 311
imp 312 86
all 313
imp 314 86
imp 315 86
imp 310 316
imp 317 86
imp 318 101
imp 306 319
all 320
all 321
all 322
all 323
all 324
+ 51 1
* 51 5
s 327
= 326 328
imp 329 86
all 330
imp 331 86
* 1 328
+ 333 0
= 17 334
imp 335 86
all 336
imp 337 86
imp 338 86
imp 332 339
imp 340 86
+ 231 1
= 342 328
imp 343 86
all 344
imp 345 86
+ 333 109
= 17 347
imp 348 86
all 349
imp 350 86
imp 351 86
imp 346 352
imp 353 86
= 7 0
imp 355 86
all 356
imp 357 86
v n9
s 359
* 360 5
s 361
= 342 362
imp 363 86
all 364
imp 365 86
* 1 362
+ 367 109
= 17 368
imp 369 86
all 370
imp 371 86
imp 372 86
imp 366 373
imp 374 86
v n10
= 7 376
imp 377 86
all 378
imp 379 86
v n8
+ 109 381
s 382
+ 383 1
v n14
= 384 385
imp 386 86
all 387
imp 388 86
+ 381 1
v n19
= 390 391
imp 392 86
all 393
imp 394 86
v n7
+ 396 124
v n18
= 397 398
imp 395 399
+ 391 1
= 401 381
imp 402 86
all 403
imp 404 86
= 124 0
imp 405 406
imp 407 86
imp 400 408
imp 409 86
s 391
+ 411 1
= 412 381
imp 413 86
all 414
imp 415 86
= 109 0
imp 416 417
v n11
+ 419 109
v n22
= 420 421
s 51
+ 423 1
= 424 328
imp 425 86
all 426
imp 427 86
+ 333 51
= 17 429
imp 430 86
all 431
imp 432 86
imp 433 86
imp 428 434
imp 435 86
v n27
= 157 437
imp 438 86
all 439
imp 440 86
* 156 5
s 442
+ 443 1
s 156
* 445 109
s 446
= 444 447
imp 448 86
all 449
imp 450 86
* 1 447
+ 452 442
= 124 453
imp 454 86
all 455
imp 456 86
imp 457 86
imp 451 458
imp 459 86
imp 277 460
imp 441 461
all 462
all 463
+ 211 1
v n25
s 466
* 467 5
s 468
= 465 469
imp 470 86
all 471
imp 472 86
* 1 469
+ 474 210
= 17 475
imp 476 86
all 477
imp 478 86
imp 479 86
imp 473 480
imp 481 86
imp 482 86
imp 464 483
imp 484 86
imp 485 86
imp 436 486
imp 487 86
imp 488 86
all 489
imp 490 86
imp 491 86
all 492
imp 493 86
v n16
= 157 495
imp 496 86
all 497
imp 498 86
imp 499 461
all 500
all 501
s 385
* 503 5
s 504
= 209 505
imp 506 86
all 507
imp 508 86
* 1 505
+ 510 124
= 17 511
imp 512 86
all 513
imp 514 86
imp 515 86
imp 509 516
imp 517 86
imp 518 86
imp 502 519
imp 520 86
imp 521 86
imp 436 522
imp 523 86
imp 524 86
all 525
imp 526 86
imp 527 86
all 528
imp 529 86
= 157 381
imp 531 86
all 532
imp 533 86
imp 534 461
all 535
all 536
v n6
s 538
* 539 5
s 540
= 342 541
imp 542 86
all 543
imp 544 86
* 1 541
+ 546 109
= 17 547
imp 548 86
all 549
imp 550 86
imp 551 86
imp 545 552
imp 553 86
imp 554 86
imp 537 555
imp 556 86
imp 557 86
imp 436 558
imp 559 86
imp 560 86
all 561
imp 562 86
imp 563 86
all 564
imp 565 86
* 56 396
= 567 17
imp 568 86
imp 566 569
imp 570 86
imp 571 86
imp 530 572
imp 573 86
imp 574 86
imp 494 575
imp 576 86
imp 577 86
imp 422 578
imp 579 86
imp 580 86
all 581
imp 582 86
imp 583 86
all 584
imp 585 86
imp 586 86
all 587
imp 588 86
imp 589 86
all 590
imp 591 86
imp 395 592
imp 593 86
imp 418 594
imp 595 86
v n13
= 465 597
imp 598 86
all 599
imp 600 86
= 17 0
imp 601 602
+ 597 1
= 604 210
imp 605 86
all 606
imp 607 86
+ 495 109
= 609 381
= 157 597
imp 611 86
all 612
imp 613 86
imp 614 461
all 615
all 616
s 419
* 618 5
s 619
= 465 620
imp 621 86
all 622
imp 623 86
* 1 620
+ 625 210
= 17 626
imp 627 86
all 628
imp 629 86
imp 630 86
imp 624 631
imp 632 86
imp 633 86
imp 617 634
imp 635 86
imp 636 86
imp 436 637
imp 638 86
imp 639 86
all 640
imp 641 86
imp 642 86
all 643
imp 644 86
v n21
= 157 646
imp 647 86
all 648
imp 649 86
imp 650 461
all 651
all 652
* 411 5
s 654
= 209 655
imp 656 86
all 657
imp 658 86
* 1 655
+ 660 124
= 17 661
imp 662 86
all 663
imp 664 86
imp 665 86
imp 659 666
imp 667 86
imp 668 86
imp 653 669
imp 670 86
imp 671 86
imp 436 672
imp 673 86
imp 674 86
all 675
imp 676 86
imp 677 86
all 678
imp 679 86
* 56 538
= 681 17
imp 682 86
imp 566 683
imp 684 86
imp 685 86
imp 680 686
imp 687 86
imp 688 86
imp 645 689
imp 690 86
imp 691 86
imp 610 692
imp 693 86
imp 694 86
all 695
imp 696 86
imp 697 86
all 698
imp 699 86
imp 700 86
all 701
imp 702 86
imp 703 86
all 704
imp 705 86
imp 608 706
imp 707 86
imp 603 708
imp 709 86
v n17
= 157 711
imp 712 86
all 713
imp 714 86
* 5 421
s 716
+ 717 1
= 718 447
imp 719 86
all 720
imp 721 86
+ 452 716
= 124 723
imp 724 86
all 725
imp 726 86
imp 727 86
imp 722 728
imp 729 86
imp 277 730
imp 715 731
all 732
all 733
v n15
s 735
* 736 5
s 737
= 209 738
imp 739 86
all 740
imp 741 86
* 1 738
+ 743 124
= 17 744
imp 745 86
all 746
imp 747 86
imp 748 86
imp 742 749
imp 750 86
imp 751 86
imp 734 752
imp 753 86
imp 754 86
imp 436 755
imp 756 86
imp 757 86
all 758
imp 759 86
imp 760 86
all 761
imp 762 86
s 381
v n20
* 764 765
s 766
= 7 767
imp 768 86
all 769
imp 770 86
* 1 767
+ 772 5
= 646 773
imp 774 86
all 775
imp 776 86
imp 777 86
imp 771 778
imp 779 86
* 109 17
* 781 5
* 782 1
= 210 783
imp 784 86
imp 780 785
imp 786 86
imp 787 86
imp 763 788
imp 789 86
imp 790 86
imp 710 791
imp 792 86
imp 793 86
imp 596 794
imp 795 86
imp 796 86
imp 410 797
imp 798 86
imp 799 86
all 800
imp 801 86
imp 802 86
all 803
imp 804 86
imp 805 86
all 806
imp 807 86
imp 808 86
all 809
imp 810 86
imp 811 86
all 812
imp 813 86
imp 389 814
imp 389 86
imp 816 171
imp 817 86
imp 815 818
imp 819 86
s 18
+ 821 1
s 231
* 823 124
s 824
= 822 825
imp 826 86
all 827
imp 828 86
* 1 825
+ 830 18
= 210 831
imp 832 86
all 833
imp 834 86
imp 835 86
imp 829 836
imp 837 86
imp 838 86
imp 820 839
imp 840 86
imp 841 86
imp 306 842
imp 843 86
imp 844 86
all 845
imp 846 86
imp 847 86
all 848
imp 849 86
imp 380 850
all 851
imp 852 86
imp 375 853
imp 854 86
imp 855 86
imp 341 856
imp 857 86
imp 858 86
all 859
imp 860 86
imp 861 86
all 862
imp 863 86
imp 864 839
imp 865 86
imp 866 86
imp 306 867
imp 868 86
imp 869 86
all 870
imp 871 86
imp 872 86
all 873
imp 874 86
imp 358 875
all 876
imp 877 86
imp 354 878
imp 879 86
imp 880 86
imp 341 881
imp 882 86
imp 883 86
all 884
imp 885 86
imp 886 86
all 887
imp 888 86
imp 889 171
all 890
all 891
all 892
all 893
all 894
all 895
s 376
+ 897 1
= 898 210
imp 899 86
all 900
imp 901 86
= 5 0
imp 902 903
+ 210 1
= 905 376
imp 906 86
all 907
imp 908 86
+ 381 109
= 910 597
= 157 398
imp 912 86
all 913
imp 914 86
imp 915 461
all 916
all 917
s 495
* 919 5
s 920
= 465 921
imp 922 86
all 923
imp 924 86
* 1 921
+ 926 210
= 17 927
imp 928 86
all 929
imp 930 86
imp 931 86
imp 925 932
imp 933 86
imp 934 86
imp 918 935
imp 936 86
imp 937 86
imp 436 938
imp 939 86
imp 940 86
all 941
imp 942 86
imp 943 86
all 944
imp 945 86
= 209 620
imp 947 86
all 948
imp 949 86
+ 625 124
= 17 951
imp 952 86
all 953
imp 954 86
imp 955 86
imp 950 956
imp 957 86
imp 958 86
imp 617 959
imp 960 86
imp 961 86
imp 436 962
imp 963 86
imp 964 86
all 965
imp 966 86
imp 967 86
all 968
imp 969 86
* 56 210
= 971 17
imp 972 86
imp 566 973
imp 974 86
imp 975 86
imp 970 976
imp 977 86
imp 978 86
imp 946 979
imp 980 86
imp 981 86
imp 911 982
imp 983 86
imp 984 86
all 985
imp 986 86
imp 987 86
all 988
imp 989 86
imp 990 86
all 991
imp 992 86
imp 993 86
all 994
imp 995 86
imp 909 996
imp 997 86
imp 904 998
imp 999 86
= 157 359
imp 1001 86
all 1002
imp 1003 86
* 5 597
s 1005
+ 1006 1
= 1007 447
imp 1008 86
all 1009
imp 1010 86
+ 452 1005
= 124 1012
imp 1013 86
all 1014
imp 1015 86
imp 1016 86
imp 1011 1017
imp 1018 86
imp 277 1019
imp 1004 1020
all 1021
all 1022
s 396
* 1024 5
s 1025
= 342 1026
imp 1027 86
all 1028
imp 1029 86
* 1 1026
+ 1031 109
= 17 1032
imp 1033 86
all 1034
imp 1035 86
imp 1036 86
imp 1030 1037
imp 1038 86
imp 1039 86
imp 1023 1040
imp 1041 86
imp 1042 86
imp 436 1043
imp 1044 86
imp 1045 86
all 1046
imp 1047 86
imp 1048 86
all 1049
imp 1050 86
= 17 56
imp 1052 86
imp 1051 1053
imp 1054 86
imp 1055 86
imp 1000 1056
imp 1057 86
imp 1058 86
all 1059
imp 1060 86
imp 1061 86
all 1062
imp 1063 86
imp 1064 839
imp 1065 86
imp 1066 86
imp 306 1067
imp 1068 86
imp 1069 86
all 1070
imp 1071 86
imp 1072 86
all 1073
imp 1074 86
imp 358 1075
all 1076
imp 1077 86
imp 354 1078
imp 1079 86
imp 1080 86
imp 341 1081
imp 1082 86
imp 1083 86
all 1084
imp 1085 86
imp 1086 86
all 1087
imp 1088 86
imp 1089 171
all 1090
all 1091
all 1092
s 208
* 1094 5
s 1095
= 342 1096
imp 1097 86
all 1098
imp 1099 86
* 1 1096
+ 1101 109
= 17 1102
imp 1103 86
all 1104
imp 1105 86
imp 1106 86
imp 1100 1107
imp 1108 86
= 7 211
imp 1110 86
all 1111
imp 1112 86
* 897 5
s 1114
= 342 1115
imp 1116 86
all 1117
imp 1118 86
* 1 1115
+ 1120 109
= 17 1121
imp 1122 86
all 1123
imp 1124 86
imp 1125 86
imp 1119 1126
imp 1127 86
= 7 419
imp 1129 86
all 1130
imp 1131 86
= 384 735
imp 1133 86
all 1134
imp 1135 86
= 390 765
imp 1137 86
all 1138
imp 1139 86
= 397 391
imp 1140 1141
+ 765 1
= 1143 381
imp 1144 86
all 1145
imp 1146 86
imp 1147 406
imp 1148 86
imp 1142 1149
imp 1150 86
s 765
+ 1152 1
= 1153 381
imp 1154 86
all 1155
imp 1156 86
imp 1157 417
v n23
= 420 1159
v n28
= 157 1161
imp 1162 86
all 1163
imp 1164 86
imp 1165 461
all 1166
all 1167
v n26
s 1169
* 1170 5
s 1171
= 465 1172
imp 1173 86
all 1174
imp 1175 86
* 1 1172
+ 1177 210
= 17 1178
imp 1179 86
all 1180
imp 1181 86
imp 1182 86
imp 1176 1183
imp 1184 86
imp 1185 86
imp 1168 1186
imp 1187 86
imp 1188 86
imp 436 1189
imp 1190 86
imp 1191 86
all 1192
imp 1193 86
imp 1194 86
all 1195
imp 1196 86
imp 1197 575
imp 1198 86
imp 1199 86
imp 1160 1200
imp 1201 86
imp 1202 86
all 1203
imp 1204 86
imp 1205 86
all 1206
imp 1207 86
imp 1208 86
all 1209
imp 1210 86
imp 1211 86
all 1212
imp 1213 86
imp 1140 1214
imp 1215 86
imp 1158 1216
imp 1217 86
* 5 1159
s 1219
+ 1220 1
= 1221 447
imp 1222 86
all 1223
imp 1224 86
+ 452 1219
= 124 1226
imp 1227 86
all 1228
imp 1229 86
imp 1230 86
imp 1225 1231
imp 1232 86
imp 277 1233
imp 715 1234
all 1235
all 1236
imp 1237 752
imp 1238 86
imp 1239 86
imp 436 1240
imp 1241 86
imp 1242 86
all 1243
imp 1244 86
imp 1245 86
all 1246
imp 1247 86
* 764 646
s 1249
= 7 1250
imp 1251 86
all 1252
imp 1253 86
* 1 1250
+ 1255 5
= 421 1256
imp 1257 86
all 1258
imp 1259 86
imp 1260 86
imp 1254 1261
imp 1262 86
imp 1263 785
imp 1264 86
imp 1265 86
imp 1248 1266
imp 1267 86
imp 1268 86
imp 710 1269
imp 1270 86
imp 1271 86
imp 1218 1272
imp 1273 86
imp 1274 86
imp 1151 1275
imp 1276 86
imp 1277 86
all 1278
imp 1279 86
imp 1280 86
all 1281
imp 1282 86
imp 1283 86
all 1284
imp 1285 86
imp 1286 86
all 1287
imp 1288 86
imp 1289 86
all 1290
imp 1291 86
imp 1136 1292
imp 1136 86
imp 1294 171
imp 1295 86
imp 1293 1296
imp 1297 86
imp 1298 839
imp 1299 86
imp 1300 86
imp 306 1301
imp 1302 86
imp 1303 86
all 1304
imp 1305 86
imp 1306 86
all 1307
imp 1308 86
imp 1132 1309
all 1310
imp 1311 86
imp 1128 1312
imp 1313 86
imp 1314 86
imp 341 1315
imp 1316 86
imp 1317 86
all 1318
imp 1319 86
imp 1320 86
all 1321
imp 1322 86
imp 1323 839
imp 1324 86
imp 1325 86
imp 306 1326
imp 1327 86
imp 1328 86
all 1329
imp 1330 86
imp 1331 86
all 1332
imp 1333 86
imp 1113 1334
all 1335
imp 1336 86
imp 1109 1337
imp 1338 86
imp 1339 86
imp 341 1340
imp 1341 86
imp 1342 86
all 1343
imp 1344 86
imp 1345 86
all 1346
imp 1347 86
= 209 541
imp 1349 86
all 1350
imp 1351 86
+ 546 124
= 17 1353
imp 1354 86
all 1355
imp 1356 86
imp 1357 86
imp 1352 1358
imp 1359 86
= 7 396
imp 1361 86
all 1362
imp 1363 86
v n12
s 1365
* 1366 5
s 1367
= 342 1368
imp 1369 86
all 1370
imp 1371 86
* 1 1368
+ 1373 109
= 17 1374
imp 1375 86
all 1376
imp 1377 86
imp 1378 86
imp 1372 1379
imp 1380 86
= 7 597
imp 1382 86
all 1383
imp 1384 86
= 384 711
imp 1386 86
all 1387
imp 1388 86
= 390 421
imp 1390 86
all 1391
imp 1392 86
= 397 646
imp 1393 1394
+ 421 1
= 1396 381
imp 1397 86
all 1398
imp 1399 86
imp 1400 406
imp 1401 86
imp 1395 1402
imp 1403 86
s 421
+ 1405 1
= 1406 381
imp 1407 86
all 1408
imp 1409 86
imp 1410 417
= 420 466
v n30
= 157 1413
imp 1414 86
all 1415
imp 1416 86
imp 1417 461
all 1418
all 1419
s 1161
* 1421 5
s 1422
= 465 1423
imp 1424 86
all 1425
imp 1426 86
* 1 1423
+ 1428 210
= 17 1429
imp 1430 86
all 1431
imp 1432 86
imp 1433 86
imp 1427 1434
imp 1435 86
imp 1436 86
imp 1420 1437
imp 1438 86
imp 1439 86
imp 436 1440
imp 1441 86
imp 1442 86
all 1443
imp 1444 86
imp 1445 86
all 1446
imp 1447 86
imp 1448 575
imp 1449 86
imp 1450 86
imp 1412 1451
imp 1452 86
imp 1453 86
all 1454
imp 1455 86
imp 1456 86
all 1457
imp 1458 86
imp 1459 86
all 1460
imp 1461 86
imp 1462 86
all 1463
imp 1464 86
imp 1393 1465
imp 1466 86
imp 1411 1467
imp 1468 86
* 5 466
s 1470
+ 1471 1
= 1472 447
imp 1473 86
all 1474
imp 1475 86
+ 452 1470
= 124 1477
imp 1478 86
all 1479
imp 1480 86
imp 1481 86
imp 1476 1482
imp 1483 86
imp 277 1484
imp 715 1485
all 1486
all 1487
imp 1488 752
imp 1489 86
imp 1490 86
imp 436 1491
imp 1492 86
imp 1493 86
all 1494
imp 1495 86
imp 1496 86
all 1497
imp 1498 86
* 764 1159
s 1500
= 7 1501
imp 1502 86
all 1503
imp 1504 86
v n24
* 1 1501
+ 1507 5
= 1506 1508
imp 1509 86
all 1510
imp 1511 86
imp 1512 86
imp 1505 1513
imp 1514 86
imp 1515 785
imp 1516 86
imp 1517 86
imp 1499 1518
imp 1519 86
imp 1520 86
imp 710 1521
imp 1522 86
imp 1523 86
imp 1469 1524
imp 1525 86
imp 1526 86
imp 1404 1527
imp 1528 86
imp 1529 86
all 1530
imp 1531 86
imp 1532 86
all 1533
imp 1534 86
imp 1535 86
all 1536
imp 1537 86
imp 1538 86
all 1539
imp 1540 86
imp 1541 86
all 1542
imp 1543 86
imp 1389 1544
imp 1389 86
imp 1546 171
imp 1547 86
imp 1545 1548
imp 1549 86
imp 1550 839
imp 1551 86
imp 1552 86
imp 306 1553
imp 1554 86
imp 1555 86
all 1556
imp 1557 86
imp 1558 86
all 1559
imp 1560 86
imp 1385 1561
all 1562
imp 1563 86
imp 1381 1564
imp 1565 86
imp 1566 86
imp 341 1567
imp 1568 86
imp 1569 86
all 1570
imp 1571 86
imp 1572 86
all 1573
imp 1574 86
imp 1575 839
imp 1576 86
imp 1577 86
imp 306 1578
imp 1579 86
imp 1580 86
all 1581
imp 1582 86
imp 1583 86
all 1584
imp 1585 86
imp 1364 1586
all 1587
imp 1588 86
imp 1360 1589
imp 1590 86
imp 1591 86
imp 341 1592
imp 1593 86
imp 1594 86
all 1595
imp 1596 86
imp 1597 86
all 1598
imp 1599 86
= 7 381
imp 1601 86
all 1602
imp 1603 86
+ 109 359
s 1605
+ 1606 1
= 1607 1365
imp 1608 86
all 1609
imp 1610 86
= 390 711
imp 1612 86
all 1613
imp 1614 86
= 397 495
imp 1615 1616
+ 711 1
= 1618 381
imp 1619 86
all 1620
imp 1621 86
imp 1622 406
imp 1623 86
imp 1617 1624
imp 1625 86
s 711
+ 1627 1
= 1628 381
imp 1629 86
all 1630
imp 1631 86
imp 1632 417
= 420 765
= 157 466
imp 1635 86
all 1636
imp 1637 86
imp 1638 461
all 1639
all 1640
s 1159
* 1642 5
s 1643
= 465 1644
imp 1645 86
all 1646
imp 1647 86
* 1 1644
+ 1649 210
= 17 1650
imp 1651 86
all 1652
imp 1653 86
imp 1654 86
imp 1648 1655
imp 1656 86
imp 1657 86
imp 1641 1658
imp 1659 86
imp 1660 86
imp 436 1661
imp 1662 86
imp 1663 86
all 1664
imp 1665 86
imp 1666 86
all 1667
imp 1668 86
imp 1669 575
imp 1670 86
imp 1671 86
imp 1634 1672
imp 1673 86
imp 1674 86
all 1675
imp 1676 86
imp 1677 86
all 1678
imp 1679 86
imp 1680 86
all 1681
imp 1682 86
imp 1683 86
all 1684
imp 1685 86
imp 1615 1686
imp 1687 86
imp 1633 1688
imp 1689 86
= 465 385
imp 1691 86
all 1692
imp 1693 86
imp 1694 602
+ 385 1
= 1696 210
imp 1697 86
all 1698
imp 1699 86
+ 711 109
= 1701 381
= 157 421
imp 1703 86
all 1704
imp 1705 86
imp 1706 461
all 1707
all 1708
* 1152 5
s 1710
= 209 1711
imp 1712 86
all 1713
imp 1714 86
* 1 1711
+ 1716 124
= 17 1717
imp 1718 86
all 1719
imp 1720 86
imp 1721 86
imp 1715 1722
imp 1723 86
imp 1724 86
imp 1709 1725
imp 1726 86
imp 1727 86
imp 436 1728
imp 1729 86
imp 1730 86
all 1731
imp 1732 86
imp 1733 86
all 1734
imp 1735 86
imp 1736 686
imp 1737 86
imp 1738 86
imp 645 1739
imp 1740 86
imp 1741 86
imp 1702 1742
imp 1743 86
imp 1744 86
all 1745
imp 1746 86
imp 1747 86
all 1748
imp 1749 86
imp 1750 86
all 1751
imp 1752 86
imp 1753 86
all 1754
imp 1755 86
imp 1700 1756
imp 1757 86
imp 1695 1758
imp 1759 86
* 5 765
s 1761
+ 1762 1
= 1763 447
imp 1764 86
all 1765
imp 1766 86
+ 452 1761
= 124 1768
imp 1769 86
all 1770
imp 1771 86
imp 1772 86
imp 1767 1773
imp 1774 86
imp 277 1775
imp 915 1776
all 1777
all 1778
= 209 921
imp 1780 86
all 1781
imp 1782 86
+ 926 124
= 17 1784
imp 1785 86
all 1786
imp 1787 86
imp 1788 86
imp 1783 1789
imp 1790 86
imp 1791 86
imp 1779 1792
imp 1793 86
imp 1794 86
imp 436 1795
imp 1796 86
imp 1797 86
all 1798
imp 1799 86
imp 1800 86
all 1801
imp 1802 86
* 764 398
s 1804
= 7 1805
imp 1806 86
all 1807
imp 1808 86
* 1 1805
+ 1810 5
= 391 1811
imp 1812 86
all 1813
imp 1814 86
imp 1815 86
imp 1809 1816
imp 1817 86
imp 1818 785
imp 1819 86
imp 1820 86
imp 1803 1821
imp 1822 86
imp 1823 86
imp 1760 1824
imp 1825 86
imp 1826 86
imp 1690 1827
imp 1828 86
imp 1829 86
imp 1626 1830
imp 1831 86
imp 1832 86
all 1833
imp 1834 86
imp 1835 86
all 1836
imp 1837 86
imp 1838 86
all 1839
imp 1840 86
imp 1841 86
all 1842
imp 1843 86
imp 1844 86
all 1845
imp 1846 86
imp 1611 1847
imp 1611 86
imp 1849 171
imp 1850 86
imp 1848 1851
imp 1852 86
imp 1853 839
imp 1854 86
imp 1855 86
imp 306 1856
imp 1857 86
imp 1858 86
all 1859
imp 1860 86
imp 1861 86
all 1862
imp 1863 86
imp 1604 1864
all 1865
imp 1866 86
imp 1039 1867
imp 1868 86
imp 1869 86
imp 341 1870
imp 1871 86
imp 1872 86
all 1873
imp 1874 86
imp 1875 86
all 1876
imp 1877 86
= 17 8
imp 1879 86
imp 1878 1880
imp 1881 86
imp 1882 86
imp 1600 1883
imp 1884 86
imp 1885 86
all 1886
imp 1887 86
imp 1888 86
all 1889
imp 1890 86
imp 1348 1891
all 1892
all 1893
all 1894
all 1895
all 1896
all 1897
all 1898
+ 618 1
= 1900 210
imp 1901 86
all 1902
imp 1903 86
imp 1904 903
= 905 419
imp 1906 86
all 1907
imp 1908 86
= 910 385
= 157 391
imp 1911 86
all 1912
imp 1913 86
imp 1914 461
all 1915
all 1916
* 1627 5
s 1918
= 465 1919
imp 1920 86
all 1921
imp 1922 86
* 1 1919
+ 1924 210
= 17 1925
imp 1926 86
all 1927
imp 1928 86
imp 1929 86
imp 1923 1930
imp 1931 86
imp 1932 86
imp 1917 1933
imp 1934 86
imp 1935 86
imp 436 1936
imp 1937 86
imp 1938 86
all 1939
imp 1940 86
imp 1941 86
all 1942
imp 1943 86
imp 1944 979
imp 1945 86
imp 1946 86
imp 1910 1947
imp 1948 86
imp 1949 86
all 1950
imp 1951 86
imp 1952 86
all 1953
imp 1954 86
imp 1955 86
all 1956
imp 1957 86
imp 1958 86
all 1959
imp 1960 86
imp 1909 1961
imp 1962 86
imp 1905 1963
imp 1964 86
* 5 385
s 1966
+ 1967 1
= 1968 447
imp 1969 86
all 1970
imp 1971 86
+ 452 1966
= 124 1973
imp 1974 86
all 1975
imp 1976 86
imp 1977 86
imp 1972 1978
imp 1979 86
imp 277 1980
imp 1004 1981
all 1982
all 1983
imp 1984 1040
imp 1985 86
imp 1986 86
imp 436 1987
imp 1988 86
imp 1989 86
all 1990
imp 1991 86
imp 1992 86
all 1993
imp 1994 86
imp 1995 1053
imp 1996 86
imp 1997 86
imp 1965 1998
imp 1999 86
imp 2000 86
all 2001
imp 2002 86
imp 2003 86
all 2004
imp 2005 86
imp 2006 839
imp 2007 86
imp 2008 86
imp 306 2009
imp 2010 86
imp 2011 86
all 2012
imp 2013 86
imp 2014 86
all 2015
imp 2016 86
imp 1113 2017
all 2018
imp 2019 86
imp 1109 2020
imp 2021 86
imp 2022 86
imp 341 2023
imp 2024 86
imp 2025 86
all 2026
imp 2027 86
imp 2028 86
all 2029
imp 2030 86
s 597
+ 2032 1
= 2033 210
imp 2034 86
all 2035
imp 2036 86
imp 2037 903
= 905 597
imp 2039 86
all 2040
imp 2041 86
= 910 495
= 465 655
imp 2044 86
all 2045
imp 2046 86
+ 660 210
= 17 2048
imp 2049 86
all 2050
imp 2051 86
imp 2052 86
imp 2047 2053
imp 2054 86
imp 2055 86
imp 653 2056
imp 2057 86
imp 2058 86
imp 436 2059
imp 2060 86
imp 2061 86
all 2062
imp 2063 86
imp 2064 86
all 2065
imp 2066 86
imp 2067 979
imp 2068 86
imp 2069 86
imp 2043 2070
imp 2071 86
imp 2072 86
all 2073
imp 2074 86
imp 2075 86
all 2076
imp 2077 86
imp 2078 86
all 2079
imp 2080 86
imp 2081 86
all 2082
imp 2083 86
imp 2042 2084
imp 2085 86
imp 2038 2086
imp 2087 86
* 5 495
s 2089
+ 2090 1
= 2091 447
imp 2092 86
all 2093
imp 2094 86
+ 452 2089
= 124 2096
imp 2097 86
all 2098
imp 2099 86
imp 2100 86
imp 2095 2101
imp 2102 86
imp 277 2103
imp 1004 2104
all 2105
all 2106
imp 2107 1040
imp 2108 86
imp 2109 86
imp 436 2110
imp 2111 86
imp 2112 86
all 2113
imp 2114 86
imp 2115 86
all 2116
imp 2117 86
imp 2118 1053
imp 2119 86
imp 2120 86
imp 2088 2121
imp 2122 86
imp 2123 86
all 2124
imp 2125 86
imp 2126 86
all 2127
imp 2128 86
imp 2129 839
imp 2130 86
imp 2131 86
imp 306 2132
imp 2133 86
imp 2134 86
all 2135
imp 2136 86
imp 2137 86
all 2138
imp 2139 86
imp 1364 2140
all 2141
imp 2142 86
imp 1360 2143
imp 2144 86
imp 2145 86
imp 341 2146
imp 2147 86
imp 2148 86
all 2149
imp 2150 86
imp 2151 86
all 2152
imp 2153 86
+ 764 1
= 2155 538
imp 2156 86
all 2157
imp 2158 86
imp 2159 903
+ 538 1
= 2161 381
imp 2162 86
all 2163
imp 2164 86
+ 359 109
= 2166 419
= 465 505
imp 2168 86
all 2169
imp 2170 86
+ 510 210
= 17 2172
imp 2173 86
all 2174
imp 2175 86
imp 2176 86
imp 2171 2177
imp 2178 86
imp 2179 86
imp 502 2180
imp 2181 86
imp 2182 86
imp 436 2183
imp 2184 86
imp 2185 86
all 2186
imp 2187 86
imp 2188 86
all 2189
imp 2190 86
= 157 385
imp 2192 86
all 2193
imp 2194 86
imp 2195 461
all 2196
all 2197
= 209 1368
imp 2199 86
all 2200
imp 2201 86
+ 1373 124
= 17 2203
imp 2204 86
all 2205
imp 2206 86
imp 2207 86
imp 2202 2208
imp 2209 86
imp 2210 86
imp 2198 2211
imp 2212 86
imp 2213 86
imp 436 2214
imp 2215 86
imp 2216 86
all 2217
imp 2218 86
imp 2219 86
all 2220
imp 2221 86
imp 2222 976
imp 2223 86
imp 2224 86
imp 2191 2225
imp 2226 86
imp 2227 86
imp 2167 2228
imp 2229 86
imp 2230 86
all 2231
imp 2232 86
imp 2233 86
all 2234
imp 2235 86
imp 2236 86
all 2237
imp 2238 86
imp 2239 86
all 2240
imp 2241 86
imp 2165 2242
imp 2243 86
imp 2160 2244
imp 2245 86
= 157 376
imp 2247 86
all 2248
imp 2249 86
* 5 419
s 2251
+ 2252 1
= 2253 447
imp 2254 86
all 2255
imp 2256 86
+ 452 2251
= 124 2258
imp 2259 86
all 2260
imp 2261 86
imp 2262 86
imp 2257 2263
imp 2264 86
imp 277 2265
imp 2250 2266
all 2267
all 2268
* 764 5
s 2270
= 342 2271
imp 2272 86
all 2273
imp 2274 86
* 1 2271
+ 2276 109
= 17 2277
imp 2278 86
all 2279
imp 2280 86
imp 2281 86
imp 2275 2282
imp 2283 86
imp 2284 86
imp 2269 2285
imp 2286 86
imp 2287 86
imp 436 2288
imp 2289 86
imp 2290 86
all 2291
imp 2292 86
imp 2293 86
all 2294
imp 2295 86
imp 2296 1053
imp 2297 86
imp 2298 86
imp 2246 2299
imp 2300 86
imp 2301 86
all 2302
imp 2303 86
imp 2304 86
all 2305
imp 2306 86
imp 2307 1880
imp 2308 86
imp 2309 86
imp 2154 2310
imp 2311 86
imp 2312 86
all 2313
imp 2314 86
imp 2315 86
all 2316
imp 2317 86
imp 2031 2318
all 2319
all 2320
all 2321
all 2322
= 209 210
imp 2324 86
all 2325
imp 2326 86
s 897
* 2328 5
s 2329
= 465 2330
imp 2331 86
all 2332
imp 2333 86
* 1 2330
+ 2335 210
= 17 2336
imp 2337 86
all 2338
imp 2339 86
imp 2340 86
imp 2334 2341
imp 2342 86
= 7 618
imp 2344 86
all 2345
imp 2346 86
= 1607 2032
imp 2348 86
all 2349
imp 2350 86
s 398
= 390 2352
imp 2353 86
all 2354
imp 2355 86
= 397 1627
imp 2356 2357
+ 2352 1
= 2359 381
imp 2360 86
all 2361
imp 2362 86
imp 2363 406
imp 2364 86
imp 2358 2365
imp 2366 86
s 2352
+ 2368 1
= 2369 381
imp 2370 86
all 2371
imp 2372 86
imp 2373 417
s 646
= 420 2375
= 157 1170
imp 2377 86
all 2378
imp 2379 86
imp 2380 461
all 2381
all 2382
s 1506
s 2384
* 2385 5
s 2386
= 465 2387
imp 2388 86
all 2389
imp 2390 86
* 1 2387
+ 2392 210
= 17 2393
imp 2394 86
all 2395
imp 2396 86
imp 2397 86
imp 2391 2398
imp 2399 86
imp 2400 86
imp 2383 2401
imp 2402 86
imp 2403 86
imp 436 2404
imp 2405 86
imp 2406 86
all 2407
imp 2408 86
imp 2409 86
all 2410
imp 2411 86
imp 2412 575
imp 2413 86
imp 2414 86
imp 2376 2415
imp 2416 86
imp 2417 86
all 2418
imp 2419 86
imp 2420 86
all 2421
imp 2422 86
imp 2423 86
all 2424
imp 2425 86
imp 2426 86
all 2427
imp 2428 86
imp 2356 2429
imp 2430 86
imp 2374 2431
imp 2432 86
* 5 646
s 2434
+ 2435 1
= 2436 447
imp 2437 86
all 2438
imp 2439 86
+ 452 2434
= 124 2441
imp 2442 86
all 2443
imp 2444 86
imp 2445 86
imp 2440 2446
imp 2447 86
imp 277 2448
imp 915 2449
all 2450
all 2451
imp 2452 1792
imp 2453 86
imp 2454 86
imp 436 2455
imp 2456 86
imp 2457 86
all 2458
imp 2459 86
imp 2460 86
all 2461
imp 2462 86
imp 2463 1266
imp 2464 86
imp 2465 86
imp 1760 2466
imp 2467 86
imp 2468 86
imp 2433 2469
imp 2470 86
imp 2471 86
imp 2367 2472
imp 2473 86
imp 2474 86
all 2475
imp 2476 86
imp 2477 86
all 2478
imp 2479 86
imp 2480 86
all 2481
imp 2482 86
imp 2483 86
all 2484
imp 2485 86
imp 2486 86
all 2487
imp 2488 86
imp 2351 2489
imp 2351 86
imp 2491 171
imp 2492 86
imp 2490 2493
imp 2494 86
imp 2495 839
imp 2496 86
imp 2497 86
imp 306 2498
imp 2499 86
imp 2500 86
all 2501
imp 2502 86
imp 2503 86
all 2504
imp 2505 86
imp 2347 2506
all 2507
imp 2508 86
imp 2343 2509
imp 2510 86
imp 2511 86
imp 341 2512
imp 2513 86
imp 2514 86
all 2515
imp 2516 86
imp 2517 86
all 2518
imp 2519 86
= 209 2330
imp 2521 86
all 2522
imp 2523 86
+ 2335 124
= 17 2525
imp 2526 86
all 2527
imp 2528 86
imp 2529 86
imp 2524 2530
imp 2531 86
* 764 391
s 2533
= 7 2534
imp 2535 86
all 2536
imp 2537 86
* 1 2534
+ 2539 5
= 765 2540
imp 2541 86
all 2542
imp 2543 86
imp 2544 86
imp 2538 2545
imp 2546 86
imp 2547 785
imp 2548 86
imp 2549 86
imp 2463 2550
imp 2551 86
imp 2552 86
imp 1760 2553
imp 2554 86
imp 2555 86
imp 2433 2556
imp 2557 86
imp 2558 86
imp 2367 2559
imp 2560 86
imp 2561 86
all 2562
imp 2563 86
imp 2564 86
all 2565
imp 2566 86
imp 2567 86
all 2568
imp 2569 86
imp 2570 86
all 2571
imp 2572 86
imp 2573 86
all 2574
imp 2575 86
imp 2351 2576
imp 2577 2493
imp 2578 86
imp 2579 839
imp 2580 86
imp 2581 86
imp 306 2582
imp 2583 86
imp 2584 86
all 2585
imp 2586 86
imp 2587 86
all 2588
imp 2589 86
imp 2347 2590
all 2591
imp 2592 86
imp 2532 2593
imp 2594 86
imp 2595 86
imp 341 2596
imp 2597 86
imp 2598 86
all 2599
imp 2600 86
imp 2601 86
all 2602
imp 2603 86
= 898 538
imp 2605 86
all 2606
imp 2607 86
imp 2608 903
= 2161 376
imp 2610 86
all 2611
imp 2612 86
= 2166 597
imp 946 2225
imp 2615 86
imp 2616 86
imp 2614 2617
imp 2618 86
imp 2619 86
all 2620
imp 2621 86
imp 2622 86
all 2623
imp 2624 86
imp 2625 86
all 2626
imp 2627 86
imp 2628 86
all 2629
imp 2630 86
imp 2613 2631
imp 2632 86
imp 2609 2633
imp 2634 86
imp 2250 1020
all 2636
all 2637
imp 2638 2285
imp 2639 86
imp 2640 86
imp 436 2641
imp 2642 86
imp 2643 86
all 2644
imp 2645 86
imp 2646 86
all 2647
imp 2648 86
imp 2649 1053
imp 2650 86
imp 2651 86
imp 2635 2652
imp 2653 86
imp 2654 86
all 2655
imp 2656 86
imp 2657 86
all 2658
imp 2659 86
* 1024 210
* 2661 1
+ 5 2662
= 17 2663
imp 2660 2664
imp 2604 2665
imp 2520 2666
imp 2327 2667
all 2668
all 2669
all 2670
all 2671
= 465 541
imp 2673 86
all 2674
imp 2675 86
+ 546 210
= 17 2677
imp 2678 86
all 2679
imp 2680 86
imp 2681 86
imp 2676 2682
imp 2683 86
s 503
* 2685 5
s 2686
= 342 2687
imp 2688 86
all 2689
imp 2690 86
* 1 2687
+ 2692 109
= 17 2693
imp 2694 86
all 2695
imp 2696 86
imp 2697 86
imp 2691 2698
imp 2699 86
= 7 736
imp 2701 86
all 2702
imp 2703 86
= 384 1627
imp 2705 86
all 2706
imp 2707 86
= 390 1405
imp 2709 86
all 2710
imp 2711 86
= 397 2375
imp 2712 2713
imp 1410 406
imp 2715 86
imp 2714 2716
imp 2717 86
s 1405
+ 2719 1
= 2720 381
imp 2721 86
all 2722
imp 2723 86
imp 2724 417
= 420 467
s 1413
= 157 2727
imp 2728 86
all 2729
imp 2730 86
imp 2731 461
all 2732
all 2733
s 1421
* 2735 5
s 2736
= 465 2737
imp 2738 86
all 2739
imp 2740 86
* 1 2737
+ 2742 210
= 17 2743
imp 2744 86
all 2745
imp 2746 86
imp 2747 86
imp 2741 2748
imp 2749 86
imp 2750 86
imp 2734 2751
imp 2752 86
imp 2753 86
imp 436 2754
imp 2755 86
imp 2756 86
all 2757
imp 2758 86
imp 2759 86
all 2760
imp 2761 86
imp 2762 575
imp 2763 86
imp 2764 86
imp 2726 2765
imp 2766 86
imp 2767 86
all 2768
imp 2769 86
imp 2770 86
all 2771
imp 2772 86
imp 2773 86
all 2774
imp 2775 86
imp 2776 86
all 2777
imp 2778 86
imp 2712 2779
imp 2780 86
imp 2725 2781
imp 2782 86
* 764 466
s 2784
= 7 2785
imp 2786 86
all 2787
imp 2788 86
* 1 2785
+ 2790 5
= 1169 2791
imp 2792 86
all 2793
imp 2794 86
imp 2795 86
imp 2789 2796
imp 2797 86
imp 2798 785
imp 2799 86
imp 2800 86
imp 1499 2801
imp 2802 86
imp 2803 86
imp 710 2804
imp 2805 86
imp 2806 86
imp 2783 2807
imp 2808 86
imp 2809 86
imp 2718 2810
imp 2811 86
imp 2812 86
all 2813
imp 2814 86
imp 2815 86
all 2816
imp 2817 86
imp 2818 86
all 2819
imp 2820 86
imp 2821 86
all 2822
imp 2823 86
imp 2824 86
all 2825
imp 2826 86
imp 2708 2827
imp 2708 86
imp 2829 171
imp 2830 86
imp 2828 2831
imp 2832 86
imp 2833 839
imp 2834 86
imp 2835 86
imp 306 2836
imp 2837 86
imp 2838 86
all 2839
imp 2840 86
imp 2841 86
all 2842
imp 2843 86
imp 2704 2844
all 2845
imp 2846 86
imp 2700 2847
imp 2848 86
imp 2849 86
imp 341 2850
imp 2851 86
imp 2852 86
all 2853
imp 2854 86
imp 2855 86
all 2856
imp 2857 86
imp 2858 839
imp 2859 86
imp 2860 86
imp 306 2861
imp 2862 86
imp 2863 86
all 2864
imp 2865 86
imp 2866 86
all 2867
imp 2868 86
imp 1364 2869
all 2870
imp 2871 86
imp 2684 2872
imp 2873 86
imp 2874 86
imp 341 2875
imp 2876 86
imp 2877 86
all 2878
imp 2879 86
imp 2880 86
all 2881
imp 2882 86
imp 2783 1524
imp 2884 86
imp 2885 86
imp 2718 2886
imp 2887 86
imp 2888 86
all 2889
imp 2890 86
imp 2891 86
all 2892
imp 2893 86
imp 2894 86
all 2895
imp 2896 86
imp 2897 86
all 2898
imp 2899 86
imp 2900 86
all 2901
imp 2902 86
imp 2708 2903
imp 2904 2831
imp 2905 86
imp 2906 839
imp 2907 86
imp 2908 86
imp 306 2909
imp 2910 86
imp 2911 86
all 2912
imp 2913 86
imp 2914 86
all 2915
imp 2916 86
imp 2704 2917
all 2918
imp 2919 86
imp 2700 2920
imp 2921 86
imp 2922 86
imp 341 2923
imp 2924 86
imp 2925 86
all 2926
imp 2927 86
imp 2928 86
all 2929
imp 2930 86
imp 2931 839
imp 2932 86
imp 2933 86
imp 306 2934
imp 2935 86
imp 2936 86
all 2937
imp 2938 86
imp 2939 86
all 2940
imp 2941 86
imp 1364 2942
all 2943
imp 2944 86
imp 1360 2945
imp 2946 86
imp 2947 86
imp 341 2948
imp 2949 86
imp 2950 86
all 2951
imp 2952 86
imp 2953 86
all 2954
imp 2955 86
+ 503 1
= 2957 210
imp 2958 86
all 2959
imp 2960 86
imp 2961 903
= 905 385
imp 2963 86
all 2964
imp 2965 86
= 910 711
= 465 1711
imp 2968 86
all 2969
imp 2970 86
+ 1716 210
= 17 2972
imp 2973 86
all 2974
imp 2975 86
imp 2976 86
imp 2971 2977
imp 2978 86
imp 2979 86
imp 1709 2980
imp 2981 86
imp 2982 86
imp 436 2983
imp 2984 86
imp 2985 86
all 2986
imp 2987 86
imp 2988 86
all 2989
imp 2990 86
imp 2991 979
imp 2992 86
imp 2993 86
imp 2967 2994
imp 2995 86
imp 2996 86
all 2997
imp 2998 86
imp 2999 86
all 3000
imp 3001 86
imp 3002 86
all 3003
imp 3004 86
imp 3005 86
all 3006
imp 3007 86
imp 2966 3008
imp 3009 86
imp 2962 3010
imp 3011 86
* 5 711
s 3013
+ 3014 1
= 3015 447
imp 3016 86
all 3017
imp 3018 86
+ 452 3013
= 124 3020
imp 3021 86
all 3022
imp 3023 86
imp 3024 86
imp 3019 3025
imp 3026 86
imp 277 3027
imp 1004 3028
all 3029
all 3030
imp 3031 1040
imp 3032 86
imp 3033 86
imp 436 3034
imp 3035 86
imp 3036 86
all 3037
imp 3038 86
imp 3039 86
all 3040
imp 3041 86
imp 3042 1053
imp 3043 86
imp 3044 86
imp 3012 3045
imp 3046 86
imp 3047 86
all 3048
imp 3049 86
imp 3050 86
all 3051
imp 3052 86
imp 3053 839
imp 3054 86
imp 3055 86
imp 306 3056
imp 3057 86
imp 3058 86
all 3059
imp 3060 86
imp 3061 86
all 3062
imp 3063 86
imp 1364 3064
all 3065
imp 3066 86
imp 554 3067
imp 3068 86
imp 3069 86
imp 341 3070
imp 3071 86
imp 3072 86
all 3073
imp 3074 86
imp 3075 86
all 3076
imp 3077 86
* 539 124
* 3079 1
+ 5 3080
= 17 3081
imp 3078 3082
imp 2956 3083
imp 2883 3084
all 3085
all 3086
all 3087
imp 2672 3088
imp 215 2667
all 3090
all 3091
all 3092
all 3093
s 539
* 3095 5
s 3096
= 465 3097
imp 3098 86
all 3099
imp 3100 86
* 1 3097
+ 3102 210
= 17 3103
imp 3104 86
all 3105
imp 3106 86
imp 3107 86
imp 3101 3108
imp 3109 86
= 7 1024
imp 3111 86
all 3112
imp 3113 86
imp 3114 2869
all 3115
imp 3116 86
imp 3110 3117
imp 3118 86
imp 3119 86
imp 341 3120
imp 3121 86
imp 3122 86
all 3123
imp 3124 86
imp 3125 86
all 3126
imp 3127 86
= 209 3097
imp 3129 86
all 3130
imp 3131 86
+ 3102 124
= 17 3133
imp 3134 86
all 3135
imp 3136 86
imp 3137 86
imp 3132 3138
imp 3139 86
imp 3114 2942
all 3141
imp 3142 86
imp 3140 3143
imp 3144 86
imp 3145 86
imp 341 3146
imp 3147 86
imp 3148 86
all 3149
imp 3150 86
imp 3151 86
all 3152
imp 3153 86
= 342 3097
imp 3155 86
all 3156
imp 3157 86
+ 3102 109
= 17 3159
imp 3160 86
all 3161
imp 3162 86
imp 3163 86
imp 3158 3164
imp 3165 86
imp 3114 3064
all 3167
imp 3168 86
imp 3166 3169
imp 3170 86
imp 3171 86
imp 341 3172
imp 3173 86
imp 3174 86
all 3175
imp 3176 86
imp 3177 86
all 3178
imp 3179 86
imp 3180 3082
imp 3154 3181
imp 3128 3182
all 3183
all 3184
all 3185
imp 3094 3186
imp 3089 3187
all 3188
= 209 0
imp 3190 86
all 3191
imp 3192 86
s 360
* 3194 5
s 3195
= 465 3196
imp 3197 86
all 3198
imp 3199 86
* 1 3196
+ 3201 210
= 17 3202
imp 3203 86
all 3204
imp 3205 86
imp 3206 86
imp 3200 3207
imp 3208 86
= 7 897
imp 3210 86
all 3211
imp 3212 86
= 1607 1366
imp 3214 86
all 3215
imp 3216 86
= 390 1627
imp 3218 86
all 3219
imp 3220 86
= 397 919
imp 3221 3222
imp 1632 406
imp 3224 86
imp 3223 3225
imp 3226 86
s 1627
+ 3228 1
= 3229 381
imp 3230 86
all 3231
imp 3232 86
imp 3233 417
= 420 1152
= 157 467
imp 3236 86
all 3237
imp 3238 86
imp 3239 461
all 3240
all 3241
s 1642
* 3243 5
s 3244
= 465 3245
imp 3246 86
all 3247
imp 3248 86
* 1 3245
+ 3250 210
= 17 3251
imp 3252 86
all 3253
imp 3254 86
imp 3255 86
imp 3249 3256
imp 3257 86
imp 3258 86
imp 3242 3259
imp 3260 86
imp 3261 86
imp 436 3262
imp 3263 86
imp 3264 86
all 3265
imp 3266 86
imp 3267 86
all 3268
imp 3269 86
imp 3270 575
imp 3271 86
imp 3272 86
imp 3235 3273
imp 3274 86
imp 3275 86
all 3276
imp 3277 86
imp 3278 86
all 3279
imp 3280 86
imp 3281 86
all 3282
imp 3283 86
imp 3284 86
all 3285
imp 3286 86
imp 3221 3287
imp 3288 86
imp 3234 3289
imp 3290 86
imp 1803 788
imp 3292 86
imp 3293 86
imp 1760 3294
imp 3295 86
imp 3296 86
imp 3291 3297
imp 3298 86
imp 3299 86
imp 3227 3300
imp 3301 86
imp 3302 86
all 3303
imp 3304 86
imp 3305 86
all 3306
imp 3307 86
imp 3308 86
all 3309
imp 3310 86
imp 3311 86
all 3312
imp 3313 86
imp 3314 86
all 3315
imp 3316 86
imp 3217 3317
imp 3217 86
imp 3319 171
imp 3320 86
imp 3318 3321
imp 3322 86
imp 3323 839
imp 3324 86
imp 3325 86
imp 306 3326
imp 3327 86
imp 3328 86
all 3329
imp 3330 86
imp 3331 86
all 3332
imp 3333 86
imp 3213 3334
all 3335
imp 3336 86
imp 3209 3337
imp 3338 86
imp 3339 86
imp 341 3340
imp 3341 86
imp 3342 86
all 3343
imp 3344 86
imp 3345 86
all 3346
imp 3347 86
= 209 3196
imp 3349 86
all 3350
imp 3351 86
+ 3201 124
= 17 3353
imp 3354 86
all 3355
imp 3356 86
imp 3357 86
imp 3352 3358
imp 3359 86
imp 3291 1827
imp 3361 86
imp 3362 86
imp 3227 3363
imp 3364 86
imp 3365 86
all 3366
imp 3367 86
imp 3368 86
all 3369
imp 3370 86
imp 3371 86
all 3372
imp 3373 86
imp 3374 86
all 3375
imp 3376 86
imp 3377 86
all 3378
imp 3379 86
imp 3217 3380
imp 3381 3321
imp 3382 86
imp 3383 839
imp 3384 86
imp 3385 86
imp 306 3386
imp 3387 86
imp 3388 86
all 3389
imp 3390 86
imp 3391 86
all 3392
imp 3393 86
imp 3213 3394
all 3395
imp 3396 86
imp 3360 3397
imp 3398 86
imp 3399 86
imp 341 3400
imp 3401 86
imp 3402 86
all 3403
imp 3404 86
imp 3405 86
all 3406
imp 3407 86
+ 360 1
= 3409 538
imp 3410 86
all 3411
imp 3412 86
imp 3413 903
= 2161 359
imp 3415 86
all 3416
imp 3417 86
= 2166 1365
imp 715 461
all 3420
all 3421
= 465 738
imp 3423 86
all 3424
imp 3425 86
+ 743 210
= 17 3427
imp 3428 86
all 3429
imp 3430 86
imp 3431 86
imp 3426 3432
imp 3433 86
imp 3434 86
imp 3422 3435
imp 3436 86
imp 3437 86
imp 436 3438
imp 3439 86
imp 3440 86
all 3441
imp 3442 86
imp 3443 86
all 3444
imp 3445 86
imp 3446 2225
imp 3447 86
imp 3448 86
imp 3419 3449
imp 3450 86
imp 3451 86
all 3452
imp 3453 86
imp 3454 86
all 3455
imp 3456 86
imp 3457 86
all 3458
imp 3459 86
imp 3460 86
all 3461
imp 3462 86
imp 3418 3463
imp 3464 86
imp 3414 3465
imp 3466 86
* 5 1365
s 3468
+ 3469 1
= 3470 447
imp 3471 86
all 3472
imp 3473 86
+ 452 3468
= 124 3475
imp 3476 86
all 3477
imp 3478 86
imp 3479 86
imp 3474 3480
imp 3481 86
imp 277 3482
imp 2250 3483
all 3484
all 3485
imp 3486 2285
imp 3487 86
imp 3488 86
imp 436 3489
imp 3490 86
imp 3491 86
all 3492
imp 3493 86
imp 3494 86
all 3495
imp 3496 86
imp 3497 1053
imp 3498 86
imp 3499 86
imp 3467 3500
imp 3501 86
imp 3502 86
all 3503
imp 3504 86
imp 3505 86
all 3506
imp 3507 86
imp 3508 3082
imp 3408 3509
imp 3348 3510
imp 3193 3511
all 3512
all 3513
all 3514
all 3515
= 465 328
imp 3517 86
all 3518
imp 3519 86
+ 333 210
= 17 3521
imp 3522 86
all 3523
imp 3524 86
imp 3525 86
imp 3520 3526
imp 3527 86
s 2032
* 3529 5
s 3530
= 342 3531
imp 3532 86
all 3533
imp 3534 86
* 1 3531
+ 3536 109
= 17 3537
imp 3538 86
all 3539
imp 3540 86
imp 3541 86
imp 3535 3542
imp 3543 86
= 7 503
imp 3545 86
all 3546
imp 3547 86
= 384 919
imp 3549 86
all 3550
imp 3551 86
= 390 2375
imp 3553 86
all 3554
imp 3555 86
= 397 1152
imp 3556 3557
+ 2375 1
= 3559 381
imp 3560 86
all 3561
imp 3562 86
imp 3563 406
imp 3564 86
imp 3558 3565
imp 3566 86
s 2375
+ 3568 1
= 3569 381
imp 3570 86
all 3571
imp 3572 86
imp 3573 417
= 420 2384
v n29
s 3576
= 157 3577
imp 3578 86
all 3579
imp 3580 86
imp 3581 461
all 3582
all 3583
s 437
s 3585
* 3586 5
s 3587
= 465 3588
imp 3589 86
all 3590
imp 3591 86
* 1 3588
+ 3593 210
= 17 3594
imp 3595 86
all 3596
imp 3597 86
imp 3598 86
imp 3592 3599
imp 3600 86
imp 3601 86
imp 3584 3602
imp 3603 86
imp 3604 86
imp 436 3605
imp 3606 86
imp 3607 86
all 3608
imp 3609 86
imp 3610 86
all 3611
imp 3612 86
imp 3613 575
imp 3614 86
imp 3615 86
imp 3575 3616
imp 3617 86
imp 3618 86
all 3619
imp 3620 86
imp 3621 86
all 3622
imp 3623 86
imp 3624 86
all 3625
imp 3626 86
imp 3627 86
all 3628
imp 3629 86
imp 3556 3630
imp 3631 86
imp 3574 3632
imp 3633 86
* 5 1506
s 3635
+ 3636 1
= 3637 447
imp 3638 86
all 3639
imp 3640 86
+ 452 3635
= 124 3642
imp 3643 86
all 3644
imp 3645 86
imp 3646 86
imp 3641 3647
imp 3648 86
imp 277 3649
imp 715 3650
all 3651
all 3652
imp 3653 752
imp 3654 86
imp 3655 86
imp 436 3656
imp 3657 86
imp 3658 86
all 3659
imp 3660 86
imp 3661 86
all 3662
imp 3663 86
* 764 1506
s 3665
= 7 3666
imp 3667 86
all 3668
imp 3669 86
* 1 3666
+ 3671 5
= 466 3672
imp 3673 86
all 3674
imp 3675 86
imp 3676 86
imp 3670 3677
imp 3678 86
imp 3679 785
imp 3680 86
imp 3681 86
imp 3664 3682
imp 3683 86
imp 3684 86
imp 710 3685
imp 3686 86
imp 3687 86
imp 3634 3688
imp 3689 86
imp 3690 86
imp 3567 3691
imp 3692 86
imp 3693 86
all 3694
imp 3695 86
imp 3696 86
all 3697
imp 3698 86
imp 3699 86
all 3700
imp 3701 86
imp 3702 86
all 3703
imp 3704 86
imp 3705 86
all 3706
imp 3707 86
imp 3552 3708
imp 3552 86
imp 3710 171
imp 3711 86
imp 3709 3712
imp 3713 86
imp 3714 839
imp 3715 86
imp 3716 86
imp 306 3717
imp 3718 86
imp 3719 86
all 3720
imp 3721 86
imp 3722 86
all 3723
imp 3724 86
imp 3548 3725
all 3726
imp 3727 86
imp 3544 3728
imp 3729 86
imp 3730 86
imp 341 3731
imp 3732 86
imp 3733 86
all 3734
imp 3735 86
imp 3736 86
all 3737
imp 3738 86
imp 3739 839
imp 3740 86
imp 3741 86
imp 306 3742
imp 3743 86
imp 3744 86
all 3745
imp 3746 86
imp 3747 86
all 3748
imp 3749 86
imp 358 3750
all 3751
imp 3752 86
imp 3528 3753
imp 3754 86
imp 3755 86
imp 341 3756
imp 3757 86
imp 3758 86
all 3759
imp 3760 86
imp 3761 86
all 3762
imp 3763 86
= 209 328
imp 3765 86
all 3766
imp 3767 86
+ 333 124
= 17 3769
imp 3770 86
all 3771
imp 3772 86
imp 3773 86
imp 3768 3774
imp 3775 86
* 764 421
s 3777
= 7 3778
imp 3779 86
all 3780
imp 3781 86
* 1 3778
+ 3783 5
= 1159 3784
imp 3785 86
all 3786
imp 3787 86
imp 3788 86
imp 3782 3789
imp 3790 86
imp 3791 785
imp 3792 86
imp 3793 86
imp 3664 3794
imp 3795 86
imp 3796 86
imp 710 3797
imp 3798 86
imp 3799 86
imp 3634 3800
imp 3801 86
imp 3802 86
imp 3567 3803
imp 3804 86
imp 3805 86
all 3806
imp 3807 86
imp 3808 86
all 3809
imp 3810 86
imp 3811 86
all 3812
imp 3813 86
imp 3814 86
all 3815
imp 3816 86
imp 3817 86
all 3818
imp 3819 86
imp 3552 3820
imp 3821 3712
imp 3822 86
imp 3823 839
imp 3824 86
imp 3825 86
imp 306 3826
imp 3827 86
imp 3828 86
all 3829
imp 3830 86
imp 3831 86
all 3832
imp 3833 86
imp 3548 3834
all 3835
imp 3836 86
imp 3544 3837
imp 3838 86
imp 3839 86
imp 341 3840
imp 3841 86
imp 3842 86
all 3843
imp 3844 86
imp 3845 86
all 3846
imp 3847 86
imp 3848 839
imp 3849 86
imp 3850 86
imp 306 3851
imp 3852 86
imp 3853 86
all 3854
imp 3855 86
imp 3856 86
all 3857
imp 3858 86
imp 358 3859
all 3860
imp 3861 86
imp 3776 3862
imp 3863 86
imp 3864 86
imp 341 3865
imp 3866 86
imp 3867 86
all 3868
imp 3869 86
imp 3870 86
all 3871
imp 3872 86
imp 358 2140
all 3874
imp 3875 86
imp 354 3876
imp 3877 86
imp 3878 86
imp 341 3879
imp 3880 86
imp 3881 86
all 3882
imp 3883 86
imp 3884 86
all 3885
imp 3886 86
* 211 109
* 3888 1
+ 5 3889
= 17 3890
imp 3887 3891
imp 3873 3892
imp 3764 3893
all 3894
all 3895
all 3896
imp 3516 3897
ind 3089
* 3079 5
+ 17 3900
= 1 3901
= 1 109
imp 358 2869
all 3904
imp 3905 86
imp 354 3906
imp 3907 86
imp 3908 86
imp 341 3909
imp 3910 86
imp 3911 86
all 3912
imp 3913 86
imp 3914 86
all 3915
imp 3916 86
imp 3917 171
= 384 2352
imp 3919 86
all 3920
imp 3921 86
= 390 1642
imp 3923 86
all 3924
imp 3925 86
= 397 1405
imp 3926 3927
+ 1642 1
= 3929 381
imp 3930 86
all 3931
imp 3932 86
imp 3933 406
imp 3934 86
imp 3928 3935
imp 3936 86
+ 3243 1
= 3938 381
imp 3939 86
all 3940
imp 3941 86
imp 3942 417
= 420 1170
v n31
s 3945
= 157 3946
imp 3947 86
all 3948
imp 3949 86
imp 3950 461
all 3951
all 3952
s 3577
* 3954 5
s 3955
= 465 3956
imp 3957 86
all 3958
imp 3959 86
* 1 3956
+ 3961 210
= 17 3962
imp 3963 86
all 3964
imp 3965 86
imp 3966 86
imp 3960 3967
imp 3968 86
imp 3969 86
imp 3953 3970
imp 3971 86
imp 3972 86
imp 436 3973
imp 3974 86
imp 3975 86
all 3976
imp 3977 86
imp 3978 86
all 3979
imp 3980 86
imp 3981 575
imp 3982 86
imp 3983 86
imp 3944 3984
imp 3985 86
imp 3986 86
all 3987
imp 3988 86
imp 3989 86
all 3990
imp 3991 86
imp 3992 86
all 3993
imp 3994 86
imp 3995 86
all 3996
imp 3997 86
imp 3926 3998
imp 3999 86
imp 3943 4000
imp 4001 86
* 5 1169
s 4003
+ 4004 1
= 4005 447
imp 4006 86
all 4007
imp 4008 86
+ 452 4003
= 124 4010
imp 4011 86
all 4012
imp 4013 86
imp 4014 86
imp 4009 4015
imp 4016 86
imp 277 4017
imp 715 4018
all 4019
all 4020
imp 4021 752
imp 4022 86
imp 4023 86
imp 436 4024
imp 4025 86
imp 4026 86
all 4027
imp 4028 86
imp 4029 86
all 4030
imp 4031 86
* 764 1169
s 4033
= 7 4034
imp 4035 86
all 4036
imp 4037 86
* 1 4034
+ 4039 5
= 437 4040
imp 4041 86
all 4042
imp 4043 86
imp 4044 86
imp 4038 4045
imp 4046 86
imp 4047 785
imp 4048 86
imp 4049 86
imp 4032 4050
imp 4051 86
imp 4052 86
imp 710 4053
imp 4054 86
imp 4055 86
imp 4002 4056
imp 4057 86
imp 4058 86
imp 3937 4059
imp 4060 86
imp 4061 86
all 4062
imp 4063 86
imp 4064 86
all 4065
imp 4066 86
imp 4067 86
all 4068
imp 4069 86
imp 4070 86
all 4071
imp 4072 86
imp 4073 86
all 4074
imp 4075 86
imp 3922 4076
imp 3922 86
imp 4078 171
imp 4079 86
imp 4077 4080
imp 4081 86
imp 4082 839
imp 4083 86
imp 4084 86
imp 306 4085
imp 4086 86
imp 4087 86
all 4088
imp 4089 86
imp 4090 86
all 4091
imp 4092 86
imp 380 4093
all 4094
imp 4095 86
imp 375 4096
imp 4097 86
imp 4098 86
imp 341 4099
imp 4100 86
imp 4101 86
all 4102
imp 4103 86
imp 4104 86
all 4105
imp 4106 86
imp 4107 839
imp 4108 86
imp 4109 86
imp 306 4110
imp 4111 86
imp 4112 86
all 4113
imp 4114 86
imp 4115 86
all 4116
imp 4117 86
imp 358 4118
all 4119
imp 4120 86
imp 354 4121
imp 4122 86
imp 4123 86
imp 341 4124
imp 4125 86
imp 4126 86
all 4127
imp 4128 86
imp 4129 86
all 4130
imp 4131 86
imp 4132 171
all 4133
= 384 411
imp 4135 86
all 4136
imp 4137 86
= 390 2384
imp 4139 86
all 4140
imp 4141 86
= 397 1642
imp 4142 4143
+ 2384 1
= 4145 381
imp 4146 86
all 4147
imp 4148 86
imp 4149 406
imp 4150 86
imp 4144 4151
imp 4152 86
+ 2385 1
= 4154 381
imp 4155 86
all 4156
imp 4157 86
imp 4158 417
= 420 3585
v n32
s 4161
= 157 4162
imp 4163 86
all 4164
imp 4165 86
imp 4166 461
all 4167
all 4168
s 2727
* 4170 5
s 4171
= 465 4172
imp 4173 86
all 4174
imp 4175 86
* 1 4172
+ 4177 210
= 17 4178
imp 4179 86
all 4180
imp 4181 86
imp 4182 86
imp 4176 4183
imp 4184 86
imp 4185 86
imp 4169 4186
imp 4187 86
imp 4188 86
imp 436 4189
imp 4190 86
imp 4191 86
all 4192
imp 4193 86
imp 4194 86
all 4195
imp 4196 86
imp 4197 575
imp 4198 86
imp 4199 86
imp 4160 4200
imp 4201 86
imp 4202 86
all 4203
imp 4204 86
imp 4205 86
all 4206
imp 4207 86
imp 4208 86
all 4209
imp 4210 86
imp 4211 86
all 4212
imp 4213 86
imp 4142 4214
imp 4215 86
imp 4159 4216
imp 4217 86
* 764 437
s 4219
= 7 4220
imp 4221 86
all 4222
imp 4223 86
* 1 4220
+ 4225 5
= 1161 4226
imp 4227 86
all 4228
imp 4229 86
imp 4230 86
imp 4224 4231
imp 4232 86
imp 4233 785
imp 4234 86
imp 4235 86
imp 763 4236
imp 4237 86
imp 4238 86
imp 710 4239
imp 4240 86
imp 4241 86
imp 4218 4242
imp 4243 86
imp 4244 86
imp 4153 4245
imp 4246 86
imp 4247 86
all 4248
imp 4249 86
imp 4250 86
all 4251
imp 4252 86
imp 4253 86
all 4254
imp 4255 86
imp 4256 86
all 4257
imp 4258 86
imp 4259 86
all 4260
imp 4261 86
imp 4138 4262
imp 4138 86
imp 4264 171
imp 4265 86
imp 4263 4266
imp 4267 86
imp 4268 839
imp 4269 86
imp 4270 86
imp 306 4271
imp 4272 86
imp 4273 86
all 4274
imp 4275 86
imp 4276 86
all 4277
imp 4278 86
imp 380 4279
all 4280
imp 4281 86
imp 375 4282
imp 4283 86
imp 4284 86
imp 341 4285
imp 4286 86
imp 4287 86
all 4288
imp 4289 86
imp 4290 86
all 4291
imp 4292 86
imp 4293 839
imp 4294 86
imp 4295 86
imp 306 4296
imp 4297 86
imp 4298 86
all 4299
imp 4300 86
imp 4301 86
all 4302
imp 4303 86
imp 358 4304
all 4305
imp 4306 86
imp 354 4307
imp 4308 86
imp 4309 86
imp 341 4310
imp 4311 86
imp 4312 86
all 4313
imp 4314 86
imp 4315 86
all 4316
imp 4317 86
imp 4318 171
all 4319
all 4320
* 764 1161
s 4322
= 7 4323
imp 4324 86
all 4325
imp 4326 86
* 1 4323
+ 4328 5
= 3576 4329
imp 4330 86
all 4331
imp 4332 86
imp 4333 86
imp 4327 4334
imp 4335 86
imp 4336 785
imp 4337 86
imp 4338 86
imp 763 4339
imp 4340 86
imp 4341 86
imp 710 4342
imp 4343 86
imp 4344 86
imp 596 4345
imp 4346 86
imp 4347 86
imp 410 4348
imp 4349 86
imp 4350 86
all 4351
imp 4352 86
imp 4353 86
all 4354
imp 4355 86
imp 4356 86
all 4357
imp 4358 86
imp 4359 86
all 4360
imp 4361 86
imp 4362 86
all 4363
imp 4364 86
imp 389 4365
imp 4366 818
imp 4367 86
imp 4368 839
imp 4369 86
imp 4370 86
imp 306 4371
imp 4372 86
imp 4373 86
all 4374
imp 4375 86
imp 4376 86
all 4377
imp 4378 86
imp 380 4379
all 4380
imp 4381 86
imp 375 4382
imp 4383 86
imp 4384 86
imp 341 4385
imp 4386 86
imp 4387 86
all 4388
imp 4389 86
imp 4390 86
all 4391
imp 4392 86
imp 4393 839
imp 4394 86
imp 4395 86
imp 306 4396
imp 4397 86
imp 4398 86
all 4399
imp 4400 86
imp 4401 86
all 4402
imp 4403 86
imp 358 4404
all 4405
imp 4406 86
imp 354 4407
imp 4408 86
imp 4409 86
imp 341 4410
imp 4411 86
imp 4412 86
all 4413
imp 4414 86
imp 4415 86
all 4416
imp 4417 86
imp 4418 171
all 4419
all 4420
all 4421
= 1413 773
imp 4423 86
all 4424
imp 4425 86
imp 4426 86
imp 771 4427
imp 4428 86
imp 4429 785
imp 4430 86
imp 4431 86
imp 763 4432
imp 4433 86
imp 4434 86
imp 710 4435
imp 4436 86
imp 4437 86
imp 596 4438
imp 4439 86
imp 4440 86
imp 410 4441
imp 4442 86
imp 4443 86
all 4444
imp 4445 86
imp 4446 86
all 4447
imp 4448 86
imp 4449 86
all 4450
imp 4451 86
imp 4452 86
all 4453
imp 4454 86
imp 4455 86
all 4456
imp 4457 86
imp 389 4458
imp 4459 818
imp 4460 86
imp 4461 839
imp 4462 86
imp 4463 86
imp 306 4464
imp 4465 86
imp 4466 86
all 4467
imp 4468 86
imp 4469 86
all 4470
imp 4471 86
imp 380 4472
all 4473
imp 4474 86
imp 375 4475
imp 4476 86
imp 4477 86
imp 341 4478
imp 4479 86
imp 4480 86
all 4481
imp 4482 86
imp 4483 86
all 4484
imp 4485 86
imp 4486 839
imp 4487 86
imp 4488 86
imp 306 4489
imp 4490 86
imp 4491 86
all 4492
imp 4493 86
imp 4494 86
all 4495
imp 4496 86
imp 358 4497
all 4498
imp 4499 86
imp 354 4500
imp 4501 86
imp 4502 86
imp 341 4503
imp 4504 86
imp 4505 86
all 4506
imp 4507 86
imp 4508 86
all 4509
imp 4510 86
imp 4511 171
all 4512
all 4513
all 4514
all 4515
hyp
spec 895 359 4517
spec 4516 381 4518
spec 4422 211 4519
spec 4321 124 4520
spec 4134 211 4521
spec 3918 17 4522
mp 3764 4523 4517
refl 17
law 4525
subst 3903 17 0 4524 4526
+ 1 3900
= 0 4528
= 1 17
imp 358 2942
all 4531
imp 4532 86
imp 354 4533
imp 4534 86
imp 4535 86
imp 341 4536
imp 4537 86
imp 4538 86
all 4539
imp 4540 86
imp 4541 86
all 4542
imp 4543 86
imp 4544 171
imp 4032 3682
imp 4546 86
imp 4547 86
imp 710 4548
imp 4549 86
imp 4550 86
imp 4002 4551
imp 4552 86
imp 4553 86
imp 3937 4554
imp 4555 86
imp 4556 86
all 4557
imp 4558 86
imp 4559 86
all 4560
imp 4561 86
imp 4562 86
all 4563
imp 4564 86
imp 4565 86
all 4566
imp 4567 86
imp 4568 86
all 4569
imp 4570 86
imp 3922 4571
imp 4572 4080
imp 4573 86
imp 4574 839
imp 4575 86
imp 4576 86
imp 306 4577
imp 4578 86
imp 4579 86
all 4580
imp 4581 86
imp 4582 86
all 4583
imp 4584 86
imp 380 4585
all 4586
imp 4587 86
imp 375 4588
imp 4589 86
imp 4590 86
imp 341 4591
imp 4592 86
imp 4593 86
all 4594
imp 4595 86
imp 4596 86
all 4597
imp 4598 86
imp 4599 839
imp 4600 86
imp 4601 86
imp 306 4602
imp 4603 86
imp 4604 86
all 4605
imp 4606 86
imp 4607 86
all 4608
imp 4609 86
imp 358 4610
all 4611
imp 4612 86
imp 354 4613
imp 4614 86
imp 4615 86
imp 341 4616
imp 4617 86
imp 4618 86
all 4619
imp 4620 86
imp 4621 86
all 4622
imp 4623 86
imp 4624 171
all 4625
imp 763 2801
imp 4627 86
imp 4628 86
imp 710 4629
imp 4630 86
imp 4631 86
imp 4218 4632
imp 4633 86
imp 4634 86
imp 4153 4635
imp 4636 86
imp 4637 86
all 4638
imp 4639 86
imp 4640 86
all 4641
imp 4642 86
imp 4643 86
all 4644
imp 4645 86
imp 4646 86
all 4647
imp 4648 86
imp 4649 86
all 4650
imp 4651 86
imp 4138 4652
imp 4653 4266
imp 4654 86
imp 4655 839
imp 4656 86
imp 4657 86
imp 306 4658
imp 4659 86
imp 4660 86
all 4661
imp 4662 86
imp 4663 86
all 4664
imp 4665 86
imp 380 4666
all 4667
imp 4668 86
imp 375 4669
imp 4670 86
imp 4671 86
imp 341 4672
imp 4673 86
imp 4674 86
all 4675
imp 4676 86
imp 4677 86
all 4678
imp 4679 86
imp 4680 839
imp 4681 86
imp 4682 86
imp 306 4683
imp 4684 86
imp 4685 86
all 4686
imp 4687 86
imp 4688 86
all 4689
imp 4690 86
imp 358 4691
all 4692
imp 4693 86
imp 354 4694
imp 4695 86
imp 4696 86
imp 341 4697
imp 4698 86
imp 4699 86
all 4700
imp 4701 86
imp 4702 86
all 4703
imp 4704 86
imp 4705 171
all 4706
all 4707
imp 763 4050
imp 4709 86
imp 4710 86
imp 710 4711
imp 4712 86
imp 4713 86
imp 596 4714
imp 4715 86
imp 4716 86
imp 410 4717
imp 4718 86
imp 4719 86
all 4720
imp 4721 86
imp 4722 86
all 4723
imp 4724 86
imp 4725 86
all 4726
imp 4727 86
imp 4728 86
all 4729
imp 4730 86
imp 4731 86
all 4732
imp 4733 86
imp 389 4734
imp 4735 818
imp 4736 86
imp 4737 839
imp 4738 86
imp 4739 86
imp 306 4740
imp 4741 86
imp 4742 86
all 4743
imp 4744 86
imp 4745 86
all 4746
imp 4747 86
imp 380 4748
all 4749
imp 4750 86
imp 375 4751
imp 4752 86
imp 4753 86
imp 341 4754
imp 4755 86
imp 4756 86
all 4757
imp 4758 86
imp 4759 86
all 4760
imp 4761 86
imp 4762 839
imp 4763 86
imp 4764 86
imp 306 4765
imp 4766 86
imp 4767 86
all 4768
imp 4769 86
imp 4770 86
all 4771
imp 4772 86
imp 358 4773
all 4774
imp 4775 86
imp 354 4776
imp 4777 86
imp 4778 86
imp 341 4779
imp 4780 86
imp 4781 86
all 4782
imp 4783 86
imp 4784 86
all 4785
imp 4786 86
imp 4787 171
all 4788
all 4789
all 4790
= 1161 773
imp 4792 86
all 4793
imp 4794 86
imp 4795 86
imp 771 4796
imp 4797 86
imp 4798 785
imp 4799 86
imp 4800 86
imp 763 4801
imp 4802 86
imp 4803 86
imp 710 4804
imp 4805 86
imp 4806 86
imp 596 4807
imp 4808 86
imp 4809 86
imp 410 4810
imp 4811 86
imp 4812 86
all 4813
imp 4814 86
imp 4815 86
all 4816
imp 4817 86
imp 4818 86
all 4819
imp 4820 86
imp 4821 86
all 4822
imp 4823 86
imp 4824 86
all 4825
imp 4826 86
imp 389 4827
imp 4828 818
imp 4829 86
imp 4830 839
imp 4831 86
imp 4832 86
imp 306 4833
imp 4834 86
imp 4835 86
all 4836
imp 4837 86
imp 4838 86
all 4839
imp 4840 86
imp 380 4841
all 4842
imp 4843 86
imp 375 4844
imp 4845 86
imp 4846 86
imp 341 4847
imp 4848 86
imp 4849 86
all 4850
imp 4851 86
imp 4852 86
all 4853
imp 4854 86
imp 4855 839
imp 4856 86
imp 4857 86
imp 306 4858
imp 4859 86
imp 4860 86
all 4861
imp 4862 86
imp 4863 86
all 4864
imp 4865 86
imp 358 4866
all 4867
imp 4868 86
imp 354 4869
imp 4870 86
imp 4871 86
imp 341 4872
imp 4873 86
imp 4874 86
all 4875
imp 4876 86
imp 4877 86
all 4878
imp 4879 86
imp 4880 171
all 4881
all 4882
all 4883
all 4884
spec 895 396 4517
spec 4885 538 4886
spec 4791 211 4887
spec 4708 124 4888
spec 4626 211 4889
spec 4545 5 4890
mp 3873 4891 4517
refl 5
law 4893
subst 4530 5 0 4892 4894
+ 0 3080
= 0 4896
= 1 5
imp 358 3064
all 4899
imp 4900 86
imp 354 4901
imp 4902 86
imp 4903 86
imp 341 4904
imp 4905 86
imp 4906 86
all 4907
imp 4908 86
imp 4909 86
all 4910
imp 4911 86
imp 4912 171
+ 736 1
= 4914 210
imp 4915 86
all 4916
imp 4917 86
imp 4918 903
= 905 735
imp 4920 86
all 4921
imp 4922 86
= 910 398
= 157 1159
imp 4925 86
all 4926
imp 4927 86
imp 4928 461
all 4929
all 4930
* 2375 5
s 4932
= 465 4933
imp 4934 86
all 4935
imp 4936 86
* 1 4933
+ 4938 210
= 17 4939
imp 4940 86
all 4941
imp 4942 86
imp 4943 86
imp 4937 4944
imp 4945 86
imp 4946 86
imp 4931 4947
imp 4948 86
imp 4949 86
imp 436 4950
imp 4951 86
imp 4952 86
all 4953
imp 4954 86
imp 4955 86
all 4956
imp 4957 86
imp 4958 979
imp 4959 86
imp 4960 86
imp 4924 4961
imp 4962 86
imp 4963 86
all 4964
imp 4965 86
imp 4966 86
all 4967
imp 4968 86
imp 4969 86
all 4970
imp 4971 86
imp 4972 86
all 4973
imp 4974 86
imp 4923 4975
imp 4976 86
imp 4919 4977
imp 4978 86
imp 4979 1056
imp 4980 86
imp 4981 86
all 4982
imp 4983 86
imp 4984 86
all 4985
imp 4986 86
imp 4987 839
imp 4988 86
imp 4989 86
imp 306 4990
imp 4991 86
imp 4992 86
all 4993
imp 4994 86
imp 4995 86
all 4996
imp 4997 86
imp 358 4998
all 4999
imp 5000 86
imp 354 5001
imp 5002 86
imp 5003 86
imp 341 5004
imp 5005 86
imp 5006 86
all 5007
imp 5008 86
imp 5009 86
all 5010
imp 5011 86
imp 5012 171
all 5013
spec 1092 210 4517
spec 5014 124 5015
spec 4913 1 5016
mp 3887 5017 4517
refl 1
law 5019
subst 4898 1 0 5018 5020
* 3079 0
+ 0 5022
= 1 5023
* 3888 0
+ 0 5025
= 5023 1
+ 0 0
add0 0
law 5029
= 5023 2
= 5022 1
* 109 210
+ 109 5033
* 5034 0
mul0 5034
law 5036
* 1 0
= 5022 5038
= 3079 1
+ 51 210
* 5041 109
+ 51 538
* 5043 124
= 5044 1
* 51 109
* 210 109
+ 5046 5047
* 51 124
* 538 124
+ 5049 5050
= 5051 1
+ 109 5047
+ 124 5050
= 5054 125
* 538 1
* 1 538
= 5056 5057
spec 63 210 4517
spec 5058 109 5059
refl 5053
law 5061
subst 5055 5047 5033 5060 5062
+ 1 5050
= 5051 5064
spec 53 109 4517
refl 5048
law 5067
subst 5065 5046 109 5066 5068
subst 5052 5053 5034 5063 5069
* 5043 1
+ 52 5056
= 5071 5072
+ 51 5
* 5074 1
+ 52 56
= 5075 5076
all 5077
spec 77 51 4517
spec 5078 210 5079
spec 5073 109 5080
subst 5045 5048 5034 5070 5081
* 1 124
= 3079 5083
= 539 1
+ 210 51
+ 1 538
= 2161 5087
spec 15 210 4517
spec 5088 51 5089
+ 538 51
= 1 5091
= 5091 1
+ 210 0
s 5094
+ 538 0
s 5096
= 5097 173
add0 210
law 5099
refl 5095
law 5101
subst 5098 5094 210 5100 5102
addS 210 0
law 5104
subst 5093 5095 211 5103 5105
refl 5086
law 5107
subst 5092 5086 211 5106 5108
subst 5085 5086 5041 5090 5109
refl 3888
law 5111
subst 5084 211 5041 5110 5112
subst 5040 5042 5034 5082 5113
refl 5025
law 5115
subst 5039 3888 5034 5114 5116
subst 5032 5035 0 5037 5117
refl 5026
law 5119
subst 5031 5025 0 5118 5120
subst 5027 5028 0 5030 5121
subst 5024 5026 0 5122 5120
subst 4897 0 1 5021 5123
subst 4529 0 5 4895 5124
subst 3902 0 17 4527 5125
intro 5126
intro 5127
intro 5128
gen 5129
gen 5130
gen 5131
intro 5132
mp 3898 3899 5133
= 209 2271
imp 5135 86
all 5136
imp 5137 86
+ 2276 124
= 17 5139
imp 5140 86
all 5141
imp 5142 86
imp 5143 86
imp 5138 5144
imp 5145 86
= 7 359
imp 5147 86
all 5148
imp 5149 86
s 919
* 5151 5
s 5152
= 342 5153
imp 5154 86
all 5155
imp 5156 86
* 1 5153
+ 5158 109
= 17 5159
imp 5160 86
all 5161
imp 5162 86
imp 5163 86
imp 5157 5164
imp 5165 86
= 7 1627
imp 5167 86
all 5168
imp 5169 86
* 5 437
s 5171
+ 5172 1
= 5173 447
imp 5174 86
all 5175
imp 5176 86
+ 452 5171
= 124 5178
imp 5179 86
all 5180
imp 5181 86
imp 5182 86
imp 5177 5183
imp 5184 86
imp 277 5185
imp 715 5186
all 5187
all 5188
imp 5189 752
imp 5190 86
imp 5191 86
imp 436 5192
imp 5193 86
imp 5194 86
all 5195
imp 5196 86
imp 5197 86
all 5198
imp 5199 86
imp 5200 4236
imp 5201 86
imp 5202 86
imp 710 5203
imp 5204 86
imp 5205 86
imp 4218 5206
imp 5207 86
imp 5208 86
imp 4153 5209
imp 5210 86
imp 5211 86
all 5212
imp 5213 86
imp 5214 86
all 5215
imp 5216 86
imp 5217 86
all 5218
imp 5219 86
imp 5220 86
all 5221
imp 5222 86
imp 5223 86
all 5224
imp 5225 86
imp 4138 5226
imp 5227 4266
imp 5228 86
imp 5229 839
imp 5230 86
imp 5231 86
imp 306 5232
imp 5233 86
imp 5234 86
all 5235
imp 5236 86
imp 5237 86
all 5238
imp 5239 86
imp 5170 5240
all 5241
imp 5242 86
imp 5166 5243
imp 5244 86
imp 5245 86
imp 341 5246
imp 5247 86
imp 5248 86
all 5249
imp 5250 86
imp 5251 86
all 5252
imp 5253 86
imp 5254 839
imp 5255 86
imp 5256 86
imp 306 5257
imp 5258 86
imp 5259 86
all 5260
imp 5261 86
imp 5262 86
all 5263
imp 5264 86
imp 5150 5265
all 5266
imp 5267 86
imp 5146 5268
imp 5269 86
imp 5270 86
imp 341 5271
imp 5272 86
imp 5273 86
all 5274
imp 5275 86
imp 5276 86
all 5277
imp 5278 86
s 618
* 5280 5
s 5281
= 342 5282
imp 5283 86
all 5284
imp 5285 86
* 1 5282
+ 5287 109
= 17 5288
imp 5289 86
all 5290
imp 5291 86
imp 5292 86
imp 5286 5293
imp 5294 86
= 7 1366
imp 5296 86
all 5297
imp 5298 86
+ 109 419
s 5300
+ 5301 1
= 5302 503
imp 5303 86
all 5304
imp 5305 86
= 390 411
imp 5307 86
all 5308
imp 5309 86
= 397 2352
imp 5310 5311
imp 416 406
imp 5313 86
imp 5312 5314
imp 5315 86
s 411
+ 5317 1
= 5318 381
imp 5319 86
all 5320
imp 5321 86
imp 5322 417
= 420 1405
= 157 3585
imp 5325 86
all 5326
imp 5327 86
imp 5328 461
all 5329
all 5330
s 467
* 5332 5
s 5333
= 465 5334
imp 5335 86
all 5336
imp 5337 86
* 1 5334
+ 5339 210
= 17 5340
imp 5341 86
all 5342
imp 5343 86
imp 5344 86
imp 5338 5345
imp 5346 86
imp 5347 86
imp 5331 5348
imp 5349 86
imp 5350 86
imp 436 5351
imp 5352 86
imp 5353 86
all 5354
imp 5355 86
imp 5356 86
all 5357
imp 5358 86
imp 5359 575
imp 5360 86
imp 5361 86
imp 5324 5362
imp 5363 86
imp 5364 86
all 5365
imp 5366 86
imp 5367 86
all 5368
imp 5369 86
imp 5370 86
all 5371
imp 5372 86
imp 5373 86
all 5374
imp 5375 86
imp 5310 5376
imp 5377 86
imp 5323 5378
imp 5379 86
= 465 495
imp 5381 86
all 5382
imp 5383 86
imp 5384 602
+ 495 1
= 5386 210
imp 5387 86
all 5388
imp 5389 86
+ 391 109
= 5391 381
= 157 1506
imp 5393 86
all 5394
imp 5395 86
imp 5396 461
all 5397
all 5398
* 1405 5
s 5400
= 209 5401
imp 5402 86
all 5403
imp 5404 86
* 1 5401
+ 5406 124
= 17 5407
imp 5408 86
all 5409
imp 5410 86
imp 5411 86
imp 5405 5412
imp 5413 86
imp 5414 86
imp 5399 5415
imp 5416 86
imp 5417 86
imp 436 5418
imp 5419 86
imp 5420 86
all 5421
imp 5422 86
imp 5423 86
all 5424
imp 5425 86
imp 5426 686
imp 5427 86
imp 5428 86
imp 645 5429
imp 5430 86
imp 5431 86
imp 5392 5432
imp 5433 86
imp 5434 86
all 5435
imp 5436 86
imp 5437 86
all 5438
imp 5439 86
imp 5440 86
all 5441
imp 5442 86
imp 5443 86
all 5444
imp 5445 86
imp 5390 5446
imp 5447 86
imp 5385 5448
imp 5449 86
= 157 765
imp 5451 86
all 5452
imp 5453 86
imp 5454 731
all 5455
all 5456
* 2352 5
s 5458
= 209 5459
imp 5460 86
all 5461
imp 5462 86
* 1 5459
+ 5464 124
= 17 5465
imp 5466 86
all 5467
imp 5468 86
imp 5469 86
imp 5463 5470
imp 5471 86
imp 5472 86
imp 5457 5473
imp 5474 86
imp 5475 86
imp 436 5476
imp 5477 86
imp 5478 86
all 5479
imp 5480 86
imp 5481 86
all 5482
imp 5483 86
imp 5484 3794
imp 5485 86
imp 5486 86
imp 5450 5487
imp 5488 86
imp 5489 86
imp 5380 5490
imp 5491 86
imp 5492 86
imp 5316 5493
imp 5494 86
imp 5495 86
all 5496
imp 5497 86
imp 5498 86
all 5499
imp 5500 86
imp 5501 86
all 5502
imp 5503 86
imp 5504 86
all 5505
imp 5506 86
imp 5507 86
all 5508
imp 5509 86
imp 5306 5510
imp 5306 86
imp 5512 171
imp 5513 86
imp 5511 5514
imp 5515 86
imp 5516 839
imp 5517 86
imp 5518 86
imp 306 5519
imp 5520 86
imp 5521 86
all 5522
imp 5523 86
imp 5524 86
all 5525
imp 5526 86
imp 5299 5527
all 5528
imp 5529 86
imp 5295 5530
imp 5531 86
imp 5532 86
imp 341 5533
imp 5534 86
imp 5535 86
all 5536
imp 5537 86
imp 5538 86
all 5539
imp 5540 86
= 124 8
imp 5542 86
imp 5541 5543
imp 5544 86
imp 5545 86
imp 5279 5546
imp 5547 86
imp 5548 86
all 5549
imp 5550 86
imp 5551 86
all 5552
s 1024
* 5554 5
s 5555
= 342 5556
imp 5557 86
all 5558
imp 5559 86
* 1 5556
+ 5561 109
= 17 5562
imp 5563 86
all 5564
imp 5565 86
imp 5566 86
imp 5560 5567
imp 5568 86
= 7 764
imp 5570 86
all 5571
imp 5572 86
s 736
* 5574 5
s 5575
= 342 5576
imp 5577 86
all 5578
imp 5579 86
* 1 5576
+ 5581 109
= 17 5582
imp 5583 86
all 5584
imp 5585 86
imp 5586 86
imp 5580 5587
imp 5588 86
= 7 919
imp 5590 86
all 5591
imp 5592 86
imp 5593 4093
all 5594
imp 5595 86
imp 5589 5596
imp 5597 86
imp 5598 86
imp 341 5599
imp 5600 86
imp 5601 86
all 5602
imp 5603 86
imp 5604 86
all 5605
imp 5606 86
imp 5607 839
imp 5608 86
imp 5609 86
imp 306 5610
imp 5611 86
imp 5612 86
all 5613
imp 5614 86
imp 5615 86
all 5616
imp 5617 86
imp 5573 5618
all 5619
imp 5620 86
imp 5569 5621
imp 5622 86
imp 5623 86
imp 341 5624
imp 5625 86
imp 5626 86
all 5627
imp 5628 86
imp 5629 86
all 5630
imp 5631 86
= 209 362
imp 5633 86
all 5634
imp 5635 86
+ 367 124
= 17 5637
imp 5638 86
all 5639
imp 5640 86
imp 5641 86
imp 5636 5642
imp 5643 86
* 3228 5
s 5645
= 342 5646
imp 5647 86
all 5648
imp 5649 86
* 1 5646
+ 5651 109
= 17 5652
imp 5653 86
all 5654
imp 5655 86
imp 5656 86
imp 5650 5657
imp 5658 86
= 7 2352
imp 5660 86
all 5661
imp 5662 86
= 384 1152
imp 5664 86
all 5665
imp 5666 86
= 390 467
imp 5668 86
all 5669
imp 5670 86
= 397 2384
imp 5671 5672
+ 467 1
= 5674 381
imp 5675 86
all 5676
imp 5677 86
imp 5678 406
imp 5679 86
imp 5673 5680
imp 5681 86
+ 5332 1
= 5683 381
imp 5684 86
all 5685
imp 5686 86
imp 5687 417
= 420 1421
v n33
s 5690
= 157 5691
imp 5692 86
all 5693
imp 5694 86
imp 5695 461
all 5696
all 5697
s 3946
* 5699 5
s 5700
= 465 5701
imp 5702 86
all 5703
imp 5704 86
* 1 5701
+ 5706 210
= 17 5707
imp 5708 86
all 5709
imp 5710 86
imp 5711 86
imp 5705 5712
imp 5713 86
imp 5714 86
imp 5698 5715
imp 5716 86
imp 5717 86
imp 436 5718
imp 5719 86
imp 5720 86
all 5721
imp 5722 86
imp 5723 86
all 5724
imp 5725 86
imp 5726 575
imp 5727 86
imp 5728 86
imp 5689 5729
imp 5730 86
imp 5731 86
all 5732
imp 5733 86
imp 5734 86
all 5735
imp 5736 86
imp 5737 86
all 5738
imp 5739 86
imp 5740 86
all 5741
imp 5742 86
imp 5671 5743
imp 5744 86
imp 5688 5745
imp 5746 86
* 5 1161
s 5748
+ 5749 1
= 5750 447
imp 5751 86
all 5752
imp 5753 86
+ 452 5748
= 124 5755
imp 5756 86
all 5757
imp 5758 86
imp 5759 86
imp 5754 5760
imp 5761 86
imp 277 5762
imp 715 5763
all 5764
all 5765
imp 5766 752
imp 5767 86
imp 5768 86
imp 436 5769
imp 5770 86
imp 5771 86
all 5772
imp 5773 86
imp 5774 86
all 5775
imp 5776 86
imp 5777 4339
imp 5778 86
imp 5779 86
imp 710 5780
imp 5781 86
imp 5782 86
imp 5747 5783
imp 5784 86
imp 5785 86
imp 5682 5786
imp 5787 86
imp 5788 86
all 5789
imp 5790 86
imp 5791 86
all 5792
imp 5793 86
imp 5794 86
all 5795
imp 5796 86
imp 5797 86
all 5798
imp 5799 86
imp 5800 86
all 5801
imp 5802 86
imp 5667 5803
imp 5667 86
imp 5805 171
imp 5806 86
imp 5804 5807
imp 5808 86
imp 5809 839
imp 5810 86
imp 5811 86
imp 306 5812
imp 5813 86
imp 5814 86
all 5815
imp 5816 86
imp 5817 86
all 5818
imp 5819 86
imp 5663 5820
all 5821
imp 5822 86
imp 5659 5823
imp 5824 86
imp 5825 86
imp 341 5826
imp 5827 86
imp 5828 86
all 5829
imp 5830 86
imp 5831 86
all 5832
imp 5833 86
imp 5834 839
imp 5835 86
imp 5836 86
imp 306 5837
imp 5838 86
imp 5839 86
all 5840
imp 5841 86
imp 5842 86
all 5843
imp 5844 86
imp 380 5845
all 5846
imp 5847 86
imp 5644 5848
imp 5849 86
imp 5850 86
imp 341 5851
imp 5852 86
imp 5853 86
all 5854
imp 5855 86
imp 5856 86
all 5857
imp 5858 86
s 1366
* 5860 5
s 5861
= 342 5862
imp 5863 86
all 5864
imp 5865 86
* 1 5862
+ 5867 109
= 17 5868
imp 5869 86
all 5870
imp 5871 86
imp 5872 86
imp 5866 5873
imp 5874 86
= 7 2032
imp 5876 86
all 5877
imp 5878 86
+ 109 1365
s 5880
+ 5881 1
= 5882 736
imp 5883 86
all 5884
imp 5885 86
= 390 1152
imp 5887 86
all 5888
imp 5889 86
= 397 411
imp 5890 5891
imp 1157 406
imp 5893 86
imp 5892 5894
imp 5895 86
s 1152
+ 5897 1
= 5898 381
imp 5899 86
all 5900
imp 5901 86
imp 5902 417
= 420 1642
= 157 1421
imp 5905 86
all 5906
imp 5907 86
imp 5908 461
all 5909
all 5910
s 1170
* 5912 5
s 5913
= 465 5914
imp 5915 86
all 5916
imp 5917 86
* 1 5914
+ 5919 210
= 17 5920
imp 5921 86
all 5922
imp 5923 86
imp 5924 86
imp 5918 5925
imp 5926 86
imp 5927 86
imp 5911 5928
imp 5929 86
imp 5930 86
imp 436 5931
imp 5932 86
imp 5933 86
all 5934
imp 5935 86
imp 5936 86
all 5937
imp 5938 86
imp 5939 575
imp 5940 86
imp 5941 86
imp 5904 5942
imp 5943 86
imp 5944 86
all 5945
imp 5946 86
imp 5947 86
all 5948
imp 5949 86
imp 5950 86
all 5951
imp 5952 86
imp 5953 86
all 5954
imp 5955 86
imp 5890 5956
imp 5957 86
imp 5903 5958
imp 5959 86
= 465 711
imp 5961 86
all 5962
imp 5963 86
imp 5964 602
= 1618 210
imp 5966 86
all 5967
imp 5968 86
+ 765 109
= 5970 381
= 209 1644
imp 5972 86
all 5973
imp 5974 86
+ 1649 124
= 17 5976
imp 5977 86
all 5978
imp 5979 86
imp 5980 86
imp 5975 5981
imp 5982 86
imp 5983 86
imp 1641 5984
imp 5985 86
imp 5986 86
imp 436 5987
imp 5988 86
imp 5989 86
all 5990
imp 5991 86
imp 5992 86
all 5993
imp 5994 86
imp 5995 686
imp 5996 86
imp 5997 86
imp 645 5998
imp 5999 86
imp 6000 86
imp 5971 6001
imp 6002 86
imp 6003 86
all 6004
imp 6005 86
imp 6006 86
all 6007
imp 6008 86
imp 6009 86
all 6010
imp 6011 86
imp 6012 86
all 6013
imp 6014 86
imp 5969 6015
imp 6016 86
imp 5965 6017
imp 6018 86
imp 650 1234
all 6020
all 6021
imp 6022 669
imp 6023 86
imp 6024 86
imp 436 6025
imp 6026 86
imp 6027 86
all 6028
imp 6029 86
imp 6030 86
all 6031
imp 6032 86
imp 6033 1518
imp 6034 86
imp 6035 86
imp 6019 6036
imp 6037 86
imp 6038 86
imp 5960 6039
imp 6040 86
imp 6041 86
imp 5896 6042
imp 6043 86
imp 6044 86
all 6045
imp 6046 86
imp 6047 86
all 6048
imp 6049 86
imp 6050 86
all 6051
imp 6052 86
imp 6053 86
all 6054
imp 6055 86
imp 6056 86
all 6057
imp 6058 86
imp 5886 6059
imp 5886 86
imp 6061 171
imp 6062 86
imp 6060 6063
imp 6064 86
imp 6065 839
imp 6066 86
imp 6067 86
imp 306 6068
imp 6069 86
imp 6070 86
all 6071
imp 6072 86
imp 6073 86
all 6074
imp 6075 86
imp 5879 6076
all 6077
imp 6078 86
imp 5875 6079
imp 6080 86
imp 6081 86
imp 341 6082
imp 6083 86
imp 6084 86
all 6085
imp 6086 86
imp 6087 86
all 6088
imp 6089 86
imp 6090 1880
imp 6091 86
imp 6092 86
imp 5859 6093
imp 6094 86
imp 6095 86
all 6096
imp 6097 86
imp 6098 86
all 6099
imp 6100 86
imp 5632 6101
imp 1113 5265
all 6103
imp 6104 86
imp 1109 6105
imp 6106 86
imp 6107 86
imp 341 6108
imp 6109 86
imp 6110 86
all 6111
imp 6112 86
imp 6113 86
all 6114
imp 6115 86
* 2368 5
s 6117
= 342 6118
imp 6119 86
all 6120
imp 6121 86
* 1 6118
+ 6123 109
= 17 6124
imp 6125 86
all 6126
imp 6127 86
imp 6128 86
imp 6122 6129
imp 6130 86
= 7 411
imp 6132 86
all 6133
imp 6134 86
= 384 2375
imp 6136 86
all 6137
imp 6138 86
= 390 1170
imp 6140 86
all 6141
imp 6142 86
= 397 467
imp 6143 6144
+ 1170 1
= 6146 381
imp 6147 86
all 6148
imp 6149 86
imp 6150 406
imp 6151 86
imp 6145 6152
imp 6153 86
+ 5912 1
= 6155 381
imp 6156 86
all 6157
imp 6158 86
imp 6159 417
= 420 3577
v n34
s 6162
= 157 6163
imp 6164 86
all 6165
imp 6166 86
imp 6167 461
all 6168
all 6169
s 4162
* 6171 5
s 6172
= 465 6173
imp 6174 86
all 6175
imp 6176 86
* 1 6173
+ 6178 210
= 17 6179
imp 6180 86
all 6181
imp 6182 86
imp 6183 86
imp 6177 6184
imp 6185 86
imp 6186 86
imp 6170 6187
imp 6188 86
imp 6189 86
imp 436 6190
imp 6191 86
imp 6192 86
all 6193
imp 6194 86
imp 6195 86
all 6196
imp 6197 86
imp 6198 575
imp 6199 86
imp 6200 86
imp 6161 6201
imp 6202 86
imp 6203 86
all 6204
imp 6205 86
imp 6206 86
all 6207
imp 6208 86
imp 6209 86
all 6210
imp 6211 86
imp 6212 86
all 6213
imp 6214 86
imp 6143 6215
imp 6216 86
imp 6160 6217
imp 6218 86
* 5 3576
s 6220
+ 6221 1
= 6222 447
imp 6223 86
all 6224
imp 6225 86
+ 452 6220
= 124 6227
imp 6228 86
all 6229
imp 6230 86
imp 6231 86
imp 6226 6232
imp 6233 86
imp 277 6234
imp 715 6235
all 6236
all 6237
imp 6238 752
imp 6239 86
imp 6240 86
imp 436 6241
imp 6242 86
imp 6243 86
all 6244
imp 6245 86
imp 6246 86
all 6247
imp 6248 86
* 764 3576
s 6250
= 7 6251
imp 6252 86
all 6253
imp 6254 86
* 1 6251
+ 6256 5
= 1413 6257
imp 6258 86
all 6259
imp 6260 86
imp 6261 86
imp 6255 6262
imp 6263 86
imp 6264 785
imp 6265 86
imp 6266 86
imp 6249 6267
imp 6268 86
imp 6269 86
imp 710 6270
imp 6271 86
imp 6272 86
imp 6219 6273
imp 6274 86
imp 6275 86
imp 6154 6276
imp 6277 86
imp 6278 86
all 6279
imp 6280 86
imp 6281 86
all 6282
imp 6283 86
imp 6284 86
all 6285
imp 6286 86
imp 6287 86
all 6288
imp 6289 86
imp 6290 86
all 6291
imp 6292 86
imp 6139 6293
imp 6139 86
imp 6295 171
imp 6296 86
imp 6294 6297
imp 6298 86
imp 6299 839
imp 6300 86
imp 6301 86
imp 306 6302
imp 6303 86
imp 6304 86
all 6305
imp 6306 86
imp 6307 86
all 6308
imp 6309 86
imp 6135 6310
all 6311
imp 6312 86
imp 6131 6313
imp 6314 86
imp 6315 86
imp 341 6316
imp 6317 86
imp 6318 86
all 6319
imp 6320 86
imp 6321 86
all 6322
imp 6323 86
imp 6324 839
imp 6325 86
imp 6326 86
imp 306 6327
imp 6328 86
imp 6329 86
all 6330
imp 6331 86
imp 6332 86
all 6333
imp 6334 86
imp 1364 6335
all 6336
imp 6337 86
imp 1360 6338
imp 6339 86
imp 6340 86
imp 341 6341
imp 6342 86
imp 6343 86
all 6344
imp 6345 86
imp 6346 86
all 6347
imp 6348 86
= 1607 919
imp 6350 86
all 6351
imp 6352 86
imp 915 3650
all 6354
all 6355
imp 6356 1792
imp 6357 86
imp 6358 86
imp 436 6359
imp 6360 86
imp 6361 86
all 6362
imp 6363 86
imp 6364 86
all 6365
imp 6366 86
imp 6367 3682
imp 6368 86
imp 6369 86
imp 1760 6370
imp 6371 86
imp 6372 86
imp 3634 6373
imp 6374 86
imp 6375 86
imp 3567 6376
imp 6377 86
imp 6378 86
all 6379
imp 6380 86
imp 6381 86
all 6382
imp 6383 86
imp 6384 86
all 6385
imp 6386 86
imp 6387 86
all 6388
imp 6389 86
imp 6390 86
all 6391
imp 6392 86
imp 6353 6393
imp 6353 86
imp 6395 171
imp 6396 86
imp 6394 6397
imp 6398 86
imp 6399 839
imp 6400 86
imp 6401 86
imp 306 6402
imp 6403 86
imp 6404 86
all 6405
imp 6406 86
imp 6407 86
all 6408
imp 6409 86
imp 3548 6410
all 6411
imp 6412 86
imp 3544 6413
imp 6414 86
imp 6415 86
imp 341 6416
imp 6417 86
imp 6418 86
all 6419
imp 6420 86
imp 6421 86
all 6422
imp 6423 86
imp 6424 1880
imp 6425 86
imp 6426 86
imp 6349 6427
imp 6428 86
imp 6429 86
all 6430
imp 6431 86
imp 6432 86
all 6433
imp 6434 86
imp 6116 6435
all 6436
imp 1132 5820
all 6438
imp 6439 86
imp 1128 6440
imp 6441 86
imp 6442 86
imp 341 6443
imp 6444 86
imp 6445 86
all 6446
imp 6447 86
imp 6448 86
all 6449
imp 6450 86
imp 6451 839
imp 6452 86
imp 6453 86
imp 306 6454
imp 6455 86
imp 6456 86
all 6457
imp 6458 86
imp 6459 86
all 6460
imp 6461 86
imp 1113 6462
all 6463
imp 6464 86
imp 1109 6465
imp 6466 86
imp 6467 86
imp 341 6468
imp 6469 86
imp 6470 86
all 6471
imp 6472 86
imp 6473 86
all 6474
imp 6475 86
= 384 1405
imp 6477 86
all 6478
imp 6479 86
= 390 3585
imp 6481 86
all 6482
imp 6483 86
= 397 1170
imp 6484 6485
+ 3585 1
= 6487 381
imp 6488 86
all 6489
imp 6490 86
imp 6491 406
imp 6492 86
imp 6486 6493
imp 6494 86
+ 3586 1
= 6496 381
imp 6497 86
all 6498
imp 6499 86
imp 6500 417
= 420 2727
v n35
s 6503
= 157 6504
imp 6505 86
all 6506
imp 6507 86
imp 6508 461
all 6509
all 6510
s 5691
* 6512 5
s 6513
= 465 6514
imp 6515 86
all 6516
imp 6517 86
* 1 6514
+ 6519 210
= 17 6520
imp 6521 86
all 6522
imp 6523 86
imp 6524 86
imp 6518 6525
imp 6526 86
imp 6527 86
imp 6511 6528
imp 6529 86
imp 6530 86
imp 436 6531
imp 6532 86
imp 6533 86
all 6534
imp 6535 86
imp 6536 86
all 6537
imp 6538 86
imp 6539 575
imp 6540 86
imp 6541 86
imp 6502 6542
imp 6543 86
imp 6544 86
all 6545
imp 6546 86
imp 6547 86
all 6548
imp 6549 86
imp 6550 86
all 6551
imp 6552 86
imp 6553 86
all 6554
imp 6555 86
imp 6484 6556
imp 6557 86
imp 6501 6558
imp 6559 86
* 5 1413
s 6561
+ 6562 1
= 6563 447
imp 6564 86
all 6565
imp 6566 86
+ 452 6561
= 124 6568
imp 6569 86
all 6570
imp 6571 86
imp 6572 86
imp 6567 6573
imp 6574 86
imp 277 6575
imp 715 6576
all 6577
all 6578
imp 6579 752
imp 6580 86
imp 6581 86
imp 436 6582
imp 6583 86
imp 6584 86
all 6585
imp 6586 86
imp 6587 86
all 6588
imp 6589 86
* 764 1413
s 6591
= 7 6592
imp 6593 86
all 6594
imp 6595 86
* 1 6592
+ 6597 5
= 3945 6598
imp 6599 86
all 6600
imp 6601 86
imp 6602 86
imp 6596 6603
imp 6604 86
imp 6605 785
imp 6606 86
imp 6607 86
imp 6590 6608
imp 6609 86
imp 6610 86
imp 710 6611
imp 6612 86
imp 6613 86
imp 6560 6614
imp 6615 86
imp 6616 86
imp 6495 6617
imp 6618 86
imp 6619 86
all 6620
imp 6621 86
imp 6622 86
all 6623
imp 6624 86
imp 6625 86
all 6626
imp 6627 86
imp 6628 86
all 6629
imp 6630 86
imp 6631 86
all 6632
imp 6633 86
imp 6480 6634
imp 6480 86
imp 6636 171
imp 6637 86
imp 6635 6638
imp 6639 86
imp 6640 839
imp 6641 86
imp 6642 86
imp 306 6643
imp 6644 86
imp 6645 86
all 6646
imp 6647 86
imp 6648 86
all 6649
imp 6650 86
imp 1385 6651
all 6652
imp 6653 86
imp 1381 6654
imp 6655 86
imp 6656 86
imp 341 6657
imp 6658 86
imp 6659 86
all 6660
imp 6661 86
imp 6662 86
all 6663
imp 6664 86
imp 6665 839
imp 6666 86
imp 6667 86
imp 306 6668
imp 6669 86
imp 6670 86
all 6671
imp 6672 86
imp 6673 86
all 6674
imp 6675 86
imp 1364 6676
all 6677
imp 6678 86
imp 1360 6679
imp 6680 86
imp 6681 86
imp 341 6682
imp 6683 86
imp 6684 86
all 6685
imp 6686 86
imp 6687 86
all 6688
imp 6689 86
= 1607 1627
imp 6691 86
all 6692
imp 6693 86
imp 915 1485
all 6695
all 6696
imp 6697 1792
imp 6698 86
imp 6699 86
imp 436 6700
imp 6701 86
imp 6702 86
all 6703
imp 6704 86
imp 6705 86
all 6706
imp 6707 86
imp 6708 2801
imp 6709 86
imp 6710 86
imp 1760 6711
imp 6712 86
imp 6713 86
imp 2783 6714
imp 6715 86
imp 6716 86
imp 2718 6717
imp 6718 86
imp 6719 86
all 6720
imp 6721 86
imp 6722 86
all 6723
imp 6724 86
imp 6725 86
all 6726
imp 6727 86
imp 6728 86
all 6729
imp 6730 86
imp 6731 86
all 6732
imp 6733 86
imp 6694 6734
imp 6694 86
imp 6736 171
imp 6737 86
imp 6735 6738
imp 6739 86
imp 6740 839
imp 6741 86
imp 6742 86
imp 306 6743
imp 6744 86
imp 6745 86
all 6746
imp 6747 86
imp 6748 86
all 6749
imp 6750 86
imp 1604 6751
all 6752
imp 6753 86
imp 1039 6754
imp 6755 86
imp 6756 86
imp 341 6757
imp 6758 86
imp 6759 86
all 6760
imp 6761 86
imp 6762 86
all 6763
imp 6764 86
imp 6765 1880
imp 6766 86
imp 6767 86
imp 6690 6768
imp 6769 86
imp 6770 86
all 6771
imp 6772 86
imp 6773 86
all 6774
imp 6775 86
imp 6476 6776
all 6777
all 6778
imp 1248 6267
imp 6780 86
imp 6781 86
imp 710 6782
imp 6783 86
imp 6784 86
imp 6219 6785
imp 6786 86
imp 6787 86
imp 6154 6788
imp 6789 86
imp 6790 86
all 6791
imp 6792 86
imp 6793 86
all 6794
imp 6795 86
imp 6796 86
all 6797
imp 6798 86
imp 6799 86
all 6800
imp 6801 86
imp 6802 86
all 6803
imp 6804 86
imp 6139 6805
imp 6806 6297
imp 6807 86
imp 6808 839
imp 6809 86
imp 6810 86
imp 306 6811
imp 6812 86
imp 6813 86
all 6814
imp 6815 86
imp 6816 86
all 6817
imp 6818 86
imp 1132 6819
all 6820
imp 6821 86
imp 1128 6822
imp 6823 86
imp 6824 86
imp 341 6825
imp 6826 86
imp 6827 86
all 6828
imp 6829 86
imp 6830 86
all 6831
imp 6832 86
imp 6833 839
imp 6834 86
imp 6835 86
imp 306 6836
imp 6837 86
imp 6838 86
all 6839
imp 6840 86
imp 6841 86
all 6842
imp 6843 86
imp 1113 6844
all 6845
imp 6846 86
imp 1109 6847
imp 6848 86
imp 6849 86
imp 341 6850
imp 6851 86
imp 6852 86
all 6853
imp 6854 86
imp 6855 86
all 6856
imp 6857 86
= 384 1642
imp 6859 86
all 6860
imp 6861 86
= 390 1421
imp 6863 86
all 6864
imp 6865 86
= 397 3585
imp 6866 6867
+ 1421 1
= 6869 381
imp 6870 86
all 6871
imp 6872 86
imp 6873 406
imp 6874 86
imp 6868 6875
imp 6876 86
+ 2735 1
= 6878 381
imp 6879 86
all 6880
imp 6881 86
imp 6882 417
= 420 3946
v n36
s 6885
= 157 6886
imp 6887 86
all 6888
imp 6889 86
imp 6890 461
all 6891
all 6892
s 6163
* 6894 5
s 6895
= 465 6896
imp 6897 86
all 6898
imp 6899 86
* 1 6896
+ 6901 210
= 17 6902
imp 6903 86
all 6904
imp 6905 86
imp 6906 86
imp 6900 6907
imp 6908 86
imp 6909 86
imp 6893 6910
imp 6911 86
imp 6912 86
imp 436 6913
imp 6914 86
imp 6915 86
all 6916
imp 6917 86
imp 6918 86
all 6919
imp 6920 86
imp 6921 575
imp 6922 86
imp 6923 86
imp 6884 6924
imp 6925 86
imp 6926 86
all 6927
imp 6928 86
imp 6929 86
all 6930
imp 6931 86
imp 6932 86
all 6933
imp 6934 86
imp 6935 86
all 6936
imp 6937 86
imp 6866 6938
imp 6939 86
imp 6883 6940
imp 6941 86
* 764 3945
s 6943
= 7 6944
imp 6945 86
all 6946
imp 6947 86
* 1 6944
+ 6949 5
= 4161 6950
imp 6951 86
all 6952
imp 6953 86
imp 6954 86
imp 6948 6955
imp 6956 86
imp 6957 785
imp 6958 86
imp 6959 86
imp 1499 6960
imp 6961 86
imp 6962 86
imp 710 6963
imp 6964 86
imp 6965 86
imp 6942 6966
imp 6967 86
imp 6968 86
imp 6877 6969
imp 6970 86
imp 6971 86
all 6972
imp 6973 86
imp 6974 86
all 6975
imp 6976 86
imp 6977 86
all 6978
imp 6979 86
imp 6980 86
all 6981
imp 6982 86
imp 6983 86
all 6984
imp 6985 86
imp 6862 6986
imp 6862 86
imp 6988 171
imp 6989 86
imp 6987 6990
imp 6991 86
imp 6992 839
imp 6993 86
imp 6994 86
imp 306 6995
imp 6996 86
imp 6997 86
all 6998
imp 6999 86
imp 7000 86
all 7001
imp 7002 86
imp 1385 7003
all 7004
imp 7005 86
imp 1381 7006
imp 7007 86
imp 7008 86
imp 341 7009
imp 7010 86
imp 7011 86
all 7012
imp 7013 86
imp 7014 86
all 7015
imp 7016 86
imp 7017 839
imp 7018 86
imp 7019 86
imp 306 7020
imp 7021 86
imp 7022 86
all 7023
imp 7024 86
imp 7025 86
all 7026
imp 7027 86
imp 1364 7028
all 7029
imp 7030 86
imp 1360 7031
imp 7032 86
imp 7033 86
imp 341 7034
imp 7035 86
imp 7036 86
all 7037
imp 7038 86
imp 7039 86
all 7040
imp 7041 86
= 1607 2352
imp 7043 86
all 7044
imp 7045 86
imp 1803 4050
imp 7047 86
imp 7048 86
imp 1760 7049
imp 7050 86
imp 7051 86
imp 4002 7052
imp 7053 86
imp 7054 86
imp 3937 7055
imp 7056 86
imp 7057 86
all 7058
imp 7059 86
imp 7060 86
all 7061
imp 7062 86
imp 7063 86
all 7064
imp 7065 86
imp 7066 86
all 7067
imp 7068 86
imp 7069 86
all 7070
imp 7071 86
imp 7046 7072
imp 7046 86
imp 7074 171
imp 7075 86
imp 7073 7076
imp 7077 86
imp 7078 839
imp 7079 86
imp 7080 86
imp 306 7081
imp 7082 86
imp 7083 86
all 7084
imp 7085 86
imp 7086 86
all 7087
imp 7088 86
imp 1604 7089
all 7090
imp 7091 86
imp 1039 7092
imp 7093 86
imp 7094 86
imp 341 7095
imp 7096 86
imp 7097 86
all 7098
imp 7099 86
imp 7100 86
all 7101
imp 7102 86
imp 7103 1880
imp 7104 86
imp 7105 86
imp 7042 7106
imp 7107 86
imp 7108 86
all 7109
imp 7110 86
imp 7111 86
all 7112
imp 7113 86
imp 6858 7114
all 7115
all 7116
all 7117
imp 1248 6608
imp 7119 86
imp 7120 86
imp 710 7121
imp 7122 86
imp 7123 86
imp 1218 7124
imp 7125 86
imp 7126 86
imp 1151 7127
imp 7128 86
imp 7129 86
all 7130
imp 7131 86
imp 7132 86
all 7133
imp 7134 86
imp 7135 86
all 7136
imp 7137 86
imp 7138 86
all 7139
imp 7140 86
imp 7141 86
all 7142
imp 7143 86
imp 1136 7144
imp 7145 1296
imp 7146 86
imp 7147 839
imp 7148 86
imp 7149 86
imp 306 7150
imp 7151 86
imp 7152 86
all 7153
imp 7154 86
imp 7155 86
all 7156
imp 7157 86
imp 1132 7158
all 7159
imp 7160 86
imp 1128 7161
imp 7162 86
imp 7163 86
imp 341 7164
imp 7165 86
imp 7166 86
all 7167
imp 7168 86
imp 7169 86
all 7170
imp 7171 86
imp 7172 839
imp 7173 86
imp 7174 86
imp 306 7175
imp 7176 86
imp 7177 86
all 7178
imp 7179 86
imp 7180 86
all 7181
imp 7182 86
imp 1113 7183
all 7184
imp 7185 86
imp 1109 7186
imp 7187 86
imp 7188 86
imp 341 7189
imp 7190 86
imp 7191 86
all 7192
imp 7193 86
imp 7194 86
all 7195
imp 7196 86
* 764 4161
s 7198
= 7 7199
imp 7200 86
all 7201
imp 7202 86
* 1 7199
+ 7204 5
= 5690 7205
imp 7206 86
all 7207
imp 7208 86
imp 7209 86
imp 7203 7210
imp 7211 86
imp 7212 785
imp 7213 86
imp 7214 86
imp 1499 7215
imp 7216 86
imp 7217 86
imp 710 7218
imp 7219 86
imp 7220 86
imp 1469 7221
imp 7222 86
imp 7223 86
imp 1404 7224
imp 7225 86
imp 7226 86
all 7227
imp 7228 86
imp 7229 86
all 7230
imp 7231 86
imp 7232 86
all 7233
imp 7234 86
imp 7235 86
all 7236
imp 7237 86
imp 7238 86
all 7239
imp 7240 86
imp 1389 7241
imp 7242 1548
imp 7243 86
imp 7244 839
imp 7245 86
imp 7246 86
imp 306 7247
imp 7248 86
imp 7249 86
all 7250
imp 7251 86
imp 7252 86
all 7253
imp 7254 86
imp 1385 7255
all 7256
imp 7257 86
imp 1381 7258
imp 7259 86
imp 7260 86
imp 341 7261
imp 7262 86
imp 7263 86
all 7264
imp 7265 86
imp 7266 86
all 7267
imp 7268 86
imp 7269 839
imp 7270 86
imp 7271 86
imp 306 7272
imp 7273 86
imp 7274 86
all 7275
imp 7276 86
imp 7277 86
all 7278
imp 7279 86
imp 1364 7280
all 7281
imp 7282 86
imp 1360 7283
imp 7284 86
imp 7285 86
imp 341 7286
imp 7287 86
imp 7288 86
all 7289
imp 7290 86
imp 7291 86
all 7292
imp 7293 86
imp 1803 4236
imp 7295 86
imp 7296 86
imp 1760 7297
imp 7298 86
imp 7299 86
imp 1690 7300
imp 7301 86
imp 7302 86
imp 1626 7303
imp 7304 86
imp 7305 86
all 7306
imp 7307 86
imp 7308 86
all 7309
imp 7310 86
imp 7311 86
all 7312
imp 7313 86
imp 7314 86
all 7315
imp 7316 86
imp 7317 86
all 7318
imp 7319 86
imp 1611 7320
imp 7321 1851
imp 7322 86
imp 7323 839
imp 7324 86
imp 7325 86
imp 306 7326
imp 7327 86
imp 7328 86
all 7329
imp 7330 86
imp 7331 86
all 7332
imp 7333 86
imp 1604 7334
all 7335
imp 7336 86
imp 1039 7337
imp 7338 86
imp 7339 86
imp 341 7340
imp 7341 86
imp 7342 86
all 7343
imp 7344 86
imp 7345 86
all 7346
imp 7347 86
imp 7348 1880
imp 7349 86
imp 7350 86
imp 7294 7351
imp 7352 86
imp 7353 86
all 7354
imp 7355 86
imp 7356 86
all 7357
imp 7358 86
imp 7197 7359
all 7360
all 7361
all 7362
all 7363
= 4161 1256
imp 7365 86
all 7366
imp 7367 86
imp 7368 86
imp 1254 7369
imp 7370 86
imp 7371 785
imp 7372 86
imp 7373 86
imp 1248 7374
imp 7375 86
imp 7376 86
imp 710 7377
imp 7378 86
imp 7379 86
imp 1218 7380
imp 7381 86
imp 7382 86
imp 1151 7383
imp 7384 86
imp 7385 86
all 7386
imp 7387 86
imp 7388 86
all 7389
imp 7390 86
imp 7391 86
all 7392
imp 7393 86
imp 7394 86
all 7395
imp 7396 86
imp 7397 86
all 7398
imp 7399 86
imp 1136 7400
imp 7401 1296
imp 7402 86
imp 7403 839
imp 7404 86
imp 7405 86
imp 306 7406
imp 7407 86
imp 7408 86
all 7409
imp 7410 86
imp 7411 86
all 7412
imp 7413 86
imp 1132 7414
all 7415
imp 7416 86
imp 1128 7417
imp 7418 86
imp 7419 86
imp 341 7420
imp 7421 86
imp 7422 86
all 7423
imp 7424 86
imp 7425 86
all 7426
imp 7427 86
imp 7428 839
imp 7429 86
imp 7430 86
imp 306 7431
imp 7432 86
imp 7433 86
all 7434
imp 7435 86
imp 7436 86
all 7437
imp 7438 86
imp 1113 7439
all 7440
imp 7441 86
imp 1109 7442
imp 7443 86
imp 7444 86
imp 341 7445
imp 7446 86
imp 7447 86
all 7448
imp 7449 86
imp 7450 86
all 7451
imp 7452 86
= 6162 1508
imp 7454 86
all 7455
imp 7456 86
imp 7457 86
imp 1505 7458
imp 7459 86
imp 7460 785
imp 7461 86
imp 7462 86
imp 1499 7463
imp 7464 86
imp 7465 86
imp 710 7466
imp 7467 86
imp 7468 86
imp 1469 7469
imp 7470 86
imp 7471 86
imp 1404 7472
imp 7473 86
imp 7474 86
all 7475
imp 7476 86
imp 7477 86
all 7478
imp 7479 86
imp 7480 86
all 7481
imp 7482 86
imp 7483 86
all 7484
imp 7485 86
imp 7486 86
all 7487
imp 7488 86
imp 1389 7489
imp 7490 1548
imp 7491 86
imp 7492 839
imp 7493 86
imp 7494 86
imp 306 7495
imp 7496 86
imp 7497 86
all 7498
imp 7499 86
imp 7500 86
all 7501
imp 7502 86
imp 1385 7503
all 7504
imp 7505 86
imp 1381 7506
imp 7507 86
imp 7508 86
imp 341 7509
imp 7510 86
imp 7511 86
all 7512
imp 7513 86
imp 7514 86
all 7515
imp 7516 86
imp 7517 839
imp 7518 86
imp 7519 86
imp 306 7520
imp 7521 86
imp 7522 86
all 7523
imp 7524 86
imp 7525 86
all 7526
imp 7527 86
imp 1364 7528
all 7529
imp 7530 86
imp 1360 7531
imp 7532 86
imp 7533 86
imp 341 7534
imp 7535 86
imp 7536 86
all 7537
imp 7538 86
imp 7539 86
all 7540
imp 7541 86
= 3576 1811
imp 7543 86
all 7544
imp 7545 86
imp 7546 86
imp 1809 7547
imp 7548 86
imp 7549 785
imp 7550 86
imp 7551 86
imp 1803 7552
imp 7553 86
imp 7554 86
imp 1760 7555
imp 7556 86
imp 7557 86
imp 1690 7558
imp 7559 86
imp 7560 86
imp 1626 7561
imp 7562 86
imp 7563 86
all 7564
imp 7565 86
imp 7566 86
all 7567
imp 7568 86
imp 7569 86
all 7570
imp 7571 86
imp 7572 86
all 7573
imp 7574 86
imp 7575 86
all 7576
imp 7577 86
imp 1611 7578
imp 7579 1851
imp 7580 86
imp 7581 839
imp 7582 86
imp 7583 86
imp 306 7584
imp 7585 86
imp 7586 86
all 7587
imp 7588 86
imp 7589 86
all 7590
imp 7591 86
imp 1604 7592
all 7593
imp 7594 86
imp 1039 7595
imp 7596 86
imp 7597 86
imp 341 7598
imp 7599 86
imp 7600 86
all 7601
imp 7602 86
imp 7603 86
all 7604
imp 7605 86
imp 7606 1880
imp 7607 86
imp 7608 86
imp 7542 7609
imp 7610 86
imp 7611 86
all 7612
imp 7613 86
imp 7614 86
all 7615
imp 7616 86
imp 7453 7617
all 7618
all 7619
all 7620
all 7621
all 7622
spec 1898 376 4517
spec 7623 359 7624
spec 7364 539 7625
spec 7118 210 7626
spec 6779 539 7627
spec 6437 109 7628
spec 6102 17 7629
mp 3128 7630 4517
* 2661 5
+ 17 7632
= 109 7633
* 764 538
* 7635 17
+ 109 7636
= 124 7637
= 209 1115
imp 7639 86
all 7640
imp 7641 86
+ 1120 124
= 17 7643
imp 7644 86
all 7645
imp 7646 86
imp 7647 86
imp 7642 7648
imp 7649 86
imp 6249 4236
imp 7651 86
imp 7652 86
imp 710 7653
imp 7654 86
imp 7655 86
imp 6219 7656
imp 7657 86
imp 7658 86
imp 6154 7659
imp 7660 86
imp 7661 86
all 7662
imp 7663 86
imp 7664 86
all 7665
imp 7666 86
imp 7667 86
all 7668
imp 7669 86
imp 7670 86
all 7671
imp 7672 86
imp 7673 86
all 7674
imp 7675 86
imp 6139 7676
imp 7677 6297
imp 7678 86
imp 7679 839
imp 7680 86
imp 7681 86
imp 306 7682
imp 7683 86
imp 7684 86
all 7685
imp 7686 86
imp 7687 86
all 7688
imp 7689 86
imp 6135 7690
all 7691
imp 7692 86
imp 6131 7693
imp 7694 86
imp 7695 86
imp 341 7696
imp 7697 86
imp 7698 86
all 7699
imp 7700 86
imp 7701 86
all 7702
imp 7703 86
imp 7704 839
imp 7705 86
imp 7706 86
imp 306 7707
imp 7708 86
imp 7709 86
all 7710
imp 7711 86
imp 7712 86
all 7713
imp 7714 86
imp 1132 7715
all 7716
imp 7717 86
imp 7650 7718
imp 7719 86
imp 7720 86
imp 341 7721
imp 7722 86
imp 7723 86
all 7724
imp 7725 86
imp 7726 86
all 7727
imp 7728 86
+ 109 597
s 7730
+ 7731 1
= 7732 919
imp 7733 86
all 7734
imp 7735 86
= 465 398
imp 7737 86
all 7738
imp 7739 86
imp 7740 602
+ 398 1
= 7742 210
imp 7743 86
all 7744
imp 7745 86
+ 646 109
= 7747 381
= 157 1169
imp 7749 86
all 7750
imp 7751 86
imp 7752 461
all 7753
all 7754
* 2384 5
s 7756
= 209 7757
imp 7758 86
all 7759
imp 7760 86
* 1 7757
+ 7762 124
= 17 7763
imp 7764 86
all 7765
imp 7766 86
imp 7767 86
imp 7761 7768
imp 7769 86
imp 7770 86
imp 7755 7771
imp 7772 86
imp 7773 86
imp 436 7774
imp 7775 86
imp 7776 86
all 7777
imp 7778 86
imp 7779 86
all 7780
imp 7781 86
imp 7782 686
imp 7783 86
imp 7784 86
imp 645 7785
imp 7786 86
imp 7787 86
imp 7748 7788
imp 7789 86
imp 7790 86
all 7791
imp 7792 86
imp 7793 86
all 7794
imp 7795 86
imp 7796 86
all 7797
imp 7798 86
imp 7799 86
all 7800
imp 7801 86
imp 7746 7802
imp 7803 86
imp 7741 7804
imp 7805 86
imp 1706 3650
all 7807
all 7808
imp 7809 1725
imp 7810 86
imp 7811 86
imp 436 7812
imp 7813 86
imp 7814 86
all 7815
imp 7816 86
imp 7817 86
all 7818
imp 7819 86
imp 7820 3794
imp 7821 86
imp 7822 86
imp 7806 7823
imp 7824 86
imp 7825 86
imp 3634 7826
imp 7827 86
imp 7828 86
imp 3567 7829
imp 7830 86
imp 7831 86
all 7832
imp 7833 86
imp 7834 86
all 7835
imp 7836 86
imp 7837 86
all 7838
imp 7839 86
imp 7840 86
all 7841
imp 7842 86
imp 7843 86
all 7844
imp 7845 86
imp 7736 7846
imp 7736 86
imp 7848 171
imp 7849 86
imp 7847 7850
imp 7851 86
imp 7852 839
imp 7853 86
imp 7854 86
imp 306 7855
imp 7856 86
imp 7857 86
all 7858
imp 7859 86
imp 7860 86
all 7861
imp 7862 86
imp 3548 7863
all 7864
imp 7865 86
imp 3544 7866
imp 7867 86
imp 7868 86
imp 341 7869
imp 7870 86
imp 7871 86
all 7872
imp 7873 86
imp 7874 86
all 7875
imp 7876 86
= 210 8
imp 7878 86
imp 7877 7879
imp 7880 86
imp 7881 86
imp 7729 7882
imp 7883 86
imp 7884 86
all 7885
imp 7886 86
imp 7887 86
all 7888
+ 539 1
s 764
* 7891 5
s 7892
= 7890 7893
imp 7894 86
all 7895
imp 7896 86
* 1 7893
+ 7898 538
= 17 7899
imp 7900 86
all 7901
imp 7902 86
imp 7903 86
imp 7897 7904
imp 7905 86
= 7 360
imp 7907 86
all 7908
imp 7909 86
imp 5200 2801
imp 7911 86
imp 7912 86
imp 710 7913
imp 7914 86
imp 7915 86
imp 4218 7916
imp 7917 86
imp 7918 86
imp 4153 7919
imp 7920 86
imp 7921 86
all 7922
imp 7923 86
imp 7924 86
all 7925
imp 7926 86
imp 7927 86
all 7928
imp 7929 86
imp 7930 86
all 7931
imp 7932 86
imp 7933 86
all 7934
imp 7935 86
imp 4138 7936
imp 7937 4266
imp 7938 86
imp 7939 839
imp 7940 86
imp 7941 86
imp 306 7942
imp 7943 86
imp 7944 86
all 7945
imp 7946 86
imp 7947 86
all 7948
imp 7949 86
imp 5170 7950
all 7951
imp 7952 86
imp 5166 7953
imp 7954 86
imp 7955 86
imp 341 7956
imp 7957 86
imp 7958 86
all 7959
imp 7960 86
imp 7961 86
all 7962
imp 7963 86
imp 7964 839
imp 7965 86
imp 7966 86
imp 306 7967
imp 7968 86
imp 7969 86
all 7970
imp 7971 86
imp 7972 86
all 7973
imp 7974 86
imp 7910 7975
all 7976
imp 7977 86
imp 7906 7978
imp 7979 86
imp 7980 86
imp 341 7981
imp 7982 86
imp 7983 86
all 7984
imp 7985 86
imp 7986 86
all 7987
imp 7988 86
= 342 3196
imp 7990 86
all 7991
imp 7992 86
+ 3201 109
= 17 7994
imp 7995 86
all 7996
imp 7997 86
imp 7998 86
imp 7993 7999
imp 8000 86
imp 5777 4050
imp 8002 86
imp 8003 86
imp 710 8004
imp 8005 86
imp 8006 86
imp 5747 8007
imp 8008 86
imp 8009 86
imp 5682 8010
imp 8011 86
imp 8012 86
all 8013
imp 8014 86
imp 8015 86
all 8016
imp 8017 86
imp 8018 86
all 8019
imp 8020 86
imp 8021 86
all 8022
imp 8023 86
imp 8024 86
all 8025
imp 8026 86
imp 5667 8027
imp 8028 5807
imp 8029 86
imp 8030 839
imp 8031 86
imp 8032 86
imp 306 8033
imp 8034 86
imp 8035 86
all 8036
imp 8037 86
imp 8038 86
all 8039
imp 8040 86
imp 5663 8041
all 8042
imp 8043 86
imp 5659 8044
imp 8045 86
imp 8046 86
imp 341 8047
imp 8048 86
imp 8049 86
all 8050
imp 8051 86
imp 8052 86
all 8053
imp 8054 86
imp 8055 839
imp 8056 86
imp 8057 86
imp 306 8058
imp 8059 86
imp 8060 86
all 8061
imp 8062 86
imp 8063 86
all 8064
imp 8065 86
imp 3213 8066
all 8067
imp 8068 86
imp 8001 8069
imp 8070 86
imp 8071 86
imp 341 8072
imp 8073 86
imp 8074 86
all 8075
imp 8076 86
imp 8077 86
all 8078
imp 8079 86
= 7 1365
imp 8081 86
all 8082
imp 8083 86
* 5317 5
s 8085
= 342 8086
imp 8087 86
all 8088
imp 8089 86
* 1 8086
+ 8091 109
= 17 8092
imp 8093 86
all 8094
imp 8095 86
imp 8096 86
imp 8090 8097
imp 8098 86
= 7 1152
imp 8100 86
all 8101
imp 8102 86
imp 6590 4339
imp 8104 86
imp 8105 86
imp 710 8106
imp 8107 86
imp 8108 86
imp 6560 8109
imp 8110 86
imp 8111 86
imp 6495 8112
imp 8113 86
imp 8114 86
all 8115
imp 8116 86
imp 8117 86
all 8118
imp 8119 86
imp 8120 86
all 8121
imp 8122 86
imp 8123 86
all 8124
imp 8125 86
imp 8126 86
all 8127
imp 8128 86
imp 6480 8129
imp 8130 6638
imp 8131 86
imp 8132 839
imp 8133 86
imp 8134 86
imp 306 8135
imp 8136 86
imp 8137 86
all 8138
imp 8139 86
imp 8140 86
all 8141
imp 8142 86
imp 8103 8143
all 8144
imp 8145 86
imp 8099 8146
imp 8147 86
imp 8148 86
imp 341 8149
imp 8150 86
imp 8151 86
all 8152
imp 8153 86
imp 8154 86
all 8155
imp 8156 86
imp 8157 839
imp 8158 86
imp 8159 86
imp 306 8160
imp 8161 86
imp 8162 86
all 8163
imp 8164 86
imp 8165 86
all 8166
imp 8167 86
imp 8084 8168
all 8169
imp 8170 86
imp 958 8171
imp 8172 86
imp 8173 86
imp 341 8174
imp 8175 86
imp 8176 86
all 8177
imp 8178 86
imp 8179 86
all 8180
imp 8181 86
+ 109 385
s 8183
+ 8184 1
= 8185 1627
imp 8186 86
all 8187
imp 8188 86
= 465 391
imp 8190 86
all 8191
imp 8192 86
imp 8193 602
= 401 210
imp 8195 86
all 8196
imp 8197 86
+ 421 109
= 8199 381
= 209 469
imp 8201 86
all 8202
imp 8203 86
+ 474 124
= 17 8205
imp 8206 86
all 8207
imp 8208 86
imp 8209 86
imp 8204 8210
imp 8211 86
imp 8212 86
imp 464 8213
imp 8214 86
imp 8215 86
imp 436 8216
imp 8217 86
imp 8218 86
all 8219
imp 8220 86
imp 8221 86
all 8222
imp 8223 86
imp 8224 686
imp 8225 86
imp 8226 86
imp 645 8227
imp 8228 86
imp 8229 86
imp 8200 8230
imp 8231 86
imp 8232 86
all 8233
imp 8234 86
imp 8235 86
all 8236
imp 8237 86
imp 8238 86
all 8239
imp 8240 86
imp 8241 86
all 8242
imp 8243 86
imp 8198 8244
imp 8245 86
imp 8194 8246
imp 8247 86
imp 4928 1485
all 8249
all 8250
= 209 4933
imp 8252 86
all 8253
imp 8254 86
+ 4938 124
= 17 8256
imp 8257 86
all 8258
imp 8259 86
imp 8260 86
imp 8255 8261
imp 8262 86
imp 8263 86
imp 8251 8264
imp 8265 86
imp 8266 86
imp 436 8267
imp 8268 86
imp 8269 86
all 8270
imp 8271 86
imp 8272 86
all 8273
imp 8274 86
imp 8275 1518
imp 8276 86
imp 8277 86
imp 8248 8278
imp 8279 86
imp 8280 86
imp 2783 8281
imp 8282 86
imp 8283 86
imp 2718 8284
imp 8285 86
imp 8286 86
all 8287
imp 8288 86
imp 8289 86
all 8290
imp 8291 86
imp 8292 86
all 8293
imp 8294 86
imp 8295 86
all 8296
imp 8297 86
imp 8298 86
all 8299
imp 8300 86
imp 8189 8301
imp 8189 86
imp 8303 171
imp 8304 86
imp 8302 8305
imp 8306 86
imp 8307 839
imp 8308 86
imp 8309 86
imp 306 8310
imp 8311 86
imp 8312 86
all 8313
imp 8314 86
imp 8315 86
all 8316
imp 8317 86
imp 2704 8318
all 8319
imp 8320 86
imp 2700 8321
imp 8322 86
imp 8323 86
imp 341 8324
imp 8325 86
imp 8326 86
all 8327
imp 8328 86
imp 8329 86
all 8330
imp 8331 86
imp 8332 1880
imp 8333 86
imp 8334 86
imp 8182 8335
imp 8336 86
imp 8337 86
all 8338
imp 8339 86
imp 8340 86
all 8341
imp 8342 86
imp 8080 8343
imp 1113 7715
all 8345
imp 8346 86
imp 1109 8347
imp 8348 86
imp 8349 86
imp 341 8350
imp 8351 86
imp 8352 86
all 8353
imp 8354 86
imp 8355 86
all 8356
imp 8357 86
* 5897 5
s 8359
= 342 8360
imp 8361 86
all 8362
imp 8363 86
* 1 8360
+ 8365 109
= 17 8366
imp 8367 86
all 8368
imp 8369 86
imp 8370 86
imp 8364 8371
imp 8372 86
= 7 2375
imp 8374 86
all 8375
imp 8376 86
* 5 3945
s 8378
+ 8379 1
= 8380 447
imp 8381 86
all 8382
imp 8383 86
+ 452 8378
= 124 8385
imp 8386 86
all 8387
imp 8388 86
imp 8389 86
imp 8384 8390
imp 8391 86
imp 277 8392
imp 715 8393
all 8394
all 8395
imp 8396 752
imp 8397 86
imp 8398 86
imp 436 8399
imp 8400 86
imp 8401 86
all 8402
imp 8403 86
imp 8404 86
all 8405
imp 8406 86
imp 8407 6267
imp 8408 86
imp 8409 86
imp 710 8410
imp 8411 86
imp 8412 86
imp 6942 8413
imp 8414 86
imp 8415 86
imp 6877 8416
imp 8417 86
imp 8418 86
all 8419
imp 8420 86
imp 8421 86
all 8422
imp 8423 86
imp 8424 86
all 8425
imp 8426 86
imp 8427 86
all 8428
imp 8429 86
imp 8430 86
all 8431
imp 8432 86
imp 6862 8433
imp 8434 6990
imp 8435 86
imp 8436 839
imp 8437 86
imp 8438 86
imp 306 8439
imp 8440 86
imp 8441 86
all 8442
imp 8443 86
imp 8444 86
all 8445
imp 8446 86
imp 8377 8447
all 8448
imp 8449 86
imp 8373 8450
imp 8451 86
imp 8452 86
imp 341 8453
imp 8454 86
imp 8455 86
all 8456
imp 8457 86
imp 8458 86
all 8459
imp 8460 86
imp 8461 839
imp 8462 86
imp 8463 86
imp 306 8464
imp 8465 86
imp 8466 86
all 8467
imp 8468 86
imp 8469 86
all 8470
imp 8471 86
imp 1364 8472
all 8473
imp 8474 86
imp 1360 8475
imp 8476 86
imp 8477 86
imp 341 8478
imp 8479 86
imp 8480 86
all 8481
imp 8482 86
imp 8483 86
all 8484
imp 8485 86
imp 915 4018
all 8487
all 8488
imp 8489 1792
imp 8490 86
imp 8491 86
imp 436 8492
imp 8493 86
imp 8494 86
all 8495
imp 8496 86
imp 8497 86
all 8498
imp 8499 86
imp 8500 3682
imp 8501 86
imp 8502 86
imp 1760 8503
imp 8504 86
imp 8505 86
imp 4002 8506
imp 8507 86
imp 8508 86
imp 3937 8509
imp 8510 86
imp 8511 86
all 8512
imp 8513 86
imp 8514 86
all 8515
imp 8516 86
imp 8517 86
all 8518
imp 8519 86
imp 8520 86
all 8521
imp 8522 86
imp 8523 86
all 8524
imp 8525 86
imp 7046 8526
imp 8527 7076
imp 8528 86
imp 8529 839
imp 8530 86
imp 8531 86
imp 306 8532
imp 8533 86
imp 8534 86
all 8535
imp 8536 86
imp 8537 86
all 8538
imp 8539 86
imp 5593 8540
all 8541
imp 8542 86
imp 5589 8543
imp 8544 86
imp 8545 86
imp 341 8546
imp 8547 86
imp 8548 86
all 8549
imp 8550 86
imp 8551 86
all 8552
imp 8553 86
imp 8554 1880
imp 8555 86
imp 8556 86
imp 8486 8557
imp 8558 86
imp 8559 86
all 8560
imp 8561 86
imp 8562 86
all 8563
imp 8564 86
imp 8358 8565
all 8566
imp 1132 8143
all 8568
imp 8569 86
imp 1128 8570
imp 8571 86
imp 8572 86
imp 341 8573
imp 8574 86
imp 8575 86
all 8576
imp 8577 86
imp 8578 86
all 8579
imp 8580 86
imp 8581 839
imp 8582 86
imp 8583 86
imp 306 8584
imp 8585 86
imp 8586 86
all 8587
imp 8588 86
imp 8589 86
all 8590
imp 8591 86
imp 1113 8592
all 8593
imp 8594 86
imp 1109 8595
imp 8596 86
imp 8597 86
imp 341 8598
imp 8599 86
imp 8600 86
all 8601
imp 8602 86
imp 8603 86
all 8604
imp 8605 86
= 384 2384
imp 8607 86
all 8608
imp 8609 86
= 390 3577
imp 8611 86
all 8612
imp 8613 86
= 397 1421
imp 8614 8615
+ 3577 1
= 8617 381
imp 8618 86
all 8619
imp 8620 86
imp 8621 406
imp 8622 86
imp 8616 8623
imp 8624 86
+ 3954 1
= 8626 381
imp 8627 86
all 8628
imp 8629 86
imp 8630 417
= 420 4162
v n37
s 8633
= 157 8634
imp 8635 86
all 8636
imp 8637 86
imp 8638 461
all 8639
all 8640
s 6504
* 8642 5
s 8643
= 465 8644
imp 8645 86
all 8646
imp 8647 86
* 1 8644
+ 8649 210
= 17 8650
imp 8651 86
all 8652
imp 8653 86
imp 8654 86
imp 8648 8655
imp 8656 86
imp 8657 86
imp 8641 8658
imp 8659 86
imp 8660 86
imp 436 8661
imp 8662 86
imp 8663 86
all 8664
imp 8665 86
imp 8666 86
all 8667
imp 8668 86
imp 8669 575
imp 8670 86
imp 8671 86
imp 8632 8672
imp 8673 86
imp 8674 86
all 8675
imp 8676 86
imp 8677 86
all 8678
imp 8679 86
imp 8680 86
all 8681
imp 8682 86
imp 8683 86
all 8684
imp 8685 86
imp 8614 8686
imp 8687 86
imp 8631 8688
imp 8689 86
* 5 4161
s 8691
+ 8692 1
= 8693 447
imp 8694 86
all 8695
imp 8696 86
+ 452 8691
= 124 8698
imp 8699 86
all 8700
imp 8701 86
imp 8702 86
imp 8697 8703
imp 8704 86
imp 277 8705
imp 715 8706
all 8707
all 8708
imp 8709 752
imp 8710 86
imp 8711 86
imp 436 8712
imp 8713 86
imp 8714 86
all 8715
imp 8716 86
imp 8717 86
all 8718
imp 8719 86
imp 8720 6608
imp 8721 86
imp 8722 86
imp 710 8723
imp 8724 86
imp 8725 86
imp 8690 8726
imp 8727 86
imp 8728 86
imp 8625 8729
imp 8730 86
imp 8731 86
all 8732
imp 8733 86
imp 8734 86
all 8735
imp 8736 86
imp 8737 86
all 8738
imp 8739 86
imp 8740 86
all 8741
imp 8742 86
imp 8743 86
all 8744
imp 8745 86
imp 8610 8746
imp 8610 86
imp 8748 171
imp 8749 86
imp 8747 8750
imp 8751 86
imp 8752 839
imp 8753 86
imp 8754 86
imp 306 8755
imp 8756 86
imp 8757 86
all 8758
imp 8759 86
imp 8760 86
all 8761
imp 8762 86
imp 1385 8763
all 8764
imp 8765 86
imp 1381 8766
imp 8767 86
imp 8768 86
imp 341 8769
imp 8770 86
imp 8771 86
all 8772
imp 8773 86
imp 8774 86
all 8775
imp 8776 86
imp 8777 839
imp 8778 86
imp 8779 86
imp 306 8780
imp 8781 86
imp 8782 86
all 8783
imp 8784 86
imp 8785 86
all 8786
imp 8787 86
imp 1364 8788
all 8789
imp 8790 86
imp 1360 8791
imp 8792 86
imp 8793 86
imp 341 8794
imp 8795 86
imp 8796 86
all 8797
imp 8798 86
imp 8799 86
all 8800
imp 8801 86
= 1607 411
imp 8803 86
all 8804
imp 8805 86
imp 915 5186
all 8807
all 8808
imp 8809 1792
imp 8810 86
imp 8811 86
imp 436 8812
imp 8813 86
imp 8814 86
all 8815
imp 8816 86
imp 8817 86
all 8818
imp 8819 86
imp 8820 2801
imp 8821 86
imp 8822 86
imp 1760 8823
imp 8824 86
imp 8825 86
imp 4218 8826
imp 8827 86
imp 8828 86
imp 4153 8829
imp 8830 86
imp 8831 86
all 8832
imp 8833 86
imp 8834 86
all 8835
imp 8836 86
imp 8837 86
all 8838
imp 8839 86
imp 8840 86
all 8841
imp 8842 86
imp 8843 86
all 8844
imp 8845 86
imp 8806 8846
imp 8806 86
imp 8848 171
imp 8849 86
imp 8847 8850
imp 8851 86
imp 8852 839
imp 8853 86
imp 8854 86
imp 306 8855
imp 8856 86
imp 8857 86
all 8858
imp 8859 86
imp 8860 86
all 8861
imp 8862 86
imp 1604 8863
all 8864
imp 8865 86
imp 1039 8866
imp 8867 86
imp 8868 86
imp 341 8869
imp 8870 86
imp 8871 86
all 8872
imp 8873 86
imp 8874 86
all 8875
imp 8876 86
imp 8877 1880
imp 8878 86
imp 8879 86
imp 8802 8880
imp 8881 86
imp 8882 86
all 8883
imp 8884 86
imp 8885 86
all 8886
imp 8887 86
imp 8606 8888
all 8889
all 8890
imp 6942 6785
imp 8892 86
imp 8893 86
imp 6877 8894
imp 8895 86
imp 8896 86
all 8897
imp 8898 86
imp 8899 86
all 8900
imp 8901 86
imp 8902 86
all 8903
imp 8904 86
imp 8905 86
all 8906
imp 8907 86
imp 8908 86
all 8909
imp 8910 86
imp 6862 8911
imp 8912 6990
imp 8913 86
imp 8914 839
imp 8915 86
imp 8916 86
imp 306 8917
imp 8918 86
imp 8919 86
all 8920
imp 8921 86
imp 8922 86
all 8923
imp 8924 86
imp 1132 8925
all 8926
imp 8927 86
imp 1128 8928
imp 8929 86
imp 8930 86
imp 341 8931
imp 8932 86
imp 8933 86
all 8934
imp 8935 86
imp 8936 86
all 8937
imp 8938 86
imp 8939 839
imp 8940 86
imp 8941 86
imp 306 8942
imp 8943 86
imp 8944 86
all 8945
imp 8946 86
imp 8947 86
all 8948
imp 8949 86
imp 1113 8950
all 8951
imp 8952 86
imp 1109 8953
imp 8954 86
imp 8955 86
imp 341 8956
imp 8957 86
imp 8958 86
all 8959
imp 8960 86
imp 8961 86
all 8962
imp 8963 86
= 384 467
imp 8965 86
all 8966
imp 8967 86
= 390 2727
imp 8969 86
all 8970
imp 8971 86
= 397 3577
imp 8972 8973
+ 2727 1
= 8975 381
imp 8976 86
all 8977
imp 8978 86
imp 8979 406
imp 8980 86
imp 8974 8981
imp 8982 86
+ 4170 1
= 8984 381
imp 8985 86
all 8986
imp 8987 86
imp 8988 417
= 420 5691
v n38
s 8991
= 157 8992
imp 8993 86
all 8994
imp 8995 86
imp 8996 461
all 8997
all 8998
s 6886
* 9000 5
s 9001
= 465 9002
imp 9003 86
all 9004
imp 9005 86
* 1 9002
+ 9007 210
= 17 9008
imp 9009 86
all 9010
imp 9011 86
imp 9012 86
imp 9006 9013
imp 9014 86
imp 9015 86
imp 8999 9016
imp 9017 86
imp 9018 86
imp 436 9019
imp 9020 86
imp 9021 86
all 9022
imp 9023 86
imp 9024 86
all 9025
imp 9026 86
imp 9027 575
imp 9028 86
imp 9029 86
imp 8990 9030
imp 9031 86
imp 9032 86
all 9033
imp 9034 86
imp 9035 86
all 9036
imp 9037 86
imp 9038 86
all 9039
imp 9040 86
imp 9041 86
all 9042
imp 9043 86
imp 8972 9044
imp 9045 86
imp 8989 9046
imp 9047 86
imp 9048 6966
imp 9049 86
imp 9050 86
imp 8983 9051
imp 9052 86
imp 9053 86
all 9054
imp 9055 86
imp 9056 86
all 9057
imp 9058 86
imp 9059 86
all 9060
imp 9061 86
imp 9062 86
all 9063
imp 9064 86
imp 9065 86
all 9066
imp 9067 86
imp 8968 9068
imp 8968 86
imp 9070 171
imp 9071 86
imp 9069 9072
imp 9073 86
imp 9074 839
imp 9075 86
imp 9076 86
imp 306 9077
imp 9078 86
imp 9079 86
all 9080
imp 9081 86
imp 9082 86
all 9083
imp 9084 86
imp 1385 9085
all 9086
imp 9087 86
imp 1381 9088
imp 9089 86
imp 9090 86
imp 341 9091
imp 9092 86
imp 9093 86
all 9094
imp 9095 86
imp 9096 86
all 9097
imp 9098 86
imp 9099 839
imp 9100 86
imp 9101 86
imp 306 9102
imp 9103 86
imp 9104 86
all 9105
imp 9106 86
imp 9107 86
all 9108
imp 9109 86
imp 1364 9110
all 9111
imp 9112 86
imp 1360 9113
imp 9114 86
imp 9115 86
imp 341 9116
imp 9117 86
imp 9118 86
all 9119
imp 9120 86
imp 9121 86
all 9122
imp 9123 86
= 1607 1152
imp 9125 86
all 9126
imp 9127 86
imp 5747 7052
imp 9129 86
imp 9130 86
imp 5682 9131
imp 9132 86
imp 9133 86
all 9134
imp 9135 86
imp 9136 86
all 9137
imp 9138 86
imp 9139 86
all 9140
imp 9141 86
imp 9142 86
all 9143
imp 9144 86
imp 9145 86
all 9146
imp 9147 86
imp 9128 9148
imp 9128 86
imp 9150 171
imp 9151 86
imp 9149 9152
imp 9153 86
imp 9154 839
imp 9155 86
imp 9156 86
imp 306 9157
imp 9158 86
imp 9159 86
all 9160
imp 9161 86
imp 9162 86
all 9163
imp 9164 86
imp 1604 9165
all 9166
imp 9167 86
imp 1039 9168
imp 9169 86
imp 9170 86
imp 341 9171
imp 9172 86
imp 9173 86
all 9174
imp 9175 86
imp 9176 86
all 9177
imp 9178 86
imp 9179 1880
imp 9180 86
imp 9181 86
imp 9124 9182
imp 9183 86
imp 9184 86
all 9185
imp 9186 86
imp 9187 86
all 9188
imp 9189 86
imp 8964 9190
all 9191
all 9192
all 9193
spec 7364 764 7625
spec 9194 396 9195
spec 8891 764 9196
spec 8567 210 9197
spec 8344 109 9198
mp 7989 9199 4517
* 360 396
* 9201 109
+ 124 9202
= 210 9203
* 897 381
* 9205 124
+ 210 9206
= 538 9207
= 1153 210
imp 9209 86
all 9210
imp 9211 86
imp 9212 903
= 905 765
imp 9214 86
all 9215
imp 9216 86
= 910 1159
imp 1197 979
imp 9219 86
imp 9220 86
imp 9218 9221
imp 9222 86
imp 9223 86
all 9224
imp 9225 86
imp 9226 86
all 9227
imp 9228 86
imp 9229 86
all 9230
imp 9231 86
imp 9232 86
all 9233
imp 9234 86
imp 9217 9235
imp 9236 86
imp 9213 9237
imp 9238 86
imp 1004 1234
all 9240
all 9241
imp 9242 1040
imp 9243 86
imp 9244 86
imp 436 9245
imp 9246 86
imp 9247 86
all 9248
imp 9249 86
imp 9250 86
all 9251
imp 9252 86
imp 9253 1053
imp 9254 86
imp 9255 86
imp 9239 9256
imp 9257 86
imp 9258 86
all 9259
imp 9260 86
imp 9261 86
all 9262
imp 9263 86
imp 9264 839
imp 9265 86
imp 9266 86
imp 306 9267
imp 9268 86
imp 9269 86
all 9270
imp 9271 86
imp 9272 86
all 9273
imp 9274 86
imp 1385 9275
all 9276
imp 9277 86
imp 2210 9278
imp 9279 86
imp 9280 86
imp 341 9281
imp 9282 86
imp 9283 86
all 9284
imp 9285 86
imp 9286 86
all 9287
imp 9288 86
= 4914 1365
imp 9290 86
all 9291
imp 9292 86
imp 9293 903
+ 1365 1
= 9295 735
imp 9296 86
all 9297
imp 9298 86
+ 735 109
= 9300 398
imp 5454 461
all 9302
all 9303
imp 9304 5473
imp 9305 86
imp 9306 86
imp 436 9307
imp 9308 86
imp 9309 86
all 9310
imp 9311 86
imp 9312 86
all 9313
imp 9314 86
imp 9315 976
imp 9316 86
imp 9317 86
imp 4958 9318
imp 9319 86
imp 9320 86
imp 9301 9321
imp 9322 86
imp 9323 86
all 9324
imp 9325 86
imp 9326 86
all 9327
imp 9328 86
imp 9329 86
all 9330
imp 9331 86
imp 9332 86
all 9333
imp 9334 86
imp 9299 9335
imp 9336 86
imp 9294 9337
imp 9338 86
* 5 398
s 9340
+ 9341 1
= 9342 447
imp 9343 86
all 9344
imp 9345 86
+ 452 9340
= 124 9347
imp 9348 86
all 9349
imp 9350 86
imp 9351 86
imp 9346 9352
imp 9353 86
imp 277 9354
imp 499 9355
all 9356
all 9357
= 342 505
imp 9359 86
all 9360
imp 9361 86
+ 510 109
= 17 9363
imp 9364 86
all 9365
imp 9366 86
imp 9367 86
imp 9362 9368
imp 9369 86
imp 9370 86
imp 9358 9371
imp 9372 86
imp 9373 86
imp 436 9374
imp 9375 86
imp 9376 86
all 9377
imp 9378 86
imp 9379 86
all 9380
imp 9381 86
imp 9382 1053
imp 9383 86
imp 9384 86
imp 9339 9385
imp 9386 86
imp 9387 86
all 9388
imp 9389 86
imp 9390 86
all 9391
imp 9392 86
= 538 8
imp 9394 86
imp 9393 9395
imp 9396 86
imp 9397 86
imp 9289 9398
imp 9399 86
imp 9400 86
all 9401
imp 9402 86
imp 9403 86
all 9404
+ 1024 1
= 9406 2330
imp 9407 86
all 9408
imp 9409 86
+ 2335 396
= 17 9411
imp 9412 86
all 9413
imp 9414 86
imp 9415 86
imp 9410 9416
imp 9417 86
= 2359 210
imp 9419 86
all 9420
imp 9421 86
imp 9422 903
= 905 398
imp 9424 86
all 9425
imp 9426 86
= 910 646
= 465 7757
imp 9429 86
all 9430
imp 9431 86
+ 7762 210
= 17 9433
imp 9434 86
all 9435
imp 9436 86
imp 9437 86
imp 9432 9438
imp 9439 86
imp 9440 86
imp 7755 9441
imp 9442 86
imp 9443 86
imp 436 9444
imp 9445 86
imp 9446 86
all 9447
imp 9448 86
imp 9449 86
all 9450
imp 9451 86
imp 9452 979
imp 9453 86
imp 9454 86
imp 9428 9455
imp 9456 86
imp 9457 86
all 9458
imp 9459 86
imp 9460 86
all 9461
imp 9462 86
imp 9463 86
all 9464
imp 9465 86
imp 9466 86
all 9467
imp 9468 86
imp 9427 9469
imp 9470 86
imp 9423 9471
imp 9472 86
imp 1004 2449
all 9474
all 9475
imp 9476 1040
imp 9477 86
imp 9478 86
imp 436 9479
imp 9480 86
imp 9481 86
all 9482
imp 9483 86
imp 9484 86
all 9485
imp 9486 86
imp 9487 1053
imp 9488 86
imp 9489 86
imp 9473 9490
imp 9491 86
imp 9492 86
all 9493
imp 9494 86
imp 9495 86
all 9496
imp 9497 86
imp 9498 839
imp 9499 86
imp 9500 86
imp 306 9501
imp 9502 86
imp 9503 86
all 9504
imp 9505 86
imp 9506 86
all 9507
imp 9508 86
imp 2347 9509
all 9510
imp 9511 86
imp 9418 9512
imp 9513 86
imp 9514 86
imp 341 9515
imp 9516 86
imp 9517 86
all 9518
imp 9519 86
imp 9520 86
all 9521
imp 9522 86
= 412 210
imp 9524 86
all 9525
imp 9526 86
imp 9527 903
= 905 391
imp 9529 86
all 9530
imp 9531 86
= 910 421
imp 494 979
imp 9534 86
imp 9535 86
imp 9533 9536
imp 9537 86
imp 9538 86
all 9539
imp 9540 86
imp 9541 86
all 9542
imp 9543 86
imp 9544 86
all 9545
imp 9546 86
imp 9547 86
all 9548
imp 9549 86
imp 9532 9550
imp 9551 86
imp 9528 9552
imp 9553 86
imp 1004 731
all 9555
all 9556
imp 9557 1040
imp 9558 86
imp 9559 86
imp 436 9560
imp 9561 86
imp 9562 86
all 9563
imp 9564 86
imp 9565 86
all 9566
imp 9567 86
imp 9568 1053
imp 9569 86
imp 9570 86
imp 9554 9571
imp 9572 86
imp 9573 86
all 9574
imp 9575 86
imp 9576 86
all 9577
imp 9578 86
imp 9579 839
imp 9580 86
imp 9581 86
imp 306 9582
imp 9583 86
imp 9584 86
all 9585
imp 9586 86
imp 9587 86
all 9588
imp 9589 86
imp 5299 9590
all 9591
imp 9592 86
imp 5295 9593
imp 9594 86
imp 9595 86
imp 341 9596
imp 9597 86
imp 9598 86
all 9599
imp 9600 86
imp 9601 86
all 9602
imp 9603 86
* 2032 5
s 9605
= 209 9606
imp 9607 86
all 9608
imp 9609 86
* 1 9606
+ 9611 124
= 17 9612
imp 9613 86
all 9614
imp 9615 86
imp 9616 86
imp 9610 9617
imp 9618 86
= 7 385
imp 9620 86
all 9621
imp 9622 86
= 3559 210
imp 9624 86
all 9625
imp 9626 86
imp 9627 903
= 905 646
imp 9629 86
all 9630
imp 9631 86
= 910 1506
= 157 3576
imp 9634 86
all 9635
imp 9636 86
imp 9637 461
all 9638
all 9639
* 3585 5
s 9641
= 465 9642
imp 9643 86
all 9644
imp 9645 86
* 1 9642
+ 9647 210
= 17 9648
imp 9649 86
all 9650
imp 9651 86
imp 9652 86
imp 9646 9653
imp 9654 86
imp 9655 86
imp 9640 9656
imp 9657 86
imp 9658 86
imp 436 9659
imp 9660 86
imp 9661 86
all 9662
imp 9663 86
imp 9664 86
all 9665
imp 9666 86
imp 9667 979
imp 9668 86
imp 9669 86
imp 9633 9670
imp 9671 86
imp 9672 86
all 9673
imp 9674 86
imp 9675 86
all 9676
imp 9677 86
imp 9678 86
all 9679
imp 9680 86
imp 9681 86
all 9682
imp 9683 86
imp 9632 9684
imp 9685 86
imp 9628 9686
imp 9687 86
imp 1004 3650
all 9689
all 9690
imp 9691 1040
imp 9692 86
imp 9693 86
imp 436 9694
imp 9695 86
imp 9696 86
all 9697
imp 9698 86
imp 9699 86
all 9700
imp 9701 86
imp 9702 1053
imp 9703 86
imp 9704 86
imp 9688 9705
imp 9706 86
imp 9707 86
all 9708
imp 9709 86
imp 9710 86
all 9711
imp 9712 86
imp 9713 839
imp 9714 86
imp 9715 86
imp 306 9716
imp 9717 86
imp 9718 86
all 9719
imp 9720 86
imp 9721 86
all 9722
imp 9723 86
imp 9623 9724
all 9725
imp 9726 86
imp 9619 9727
imp 9728 86
imp 9729 86
imp 341 9730
imp 9731 86
imp 9732 86
all 9733
imp 9734 86
imp 9735 86
all 9736
imp 9737 86
+ 919 1
= 9739 597
imp 9740 86
all 9741
imp 9742 86
imp 9743 903
= 604 495
imp 9745 86
all 9746
imp 9747 86
= 609 391
= 465 5401
imp 9750 86
all 9751
imp 9752 86
+ 5406 210
= 17 9754
imp 9755 86
all 9756
imp 9757 86
imp 9758 86
imp 9753 9759
imp 9760 86
imp 9761 86
imp 5399 9762
imp 9763 86
imp 9764 86
imp 436 9765
imp 9766 86
imp 9767 86
all 9768
imp 9769 86
imp 9770 86
all 9771
imp 9772 86
imp 680 976
imp 9774 86
imp 9775 86
imp 9773 9776
imp 9777 86
imp 9778 86
imp 9749 9779
imp 9780 86
imp 9781 86
all 9782
imp 9783 86
imp 9784 86
all 9785
imp 9786 86
imp 9787 86
all 9788
imp 9789 86
imp 9790 86
all 9791
imp 9792 86
imp 9748 9793
imp 9794 86
imp 9744 9795
imp 9796 86
* 5 391
s 9798
+ 9799 1
= 9800 447
imp 9801 86
all 9802
imp 9803 86
+ 452 9798
= 124 9805
imp 9806 86
all 9807
imp 9808 86
imp 9809 86
imp 9804 9810
imp 9811 86
imp 277 9812
imp 715 9813
all 9814
all 9815
= 342 738
imp 9817 86
all 9818
imp 9819 86
+ 743 109
= 17 9821
imp 9822 86
all 9823
imp 9824 86
imp 9825 86
imp 9820 9826
imp 9827 86
imp 9828 86
imp 9816 9829
imp 9830 86
imp 9831 86
imp 436 9832
imp 9833 86
imp 9834 86
all 9835
imp 9836 86
imp 9837 86
all 9838
imp 9839 86
imp 9840 1053
imp 9841 86
imp 9842 86
imp 9797 9843
imp 9844 86
imp 9845 86
all 9846
imp 9847 86
imp 9848 86
all 9849
imp 9850 86
imp 9851 1880
imp 9852 86
imp 9853 86
imp 9738 9854
imp 9855 86
imp 9856 86
all 9857
imp 9858 86
imp 9859 86
all 9860
imp 9861 86
imp 9604 9862
imp 1113 9275
all 9864
imp 9865 86
imp 1109 9866
imp 9867 86
imp 9868 86
imp 341 9869
imp 9870 86
imp 9871 86
all 9872
imp 9873 86
imp 9874 86
all 9875
imp 9876 86
= 1406 210
imp 9878 86
all 9879
imp 9880 86
imp 9881 903
= 905 421
imp 9883 86
all 9884
imp 9885 86
= 910 466
imp 1448 979
imp 9888 86
imp 9889 86
imp 9887 9890
imp 9891 86
imp 9892 86
all 9893
imp 9894 86
imp 9895 86
all 9896
imp 9897 86
imp 9898 86
all 9899
imp 9900 86
imp 9901 86
all 9902
imp 9903 86
imp 9886 9904
imp 9905 86
imp 9882 9906
imp 9907 86
imp 1004 1485
all 9909
all 9910
imp 9911 1040
imp 9912 86
imp 9913 86
imp 436 9914
imp 9915 86
imp 9916 86
all 9917
imp 9918 86
imp 9919 86
all 9920
imp 9921 86
imp 9922 1053
imp 9923 86
imp 9924 86
imp 9908 9925
imp 9926 86
imp 9927 86
all 9928
imp 9929 86
imp 9930 86
all 9931
imp 9932 86
imp 9933 839
imp 9934 86
imp 9935 86
imp 306 9936
imp 9937 86
imp 9938 86
all 9939
imp 9940 86
imp 9941 86
all 9942
imp 9943 86
imp 1364 9944
all 9945
imp 9946 86
imp 1360 9947
imp 9948 86
imp 9949 86
imp 341 9950
imp 9951 86
imp 9952 86
all 9953
imp 9954 86
imp 9955 86
all 9956
imp 9957 86
= 1628 538
imp 9959 86
all 9960
imp 9961 86
imp 9962 903
= 2161 711
imp 9964 86
all 9965
imp 9966 86
= 2166 765
imp 1669 2225
imp 9969 86
imp 9970 86
imp 9968 9971
imp 9972 86
imp 9973 86
all 9974
imp 9975 86
imp 9976 86
all 9977
imp 9978 86
imp 9979 86
all 9980
imp 9981 86
imp 9982 86
all 9983
imp 9984 86
imp 9967 9985
imp 9986 86
imp 9963 9987
imp 9988 86
imp 2250 1776
all 9990
all 9991
imp 9992 2285
imp 9993 86
imp 9994 86
imp 436 9995
imp 9996 86
imp 9997 86
all 9998
imp 9999 86
imp 10000 86
all 10001
imp 10002 86
imp 10003 1053
imp 10004 86
imp 10005 86
imp 9989 10006
imp 10007 86
imp 10008 86
all 10009
imp 10010 86
imp 10011 86
all 10012
imp 10013 86
imp 10014 1880
imp 10015 86
imp 10016 86
imp 9958 10017
imp 10018 86
imp 10019 86
all 10020
imp 10021 86
imp 10022 86
all 10023
imp 10024 86
imp 9877 10025
all 10026
imp 9688 1998
imp 10028 86
imp 10029 86
all 10030
imp 10031 86
imp 10032 86
all 10033
imp 10034 86
imp 10035 839
imp 10036 86
imp 10037 86
imp 306 10038
imp 10039 86
imp 10040 86
all 10041
imp 10042 86
imp 10043 86
all 10044
imp 10045 86
imp 1113 10046
all 10047
imp 10048 86
imp 1109 10049
imp 10050 86
imp 10051 86
imp 341 10052
imp 10053 86
imp 10054 86
all 10055
imp 10056 86
imp 10057 86
all 10058
imp 10059 86
= 3929 210
imp 10061 86
all 10062
imp 10063 86
imp 10064 903
= 905 1159
imp 10066 86
all 10067
imp 10068 86
= 910 1169
= 157 3945
imp 10071 86
all 10072
imp 10073 86
imp 10074 461
all 10075
all 10076
* 3577 5
s 10078
= 465 10079
imp 10080 86
all 10081
imp 10082 86
* 1 10079
+ 10084 210
= 17 10085
imp 10086 86
all 10087
imp 10088 86
imp 10089 86
imp 10083 10090
imp 10091 86
imp 10092 86
imp 10077 10093
imp 10094 86
imp 10095 86
imp 436 10096
imp 10097 86
imp 10098 86
all 10099
imp 10100 86
imp 10101 86
all 10102
imp 10103 86
imp 10104 979
imp 10105 86
imp 10106 86
imp 10070 10107
imp 10108 86
imp 10109 86
all 10110
imp 10111 86
imp 10112 86
all 10113
imp 10114 86
imp 10115 86
all 10116
imp 10117 86
imp 10118 86
all 10119
imp 10120 86
imp 10069 10121
imp 10122 86
imp 10065 10123
imp 10124 86
imp 10125 2121
imp 10126 86
imp 10127 86
all 10128
imp 10129 86
imp 10130 86
all 10131
imp 10132 86
imp 10133 839
imp 10134 86
imp 10135 86
imp 306 10136
imp 10137 86
imp 10138 86
all 10139
imp 10140 86
imp 10141 86
all 10142
imp 10143 86
imp 1364 10144
all 10145
imp 10146 86
imp 1360 10147
imp 10148 86
imp 10149 86
imp 341 10150
imp 10151 86
imp 10152 86
all 10153
imp 10154 86
imp 10155 86
all 10156
imp 10157 86
= 2359 538
imp 10159 86
all 10160
imp 10161 86
imp 10162 903
= 2161 398
imp 10164 86
all 10165
imp 10166 86
= 2166 646
imp 9452 2225
imp 10169 86
imp 10170 86
imp 10168 10171
imp 10172 86
imp 10173 86
all 10174
imp 10175 86
imp 10176 86
all 10177
imp 10178 86
imp 10179 86
all 10180
imp 10181 86
imp 10182 86
all 10183
imp 10184 86
imp 10167 10185
imp 10186 86
imp 10163 10187
imp 10188 86
imp 10189 2299
imp 10190 86
imp 10191 86
all 10192
imp 10193 86
imp 10194 86
all 10195
imp 10196 86
imp 10197 1880
imp 10198 86
imp 10199 86
imp 10158 10200
imp 10201 86
imp 10202 86
all 10203
imp 10204 86
imp 10205 86
all 10206
imp 10207 86
imp 10060 10208
all 10209
all 10210
spec 2322 376 4517
spec 10211 359 10212
spec 10027 396 10213
spec 9863 124 10214
mp 9523 10215 4517
* 618 359
* 10217 210
+ 538 10218
= 396 10219
* 1366 376
* 10221 538
+ 396 10222
= 381 10223
* 10221 5
+ 109 10225
= 210 10226
* 10221 1
+ 17 10228
= 124 10229
* 2032 419
* 10231 396
+ 381 10232
= 1 10233
+ 210 124
= 1 359
refl 381
law 10237
subst 10236 381 10235 4517 10238
+ 538 210
+ 1 10232
= 10240 10241
+ 109 17
= 1 381
refl 396
law 10245
subst 10244 396 10243 4517 10246
+ 124 109
* 10231 1
+ 10248 10249
= 10240 10250
= 1 396
refl 538
law 10253
subst 10252 538 8 4517 10254
= 10240 1
* 10221 8
+ 10243 10257
+ 10226 10229
* 10231 17
+ 124 10260
* 10231 5
+ 109 10262
+ 10261 10263
= 10264 1
* 1 376
* 376 1365
* 1 10267
* 5 376
* 5 10267
+ 17 109
+ 10270 10271
+ 10269 10272
+ 10268 10273
+ 10266 10274
* 10231 18
+ 10248 10276
= 1 10277
= 10277 1
+ 10269 10270
+ 10268 10280
+ 10266 10281
+ 10271 10282
+ 109 124
* 419 597
* 5 10285
* 17 419
* 17 10285
+ 10287 10288
+ 10286 10289
+ 2251 10290
+ 10284 10291
= 10292 1
+ 10270 109
+ 10269 10294
+ 10268 10295
+ 10266 10296
+ 17 10297
+ 10288 124
+ 10287 10299
+ 10286 10300
+ 2251 10301
+ 109 10302
= 10303 1
+ 17 10296
+ 10266 10305
+ 109 10301
+ 2251 10307
+ 2251 1
= 10308 10309
= 10307 1
+ 17 10295
+ 10268 10312
+ 109 10300
+ 10286 10314
+ 10286 1
= 10315 10316
= 10314 1
+ 17 10294
+ 10269 10319
+ 109 10299
+ 10287 10321
+ 10287 1
= 10322 10323
+ 10288 1
+ 109 10325
+ 10288 110
= 10326 10327
+ 124 8
+ 5 125
= 10329 10330
all 10331
spec 34 17 4517
spec 10332 10270 10333
spec 10328 109 10334
refl 10320
law 10336
subst 10324 10319 10272 10335 10337
+ 109 10323
+ 10287 110
= 10339 10340
spec 10332 10269 10333
spec 10341 10294 10342
subst 10318 10320 10273 10338 10343
refl 10313
law 10345
subst 10317 10312 10273 10344 10346
+ 109 10316
+ 10286 110
= 10348 10349
spec 10332 10268 10333
spec 10350 10295 10351
subst 10311 10313 10274 10347 10352
refl 10306
law 10354
subst 10310 10305 10274 10353 10355
+ 109 10309
+ 2251 110
= 10357 10358
spec 10332 10266 10333
spec 10359 10296 10360
subst 10304 10306 10275 10356 10361
+ 109 10282
+ 17 10363
+ 124 10291
+ 109 10365
= 10366 110
= 10365 1
+ 109 10281
+ 10266 10369
+ 124 10290
+ 2251 10371
= 10372 10309
= 10371 1
+ 109 10280
+ 10268 10375
+ 124 10289
+ 10286 10377
= 10378 10316
= 10377 1
+ 109 10270
+ 10269 10381
+ 124 10288
+ 10287 10383
= 10384 10323
+ 1 124
= 125 10386
spec 15 109 4517
spec 10387 10270 10388
refl 10382
law 10390
subst 10385 10381 10294 10389 10391
+ 124 10323
+ 10287 125
= 10393 10394
+ 210 8
+ 5 905
= 10396 10397
all 10398
spec 34 109 4517
spec 10399 10269 10400
spec 10395 10270 10401
subst 10380 10382 10295 10392 10402
refl 10376
law 10404
subst 10379 10375 10295 10403 10405
+ 124 10316
+ 10286 125
= 10407 10408
spec 10399 10268 10400
spec 10409 10280 10410
subst 10374 10376 10296 10406 10411
refl 10370
law 10413
subst 10373 10369 10296 10412 10414
+ 124 10309
+ 2251 125
= 10416 10417
spec 10399 10266 10400
spec 10418 10281 10419
subst 10368 10370 10297 10415 10420
refl 10364
law 10422
subst 10367 10363 10297 10421 10423
+ 10284 1
+ 109 125
= 10425 10426
+ 124 5
+ 10428 1
= 10429 10329
all 10430
spec 23 17 4517
spec 10431 109 10432
spec 10427 10282 10433
subst 10293 10364 10298 10424 10434
subst 10293 10298 10275 10362 10435
+ 10271 10257
+ 10284 10276
= 10438 10425
= 10276 1
+ 376 10267
* 10441 13
+ 419 10285
+ 5 17
* 10443 10444
= 10445 1
+ 10266 10269
+ 10268 10270
+ 10447 10448
+ 2251 10287
+ 10286 10288
+ 10450 10451
= 10452 1
+ 10269 10448
+ 10266 10454
+ 10287 10451
+ 2251 10456
= 10457 10309
+ 10287 10316
+ 10286 10323
= 10459 10460
* 109 1365
+ 10462 8
+ 10462 1
+ 5 10464
= 10463 10465
all 10466
spec 34 10269 4517
spec 10467 10268 10468
spec 10461 10270 10469
refl 10455
law 10471
subst 10458 10454 10281 10470 10472
+ 10450 1
+ 2251 10323
= 10474 10475
* 17 1365
+ 10477 5
+ 10478 1
+ 10477 8
= 10479 10480
all 10481
spec 23 10266 4517
spec 10482 10269 10483
spec 10476 10448 10484
subst 10453 10455 10282 10473 10485
* 376 13
* 10267 13
+ 10487 10488
* 419 10444
* 10285 10444
+ 10490 10491
= 10492 1
+ 10447 10488
+ 10450 10491
= 10495 10474
= 10491 1
* 10267 1
* 10267 5
+ 10498 10499
* 10285 5
* 10285 17
+ 10501 10502
= 10503 1
+ 10268 10499
+ 10286 10502
= 10506 10316
= 10502 1
* 376 3468
* 17 597
* 419 10510
= 10511 1
* 10269 1365
* 10287 1
* 419 1
* 17 10515
= 10514 10516
* 145 1
* 109 56
= 10518 10519
all 10520
spec 83 5 4517
spec 10521 376 10522
spec 10517 1365 10523
* 376 5
* 10525 1365
* 419 17
* 10527 597
* 1 597
= 10528 10529
* 1 419
= 10515 10531
spec 63 376 4517
spec 10532 5 10533
refl 10526
law 10535
subst 10530 10525 10269 10534 10536
= 1 10528
* 10527 1
* 419 67
= 10539 10540
* 1365 5
* 10542 1
* 1365 56
= 10543 10544
all 10545
spec 83 376 4517
spec 10546 5 10547
spec 10541 1365 10548
subst 10538 10526 10509 10549 10536
subst 10512 10526 10513 10537 10550
subst 10512 10513 10270 10524 10551
* 376 10542
* 597 17
* 419 10554
= 10555 10515
* 597 1
= 10557 10529
spec 63 1365 4517
spec 10558 5 10559
refl 10553
law 10561
subst 10556 10542 3468 10560 10562
* 10285 1
* 419 10557
= 10564 10565
spec 10546 1365 10547
spec 10566 5 10567
subst 10508 10553 10509 10563 10568
subst 10508 10509 10270 10552 10569
refl 10505
law 10571
subst 10507 10499 10270 10570 10572
+ 1 10502
= 10503 10574
= 10501 1
* 1 1365
* 376 10577
* 419 1005
= 10579 1
* 10266 1365
* 2251 1
* 5 10515
= 10582 10583
spec 83 1 4517
spec 82 376 10585
spec 10584 1365 10586
* 376 1
* 10588 1365
* 419 5
* 10590 597
= 10591 10529
spec 10532 1 10533
refl 10589
law 10594
subst 10592 10588 10266 10593 10595
= 1 10591
* 10590 1
* 419 56
= 10598 10599
spec 10546 1 10547
spec 10600 1365 10601
subst 10597 10589 10578 10602 10595
subst 10580 10589 10581 10596 10603
subst 10580 10581 10268 10587 10604
* 1365 1
* 376 10606
* 597 5
* 419 10608
= 10609 10515
spec 10558 1 10559
refl 10607
law 10612
subst 10610 10606 10577 10611 10613
spec 10566 1 10567
subst 10576 10607 10578 10614 10615
subst 10576 10578 10268 10605 10616
refl 10500
law 10618
subst 10575 10498 10268 10617 10619
subst 10504 10505 10448 10573 10620
* 10285 8
+ 10501 10564
= 10622 10623
* 1365 385
* 10625 8
* 10625 5
* 10625 1
+ 10627 10628
= 10626 10629
all 10630
spec 71 10267 4517
spec 10631 1 10632
spec 10624 5 10633
subst 10497 10500 10448 10621 10634
refl 10494
law 10636
subst 10496 10488 10448 10635 10637
+ 1 10491
= 10492 10639
= 10490 1
+ 10588 10525
+ 10590 10527
= 10643 1
+ 10266 10525
+ 2251 10527
= 10646 10309
refl 10645
law 10648
subst 10647 10525 10269 10534 10649
+ 1 10527
= 10643 10651
refl 10642
law 10653
subst 10652 10588 10266 10593 10654
subst 10644 10645 10447 10650 10655
* 419 8
+ 10590 10515
= 10657 10658
* 1365 8
+ 10542 10606
= 10660 10661
all 10662
spec 71 376 4517
spec 10663 1 10664
spec 10659 5 10665
subst 10641 10642 10447 10656 10666
refl 10489
law 10668
subst 10640 10487 10447 10667 10669
subst 10493 10494 10449 10638 10670
* 10443 1
+ 10515 10564
= 10672 10673
+ 1365 5
* 10675 1
+ 10606 56
= 10676 10677
all 10678
spec 77 376 4517
spec 10679 10267 10680
spec 10674 13 10681
subst 10446 10489 10449 10671 10682
subst 10446 10449 10282 10486 10683
* 10441 8
* 10443 18
= 10686 10672
= 25 42
spec 15 5 4517
spec 10688 1 10689
refl 10685
law 10691
subst 10687 8 13 10690 10692
* 1 18
= 10276 10694
= 10231 1
+ 51 1365
* 10697 376
+ 51 597
* 10699 419
= 10700 1
* 51 376
* 1365 376
+ 10702 10703
* 51 419
* 597 419
+ 10705 10706
= 10707 1
+ 376 10703
+ 419 10706
+ 419 1
= 10710 10711
spec 10558 376 10559
refl 10709
law 10714
subst 10712 10703 10267 10713 10715
+ 1 10706
= 10707 10717
spec 53 376 4517
refl 10704
law 10720
subst 10718 10702 376 10719 10721
subst 10708 10709 10441 10716 10722
* 10699 1
+ 52 10557
= 10724 10725
spec 5078 1365 5079
spec 10726 376 10727
subst 10701 10704 10441 10723 10728
= 10231 10531
= 2032 1
+ 1365 51
+ 1 597
= 604 10733
spec 15 1365 4517
spec 10734 51 10735
+ 597 51
= 1 10737
= 10737 1
+ 1365 0
s 10740
+ 597 0
s 10742
= 10743 173
add0 1365
law 10745
refl 10741
law 10747
subst 10744 10740 1365 10746 10748
addS 1365 0
law 10750
subst 10739 10741 1366 10749 10751
refl 10732
law 10753
subst 10738 10732 1366 10752 10754
subst 10731 10732 10697 10736 10755
refl 10221
law 10757
subst 10730 1366 10697 10756 10758
subst 10696 10698 10441 10729 10759
refl 10257
law 10761
subst 10695 10221 10441 10760 10762
subst 10440 10685 10442 10693 10763
subst 10440 10442 10282 10684 10764
refl 10437
law 10766
subst 10439 10257 10282 10765 10767
+ 1 10276
= 10277 10769
spec 10387 17 10388
refl 10258
law 10772
subst 10770 10243 10271 10771 10773
subst 10279 10437 10283 10768 10774
subst 10279 10283 10275 10436 10775
subst 10278 10258 10275 10776 10773
+ 10268 17
+ 10266 10778
+ 10295 10779
+ 10286 109
+ 2251 10781
+ 10300 10782
= 10783 1
+ 10268 10272
+ 10266 10785
+ 10269 10786
+ 10288 10284
+ 10286 10788
+ 2251 10789
+ 10287 10790
= 10791 1
+ 10269 10785
+ 10266 10793
+ 10287 10789
+ 2251 10795
= 10796 10309
spec 10461 10272 10469
refl 10794
law 10799
subst 10797 10793 10274 10798 10800
+ 10287 10309
= 10802 10475
spec 10467 10266 10468
spec 10803 10785 10804
subst 10792 10794 10275 10801 10805
+ 10294 10779
+ 10269 10807
+ 10299 10782
+ 10287 10809
= 10810 10323
= 10809 1
+ 10268 10271
+ 10266 10813
+ 10270 10814
+ 10286 10284
+ 2251 10816
+ 10288 10817
= 10818 1
+ 10270 10813
+ 10266 10820
+ 10288 10816
+ 2251 10822
= 10823 10309
+ 10288 10316
+ 10286 10325
= 10825 10826
* 109 10625
+ 10828 8
+ 10828 1
+ 5 10830
= 10829 10831
all 10832
spec 34 10270 4517
spec 10833 10268 10834
spec 10827 10271 10835
refl 10821
law 10837
subst 10824 10820 10785 10836 10838
+ 10288 10309
+ 2251 10325
= 10840 10841
spec 10833 10266 10834
spec 10842 10813 10843
subst 10819 10821 10786 10839 10844
+ 109 10779
+ 10270 10846
+ 124 10782
+ 10288 10848
= 10849 10325
= 10848 1
+ 109 10778
+ 10266 10852
+ 124 10781
+ 2251 10854
= 10855 10309
= 10854 1
+ 10268 10243
+ 10286 10248
= 10859 10316
refl 10858
law 10861
subst 10860 10243 10271 10771 10862
spec 10409 17 10410
subst 10857 10858 10813 10863 10864
refl 10853
law 10866
subst 10856 10852 10813 10865 10867
spec 10418 10778 10419
subst 10851 10853 10814 10868 10869
refl 10847
law 10871
subst 10850 10846 10814 10870 10872
+ 10299 1
+ 10288 125
= 10874 10875
+ 10828 5
+ 10877 1
= 10878 10829
all 10879
spec 23 10270 4517
spec 10880 109 10881
spec 10876 10779 10882
subst 10812 10847 10815 10873 10883
subst 10812 10815 10786 10845 10884
refl 10808
law 10886
subst 10811 10807 10786 10885 10887
+ 10300 1
+ 10287 10874
= 10889 10890
+ 10462 5
+ 10892 1
= 10893 10463
all 10894
spec 23 10269 4517
spec 10895 10294 10896
spec 10891 10779 10897
subst 10784 10808 10787 10888 10898
subst 10784 10787 10275 10806 10899
+ 10295 10229
+ 10300 10263
= 10902 10889
= 10263 1
+ 10266 10268
+ 17 10905
+ 2251 10286
+ 109 10907
= 10908 1
+ 17 10268
+ 10266 10910
+ 109 10286
+ 2251 10912
= 10913 10309
+ 1 109
= 110 10915
spec 15 17 4517
spec 10916 10268 10917
refl 10911
law 10919
subst 10914 10910 10778 10918 10920
spec 10359 10268 10360
subst 10909 10911 10779 10921 10922
= 10263 110
= 10262 1
* 10441 1
* 10443 5
= 10927 1
+ 10588 10498
+ 10590 10501
= 10930 1
+ 10266 10498
+ 2251 10501
= 10933 10309
refl 10932
law 10935
subst 10934 10498 10268 10617 10936
+ 1 10501
= 10930 10938
refl 10929
law 10940
subst 10939 10588 10266 10593 10941
subst 10931 10932 10905 10937 10942
spec 10674 1 10681
subst 10928 10929 10905 10943 10944
= 10262 61
refl 10228
law 10947
subst 10946 10221 10441 10760 10948
subst 10925 10926 10905 10945 10949
refl 10229
law 10951
subst 10924 10228 10905 10950 10952
subst 10904 10906 10779 10923 10953
refl 10901
law 10955
subst 10903 10229 10779 10954 10956
+ 1 10263
= 10264 10958
= 10261 1
= 10261 125
= 10260 1
* 10441 5
* 10443 17
= 10964 1
+ 10525 10499
+ 10527 10502
= 10967 1
+ 10269 10499
+ 10287 10502
= 10970 10323
refl 10969
law 10972
subst 10971 10499 10270 10570 10973
= 10967 10574
refl 10966
law 10976
subst 10975 10525 10269 10534 10977
subst 10968 10969 10280 10974 10978
spec 10674 5 10681
subst 10965 10966 10280 10979 10980
* 1 17
= 10260 10982
refl 10225
law 10984
subst 10983 10221 10441 10760 10985
subst 10962 10963 10280 10981 10986
refl 10226
law 10988
subst 10961 10225 10280 10987 10989
subst 10960 10375 10295 10403 10990
refl 10259
law 10992
subst 10959 10226 10295 10991 10993
subst 10265 10901 10780 10957 10994
subst 10265 10780 10275 10900 10995
subst 10265 10275 10258 10777 10996
+ 1 210
= 10998 10264
= 1 538
refl 210
law 11001
subst 11000 210 10226 4517 11002
+ 10261 1
= 11004 10264
= 1 210
refl 124
law 11007
subst 11006 124 10229 4517 11008
subst 11005 10229 124 11009 10993
subst 10999 10226 210 11003 11010
subst 10256 10259 10258 10997 11011
refl 10235
law 11013
subst 10256 10235 10258 11012 11014
subst 10251 8 538 10255 11015
subst 10242 10243 396 10247 11016
subst 10234 10235 381 10239 11017
intro 11018
= 465 5576
imp 11020 86
all 11021
imp 11022 86
+ 5581 210
= 17 11024
imp 11025 86
all 11026
imp 11027 86
imp 11028 86
imp 11023 11029
imp 11030 86
+ 109 735
s 11032
+ 11033 1
= 11034 2352
imp 11035 86
all 11036
imp 11037 86
= 465 765
imp 11039 86
all 11040
imp 11041 86
imp 11042 602
= 1143 210
imp 11044 86
all 11045
imp 11046 86
+ 1159 109
= 11048 381
= 209 1172
imp 11050 86
all 11051
imp 11052 86
+ 1177 124
= 17 11054
imp 11055 86
all 11056
imp 11057 86
imp 11058 86
imp 11053 11059
imp 11060 86
imp 11061 86
imp 1168 11062
imp 11063 86
imp 11064 86
imp 436 11065
imp 11066 86
imp 11067 86
all 11068
imp 11069 86
imp 11070 86
all 11071
imp 11072 86
imp 11073 686
imp 11074 86
imp 11075 86
imp 645 11076
imp 11077 86
imp 11078 86
imp 11049 11079
imp 11080 86
imp 11081 86
all 11082
imp 11083 86
imp 11084 86
all 11085
imp 11086 86
imp 11087 86
all 11088
imp 11089 86
imp 11090 86
all 11091
imp 11092 86
imp 11047 11093
imp 11094 86
imp 11043 11095
imp 11096 86
imp 5396 4018
all 11098
all 11099
imp 11100 5415
imp 11101 86
imp 11102 86
imp 436 11103
imp 11104 86
imp 11105 86
all 11106
imp 11107 86
imp 11108 86
all 11109
imp 11110 86
imp 11111 3682
imp 11112 86
imp 11113 86
imp 11097 11114
imp 11115 86
imp 11116 86
imp 4002 11117
imp 11118 86
imp 11119 86
imp 3937 11120
imp 11121 86
imp 11122 86
all 11123
imp 11124 86
imp 11125 86
all 11126
imp 11127 86
imp 11128 86
all 11129
imp 11130 86
imp 11131 86
all 11132
imp 11133 86
imp 11134 86
all 11135
imp 11136 86
imp 11038 11137
imp 11038 86
imp 11139 171
imp 11140 86
imp 11138 11141
imp 11142 86
imp 11143 839
imp 11144 86
imp 11145 86
imp 306 11146
imp 11147 86
imp 11148 86
all 11149
imp 11150 86
imp 11151 86
all 11152
imp 11153 86
imp 5593 11154
all 11155
imp 11156 86
imp 11031 11157
imp 11158 86
imp 11159 86
imp 341 11160
imp 11161 86
imp 11162 86
all 11163
imp 11164 86
imp 11165 86
all 11166
imp 11167 86
= 9406 5576
imp 11169 86
all 11170
imp 11171 86
+ 5581 396
= 17 11173
imp 11174 86
all 11175
imp 11176 86
imp 11177 86
imp 11172 11178
imp 11179 86
imp 11111 4050
imp 11181 86
imp 11182 86
imp 11097 11183
imp 11184 86
imp 11185 86
imp 4002 11186
imp 11187 86
imp 11188 86
imp 3937 11189
imp 11190 86
imp 11191 86
all 11192
imp 11193 86
imp 11194 86
all 11195
imp 11196 86
imp 11197 86
all 11198
imp 11199 86
imp 11200 86
all 11201
imp 11202 86
imp 11203 86
all 11204
imp 11205 86
imp 11038 11206
imp 11207 11141
imp 11208 86
imp 11209 839
imp 11210 86
imp 11211 86
imp 306 11212
imp 11213 86
imp 11214 86
all 11215
imp 11216 86
imp 11217 86
all 11218
imp 11219 86
imp 5593 11220
all 11221
imp 11222 86
imp 11180 11223
imp 11224 86
imp 11225 86
imp 341 11226
imp 11227 86
imp 11228 86
all 11229
imp 11230 86
imp 11231 86
all 11232
imp 11233 86
= 898 897
imp 11235 86
all 11236
imp 11237 86
= 1900 618
imp 11239 86
all 11240
imp 11241 86
= 2155 5153
imp 11243 86
all 11244
imp 11245 86
+ 5158 381
= 17 11247
imp 11248 86
all 11249
imp 11250 86
imp 11251 86
imp 11246 11252
imp 11253 86
+ 109 495
s 11255
+ 11256 1
= 11257 411
imp 11258 86
all 11259
imp 11260 86
= 465 646
imp 11262 86
all 11263
imp 11264 86
imp 11265 602
+ 646 1
= 11267 210
imp 11268 86
all 11269
imp 11270 86
+ 1506 109
= 11272 381
= 209 9642
imp 11274 86
all 11275
imp 11276 86
+ 9647 124
= 17 11278
imp 11279 86
all 11280
imp 11281 86
imp 11282 86
imp 11277 11283
imp 11284 86
imp 11285 86
imp 9640 11286
imp 11287 86
imp 11288 86
imp 436 11289
imp 11290 86
imp 11291 86
all 11292
imp 11293 86
imp 11294 86
all 11295
imp 11296 86
imp 11297 686
imp 11298 86
imp 11299 86
imp 645 11300
imp 11301 86
imp 11302 86
imp 11273 11303
imp 11304 86
imp 11305 86
all 11306
imp 11307 86
imp 11308 86
all 11309
imp 11310 86
imp 11311 86
all 11312
imp 11313 86
imp 11314 86
all 11315
imp 11316 86
imp 11271 11317
imp 11318 86
imp 11266 11319
imp 11320 86
imp 1638 5186
all 11322
all 11323
imp 11324 5984
imp 11325 86
imp 11326 86
imp 436 11327
imp 11328 86
imp 11329 86
all 11330
imp 11331 86
imp 11332 86
all 11333
imp 11334 86
imp 11335 4236
imp 11336 86
imp 11337 86
imp 11321 11338
imp 11339 86
imp 11340 86
imp 4218 11341
imp 11342 86
imp 11343 86
imp 4153 11344
imp 11345 86
imp 11346 86
all 11347
imp 11348 86
imp 11349 86
all 11350
imp 11351 86
imp 11352 86
all 11353
imp 11354 86
imp 11355 86
all 11356
imp 11357 86
imp 11358 86
all 11359
imp 11360 86
imp 11261 11361
imp 11261 86
imp 11363 171
imp 11364 86
imp 11362 11365
imp 11366 86
imp 11367 839
imp 11368 86
imp 11369 86
imp 306 11370
imp 11371 86
imp 11372 86
all 11373
imp 11374 86
imp 11375 86
all 11376
imp 11377 86
imp 5170 11378
all 11379
imp 11380 86
imp 11254 11381
imp 11382 86
imp 11383 86
imp 341 11384
imp 11385 86
imp 11386 86
all 11387
imp 11388 86
imp 11389 86
all 11390
imp 11391 86
= 7890 5153
imp 11393 86
all 11394
imp 11395 86
+ 5158 538
= 17 11397
imp 11398 86
all 11399
imp 11400 86
imp 11401 86
imp 11396 11402
imp 11403 86
imp 11335 2801
imp 11405 86
imp 11406 86
imp 11321 11407
imp 11408 86
imp 11409 86
imp 4218 11410
imp 11411 86
imp 11412 86
imp 4153 11413
imp 11414 86
imp 11415 86
all 11416
imp 11417 86
imp 11418 86
all 11419
imp 11420 86
imp 11421 86
all 11422
imp 11423 86
imp 11424 86
all 11425
imp 11426 86
imp 11427 86
all 11428
imp 11429 86
imp 11261 11430
imp 11431 11365
imp 11432 86
imp 11433 839
imp 11434 86
imp 11435 86
imp 306 11436
imp 11437 86
imp 11438 86
all 11439
imp 11440 86
imp 11441 86
all 11442
imp 11443 86
imp 5170 11444
all 11445
imp 11446 86
imp 11404 11447
imp 11448 86
imp 11449 86
imp 341 11450
imp 11451 86
imp 11452 86
all 11453
imp 11454 86
imp 11455 86
all 11456
imp 11457 86
+ 109 10249
= 210 11459
imp 9851 11460
imp 11458 11461
imp 11392 11462
imp 11242 11463
+ 1366 1
= 11465 1366
imp 11466 86
all 11467
imp 11468 86
= 3409 5646
imp 11470 86
all 11471
imp 11472 86
+ 5651 359
= 17 11474
imp 11475 86
all 11476
imp 11477 86
imp 11478 86
imp 11473 11479
imp 11480 86
+ 109 711
s 11482
+ 11483 1
= 11484 1152
imp 11485 86
all 11486
imp 11487 86
= 465 421
imp 11489 86
all 11490
imp 11491 86
imp 11492 602
= 1396 210
imp 11494 86
all 11495
imp 11496 86
+ 466 109
= 11498 381
= 209 1423
imp 11500 86
all 11501
imp 11502 86
+ 1428 124
= 17 11504
imp 11505 86
all 11506
imp 11507 86
imp 11508 86
imp 11503 11509
imp 11510 86
imp 11511 86
imp 1420 11512
imp 11513 86
imp 11514 86
imp 436 11515
imp 11516 86
imp 11517 86
all 11518
imp 11519 86
imp 11520 86
all 11521
imp 11522 86
imp 11523 686
imp 11524 86
imp 11525 86
imp 645 11526
imp 11527 86
imp 11528 86
imp 11499 11529
imp 11530 86
imp 11531 86
all 11532
imp 11533 86
imp 11534 86
all 11535
imp 11536 86
imp 11537 86
all 11538
imp 11539 86
imp 11540 86
all 11541
imp 11542 86
imp 11497 11543
imp 11544 86
imp 11493 11545
imp 11546 86
imp 7752 5763
all 11548
all 11549
imp 11550 7771
imp 11551 86
imp 11552 86
imp 436 11553
imp 11554 86
imp 11555 86
all 11556
imp 11557 86
imp 11558 86
all 11559
imp 11560 86
imp 11561 4339
imp 11562 86
imp 11563 86
imp 11547 11564
imp 11565 86
imp 11566 86
imp 5747 11567
imp 11568 86
imp 11569 86
imp 5682 11570
imp 11571 86
imp 11572 86
all 11573
imp 11574 86
imp 11575 86
all 11576
imp 11577 86
imp 11578 86
all 11579
imp 11580 86
imp 11581 86
all 11582
imp 11583 86
imp 11584 86
all 11585
imp 11586 86
imp 11488 11587
imp 11488 86
imp 11589 171
imp 11590 86
imp 11588 11591
imp 11592 86
imp 11593 839
imp 11594 86
imp 11595 86
imp 306 11596
imp 11597 86
imp 11598 86
all 11599
imp 11600 86
imp 11601 86
all 11602
imp 11603 86
imp 5663 11604
all 11605
imp 11606 86
imp 11481 11607
imp 11608 86
imp 11609 86
imp 341 11610
imp 11611 86
imp 11612 86
all 11613
imp 11614 86
imp 11615 86
all 11616
imp 11617 86
= 209 5646
imp 11619 86
all 11620
imp 11621 86
+ 5651 124
= 17 11623
imp 11624 86
all 11625
imp 11626 86
imp 11627 86
imp 11622 11628
imp 11629 86
imp 11561 4050
imp 11631 86
imp 11632 86
imp 11547 11633
imp 11634 86
imp 11635 86
imp 5747 11636
imp 11637 86
imp 11638 86
imp 5682 11639
imp 11640 86
imp 11641 86
all 11642
imp 11643 86
imp 11644 86
all 11645
imp 11646 86
imp 11647 86
all 11648
imp 11649 86
imp 11650 86
all 11651
imp 11652 86
imp 11653 86
all 11654
imp 11655 86
imp 11488 11656
imp 11657 11591
imp 11658 86
imp 11659 839
imp 11660 86
imp 11661 86
imp 306 11662
imp 11663 86
imp 11664 86
all 11665
imp 11666 86
imp 11667 86
all 11668
imp 11669 86
imp 5663 11670
all 11671
imp 11672 86
imp 11630 11673
imp 11674 86
imp 11675 86
imp 341 11676
imp 11677 86
imp 11678 86
all 11679
imp 11680 86
imp 11681 86
all 11682
imp 11683 86
= 1628 385
imp 11685 86
all 11686
imp 11687 86
imp 11688 903
= 1696 711
imp 11690 86
all 11691
imp 11692 86
= 1701 765
imp 1736 976
imp 11695 86
imp 11696 86
imp 1669 11697
imp 11698 86
imp 11699 86
imp 11694 11700
imp 11701 86
imp 11702 86
all 11703
imp 11704 86
imp 11705 86
all 11706
imp 11707 86
imp 11708 86
all 11709
imp 11710 86
imp 11711 86
all 11712
imp 11713 86
imp 11693 11714
imp 11715 86
imp 11689 11716
imp 11717 86
= 342 921
imp 11719 86
all 11720
imp 11721 86
+ 926 109
= 17 11723
imp 11724 86
all 11725
imp 11726 86
imp 11727 86
imp 11722 11728
imp 11729 86
imp 11730 86
imp 1779 11731
imp 11732 86
imp 11733 86
imp 436 11734
imp 11735 86
imp 11736 86
all 11737
imp 11738 86
imp 11739 86
all 11740
imp 11741 86
imp 11742 1053
imp 11743 86
imp 11744 86
imp 11718 11745
imp 11746 86
imp 11747 86
all 11748
imp 11749 86
imp 11750 86
all 11751
imp 11752 86
* 503 1365
* 11754 1
+ 5 11755
= 538 11756
imp 11753 11757
imp 11684 11758
imp 11618 11759
imp 11469 11760
all 11761
= 2033 2032
imp 11763 86
all 11764
imp 11765 86
= 465 6118
imp 11767 86
all 11768
imp 11769 86
+ 6123 210
= 17 11771
imp 11772 86
all 11773
imp 11774 86
imp 11775 86
imp 11770 11776
imp 11777 86
+ 109 398
s 11779
+ 11780 1
= 11781 2375
imp 11782 86
all 11783
imp 11784 86
= 465 1159
imp 11786 86
all 11787
imp 11788 86
imp 11789 602
+ 1159 1
= 11791 210
imp 11792 86
all 11793
imp 11794 86
+ 1169 109
= 11796 381
= 209 10079
imp 11798 86
all 11799
imp 11800 86
+ 10084 124
= 17 11802
imp 11803 86
all 11804
imp 11805 86
imp 11806 86
imp 11801 11807
imp 11808 86
imp 11809 86
imp 10077 11810
imp 11811 86
imp 11812 86
imp 436 11813
imp 11814 86
imp 11815 86
all 11816
imp 11817 86
imp 11818 86
all 11819
imp 11820 86
imp 11821 686
imp 11822 86
imp 11823 86
imp 645 11824
imp 11825 86
imp 11826 86
imp 11797 11827
imp 11828 86
imp 11829 86
all 11830
imp 11831 86
imp 11832 86
all 11833
imp 11834 86
imp 11835 86
all 11836
imp 11837 86
imp 11838 86
all 11839
imp 11840 86
imp 11795 11841
imp 11842 86
imp 11790 11843
imp 11844 86
imp 441 6235
all 11846
all 11847
imp 11848 8213
imp 11849 86
imp 11850 86
imp 436 11851
imp 11852 86
imp 11853 86
all 11854
imp 11855 86
imp 11856 86
all 11857
imp 11858 86
imp 11859 6267
imp 11860 86
imp 11861 86
imp 11845 11862
imp 11863 86
imp 11864 86
imp 6219 11865
imp 11866 86
imp 11867 86
imp 6154 11868
imp 11869 86
imp 11870 86
all 11871
imp 11872 86
imp 11873 86
all 11874
imp 11875 86
imp 11876 86
all 11877
imp 11878 86
imp 11879 86
all 11880
imp 11881 86
imp 11882 86
all 11883
imp 11884 86
imp 11785 11885
imp 11785 86
imp 11887 171
imp 11888 86
imp 11886 11889
imp 11890 86
imp 11891 839
imp 11892 86
imp 11893 86
imp 306 11894
imp 11895 86
imp 11896 86
all 11897
imp 11898 86
imp 11899 86
all 11900
imp 11901 86
imp 6135 11902
all 11903
imp 11904 86
imp 11778 11905
imp 11906 86
imp 11907 86
imp 341 11908
imp 11909 86
imp 11910 86
all 11911
imp 11912 86
imp 11913 86
all 11914
imp 11915 86
= 209 6118
imp 11917 86
all 11918
imp 11919 86
+ 6123 124
= 17 11921
imp 11922 86
all 11923
imp 11924 86
imp 11925 86
imp 11920 11926
imp 11927 86
imp 11859 4236
imp 11929 86
imp 11930 86
imp 11845 11931
imp 11932 86
imp 11933 86
imp 6219 11934
imp 11935 86
imp 11936 86
imp 6154 11937
imp 11938 86
imp 11939 86
all 11940
imp 11941 86
imp 11942 86
all 11943
imp 11944 86
imp 11945 86
all 11946
imp 11947 86
imp 11948 86
all 11949
imp 11950 86
imp 11951 86
all 11952
imp 11953 86
imp 11785 11954
imp 11955 11889
imp 11956 86
imp 11957 839
imp 11958 86
imp 11959 86
imp 306 11960
imp 11961 86
imp 11962 86
all 11963
imp 11964 86
imp 11965 86
all 11966
imp 11967 86
imp 6135 11968
all 11969
imp 11970 86
imp 11928 11971
imp 11972 86
imp 11973 86
imp 341 11974
imp 11975 86
imp 11976 86
all 11977
imp 11978 86
imp 11979 86
all 11980
imp 11981 86
= 2359 735
imp 11983 86
all 11984
imp 11985 86
imp 11986 903
+ 735 1
= 11988 398
imp 11989 86
all 11990
imp 11991 86
+ 398 109
= 11993 646
imp 4931 8264
imp 11995 86
imp 11996 86
imp 436 11997
imp 11998 86
imp 11999 86
all 12000
imp 12001 86
imp 12002 86
all 12003
imp 12004 86
imp 12005 976
imp 12006 86
imp 12007 86
imp 9452 12008
imp 12009 86
imp 12010 86
imp 11994 12011
imp 12012 86
imp 12013 86
all 12014
imp 12015 86
imp 12016 86
all 12017
imp 12018 86
imp 12019 86
all 12020
imp 12021 86
imp 12022 86
all 12023
imp 12024 86
imp 11992 12025
imp 12026 86
imp 11987 12027
imp 12028 86
imp 1914 2449
all 12030
all 12031
= 342 1919
imp 12033 86
all 12034
imp 12035 86
+ 1924 109
= 17 12037
imp 12038 86
all 12039
imp 12040 86
imp 12041 86
imp 12036 12042
imp 12043 86
imp 12044 86
imp 12032 12045
imp 12046 86
imp 12047 86
imp 436 12048
imp 12049 86
imp 12050 86
all 12051
imp 12052 86
imp 12053 86
all 12054
imp 12055 86
imp 12056 1053
imp 12057 86
imp 12058 86
imp 12029 12059
imp 12060 86
imp 12061 86
all 12062
imp 12063 86
imp 12064 86
all 12065
imp 12066 86
* 736 597
* 12068 1
+ 5 12069
= 17 12070
imp 12067 12071
imp 11982 12072
imp 11916 12073
imp 11766 12074
all 12075
all 12076
= 209 503
imp 12078 86
all 12079
imp 12080 86
= 465 8086
imp 12082 86
all 12083
imp 12084 86
+ 8091 210
= 17 12086
imp 12087 86
all 12088
imp 12089 86
imp 12090 86
imp 12085 12091
imp 12092 86
= 1607 1405
imp 12094 86
all 12095
imp 12096 86
imp 915 6576
all 12098
all 12099
imp 12100 1792
imp 12101 86
imp 12102 86
imp 436 12103
imp 12104 86
imp 12105 86
all 12106
imp 12107 86
imp 12108 86
all 12109
imp 12110 86
imp 12111 6608
imp 12112 86
imp 12113 86
imp 1760 12114
imp 12115 86
imp 12116 86
imp 6560 12117
imp 12118 86
imp 12119 86
imp 6495 12120
imp 12121 86
imp 12122 86
all 12123
imp 12124 86
imp 12125 86
all 12126
imp 12127 86
imp 12128 86
all 12129
imp 12130 86
imp 12131 86
all 12132
imp 12133 86
imp 12134 86
all 12135
imp 12136 86
imp 12097 12137
imp 12097 86
imp 12139 171
imp 12140 86
imp 12138 12141
imp 12142 86
imp 12143 839
imp 12144 86
imp 12145 86
imp 306 12146
imp 12147 86
imp 12148 86
all 12149
imp 12150 86
imp 12151 86
all 12152
imp 12153 86
imp 8103 12154
all 12155
imp 12156 86
imp 12093 12157
imp 12158 86
imp 12159 86
imp 341 12160
imp 12161 86
imp 12162 86
all 12163
imp 12164 86
imp 12165 86
all 12166
imp 12167 86
= 209 8086
imp 12169 86
all 12170
imp 12171 86
+ 8091 124
= 17 12173
imp 12174 86
all 12175
imp 12176 86
imp 12177 86
imp 12172 12178
imp 12179 86
imp 12111 4339
imp 12181 86
imp 12182 86
imp 1760 12183
imp 12184 86
imp 12185 86
imp 6560 12186
imp 12187 86
imp 12188 86
imp 6495 12189
imp 12190 86
imp 12191 86
all 12192
imp 12193 86
imp 12194 86
all 12195
imp 12196 86
imp 12197 86
all 12198
imp 12199 86
imp 12200 86
all 12201
imp 12202 86
imp 12203 86
all 12204
imp 12205 86
imp 12097 12206
imp 12207 12141
imp 12208 86
imp 12209 839
imp 12210 86
imp 12211 86
imp 306 12212
imp 12213 86
imp 12214 86
all 12215
imp 12216 86
imp 12217 86
all 12218
imp 12219 86
imp 8103 12220
all 12221
imp 12222 86
imp 12180 12223
imp 12224 86
imp 12225 86
imp 341 12226
imp 12227 86
imp 12228 86
all 12229
imp 12230 86
imp 12231 86
all 12232
imp 12233 86
= 412 538
imp 12235 86
all 12236
imp 12237 86
imp 12238 903
= 2161 391
imp 12240 86
all 12241
imp 12242 86
= 2166 421
imp 494 2225
imp 12245 86
imp 12246 86
imp 12244 12247
imp 12248 86
imp 12249 86
all 12250
imp 12251 86
imp 12252 86
all 12253
imp 12254 86
imp 12255 86
all 12256
imp 12257 86
imp 12258 86
all 12259
imp 12260 86
imp 12243 12261
imp 12262 86
imp 12239 12263
imp 12264 86
imp 2250 731
all 12266
all 12267
imp 12268 2285
imp 12269 86
imp 12270 86
imp 436 12271
imp 12272 86
imp 12273 86
all 12274
imp 12275 86
imp 12276 86
all 12277
imp 12278 86
imp 12279 1053
imp 12280 86
imp 12281 86
imp 12265 12282
imp 12283 86
imp 12284 86
all 12285
imp 12286 86
imp 12287 86
all 12288
imp 12289 86
* 919 385
* 12291 1
+ 5 12292
= 17 12293
imp 12290 12294
imp 12234 12295
imp 12168 12296
imp 12081 12297
all 12298
all 12299
all 12300
spec 12301 359 4517
spec 12077 124 12302
spec 11762 17 12303
spec 11464 1 12304
spec 89 360 4517
mp 11238 12305 12306
mp 11234 12307 4517
mp 11168 12308 4517
mp 9393 12309 4517
mp 10230 11019 12310
intro 12311
= 7890 1368
imp 12313 86
all 12314
imp 12315 86
+ 1373 538
= 17 12317
imp 12318 86
all 12319
imp 12320 86
imp 12321 86
imp 12316 12322
imp 12323 86
imp 1385 8472
all 12325
imp 12326 86
imp 12324 12327
imp 12328 86
imp 12329 86
imp 341 12330
imp 12331 86
imp 12332 86
all 12333
imp 12334 86
imp 12335 86
all 12336
imp 12337 86
= 2155 1368
imp 12339 86
all 12340
imp 12341 86
+ 1373 381
= 17 12343
imp 12344 86
all 12345
imp 12346 86
imp 12347 86
imp 12342 12348
imp 12349 86
imp 8407 6960
imp 12351 86
imp 12352 86
imp 710 12353
imp 12354 86
imp 12355 86
imp 6942 12356
imp 12357 86
imp 12358 86
imp 6877 12359
imp 12360 86
imp 12361 86
all 12362
imp 12363 86
imp 12364 86
all 12365
imp 12366 86
imp 12367 86
all 12368
imp 12369 86
imp 12370 86
all 12371
imp 12372 86
imp 12373 86
all 12374
imp 12375 86
imp 6862 12376
imp 12377 6990
imp 12378 86
imp 12379 839
imp 12380 86
imp 12381 86
imp 306 12382
imp 12383 86
imp 12384 86
all 12385
imp 12386 86
imp 12387 86
all 12388
imp 12389 86
imp 8377 12390
all 12391
imp 12392 86
imp 8373 12393
imp 12394 86
imp 12395 86
imp 341 12396
imp 12397 86
imp 12398 86
all 12399
imp 12400 86
imp 12401 86
all 12402
imp 12403 86
imp 12404 839
imp 12405 86
imp 12406 86
imp 306 12407
imp 12408 86
imp 12409 86
all 12410
imp 12411 86
imp 12412 86
all 12413
imp 12414 86
imp 1385 12415
all 12416
imp 12417 86
imp 12350 12418
imp 12419 86
imp 12420 86
imp 341 12421
imp 12422 86
imp 12423 86
all 12424
imp 12425 86
imp 12426 86
all 12427
imp 12428 86
= 3409 9606
imp 12430 86
all 12431
imp 12432 86
+ 9611 359
= 17 12434
imp 12435 86
all 12436
imp 12437 86
imp 12438 86
imp 12433 12439
imp 12440 86
* 3568 5
s 12442
= 342 12443
imp 12444 86
all 12445
imp 12446 86
* 1 12443
+ 12448 109
= 17 12449
imp 12450 86
all 12451
imp 12452 86
imp 12453 86
imp 12447 12454
imp 12455 86
= 7 1405
imp 12457 86
all 12458
imp 12459 86
imp 8720 7215
imp 12461 86
imp 12462 86
imp 710 12463
imp 12464 86
imp 12465 86
imp 8690 12466
imp 12467 86
imp 12468 86
imp 8625 12469
imp 12470 86
imp 12471 86
all 12472
imp 12473 86
imp 12474 86
all 12475
imp 12476 86
imp 12477 86
all 12478
imp 12479 86
imp 12480 86
all 12481
imp 12482 86
imp 12483 86
all 12484
imp 12485 86
imp 8610 12486
imp 12487 8750
imp 12488 86
imp 12489 839
imp 12490 86
imp 12491 86
imp 306 12492
imp 12493 86
imp 12494 86
all 12495
imp 12496 86
imp 12497 86
all 12498
imp 12499 86
imp 12460 12500
all 12501
imp 12502 86
imp 12456 12503
imp 12504 86
imp 12505 86
imp 341 12506
imp 12507 86
imp 12508 86
all 12509
imp 12510 86
imp 12511 86
all 12512
imp 12513 86
imp 12514 839
imp 12515 86
imp 12516 86
imp 306 12517
imp 12518 86
imp 12519 86
all 12520
imp 12521 86
imp 12522 86
all 12523
imp 12524 86
imp 9623 12525
all 12526
imp 12527 86
imp 12441 12528
imp 12529 86
imp 12530 86
imp 341 12531
imp 12532 86
imp 12533 86
all 12534
imp 12535 86
imp 12536 86
all 12537
imp 12538 86
= 9406 9606
imp 12540 86
all 12541
imp 12542 86
+ 9611 396
= 17 12544
imp 12545 86
all 12546
imp 12547 86
imp 12548 86
imp 12543 12549
imp 12550 86
imp 12460 8763
all 12552
imp 12553 86
imp 12456 12554
imp 12555 86
imp 12556 86
imp 341 12557
imp 12558 86
imp 12559 86
all 12560
imp 12561 86
imp 12562 86
all 12563
imp 12564 86
imp 12565 839
imp 12566 86
imp 12567 86
imp 306 12568
imp 12569 86
imp 12570 86
all 12571
imp 12572 86
imp 12573 86
all 12574
imp 12575 86
imp 9623 12576
all 12577
imp 12578 86
imp 12551 12579
imp 12580 86
imp 12581 86
imp 341 12582
imp 12583 86
imp 12584 86
all 12585
imp 12586 86
imp 12587 86
all 12588
imp 12589 86
= 342 9606
imp 12591 86
all 12592
imp 12593 86
+ 9611 109
= 17 12595
imp 12596 86
all 12597
imp 12598 86
imp 12599 86
imp 12594 12600
imp 12601 86
imp 12602 9727
imp 12603 86
imp 12604 86
imp 341 12605
imp 12606 86
imp 12607 86
all 12608
imp 12609 86
imp 12610 86
all 12611
imp 12612 86
+ 124 10249
= 538 12614
imp 12613 12615
imp 12590 12616
imp 12539 12617
= 898 505
imp 12619 86
all 12620
imp 12621 86
+ 510 376
= 17 12623
imp 12624 86
all 12625
imp 12626 86
imp 12627 86
imp 12622 12628
imp 12629 86
= 7 735
imp 12631 86
all 12632
imp 12633 86
* 2719 5
s 12635
= 342 12636
imp 12637 86
all 12638
imp 12639 86
* 1 12636
+ 12641 109
= 17 12642
imp 12643 86
all 12644
imp 12645 86
imp 12646 86
imp 12640 12647
imp 12648 86
= 7 1642
imp 12650 86
all 12651
imp 12652 86
* 5 5690
s 12654
+ 12655 1
= 12656 447
imp 12657 86
all 12658
imp 12659 86
+ 452 12654
= 124 12661
imp 12662 86
all 12663
imp 12664 86
imp 12665 86
imp 12660 12666
imp 12667 86
imp 277 12668
imp 715 12669
all 12670
all 12671
imp 12672 752
imp 12673 86
imp 12674 86
imp 436 12675
imp 12676 86
imp 12677 86
all 12678
imp 12679 86
imp 12680 86
all 12681
imp 12682 86
* 764 5690
s 12684
= 7 12685
imp 12686 86
all 12687
imp 12688 86
* 1 12685
+ 12690 5
= 6162 12691
imp 12692 86
all 12693
imp 12694 86
imp 12695 86
imp 12689 12696
imp 12697 86
imp 12698 785
imp 12699 86
imp 12700 86
imp 12683 12701
imp 12702 86
imp 12703 86
imp 710 12704
imp 12705 86
imp 12706 86
imp 9048 12707
imp 12708 86
imp 12709 86
imp 8983 12710
imp 12711 86
imp 12712 86
all 12713
imp 12714 86
imp 12715 86
all 12716
imp 12717 86
imp 12718 86
all 12719
imp 12720 86
imp 12721 86
all 12722
imp 12723 86
imp 12724 86
all 12725
imp 12726 86
imp 8968 12727
imp 12728 9072
imp 12729 86
imp 12730 839
imp 12731 86
imp 12732 86
imp 306 12733
imp 12734 86
imp 12735 86
all 12736
imp 12737 86
imp 12738 86
all 12739
imp 12740 86
imp 12653 12741
all 12742
imp 12743 86
imp 12649 12744
imp 12745 86
imp 12746 86
imp 341 12747
imp 12748 86
imp 12749 86
all 12750
imp 12751 86
imp 12752 86
all 12753
imp 12754 86
imp 12755 839
imp 12756 86
imp 12757 86
imp 306 12758
imp 12759 86
imp 12760 86
all 12761
imp 12762 86
imp 12763 86
all 12764
imp 12765 86
imp 12634 12766
all 12767
imp 12768 86
imp 12630 12769
imp 12770 86
imp 12771 86
imp 341 12772
imp 12773 86
imp 12774 86
all 12775
imp 12776 86
imp 12777 86
all 12778
imp 12779 86
imp 12683 6960
imp 12781 86
imp 12782 86
imp 710 12783
imp 12784 86
imp 12785 86
imp 9048 12786
imp 12787 86
imp 12788 86
imp 8983 12789
imp 12790 86
imp 12791 86
all 12792
imp 12793 86
imp 12794 86
all 12795
imp 12796 86
imp 12797 86
all 12798
imp 12799 86
imp 12800 86
all 12801
imp 12802 86
imp 12803 86
all 12804
imp 12805 86
imp 8968 12806
imp 12807 9072
imp 12808 86
imp 12809 839
imp 12810 86
imp 12811 86
imp 306 12812
imp 12813 86
imp 12814 86
all 12815
imp 12816 86
imp 12817 86
all 12818
imp 12819 86
imp 12653 12820
all 12821
imp 12822 86
imp 12649 12823
imp 12824 86
imp 12825 86
imp 341 12826
imp 12827 86
imp 12828 86
all 12829
imp 12830 86
imp 12831 86
all 12832
imp 12833 86
imp 12834 839
imp 12835 86
imp 12836 86
imp 306 12837
imp 12838 86
imp 12839 86
all 12840
imp 12841 86
imp 12842 86
all 12843
imp 12844 86
imp 12634 12845
all 12846
imp 12847 86
imp 518 12848
imp 12849 86
imp 12850 86
imp 341 12851
imp 12852 86
imp 12853 86
all 12854
imp 12855 86
imp 12856 86
all 12857
imp 12858 86
imp 12634 9944
all 12860
imp 12861 86
imp 9370 12862
imp 12863 86
imp 12864 86
imp 341 12865
imp 12866 86
imp 12867 86
all 12868
imp 12869 86
imp 12870 86
all 12871
imp 12872 86
= 396 11756
imp 12873 12874
imp 12859 12875
imp 12780 12876
all 12877
= 7 495
imp 12879 86
all 12880
imp 12881 86
= 342 3245
imp 12883 86
all 12884
imp 12885 86
+ 3250 109
= 17 12887
imp 12888 86
all 12889
imp 12890 86
imp 12891 86
imp 12886 12892
imp 12893 86
= 7 2384
imp 12895 86
all 12896
imp 12897 86
= 384 1170
imp 12899 86
all 12900
imp 12901 86
= 390 3946
imp 12903 86
all 12904
imp 12905 86
= 397 2727
imp 12906 12907
+ 3946 1
= 12909 381
imp 12910 86
all 12911
imp 12912 86
imp 12913 406
imp 12914 86
imp 12908 12915
imp 12916 86
+ 5699 1
= 12918 381
imp 12919 86
all 12920
imp 12921 86
imp 12922 417
= 420 6163
v n39
s 12925
= 157 12926
imp 12927 86
all 12928
imp 12929 86
imp 12930 461
all 12931
all 12932
s 8634
* 12934 5
s 12935
= 465 12936
imp 12937 86
all 12938
imp 12939 86
* 1 12936
+ 12941 210
= 17 12942
imp 12943 86
all 12944
imp 12945 86
imp 12946 86
imp 12940 12947
imp 12948 86
imp 12949 86
imp 12933 12950
imp 12951 86
imp 12952 86
imp 436 12953
imp 12954 86
imp 12955 86
all 12956
imp 12957 86
imp 12958 86
all 12959
imp 12960 86
imp 12961 575
imp 12962 86
imp 12963 86
imp 12924 12964
imp 12965 86
imp 12966 86
all 12967
imp 12968 86
imp 12969 86
all 12970
imp 12971 86
imp 12972 86
all 12973
imp 12974 86
imp 12975 86
all 12976
imp 12977 86
imp 12906 12978
imp 12979 86
imp 12923 12980
imp 12981 86
* 5 6162
s 12983
+ 12984 1
= 12985 447
imp 12986 86
all 12987
imp 12988 86
+ 452 12983
= 124 12990
imp 12991 86
all 12992
imp 12993 86
imp 12994 86
imp 12989 12995
imp 12996 86
imp 277 12997
imp 715 12998
all 12999
all 13000
imp 13001 752
imp 13002 86
imp 13003 86
imp 436 13004
imp 13005 86
imp 13006 86
all 13007
imp 13008 86
imp 13009 86
all 13010
imp 13011 86
* 764 6162
s 13013
= 7 13014
imp 13015 86
all 13016
imp 13017 86
* 1 13014
+ 13019 5
= 6503 13020
imp 13021 86
all 13022
imp 13023 86
imp 13024 86
imp 13018 13025
imp 13026 86
imp 13027 785
imp 13028 86
imp 13029 86
imp 13012 13030
imp 13031 86
imp 13032 86
imp 710 13033
imp 13034 86
imp 13035 86
imp 12982 13036
imp 13037 86
imp 13038 86
imp 12917 13039
imp 13040 86
imp 13041 86
all 13042
imp 13043 86
imp 13044 86
all 13045
imp 13046 86
imp 13047 86
all 13048
imp 13049 86
imp 13050 86
all 13051
imp 13052 86
imp 13053 86
all 13054
imp 13055 86
imp 12902 13056
imp 12902 86
imp 13058 171
imp 13059 86
imp 13057 13060
imp 13061 86
imp 13062 839
imp 13063 86
imp 13064 86
imp 306 13065
imp 13066 86
imp 13067 86
all 13068
imp 13069 86
imp 13070 86
all 13071
imp 13072 86
imp 12898 13073
all 13074
imp 13075 86
imp 12894 13076
imp 13077 86
imp 13078 86
imp 341 13079
imp 13080 86
imp 13081 86
all 13082
imp 13083 86
imp 13084 86
all 13085
imp 13086 86
imp 13087 839
imp 13088 86
imp 13089 86
imp 306 13090
imp 13091 86
imp 13092 86
all 13093
imp 13094 86
imp 13095 86
all 13096
imp 13097 86
imp 12882 13098
all 13099
imp 13100 86
imp 3434 13101
imp 13102 86
imp 13103 86
imp 341 13104
imp 13105 86
imp 13106 86
all 13107
imp 13108 86
imp 13109 86
all 13110
imp 13111 86
imp 13012 7215
imp 13113 86
imp 13114 86
imp 710 13115
imp 13116 86
imp 13117 86
imp 12982 13118
imp 13119 86
imp 13120 86
imp 12917 13121
imp 13122 86
imp 13123 86
all 13124
imp 13125 86
imp 13126 86
all 13127
imp 13128 86
imp 13129 86
all 13130
imp 13131 86
imp 13132 86
all 13133
imp 13134 86
imp 13135 86
all 13136
imp 13137 86
imp 12902 13138
imp 13139 13060
imp 13140 86
imp 13141 839
imp 13142 86
imp 13143 86
imp 306 13144
imp 13145 86
imp 13146 86
all 13147
imp 13148 86
imp 13149 86
all 13150
imp 13151 86
imp 12898 13152
all 13153
imp 13154 86
imp 12894 13155
imp 13156 86
imp 13157 86
imp 341 13158
imp 13159 86
imp 13160 86
all 13161
imp 13162 86
imp 13163 86
all 13164
imp 13165 86
imp 13166 839
imp 13167 86
imp 13168 86
imp 306 13169
imp 13170 86
imp 13171 86
all 13172
imp 13173 86
imp 13174 86
all 13175
imp 13176 86
imp 12882 13177
all 13178
imp 13179 86
imp 751 13180
imp 13181 86
imp 13182 86
imp 341 13183
imp 13184 86
imp 13185 86
all 13186
imp 13187 86
imp 13188 86
all 13189
imp 13190 86
imp 1004 4018
all 13192
all 13193
imp 13194 1040
imp 13195 86
imp 13196 86
imp 436 13197
imp 13198 86
imp 13199 86
all 13200
imp 13201 86
imp 13202 86
all 13203
imp 13204 86
imp 13205 1053
imp 13206 86
imp 13207 86
imp 10125 13208
imp 13209 86
imp 13210 86
all 13211
imp 13212 86
imp 13213 86
all 13214
imp 13215 86
imp 13216 839
imp 13217 86
imp 13218 86
imp 306 13219
imp 13220 86
imp 13221 86
all 13222
imp 13223 86
imp 13224 86
all 13225
imp 13226 86
imp 12882 13227
all 13228
imp 13229 86
imp 9828 13230
imp 13231 86
imp 13232 86
imp 341 13233
imp 13234 86
imp 13235 86
all 13236
imp 13237 86
imp 13238 86
all 13239
imp 13240 86
imp 13241 12071
imp 13191 13242
imp 13112 13243
all 13244
all 13245
= 209 385
imp 13247 86
all 13248
imp 13249 86
imp 13250 12297
all 13251
all 13252
all 13253
all 13254
= 465 736
imp 13256 86
all 13257
imp 13258 86
= 7890 8360
imp 13260 86
all 13261
imp 13262 86
+ 8365 538
= 17 13264
imp 13265 86
all 13266
imp 13267 86
imp 13268 86
imp 13263 13269
imp 13270 86
+ 109 376
s 13272
+ 13273 1
= 13274 1642
imp 13275 86
all 13276
imp 13277 86
= 465 735
imp 13279 86
all 13280
imp 13281 86
imp 13282 602
= 11988 210
imp 13284 86
all 13285
imp 13286 86
= 11993 381
imp 12005 686
imp 13289 86
imp 13290 86
imp 645 13291
imp 13292 86
imp 13293 86
imp 13288 13294
imp 13295 86
imp 13296 86
all 13297
imp 13298 86
imp 13299 86
all 13300
imp 13301 86
imp 13302 86
all 13303
imp 13304 86
imp 13305 86
all 13306
imp 13307 86
imp 13287 13308
imp 13309 86
imp 13283 13310
imp 13311 86
imp 1914 8393
all 13313
all 13314
= 209 1919
imp 13316 86
all 13317
imp 13318 86
+ 1924 124
= 17 13320
imp 13321 86
all 13322
imp 13323 86
imp 13324 86
imp 13319 13325
imp 13326 86
imp 13327 86
imp 13315 13328
imp 13329 86
imp 13330 86
imp 436 13331
imp 13332 86
imp 13333 86
all 13334
imp 13335 86
imp 13336 86
all 13337
imp 13338 86
imp 13339 6960
imp 13340 86
imp 13341 86
imp 13312 13342
imp 13343 86
imp 13344 86
imp 6942 13345
imp 13346 86
imp 13347 86
imp 6877 13348
imp 13349 86
imp 13350 86
all 13351
imp 13352 86
imp 13353 86
all 13354
imp 13355 86
imp 13356 86
all 13357
imp 13358 86
imp 13359 86
all 13360
imp 13361 86
imp 13362 86
all 13363
imp 13364 86
imp 13278 13365
imp 13278 86
imp 13367 171
imp 13368 86
imp 13366 13369
imp 13370 86
imp 13371 839
imp 13372 86
imp 13373 86
imp 306 13374
imp 13375 86
imp 13376 86
all 13377
imp 13378 86
imp 13379 86
all 13380
imp 13381 86
imp 8377 13382
all 13383
imp 13384 86
imp 13271 13385
imp 13386 86
imp 13387 86
imp 341 13388
imp 13389 86
imp 13390 86
all 13391
imp 13392 86
imp 13393 86
all 13394
imp 13395 86
= 465 8360
imp 13397 86
all 13398
imp 13399 86
+ 8365 210
= 17 13401
imp 13402 86
all 13403
imp 13404 86
imp 13405 86
imp 13400 13406
imp 13407 86
imp 13339 6267
imp 13409 86
imp 13410 86
imp 13312 13411
imp 13412 86
imp 13413 86
imp 6942 13414
imp 13415 86
imp 13416 86
imp 6877 13417
imp 13418 86
imp 13419 86
all 13420
imp 13421 86
imp 13422 86
all 13423
imp 13424 86
imp 13425 86
all 13426
imp 13427 86
imp 13428 86
all 13429
imp 13430 86
imp 13431 86
all 13432
imp 13433 86
imp 13278 13434
imp 13435 13369
imp 13436 86
imp 13437 839
imp 13438 86
imp 13439 86
imp 306 13440
imp 13441 86
imp 13442 86
all 13443
imp 13444 86
imp 13445 86
all 13446
imp 13447 86
imp 8377 13448
all 13449
imp 13450 86
imp 13408 13451
imp 13452 86
imp 13453 86
imp 341 13454
imp 13455 86
imp 13456 86
all 13457
imp 13458 86
imp 13459 86
all 13460
imp 13461 86
= 1153 396
imp 13463 86
all 13464
imp 13465 86
imp 13466 903
+ 396 1
= 13468 765
imp 13469 86
all 13470
imp 13471 86
+ 376 109
= 13473 1159
= 157 735
imp 13475 86
all 13476
imp 13477 86
imp 13478 461
all 13479
all 13480
imp 9619 86
imp 13481 13482
imp 13483 86
imp 13484 86
imp 436 13485
imp 13486 86
imp 13487 86
all 13488
imp 13489 86
imp 13490 86
all 13491
imp 13492 86
imp 13493 976
imp 13494 86
imp 13495 86
imp 1197 13496
imp 13497 86
imp 13498 86
imp 13474 13499
imp 13500 86
imp 13501 86
all 13502
imp 13503 86
imp 13504 86
all 13505
imp 13506 86
imp 13507 86
all 13508
imp 13509 86
imp 13510 86
all 13511
imp 13512 86
imp 13472 13513
imp 13514 86
imp 13467 13515
imp 13516 86
= 157 419
imp 13518 86
all 13519
imp 13520 86
imp 13521 1234
all 13522
all 13523
imp 375 86
imp 13524 13525
imp 13526 86
imp 13527 86
imp 436 13528
imp 13529 86
imp 13530 86
all 13531
imp 13532 86
imp 13533 86
all 13534
imp 13535 86
imp 13536 1053
imp 13537 86
imp 13538 86
imp 13517 13539
imp 13540 86
imp 13541 86
all 13542
imp 13543 86
imp 13544 86
all 13545
imp 13546 86
* 1627 735
* 13548 1
+ 17 13549
= 109 13550
imp 13547 13551
imp 13462 13552
imp 13396 13553
imp 13259 13554
= 7890 919
imp 13556 86
all 13557
imp 13558 86
= 9406 12443
imp 13560 86
all 13561
imp 13562 86
+ 12448 396
= 17 13564
imp 13565 86
all 13566
imp 13567 86
imp 13568 86
imp 13563 13569
imp 13570 86
= 5302 2384
imp 13572 86
all 13573
imp 13574 86
imp 5454 8706
all 13576
all 13577
imp 13578 5473
imp 13579 86
imp 13580 86
imp 436 13581
imp 13582 86
imp 13583 86
all 13584
imp 13585 86
imp 13586 86
all 13587
imp 13588 86
imp 13589 7215
imp 13590 86
imp 13591 86
imp 5450 13592
imp 13593 86
imp 13594 86
imp 8690 13595
imp 13596 86
imp 13597 86
imp 8625 13598
imp 13599 86
imp 13600 86
all 13601
imp 13602 86
imp 13603 86
all 13604
imp 13605 86
imp 13606 86
all 13607
imp 13608 86
imp 13609 86
all 13610
imp 13611 86
imp 13612 86
all 13613
imp 13614 86
imp 13575 13615
imp 13575 86
imp 13617 171
imp 13618 86
imp 13616 13619
imp 13620 86
imp 13621 839
imp 13622 86
imp 13623 86
imp 306 13624
imp 13625 86
imp 13626 86
all 13627
imp 13628 86
imp 13629 86
all 13630
imp 13631 86
imp 12460 13632
all 13633
imp 13634 86
imp 13571 13635
imp 13636 86
imp 13637 86
imp 341 13638
imp 13639 86
imp 13640 86
all 13641
imp 13642 86
imp 13643 86
all 13644
imp 13645 86
= 209 12443
imp 13647 86
all 13648
imp 13649 86
+ 12448 124
= 17 13651
imp 13652 86
all 13653
imp 13654 86
imp 13655 86
imp 13650 13656
imp 13657 86
imp 13589 6608
imp 13659 86
imp 13660 86
imp 5450 13661
imp 13662 86
imp 13663 86
imp 8690 13664
imp 13665 86
imp 13666 86
imp 8625 13667
imp 13668 86
imp 13669 86
all 13670
imp 13671 86
imp 13672 86
all 13673
imp 13674 86
imp 13675 86
all 13676
imp 13677 86
imp 13678 86
all 13679
imp 13680 86
imp 13681 86
all 13682
imp 13683 86
imp 13575 13684
imp 13685 13619
imp 13686 86
imp 13687 839
imp 13688 86
imp 13689 86
imp 306 13690
imp 13691 86
imp 13692 86
all 13693
imp 13694 86
imp 13695 86
all 13696
imp 13697 86
imp 12460 13698
all 13699
imp 13700 86
imp 13658 13701
imp 13702 86
imp 13703 86
imp 341 13704
imp 13705 86
imp 13706 86
all 13707
imp 13708 86
imp 13709 86
all 13710
imp 13711 86
imp 3563 903
= 390 646
imp 13714 86
all 13715
imp 13716 86
= 420 1506
imp 530 976
imp 13719 86
imp 13720 86
imp 9667 13721
imp 13722 86
imp 13723 86
imp 13718 13724
imp 13725 86
imp 13726 86
all 13727
imp 13728 86
imp 13729 86
all 13730
imp 13731 86
imp 13732 86
all 13733
imp 13734 86
imp 13735 86
all 13736
imp 13737 86
imp 13717 13738
imp 13739 86
imp 13713 13740
imp 13741 86
= 157 1365
imp 13743 86
all 13744
imp 13745 86
imp 13746 3650
all 13747
all 13748
imp 1128 86
imp 13749 13750
imp 13751 86
imp 13752 86
imp 436 13753
imp 13754 86
imp 13755 86
all 13756
imp 13757 86
imp 13758 86
all 13759
imp 13760 86
imp 13761 1053
imp 13762 86
imp 13763 86
imp 13742 13764
imp 13765 86
imp 13766 86
all 13767
imp 13768 86
imp 13769 86
all 13770
imp 13771 86
* 2352 495
* 13773 1
+ 5 13774
= 124 13775
imp 13772 13776
imp 13712 13777
imp 13646 13778
imp 13559 13779
all 13780
= 9406 1627
imp 13782 86
all 13783
imp 13784 86
= 465 12636
imp 13786 86
all 13787
imp 13788 86
+ 12641 210
= 17 13790
imp 13791 86
all 13792
imp 13793 86
imp 13794 86
imp 13789 13795
imp 13796 86
= 5882 467
imp 13798 86
all 13799
imp 13800 86
imp 650 12669
all 13802
all 13803
imp 13804 669
imp 13805 86
imp 13806 86
imp 436 13807
imp 13808 86
imp 13809 86
all 13810
imp 13811 86
imp 13812 86
all 13813
imp 13814 86
imp 13815 12701
imp 13816 86
imp 13817 86
imp 6019 13818
imp 13819 86
imp 13820 86
imp 9048 13821
imp 13822 86
imp 13823 86
imp 8983 13824
imp 13825 86
imp 13826 86
all 13827
imp 13828 86
imp 13829 86
all 13830
imp 13831 86
imp 13832 86
all 13833
imp 13834 86
imp 13835 86
all 13836
imp 13837 86
imp 13838 86
all 13839
imp 13840 86
imp 13801 13841
imp 13801 86
imp 13843 171
imp 13844 86
imp 13842 13845
imp 13846 86
imp 13847 839
imp 13848 86
imp 13849 86
imp 306 13850
imp 13851 86
imp 13852 86
all 13853
imp 13854 86
imp 13855 86
all 13856
imp 13857 86
imp 12653 13858
all 13859
imp 13860 86
imp 13797 13861
imp 13862 86
imp 13863 86
imp 341 13864
imp 13865 86
imp 13866 86
all 13867
imp 13868 86
imp 13869 86
all 13870
imp 13871 86
= 209 12636
imp 13873 86
all 13874
imp 13875 86
+ 12641 124
= 17 13877
imp 13878 86
all 13879
imp 13880 86
imp 13881 86
imp 13876 13882
imp 13883 86
imp 13815 6960
imp 13885 86
imp 13886 86
imp 6019 13887
imp 13888 86
imp 13889 86
imp 9048 13890
imp 13891 86
imp 13892 86
imp 8983 13893
imp 13894 86
imp 13895 86
all 13896
imp 13897 86
imp 13898 86
all 13899
imp 13900 86
imp 13901 86
all 13902
imp 13903 86
imp 13904 86
all 13905
imp 13906 86
imp 13907 86
all 13908
imp 13909 86
imp 13801 13910
imp 13911 13845
imp 13912 86
imp 13913 839
imp 13914 86
imp 13915 86
imp 306 13916
imp 13917 86
imp 13918 86
all 13919
imp 13920 86
imp 13921 86
all 13922
imp 13923 86
imp 12653 13924
all 13925
imp 13926 86
imp 13884 13927
imp 13928 86
imp 13929 86
imp 341 13930
imp 13931 86
imp 13932 86
all 13933
imp 13934 86
imp 13935 86
all 13936
imp 13937 86
= 1406 359
imp 13939 86
all 13940
imp 13941 86
imp 13942 903
+ 359 1
= 13944 421
imp 13945 86
all 13946
imp 13947 86
+ 1365 109
= 13949 466
imp 3422 752
imp 13951 86
imp 13952 86
imp 436 13953
imp 13954 86
imp 13955 86
all 13956
imp 13957 86
imp 13958 86
all 13959
imp 13960 86
imp 13961 976
imp 13962 86
imp 13963 86
imp 1448 13964
imp 13965 86
imp 13966 86
imp 13950 13967
imp 13968 86
imp 13969 86
all 13970
imp 13971 86
imp 13972 86
all 13973
imp 13974 86
imp 13975 86
all 13976
imp 13977 86
imp 13978 86
all 13979
imp 13980 86
imp 13948 13981
imp 13982 86
imp 13943 13983
imp 13984 86
imp 614 1485
all 13986
all 13987
= 342 620
imp 13989 86
all 13990
imp 13991 86
+ 625 109
= 17 13993
imp 13994 86
all 13995
imp 13996 86
imp 13997 86
imp 13992 13998
imp 13999 86
imp 14000 86
imp 13988 14001
imp 14002 86
imp 14003 86
imp 436 14004
imp 14005 86
imp 14006 86
all 14007
imp 14008 86
imp 14009 86
all 14010
imp 14011 86
imp 14012 1053
imp 14013 86
imp 14014 86
imp 13985 14015
imp 14016 86
imp 14017 86
all 14018
imp 14019 86
imp 14020 86
all 14021
imp 14022 86
* 411 711
* 14024 1
+ 5 14025
= 17 14026
imp 14023 14027
imp 13938 14028
imp 13872 14029
imp 13785 14030
all 14031
all 14032
= 209 2352
imp 14034 86
all 14035
imp 14036 86
= 1607 1170
imp 14038 86
all 14039
imp 14040 86
imp 915 12998
all 14042
all 14043
imp 14044 1792
imp 14045 86
imp 14046 86
imp 436 14047
imp 14048 86
imp 14049 86
all 14050
imp 14051 86
imp 14052 86
all 14053
imp 14054 86
imp 14055 13030
imp 14056 86
imp 14057 86
imp 1760 14058
imp 14059 86
imp 14060 86
imp 12982 14061
imp 14062 86
imp 14063 86
imp 12917 14064
imp 14065 86
imp 14066 86
all 14067
imp 14068 86
imp 14069 86
all 14070
imp 14071 86
imp 14072 86
all 14073
imp 14074 86
imp 14075 86
all 14076
imp 14077 86
imp 14078 86
all 14079
imp 14080 86
imp 14041 14081
imp 14041 86
imp 14083 171
imp 14084 86
imp 14082 14085
imp 14086 86
imp 14087 839
imp 14088 86
imp 14089 86
imp 306 14090
imp 14091 86
imp 14092 86
all 14093
imp 14094 86
imp 14095 86
all 14096
imp 14097 86
imp 12898 14098
all 14099
imp 14100 86
imp 3258 14101
imp 14102 86
imp 14103 86
imp 341 14104
imp 14105 86
imp 14106 86
all 14107
imp 14108 86
imp 14109 86
all 14110
imp 14111 86
= 209 3245
imp 14113 86
all 14114
imp 14115 86
+ 3250 124
= 17 14117
imp 14118 86
all 14119
imp 14120 86
imp 14121 86
imp 14116 14122
imp 14123 86
imp 14055 7215
imp 14125 86
imp 14126 86
imp 1760 14127
imp 14128 86
imp 14129 86
imp 12982 14130
imp 14131 86
imp 14132 86
imp 12917 14133
imp 14134 86
imp 14135 86
all 14136
imp 14137 86
imp 14138 86
all 14139
imp 14140 86
imp 14141 86
all 14142
imp 14143 86
imp 14144 86
all 14145
imp 14146 86
imp 14147 86
all 14148
imp 14149 86
imp 14041 14150
imp 14151 14085
imp 14152 86
imp 14153 839
imp 14154 86
imp 14155 86
imp 306 14156
imp 14157 86
imp 14158 86
all 14159
imp 14160 86
imp 14161 86
all 14162
imp 14163 86
imp 12898 14164
all 14165
imp 14166 86
imp 14124 14167
imp 14168 86
imp 14169 86
imp 341 14170
imp 14171 86
imp 14172 86
all 14173
imp 14174 86
imp 14175 86
all 14176
imp 14177 86
= 3929 538
imp 14179 86
all 14180
imp 14181 86
imp 14182 903
= 2161 1159
imp 14184 86
all 14185
imp 14186 86
= 2166 1169
imp 10104 2225
imp 14189 86
imp 14190 86
imp 14188 14191
imp 14192 86
imp 14193 86
all 14194
imp 14195 86
imp 14196 86
all 14197
imp 14198 86
imp 14199 86
all 14200
imp 14201 86
imp 14202 86
all 14203
imp 14204 86
imp 14187 14205
imp 14206 86
imp 14183 14207
imp 14208 86
imp 2250 4018
all 14210
all 14211
imp 14212 2285
imp 14213 86
imp 14214 86
imp 436 14215
imp 14216 86
imp 14217 86
all 14218
imp 14219 86
imp 14220 86
all 14221
imp 14222 86
imp 14223 1053
imp 14224 86
imp 14225 86
imp 14209 14226
imp 14227 86
imp 14228 86
all 14229
imp 14230 86
imp 14231 86
all 14232
imp 14233 86
* 1152 398
* 14235 1
+ 5 14236
= 17 14237
imp 14234 14238
imp 14178 14239
imp 14112 14240
imp 14037 14241
all 14242
all 14243
all 14244
spec 14245 109 4517
spec 14033 17 14246
spec 13781 5 14247
spec 13555 1 14248
= 1696 503
imp 14250 86
all 14251
imp 14252 86
= 11988 5
imp 14254 86
all 14255
imp 14256 86
= 465 5
imp 14258 86
all 14259
imp 14260 86
imp 14257 14261
imp 13282 14262
= 7890 17
imp 14264 86
all 14265
imp 14266 86
= 7890 5
imp 14268 86
all 14269
imp 14270 86
imp 105 14271
imp 14267 14272
all 14273
spec 122 231 4517
spec 14274 597 14275
spec 14263 2032 14276
mp 13250 14277 4517
spec 99 597 4517
mp 14253 14278 14279
mp 12081 14249 14280
mp 12168 14281 4517
mp 12234 14282 4517
mp 12290 14283 4517
intro 14284
intro 14285
intro 14286
intro 14287
gen 14288
gen 14289
gen 14290
gen 14291
mp 13255 4517 14292
spec 13246 210 14293
spec 12878 109 14294
spec 12618 5 14295
mp 12429 14296 4517
mp 12338 14297 4517
mp 9289 14298 4517
mp 10227 12312 14299
intro 14300
mp 9394 4517 4517
intro 14302
intro 14303
mp 9396 4517 14304
intro 14305
dne 14306
mp 9394 14301 14307
intro 14308
mp 9393 4517 4517
intro 14310
intro 14311
mp 9396 4517 14312
intro 14313
dne 14314
mp 9393 14309 14315
intro 14316
mp 9397 4517 4517
intro 14318
intro 14319
mp 9399 4517 14320
intro 14321
dne 14322
mp 9397 14317 14323
intro 14324
mp 9289 4517 4517
intro 14326
intro 14327
mp 9399 4517 14328
intro 14329
dne 14330
mp 9289 14325 14331
intro 14332
mp 9400 14333 4517
mp 10224 4517 14334
intro 14335
gen 14336
mp 9402 4517 14337
intro 14338
dne 14339
mp 10220 4517 14340
intro 14341
gen 14342
mp 9405 10216 14343
intro 14344
dne 14345
intro 14346
mp 7878 4517 4517
intro 14348
intro 14349
mp 7880 4517 14350
intro 14351
dne 14352
mp 7878 14347 14353
intro 14354
mp 7877 4517 4517
intro 14356
intro 14357
mp 7880 4517 14358
intro 14359
dne 14360
mp 7877 14355 14361
intro 14362
mp 7881 4517 4517
intro 14364
intro 14365
mp 7883 4517 14366
intro 14367
dne 14368
mp 7881 14363 14369
intro 14370
mp 7729 4517 4517
intro 14372
intro 14373
mp 7883 4517 14374
intro 14375
dne 14376
mp 7729 14371 14377
intro 14378
mp 7884 14379 4517
mp 9208 4517 14380
intro 14381
gen 14382
mp 7886 4517 14383
intro 14384
dne 14385
mp 9204 4517 14386
intro 14387
gen 14388
mp 7889 9200 14389
intro 14390
dne 14391
intro 14392
mp 5542 4517 4517
intro 14394
intro 14395
mp 5544 4517 14396
intro 14397
dne 14398
mp 5542 14393 14399
intro 14400
mp 5541 4517 4517
intro 14402
intro 14403
mp 5544 4517 14404
intro 14405
dne 14406
mp 5541 14401 14407
intro 14408
mp 5545 4517 4517
intro 14410
intro 14411
mp 5547 4517 14412
intro 14413
dne 14414
mp 5545 14409 14415
intro 14416
mp 5279 4517 4517
intro 14418
intro 14419
mp 5547 4517 14420
intro 14421
dne 14422
mp 5279 14417 14423
intro 14424
mp 5548 14425 4517
mp 7638 4517 14426
intro 14427
gen 14428
mp 5550 4517 14429
intro 14430
dne 14431
mp 7634 4517 14432
intro 14433
gen 14434
mp 5553 7631 14435
intro 14436
dne 14437
intro 14438
intro 14439
intro 14440
gen 14441
gen 14442
gen 14443
intro 14444
intro 14445
gen 14446
mp 3189 5134 14447
gen 14448
gen 14449
gen 14450
gen 14451
gen 14452
gen 14453
gen 14454
intro 14455
= 209 1026
imp 14457 86
all 14458
imp 14459 86
+ 1031 124
= 17 14461
imp 14462 86
all 14463
imp 14464 86
imp 14465 86
imp 14460 14466
imp 14467 86
imp 1604 3064
all 14469
imp 14470 86
imp 14468 14471
imp 14472 86
imp 14473 86
imp 341 14474
imp 14475 86
imp 14476 86
all 14477
imp 14478 86
imp 14479 86
all 14480
imp 14481 86
= 3409 396
imp 14483 86
all 14484
imp 14485 86
imp 14486 903
= 13468 359
imp 14488 86
all 14489
imp 14490 86
= 13473 1365
imp 3446 13496
imp 14493 86
imp 14494 86
imp 14492 14495
imp 14496 86
imp 14497 86
all 14498
imp 14499 86
imp 14500 86
all 14501
imp 14502 86
imp 14503 86
all 14504
imp 14505 86
imp 14506 86
all 14507
imp 14508 86
imp 14491 14509
imp 14510 86
imp 14487 14511
imp 14512 86
imp 13521 3483
all 14514
all 14515
imp 14516 13525
imp 14517 86
imp 14518 86
imp 436 14519
imp 14520 86
imp 14521 86
all 14522
imp 14523 86
imp 14524 86
all 14525
imp 14526 86
imp 14527 1053
imp 14528 86
imp 14529 86
imp 14513 14530
imp 14531 86
imp 14532 86
all 14533
imp 14534 86
imp 14535 86
all 14536
imp 14537 86
= 109 8
imp 14539 86
imp 14538 14540
imp 14541 86
imp 14542 86
imp 14482 14543
imp 14544 86
imp 14545 86
all 14546
imp 14547 86
imp 14548 86
all 14549
imp 14550 86
imp 1004 9355
all 14552
all 14553
imp 14554 1040
imp 14555 86
imp 14556 86
imp 436 14557
imp 14558 86
imp 14559 86
all 14560
imp 14561 86
imp 14562 86
all 14563
imp 14564 86
imp 14565 1053
imp 14566 86
imp 14567 86
imp 4979 14568
imp 14569 86
imp 14570 86
all 14571
imp 14572 86
imp 14573 86
all 14574
imp 14575 86
imp 14576 839
imp 14577 86
imp 14578 86
imp 306 14579
imp 14580 86
imp 14581 86
all 14582
imp 14583 86
imp 14584 86
all 14585
imp 14586 86
imp 5150 14587
all 14588
imp 14589 86
imp 5146 14590
imp 14591 86
imp 14592 86
imp 341 14593
imp 14594 86
imp 14595 86
all 14596
imp 14597 86
imp 14598 86
all 14599
imp 14600 86
= 898 381
imp 14602 86
all 14603
imp 14604 86
imp 14605 903
= 390 376
imp 14607 86
all 14608
imp 14609 86
= 420 597
imp 946 13721
imp 14612 86
imp 14613 86
imp 14611 14614
imp 14615 86
imp 14616 86
all 14617
imp 14618 86
imp 14619 86
all 14620
imp 14621 86
imp 14622 86
all 14623
imp 14624 86
imp 14625 86
all 14626
imp 14627 86
imp 14610 14628
imp 14629 86
imp 14606 14630
imp 14631 86
imp 13746 1020
all 14633
all 14634
imp 14635 13750
imp 14636 86
imp 14637 86
imp 436 14638
imp 14639 86
imp 14640 86
all 14641
imp 14642 86
imp 14643 86
all 14644
imp 14645 86
imp 14646 1053
imp 14647 86
imp 14648 86
imp 14632 14649
imp 14650 86
imp 14651 86
all 14652
imp 14653 86
imp 14654 86
all 14655
imp 14656 86
imp 14657 5543
imp 14658 86
imp 14659 86
imp 14601 14660
imp 14661 86
imp 14662 86
all 14663
imp 14664 86
imp 14665 86
all 14666
imp 14667 86
* 539 109
s 14669
= 157 14670
imp 14671 86
all 14672
imp 14673 86
* 1 14670
+ 14675 17
= 124 14676
imp 14677 86
all 14678
imp 14679 86
imp 14680 86
imp 14674 14681
imp 14682 86
* 3095 109
s 14684
= 822 14685
imp 14686 86
all 14687
imp 14688 86
* 1 14685
+ 14690 18
= 124 14691
imp 14692 86
all 14693
imp 14694 86
imp 14695 86
imp 14689 14696
imp 14697 86
imp 14698 86
imp 14657 14699
imp 14700 86
imp 14701 86
imp 14683 14702
imp 14703 86
imp 14704 86
all 14705
imp 14706 86
imp 14707 86
all 14708
= 209 208
imp 14710 86
all 14711
imp 14712 86
spec 2018 109 4517
spec 89 231 4517
mp 14713 14714 14715
= 9739 210
imp 14717 86
all 14718
imp 14719 86
imp 14720 903
= 905 495
imp 14722 86
all 14723
imp 14724 86
= 910 391
imp 9773 979
imp 14727 86
imp 14728 86
imp 14726 14729
imp 14730 86
imp 14731 86
all 14732
imp 14733 86
imp 14734 86
all 14735
imp 14736 86
imp 14737 86
all 14738
imp 14739 86
imp 14740 86
all 14741
imp 14742 86
imp 14725 14743
imp 14744 86
imp 14721 14745
imp 14746 86
imp 1004 9813
all 14748
all 14749
imp 14750 1040
imp 14751 86
imp 14752 86
imp 436 14753
imp 14754 86
imp 14755 86
all 14756
imp 14757 86
imp 14758 86
all 14759
imp 14760 86
imp 14761 1053
imp 14762 86
imp 14763 86
imp 14747 14764
imp 14765 86
imp 14766 86
all 14767
imp 14768 86
imp 14769 86
all 14770
imp 14771 86
imp 14772 839
imp 14773 86
imp 14774 86
imp 306 14775
imp 14776 86
imp 14777 86
all 14778
imp 14779 86
imp 14780 86
all 14781
imp 14782 86
imp 380 14783
all 14784
imp 14785 86
imp 5644 14786
imp 14787 86
imp 14788 86
imp 341 14789
imp 14790 86
imp 14791 86
all 14792
imp 14793 86
imp 14794 86
all 14795
imp 14796 86
= 1900 359
imp 14798 86
all 14799
imp 14800 86
imp 14801 903
= 13944 419
imp 14803 86
all 14804
imp 14805 86
= 13949 385
imp 1944 13964
imp 14808 86
imp 14809 86
imp 14807 14810
imp 14811 86
imp 14812 86
all 14813
imp 14814 86
imp 14815 86
all 14816
imp 14817 86
imp 14818 86
all 14819
imp 14820 86
imp 14821 86
all 14822
imp 14823 86
imp 14806 14824
imp 14825 86
imp 14802 14826
imp 14827 86
imp 614 1981
all 14829
all 14830
imp 14831 14001
imp 14832 86
imp 14833 86
imp 436 14834
imp 14835 86
imp 14836 86
all 14837
imp 14838 86
imp 14839 86
all 14840
imp 14841 86
imp 14842 1053
imp 14843 86
imp 14844 86
imp 14828 14845
imp 14846 86
imp 14847 86
all 14848
imp 14849 86
imp 14850 86
all 14851
imp 14852 86
imp 14853 7879
imp 14854 86
imp 14855 86
imp 14797 14856
imp 14857 86
imp 14858 86
all 14859
imp 14860 86
imp 14861 86
all 14862
imp 14863 86
= 1628 210
imp 14865 86
all 14866
imp 14867 86
imp 14868 903
= 905 711
imp 14870 86
all 14871
imp 14872 86
= 910 765
imp 1669 979
imp 14875 86
imp 14876 86
imp 14874 14877
imp 14878 86
imp 14879 86
all 14880
imp 14881 86
imp 14882 86
all 14883
imp 14884 86
imp 14885 86
all 14886
imp 14887 86
imp 14888 86
all 14889
imp 14890 86
imp 14873 14891
imp 14892 86
imp 14869 14893
imp 14894 86
imp 1004 1776
all 14896
all 14897
imp 14898 1040
imp 14899 86
imp 14900 86
imp 436 14901
imp 14902 86
imp 14903 86
all 14904
imp 14905 86
imp 14906 86
all 14907
imp 14908 86
imp 14909 1053
imp 14910 86
imp 14911 86
imp 14895 14912
imp 14913 86
imp 14914 86
all 14915
imp 14916 86
imp 14917 86
all 14918
imp 14919 86
imp 14920 839
imp 14921 86
imp 14922 86
imp 306 14923
imp 14924 86
imp 14925 86
all 14926
imp 14927 86
imp 14928 86
all 14929
imp 14930 86
imp 1132 14931
all 14932
imp 14933 86
imp 7650 14934
imp 14935 86
imp 14936 86
imp 341 14937
imp 14938 86
imp 14939 86
all 14940
imp 14941 86
imp 14942 86
all 14943
imp 14944 86
= 11465 376
imp 14946 86
all 14947
imp 14948 86
imp 14949 903
+ 376 1
= 14951 1365
imp 14952 86
all 14953
imp 14954 86
+ 597 109
= 14956 735
= 465 5459
imp 14958 86
all 14959
imp 14960 86
+ 5464 210
= 17 14962
imp 14963 86
all 14964
imp 14965 86
imp 14966 86
imp 14961 14967
imp 14968 86
imp 14969 86
imp 9304 14970
imp 14971 86
imp 14972 86
imp 436 14973
imp 14974 86
imp 14975 86
all 14976
imp 14977 86
imp 14978 86
all 14979
imp 14980 86
imp 918 1792
imp 14982 86
imp 14983 86
imp 436 14984
imp 14985 86
imp 14986 86
all 14987
imp 14988 86
imp 14989 86
all 14990
imp 14991 86
imp 14992 976
imp 14993 86
imp 14994 86
imp 14981 14995
imp 14996 86
imp 14997 86
imp 14957 14998
imp 14999 86
imp 15000 86
all 15001
imp 15002 86
imp 15003 86
all 15004
imp 15005 86
imp 15006 86
all 15007
imp 15008 86
imp 15009 86
all 15010
imp 15011 86
imp 14955 15012
imp 15013 86
imp 14950 15014
imp 15015 86
* 5 735
s 15017
+ 15018 1
= 15019 447
imp 15020 86
all 15021
imp 15022 86
+ 452 15017
= 124 15024
imp 15025 86
all 15026
imp 15027 86
imp 15028 86
imp 15023 15029
imp 15030 86
imp 277 15031
imp 2195 15032
all 15033
all 15034
imp 1381 86
imp 15035 15036
imp 15037 86
imp 15038 86
imp 436 15039
imp 15040 86
imp 15041 86
all 15042
imp 15043 86
imp 15044 86
all 15045
imp 15046 86
imp 15047 1053
imp 15048 86
imp 15049 86
imp 15016 15050
imp 15051 86
imp 15052 86
all 15053
imp 15054 86
imp 15055 86
all 15056
imp 15057 86
imp 15058 9395
imp 15059 86
imp 15060 86
imp 14945 15061
imp 15062 86
imp 15063 86
all 15064
imp 15065 86
imp 15066 86
all 15067
imp 15068 86
= 465 362
imp 15070 86
all 15071
imp 15072 86
+ 367 210
= 17 15074
imp 15075 86
all 15076
imp 15077 86
imp 15078 86
imp 15073 15079
imp 15080 86
imp 15081 14786
imp 15082 86
imp 15083 86
imp 341 15084
imp 15085 86
imp 15086 86
all 15087
imp 15088 86
imp 15089 86
all 15090
imp 15091 86
= 210 25
imp 15093 86
imp 14853 15094
imp 15095 86
imp 15096 86
imp 15092 15097
imp 15098 86
imp 15099 86
all 15100
imp 15101 86
spec 15067 5 4517
spec 15100 1 4517
= 210 334
imp 15105 86
all 15106
imp 15107 86
imp 15108 86
imp 332 15109
imp 15110 86
= 210 1032
imp 15112 86
all 15113
imp 15114 86
imp 15115 86
imp 1030 15116
imp 15117 86
= 381 299
imp 15119 86
all 15120
imp 15121 86
imp 15122 86
imp 297 15123
imp 15124 86
= 381 831
imp 15126 86
all 15127
imp 15128 86
imp 15129 86
imp 829 15130
imp 15131 86
imp 15132 86
imp 3053 15133
imp 15134 86
imp 15135 86
imp 15125 15136
imp 15137 86
imp 15138 86
all 15139
imp 15140 86
imp 15141 86
all 15142
imp 15143 86
imp 1604 15144
all 15145
imp 15146 86
imp 15118 15147
imp 15148 86
imp 15149 86
imp 15111 15150
imp 15151 86
imp 15152 86
all 15153
imp 15154 86
spec 14599 109 4517
s 5046
= 326 15157
imp 15158 86
all 15159
imp 15160 86
* 1 15157
+ 15162 0
= 124 15163
imp 15164 86
all 15165
imp 15166 86
imp 15167 86
imp 15161 15168
imp 15169 86
* 231 538
s 15171
= 157 15172
imp 15173 86
all 15174
imp 15175 86
* 1 15172
+ 15177 17
= 396 15178
imp 15179 86
all 15180
imp 15181 86
imp 15182 86
imp 15176 15183
imp 15184 86
* 823 538
s 15186
= 822 15187
imp 15188 86
all 15189
imp 15190 86
* 1 15187
+ 15192 18
= 396 15193
imp 15194 86
all 15195
imp 15196 86
imp 15197 86
imp 15191 15198
imp 15199 86
imp 15200 86
imp 2129 15201
imp 15202 86
imp 15203 86
imp 15185 15204
imp 15205 86
imp 15206 86
all 15207
imp 15208 86
imp 15209 86
all 15210
imp 15211 86
imp 1364 15212
all 15213
imp 15214 86
imp 14683 15215
imp 15216 86
imp 15217 86
imp 15170 15218
imp 15219 86
spec 15153 17 4517
mp 15170 4517 4517
mp 14683 4517 4517
* 231 396
s 15224
= 157 15225
imp 15226 86
all 15227
imp 15228 86
* 1 15225
+ 15230 17
= 381 15231
imp 15232 86
all 15233
imp 15234 86
imp 15235 86
imp 15229 15236
imp 15237 86
* 823 396
s 15239
= 822 15240
imp 15241 86
all 15242
imp 15243 86
* 1 15240
+ 15245 18
= 381 15246
imp 15247 86
all 15248
imp 15249 86
imp 15250 86
imp 15244 15251
imp 15252 86
imp 15253 86
imp 3053 15254
imp 15255 86
imp 15256 86
imp 15238 15257
imp 15258 86
imp 15259 86
all 15260
imp 15261 86
imp 15262 86
all 15263
imp 15264 86
imp 5573 15265
spec 15266 1 4517
= 13468 1024
imp 15268 86
all 15269
imp 15270 86
= 390 5
imp 15272 86
all 15273
imp 15274 86
imp 15275 192
imp 534 15276
= 342 17
imp 15278 86
all 15279
imp 15280 86
= 342 5
imp 15282 86
all 15283
imp 15284 86
imp 105 15285
imp 15281 15286
all 15287
spec 122 173 4517
spec 15288 538 15289
spec 15277 539 15290
mp 1364 15291 4517
spec 99 538 4517
mp 15271 15292 15293
mp 3114 15267 15294
intro 15295
gen 15296
mp 15214 15223 15297
intro 15298
mp 15217 15222 15299
intro 15300
mp 15220 15221 15301
intro 15302
mp 15155 15156 15303
intro 15304
mp 14601 4517 15305
mp 14657 4517 4517
= 465 14685
imp 15308 86
all 15309
imp 15310 86
+ 14690 210
= 124 15312
imp 15313 86
all 15314
imp 15315 86
imp 15316 86
imp 15311 15317
imp 15318 86
* 5554 124
s 15320
= 7890 15321
imp 15322 86
all 15323
imp 15324 86
* 1 15321
+ 15326 538
= 210 15327
imp 15328 86
all 15329
imp 15330 86
imp 15331 86
imp 15325 15332
imp 15333 86
= 7 15321
imp 15335 86
all 15336
imp 15337 86
+ 15326 5
= 210 15339
imp 15340 86
all 15341
imp 15342 86
imp 15343 86
imp 15338 15344
imp 15345 86
= 210 1
imp 15346 15347
imp 15334 15348
* 7891 210
s 15350
= 157 15351
imp 15352 86
all 15353
imp 15354 86
* 1 15351
+ 15356 17
= 538 15357
imp 15358 86
all 15359
imp 15360 86
imp 15361 86
imp 15355 15362
imp 15363 86
= 7 15351
imp 15365 86
all 15366
imp 15367 86
+ 15356 5
= 538 15369
imp 15370 86
all 15371
imp 15372 86
imp 15373 86
imp 15368 15374
imp 15375 86
imp 15376 101
imp 15364 15377
all 15378
= 7 15172
imp 15380 86
all 15381
imp 15382 86
+ 15177 5
= 396 15384
imp 15385 86
all 15386
imp 15387 86
imp 15388 86
imp 15383 15389
imp 15390 86
imp 15391 101
imp 15185 15392
all 15393
all 15394
= 381 311
imp 15396 86
all 15397
imp 15398 86
imp 15399 86
imp 310 15400
imp 15401 86
imp 15402 101
imp 15125 15403
all 15404
all 15405
all 15406
spec 324 109 4517
spec 15407 17 15408
spec 15395 211 15409
spec 15379 124 15410
spec 15349 8 15411
mp 15319 15412 4517
mp 14698 15413 4517
mp 5542 15307 15414
intro 15415
mp 14659 15306 15416
intro 15417
mp 14662 15104 15418
intro 15419
mp 15102 15103 15420
intro 15421
intro 15422
mp 14698 4517 4517
intro 15424
intro 15425
mp 14700 4517 15426
intro 15427
dne 15428
mp 14698 15423 15429
intro 15430
intro 15307
intro 15432
mp 14700 4517 15433
intro 15434
dne 15435
mp 14657 15431 15436
intro 15437
mp 14701 4517 4517
intro 15439
intro 15440
mp 14703 4517 15441
intro 15442
dne 15443
mp 14701 15438 15444
intro 15445
intro 15223
intro 15447
mp 14703 4517 15448
intro 15449
dne 15450
mp 14683 15446 15451
intro 15452
mp 14704 15453 4517
mp 15069 4517 15454
intro 15455
gen 15456
mp 14706 4517 15457
intro 15458
dne 15459
mp 14864 4517 15460
intro 15461
gen 15462
mp 14709 14716 15463
intro 15464
dne 15465
intro 15466
mp 2019 4517 4517
intro 15468
intro 15469
mp 2021 4517 15470
intro 15471
dne 15472
mp 2019 15467 15473
intro 15474
mp 1109 4517 4517
intro 15476
intro 15477
mp 2021 4517 15478
intro 15479
dne 15480
mp 1109 15475 15481
intro 15482
mp 2022 4517 4517
intro 15484
intro 15485
mp 2024 4517 15486
intro 15487
dne 15488
mp 2022 15483 15489
intro 15490
mp 341 4517 4517
intro 15492
intro 15493
mp 2024 4517 15494
intro 15495
dne 15496
mp 341 15491 15497
intro 15498
mp 2025 15499 4517
mp 14668 4517 15500
intro 15501
gen 15502
mp 2027 4517 15503
intro 15504
dne 15505
mp 14551 4517 15506
intro 15507
gen 15508
mp 2030 4517 15509
intro 15510
dne 15511
intro 15512
gen 15513
gen 15514
gen 15515
gen 15516
mp 2323 14456 15517
intro 15518
= 384 398
imp 15520 86
all 15521
imp 15522 86
= 390 1159
imp 15524 86
all 15525
imp 15526 86
= 397 421
imp 15527 15528
= 11791 381
imp 15530 86
all 15531
imp 15532 86
imp 15533 406
imp 15534 86
imp 15529 15535
imp 15536 86
imp 3933 417
= 420 1169
imp 10104 575
imp 15540 86
imp 15541 86
imp 15539 15542
imp 15543 86
imp 15544 86
all 15545
imp 15546 86
imp 15547 86
all 15548
imp 15549 86
imp 15550 86
all 15551
imp 15552 86
imp 15553 86
all 15554
imp 15555 86
imp 15527 15556
imp 15557 86
imp 15538 15558
imp 15559 86
imp 15560 4551
imp 15561 86
imp 15562 86
imp 15537 15563
imp 15564 86
imp 15565 86
all 15566
imp 15567 86
imp 15568 86
all 15569
imp 15570 86
imp 15571 86
all 15572
imp 15573 86
imp 15574 86
all 15575
imp 15576 86
imp 15577 86
all 15578
imp 15579 86
imp 15523 15580
imp 15523 86
imp 15582 171
imp 15583 86
imp 15581 15584
imp 15585 86
imp 15586 839
imp 15587 86
imp 15588 86
imp 306 15589
imp 15590 86
imp 15591 86
all 15592
imp 15593 86
imp 15594 86
all 15595
imp 15596 86
imp 9623 15597
all 15598
imp 15599 86
imp 12602 15600
imp 15601 86
imp 15602 86
imp 341 15603
imp 15604 86
imp 15605 86
all 15606
imp 15607 86
imp 15608 86
all 15609
imp 15610 86
imp 15611 839
imp 15612 86
imp 15613 86
imp 306 15614
imp 15615 86
imp 15616 86
all 15617
imp 15618 86
imp 15619 86
all 15620
imp 15621 86
imp 1604 15622
all 15623
imp 15624 86
imp 14468 15625
imp 15626 86
imp 15627 86
imp 341 15628
imp 15629 86
imp 15630 86
all 15631
imp 15632 86
imp 15633 86
all 15634
imp 15635 86
= 13274 597
imp 15637 86
all 15638
imp 15639 86
= 390 398
imp 15641 86
all 15642
imp 15643 86
= 397 711
imp 15644 15645
= 7742 381
imp 15647 86
all 15648
imp 15649 86
imp 15650 406
imp 15651 86
imp 15646 15652
imp 15653 86
imp 2363 417
= 420 646
imp 9452 575
imp 15657 86
imp 15658 86
imp 15656 15659
imp 15660 86
imp 15661 86
all 15662
imp 15663 86
imp 15664 86
all 15665
imp 15666 86
imp 15667 86
all 15668
imp 15669 86
imp 15670 86
all 15671
imp 15672 86
imp 15644 15673
imp 15674 86
imp 15655 15675
imp 15676 86
imp 12032 13328
imp 15678 86
imp 15679 86
imp 436 15680
imp 15681 86
imp 15682 86
all 15683
imp 15684 86
imp 15685 86
all 15686
imp 15687 86
imp 15688 2550
imp 15689 86
imp 15690 86
imp 13312 15691
imp 15692 86
imp 15693 86
imp 15677 15694
imp 15695 86
imp 15696 86
imp 15654 15697
imp 15698 86
imp 15699 86
all 15700
imp 15701 86
imp 15702 86
all 15703
imp 15704 86
imp 15705 86
all 15706
imp 15707 86
imp 15708 86
all 15709
imp 15710 86
imp 15711 86
all 15712
imp 15713 86
imp 15640 15714
imp 15640 86
imp 15716 171
imp 15717 86
imp 15715 15718
imp 15719 86
imp 15720 839
imp 15721 86
imp 15722 86
imp 306 15723
imp 15724 86
imp 15725 86
all 15726
imp 15727 86
imp 15728 86
all 15729
imp 15730 86
imp 5150 15731
all 15732
imp 15733 86
imp 2284 15734
imp 15735 86
imp 15736 86
imp 341 15737
imp 15738 86
imp 15739 86
all 15740
imp 15741 86
imp 15742 86
all 15743
imp 15744 86
imp 15745 14540
imp 15746 86
imp 15747 86
imp 15636 15748
imp 15749 86
imp 15750 86
all 15751
imp 15752 86
imp 15753 86
all 15754
imp 15755 86
= 384 391
imp 15757 86
all 15758
imp 15759 86
= 390 1506
imp 15761 86
all 15762
imp 15763 86
= 397 1159
imp 15764 15765
+ 1506 1
= 15767 381
imp 15768 86
all 15769
imp 15770 86
imp 15771 406
imp 15772 86
imp 15766 15773
imp 15774 86
imp 4149 417
= 420 437
= 157 4161
imp 15778 86
all 15779
imp 15780 86
imp 15781 461
all 15782
all 15783
* 2727 5
s 15785
= 465 15786
imp 15787 86
all 15788
imp 15789 86
* 1 15786
+ 15791 210
= 17 15792
imp 15793 86
all 15794
imp 15795 86
imp 15796 86
imp 15790 15797
imp 15798 86
imp 15799 86
imp 15784 15800
imp 15801 86
imp 15802 86
imp 436 15803
imp 15804 86
imp 15805 86
all 15806
imp 15807 86
imp 15808 86
all 15809
imp 15810 86
imp 15811 575
imp 15812 86
imp 15813 86
imp 15777 15814
imp 15815 86
imp 15816 86
all 15817
imp 15818 86
imp 15819 86
all 15820
imp 15821 86
imp 15822 86
all 15823
imp 15824 86
imp 15825 86
all 15826
imp 15827 86
imp 15764 15828
imp 15829 86
imp 15776 15830
imp 15831 86
imp 15832 7916
imp 15833 86
imp 15834 86
imp 15775 15835
imp 15836 86
imp 15837 86
all 15838
imp 15839 86
imp 15840 86
all 15841
imp 15842 86
imp 15843 86
all 15844
imp 15845 86
imp 15846 86
all 15847
imp 15848 86
imp 15849 86
all 15850
imp 15851 86
imp 15760 15852
imp 15760 86
imp 15854 171
imp 15855 86
imp 15853 15856
imp 15857 86
imp 15858 839
imp 15859 86
imp 15860 86
imp 306 15861
imp 15862 86
imp 15863 86
all 15864
imp 15865 86
imp 15866 86
all 15867
imp 15868 86
imp 12634 15869
all 15870
imp 15871 86
imp 9370 15872
imp 15873 86
imp 15874 86
imp 341 15875
imp 15876 86
imp 15877 86
all 15878
imp 15879 86
imp 15880 86
all 15881
imp 15882 86
imp 15883 839
imp 15884 86
imp 15885 86
imp 306 15886
imp 15887 86
imp 15888 86
all 15889
imp 15890 86
imp 15891 86
all 15892
imp 15893 86
imp 5150 15894
all 15895
imp 15896 86
imp 5146 15897
imp 15898 86
imp 15899 86
imp 341 15900
imp 15901 86
imp 15902 86
all 15903
imp 15904 86
imp 15905 86
all 15906
imp 15907 86
= 5302 385
imp 15909 86
all 15910
imp 15911 86
imp 5484 788
imp 15913 86
imp 15914 86
imp 5450 15915
imp 15916 86
imp 15917 86
imp 596 15918
imp 15919 86
imp 15920 86
imp 410 15921
imp 15922 86
imp 15923 86
all 15924
imp 15925 86
imp 15926 86
all 15927
imp 15928 86
imp 15929 86
all 15930
imp 15931 86
imp 15932 86
all 15933
imp 15934 86
imp 15935 86
all 15936
imp 15937 86
imp 15912 15938
imp 15912 86
imp 15940 171
imp 15941 86
imp 15939 15942
imp 15943 86
imp 15944 839
imp 15945 86
imp 15946 86
imp 306 15947
imp 15948 86
imp 15949 86
all 15950
imp 15951 86
imp 15952 86
all 15953
imp 15954 86
imp 380 15955
all 15956
imp 15957 86
imp 375 15958
imp 15959 86
imp 15960 86
imp 341 15961
imp 15962 86
imp 15963 86
all 15964
imp 15965 86
imp 15966 86
all 15967
imp 15968 86
imp 15969 5543
imp 15970 86
imp 15971 86
imp 15908 15972
imp 15973 86
imp 15974 86
all 15975
imp 15976 86
imp 15977 86
all 15978
imp 15979 86
imp 15969 14699
imp 15981 86
imp 15982 86
imp 14683 15983
imp 15984 86
imp 15985 86
all 15986
imp 15987 86
imp 15988 86
all 15989
spec 1335 109 4517
mp 14713 15991 14715
= 384 765
imp 15993 86
all 15994
imp 15995 86
= 390 466
imp 15997 86
all 15998
imp 15999 86
= 397 1506
imp 16000 16001
+ 466 1
= 16003 381
imp 16004 86
all 16005
imp 16006 86
imp 16007 406
imp 16008 86
imp 16002 16009
imp 16010 86
imp 5678 417
= 420 1161
= 157 5690
imp 16014 86
all 16015
imp 16016 86
imp 16017 461
all 16018
all 16019
* 3946 5
s 16021
= 465 16022
imp 16023 86
all 16024
imp 16025 86
* 1 16022
+ 16027 210
= 17 16028
imp 16029 86
all 16030
imp 16031 86
imp 16032 86
imp 16026 16033
imp 16034 86
imp 16035 86
imp 16020 16036
imp 16037 86
imp 16038 86
imp 436 16039
imp 16040 86
imp 16041 86
all 16042
imp 16043 86
imp 16044 86
all 16045
imp 16046 86
imp 16047 575
imp 16048 86
imp 16049 86
imp 16013 16050
imp 16051 86
imp 16052 86
all 16053
imp 16054 86
imp 16055 86
all 16056
imp 16057 86
imp 16058 86
all 16059
imp 16060 86
imp 16061 86
all 16062
imp 16063 86
imp 16000 16064
imp 16065 86
imp 16012 16066
imp 16067 86
imp 16068 8007
imp 16069 86
imp 16070 86
imp 16011 16071
imp 16072 86
imp 16073 86
all 16074
imp 16075 86
imp 16076 86
all 16077
imp 16078 86
imp 16079 86
all 16080
imp 16081 86
imp 16082 86
all 16083
imp 16084 86
imp 16085 86
all 16086
imp 16087 86
imp 15996 16088
imp 15996 86
imp 16090 171
imp 16091 86
imp 16089 16092
imp 16093 86
imp 16094 839
imp 16095 86
imp 16096 86
imp 306 16097
imp 16098 86
imp 16099 86
all 16100
imp 16101 86
imp 16102 86
all 16103
imp 16104 86
imp 12882 16105
all 16106
imp 16107 86
imp 9828 16108
imp 16109 86
imp 16110 86
imp 341 16111
imp 16112 86
imp 16113 86
all 16114
imp 16115 86
imp 16116 86
all 16117
imp 16118 86
imp 16119 839
imp 16120 86
imp 16121 86
imp 306 16122
imp 16123 86
imp 16124 86
all 16125
imp 16126 86
imp 16127 86
all 16128
imp 16129 86
imp 380 16130
all 16131
imp 16132 86
imp 5644 16133
imp 16134 86
imp 16135 86
imp 341 16136
imp 16137 86
imp 16138 86
all 16139
imp 16140 86
imp 16141 86
all 16142
imp 16143 86
= 5882 735
imp 16145 86
all 16146
imp 16147 86
imp 6033 1266
imp 16149 86
imp 16150 86
imp 6019 16151
imp 16152 86
imp 16153 86
imp 1218 16154
imp 16155 86
imp 16156 86
imp 1151 16157
imp 16158 86
imp 16159 86
all 16160
imp 16161 86
imp 16162 86
all 16163
imp 16164 86
imp 16165 86
all 16166
imp 16167 86
imp 16168 86
all 16169
imp 16170 86
imp 16171 86
all 16172
imp 16173 86
imp 16148 16174
imp 16148 86
imp 16176 171
imp 16177 86
imp 16175 16178
imp 16179 86
imp 16180 839
imp 16181 86
imp 16182 86
imp 306 16183
imp 16184 86
imp 16185 86
all 16186
imp 16187 86
imp 16188 86
all 16189
imp 16190 86
imp 1132 16191
all 16192
imp 16193 86
imp 1128 16194
imp 16195 86
imp 16196 86
imp 341 16197
imp 16198 86
imp 16199 86
all 16200
imp 16201 86
imp 16202 86
all 16203
imp 16204 86
imp 16205 7879
imp 16206 86
imp 16207 86
imp 16144 16208
imp 16209 86
imp 16210 86
all 16211
imp 16212 86
imp 16213 86
all 16214
imp 16215 86
= 7 711
imp 16217 86
all 16218
imp 16219 86
= 384 646
imp 16221 86
all 16222
imp 16223 86
= 390 1169
imp 16225 86
all 16226
imp 16227 86
= 397 466
imp 16228 16229
+ 1169 1
= 16231 381
imp 16232 86
all 16233
imp 16234 86
imp 16235 406
imp 16236 86
imp 16230 16237
imp 16238 86
imp 6150 417
= 420 3576
= 157 6162
imp 16242 86
all 16243
imp 16244 86
imp 16245 461
all 16246
all 16247
* 4162 5
s 16249
= 465 16250
imp 16251 86
all 16252
imp 16253 86
* 1 16250
+ 16255 210
= 17 16256
imp 16257 86
all 16258
imp 16259 86
imp 16260 86
imp 16254 16261
imp 16262 86
imp 16263 86
imp 16248 16264
imp 16265 86
imp 16266 86
imp 436 16267
imp 16268 86
imp 16269 86
all 16270
imp 16271 86
imp 16272 86
all 16273
imp 16274 86
imp 16275 575
imp 16276 86
imp 16277 86
imp 16241 16278
imp 16279 86
imp 16280 86
all 16281
imp 16282 86
imp 16283 86
all 16284
imp 16285 86
imp 16286 86
all 16287
imp 16288 86
imp 16289 86
all 16290
imp 16291 86
imp 16228 16292
imp 16293 86
imp 16240 16294
imp 16295 86
imp 16296 7656
imp 16297 86
imp 16298 86
imp 16239 16299
imp 16300 86
imp 16301 86
all 16302
imp 16303 86
imp 16304 86
all 16305
imp 16306 86
imp 16307 86
all 16308
imp 16309 86
imp 16310 86
all 16311
imp 16312 86
imp 16313 86
all 16314
imp 16315 86
imp 16224 16316
imp 16224 86
imp 16318 171
imp 16319 86
imp 16317 16320
imp 16321 86
imp 16322 839
imp 16323 86
imp 16324 86
imp 306 16325
imp 16326 86
imp 16327 86
all 16328
imp 16329 86
imp 16330 86
all 16331
imp 16332 86
imp 16220 16333
all 16334
imp 16335 86
imp 11730 16336
imp 16337 86
imp 16338 86
imp 341 16339
imp 16340 86
imp 16341 86
all 16342
imp 16343 86
imp 16344 86
all 16345
imp 16346 86
imp 16347 839
imp 16348 86
imp 16349 86
imp 306 16350
imp 16351 86
imp 16352 86
all 16353
imp 16354 86
imp 16355 86
all 16356
imp 16357 86
imp 1132 16358
all 16359
imp 16360 86
imp 7650 16361
imp 16362 86
imp 16363 86
imp 341 16364
imp 16365 86
imp 16366 86
all 16367
imp 16368 86
imp 16369 86
all 16370
imp 16371 86
= 7732 495
imp 16373 86
all 16374
imp 16375 86
= 397 765
imp 13717 16377
= 11267 381
imp 16379 86
all 16380
imp 16381 86
imp 16382 406
imp 16383 86
imp 16378 16384
imp 16385 86
imp 3563 417
imp 9667 575
imp 16388 86
imp 16389 86
imp 13718 16390
imp 16391 86
imp 16392 86
all 16393
imp 16394 86
imp 16395 86
all 16396
imp 16397 86
imp 16398 86
all 16399
imp 16400 86
imp 16401 86
all 16402
imp 16403 86
imp 13717 16404
imp 16405 86
imp 16387 16406
imp 16407 86
imp 16408 7826
imp 16409 86
imp 16410 86
imp 16386 16411
imp 16412 86
imp 16413 86
all 16414
imp 16415 86
imp 16416 86
all 16417
imp 16418 86
imp 16419 86
all 16420
imp 16421 86
imp 16422 86
all 16423
imp 16424 86
imp 16425 86
all 16426
imp 16427 86
imp 16376 16428
imp 16376 86
imp 16430 171
imp 16431 86
imp 16429 16432
imp 16433 86
imp 16434 839
imp 16435 86
imp 16436 86
imp 306 16437
imp 16438 86
imp 16439 86
all 16440
imp 16441 86
imp 16442 86
all 16443
imp 16444 86
imp 8084 16445
all 16446
imp 16447 86
imp 14000 16448
imp 16449 86
imp 16450 86
imp 341 16451
imp 16452 86
imp 16453 86
all 16454
imp 16455 86
imp 16456 86
all 16457
imp 16458 86
imp 16459 9395
imp 16460 86
imp 16461 86
imp 16372 16462
imp 16463 86
imp 16464 86
all 16465
imp 16466 86
imp 16467 86
all 16468
imp 16469 86
imp 15081 16133
imp 16471 86
imp 16472 86
imp 341 16473
imp 16474 86
imp 16475 86
all 16476
imp 16477 86
imp 16478 86
all 16479
imp 16480 86
imp 16205 15094
imp 16482 86
imp 16483 86
imp 16481 16484
imp 16485 86
imp 16486 86
all 16487
imp 16488 86
spec 16468 5 4517
spec 16487 1 4517
imp 15611 15133
imp 16492 86
imp 16493 86
imp 15125 16494
imp 16495 86
imp 16496 86
all 16497
imp 16498 86
imp 16499 86
all 16500
imp 16501 86
imp 1604 16502
all 16503
imp 16504 86
imp 15118 16505
imp 16506 86
imp 16507 86
imp 15111 16508
imp 16509 86
imp 16510 86
all 16511
imp 16512 86
spec 15906 109 4517
imp 1575 15201
imp 16515 86
imp 16516 86
imp 15185 16517
imp 16518 86
imp 16519 86
all 16520
imp 16521 86
imp 16522 86
all 16523
imp 16524 86
imp 1364 16525
all 16526
imp 16527 86
imp 14683 16528
imp 16529 86
imp 16530 86
imp 15170 16531
imp 16532 86
spec 16511 17 4517
imp 15611 15254
imp 16535 86
imp 16536 86
imp 15238 16537
imp 16538 86
imp 16539 86
all 16540
imp 16541 86
imp 16542 86
all 16543
imp 16544 86
imp 5573 16545
spec 16546 1 4517
mp 3114 16547 15294
intro 16548
gen 16549
mp 16527 15223 16550
intro 16551
mp 16530 15222 16552
intro 16553
mp 16533 16534 16554
intro 16555
mp 16513 16514 16556
intro 16557
mp 15908 4517 16558
mp 15969 4517 4517
mp 5542 16560 15414
intro 16561
mp 15971 16559 16562
intro 16563
mp 15974 16491 16564
intro 16565
mp 16489 16490 16566
intro 16567
intro 16568
mp 15981 4517 15426
intro 16570
dne 16571
mp 14698 16569 16572
intro 16573
intro 16560
intro 16575
mp 15981 4517 16576
intro 16577
dne 16578
mp 15969 16574 16579
intro 16580
mp 15982 4517 4517
intro 16582
intro 16583
mp 15984 4517 16584
intro 16585
dne 16586
mp 15982 16581 16587
intro 16588
mp 15984 4517 15448
intro 16590
dne 16591
mp 14683 16589 16592
intro 16593
mp 15985 16594 4517
mp 16470 4517 16595
intro 16596
gen 16597
mp 15987 4517 16598
intro 16599
dne 16600
mp 16216 4517 16601
intro 16602
gen 16603
mp 15990 15992 16604
intro 16605
dne 16606
intro 16607
mp 1336 4517 4517
intro 16609
intro 16610
mp 1338 4517 16611
intro 16612
dne 16613
mp 1336 16608 16614
intro 16615
mp 1338 4517 15478
intro 16617
dne 16618
mp 1109 16616 16619
intro 16620
mp 1339 4517 4517
intro 16622
intro 16623
mp 1341 4517 16624
intro 16625
dne 16626
mp 1339 16621 16627
intro 16628
mp 1341 4517 15494
intro 16630
dne 16631
mp 341 16629 16632
intro 16633
mp 1342 16634 4517
mp 15980 4517 16635
intro 16636
gen 16637
mp 1344 4517 16638
intro 16639
dne 16640
mp 15756 4517 16641
intro 16642
gen 16643
mp 1347 4517 16644
intro 16645
dne 16646
intro 16647
gen 16648
gen 16649
gen 16650
gen 16651
gen 16652
gen 16653
gen 16654
mp 1899 15519 16655
intro 16656
* 51 17
s 16658
= 209 16659
imp 16660 86
all 16661
imp 16662 86
* 1 16659
+ 16664 124
= 109 16665
imp 16666 86
all 16667
imp 16668 86
imp 16669 86
imp 16663 16670
imp 16671 86
= 7 16659
imp 16673 86
all 16674
imp 16675 86
+ 16664 5
= 109 16677
imp 16678 86
all 16679
imp 16680 86
imp 16681 86
imp 16676 16682
imp 16683 86
= 109 1
imp 16684 16685
imp 16672 16686
= 157 15157
imp 16688 86
all 16689
imp 16690 86
+ 15162 17
= 124 16692
imp 16693 86
all 16694
imp 16695 86
imp 16696 86
imp 16691 16697
imp 16698 86
= 7 15157
imp 16700 86
all 16701
imp 16702 86
+ 15162 5
= 124 16704
imp 16705 86
all 16706
imp 16707 86
imp 16708 86
imp 16703 16709
imp 16710 86
imp 16711 101
imp 16699 16712
all 16713
= 538 299
imp 16715 86
all 16716
imp 16717 86
imp 16718 86
imp 297 16719
imp 16720 86
= 538 311
imp 16722 86
all 16723
imp 16724 86
imp 16725 86
imp 310 16726
imp 16727 86
imp 16728 101
imp 16721 16729
all 16730
all 16731
all 16732
spec 324 5 4517
spec 16733 1 16734
spec 322 0 16735
spec 16714 17 16736
spec 16687 0 16737
mp 354 16738 4517
mp 341 16739 4517
intro 16740
mp 1077 4517 4517
intro 16742
intro 16743
mp 1079 4517 16744
intro 16745
dne 16746
mp 1077 16741 16747
intro 16748
mp 354 4517 4517
intro 16750
intro 16751
mp 1079 4517 16752
intro 16753
dne 16754
mp 354 16749 16755
intro 16756
mp 1080 4517 4517
intro 16758
intro 16759
mp 1082 4517 16760
intro 16761
dne 16762
mp 1080 16757 16763
intro 16764
mp 1082 4517 15494
intro 16766
dne 16767
mp 341 16765 16768
intro 16769
mp 1083 16770 4517
mp 602 4517 16771
intro 16772
gen 16773
mp 1085 4517 16774
intro 16775
dne 16776
mp 903 4517 16777
intro 16778
gen 16779
mp 1088 4517 16780
intro 16781
dne 16782
intro 16783
gen 16784
gen 16785
gen 16786
mp 1093 16657 16787
intro 16788
mp 877 4517 4517
intro 16790
intro 16791
mp 879 4517 16792
intro 16793
dne 16794
mp 877 16741 16795
intro 16796
mp 879 4517 16752
intro 16798
dne 16799
mp 354 16797 16800
intro 16801
mp 880 4517 4517
intro 16803
intro 16804
mp 882 4517 16805
intro 16806
dne 16807
mp 880 16802 16808
intro 16809
mp 882 4517 15494
intro 16811
dne 16812
mp 341 16810 16813
intro 16814
mp 883 16815 4517
mp 602 4517 16816
intro 16817
gen 16818
mp 885 4517 16819
intro 16820
dne 16821
mp 903 4517 16822
intro 16823
gen 16824
mp 888 4517 16825
intro 16826
dne 16827
intro 16828
gen 16829
gen 16830
gen 16831
gen 16832
gen 16833
gen 16834
mp 896 16789 16835
intro 16836
* 293 1
+ 16838 5
= 16839 210
imp 16840 86
all 16841
imp 16842 86
imp 16843 86
imp 310 16844
imp 16845 86
+ 16838 17
= 16847 210
imp 16848 86
all 16849
imp 16850 86
imp 16851 86
imp 297 16852
imp 16853 86
* 208 210
s 16855
= 342 16856
imp 16857 86
all 16858
imp 16859 86
* 16856 1
+ 16861 109
= 16862 538
imp 16863 86
all 16864
imp 16865 86
imp 16866 86
imp 16860 16867
imp 16868 86
= 7 16856
imp 16870 86
all 16871
imp 16872 86
+ 16861 5
= 16874 538
imp 16875 86
all 16876
imp 16877 86
imp 16878 86
imp 16873 16879
imp 16880 86
= 17 1
imp 16881 16882
imp 16869 16883
* 211 538
s 16885
= 157 16886
imp 16887 86
all 16888
imp 16889 86
* 16886 1
+ 16891 17
= 16892 396
imp 16893 86
all 16894
imp 16895 86
imp 16896 86
imp 16890 16897
imp 16898 86
= 7 16886
imp 16900 86
all 16901
imp 16902 86
+ 16891 5
= 16904 396
imp 16905 86
all 16906
imp 16907 86
imp 16908 86
imp 16903 16909
imp 16910 86
imp 16911 101
imp 16899 16912
all 16913
= 237 381
imp 16915 86
all 16916
imp 16917 86
imp 16918 86
imp 235 16919
imp 16920 86
= 249 381
imp 16922 86
all 16923
imp 16924 86
imp 16925 86
imp 248 16926
imp 16927 86
imp 16928 101
imp 16921 16929
all 16930
all 16931
spec 261 124 4517
spec 16932 263 16933
spec 16914 5 16934
spec 16884 1 16935
* 1 16856
+ 16937 5
= 538 16938
imp 16939 86
all 16940
imp 16941 86
imp 16942 86
imp 16873 16943
imp 16944 86
imp 16945 16881
* 156 538
s 16947
= 7 16948
imp 16949 86
all 16950
imp 16951 86
* 1 16948
+ 16953 5
= 396 16954
imp 16955 86
all 16956
imp 16957 86
imp 16958 86
imp 16952 16959
imp 16960 86
* 16948 1
+ 16962 5
= 16963 396
imp 16964 86
all 16965
imp 16966 86
imp 16967 86
imp 16952 16968
imp 16969 86
imp 16961 16970
all 16971
= 381 270
imp 16973 86
all 16974
imp 16975 86
imp 16976 86
imp 268 16977
imp 16978 86
= 279 381
imp 16980 86
all 16981
imp 16982 86
imp 16983 86
imp 268 16984
imp 16985 86
imp 16979 16986
all 16987
all 16988
spec 290 124 4517
spec 16989 109 16990
spec 16972 17 16991
spec 16946 5 16992
mp 306 16993 4517
mp 16854 16936 16994
spec 16946 1 16992
mp 318 16996 4517
mp 16846 16995 16997
intro 16998
intro 16999
gen 17000
gen 17001
gen 17002
gen 17003
gen 17004
mp 325 16837 17005
intro 17006
mp 268 4517 4517
intro 17008
intro 17009
mp 276 4517 17010
intro 17011
dne 17012
mp 268 4517 17013
mp 274 4517 4517
intro 17015
intro 17016
mp 276 4517 17017
intro 17018
dne 17019
spec 16849 1 4517
* 293 5
+ 17022 17
= 17023 1
subst 11006 124 270 4517 11008
= 17023 42
= 16838 298
spec 63 264 4517
spec 17027 1 17028
refl 279
law 17030
subst 17026 278 269 17029 17031
subst 17024 270 124 17025 17032
mp 280 17021 17033
intro 17034
mp 16851 4517 17035
intro 17036
gen 17037
mp 273 17020 17038
intro 17039
dne 17040
mp 283 17014 17041
intro 17042
intro 17043
gen 17044
gen 17045
gen 17046
gen 17047
mp 291 17007 17048
intro 17049
imp 221 86
all 17051
= 109 17
+ 216 17
= 217 17054
= 10386 10915
= 124 109
imp 17056 17057
= 10998 13
= 210 5
imp 17059 17060
all 17061
spec 46 109 4517
spec 17062 17 17063
spec 17058 216 17064
* 211 17
+ 17066 124
= 17067 1
= 538 1
* 211 1
+ 17070 109
+ 17066 109
= 17071 17072
= 8 109
imp 17074 86
all 17075
imp 17076 86
imp 17077 16882
imp 118 17078
spec 199 5 4517
spec 17079 1 17080
= 342 211
imp 17082 86
all 17083
imp 17084 86
= 209 539
imp 17086 86
all 17087
imp 17088 86
* 211 5
+ 17090 109
= 17091 538
+ 17070 124
= 17093 538
imp 17094 184
imp 17092 17095
imp 17089 17096
= 465 1024
imp 17098 86
all 17099
imp 17100 86
+ 540 124
= 17102 396
* 539 1
+ 17104 210
= 17105 396
imp 17106 184
imp 17103 17107
imp 17101 17108
all 17109
= 7890 764
imp 17111 86
all 17112
imp 17113 86
+ 1025 210
= 17115 381
* 1024 1
+ 17117 17
= 17118 381
imp 17119 184
imp 17116 17120
imp 17114 17121
all 17122
all 17123
= 209 360
imp 17125 86
all 17126
imp 17127 86
+ 2270 109
= 17129 359
* 764 1
+ 17131 17
= 17132 359
imp 17133 184
imp 17130 17134
imp 17128 17135
all 17136
all 17137
all 17138
= 217 376
= 220 376
imp 17141 184
imp 17140 17142
imp 215 17143
all 17144
all 17145
all 17146
all 17147
spec 229 210 4517
spec 17148 124 17149
spec 17139 17 17150
spec 17124 109 17151
spec 17110 1 17152
spec 17097 5 17153
mp 17085 17154 4517
mp 221 17155 4517
mp 218 17156 4517
mp 105 17081 17157
= 465 539
imp 17159 86
all 17160
imp 17161 86
= 17067 538
= 17071 538
imp 17164 17077
imp 17163 17165
imp 17162 17166
= 7890 1024
imp 17168 86
all 17169
imp 17170 86
+ 540 210
= 17172 396
+ 17104 124
= 17174 396
imp 17175 184
imp 17173 17176
imp 17171 17177
all 17178
= 9406 764
imp 17180 86
all 17181
imp 17182 86
+ 1025 538
= 17184 381
imp 17185 17120
imp 17183 17186
all 17187
all 17188
spec 17139 109 17150
spec 17189 17 17190
spec 17179 5 17191
spec 17167 1 17192
mp 215 17193 4517
mp 218 17194 4517
mp 221 17195 4517
mp 184 17158 17196
subst 4530 5 1 17197 4894
subst 4898 1 5 17198 5020
refl 17054
law 17200
subst 17073 5 1 17199 17201
= 1 17091
refl 220
law 17204
subst 17203 220 210 4517 17205
subst 17069 220 17054 17202 17206
subst 17068 210 17054 17207 4517
mp 17055 17065 17208
mp 17053 4517 17209
intro 17210
gen 17211
mp 17052 4517 17212
intro 17213
dne 17214
mp 37 4517 17215
intro 17216
gen 17217
mp 240 4517 17218
intro 17219
dne 17220
intro 17221
mp 253 4517 4517
intro 17223
intro 17224
mp 255 4517 17225
intro 17226
dne 17227
mp 253 17222 17228
intro 17229
mp 248 4517 4517
intro 17231
intro 17232
mp 255 4517 17233
intro 17234
dne 17235
mp 248 17230 17236
intro 17237
mp 256 17238 4517
intro 17239
mp 241 4517 4517
intro 17241
intro 17242
mp 243 4517 17243
intro 17244
dne 17245
mp 241 17240 17246
intro 17247
mp 235 4517 4517
intro 17249
intro 17250
mp 243 4517 17251
intro 17252
dne 17253
mp 235 17248 17254
intro 17255
mp 244 17256 4517
intro 17257
intro 17258
gen 17259
gen 17260
gen 17261
gen 17262
mp 262 17050 17263
intro 17264
s 17067
+ 17266 1
= 17267 17067
imp 17268 86
all 17269
imp 17270 86
spec 169 217 4517
+ 17091 1
= 17273 17067
imp 17274 86
all 17275
imp 17276 86
= 17267 17091
imp 17278 86
all 17279
imp 17280 86
+ 14669 210
s 17282
+ 17283 1
* 539 17
+ 17285 124
= 17284 17286
imp 17287 86
all 17288
imp 17289 86
+ 17286 1
= 17291 5
imp 17292 86
all 17293
imp 17294 86
= 17284 5
imp 17296 86
all 17297
imp 17298 86
imp 17295 17299
imp 17290 17300
* 1024 124
+ 17302 538
s 17303
+ 17304 1
= 17305 17
imp 17306 86
all 17307
imp 17308 86
= 17305 5
imp 17310 86
all 17311
imp 17312 86
imp 105 17313
imp 17309 17314
all 17315
s 217
spec 122 17317 4517
spec 17316 220 17318
spec 17301 217 17319
+ 17066 211
+ 17321 1
= 17322 17091
imp 17323 86
all 17324
imp 17325 86
= 17267 17321
imp 17327 86
all 17328
imp 17329 86
+ 14669 539
= 17284 17331
imp 17332 86
all 17333
imp 17334 86
+ 17331 1
= 17336 5
imp 17337 86
all 17338
imp 17339 86
imp 17340 17299
imp 17335 17341
+ 216 208
spec 17316 17343 17318
spec 17342 220 17344
+ 17066 208
+ 17346 1
= 17347 17321
imp 17348 86
all 17349
imp 17350 86
= 17267 17346
imp 17352 86
all 17353
imp 17354 86
+ 14669 211
= 17284 17356
imp 17357 86
all 17358
imp 17359 86
+ 17356 1
= 17361 5
imp 17362 86
all 17363
imp 17364 86
imp 17365 17299
imp 17360 17366
+ 216 231
spec 17316 17368 17318
spec 17367 17343 17369
= 17317 17368
= 17266 1
imp 17372 17299
spec 107 17317 4517
spec 17373 17368 17374
= 1 17346
addS 216 109
law 17377
refl 17368
law 17379
subst 17376 17368 17317 17378 17380
mp 17371 17375 17381
mp 17355 17370 17382
+ 17066 1
= 17384 17066
imp 17385 86
all 17386
imp 17387 86
+ 14669 1
= 17389 14669
imp 17390 86
all 17391
imp 17392 86
+ 14669 5
= 17361 17394
imp 17395 86
all 17396
imp 17397 86
imp 14261 17398
imp 17393 17399
+ 17302 1
= 17401 17302
imp 17402 86
all 17403
imp 17404 86
+ 17302 17
+ 17406 1
+ 17302 5
= 17407 17408
imp 17409 86
all 17410
imp 17411 86
imp 105 17412
imp 17405 17413
all 17414
* 764 210
+ 17416 1
= 17417 109
imp 17418 86
all 17419
imp 17420 86
+ 17416 17
+ 17422 1
= 17423 132
imp 17424 86
all 17425
imp 17426 86
imp 105 17427
imp 17421 17428
all 17429
all 17430
spec 141 216 4517
spec 17431 216 17432
spec 17415 231 17433
spec 17400 208 17434
spec 89 216 4517
mp 17388 17435 17436
mp 215 17437 4517
mp 17351 17383 17438
mp 17330 17345 17439
+ 17090 1
= 17441 17091
imp 17442 86
all 17443
imp 17444 86
= 17322 17090
imp 17446 86
all 17447
imp 17448 86
= 17336 17285
imp 17450 86
all 17451
imp 17452 86
+ 17285 1
= 17454 5
imp 17455 86
all 17456
imp 17457 86
imp 17458 17340
imp 17453 17459
+ 17302 1024
+ 17461 1
= 17462 17
imp 17463 86
all 17464
imp 17465 86
= 17462 5
imp 17467 86
all 17468
imp 17469 86
imp 105 17470
imp 17466 17471
all 17472
spec 122 17343 4517
spec 17473 219 17474
spec 17460 220 17475
* 211 156
+ 17477 1
= 17478 17090
imp 17479 86
all 17480
imp 17481 86
= 17322 17477
imp 17483 86
all 17484
imp 17485 86
* 539 231
= 17336 17487
imp 17488 86
all 17489
imp 17490 86
+ 17487 1
= 17492 5
imp 17493 86
all 17494
imp 17495 86
imp 17496 17340
imp 17491 17497
* 208 6
spec 17473 17499 17474
spec 17498 219 17500
= 17343 17499
= 17321 1
imp 17503 17340
spec 107 17343 4517
spec 17504 17499 17505
= 1 17477
mulS 208 5
law 17508
refl 17499
law 17510
subst 17507 17499 17343 17509 17511
mp 17502 17506 17512
mp 17486 17501 17513
= 465 211
imp 17515 86
all 17516
imp 17517 86
= 7890 539
imp 17519 86
all 17520
imp 17521 86
= 17492 540
imp 17523 86
all 17524
imp 17525 86
imp 15285 17526
imp 17522 17527
= 9406 1024
imp 17529 86
all 17530
imp 17531 86
* 1024 17
+ 17533 1
= 17534 1025
imp 17535 86
all 17536
imp 17537 86
imp 105 17538
imp 17532 17539
all 17540
= 2155 109
imp 17542 86
all 17543
imp 17544 86
* 764 17
+ 17546 1
= 17547 145
imp 17548 86
all 17549
imp 17550 86
imp 105 17551
imp 17545 17552
all 17553
all 17554
spec 154 208 4517
spec 17555 208 17556
spec 17541 6 17557
spec 17528 1 17558
spec 89 208 4517
mp 17518 17559 17560
mp 192 17561 4517
mp 17482 17514 17562
mp 17449 17476 17563
= 220 220
spec 17443 17 4517
mp 17565 17566 17205
intro 17567
mp 17445 17564 17568
mp 17326 17440 17569
mp 17281 17320 17570
= 220 217
= 17091 1
imp 17573 17295
spec 107 220 4517
spec 17574 217 17575
= 1 17067
refl 217
law 17578
subst 17577 217 210 4517 17579
subst 17573 210 217 17580 4517
mp 17572 17576 17581
mp 17277 17571 17582
mp 17271 17272 17583
intro 17584
imp 184 86
spec 206 1 4517
spec 205 5 17587
mp 17586 17588 4517
mp 192 17585 17589
intro 17590
dne 17591
intro 17592
intro 17593
intro 17594
gen 17595
gen 17596
gen 17597
gen 17598
gen 17599
gen 17600
mp 230 17265 17601
intro 17602
imp 4898 86
spec 195 1 4517
spec 194 5 17605
imp 118 86
imp 17607 17077
spec 186 5 4517
spec 17608 1 17609
mp 180 17610 4517
mp 184 17606 17611
imp 16882 118
spec 107 5 4517
spec 17613 1 17614
subst 4898 1 5 4517 5020
mp 101 17615 17616
mp 105 4517 17617
intro 17618
mp 17604 17612 17619
intro 17620
gen 17621
gen 17622
mp 207 17603 17623
intro 17624
= 157 17
imp 17626 86
all 17627
imp 17628 86
spec 169 5 4517
= 209 17
imp 17631 86
all 17632
imp 17633 86
= 209 5
imp 17635 86
all 17636
imp 17637 86
imp 105 17638
imp 17634 17639
all 17640
spec 122 6 4517
spec 17641 1 17642
spec 15287 5 17643
imp 16882 86
imp 17645 15285
imp 118 17646
spec 195 5 4517
spec 17647 1 17648
mp 105 17649 4517
mp 188 17650 4517
mp 192 17644 17651
mp 184 17652 4517
mp 17629 17630 17653
intro 17654
dne 17655
intro 17656
intro 17657
gen 17658
gen 17659
mp 200 17625 17660
intro 17661
spec 178 1 4517
mp 172 17663 4517
= 209 109
imp 17665 86
all 17666
imp 17667 86
spec 17666 1 4517
+ 208 5
= 17670 1
= 1 130
refl 132
law 17673
subst 17672 132 17 4517 17674
subst 3903 17 132 17675 4526
= 17670 125
subst 4530 5 173 4517 4894
+ 51 10915
+ 109 173
+ 124 6
= 1 17681
= 17681 1
+ 109 326
+ 124 5074
= 17685 1
+ 51 110
+ 51 10428
= 17688 326
spec 10387 1 10388
refl 17687
law 17691
subst 17689 110 10915 17690 17692
+ 124 326
+ 51 125
= 17694 17695
spec 10399 51 10400
spec 17696 1 17697
subst 17686 17687 17679 17693 17698
= 17681 125
= 6 1
+ 1 51
spec 15 1 4517
spec 14 51 17703
+ 5 51
= 1 17705
= 17705 1
+ 1 0
s 17708
+ 5 0
s 17710
= 17711 173
add0 1
law 17713
refl 17709
law 17715
subst 17712 17708 1 17714 17716
addS 1 0
law 17718
subst 17707 17709 173 17717 17719
refl 17702
law 17721
subst 17706 17702 173 17720 17722
subst 17701 17702 326 17704 17723
refl 17680
law 17725
subst 17700 173 326 17724 17726
subst 17683 17684 17679 17699 17727
subst 17682 17680 17679 17728 17726
+ 51 109
+ 17730 1
+ 51 124
+ 17732 5
= 17733 1
+ 17732 1
= 17735 17695
+ 5074 1
+ 51 8
= 17737 17738
all 17739
spec 23 51 4517
spec 17740 109 17741
spec 17736 1 17742
subst 17734 17687 17679 17693 17743
= 17670 13
= 208 1
+ 109 51
spec 10387 51 10388
+ 124 51
= 1 17749
= 17749 1
+ 109 0
s 17752
+ 124 0
s 17754
= 17755 173
add0 109
law 17757
refl 17753
law 17759
subst 17756 17752 109 17758 17760
addS 109 0
law 17762
subst 17751 17753 231 17761 17763
refl 17747
law 17765
subst 17750 17747 231 17764 17766
subst 17746 17747 17730 17748 17767
refl 342
law 17769
subst 17745 231 17730 17768 17770
subst 17671 17731 17679 17744 17771
subst 17671 17679 17680 17729 17772
subst 17677 173 5 17678 17773
subst 17671 132 17 17676 17774
mp 15278 17669 17775
intro 17776
mp 17668 4517 17777
intro 17778
gen 17779
mp 176 17664 17780
intro 17781
dne 17782
mp 15281 4517 17783
intro 17784
= 109 110
subst 4898 1 0 4517 5020
= 1 17752
+ 17 0
add0 17
law 17790
refl 17789
law 17792
subst 17788 17789 17 17791 17793
subst 17786 0 1 17787 17794
subst 16685 25 5 4517 17795
mp 37 4517 17796
intro 17797
dne 17798
mp 15281 4517 17799
intro 17800
mp 172 17785 17801
intro 17802
dne 17803
mp 15281 4517 17804
intro 17805
gen 17806
mp 104 4517 17807
intro 17808
dne 17809
intro 17810
intro 17811
gen 17812
gen 17813
mp 196 17662 17814
intro 17815
imp 192 86
= 8 156
imp 17818 86
all 17819
imp 17820 86
imp 17817 17821
all 17822
imp 186 17823
all 17824
imp 94 86
= 8 0
imp 17827 86
all 17828
imp 17829 86
imp 17826 17830
all 17831
ind 186
spec 94 1 4517
mp 94 4517 17834
intro 17835
dne 17836
intro 17837
gen 17838
mp 17832 17833 17839
= 25 231
imp 17841 86
all 17842
imp 17843 86
= 8 208
imp 17845 86
all 17846
imp 17847 86
spec 163 1 4517
spec 162 17 17849
= 125 5
imp 17851 86
all 17852
imp 17853 86
imp 17854 86
= 8 124
imp 17856 86
all 17857
imp 17858 86
imp 17855 17859
spec 17860 1 4517
= 209 6
imp 17862 86
all 17863
imp 17864 86
imp 17854 17865
spec 163 17 4517
spec 17866 1 17867
mp 118 17868 4517
subst 17638 173 5 17678 17869
mp 15281 4517 17870
intro 17871
mp 17607 17861 17872
mp 17077 17850 17873
subst 17848 173 5 17678 17874
mp 17844 4517 17875
intro 17876
gen 17877
mp 176 17664 17878
intro 17879
dne 17880
mp 17821 4517 17881
intro 17882
= 8 231
imp 17884 86
all 17885
imp 17886 86
spec 94 6 4517
subst 17887 0 1 17787 17888
mp 17821 4517 17889
intro 17890
mp 172 17883 17891
intro 17892
dne 17893
intro 17894
gen 17895
intro 17896
gen 17897
mp 17825 17840 17898
mp 187 17816 17899
intro 17900
= 173 0
imp 17902 86
= 6 173
imp 17904 86
all 17905
imp 17906 86
imp 17903 17907
imp 178 17908
all 17909
= 0 0
imp 17911 86
= 0 173
imp 17913 86
all 17914
imp 17915 86
imp 17912 17916
ind 178
refl 0
law 17919
mp 17911 4517 17920
intro 17921
dne 17922
intro 17923
mp 17917 17918 17924
= 173 173
spec 17905 1 4517
refl 173
law 17928
mp 17926 17927 17929
intro 17930
intro 17931
intro 17932
gen 17933
mp 17910 17925 17934
mp 179 17901 17935
intro 17936
nz 1
law 17938
+ 5 173
= 17940 17710
+ 1 6
= 17942 17708
= 6 0
imp 17943 17944
+ 1 156
= 17946 13
= 156 5
imp 17947 17948
all 17949
spec 46 173 4517
spec 17950 0 17951
spec 17945 5 17952
+ 17 6
= 17954 1
+ 156 5
= 17956 1
= 1 17789
add0 5
law 17959
refl 17710
law 17961
subst 17958 17710 5 17960 17962
subst 17957 5 17710 17963 4517
+ 51 13
= 1 17956
+ 51 17
+ 17967 5
= 17968 1
+ 51 18
= 17970 326
refl 17738
law 17972
subst 17971 8 13 10690 17973
+ 17967 1
+ 51 25
= 17975 17976
spec 17740 5 17741
spec 17977 1 17978
subst 17969 17738 17965 17974 17979
= 17956 13
= 156 1
spec 10688 51 10689
+ 17 51
= 1 17984
= 17984 1
s 17789
= 17987 173
refl 17711
law 17989
subst 17988 17710 5 17960 17990
addS 5 0
law 17992
subst 17986 17711 6 17991 17993
refl 17705
law 17995
subst 17985 17705 6 17994 17996
subst 17982 17705 5074 17983 17997
refl 7
law 17999
subst 17981 6 5074 17998 18000
subst 17957 17737 17965 17980 18001
subst 17966 7 17965 18002 18000
+ 5 326
+ 17 5074
= 18005 1
+ 17 326
= 18007 17976
+ 109 8
+ 5 110
= 18009 18010
all 18011
spec 34 5 4517
spec 18012 51 18013
spec 18008 1 18014
subst 18006 17738 17965 17974 18015
= 17954 25
refl 17940
law 18018
subst 18017 173 326 17724 18019
subst 17955 18004 17965 18016 18020
subst 17955 17965 7 18003 18021
subst 17955 7 17710 17964 18022
mp 17941 17953 18023
mp 17902 17939 18024
mp 86 4517 18025
intro 18026
gen 18027
mp 167 4517 18028
intro 18029
dne 18030
intro 18031
gen 18032
mp 170 17937 18033
intro 18034
= 342 156
imp 18036 86
all 18037
imp 18038 86
spec 18037 1 4517
+ 231 5
= 18041 173
= 1 132
refl 25
law 18044
subst 18043 25 5 4517 18045
subst 4530 5 25 18046 4894
= 18041 1
+ 51 42
s 25
s 132
= 1 18051
= 18051 1
+ 42 51
+ 5 109
+ 18055 51
= 18056 1
+ 1 17967
= 18004 17738
spec 34 1 4517
spec 33 51 18060
spec 18059 17 18061
+ 1 17984
+ 5 17747
= 18064 8
spec 10916 51 10917
refl 18063
law 18067
subst 18065 17984 17967 18066 18068
+ 18055 1
= 18070 18010
spec 23 1 4517
spec 22 17 18072
spec 18071 51 18073
subst 18057 18063 18058 18069 18074
subst 18057 18058 18049 18062 18075
s 42
= 1 18056
+ 42 0
s 18079
+ 18055 0
s 18081
= 18082 173
add0 42
law 18084
refl 18080
law 18086
subst 18083 18079 42 18085 18087
addS 42 0
law 18089
subst 18057 18080 18077 18088 18090
refl 18054
law 18092
subst 18078 18054 18077 18091 18093
= 18051 173
spec 10916 1 10917
refl 18050
law 18097
subst 18095 25 42 18096 18098
subst 18053 18077 18054 18094 18099
subst 18053 18054 18049 18076 18100
subst 18052 18050 18049 18101 18098
+ 17730 5
= 18103 1
+ 51 132
= 18105 326
refl 17976
law 18107
subst 18106 25 42 18096 18108
= 17731 17687
spec 17740 17 17741
spec 18110 1 18111
subst 18104 17976 18049 18109 18112
= 18041 13
= 231 1
= 1 17747
= 17747 1
= 17753 173
refl 17987
law 18119
subst 18118 17789 17 17791 18120
addS 17 0
law 18122
subst 18117 17987 156 18121 18123
refl 17984
law 18125
subst 18116 17984 156 18124 18126
subst 18115 17984 17967 18066 18127
refl 157
law 18129
subst 18114 156 17967 18128 18130
subst 18048 17975 18049 18113 18131
subst 18048 18049 18050 18102 18132
subst 18042 25 5 18047 18133
mp 158 18040 18134
intro 18135
mp 18039 4517 18136
intro 18137
gen 18138
mp 104 4517 18139
intro 18140
dne 18141
intro 18142
gen 18143
gen 18144
mp 164 18035 18145
intro 18146
+ 5047 1
= 18148 143
imp 18149 86
all 18150
imp 18151 86
+ 5050 1
= 18153 5047
imp 18154 86
all 18155
imp 18156 86
* 5 109
* 124 1
+ 18158 18159
+ 5047 18160
= 18161 143
spec 18155 18160 4517
* 17 124
+ 18164 61
+ 5050 18165
* 1 109
= 18166 18167
+ 210 5
+ 538 17
= 1 18170
refl 18169
law 18172
subst 18171 18169 124 4517 18173
subst 11006 124 18169 18174 11008
* 18170 5
+ 18164 18176
+ 5050 18177
* 18170 1
= 18178 18179
= 1 10428
refl 110
law 18182
subst 18181 110 17 4517 18183
subst 3903 17 110 18184 4526
= 18178 1
* 1 210
+ 18158 5033
+ 18187 18188
+ 61 18189
* 18169 110
* 18170 10428
= 1 18192
= 18192 1
+ 5 210
* 18195 10915
+ 17 538
+ 5 124
* 18197 18198
= 18199 1
+ 61 18158
+ 18187 5033
+ 18201 18202
* 5 17
+ 18204 18164
* 5 538
* 124 538
+ 18206 18207
+ 18205 18208
= 18209 1
+ 18158 18202
+ 61 18211
+ 18164 18208
+ 18204 18213
+ 18204 1
= 18214 18215
+ 18206 1
+ 18164 18217
+ 18164 1
+ 18206 18219
= 18218 18220
+ 5033 8
+ 5033 1
+ 5 18223
= 18222 18224
all 18225
spec 34 18158 4517
spec 18226 18187 18227
spec 18221 5033 18228
refl 18212
law 18230
subst 18216 18211 18189 18229 18231
+ 18205 1
+ 18204 18219
= 18233 18234
* 17 109
+ 18236 5
+ 18237 1
+ 18236 8
= 18238 18239
all 18240
spec 23 61 4517
spec 18241 18158 18242
spec 18235 18202 18243
subst 18210 18212 18190 18232 18244
* 5 10915
* 210 10915
+ 18246 18247
* 17 18198
* 538 18198
+ 18249 18250
= 18251 1
+ 18201 18247
+ 18205 18250
= 18254 18233
= 18250 1
* 210 1
+ 18257 5047
* 538 5
+ 18259 5050
= 18260 1
+ 18187 5047
+ 18206 5050
= 18263 18217
refl 18262
law 18265
subst 18264 5047 5033 5060 18266
= 18260 5064
spec 5058 1 5059
refl 18258
law 18270
subst 18268 18257 18187 18269 18271
subst 18261 18262 18202 18267 18272
* 538 8
+ 18259 5056
= 18274 18275
* 396 8
* 396 5
* 396 1
+ 18278 18279
= 18277 18280
all 18281
spec 71 210 4517
spec 18282 1 18283
spec 18276 109 18284
subst 18256 18258 18202 18273 18285
refl 18253
law 18287
subst 18255 18247 18202 18286 18288
+ 1 18250
= 18251 18290
= 18249 1
+ 56 18158
+ 66 18164
+ 1 18164
= 18294 18295
= 67 10982
spec 63 5 4517
spec 18297 1 18298
refl 18293
law 18300
subst 18296 56 61 18299 18301
* 109 8
* 109 1
+ 145 18304
= 18303 18305
all 18306
spec 71 5 4517
spec 18307 1 18308
spec 69 109 18309
subst 18292 18293 18201 18302 18310
refl 18248
law 18312
subst 18291 18246 18201 18311 18313
subst 18252 18253 18203 18289 18314
* 18197 1
+ 67 5056
= 18316 18317
* 132 1
+ 18304 56
= 18319 18320
all 18321
spec 77 5 4517
spec 18322 210 18323
spec 18318 10915 18324
subst 18200 18248 18203 18315 18325
subst 18200 18203 18190 18245 18326
* 18195 110
* 18197 10428
= 18329 18316
refl 18328
law 18331
subst 18330 110 10915 17690 18332
* 1 10428
= 18192 18334
spec 5088 5 5089
refl 18191
law 18337
subst 18335 18169 18195 18336 18338
subst 18194 18328 18196 18333 18339
subst 18194 18196 18190 18327 18340
subst 18193 18191 18190 18341 18338
+ 18187 18158
+ 61 18343
+ 5033 18344
+ 18206 18164
+ 18204 18346
+ 18207 18347
= 18348 1
+ 5033 18343
+ 61 18350
+ 18207 18346
+ 18204 18352
= 18353 18215
= 18352 1
+ 5033 18158
+ 18187 18356
+ 18207 18164
+ 18206 18358
= 18359 18217
+ 18207 1
+ 1 18207
= 18361 18362
spec 15 5033 4517
spec 18363 18158 18364
refl 18357
law 18366
subst 18360 18356 18188 18365 18367
+ 18207 18217
+ 18206 18361
= 18369 18370
* 210 396
+ 18372 8
+ 18372 1
+ 5 18374
= 18373 18375
all 18376
spec 34 5033 4517
spec 18377 18187 18378
spec 18371 18158 18379
subst 18355 18357 18189 18368 18380
refl 18351
law 18382
subst 18354 18350 18189 18381 18383
+ 18207 18215
+ 18204 18361
= 18385 18386
spec 18377 61 18378
spec 18387 18343 18388
subst 18349 18351 18190 18384 18389
* 18169 1
+ 18158 18391
+ 5033 18392
+ 18207 18177
= 18394 18361
= 18177 1
+ 61 18187
+ 18158 18397
+ 18204 18206
+ 18164 18399
= 18400 1
+ 18158 18187
+ 61 18402
+ 18164 18206
+ 18204 18404
= 18405 18215
= 18219 18295
spec 15 18158 4517
spec 18407 18187 18408
refl 18403
law 18410
subst 18406 18402 18343 18409 18411
+ 18164 18215
= 18413 18234
spec 18226 61 18227
spec 18414 18187 18415
subst 18401 18403 18344 18412 18416
= 18177 18219
= 18176 1
* 18195 1
* 18197 5
= 18421 1
+ 56 18257
+ 66 18259
= 18424 1
+ 61 18257
+ 18204 18259
= 18427 18215
refl 18426
law 18429
subst 18428 18257 18187 18269 18430
+ 1 18259
= 18424 18432
refl 18423
law 18434
subst 18433 56 61 18299 18435
subst 18425 18426 18397 18431 18436
spec 18318 1 18324
subst 18422 18423 18397 18437 18438
= 18176 61
refl 18391
law 18441
subst 18440 18169 18195 18336 18442
subst 18419 18420 18397 18439 18443
refl 18392
law 18445
subst 18418 18391 18397 18444 18446
subst 18396 18398 18344 18417 18447
refl 18393
law 18449
subst 18395 18392 18344 18448 18450
+ 1 18177
= 18178 18452
+ 5047 18392
refl 18454
law 18455
subst 18453 5047 5033 5060 18456
subst 18186 18393 18345 18451 18457
subst 18186 18345 18190 18390 18458
subst 18186 18190 18191 18342 18459
subst 18180 110 17 18185 18460
subst 18168 18169 124 18175 18461
mp 18162 18163 18462
intro 18463
mp 18157 4517 18464
intro 18465
gen 18466
mp 113 4517 18467
intro 18468
dne 18469
mp 18152 4517 18470
intro 18471
gen 18472
mp 128 4517 18473
intro 18474
dne 18475
intro 18476
intro 18477
gen 18478
gen 18479
gen 18480
gen 18481
mp 155 18147 18482
intro 18483
+ 210 109
+ 18485 1
= 18486 130
imp 18487 86
all 18488
imp 18489 86
+ 538 124
+ 18491 1
= 18492 18485
imp 18493 86
all 18494
imp 18495 86
+ 18485 8
= 18497 130
spec 18494 8 4517
+ 18491 18
= 18500 10915
+ 18170 1
= 18500 18502
= 18500 1
+ 109 210
+ 5 18505
+ 1 18506
+ 18169 110
+ 18170 10428
= 1 18509
= 18509 1
+ 18195 10915
+ 18197 18198
= 18513 1
+ 1 18505
+ 5 18515
spec 18012 1 18013
spec 32 18505 18517
+ 210 10915
+ 5 18519
+ 538 18198
+ 17 18521
= 18522 25
= 18521 1
+ 1 18485
+ 5 18491
= 18526 8
spec 5088 109 5089
refl 18525
law 18529
subst 18527 18485 18505 18528 18530
+ 538 8
+ 5 2161
= 18532 18533
+ 396 8
+ 5 13468
= 18535 18536
all 18537
spec 34 210 4517
spec 18538 1 18539
spec 18534 109 18540
subst 18524 18525 18515 18531 18541
refl 18520
law 18543
subst 18523 18519 18515 18542 18544
+ 18197 1
+ 17 2161
= 18546 18547
+ 132 1
= 18549 18009
all 18550
spec 23 5 4517
spec 18551 210 18552
spec 18548 10915 18553
subst 18514 18520 18516 18545 18554
subst 18514 18516 18507 18518 18555
+ 18195 110
+ 18197 10428
= 18558 18546
refl 18557
law 18560
subst 18559 110 10915 17690 18561
+ 1 10428
= 18509 18563
refl 18508
law 18565
subst 18564 18169 18195 18336 18566
subst 18511 18557 18512 18562 18567
subst 18511 18512 18507 18556 18568
subst 18510 18508 18507 18569 18566
+ 18505 13
+ 124 538
+ 18572 10444
= 18573 1
+ 1 18195
+ 109 18575
+ 5 18197
+ 124 18577
= 18578 1
+ 109 18195
+ 1 18580
+ 124 18197
+ 5 18582
= 18583 8
+ 124 25
+ 17 125
= 18585 18586
spec 10399 5 10400
spec 18587 210 18588
refl 18581
law 18590
subst 18584 18580 18506 18589 18591
spec 10399 1 10400
spec 10331 18195 18593
subst 18579 18581 18507 18592 18594
+ 210 13
+ 109 18596
+ 538 10444
+ 124 18598
= 18599 125
= 18598 1
+ 1 18169
+ 5 18170
= 18603 8
refl 18602
law 18605
subst 18604 18169 18195 18336 18606
spec 18534 5 18540
subst 18601 18602 18575 18607 18608
refl 18597
law 18610
subst 18600 18596 18575 18609 18611
+ 18572 1
+ 124 2161
= 18613 18614
+ 18169 1
= 18616 10396
all 18617
spec 23 109 4517
spec 18618 210 18619
spec 18615 13 18620
subst 18574 18597 18576 18612 18621
subst 18574 18576 18507 18595 18622
+ 18505 8
+ 18572 18
= 18625 18613
refl 18624
law 18627
subst 18626 8 13 10690 18628
+ 1 18
= 18500 18630
refl 18497
law 18632
subst 18631 18485 18505 18528 18633
subst 18504 18624 18571 18629 18634
subst 18504 18571 18507 18623 18635
subst 18504 18507 18508 18570 18636
subst 18503 110 17 18185 18637
subst 18501 18169 124 18175 18638
mp 18498 18499 18639
intro 18640
mp 18496 4517 18641
intro 18642
gen 18643
mp 113 4517 18644
intro 18645
dne 18646
mp 18490 4517 18647
intro 18648
gen 18649
mp 128 4517 18650
intro 18651
dne 18652
intro 18653
intro 18654
gen 18655
gen 18656
gen 18657
gen 18658
mp 142 18484 18659
intro 18660
= 125 17
imp 18662 86
all 18663
imp 18664 86
= 905 109
imp 18666 86
all 18667
imp 18668 86
= 10329 17
spec 18667 8 4517
+ 210 18
= 18672 1
= 18672 13
= 1 124
+ 210 17
= 1 18676
refl 10428
law 18678
subst 18677 10428 109 4517 18679
refl 109
law 18681
subst 18675 109 10428 18680 18682
+ 1 18198
+ 18676 5
= 1 18685
= 18685 1
+ 18198 1
+ 17 210
+ 18689 5
= 18690 1
+ 5 10386
spec 32 124 18517
+ 17 18169
= 18694 25
= 905 10998
spec 15 124 4517
spec 18696 1 18697
refl 10330
law 18699
subst 18695 125 10386 18698 18700
+ 18689 1
+ 17 905
= 18702 18703
spec 18551 124 18552
spec 18704 1 18705
subst 18691 10330 18692 18701 18706
subst 18691 18692 18684 18693 18707
= 18685 13
spec 18696 5 18697
refl 10429
law 18711
subst 18709 10428 18198 18710 18712
subst 18687 18688 18684 18708 18713
subst 18686 10429 18684 18714 18712
+ 124 13
+ 210 10444
= 18717 1
+ 5 18676
= 18719 8
refl 18563
law 18721
subst 18720 10428 18198 18710 18722
all 18534
spec 34 124 4517
spec 18724 1 18725
spec 10398 5 18726
subst 18718 18563 18684 18723 18727
= 18672 905
refl 10329
law 18730
subst 18729 8 13 10690 18731
subst 18673 18716 18684 18728 18732
subst 18673 18684 10429 18715 18733
subst 18674 10428 109 18683 18734
subst 18673 110 17 18185 18735
mp 18670 18671 18736
intro 18737
mp 18669 4517 18738
intro 18739
gen 18740
mp 113 4517 18741
intro 18742
dne 18743
mp 18665 4517 18744
intro 18745
gen 18746
mp 113 4517 18747
intro 18748
dne 18749
intro 18750
intro 18751
gen 18752
gen 18753
gen 18754
mp 123 18661 18755
intro 18756
= 17710 1
spec 103 0 4517
= 17789 1
subst 18760 5 1 4517 17960
mp 18758 18759 18761
intro 18762
intro 18763
gen 18764
gen 18765
mp 108 18757 18766
intro 18767
= 17702 173
spec 97 51 4517
= 1 6
subst 18771 173 326 17724 17929
subst 17707 326 173 18772 17704
mp 18769 18770 18773
intro 18774
gen 18775
mp 100 18768 18776
intro 18777
spec 92 1 4517
spec 3 1 4517
mp 3 18779 18780
intro 18781
gen 18782
mp 95 18778 18783
intro 18784
= 17708 1
spec 87 0 4517
mp 18786 18787 17714
intro 18788
gen 18789
mp 90 18785 18790
intro 18791
* 66 173
* 5 173
* 17 18794
= 18793 18795
imp 81 18796
all 18797
* 56 0
* 5 5038
= 18799 18800
ind 81
* 66 0
= 18803 1
= 0 1
* 5 0
* 17 0
= 18807 67
= 1 18806
mul0 1
law 18810
refl 5038
law 18812
subst 18809 5038 0 18811 18813
refl 18806
law 18815
subst 18808 0 5038 18814 18816
= 1 18807
mul0 5
law 18819
subst 18818 18806 0 18820 18816
subst 18805 18806 18800 18817 18821
mul0 56
law 18823
subst 18804 0 18800 18822 18824
mp 18801 18802 18825
* 781 6
= 18827 1
+ 79 66
+ 782 781
= 18830 1
+ 80 66
* 109 66
+ 18833 781
= 18834 1
+ 56 5
* 17 18836
+ 66 17
* 109 18838
= 18839 18304
* 17 6
= 1 18841
mulS 5 1
law 18843
refl 18794
law 18845
subst 18842 18794 18836 18844 18846
refl 18837
law 18848
subst 18840 18836 18794 18847 18849
= 1 18839
+ 66 1
* 109 18852
+ 18833 18304
= 18853 18854
* 124 8
* 124 5
+ 18857 18159
= 18856 18858
all 18859
spec 71 17 4517
spec 18860 56 18861
spec 18855 5 18862
subst 18851 18837 18832 18863 18849
subst 18835 18837 18795 18850 18864
+ 1 781
= 18830 18866
refl 18829
law 18868
subst 18867 79 80 4517 18869
subst 18831 18832 18795 18865 18870
mulS 66 1
law 18872
subst 18828 18829 18795 18871 18873
intro 18874
gen 18875
mp 18798 18826 18876
gen 18877
gen 18878
mp 84 18792 18879
intro 18880
* 10243 5
= 18882 1
* 5 10243
= 18884 1
+ 10982 61
+ 18158 18204
= 18887 1
+ 67 61
+ 145 18204
+ 145 1
= 18890 18891
spec 63 1 4517
spec 62 5 18893
refl 18889
law 18895
subst 18892 61 56 18894 18896
+ 1 18204
= 18887 18898
spec 62 17 18893
refl 18886
law 18901
subst 18899 10982 67 18900 18902
subst 18888 18889 74 18897 18903
* 5 110
+ 18158 56
= 18905 18906
spec 71 1 4517
spec 70 17 18908
spec 18907 5 18909
subst 18885 18886 74 18904 18910
* 10243 1
* 1 10243
= 18912 18913
spec 63 18 4517
spec 18914 1 18915
subst 18883 10694 74 18911 18916
gen 18917
gen 18918
gen 18919
mp 78 18881 18920
intro 18921
* 17 17940
* 17 173
+ 66 18924
= 18923 18925
imp 69 18926
all 18927
* 5 17708
+ 56 18806
= 18929 18930
ind 69
* 17 17710
= 18933 1
= 66 1
+ 56 0
+ 66 0
= 18937 18852
refl 18936
law 18939
subst 18938 0 18806 18821 18940
= 1 18937
add0 56
law 18943
subst 18942 18936 56 18944 18940
subst 18935 18936 18930 18941 18945
= 18933 67
refl 18929
law 18948
subst 18947 17708 1 17714 18949
subst 18934 56 18930 18946 18950
mp 18931 18932 18951
* 109 17954
= 18953 1
* 17 9
* 109 821
= 18956 1
+ 65 17
* 109 18
+ 18959 109
= 18960 1
+ 68 17
+ 781 145
+ 18963 109
= 18964 1
+ 67 17
+ 66 18966
+ 145 109
+ 781 18968
+ 781 1
= 18969 18970
* 109 6
= 1 18972
mulS 17 1
law 18974
refl 18924
law 18976
subst 18973 18924 18966 18975 18977
refl 18967
law 18979
subst 18971 18966 18924 18978 18980
+ 18963 1
+ 781 18891
= 18982 18983
* 124 109
+ 18985 5
+ 18986 1
+ 18985 8
= 18987 18988
all 18989
spec 23 66 4517
spec 18990 67 18991
spec 18984 17 18992
subst 18965 18967 18925 18981 18993
= 18960 10915
refl 18958
law 18996
subst 18995 65 68 4517 18997
subst 18961 18962 18925 18994 18998
mulS 17 8
law 19000
subst 18957 18958 18925 18999 19001
= 18953 18304
addS 5 1
law 19004
refl 18923
law 19006
subst 19003 17940 9 19005 19007
subst 18954 18955 18925 19002 19008
intro 19009
gen 19010
mp 18928 18952 19011
gen 19012
gen 19013
mp 72 18922 19014
intro 19015
* 173 5
= 18794 19017
imp 62 19018
all 19019
= 5038 48
ind 62
= 18806 1
* 0 5
= 1 19024
spec 49 1 4517
refl 48
law 19027
subst 19025 48 0 19026 19028
subst 19023 0 48 19029 18811
mp 19021 19022 19030
= 18841 1
= 18838 1
+ 61 5
* 6 17
= 1 19035
spec 59 1 4517
spec 58 5 19037
refl 19017
law 19039
subst 19036 19017 19034 19038 19040
= 18838 42
refl 18836
law 19043
subst 19042 56 61 4517 19044
subst 19033 19034 19017 19041 19045
subst 19032 18836 19017 19046 18844
intro 19047
gen 19048
mp 19020 19031 19049
gen 19050
mp 64 19016 19051
intro 19052
* 6 173
+ 18794 173
= 19054 19055
imp 58 19056
all 19057
* 173 0
+ 5038 0
= 19059 19060
ind 58
* 6 0
= 19063 1
+ 18806 0
= 1 19065
add0 5038
law 19067
refl 19060
law 19069
subst 19066 19060 5038 19068 19070
subst 18805 5038 19060 19071 18814
mul0 173
law 19073
subst 19064 0 19060 19072 19074
mp 19061 19062 19075
* 156 6
= 19077 1
+ 55 6
+ 442 156
= 19080 1
+ 57 6
+ 66 5
+ 19083 156
= 19084 1
+ 57 5
s 19086
+ 19083 17
s 19088
= 19089 1
+ 18836 1
s 19091
+ 18838 5
s 19093
= 19094 1
+ 18836 173
+ 18838 6
= 19097 17942
refl 19096
law 19099
subst 19098 18836 18794 18847 19100
= 1 19097
addS 18836 1
law 19103
subst 19102 19096 19092 19104 19100
subst 19095 19096 19055 19101 19105
= 19089 173
+ 19083 1
+ 18852 5
= 19108 19109
+ 781 5
+ 19111 1
+ 18970 5
= 19112 19113
all 19114
spec 29 56 4517
spec 19115 1 19116
spec 19110 5 19117
refl 19087
law 19119
subst 19107 19086 19091 19118 19120
subst 19090 19092 19055 19106 19121
addS 57 5
law 19123
subst 19085 19087 19055 19122 19124
= 19080 17946
refl 19079
law 19127
subst 19126 55 57 4517 19128
subst 19081 19082 19055 19125 19129
mulS 6 1
law 19131
subst 19078 19079 19055 19130 19132
intro 19133
gen 19134
mp 19058 19076 19135
gen 19136
mp 60 19053 19137
intro 19138
* 51 173
= 19140 173
imp 53 19141
all 19142
* 51 0
= 19144 0
ind 53
mul0 51
law 19147
mp 19145 19146 19148
* 51 6
= 19150 1
+ 52 51
+ 327 51
= 19153 1
+ 52 0
s 19155
+ 327 0
s 19157
= 19158 1
s 52
= 328 173
refl 19160
law 19162
subst 19161 52 1 4517 19163
= 19158 173
add0 52
law 19166
refl 19156
law 19168
subst 19165 19155 52 19167 19169
subst 19159 19160 173 19164 19170
addS 52 0
law 19172
subst 19154 19156 173 19171 19173
mulS 51 1
law 19175
subst 19151 19152 173 19174 19176
intro 19177
gen 19178
mp 19143 19149 19179
mp 54 19139 19180
intro 19181
* 0 173
= 19183 0
imp 49 19184
all 19185
* 0 0
= 19187 0
ind 49
mul0 0
law 19190
mp 19188 19189 19191
* 0 6
= 19193 1
+ 48 0
+ 19024 0
= 19196 1
add0 48
law 19198
subst 19197 48 0 4517 19199
mulS 0 1
law 19201
subst 19194 19195 0 19200 19202
intro 19203
gen 19204
mp 19186 19192 19205
mp 50 19182 19206
intro 19207
= 110 25
imp 19209 17053
= 125 8
= 124 5
imp 19211 19212
all 19213
spec 40 17 4517
spec 19214 5 19215
spec 19210 1 19216
= 132 1
= 18055 1
spec 14 5 17703
subst 19219 13 8 19220 4517
subst 19218 42 8 19221 18096
mp 36 19217 19222
intro 19223
gen 19224
gen 19225
gen 19226
mp 47 19208 19227
intro 19228
+ 17 173
= 19230 17940
imp 19231 37
imp 38 19232
all 19233
= 17710 17708
imp 19235 101
ind 38
subst 18760 17708 1 17714 4517
subst 16882 17710 1 19238 17963
intro 19239
mp 19236 19237 19240
= 18050 9
inj 25 8
law 19243
+ 109 6
= 19245 1
subst 19246 17940 9 19005 4517
= 1 19245
addS 17 1
law 19249
refl 19230
law 19251
subst 19248 19230 18050 19250 19252
subst 18053 19230 9 19247 19253
mp 19242 19244 19254
mp 36 4517 19255
intro 19256
intro 19257
gen 19258
mp 19234 19241 19259
gen 19260
gen 19261
mp 41 19229 19262
intro 19263
+ 109 18
= 19265 1
+ 10243 5
= 19267 1
+ 10444 1
+ 10271 1
+ 17 110
= 19270 19271
spec 18551 17 18552
spec 19272 1 19273
= 19267 13
spec 10916 5 10917
refl 19
law 19277
subst 19275 18 10444 19276 19278
subst 19268 19269 31 19274 19279
= 1 19267
+ 10243 1
+ 109 25
= 19282 19283
spec 10431 5 10432
spec 19284 1 19285
subst 19281 19 20 19286 19278
subst 19266 19 31 19280 19287
gen 19288
gen 19289
gen 19290
mp 35 19264 19291
intro 19292
+ 17 13
+ 132 17
= 1 19295
spec 10431 1 10432
spec 18550 5 19297
refl 26
law 19299
subst 19296 26 19294 19298 19300
= 19265 110
refl 20
law 19303
subst 19302 8 13 10690 19304
subst 19266 19294 26 19301 19305
subst 19268 20 26 19306 19286
gen 19307
gen 19308
gen 19309
mp 30 19293 19310
intro 19311
+ 18 173
+ 17 17940
= 19313 19314
imp 21 19315
all 19316
+ 8 0
+ 5 17708
= 19318 19319
ind 21
+ 18 0
= 19322 1
= 18 25
= 1 17710
refl 17708
law 19326
subst 19325 17708 1 17714 19327
refl 8
law 19329
subst 19324 1 17708 19328 19330
add0 8
law 19332
subst 19323 8 19319 19331 19333
mp 19320 19321 19334
+ 10243 6
= 19336 1
s 19
s 19267
= 19339 1
s 20
s 19265
= 19342 1
+ 17 9
+ 109 821
= 19345 110
= 1 17954
subst 19347 17940 9 19005 18019
refl 19344
law 19349
subst 19346 9 17940 19348 19350
= 1 19345
addS 17 8
law 19353
subst 19352 19344 19341 19354 19350
subst 19343 19344 19314 19351 19355
= 19339 173
refl 19338
law 19358
subst 19357 19 20 4517 19359
subst 19340 19341 19314 19356 19360
addS 18 1
law 19362
subst 19337 19338 19314 19361 19363
intro 19364
gen 19365
mp 19317 19335 19366
gen 19367
gen 19368
mp 24 19312 19369
intro 19370
+ 173 5
= 17940 19372
imp 14 19373
all 19374
= 17708 2
ind 14
+ 0 5
= 1 19378
refl 2
law 19380
subst 19379 2 1 18780 19381
subst 18758 1 2 19382 17714
mp 19376 19377 19383
= 821 1
s 13
+ 6 17
= 1 19387
spec 11 1 4517
spec 10 5 19389
refl 19372
law 19391
subst 19388 19372 19386 19390 19392
= 821 173
refl 9
law 19395
subst 19394 8 13 4517 19396
subst 19385 19386 19372 19393 19397
subst 17955 9 19372 19398 19005
intro 19399
gen 19400
mp 19375 19384 19401
gen 19402
mp 16 19371 19403
intro 19404
+ 6 173
s 17940
= 19406 19407
imp 10 19408
all 19409
+ 173 0
= 19411 17709
ind 10
+ 6 0
= 19414 1
subst 17904 1 17708 19328 17929
add0 173
law 19417
subst 19415 173 17709 19416 19418
mp 19412 19413 19419
+ 156 6
= 19421 1
s 7
s 17956
= 19424 1
s 9
s 821
= 19427 173
refl 19426
law 19429
subst 19428 9 17940 19348 19430
= 19424 173
refl 19423
law 19433
subst 19432 7 9 4517 19434
subst 19425 19426 19407 19431 19435
addS 6 1
law 19437
subst 19422 19423 19407 19436 19438
intro 19439
gen 19440
mp 19410 19420 19441
gen 19442
mp 12 19405 19443
intro 19444
+ 0 173
= 19446 173
imp 3 19447
all 19448
= 5028 0
ind 3
mp 19450 19451 5030
+ 0 6
= 19453 1
s 2
s 19378
= 19456 173
refl 19455
law 19458
subst 19457 2 1 4517 19459
addS 0 1
law 19461
subst 19454 19455 173 19460 19462
intro 19463
gen 19464
mp 19449 19452 19465
mp 4 19445 19466"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n8) + n12) = n7) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, ((((((((∀ n22 : Nat, (((n14 + n22) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n22 : Nat, ((((Nat.succ n4) + n22) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ n4)) + n22) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = (Nat.succ n4)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = (Nat.succ n4)) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n4)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n18) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = n8) → False)) → False) → (n19 = 0)) → ((((∀ n22 : Nat, (((n8 + n22) = n17) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n8 + n22) = n17) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n8) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n8) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n8) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n19) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n8) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ (n25 * n5)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n8) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n8) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n14) * n1))) → False)) → False) → (((∀ n22 : Nat, ((n0 = ((n22 * (Nat.succ ((Nat.succ n14) * n1))) + n21)) → False)) → False) → False)) → False) → ((n16 = (((n18 * n19) * n20) * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n17 : Nat, ((((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4)) → False)) → False) → False) → (n16 = 0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ n4)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4)) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, ((((((((∀ n22 : Nat, (((n14 + n22) = (Nat.succ n4)) → False)) → False) → ((n14 + n17) = (Nat.succ n4))) → ((((∀ n22 : Nat, ((((Nat.succ n4) + n22) = n14) → False)) → False) → (n17 = 0)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ n4)) + n22) = n14) → False)) → False) → (n18 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = (Nat.succ n4)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = (Nat.succ n4)) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = (Nat.succ n4)) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n18) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = n8) → False)) → False) → (n19 = 0)) → ((((∀ n22 : Nat, (((n8 + n22) = n17) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n8 + n22) = n17) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n17) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n8) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n8) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n8) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n19) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n8) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ (n25 * n5)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n8) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n8) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n14) * n3))) → False)) → False) → (((∀ n22 : Nat, ((n2 = ((n22 * (Nat.succ ((Nat.succ n14) * n3))) + n21)) → False)) → False) → False)) → False) → ((n16 = (((n18 * n19) * n20) * n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n17 : Nat, ((((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4)) → False)) → False) → False) → (n16 = 0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((((∀ n14 : Nat, ((((Nat.succ n4) + n14) = n8) → False)) → False) → (n12 = 0)) → ((((∀ n14 : Nat, (((n8 + n14) = n4) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n8 + n14) = n4) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n4) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n4) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n8) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n12) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n8) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ (n17 * n5)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n8) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n9 = (n10 + (((Nat.succ n4) * n6) * n11))))))))))) → (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n8)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((((((∀ n26 : Nat, (((n18 + n26) = (Nat.succ n4)) → False)) → False) → ((n18 + n21) = (Nat.succ n4))) → ((((∀ n26 : Nat, ((((Nat.succ n4) + n26) = n18) → False)) → False) → (n21 = 0)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ n4)) + n26) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n26 : Nat, (((n18 + n26) = (Nat.succ n4)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n18 + n26) = (Nat.succ n4)) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = (Nat.succ n4)) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n18) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n18) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n18) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n22) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = n13) → False)) → False) → (n23 = 0)) → ((((∀ n26 : Nat, (((n13 + n26) = n21) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n13 + n26) = n21) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n21) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n21) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n13) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n13) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n13) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n23) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n13) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ (n29 * n5)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n18) * n1))) → False)) → False) → (((∀ n26 : Nat, ((n0 = ((n26 * (Nat.succ ((Nat.succ n18) * n1))) + n25)) → False)) → False) → False)) → False) → ((n20 = (((n22 * n23) * n24) * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n21 : Nat, ((((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4)) → False)) → False) → False) → (n20 = 0)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n9)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n17))) + n15)) → False)) → False) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ n4)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4)) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, ((((((((∀ n26 : Nat, (((n18 + n26) = (Nat.succ n4)) → False)) → False) → ((n18 + n21) = (Nat.succ n4))) → ((((∀ n26 : Nat, ((((Nat.succ n4) + n26) = n18) → False)) → False) → (n21 = 0)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ n4)) + n26) = n18) → False)) → False) → (n22 = 0)) → ((((∀ n26 : Nat, (((n18 + n26) = (Nat.succ n4)) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n18 + n26) = (Nat.succ n4)) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = (Nat.succ n4)) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n18) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n18) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n18) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n22) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = n13) → False)) → False) → (n23 = 0)) → ((((∀ n26 : Nat, (((n13 + n26) = n21) → False)) → False) → ((∀ n26 : Nat, (((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((((n13 + n26) = n21) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n21) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n21) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n27)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n13) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n13) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n13) * n31))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n30 : Nat, (((∀ n31 : Nat, (((((((∀ n32 : Nat, ((((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n32 : Nat, (∀ n33 : Nat, (((∀ n34 : Nat, ((((Nat.succ n32) + n34) = n26) → False)) → False) → (((((∀ n34 : Nat, ((((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)) → False)) → False) → False)) → False) → ((((∀ n34 : Nat, ((((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) → False)) → False) → (((∀ n34 : Nat, ((n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))) → False)) → False) → False)) → False))))) → (((((∀ n32 : Nat, ((((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31))) → False)) → False) → (((∀ n32 : Nat, ((n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n28 * n29) * n23) = n27) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n13) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ (n29 * n5)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n18) * n3))) → False)) → False) → (((∀ n26 : Nat, ((n2 = ((n26 * (Nat.succ ((Nat.succ n18) * n3))) + n25)) → False)) → False) → False)) → False) → ((n20 = (((n22 * n23) * n24) * n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n21 : Nat, ((((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4)) → False)) → False) → False) → (n20 = 0)) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n21 : Nat, ((n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n13) + n14) = n7) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n4) + n18) = n13) → False)) → False) → (n16 = 0)) → ((((∀ n18 : Nat, (((n13 + n18) = n4) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n13 + n18) = n4) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n4) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n4) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n13) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n13) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n16) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n13) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ (n21 * n5)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n13) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n13) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n15 = (n16 * n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n16 : Nat, ((n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n8 = (n9 + (((Nat.succ n4) * n6) * n10)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n8) + n12) = n7)) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n9)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, ((n14 + n22) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n22 : Nat, (((Nat.succ n4) + n22) = n14)) → (n17 = 0))) ∧ ((((∃ n22 : Nat, (((Nat.succ (Nat.succ n4)) + n22) = n14)) → (n18 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = (Nat.succ n4))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = (Nat.succ n4)) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n4))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n18) = n23))))))))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n17) + n22) = n8)) → (n19 = 0)) ∧ ((∃ n22 : Nat, ((n8 + n22) = n17)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n8 + n22) = n17) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n8)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n8) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n8) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n19) = n23))))))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n8)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ (n25 * n5)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n5))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n8) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n8) * n23))) + n20)))))))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n14) * n1)))) ∧ (∃ n22 : Nat, (n0 = ((n22 * (Nat.succ ((Nat.succ n14) * n1))) + n21)))) ∧ (n16 = (((n18 * n19) * n20) * n21))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4))) → False) → (n16 = 0))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ n4))) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((((∃ n17 : Nat, (((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4))) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, ((((∃ n22 : Nat, ((n14 + n22) = (Nat.succ n4))) → ((n14 + n17) = (Nat.succ n4))) ∧ ((∃ n22 : Nat, (((Nat.succ n4) + n22) = n14)) → (n17 = 0))) ∧ ((((∃ n22 : Nat, (((Nat.succ (Nat.succ n4)) + n22) = n14)) → (n18 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = (Nat.succ n4))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = (Nat.succ n4)) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = (Nat.succ n4))) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n18) = n23))))))))))) ∧ ((((∃ n22 : Nat, (((Nat.succ n17) + n22) = n8)) → (n19 = 0)) ∧ ((∃ n22 : Nat, ((n8 + n22) = n17)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n8 + n22) = n17) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n17)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n17) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n17) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n8)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n8) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n8) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n19) = n23))))))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n8)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ (n25 * n5)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + (n25 * n5))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n8) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n8) * n23))) + n20)))))))) ∧ (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n14) * n3)))) ∧ (∃ n22 : Nat, (n2 = ((n22 * (Nat.succ ((Nat.succ n14) * n3))) + n21)))) ∧ (n16 = (((n18 * n19) * n20) * n21))))))))))))) ∧ (((∃ n17 : Nat, (((Nat.succ (n14 + n8)) + n17) = (Nat.succ n4))) → False) → (n16 = 0))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, ((((∃ n14 : Nat, (((Nat.succ n4) + n14) = n8)) → (n12 = 0)) ∧ ((∃ n14 : Nat, ((n8 + n14) = n4)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n8 + n14) = n4) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n4)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n4) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n4) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n8)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n8) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n8) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n12) = n15))))))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n8)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ (n17 * n5)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + (n17 * n5))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n8) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n8) * n15))) + n13)))))))) ∧ (n11 = (n12 * n13)))))) → (n9 = (n10 + (((Nat.succ n4) * n6) * n11))))))))))) → (∀ n8 : Nat, (∀ n9 : Nat, (∀ n10 : Nat, ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n8)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n7)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((((∃ n26 : Nat, ((n18 + n26) = (Nat.succ n4))) → ((n18 + n21) = (Nat.succ n4))) ∧ ((∃ n26 : Nat, (((Nat.succ n4) + n26) = n18)) → (n21 = 0))) ∧ ((((∃ n26 : Nat, (((Nat.succ (Nat.succ n4)) + n26) = n18)) → (n22 = 0)) ∧ ((∃ n26 : Nat, ((n18 + n26) = (Nat.succ n4))) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n18 + n26) = (Nat.succ n4)) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = (Nat.succ n4))) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n18)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n18) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n18) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n22) = n27))))))))))) ∧ ((((∃ n26 : Nat, (((Nat.succ n21) + n26) = n13)) → (n23 = 0)) ∧ ((∃ n26 : Nat, ((n13 + n26) = n21)) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n13 + n26) = n21) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n21)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n21) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n13)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n13) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n13) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n23) = n27))))))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n13)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ (n29 * n5)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * n5))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)))))))) ∧ (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n18) * n1)))) ∧ (∃ n26 : Nat, (n0 = ((n26 * (Nat.succ ((Nat.succ n18) * n1))) + n25)))) ∧ (n20 = (((n22 * n23) * n24) * n25))))))))))))) ∧ (((∃ n21 : Nat, (((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4))) → False) → (n20 = 0))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n9)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n7)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ 0) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + 0)))) ∧ (((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n17))) + n15)))) ∧ (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ n4))) → (∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ n19) + n21) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) ∧ ((((∃ n21 : Nat, (((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4))) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, ((((∃ n26 : Nat, ((n18 + n26) = (Nat.succ n4))) → ((n18 + n21) = (Nat.succ n4))) ∧ ((∃ n26 : Nat, (((Nat.succ n4) + n26) = n18)) → (n21 = 0))) ∧ ((((∃ n26 : Nat, (((Nat.succ (Nat.succ n4)) + n26) = n18)) → (n22 = 0)) ∧ ((∃ n26 : Nat, ((n18 + n26) = (Nat.succ n4))) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n18 + n26) = (Nat.succ n4)) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = (Nat.succ n4))) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n18)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n18) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n18) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n22) = n27))))))))))) ∧ ((((∃ n26 : Nat, (((Nat.succ n21) + n26) = n13)) → (n23 = 0)) ∧ ((∃ n26 : Nat, ((n13 + n26) = n21)) → (∃ n26 : Nat, (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (((n13 + n26) = n21) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n21)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n27) + n32) = (Nat.succ ((Nat.succ n21) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n21) * n31))) + n27)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n13)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n28) + n32) = (Nat.succ ((Nat.succ n13) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n13) * n31))) + n28)))))))) ∧ ((∃ n30 : Nat, (∃ n31 : Nat, (((∃ n32 : Nat, (((Nat.succ (Nat.succ 0)) + n32) = (Nat.succ ((Nat.succ 0) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ 0) * n31))) + (Nat.succ 0))))) ∧ ((∀ n32 : Nat, (∀ n33 : Nat, ((∃ n34 : Nat, (((Nat.succ n32) + n34) = n26)) → (((∃ n34 : Nat, (((Nat.succ n33) + n34) = (Nat.succ ((Nat.succ n32) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ n32) * n31))) + n33)))) → ((∃ n34 : Nat, (((Nat.succ ((Nat.succ n32) * n33)) + n34) = (Nat.succ ((Nat.succ (Nat.succ n32)) * n31)))) ∧ (∃ n34 : Nat, (n30 = ((n34 * (Nat.succ ((Nat.succ (Nat.succ n32)) * n31))) + ((Nat.succ n32) * n33))))))))) ∧ ((∃ n32 : Nat, (((Nat.succ n29) + n32) = (Nat.succ ((Nat.succ n26) * n31)))) ∧ (∃ n32 : Nat, (n30 = ((n32 * (Nat.succ ((Nat.succ n26) * n31))) + n29)))))))) ∧ (((n28 * n29) * n23) = n27))))))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n13)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ (n29 * n5)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + (n29 * n5))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n13) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n13) * n27))) + n24)))))))) ∧ (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n18) * n3)))) ∧ (∃ n26 : Nat, (n2 = ((n26 * (Nat.succ ((Nat.succ n18) * n3))) + n25)))) ∧ (n20 = (((n22 * n23) * n24) * n25))))))))))))) ∧ (((∃ n21 : Nat, (((Nat.succ (n18 + n13)) + n21) = (Nat.succ n4))) → False) → (n20 = 0))) ∧ ((∃ n21 : Nat, (((Nat.succ (n19 + n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n21 : Nat, (n16 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + (n19 + n20))))))))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) → ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ 0) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + 0)))) ∧ (((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))) ∧ (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n13) + n14) = n7)) → (∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n4) + n18) = n13)) → (n16 = 0)) ∧ ((∃ n18 : Nat, ((n13 + n18) = n4)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n13 + n18) = n4) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n4)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n4) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n4) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n13)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n13) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n13) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n16) = n19))))))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n13)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ (n21 * n5)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + (n21 * n5))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n13) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n13) * n19))) + n17)))))))) ∧ (n15 = (n16 * n17)))))) ∧ ((∃ n16 : Nat, (((Nat.succ (n14 + n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n16 : Nat, (n11 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + (n14 + n15))))))))))))))) → (n8 = (n9 + (((Nat.succ n4) * n6) * n10)))))))))))))))))) :=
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
