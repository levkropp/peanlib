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
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 201
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 249 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 210 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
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
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
all 1292
* 160 30
s 1294
= 3 1295
imp 1296 6
all 1297
imp 1298 6
* 2 1295
+ 1300 0
= 10 1301
imp 1302 6
all 1303
imp 1304 6
imp 1305 6
imp 1299 1306
imp 1307 6
= 755 4
imp 1309 6
all 1310
imp 1311 6
+ 13 0
= 1313 326
imp 1312 1314
+ 4 2
= 1316 20
imp 1317 6
all 1318
imp 1319 6
imp 1320 727
imp 1321 6
imp 1315 1322
imp 1323 6
* 665 566
s 1325
= 3 1326
imp 1327 6
all 1328
imp 1329 6
* 2 1326
+ 1331 0
= 377 1332
imp 1333 6
all 1334
imp 1335 6
imp 1336 6
imp 1330 1337
imp 1338 6
+ 250 2
= 1340 20
imp 1341 6
all 1342
imp 1343 6
imp 1344 289
= 760 194
= 116 224
imp 1347 6
all 1348
imp 1349 6
+ 229 40
= 10 1351
imp 1352 6
all 1353
imp 1354 6
imp 1355 6
imp 1350 1356
imp 1357 6
imp 1358 6
imp 218 1359
imp 1360 6
imp 1361 6
imp 70 1362
imp 1363 6
imp 1364 6
all 1365
imp 1366 6
imp 1367 6
all 1368
imp 1369 6
imp 1370 828
imp 1371 6
imp 1372 6
imp 1346 1373
imp 1374 6
imp 1375 6
all 1376
imp 1377 6
imp 1378 6
all 1379
imp 1380 6
imp 1381 6
all 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 1312 1387
imp 1388 6
imp 1345 1389
imp 1390 6
* 30 194
s 1392
+ 1393 2
= 1394 97
imp 1395 6
all 1396
imp 1397 6
+ 102 1392
= 33 1399
imp 1400 6
all 1401
imp 1402 6
imp 1403 6
imp 1398 1404
imp 1405 6
imp 91 1406
imp 409 1407
all 1408
all 1409
imp 1410 428
imp 1411 6
imp 1412 6
imp 70 1413
imp 1414 6
imp 1415 6
all 1416
imp 1417 6
imp 1418 6
all 1419
imp 1420 6
= 33 866
imp 1422 6
imp 1421 1423
imp 1424 6
imp 1425 6
imp 1391 1426
imp 1427 6
imp 1428 6
imp 1339 1429
imp 1430 6
imp 1431 6
imp 1324 1432
imp 1433 6
imp 1434 6
all 1435
imp 1436 6
imp 1437 6
all 1438
imp 1439 6
imp 1440 6
all 1441
imp 1442 6
imp 1443 6
all 1444
imp 1445 6
imp 1446 528
imp 1447 6
imp 1448 6
imp 193 1449
imp 1450 6
imp 1451 6
all 1452
imp 1453 6
imp 1454 6
all 1455
imp 1456 6
imp 736 1457
all 1458
imp 1459 6
imp 1308 1460
imp 1461 6
imp 1462 6
imp 159 1463
imp 1464 6
imp 1465 6
all 1466
imp 1467 6
imp 1468 6
all 1469
imp 1470 6
imp 1471 6
all 1472
imp 1473 6
all 1474
all 1475
all 1476
all 1477
all 1478
* 30 665
s 1480
+ 1481 2
= 1482 97
imp 1483 6
all 1484
imp 1485 6
+ 102 1480
= 33 1487
imp 1488 6
all 1489
imp 1490 6
imp 1491 6
imp 1486 1492
imp 1493 6
imp 91 1494
imp 649 1495
all 1496
all 1497
* 72 30
s 1499
= 3 1500
imp 1501 6
all 1502
imp 1503 6
* 2 1500
+ 1505 0
= 10 1506
imp 1507 6
all 1508
imp 1509 6
imp 1510 6
imp 1504 1511
imp 1512 6
imp 1513 6
imp 1498 1514
imp 1515 6
imp 1516 6
imp 70 1517
imp 1518 6
imp 1519 6
all 1520
imp 1521 6
imp 1522 6
all 1523
imp 1524 6
imp 1525 528
imp 1526 6
imp 1527 6
imp 193 1528
imp 1529 6
imp 1530 6
all 1531
imp 1532 6
imp 1533 6
all 1534
imp 1535 6
imp 736 1536
all 1537
imp 1538 6
imp 1308 1539
imp 1540 6
imp 1541 6
imp 159 1542
imp 1543 6
imp 1544 6
all 1545
imp 1546 6
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
all 1551
imp 1552 6
all 1553
all 1554
s 72
* 1556 30
s 1557
= 666 1558
imp 1559 6
all 1560
imp 1561 6
* 2 1558
+ 1563 20
= 10 1564
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
imp 1562 1569
imp 1570 6
= 32 259
imp 1572 6
all 1573
imp 1574 6
= 755 312
imp 1576 6
all 1577
imp 1578 6
= 1313 1061
imp 1579 1580
+ 312 2
= 1582 20
imp 1583 6
all 1584
imp 1585 6
imp 1586 727
imp 1587 6
imp 1581 1588
imp 1589 6
* 665 328
s 1591
= 3 1592
imp 1593 6
all 1594
imp 1595 6
* 2 1592
+ 1597 0
= 211 1598
imp 1599 6
all 1600
imp 1601 6
imp 1602 6
imp 1596 1603
imp 1604 6
= 314 20
imp 1606 6
all 1607
imp 1608 6
imp 1609 289
= 760 329
imp 369 828
imp 1612 6
imp 1613 6
imp 1611 1614
imp 1615 6
imp 1616 6
all 1617
imp 1618 6
imp 1619 6
all 1620
imp 1621 6
imp 1622 6
all 1623
imp 1624 6
imp 1625 6
all 1626
imp 1627 6
imp 1579 1628
imp 1629 6
imp 1610 1630
imp 1631 6
* 30 221
s 1633
+ 1634 2
= 1635 97
imp 1636 6
all 1637
imp 1638 6
+ 102 1633
= 33 1640
imp 1641 6
all 1642
imp 1643 6
imp 1644 6
imp 1639 1645
imp 1646 6
imp 91 1647
imp 409 1648
all 1649
all 1650
imp 1651 428
imp 1652 6
imp 1653 6
imp 70 1654
imp 1655 6
imp 1656 6
all 1657
imp 1658 6
imp 1659 6
all 1660
imp 1661 6
imp 1662 1423
imp 1663 6
imp 1664 6
imp 1632 1665
imp 1666 6
imp 1667 6
imp 1605 1668
imp 1669 6
imp 1670 6
imp 1590 1671
imp 1672 6
imp 1673 6
all 1674
imp 1675 6
imp 1676 6
all 1677
imp 1678 6
imp 1679 6
all 1680
imp 1681 6
imp 1682 6
all 1683
imp 1684 6
imp 1685 528
imp 1686 6
imp 1687 6
imp 193 1688
imp 1689 6
imp 1690 6
all 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
imp 1575 1696
all 1697
imp 1698 6
imp 1571 1699
imp 1700 6
imp 1701 6
imp 159 1702
imp 1703 6
imp 1704 6
all 1705
imp 1706 6
imp 1707 6
all 1708
imp 1709 6
= 220 1558
imp 1711 6
all 1712
imp 1713 6
+ 1563 13
= 10 1715
imp 1716 6
all 1717
imp 1718 6
imp 1719 6
imp 1714 1720
imp 1721 6
* 665 1031
s 1723
= 3 1724
imp 1725 6
all 1726
imp 1727 6
* 2 1724
+ 1729 0
= 221 1730
imp 1731 6
all 1732
imp 1733 6
imp 1734 6
imp 1728 1735
imp 1736 6
imp 1737 1668
imp 1738 6
imp 1739 6
imp 1590 1740
imp 1741 6
imp 1742 6
all 1743
imp 1744 6
imp 1745 6
all 1746
imp 1747 6
imp 1748 6
all 1749
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
imp 1754 528
imp 1755 6
imp 1756 6
imp 193 1757
imp 1758 6
imp 1759 6
all 1760
imp 1761 6
imp 1762 6
all 1763
imp 1764 6
imp 1575 1765
all 1766
imp 1767 6
imp 1722 1768
imp 1769 6
imp 1770 6
imp 159 1771
imp 1772 6
imp 1773 6
all 1774
imp 1775 6
imp 1776 6
all 1777
imp 1778 6
= 116 1558
imp 1780 6
all 1781
imp 1782 6
+ 1563 40
= 10 1784
imp 1785 6
all 1786
imp 1787 6
imp 1788 6
imp 1783 1789
imp 1790 6
* 30 222
s 1792
+ 1793 2
= 1794 97
imp 1795 6
all 1796
imp 1797 6
+ 102 1792
= 33 1799
imp 1800 6
all 1801
imp 1802 6
imp 1803 6
imp 1798 1804
imp 1805 6
imp 91 1806
imp 409 1807
all 1808
all 1809
imp 1810 428
imp 1811 6
imp 1812 6
imp 70 1813
imp 1814 6
imp 1815 6
all 1816
imp 1817 6
imp 1818 6
all 1819
imp 1820 6
imp 1821 1423
imp 1822 6
imp 1823 6
imp 1632 1824
imp 1825 6
imp 1826 6
imp 1605 1827
imp 1828 6
imp 1829 6
imp 1590 1830
imp 1831 6
imp 1832 6
all 1833
imp 1834 6
imp 1835 6
all 1836
imp 1837 6
imp 1838 6
all 1839
imp 1840 6
imp 1841 6
all 1842
imp 1843 6
imp 1844 528
imp 1845 6
imp 1846 6
imp 193 1847
imp 1848 6
imp 1849 6
all 1850
imp 1851 6
imp 1852 6
all 1853
imp 1854 6
imp 1575 1855
all 1856
imp 1857 6
imp 1791 1858
imp 1859 6
imp 1860 6
imp 159 1861
imp 1862 6
imp 1863 6
all 1864
imp 1865 6
imp 1866 6
all 1867
imp 1868 6
= 161 1558
imp 1870 6
all 1871
imp 1872 6
+ 1563 33
= 10 1874
imp 1875 6
all 1876
imp 1877 6
imp 1878 6
imp 1873 1879
imp 1880 6
imp 1737 1827
imp 1882 6
imp 1883 6
imp 1590 1884
imp 1885 6
imp 1886 6
all 1887
imp 1888 6
imp 1889 6
all 1890
imp 1891 6
imp 1892 6
all 1893
imp 1894 6
imp 1895 6
all 1896
imp 1897 6
imp 1898 528
imp 1899 6
imp 1900 6
imp 193 1901
imp 1902 6
imp 1903 6
all 1904
imp 1905 6
imp 1906 6
all 1907
imp 1908 6
imp 1575 1909
all 1910
imp 1911 6
imp 1881 1912
imp 1913 6
imp 1914 6
imp 159 1915
imp 1916 6
imp 1917 6
all 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
* 30 72
s 1924
+ 1925 2
= 1926 97
imp 1927 6
all 1928
imp 1929 6
+ 102 1924
= 33 1931
imp 1932 6
all 1933
imp 1934 6
imp 1935 6
imp 1930 1936
imp 1937 6
imp 91 1938
imp 649 1939
all 1940
all 1941
imp 1942 1514
imp 1943 6
imp 1944 6
imp 70 1945
imp 1946 6
imp 1947 6
all 1948
imp 1949 6
imp 1950 6
all 1951
imp 1952 6
+ 10 0
+ 30 33
* 665 13
* 1956 2
+ 1955 1957
= 1954 1958
imp 1953 1959
imp 1923 1960
imp 1869 1961
imp 1779 1962
imp 1710 1963
all 1964
all 1965
all 1966
all 1967
all 1968
all 1969
= 32 698
imp 1971 6
all 1972
imp 1973 6
= 755 378
imp 1975 6
all 1976
imp 1977 6
s 566
= 1313 1979
imp 1978 1980
+ 378 2
= 1982 20
imp 1983 6
all 1984
imp 1985 6
imp 1986 727
imp 1987 6
imp 1981 1988
imp 1989 6
s 378
+ 1991 2
= 1992 20
imp 1993 6
all 1994
imp 1995 6
imp 1996 289
s 1031
= 760 1998
= 12 341
imp 2000 6
all 2001
imp 2002 6
imp 2003 111
all 2004
all 2005
s 211
s 2007
* 2008 30
s 2009
= 116 2010
imp 2011 6
all 2012
imp 2013 6
* 2 2010
+ 2015 40
= 10 2016
imp 2017 6
all 2018
imp 2019 6
imp 2020 6
imp 2014 2021
imp 2022 6
imp 2023 6
imp 2006 2024
imp 2025 6
imp 2026 6
imp 70 2027
imp 2028 6
imp 2029 6
all 2030
imp 2031 6
imp 2032 6
all 2033
imp 2034 6
imp 2035 828
imp 2036 6
imp 2037 6
imp 1999 2038
imp 2039 6
imp 2040 6
all 2041
imp 2042 6
imp 2043 6
all 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
all 2050
imp 2051 6
imp 1978 2052
imp 2053 6
imp 1997 2054
imp 2055 6
* 30 201
s 2057
+ 2058 2
= 2059 97
imp 2060 6
all 2061
imp 2062 6
+ 102 2057
= 33 2064
imp 2065 6
all 2066
imp 2067 6
imp 2068 6
imp 2063 2069
imp 2070 6
imp 91 2071
imp 409 2072
all 2073
all 2074
imp 2075 428
imp 2076 6
imp 2077 6
imp 70 2078
imp 2079 6
imp 2080 6
all 2081
imp 2082 6
imp 2083 6
all 2084
imp 2085 6
imp 2086 1423
imp 2087 6
imp 2088 6
imp 2056 2089
imp 2090 6
imp 2091 6
imp 1737 2092
imp 2093 6
imp 2094 6
imp 1990 2095
imp 2096 6
imp 2097 6
all 2098
imp 2099 6
imp 2100 6
all 2101
imp 2102 6
imp 2103 6
all 2104
imp 2105 6
imp 2106 6
all 2107
imp 2108 6
imp 2109 528
imp 2110 6
imp 2111 6
imp 193 2112
imp 2113 6
imp 2114 6
all 2115
imp 2116 6
imp 2117 6
all 2118
imp 2119 6
imp 1974 2120
all 2121
imp 2122 6
imp 134 2123
imp 2124 6
imp 2125 6
imp 159 2126
imp 2127 6
imp 2128 6
all 2129
imp 2130 6
imp 2131 6
all 2132
imp 2133 6
= 161 121
imp 2135 6
all 2136
imp 2137 6
+ 126 33
= 10 2139
imp 2140 6
all 2141
imp 2142 6
imp 2143 6
imp 2138 2144
imp 2145 6
* 665 194
s 2147
= 3 2148
imp 2149 6
all 2150
imp 2151 6
* 2 2148
+ 2153 0
= 201 2154
imp 2155 6
all 2156
imp 2157 6
imp 2158 6
imp 2152 2159
imp 2160 6
imp 2161 2092
imp 2162 6
imp 2163 6
imp 1990 2164
imp 2165 6
imp 2166 6
all 2167
imp 2168 6
imp 2169 6
all 2170
imp 2171 6
imp 2172 6
all 2173
imp 2174 6
imp 2175 6
all 2176
imp 2177 6
imp 2178 528
imp 2179 6
imp 2180 6
imp 193 2181
imp 2182 6
imp 2183 6
all 2184
imp 2185 6
imp 2186 6
all 2187
imp 2188 6
imp 1974 2189
all 2190
imp 2191 6
imp 2146 2192
imp 2193 6
imp 2194 6
imp 159 2195
imp 2196 6
imp 2197 6
all 2198
imp 2199 6
imp 2200 6
all 2201
imp 2202 6
= 32 20
imp 2204 6
all 2205
imp 2206 6
imp 765 1495
all 2208
all 2209
= 3 770
imp 2211 6
all 2212
imp 2213 6
+ 775 0
= 10 2215
imp 2216 6
all 2217
imp 2218 6
imp 2219 6
imp 2214 2220
imp 2221 6
imp 2222 6
imp 2210 2223
imp 2224 6
imp 2225 6
imp 70 2226
imp 2227 6
imp 2228 6
all 2229
imp 2230 6
imp 2231 6
all 2232
imp 2233 6
imp 2234 528
imp 2235 6
imp 2236 6
imp 193 2237
imp 2238 6
imp 2239 6
all 2240
imp 2241 6
imp 2242 6
all 2243
imp 2244 6
imp 2207 2245
all 2246
imp 2247 6
imp 427 2248
imp 2249 6
imp 2250 6
imp 159 2251
imp 2252 6
imp 2253 6
all 2254
imp 2255 6
imp 2256 6
all 2257
imp 2258 6
* 115 33
* 2260 2
+ 30 2261
= 10 2262
imp 2259 2263
imp 2203 2264
imp 2134 2265
all 2266
all 2267
all 2268
all 2269
imp 1970 2270
all 2271
all 2272
all 2273
all 2274
all 2275
all 2276
= 1001 115
imp 2278 6
all 2279
imp 2280 6
imp 1020 1233
imp 2282 6
imp 2283 6
imp 159 2284
imp 2285 6
imp 2286 6
all 2287
imp 2288 6
imp 2289 6
all 2290
imp 2291 6
* 115 4
s 2293
= 12 2294
imp 2295 6
all 2296
imp 2297 6
* 2 2294
+ 2299 10
= 566 2300
imp 2301 6
all 2302
imp 2303 6
imp 2304 6
imp 2298 2305
imp 2306 6
imp 2307 1151
imp 2308 6
imp 2309 6
all 2310
imp 2311 6
imp 2312 6
all 2313
imp 2314 6
imp 2315 528
imp 2316 6
imp 2317 6
imp 193 2318
imp 2319 6
imp 2320 6
all 2321
imp 2322 6
imp 2323 6
all 2324
imp 2325 6
imp 1024 2326
all 2327
imp 2328 6
imp 1196 2329
imp 2330 6
imp 2331 6
imp 159 2332
imp 2333 6
imp 2334 6
all 2335
imp 2336 6
imp 2337 6
all 2338
imp 2339 6
* 10 0
+ 2 2341
= 30 2342
imp 2340 2343
imp 2292 2344
imp 2281 2345
all 2346
all 2347
all 2348
imp 2349 1970
all 2350
all 2351
all 2352
all 2353
all 2354
all 2355
= 1001 177
imp 2357 6
all 2358
imp 2359 6
imp 1020 2329
imp 2361 6
imp 2362 6
imp 159 2363
imp 2364 6
imp 2365 6
all 2366
imp 2367 6
imp 2368 6
all 2369
imp 2370 6
* 115 258
s 2372
= 12 2373
imp 2374 6
all 2375
imp 2376 6
* 2 2373
+ 2378 10
= 326 2379
imp 2380 6
all 2381
imp 2382 6
imp 2383 6
imp 2377 2384
imp 2385 6
imp 2386 1151
imp 2387 6
imp 2388 6
all 2389
imp 2390 6
imp 2391 6
all 2392
imp 2393 6
imp 2394 528
imp 2395 6
imp 2396 6
imp 193 2397
imp 2398 6
imp 2399 6
all 2400
imp 2401 6
imp 2402 6
all 2403
imp 2404 6
imp 1024 2405
all 2406
imp 2407 6
imp 1196 2408
imp 2409 6
imp 2410 6
imp 159 2411
imp 2412 6
imp 2413 6
all 2414
imp 2415 6
imp 2416 6
all 2417
imp 2418 6
* 10 20
+ 2 2420
= 30 2421
imp 2419 2422
imp 2371 2423
imp 2360 2424
all 2425
all 2426
all 2427
imp 1277 2428
all 2429
all 2430
all 2431
all 2432
all 2433
all 2434
= 3 250
imp 2436 6
all 2437
imp 2438 6
imp 2439 641
all 2440
all 2441
all 2442
= 12 973
imp 2444 6
all 2445
imp 2446 6
= 12 2007
imp 2448 6
all 2449
imp 2450 6
imp 2451 111
all 2452
all 2453
s 222
* 2455 30
s 2456
= 666 2457
imp 2458 6
all 2459
imp 2460 6
* 2 2457
+ 2462 20
= 10 2463
imp 2464 6
all 2465
imp 2466 6
imp 2467 6
imp 2461 2468
imp 2469 6
imp 2470 6
imp 2454 2471
imp 2472 6
imp 2473 6
imp 70 2474
imp 2475 6
imp 2476 6
all 2477
imp 2478 6
imp 2479 6
all 2480
imp 2481 6
imp 2482 880
imp 2483 6
imp 2484 6
all 2485
imp 2486 6
imp 2487 6
all 2488
imp 2489 6
imp 2490 6
all 2491
imp 2492 6
imp 2493 6
all 2494
imp 2495 6
imp 2496 6
all 2497
imp 2498 6
imp 664 2499
imp 2447 2500
all 2501
all 2502
imp 2482 943
imp 2504 6
imp 2505 6
all 2506
imp 2507 6
imp 2508 6
all 2509
imp 2510 6
imp 2511 6
all 2512
imp 2513 6
imp 2514 6
all 2515
imp 2516 6
imp 2517 6
all 2518
imp 2519 6
imp 916 2520
imp 2447 2521
all 2522
all 2523
= 12 1979
imp 2525 6
all 2526
imp 2527 6
imp 2528 111
all 2529
all 2530
s 973
* 2532 30
s 2533
= 972 2534
imp 2535 6
all 2536
imp 2537 6
* 2 2534
+ 2539 258
= 10 2540
imp 2541 6
all 2542
imp 2543 6
imp 2544 6
imp 2538 2545
imp 2546 6
imp 2547 6
imp 2531 2548
imp 2549 6
imp 2550 6
imp 70 2551
imp 2552 6
imp 2553 6
all 2554
imp 2555 6
imp 2556 6
all 2557
imp 2558 6
= 1001 250
imp 2560 6
all 2561
imp 2562 6
imp 2563 1249
all 2564
all 2565
all 2566
imp 2567 6
imp 2559 2568
imp 2569 6
imp 2570 6
imp 2524 2571
imp 2572 6
imp 2573 6
imp 2503 2574
imp 2575 6
imp 2576 6
imp 2443 2577
imp 2578 6
imp 2579 6
all 2580
imp 2581 6
imp 2582 6
all 2583
imp 2584 6
imp 2585 6
all 2586
imp 2587 6
imp 2588 6
all 2589
imp 2590 6
= 116 2534
imp 2592 6
all 2593
imp 2594 6
+ 2539 40
= 10 2596
imp 2597 6
all 2598
imp 2599 6
imp 2600 6
imp 2595 2601
imp 2602 6
= 32 250
imp 2604 6
all 2605
imp 2606 6
= 755 222
imp 2608 6
all 2609
imp 2610 6
= 1313 1998
imp 2611 2612
+ 222 2
= 2614 20
imp 2615 6
all 2616
imp 2617 6
imp 2618 727
imp 2619 6
imp 2613 2620
imp 2621 6
+ 2455 2
= 2623 20
imp 2624 6
all 2625
imp 2626 6
imp 2627 289
v n22
s 2629
= 760 2630
v n27
s 2632
= 12 2633
imp 2634 6
all 2635
imp 2636 6
imp 2637 111
all 2638
all 2639
s 332
* 2641 30
s 2642
= 116 2643
imp 2644 6
all 2645
imp 2646 6
* 2 2643
+ 2648 40
= 10 2649
imp 2650 6
all 2651
imp 2652 6
imp 2653 6
imp 2647 2654
imp 2655 6
imp 2656 6
imp 2640 2657
imp 2658 6
imp 2659 6
imp 70 2660
imp 2661 6
imp 2662 6
all 2663
imp 2664 6
imp 2665 6
all 2666
imp 2667 6
imp 2668 828
imp 2669 6
imp 2670 6
imp 2631 2671
imp 2672 6
imp 2673 6
all 2674
imp 2675 6
imp 2676 6
all 2677
imp 2678 6
imp 2679 6
all 2680
imp 2681 6
imp 2682 6
all 2683
imp 2684 6
imp 2611 2685
imp 2686 6
imp 2628 2687
imp 2688 6
imp 2689 2089
imp 2690 6
imp 2691 6
imp 2161 2692
imp 2693 6
imp 2694 6
imp 2622 2695
imp 2696 6
imp 2697 6
all 2698
imp 2699 6
imp 2700 6
all 2701
imp 2702 6
imp 2703 6
all 2704
imp 2705 6
imp 2706 6
all 2707
imp 2708 6
imp 2709 528
imp 2710 6
imp 2711 6
imp 193 2712
imp 2713 6
imp 2714 6
all 2715
imp 2716 6
imp 2717 6
all 2718
imp 2719 6
imp 2607 2720
all 2721
imp 2722 6
imp 2603 2723
imp 2724 6
imp 2725 6
imp 159 2726
imp 2727 6
imp 2728 6
all 2729
imp 2730 6
imp 2731 6
all 2732
imp 2733 6
= 161 2534
imp 2735 6
all 2736
imp 2737 6
+ 2539 33
= 10 2739
imp 2740 6
all 2741
imp 2742 6
imp 2743 6
imp 2738 2744
imp 2745 6
imp 1339 2692
imp 2747 6
imp 2748 6
imp 2622 2749
imp 2750 6
imp 2751 6
all 2752
imp 2753 6
imp 2754 6
all 2755
imp 2756 6
imp 2757 6
all 2758
imp 2759 6
imp 2760 6
all 2761
imp 2762 6
imp 2763 528
imp 2764 6
imp 2765 6
imp 193 2766
imp 2767 6
imp 2768 6
all 2769
imp 2770 6
imp 2771 6
all 2772
imp 2773 6
imp 2607 2774
all 2775
imp 2776 6
imp 2746 2777
imp 2778 6
imp 2779 6
imp 159 2780
imp 2781 6
imp 2782 6
all 2783
imp 2784 6
imp 2785 6
all 2786
imp 2787 6
= 12 221
imp 2789 6
all 2790
imp 2791 6
imp 2792 1495
all 2793
all 2794
* 312 30
s 2796
= 3 2797
imp 2798 6
all 2799
imp 2800 6
* 2 2797
+ 2802 0
= 10 2803
imp 2804 6
all 2805
imp 2806 6
imp 2807 6
imp 2801 2808
imp 2809 6
imp 2810 6
imp 2795 2811
imp 2812 6
imp 2813 6
imp 70 2814
imp 2815 6
imp 2816 6
all 2817
imp 2818 6
imp 2819 6
all 2820
imp 2821 6
imp 2822 528
imp 2823 6
imp 2824 6
imp 193 2825
imp 2826 6
imp 2827 6
all 2828
imp 2829 6
imp 2830 6
all 2831
imp 2832 6
imp 2207 2833
all 2834
imp 2835 6
imp 427 2836
imp 2837 6
imp 2838 6
imp 159 2839
imp 2840 6
imp 2841 6
all 2842
imp 2843 6
imp 2844 6
all 2845
imp 2846 6
* 698 117
* 2848 2
+ 30 2849
= 10 2850
imp 2851 6
imp 2847 2852
imp 2853 6
imp 2854 6
imp 2788 2855
imp 2856 6
imp 2857 6
imp 2734 2858
imp 2859 6
imp 2860 6
all 2861
imp 2862 6
imp 2863 6
all 2864
imp 2865 6
imp 2866 6
all 2867
imp 2868 6
all 2869
imp 2870 6
imp 2591 2871
imp 2872 6
imp 2873 6
all 2874
imp 2875 6
imp 2876 6
all 2877
imp 2878 6
imp 2879 6
all 2880
imp 2881 6
imp 2882 6
all 2883
imp 2884 6
imp 2885 6
all 2886
imp 2887 6
all 2888
imp 2435 2889
imp 2356 2890
imp 2277 2891
imp 1555 2892
imp 1479 2893
imp 1293 2894"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 201
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 249 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 210 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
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
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
all 1292
imp 1293 1293
* 160 30
s 1295
= 3 1296
imp 1297 6
all 1298
imp 1299 6
* 2 1296
+ 1301 0
= 10 1302
imp 1303 6
all 1304
imp 1305 6
imp 1306 6
imp 1300 1307
imp 1308 6
= 755 4
imp 1310 6
all 1311
imp 1312 6
+ 13 0
= 1314 326
imp 1313 1315
+ 4 2
= 1317 20
imp 1318 6
all 1319
imp 1320 6
imp 1321 727
imp 1322 6
imp 1316 1323
imp 1324 6
* 665 566
s 1326
= 3 1327
imp 1328 6
all 1329
imp 1330 6
* 2 1327
+ 1332 0
= 377 1333
imp 1334 6
all 1335
imp 1336 6
imp 1337 6
imp 1331 1338
imp 1339 6
+ 250 2
= 1341 20
imp 1342 6
all 1343
imp 1344 6
imp 1345 289
= 760 194
= 116 224
imp 1348 6
all 1349
imp 1350 6
+ 229 40
= 10 1352
imp 1353 6
all 1354
imp 1355 6
imp 1356 6
imp 1351 1357
imp 1358 6
imp 1359 6
imp 218 1360
imp 1361 6
imp 1362 6
imp 70 1363
imp 1364 6
imp 1365 6
all 1366
imp 1367 6
imp 1368 6
all 1369
imp 1370 6
imp 1371 828
imp 1372 6
imp 1373 6
imp 1347 1374
imp 1375 6
imp 1376 6
all 1377
imp 1378 6
imp 1379 6
all 1380
imp 1381 6
imp 1382 6
all 1383
imp 1384 6
imp 1385 6
all 1386
imp 1387 6
imp 1313 1388
imp 1389 6
imp 1346 1390
imp 1391 6
* 30 194
s 1393
+ 1394 2
= 1395 97
imp 1396 6
all 1397
imp 1398 6
+ 102 1393
= 33 1400
imp 1401 6
all 1402
imp 1403 6
imp 1404 6
imp 1399 1405
imp 1406 6
imp 91 1407
imp 409 1408
all 1409
all 1410
imp 1411 428
imp 1412 6
imp 1413 6
imp 70 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
= 33 866
imp 1423 6
imp 1422 1424
imp 1425 6
imp 1426 6
imp 1392 1427
imp 1428 6
imp 1429 6
imp 1340 1430
imp 1431 6
imp 1432 6
imp 1325 1433
imp 1434 6
imp 1435 6
all 1436
imp 1437 6
imp 1438 6
all 1439
imp 1440 6
imp 1441 6
all 1442
imp 1443 6
imp 1444 6
all 1445
imp 1446 6
imp 1447 528
imp 1448 6
imp 1449 6
imp 193 1450
imp 1451 6
imp 1452 6
all 1453
imp 1454 6
imp 1455 6
all 1456
imp 1457 6
imp 736 1458
all 1459
imp 1460 6
imp 1309 1461
imp 1462 6
imp 1463 6
imp 159 1464
imp 1465 6
imp 1466 6
all 1467
imp 1468 6
imp 1469 6
all 1470
imp 1471 6
imp 1472 6
all 1473
imp 1474 6
all 1475
all 1476
all 1477
all 1478
all 1479
imp 1480 1480
* 30 665
s 1482
+ 1483 2
= 1484 97
imp 1485 6
all 1486
imp 1487 6
+ 102 1482
= 33 1489
imp 1490 6
all 1491
imp 1492 6
imp 1493 6
imp 1488 1494
imp 1495 6
imp 91 1496
imp 649 1497
all 1498
all 1499
* 72 30
s 1501
= 3 1502
imp 1503 6
all 1504
imp 1505 6
* 2 1502
+ 1507 0
= 10 1508
imp 1509 6
all 1510
imp 1511 6
imp 1512 6
imp 1506 1513
imp 1514 6
imp 1515 6
imp 1500 1516
imp 1517 6
imp 1518 6
imp 70 1519
imp 1520 6
imp 1521 6
all 1522
imp 1523 6
imp 1524 6
all 1525
imp 1526 6
imp 1527 528
imp 1528 6
imp 1529 6
imp 193 1530
imp 1531 6
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
imp 736 1538
all 1539
imp 1540 6
imp 1309 1541
imp 1542 6
imp 1543 6
imp 159 1544
imp 1545 6
imp 1546 6
all 1547
imp 1548 6
imp 1549 6
all 1550
imp 1551 6
imp 1552 6
all 1553
imp 1554 6
all 1555
all 1556
imp 1557 1557
s 72
* 1559 30
s 1560
= 666 1561
imp 1562 6
all 1563
imp 1564 6
* 2 1561
+ 1566 20
= 10 1567
imp 1568 6
all 1569
imp 1570 6
imp 1571 6
imp 1565 1572
imp 1573 6
= 32 259
imp 1575 6
all 1576
imp 1577 6
= 755 312
imp 1579 6
all 1580
imp 1581 6
= 1314 1061
imp 1582 1583
+ 312 2
= 1585 20
imp 1586 6
all 1587
imp 1588 6
imp 1589 727
imp 1590 6
imp 1584 1591
imp 1592 6
* 665 328
s 1594
= 3 1595
imp 1596 6
all 1597
imp 1598 6
* 2 1595
+ 1600 0
= 211 1601
imp 1602 6
all 1603
imp 1604 6
imp 1605 6
imp 1599 1606
imp 1607 6
= 314 20
imp 1609 6
all 1610
imp 1611 6
imp 1612 289
= 760 329
imp 369 828
imp 1615 6
imp 1616 6
imp 1614 1617
imp 1618 6
imp 1619 6
all 1620
imp 1621 6
imp 1622 6
all 1623
imp 1624 6
imp 1625 6
all 1626
imp 1627 6
imp 1628 6
all 1629
imp 1630 6
imp 1582 1631
imp 1632 6
imp 1613 1633
imp 1634 6
* 30 221
s 1636
+ 1637 2
= 1638 97
imp 1639 6
all 1640
imp 1641 6
+ 102 1636
= 33 1643
imp 1644 6
all 1645
imp 1646 6
imp 1647 6
imp 1642 1648
imp 1649 6
imp 91 1650
imp 409 1651
all 1652
all 1653
imp 1654 428
imp 1655 6
imp 1656 6
imp 70 1657
imp 1658 6
imp 1659 6
all 1660
imp 1661 6
imp 1662 6
all 1663
imp 1664 6
imp 1665 1424
imp 1666 6
imp 1667 6
imp 1635 1668
imp 1669 6
imp 1670 6
imp 1608 1671
imp 1672 6
imp 1673 6
imp 1593 1674
imp 1675 6
imp 1676 6
all 1677
imp 1678 6
imp 1679 6
all 1680
imp 1681 6
imp 1682 6
all 1683
imp 1684 6
imp 1685 6
all 1686
imp 1687 6
imp 1688 528
imp 1689 6
imp 1690 6
imp 193 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
imp 1696 6
all 1697
imp 1698 6
imp 1578 1699
all 1700
imp 1701 6
imp 1574 1702
imp 1703 6
imp 1704 6
imp 159 1705
imp 1706 6
imp 1707 6
all 1708
imp 1709 6
imp 1710 6
all 1711
imp 1712 6
= 220 1561
imp 1714 6
all 1715
imp 1716 6
+ 1566 13
= 10 1718
imp 1719 6
all 1720
imp 1721 6
imp 1722 6
imp 1717 1723
imp 1724 6
* 665 1031
s 1726
= 3 1727
imp 1728 6
all 1729
imp 1730 6
* 2 1727
+ 1732 0
= 221 1733
imp 1734 6
all 1735
imp 1736 6
imp 1737 6
imp 1731 1738
imp 1739 6
imp 1740 1671
imp 1741 6
imp 1742 6
imp 1593 1743
imp 1744 6
imp 1745 6
all 1746
imp 1747 6
imp 1748 6
all 1749
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
imp 1754 6
all 1755
imp 1756 6
imp 1757 528
imp 1758 6
imp 1759 6
imp 193 1760
imp 1761 6
imp 1762 6
all 1763
imp 1764 6
imp 1765 6
all 1766
imp 1767 6
imp 1578 1768
all 1769
imp 1770 6
imp 1725 1771
imp 1772 6
imp 1773 6
imp 159 1774
imp 1775 6
imp 1776 6
all 1777
imp 1778 6
imp 1779 6
all 1780
imp 1781 6
= 116 1561
imp 1783 6
all 1784
imp 1785 6
+ 1566 40
= 10 1787
imp 1788 6
all 1789
imp 1790 6
imp 1791 6
imp 1786 1792
imp 1793 6
* 30 222
s 1795
+ 1796 2
= 1797 97
imp 1798 6
all 1799
imp 1800 6
+ 102 1795
= 33 1802
imp 1803 6
all 1804
imp 1805 6
imp 1806 6
imp 1801 1807
imp 1808 6
imp 91 1809
imp 409 1810
all 1811
all 1812
imp 1813 428
imp 1814 6
imp 1815 6
imp 70 1816
imp 1817 6
imp 1818 6
all 1819
imp 1820 6
imp 1821 6
all 1822
imp 1823 6
imp 1824 1424
imp 1825 6
imp 1826 6
imp 1635 1827
imp 1828 6
imp 1829 6
imp 1608 1830
imp 1831 6
imp 1832 6
imp 1593 1833
imp 1834 6
imp 1835 6
all 1836
imp 1837 6
imp 1838 6
all 1839
imp 1840 6
imp 1841 6
all 1842
imp 1843 6
imp 1844 6
all 1845
imp 1846 6
imp 1847 528
imp 1848 6
imp 1849 6
imp 193 1850
imp 1851 6
imp 1852 6
all 1853
imp 1854 6
imp 1855 6
all 1856
imp 1857 6
imp 1578 1858
all 1859
imp 1860 6
imp 1794 1861
imp 1862 6
imp 1863 6
imp 159 1864
imp 1865 6
imp 1866 6
all 1867
imp 1868 6
imp 1869 6
all 1870
imp 1871 6
= 161 1561
imp 1873 6
all 1874
imp 1875 6
+ 1566 33
= 10 1877
imp 1878 6
all 1879
imp 1880 6
imp 1881 6
imp 1876 1882
imp 1883 6
imp 1740 1830
imp 1885 6
imp 1886 6
imp 1593 1887
imp 1888 6
imp 1889 6
all 1890
imp 1891 6
imp 1892 6
all 1893
imp 1894 6
imp 1895 6
all 1896
imp 1897 6
imp 1898 6
all 1899
imp 1900 6
imp 1901 528
imp 1902 6
imp 1903 6
imp 193 1904
imp 1905 6
imp 1906 6
all 1907
imp 1908 6
imp 1909 6
all 1910
imp 1911 6
imp 1578 1912
all 1913
imp 1914 6
imp 1884 1915
imp 1916 6
imp 1917 6
imp 159 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
imp 1923 6
all 1924
imp 1925 6
* 30 72
s 1927
+ 1928 2
= 1929 97
imp 1930 6
all 1931
imp 1932 6
+ 102 1927
= 33 1934
imp 1935 6
all 1936
imp 1937 6
imp 1938 6
imp 1933 1939
imp 1940 6
imp 91 1941
imp 649 1942
all 1943
all 1944
imp 1945 1516
imp 1946 6
imp 1947 6
imp 70 1948
imp 1949 6
imp 1950 6
all 1951
imp 1952 6
imp 1953 6
all 1954
imp 1955 6
+ 10 0
+ 30 33
* 665 13
* 1959 2
+ 1958 1960
= 1957 1961
imp 1956 1962
imp 1926 1963
imp 1872 1964
imp 1782 1965
imp 1713 1966
all 1967
all 1968
all 1969
all 1970
all 1971
all 1972
= 32 698
imp 1974 6
all 1975
imp 1976 6
= 755 378
imp 1978 6
all 1979
imp 1980 6
s 566
= 1314 1982
imp 1981 1983
+ 378 2
= 1985 20
imp 1986 6
all 1987
imp 1988 6
imp 1989 727
imp 1990 6
imp 1984 1991
imp 1992 6
s 378
+ 1994 2
= 1995 20
imp 1996 6
all 1997
imp 1998 6
imp 1999 289
s 1031
= 760 2001
= 12 341
imp 2003 6
all 2004
imp 2005 6
imp 2006 111
all 2007
all 2008
s 211
s 2010
* 2011 30
s 2012
= 116 2013
imp 2014 6
all 2015
imp 2016 6
* 2 2013
+ 2018 40
= 10 2019
imp 2020 6
all 2021
imp 2022 6
imp 2023 6
imp 2017 2024
imp 2025 6
imp 2026 6
imp 2009 2027
imp 2028 6
imp 2029 6
imp 70 2030
imp 2031 6
imp 2032 6
all 2033
imp 2034 6
imp 2035 6
all 2036
imp 2037 6
imp 2038 828
imp 2039 6
imp 2040 6
imp 2002 2041
imp 2042 6
imp 2043 6
all 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
all 2050
imp 2051 6
imp 2052 6
all 2053
imp 2054 6
imp 1981 2055
imp 2056 6
imp 2000 2057
imp 2058 6
* 30 201
s 2060
+ 2061 2
= 2062 97
imp 2063 6
all 2064
imp 2065 6
+ 102 2060
= 33 2067
imp 2068 6
all 2069
imp 2070 6
imp 2071 6
imp 2066 2072
imp 2073 6
imp 91 2074
imp 409 2075
all 2076
all 2077
imp 2078 428
imp 2079 6
imp 2080 6
imp 70 2081
imp 2082 6
imp 2083 6
all 2084
imp 2085 6
imp 2086 6
all 2087
imp 2088 6
imp 2089 1424
imp 2090 6
imp 2091 6
imp 2059 2092
imp 2093 6
imp 2094 6
imp 1740 2095
imp 2096 6
imp 2097 6
imp 1993 2098
imp 2099 6
imp 2100 6
all 2101
imp 2102 6
imp 2103 6
all 2104
imp 2105 6
imp 2106 6
all 2107
imp 2108 6
imp 2109 6
all 2110
imp 2111 6
imp 2112 528
imp 2113 6
imp 2114 6
imp 193 2115
imp 2116 6
imp 2117 6
all 2118
imp 2119 6
imp 2120 6
all 2121
imp 2122 6
imp 1977 2123
all 2124
imp 2125 6
imp 134 2126
imp 2127 6
imp 2128 6
imp 159 2129
imp 2130 6
imp 2131 6
all 2132
imp 2133 6
imp 2134 6
all 2135
imp 2136 6
= 161 121
imp 2138 6
all 2139
imp 2140 6
+ 126 33
= 10 2142
imp 2143 6
all 2144
imp 2145 6
imp 2146 6
imp 2141 2147
imp 2148 6
* 665 194
s 2150
= 3 2151
imp 2152 6
all 2153
imp 2154 6
* 2 2151
+ 2156 0
= 201 2157
imp 2158 6
all 2159
imp 2160 6
imp 2161 6
imp 2155 2162
imp 2163 6
imp 2164 2095
imp 2165 6
imp 2166 6
imp 1993 2167
imp 2168 6
imp 2169 6
all 2170
imp 2171 6
imp 2172 6
all 2173
imp 2174 6
imp 2175 6
all 2176
imp 2177 6
imp 2178 6
all 2179
imp 2180 6
imp 2181 528
imp 2182 6
imp 2183 6
imp 193 2184
imp 2185 6
imp 2186 6
all 2187
imp 2188 6
imp 2189 6
all 2190
imp 2191 6
imp 1977 2192
all 2193
imp 2194 6
imp 2149 2195
imp 2196 6
imp 2197 6
imp 159 2198
imp 2199 6
imp 2200 6
all 2201
imp 2202 6
imp 2203 6
all 2204
imp 2205 6
= 32 20
imp 2207 6
all 2208
imp 2209 6
imp 765 1497
all 2211
all 2212
= 3 770
imp 2214 6
all 2215
imp 2216 6
+ 775 0
= 10 2218
imp 2219 6
all 2220
imp 2221 6
imp 2222 6
imp 2217 2223
imp 2224 6
imp 2225 6
imp 2213 2226
imp 2227 6
imp 2228 6
imp 70 2229
imp 2230 6
imp 2231 6
all 2232
imp 2233 6
imp 2234 6
all 2235
imp 2236 6
imp 2237 528
imp 2238 6
imp 2239 6
imp 193 2240
imp 2241 6
imp 2242 6
all 2243
imp 2244 6
imp 2245 6
all 2246
imp 2247 6
imp 2210 2248
all 2249
imp 2250 6
imp 427 2251
imp 2252 6
imp 2253 6
imp 159 2254
imp 2255 6
imp 2256 6
all 2257
imp 2258 6
imp 2259 6
all 2260
imp 2261 6
* 115 33
* 2263 2
+ 30 2264
= 10 2265
imp 2262 2266
imp 2206 2267
imp 2137 2268
all 2269
all 2270
all 2271
all 2272
imp 1973 2273
all 2274
all 2275
all 2276
all 2277
all 2278
all 2279
imp 2280 2280
= 1001 115
imp 2282 6
all 2283
imp 2284 6
imp 1020 1233
imp 2286 6
imp 2287 6
imp 159 2288
imp 2289 6
imp 2290 6
all 2291
imp 2292 6
imp 2293 6
all 2294
imp 2295 6
* 115 4
s 2297
= 12 2298
imp 2299 6
all 2300
imp 2301 6
* 2 2298
+ 2303 10
= 566 2304
imp 2305 6
all 2306
imp 2307 6
imp 2308 6
imp 2302 2309
imp 2310 6
imp 2311 1151
imp 2312 6
imp 2313 6
all 2314
imp 2315 6
imp 2316 6
all 2317
imp 2318 6
imp 2319 528
imp 2320 6
imp 2321 6
imp 193 2322
imp 2323 6
imp 2324 6
all 2325
imp 2326 6
imp 2327 6
all 2328
imp 2329 6
imp 1024 2330
all 2331
imp 2332 6
imp 1196 2333
imp 2334 6
imp 2335 6
imp 159 2336
imp 2337 6
imp 2338 6
all 2339
imp 2340 6
imp 2341 6
all 2342
imp 2343 6
* 10 0
+ 2 2345
= 30 2346
imp 2344 2347
imp 2296 2348
imp 2285 2349
all 2350
all 2351
all 2352
imp 2353 1973
all 2354
all 2355
all 2356
all 2357
all 2358
all 2359
imp 2360 2360
= 1001 177
imp 2362 6
all 2363
imp 2364 6
imp 1020 2333
imp 2366 6
imp 2367 6
imp 159 2368
imp 2369 6
imp 2370 6
all 2371
imp 2372 6
imp 2373 6
all 2374
imp 2375 6
* 115 258
s 2377
= 12 2378
imp 2379 6
all 2380
imp 2381 6
* 2 2378
+ 2383 10
= 326 2384
imp 2385 6
all 2386
imp 2387 6
imp 2388 6
imp 2382 2389
imp 2390 6
imp 2391 1151
imp 2392 6
imp 2393 6
all 2394
imp 2395 6
imp 2396 6
all 2397
imp 2398 6
imp 2399 528
imp 2400 6
imp 2401 6
imp 193 2402
imp 2403 6
imp 2404 6
all 2405
imp 2406 6
imp 2407 6
all 2408
imp 2409 6
imp 1024 2410
all 2411
imp 2412 6
imp 1196 2413
imp 2414 6
imp 2415 6
imp 159 2416
imp 2417 6
imp 2418 6
all 2419
imp 2420 6
imp 2421 6
all 2422
imp 2423 6
* 10 20
+ 2 2425
= 30 2426
imp 2424 2427
imp 2376 2428
imp 2365 2429
all 2430
all 2431
all 2432
imp 1277 2433
all 2434
all 2435
all 2436
all 2437
all 2438
all 2439
imp 2440 2440
= 3 250
imp 2442 6
all 2443
imp 2444 6
imp 2445 641
all 2446
all 2447
all 2448
= 12 973
imp 2450 6
all 2451
imp 2452 6
= 12 2010
imp 2454 6
all 2455
imp 2456 6
imp 2457 111
all 2458
all 2459
s 222
* 2461 30
s 2462
= 666 2463
imp 2464 6
all 2465
imp 2466 6
* 2 2463
+ 2468 20
= 10 2469
imp 2470 6
all 2471
imp 2472 6
imp 2473 6
imp 2467 2474
imp 2475 6
imp 2476 6
imp 2460 2477
imp 2478 6
imp 2479 6
imp 70 2480
imp 2481 6
imp 2482 6
all 2483
imp 2484 6
imp 2485 6
all 2486
imp 2487 6
imp 2488 880
imp 2489 6
imp 2490 6
all 2491
imp 2492 6
imp 2493 6
all 2494
imp 2495 6
imp 2496 6
all 2497
imp 2498 6
imp 2499 6
all 2500
imp 2501 6
imp 2502 6
all 2503
imp 2504 6
imp 664 2505
imp 2453 2506
all 2507
all 2508
imp 2488 943
imp 2510 6
imp 2511 6
all 2512
imp 2513 6
imp 2514 6
all 2515
imp 2516 6
imp 2517 6
all 2518
imp 2519 6
imp 2520 6
all 2521
imp 2522 6
imp 2523 6
all 2524
imp 2525 6
imp 916 2526
imp 2453 2527
all 2528
all 2529
= 12 1982
imp 2531 6
all 2532
imp 2533 6
imp 2534 111
all 2535
all 2536
s 973
* 2538 30
s 2539
= 972 2540
imp 2541 6
all 2542
imp 2543 6
* 2 2540
+ 2545 258
= 10 2546
imp 2547 6
all 2548
imp 2549 6
imp 2550 6
imp 2544 2551
imp 2552 6
imp 2553 6
imp 2537 2554
imp 2555 6
imp 2556 6
imp 70 2557
imp 2558 6
imp 2559 6
all 2560
imp 2561 6
imp 2562 6
all 2563
imp 2564 6
= 1001 250
imp 2566 6
all 2567
imp 2568 6
imp 2569 1249
all 2570
all 2571
all 2572
imp 2573 6
imp 2565 2574
imp 2575 6
imp 2576 6
imp 2530 2577
imp 2578 6
imp 2579 6
imp 2509 2580
imp 2581 6
imp 2582 6
imp 2449 2583
imp 2584 6
imp 2585 6
all 2586
imp 2587 6
imp 2588 6
all 2589
imp 2590 6
imp 2591 6
all 2592
imp 2593 6
imp 2594 6
all 2595
imp 2596 6
imp 2597 6
all 2598
imp 2599 6
imp 2600 6
all 2601
imp 2602 6
imp 2603 6
all 2604
imp 2605 6
imp 2606 6
all 2607
imp 2608 6
imp 2609 6
all 2610
s 2
hyp
mp 1293 2613 2613
spec 1292 2612 2614
= 3 1982
imp 2616 6
all 2617
imp 2618 6
imp 2619 641
all 2620
all 2621
all 2622
v n22
s 2624
= 12 2625
imp 2626 6
all 2627
imp 2628 6
imp 2629 111
all 2630
all 2631
s 329
* 2633 30
s 2634
= 666 2635
imp 2636 6
all 2637
imp 2638 6
* 2 2635
+ 2640 20
= 10 2641
imp 2642 6
all 2643
imp 2644 6
imp 2645 6
imp 2639 2646
imp 2647 6
imp 2648 6
imp 2632 2649
imp 2650 6
imp 2651 6
imp 70 2652
imp 2653 6
imp 2654 6
all 2655
imp 2656 6
imp 2657 6
all 2658
imp 2659 6
imp 2660 880
imp 2661 6
imp 2662 6
all 2663
imp 2664 6
imp 2665 6
all 2666
imp 2667 6
imp 2668 6
all 2669
imp 2670 6
imp 2671 6
all 2672
imp 2673 6
imp 2674 6
all 2675
imp 2676 6
imp 664 2677
imp 254 2678
all 2679
all 2680
imp 2660 943
imp 2682 6
imp 2683 6
all 2684
imp 2685 6
imp 2686 6
all 2687
imp 2688 6
imp 2689 6
all 2690
imp 2691 6
imp 2692 6
all 2693
imp 2694 6
imp 2695 6
all 2696
imp 2697 6
imp 916 2698
imp 254 2699
all 2700
all 2701
= 12 378
imp 2703 6
all 2704
imp 2705 6
imp 2706 111
all 2707
all 2708
s 250
* 2710 30
s 2711
= 972 2712
imp 2713 6
all 2714
imp 2715 6
* 2 2712
+ 2717 258
= 10 2718
imp 2719 6
all 2720
imp 2721 6
imp 2722 6
imp 2716 2723
imp 2724 6
imp 2725 6
imp 2709 2726
imp 2727 6
imp 2728 6
imp 70 2729
imp 2730 6
imp 2731 6
all 2732
imp 2733 6
imp 2734 6
all 2735
imp 2736 6
= 1001 1982
imp 2738 6
all 2739
imp 2740 6
imp 2741 1249
all 2742
all 2743
all 2744
imp 2745 6
imp 2737 2746
imp 2747 6
imp 2748 6
imp 2702 2749
imp 2750 6
imp 2751 6
imp 2681 2752
imp 2753 6
imp 2754 6
imp 2623 2755
imp 2756 6
imp 2757 6
all 2758
imp 2759 6
imp 2760 6
all 2761
imp 2762 6
imp 2763 6
all 2764
imp 2765 6
imp 2766 6
all 2767
imp 2768 6
= 116 2712
imp 2770 6
all 2771
imp 2772 6
+ 2717 40
= 10 2774
imp 2775 6
all 2776
imp 2777 6
imp 2778 6
imp 2773 2779
imp 2780 6
= 32 1982
imp 2782 6
all 2783
imp 2784 6
= 755 329
imp 2786 6
all 2787
imp 2788 6
= 1314 222
imp 2789 2790
+ 329 2
= 2792 20
imp 2793 6
all 2794
imp 2795 6
imp 2796 727
imp 2797 6
imp 2791 2798
imp 2799 6
+ 2633 2
= 2801 20
imp 2802 6
all 2803
imp 2804 6
imp 2805 289
= 760 341
v n28
s 2808
= 12 2809
imp 2810 6
all 2811
imp 2812 6
imp 2813 111
all 2814
all 2815
v n26
s 2817
s 2818
* 2819 30
s 2820
= 116 2821
imp 2822 6
all 2823
imp 2824 6
* 2 2821
+ 2826 40
= 10 2827
imp 2828 6
all 2829
imp 2830 6
imp 2831 6
imp 2825 2832
imp 2833 6
imp 2834 6
imp 2816 2835
imp 2836 6
imp 2837 6
imp 70 2838
imp 2839 6
imp 2840 6
all 2841
imp 2842 6
imp 2843 6
all 2844
imp 2845 6
imp 2846 828
imp 2847 6
imp 2848 6
imp 2807 2849
imp 2850 6
imp 2851 6
all 2852
imp 2853 6
imp 2854 6
all 2855
imp 2856 6
imp 2857 6
all 2858
imp 2859 6
imp 2860 6
all 2861
imp 2862 6
imp 2789 2863
imp 2864 6
imp 2806 2865
imp 2866 6
imp 2867 2092
imp 2868 6
imp 2869 6
imp 2164 2870
imp 2871 6
imp 2872 6
imp 2800 2873
imp 2874 6
imp 2875 6
all 2876
imp 2877 6
imp 2878 6
all 2879
imp 2880 6
imp 2881 6
all 2882
imp 2883 6
imp 2884 6
all 2885
imp 2886 6
imp 2887 528
imp 2888 6
imp 2889 6
imp 193 2890
imp 2891 6
imp 2892 6
all 2893
imp 2894 6
imp 2895 6
all 2896
imp 2897 6
imp 2785 2898
all 2899
imp 2900 6
imp 2781 2901
imp 2902 6
imp 2903 6
imp 159 2904
imp 2905 6
imp 2906 6
all 2907
imp 2908 6
imp 2909 6
all 2910
imp 2911 6
= 161 2712
imp 2913 6
all 2914
imp 2915 6
+ 2717 33
= 10 2917
imp 2918 6
all 2919
imp 2920 6
imp 2921 6
imp 2916 2922
imp 2923 6
imp 1340 2870
imp 2925 6
imp 2926 6
imp 2800 2927
imp 2928 6
imp 2929 6
all 2930
imp 2931 6
imp 2932 6
all 2933
imp 2934 6
imp 2935 6
all 2936
imp 2937 6
imp 2938 6
all 2939
imp 2940 6
imp 2941 528
imp 2942 6
imp 2943 6
imp 193 2944
imp 2945 6
imp 2946 6
all 2947
imp 2948 6
imp 2949 6
all 2950
imp 2951 6
imp 2785 2952
all 2953
imp 2954 6
imp 2924 2955
imp 2956 6
imp 2957 6
imp 159 2958
imp 2959 6
imp 2960 6
all 2961
imp 2962 6
imp 2963 6
all 2964
imp 2965 6
= 12 328
imp 2967 6
all 2968
imp 2969 6
imp 2970 1497
all 2971
all 2972
* 2001 30
s 2974
= 3 2975
imp 2976 6
all 2977
imp 2978 6
* 2 2975
+ 2980 0
= 10 2981
imp 2982 6
all 2983
imp 2984 6
imp 2985 6
imp 2979 2986
imp 2987 6
imp 2988 6
imp 2973 2989
imp 2990 6
imp 2991 6
imp 70 2992
imp 2993 6
imp 2994 6
all 2995
imp 2996 6
imp 2997 6
all 2998
imp 2999 6
imp 3000 528
imp 3001 6
imp 3002 6
imp 193 3003
imp 3004 6
imp 3005 6
all 3006
imp 3007 6
imp 3008 6
all 3009
imp 3010 6
imp 2210 3011
all 3012
imp 3013 6
imp 427 3014
imp 3015 6
imp 3016 6
imp 159 3017
imp 3018 6
imp 3019 6
all 3020
imp 3021 6
imp 3022 6
all 3023
imp 3024 6
* 72 117
* 3026 2
+ 30 3027
= 10 3028
imp 3029 6
imp 3025 3030
imp 3031 6
imp 3032 6
imp 2966 3033
imp 3034 6
imp 3035 6
imp 2912 3036
imp 3037 6
imp 3038 6
all 3039
imp 3040 6
imp 3041 6
all 3042
imp 3043 6
imp 3044 6
all 3045
imp 3046 6
all 3047
imp 3048 6
imp 2769 3049
imp 3050 6
imp 3051 6
all 3052
imp 3053 6
imp 3054 6
all 3055
imp 3056 6
imp 3057 6
all 3058
imp 3059 6
imp 3060 6
all 3061
imp 3062 6
imp 3063 6
all 3064
imp 3065 6
= 3 378
imp 3067 6
all 3068
imp 3069 6
imp 3070 641
all 3071
all 3072
all 3073
= 666 2013
imp 3075 6
all 3076
imp 3077 6
+ 2018 20
= 10 3079
imp 3080 6
all 3081
imp 3082 6
imp 3083 6
imp 3078 3084
imp 3085 6
imp 3086 6
imp 2009 3087
imp 3088 6
imp 3089 6
imp 70 3090
imp 3091 6
imp 3092 6
all 3093
imp 3094 6
imp 3095 6
all 3096
imp 3097 6
imp 3098 880
imp 3099 6
imp 3100 6
all 3101
imp 3102 6
imp 3103 6
all 3104
imp 3105 6
imp 3106 6
all 3107
imp 3108 6
imp 3109 6
all 3110
imp 3111 6
imp 3112 6
all 3113
imp 3114 6
imp 664 3115
imp 2534 3116
all 3117
all 3118
imp 3098 943
imp 3120 6
imp 3121 6
all 3122
imp 3123 6
imp 3124 6
all 3125
imp 3126 6
imp 3127 6
all 3128
imp 3129 6
imp 3130 6
all 3131
imp 3132 6
imp 3133 6
all 3134
imp 3135 6
imp 916 3136
imp 2534 3137
all 3138
all 3139
= 12 1061
imp 3141 6
all 3142
imp 3143 6
imp 3144 111
all 3145
all 3146
s 1982
* 3148 30
s 3149
= 972 3150
imp 3151 6
all 3152
imp 3153 6
* 2 3150
+ 3155 258
= 10 3156
imp 3157 6
all 3158
imp 3159 6
imp 3160 6
imp 3154 3161
imp 3162 6
imp 3163 6
imp 3147 3164
imp 3165 6
imp 3166 6
imp 70 3167
imp 3168 6
imp 3169 6
all 3170
imp 3171 6
imp 3172 6
all 3173
imp 3174 6
= 1001 378
imp 3176 6
all 3177
imp 3178 6
imp 3179 1249
all 3180
all 3181
all 3182
imp 3183 6
imp 3175 3184
imp 3185 6
imp 3186 6
imp 3140 3187
imp 3188 6
imp 3189 6
imp 3119 3190
imp 3191 6
imp 3192 6
imp 3074 3193
imp 3194 6
imp 3195 6
all 3196
imp 3197 6
imp 3198 6
all 3199
imp 3200 6
imp 3201 6
all 3202
imp 3203 6
imp 3204 6
all 3205
imp 3206 6
= 116 3150
imp 3208 6
all 3209
imp 3210 6
+ 3155 40
= 10 3212
imp 3213 6
all 3214
imp 3215 6
imp 3216 6
imp 3211 3217
imp 3218 6
= 32 378
imp 3220 6
all 3221
imp 3222 6
= 755 2010
imp 3224 6
all 3225
imp 3226 6
= 1314 329
imp 3227 3228
+ 2010 2
= 3230 20
imp 3231 6
all 3232
imp 3233 6
imp 3234 727
imp 3235 6
imp 3229 3236
imp 3237 6
+ 2011 2
= 3239 20
imp 3240 6
all 3241
imp 3242 6
imp 3243 289
v n24
s 3245
= 760 3246
v n29
s 3248
= 12 3249
imp 3250 6
all 3251
imp 3252 6
imp 3253 111
all 3254
all 3255
v n27
s 3257
s 3258
* 3259 30
s 3260
= 116 3261
imp 3262 6
all 3263
imp 3264 6
* 2 3261
+ 3266 40
= 10 3267
imp 3268 6
all 3269
imp 3270 6
imp 3271 6
imp 3265 3272
imp 3273 6
imp 3274 6
imp 3256 3275
imp 3276 6
imp 3277 6
imp 70 3278
imp 3279 6
imp 3280 6
all 3281
imp 3282 6
imp 3283 6
all 3284
imp 3285 6
imp 3286 828
imp 3287 6
imp 3288 6
imp 3247 3289
imp 3290 6
imp 3291 6
all 3292
imp 3293 6
imp 3294 6
all 3295
imp 3296 6
imp 3297 6
all 3298
imp 3299 6
imp 3300 6
all 3301
imp 3302 6
imp 3227 3303
imp 3304 6
imp 3244 3305
imp 3306 6
imp 3307 2092
imp 3308 6
imp 3309 6
imp 2164 3310
imp 3311 6
imp 3312 6
imp 3238 3313
imp 3314 6
imp 3315 6
all 3316
imp 3317 6
imp 3318 6
all 3319
imp 3320 6
imp 3321 6
all 3322
imp 3323 6
imp 3324 6
all 3325
imp 3326 6
imp 3327 528
imp 3328 6
imp 3329 6
imp 193 3330
imp 3331 6
imp 3332 6
all 3333
imp 3334 6
imp 3335 6
all 3336
imp 3337 6
imp 3223 3338
all 3339
imp 3340 6
imp 3219 3341
imp 3342 6
imp 3343 6
imp 159 3344
imp 3345 6
imp 3346 6
all 3347
imp 3348 6
imp 3349 6
all 3350
imp 3351 6
= 161 3150
imp 3353 6
all 3354
imp 3355 6
+ 3155 33
= 10 3357
imp 3358 6
all 3359
imp 3360 6
imp 3361 6
imp 3356 3362
imp 3363 6
imp 1340 3310
imp 3365 6
imp 3366 6
imp 3238 3367
imp 3368 6
imp 3369 6
all 3370
imp 3371 6
imp 3372 6
all 3373
imp 3374 6
imp 3375 6
all 3376
imp 3377 6
imp 3378 6
all 3379
imp 3380 6
imp 3381 528
imp 3382 6
imp 3383 6
imp 193 3384
imp 3385 6
imp 3386 6
all 3387
imp 3388 6
imp 3389 6
all 3390
imp 3391 6
imp 3223 3392
all 3393
imp 3394 6
imp 3364 3395
imp 3396 6
imp 3397 6
imp 159 3398
imp 3399 6
imp 3400 6
all 3401
imp 3402 6
imp 3403 6
all 3404
imp 3405 6
imp 215 1497
all 3407
all 3408
= 3 224
imp 3410 6
all 3411
imp 3412 6
+ 229 0
= 10 3414
imp 3415 6
all 3416
imp 3417 6
imp 3418 6
imp 3413 3419
imp 3420 6
imp 3421 6
imp 3409 3422
imp 3423 6
imp 3424 6
imp 70 3425
imp 3426 6
imp 3427 6
all 3428
imp 3429 6
imp 3430 6
all 3431
imp 3432 6
imp 3433 528
imp 3434 6
imp 3435 6
imp 193 3436
imp 3437 6
imp 3438 6
all 3439
imp 3440 6
imp 3441 6
all 3442
imp 3443 6
imp 2210 3444
all 3445
imp 3446 6
imp 427 3447
imp 3448 6
imp 3449 6
imp 159 3450
imp 3451 6
imp 3452 6
all 3453
imp 3454 6
imp 3455 6
all 3456
imp 3457 6
* 259 117
* 3459 2
+ 30 3460
= 10 3461
imp 3462 6
imp 3458 3463
imp 3464 6
imp 3465 6
imp 3406 3466
imp 3467 6
imp 3468 6
imp 3352 3469
imp 3470 6
imp 3471 6
all 3472
imp 3473 6
imp 3474 6
all 3475
imp 3476 6
imp 3477 6
all 3478
imp 3479 6
all 3480
imp 3481 6
imp 3207 3482
imp 3483 6
imp 3484 6
all 3485
imp 3486 6
imp 3487 6
all 3488
imp 3489 6
imp 3490 6
all 3491
imp 3492 6
imp 3493 6
all 3494
imp 3495 6
imp 3496 6
all 3497
imp 3498 6
= 3 1061
imp 3500 6
all 3501
imp 3502 6
imp 3503 641
all 3504
all 3505
all 3506
= 12 3246
imp 3508 6
all 3509
imp 3510 6
imp 3511 111
all 3512
all 3513
s 2625
* 3515 30
s 3516
= 666 3517
imp 3518 6
all 3519
imp 3520 6
* 2 3517
+ 3522 20
= 10 3523
imp 3524 6
all 3525
imp 3526 6
imp 3527 6
imp 3521 3528
imp 3529 6
imp 3530 6
imp 3514 3531
imp 3532 6
imp 3533 6
imp 70 3534
imp 3535 6
imp 3536 6
all 3537
imp 3538 6
imp 3539 6
all 3540
imp 3541 6
imp 3542 880
imp 3543 6
imp 3544 6
all 3545
imp 3546 6
imp 3547 6
all 3548
imp 3549 6
imp 3550 6
all 3551
imp 3552 6
imp 3553 6
all 3554
imp 3555 6
imp 3556 6
all 3557
imp 3558 6
imp 664 3559
imp 2706 3560
all 3561
all 3562
imp 3542 943
imp 3564 6
imp 3565 6
all 3566
imp 3567 6
imp 3568 6
all 3569
imp 3570 6
imp 3571 6
all 3572
imp 3573 6
imp 3574 6
all 3575
imp 3576 6
imp 3577 6
all 3578
imp 3579 6
imp 916 3580
imp 2706 3581
all 3582
all 3583
= 12 312
imp 3585 6
all 3586
imp 3587 6
imp 3588 111
all 3589
all 3590
* 1994 30
s 3592
= 972 3593
imp 3594 6
all 3595
imp 3596 6
* 2 3593
+ 3598 258
= 10 3599
imp 3600 6
all 3601
imp 3602 6
imp 3603 6
imp 3597 3604
imp 3605 6
imp 3606 6
imp 3591 3607
imp 3608 6
imp 3609 6
imp 70 3610
imp 3611 6
imp 3612 6
all 3613
imp 3614 6
imp 3615 6
all 3616
imp 3617 6
= 1001 1061
imp 3619 6
all 3620
imp 3621 6
imp 3622 1249
all 3623
all 3624
all 3625
imp 3626 6
imp 3618 3627
imp 3628 6
imp 3629 6
imp 3584 3630
imp 3631 6
imp 3632 6
imp 3563 3633
imp 3634 6
imp 3635 6
imp 3507 3636
imp 3637 6
imp 3638 6
all 3639
imp 3640 6
imp 3641 6
all 3642
imp 3643 6
imp 3644 6
all 3645
imp 3646 6
imp 3647 6
all 3648
imp 3649 6
= 116 3593
imp 3651 6
all 3652
imp 3653 6
+ 3598 40
= 10 3655
imp 3656 6
all 3657
imp 3658 6
imp 3659 6
imp 3654 3660
imp 3661 6
= 32 1061
imp 3663 6
all 3664
imp 3665 6
= 755 2625
imp 3667 6
all 3668
imp 3669 6
= 1314 2010
imp 3670 3671
+ 2625 2
= 3673 20
imp 3674 6
all 3675
imp 3676 6
imp 3677 727
imp 3678 6
imp 3672 3679
imp 3680 6
+ 3515 2
= 3682 20
imp 3683 6
all 3684
imp 3685 6
imp 3686 289
= 760 332
v n30
s 3689
= 12 3690
imp 3691 6
all 3692
imp 3693 6
imp 3694 111
all 3695
all 3696
s 2809
* 3698 30
s 3699
= 116 3700
imp 3701 6
all 3702
imp 3703 6
* 2 3700
+ 3705 40
= 10 3706
imp 3707 6
all 3708
imp 3709 6
imp 3710 6
imp 3704 3711
imp 3712 6
imp 3713 6
imp 3697 3714
imp 3715 6
imp 3716 6
imp 70 3717
imp 3718 6
imp 3719 6
all 3720
imp 3721 6
imp 3722 6
all 3723
imp 3724 6
imp 3725 828
imp 3726 6
imp 3727 6
imp 3688 3728
imp 3729 6
imp 3730 6
all 3731
imp 3732 6
imp 3733 6
all 3734
imp 3735 6
imp 3736 6
all 3737
imp 3738 6
imp 3739 6
all 3740
imp 3741 6
imp 3670 3742
imp 3743 6
imp 3687 3744
imp 3745 6
imp 3746 2092
imp 3747 6
imp 3748 6
imp 2164 3749
imp 3750 6
imp 3751 6
imp 3681 3752
imp 3753 6
imp 3754 6
all 3755
imp 3756 6
imp 3757 6
all 3758
imp 3759 6
imp 3760 6
all 3761
imp 3762 6
imp 3763 6
all 3764
imp 3765 6
imp 3766 528
imp 3767 6
imp 3768 6
imp 193 3769
imp 3770 6
imp 3771 6
all 3772
imp 3773 6
imp 3774 6
all 3775
imp 3776 6
imp 3666 3777
all 3778
imp 3779 6
imp 3662 3780
imp 3781 6
imp 3782 6
imp 159 3783
imp 3784 6
imp 3785 6
all 3786
imp 3787 6
imp 3788 6
all 3789
imp 3790 6
= 161 3593
imp 3792 6
all 3793
imp 3794 6
+ 3598 33
= 10 3796
imp 3797 6
all 3798
imp 3799 6
imp 3800 6
imp 3795 3801
imp 3802 6
imp 1340 3749
imp 3804 6
imp 3805 6
imp 3681 3806
imp 3807 6
imp 3808 6
all 3809
imp 3810 6
imp 3811 6
all 3812
imp 3813 6
imp 3814 6
all 3815
imp 3816 6
imp 3817 6
all 3818
imp 3819 6
imp 3820 528
imp 3821 6
imp 3822 6
imp 193 3823
imp 3824 6
imp 3825 6
all 3826
imp 3827 6
imp 3828 6
all 3829
imp 3830 6
imp 3666 3831
all 3832
imp 3833 6
imp 3803 3834
imp 3835 6
imp 3836 6
imp 159 3837
imp 3838 6
imp 3839 6
all 3840
imp 3841 6
imp 3842 6
all 3843
imp 3844 6
= 12 2624
imp 3846 6
all 3847
imp 3848 6
imp 3849 1497
all 3850
all 3851
* 329 30
s 3853
= 3 3854
imp 3855 6
all 3856
imp 3857 6
* 2 3854
+ 3859 0
= 10 3860
imp 3861 6
all 3862
imp 3863 6
imp 3864 6
imp 3858 3865
imp 3866 6
imp 3867 6
imp 3852 3868
imp 3869 6
imp 3870 6
imp 70 3871
imp 3872 6
imp 3873 6
all 3874
imp 3875 6
imp 3876 6
all 3877
imp 3878 6
imp 3879 528
imp 3880 6
imp 3881 6
imp 193 3882
imp 3883 6
imp 3884 6
all 3885
imp 3886 6
imp 3887 6
all 3888
imp 3889 6
imp 2210 3890
all 3891
imp 3892 6
imp 427 3893
imp 3894 6
imp 3895 6
imp 159 3896
imp 3897 6
imp 3898 6
all 3899
imp 3900 6
imp 3901 6
all 3902
imp 3903 6
* 973 117
* 3905 2
+ 30 3906
= 10 3907
imp 3908 6
imp 3904 3909
imp 3910 6
imp 3911 6
imp 3845 3912
imp 3913 6
imp 3914 6
imp 3791 3915
imp 3916 6
imp 3917 6
all 3918
imp 3919 6
imp 3920 6
all 3921
imp 3922 6
imp 3923 6
all 3924
imp 3925 6
all 3926
imp 3927 6
imp 3650 3928
imp 3929 6
imp 3930 6
all 3931
imp 3932 6
imp 3933 6
all 3934
imp 3935 6
imp 3936 6
all 3937
imp 3938 6
imp 3939 6
all 3940
imp 3941 6
imp 3942 6
all 3943
imp 3944 6
= 3 312
imp 3946 6
all 3947
imp 3948 6
imp 3949 641
all 3950
all 3951
all 3952
= 666 344
imp 3954 6
all 3955
imp 3956 6
+ 349 20
= 10 3958
imp 3959 6
all 3960
imp 3961 6
imp 3962 6
imp 3957 3963
imp 3964 6
imp 3965 6
imp 339 3966
imp 3967 6
imp 3968 6
imp 70 3969
imp 3970 6
imp 3971 6
all 3972
imp 3973 6
imp 3974 6
all 3975
imp 3976 6
imp 3977 880
imp 3978 6
imp 3979 6
all 3980
imp 3981 6
imp 3982 6
all 3983
imp 3984 6
imp 3985 6
all 3986
imp 3987 6
imp 3988 6
all 3989
imp 3990 6
imp 3991 6
all 3992
imp 3993 6
imp 664 3994
imp 3144 3995
all 3996
all 3997
imp 3977 943
imp 3999 6
imp 4000 6
all 4001
imp 4002 6
imp 4003 6
all 4004
imp 4005 6
imp 4006 6
all 4007
imp 4008 6
imp 4009 6
all 4010
imp 4011 6
imp 4012 6
all 4013
imp 4014 6
imp 916 4015
imp 3144 4016
all 4017
all 4018
= 12 2001
imp 4020 6
all 4021
imp 4022 6
imp 4023 111
all 4024
all 4025
s 1061
* 4027 30
s 4028
= 972 4029
imp 4030 6
all 4031
imp 4032 6
* 2 4029
+ 4034 258
= 10 4035
imp 4036 6
all 4037
imp 4038 6
imp 4039 6
imp 4033 4040
imp 4041 6
imp 4042 6
imp 4026 4043
imp 4044 6
imp 4045 6
imp 70 4046
imp 4047 6
imp 4048 6
all 4049
imp 4050 6
imp 4051 6
all 4052
imp 4053 6
= 1001 312
imp 4055 6
all 4056
imp 4057 6
imp 4058 1249
all 4059
all 4060
all 4061
imp 4062 6
imp 4054 4063
imp 4064 6
imp 4065 6
imp 4019 4066
imp 4067 6
imp 4068 6
imp 3998 4069
imp 4070 6
imp 4071 6
imp 3953 4072
imp 4073 6
imp 4074 6
all 4075
imp 4076 6
imp 4077 6
all 4078
imp 4079 6
imp 4080 6
all 4081
imp 4082 6
imp 4083 6
all 4084
imp 4085 6
= 116 4029
imp 4087 6
all 4088
imp 4089 6
+ 4034 40
= 10 4091
imp 4092 6
all 4093
imp 4094 6
imp 4095 6
imp 4090 4096
imp 4097 6
= 32 312
imp 4099 6
all 4100
imp 4101 6
= 755 341
imp 4103 6
all 4104
imp 4105 6
= 1314 2625
imp 4106 4107
+ 341 2
= 4109 20
imp 4110 6
all 4111
imp 4112 6
imp 4113 727
imp 4114 6
imp 4108 4115
imp 4116 6
+ 342 2
= 4118 20
imp 4119 6
all 4120
imp 4121 6
imp 4122 289
= 760 2818
v n31
s 4125
= 12 4126
imp 4127 6
all 4128
imp 4129 6
imp 4130 111
all 4131
all 4132
s 3249
* 4134 30
s 4135
= 116 4136
imp 4137 6
all 4138
imp 4139 6
* 2 4136
+ 4141 40
= 10 4142
imp 4143 6
all 4144
imp 4145 6
imp 4146 6
imp 4140 4147
imp 4148 6
imp 4149 6
imp 4133 4150
imp 4151 6
imp 4152 6
imp 70 4153
imp 4154 6
imp 4155 6
all 4156
imp 4157 6
imp 4158 6
all 4159
imp 4160 6
imp 4161 828
imp 4162 6
imp 4163 6
imp 4124 4164
imp 4165 6
imp 4166 6
all 4167
imp 4168 6
imp 4169 6
all 4170
imp 4171 6
imp 4172 6
all 4173
imp 4174 6
imp 4175 6
all 4176
imp 4177 6
imp 4106 4178
imp 4179 6
imp 4123 4180
imp 4181 6
imp 4182 2092
imp 4183 6
imp 4184 6
imp 2164 4185
imp 4186 6
imp 4187 6
imp 4117 4188
imp 4189 6
imp 4190 6
all 4191
imp 4192 6
imp 4193 6
all 4194
imp 4195 6
imp 4196 6
all 4197
imp 4198 6
imp 4199 6
all 4200
imp 4201 6
imp 4202 528
imp 4203 6
imp 4204 6
imp 193 4205
imp 4206 6
imp 4207 6
all 4208
imp 4209 6
imp 4210 6
all 4211
imp 4212 6
imp 4102 4213
all 4214
imp 4215 6
imp 4098 4216
imp 4217 6
imp 4218 6
imp 159 4219
imp 4220 6
imp 4221 6
all 4222
imp 4223 6
imp 4224 6
all 4225
imp 4226 6
= 161 4029
imp 4228 6
all 4229
imp 4230 6
+ 4034 33
= 10 4232
imp 4233 6
all 4234
imp 4235 6
imp 4236 6
imp 4231 4237
imp 4238 6
imp 1340 4185
imp 4240 6
imp 4241 6
imp 4117 4242
imp 4243 6
imp 4244 6
all 4245
imp 4246 6
imp 4247 6
all 4248
imp 4249 6
imp 4250 6
all 4251
imp 4252 6
imp 4253 6
all 4254
imp 4255 6
imp 4256 528
imp 4257 6
imp 4258 6
imp 193 4259
imp 4260 6
imp 4261 6
all 4262
imp 4263 6
imp 4264 6
all 4265
imp 4266 6
imp 4102 4267
all 4268
imp 4269 6
imp 4239 4270
imp 4271 6
imp 4272 6
imp 159 4273
imp 4274 6
imp 4275 6
all 4276
imp 4277 6
imp 4278 6
all 4279
imp 4280 6
= 12 340
imp 4282 6
all 4283
imp 4284 6
imp 4285 1497
all 4286
all 4287
* 2010 30
s 4289
= 3 4290
imp 4291 6
all 4292
imp 4293 6
* 2 4290
+ 4295 0
= 10 4296
imp 4297 6
all 4298
imp 4299 6
imp 4300 6
imp 4294 4301
imp 4302 6
imp 4303 6
imp 4288 4304
imp 4305 6
imp 4306 6
imp 70 4307
imp 4308 6
imp 4309 6
all 4310
imp 4311 6
imp 4312 6
all 4313
imp 4314 6
imp 4315 528
imp 4316 6
imp 4317 6
imp 193 4318
imp 4319 6
imp 4320 6
all 4321
imp 4322 6
imp 4323 6
all 4324
imp 4325 6
imp 2210 4326
all 4327
imp 4328 6
imp 427 4329
imp 4330 6
imp 4331 6
imp 159 4332
imp 4333 6
imp 4334 6
all 4335
imp 4336 6
imp 4337 6
all 4338
imp 4339 6
* 250 117
* 4341 2
+ 30 4342
= 10 4343
imp 4344 6
imp 4340 4345
imp 4346 6
imp 4347 6
imp 4281 4348
imp 4349 6
imp 4350 6
imp 4227 4351
imp 4352 6
imp 4353 6
all 4354
imp 4355 6
imp 4356 6
all 4357
imp 4358 6
imp 4359 6
all 4360
imp 4361 6
all 4362
imp 4363 6
imp 4086 4364
imp 4365 6
imp 4366 6
all 4367
imp 4368 6
imp 4369 6
all 4370
imp 4371 6
imp 4372 6
all 4373
imp 4374 6
imp 4375 6
all 4376
imp 4377 6
imp 4378 6
all 4379
imp 4380 6
= 3 2001
imp 4382 6
all 4383
imp 4384 6
imp 4385 641
all 4386
all 4387
all 4388
= 12 2818
imp 4390 6
all 4391
imp 4392 6
imp 4393 111
all 4394
all 4395
s 3246
* 4397 30
s 4398
= 666 4399
imp 4400 6
all 4401
imp 4402 6
* 2 4399
+ 4404 20
= 10 4405
imp 4406 6
all 4407
imp 4408 6
imp 4409 6
imp 4403 4410
imp 4411 6
imp 4412 6
imp 4396 4413
imp 4414 6
imp 4415 6
imp 70 4416
imp 4417 6
imp 4418 6
all 4419
imp 4420 6
imp 4421 6
all 4422
imp 4423 6
imp 4424 880
imp 4425 6
imp 4426 6
all 4427
imp 4428 6
imp 4429 6
all 4430
imp 4431 6
imp 4432 6
all 4433
imp 4434 6
imp 4435 6
all 4436
imp 4437 6
imp 4438 6
all 4439
imp 4440 6
imp 664 4441
imp 3588 4442
all 4443
all 4444
imp 4424 943
imp 4446 6
imp 4447 6
all 4448
imp 4449 6
imp 4450 6
all 4451
imp 4452 6
imp 4453 6
all 4454
imp 4455 6
imp 4456 6
all 4457
imp 4458 6
imp 4459 6
all 4460
imp 4461 6
imp 916 4462
imp 3588 4463
all 4464
all 4465
= 12 222
imp 4467 6
all 4468
imp 4469 6
imp 4470 111
all 4471
all 4472
* 313 30
s 4474
= 972 4475
imp 4476 6
all 4477
imp 4478 6
* 2 4475
+ 4480 258
= 10 4481
imp 4482 6
all 4483
imp 4484 6
imp 4485 6
imp 4479 4486
imp 4487 6
imp 4488 6
imp 4473 4489
imp 4490 6
imp 4491 6
imp 70 4492
imp 4493 6
imp 4494 6
all 4495
imp 4496 6
imp 4497 6
all 4498
imp 4499 6
= 1001 2001
imp 4501 6
all 4502
imp 4503 6
imp 4504 1249
all 4505
all 4506
all 4507
imp 4508 6
imp 4500 4509
imp 4510 6
imp 4511 6
imp 4466 4512
imp 4513 6
imp 4514 6
imp 4445 4515
imp 4516 6
imp 4517 6
imp 4389 4518
imp 4519 6
imp 4520 6
all 4521
imp 4522 6
imp 4523 6
all 4524
imp 4525 6
imp 4526 6
all 4527
imp 4528 6
imp 4529 6
all 4530
imp 4531 6
= 116 4475
imp 4533 6
all 4534
imp 4535 6
+ 4480 40
= 10 4537
imp 4538 6
all 4539
imp 4540 6
imp 4541 6
imp 4536 4542
imp 4543 6
= 32 2001
imp 4545 6
all 4546
imp 4547 6
= 755 3246
imp 4549 6
all 4550
imp 4551 6
= 1314 341
imp 4552 4553
+ 3246 2
= 4555 20
imp 4556 6
all 4557
imp 4558 6
imp 4559 727
imp 4560 6
imp 4554 4561
imp 4562 6
+ 4397 2
= 4564 20
imp 4565 6
all 4566
imp 4567 6
imp 4568 289
= 760 3258
v n32
s 4571
= 12 4572
imp 4573 6
all 4574
imp 4575 6
imp 4576 111
all 4577
all 4578
s 3690
* 4580 30
s 4581
= 116 4582
imp 4583 6
all 4584
imp 4585 6
* 2 4582
+ 4587 40
= 10 4588
imp 4589 6
all 4590
imp 4591 6
imp 4592 6
imp 4586 4593
imp 4594 6
imp 4595 6
imp 4579 4596
imp 4597 6
imp 4598 6
imp 70 4599
imp 4600 6
imp 4601 6
all 4602
imp 4603 6
imp 4604 6
all 4605
imp 4606 6
imp 4607 828
imp 4608 6
imp 4609 6
imp 4570 4610
imp 4611 6
imp 4612 6
all 4613
imp 4614 6
imp 4615 6
all 4616
imp 4617 6
imp 4618 6
all 4619
imp 4620 6
imp 4621 6
all 4622
imp 4623 6
imp 4552 4624
imp 4625 6
imp 4569 4626
imp 4627 6
imp 4628 2092
imp 4629 6
imp 4630 6
imp 2164 4631
imp 4632 6
imp 4633 6
imp 4563 4634
imp 4635 6
imp 4636 6
all 4637
imp 4638 6
imp 4639 6
all 4640
imp 4641 6
imp 4642 6
all 4643
imp 4644 6
imp 4645 6
all 4646
imp 4647 6
imp 4648 528
imp 4649 6
imp 4650 6
imp 193 4651
imp 4652 6
imp 4653 6
all 4654
imp 4655 6
imp 4656 6
all 4657
imp 4658 6
imp 4548 4659
all 4660
imp 4661 6
imp 4544 4662
imp 4663 6
imp 4664 6
imp 159 4665
imp 4666 6
imp 4667 6
all 4668
imp 4669 6
imp 4670 6
all 4671
imp 4672 6
= 161 4475
imp 4674 6
all 4675
imp 4676 6
+ 4480 33
= 10 4678
imp 4679 6
all 4680
imp 4681 6
imp 4682 6
imp 4677 4683
imp 4684 6
imp 1340 4631
imp 4686 6
imp 4687 6
imp 4563 4688
imp 4689 6
imp 4690 6
all 4691
imp 4692 6
imp 4693 6
all 4694
imp 4695 6
imp 4696 6
all 4697
imp 4698 6
imp 4699 6
all 4700
imp 4701 6
imp 4702 528
imp 4703 6
imp 4704 6
imp 193 4705
imp 4706 6
imp 4707 6
all 4708
imp 4709 6
imp 4710 6
all 4711
imp 4712 6
imp 4548 4713
all 4714
imp 4715 6
imp 4685 4716
imp 4717 6
imp 4718 6
imp 159 4719
imp 4720 6
imp 4721 6
all 4722
imp 4723 6
imp 4724 6
all 4725
imp 4726 6
= 12 3245
imp 4728 6
all 4729
imp 4730 6
imp 4731 1497
all 4732
all 4733
* 2625 30
s 4735
= 3 4736
imp 4737 6
all 4738
imp 4739 6
* 2 4736
+ 4741 0
= 10 4742
imp 4743 6
all 4744
imp 4745 6
imp 4746 6
imp 4740 4747
imp 4748 6
imp 4749 6
imp 4734 4750
imp 4751 6
imp 4752 6
imp 70 4753
imp 4754 6
imp 4755 6
all 4756
imp 4757 6
imp 4758 6
all 4759
imp 4760 6
imp 4761 528
imp 4762 6
imp 4763 6
imp 193 4764
imp 4765 6
imp 4766 6
all 4767
imp 4768 6
imp 4769 6
all 4770
imp 4771 6
imp 2210 4772
all 4773
imp 4774 6
imp 427 4775
imp 4776 6
imp 4777 6
imp 159 4778
imp 4779 6
imp 4780 6
all 4781
imp 4782 6
imp 4783 6
all 4784
imp 4785 6
* 1982 117
* 4787 2
+ 30 4788
= 10 4789
imp 4790 6
imp 4786 4791
imp 4792 6
imp 4793 6
imp 4727 4794
imp 4795 6
imp 4796 6
imp 4673 4797
imp 4798 6
imp 4799 6
all 4800
imp 4801 6
imp 4802 6
all 4803
imp 4804 6
imp 4805 6
all 4806
imp 4807 6
all 4808
imp 4809 6
imp 4532 4810
imp 4811 6
imp 4812 6
all 4813
imp 4814 6
imp 4815 6
all 4816
imp 4817 6
imp 4818 6
all 4819
imp 4820 6
imp 4821 6
all 4822
imp 4823 6
imp 4824 6
all 4825
imp 4826 6
= 1985 4029
imp 4828 6
all 4829
imp 4830 6
+ 4034 377
= 10 4832
imp 4833 6
all 4834
imp 4835 6
imp 4836 6
imp 4831 4837
imp 4838 6
imp 4839 6
imp 4026 4840
imp 4841 6
imp 4842 6
imp 70 4843
imp 4844 6
imp 4845 6
all 4846
imp 4847 6
imp 4848 6
all 4849
imp 4850 6
* 10 377
+ 2 4852
= 30 4853
imp 1244 4854
imp 1184 4855
imp 4058 4856
all 4857
all 4858
all 4859
imp 4860 6
imp 4851 4861
imp 4862 6
imp 4863 6
imp 4019 4864
imp 4865 6
imp 4866 6
imp 3998 4867
imp 4868 6
imp 4869 6
imp 3953 4870
imp 4871 6
imp 4872 6
all 4873
imp 4874 6
imp 4875 6
all 4876
imp 4877 6
imp 4878 6
all 4879
imp 4880 6
imp 4881 6
all 4882
imp 4883 6
* 250 326
* 4885 2
+ 30 4886
= 10 4887
imp 4888 6
imp 4340 4889
imp 4890 6
imp 4891 6
imp 4281 4892
imp 4893 6
imp 4894 6
imp 4227 4895
imp 4896 6
imp 4897 6
all 4898
imp 4899 6
imp 4900 6
all 4901
imp 4902 6
imp 4903 6
all 4904
imp 4905 6
all 4906
imp 4907 6
imp 4884 4908
imp 4909 6
imp 4910 6
all 4911
imp 4912 6
imp 4913 6
all 4914
imp 4915 6
imp 4916 6
all 4917
imp 4918 6
imp 4919 6
all 4920
imp 4921 6
spec 4825 33 2613
= 4 657
imp 4924 6
all 4925
imp 4926 6
imp 4927 6
imp 655 4928
imp 4929 6
imp 4930 3559
imp 2706 4931
all 4932
all 4933
+ 1982 2
= 4935 3593
imp 4936 6
all 4937
imp 4938 6
+ 3598 566
= 10 4940
imp 4941 6
all 4942
imp 4943 6
imp 4944 6
imp 4939 4945
imp 4946 6
imp 4947 6
imp 3591 4948
imp 4949 6
imp 4950 6
imp 70 4951
imp 4952 6
imp 4953 6
all 4954
imp 4955 6
imp 4956 6
all 4957
imp 4958 6
= 211 1033
imp 4960 6
all 4961
imp 4962 6
imp 4963 6
imp 1030 4964
imp 4965 6
imp 4966 1151
imp 4967 6
imp 4968 6
all 4969
imp 4970 6
imp 4971 6
all 4972
imp 4973 6
imp 4974 528
imp 4975 6
imp 4976 6
imp 193 4977
imp 4978 6
imp 4979 6
all 4980
imp 4981 6
imp 4982 6
all 4983
imp 4984 6
imp 1024 4985
all 4986
imp 4987 6
imp 1020 4988
imp 4989 6
imp 4990 6
imp 159 4991
imp 4992 6
imp 4993 6
all 4994
imp 4995 6
imp 4996 6
all 4997
imp 4998 6
* 10 566
+ 2 5000
= 30 5001
imp 1244 5002
imp 4999 5003
imp 3622 5004
all 5005
all 5006
all 5007
imp 5008 6
imp 4959 5009
imp 5010 6
imp 5011 6
imp 3584 5012
imp 5013 6
imp 5014 6
imp 4934 5015
imp 5016 6
imp 5017 6
imp 3507 5018
imp 5019 6
imp 5020 6
all 5021
imp 5022 6
imp 5023 6
all 5024
imp 5025 6
imp 5026 6
all 5027
imp 5028 6
imp 5029 6
all 5030
imp 5031 6
= 328 2157
imp 5033 6
all 5034
imp 5035 6
imp 5036 6
imp 2155 5037
imp 5038 6
imp 5039 3749
imp 5040 6
imp 5041 6
imp 3681 5042
imp 5043 6
imp 5044 6
all 5045
imp 5046 6
imp 5047 6
all 5048
imp 5049 6
imp 5050 6
all 5051
imp 5052 6
imp 5053 6
all 5054
imp 5055 6
imp 5056 528
imp 5057 6
imp 5058 6
imp 193 5059
imp 5060 6
imp 5061 6
all 5062
imp 5063 6
imp 5064 6
all 5065
imp 5066 6
imp 3666 5067
all 5068
imp 5069 6
imp 3662 5070
imp 5071 6
imp 5072 6
imp 159 5073
imp 5074 6
imp 5075 6
all 5076
imp 5077 6
imp 5078 6
all 5079
imp 5080 6
* 973 258
* 5082 2
+ 30 5083
= 10 5084
imp 5085 6
imp 3904 5086
imp 5087 6
imp 5088 6
imp 3845 5089
imp 5090 6
imp 5091 6
imp 5081 5092
imp 5093 6
imp 5094 6
all 5095
imp 5096 6
imp 5097 6
all 5098
imp 5099 6
imp 5100 6
all 5101
imp 5102 6
all 5103
imp 5104 6
imp 5032 5105
imp 5106 6
imp 5107 6
all 5108
imp 5109 6
imp 5110 6
all 5111
imp 5112 6
imp 5113 6
all 5114
imp 5115 6
spec 4920 0 2613
* 11 258
s 5118
= 32 5119
imp 5120 6
all 5121
imp 5122 6
* 2 5119
+ 5124 30
= 326 5125
imp 5126 6
all 5127
imp 5128 6
imp 5129 6
imp 5123 5130
imp 5131 6
imp 5132 3115
imp 2534 5133
all 5134
all 5135
= 1341 3150
imp 5137 6
all 5138
imp 5139 6
+ 3155 4
= 10 5141
imp 5142 6
all 5143
imp 5144 6
imp 5145 6
imp 5140 5146
imp 5147 6
imp 5148 6
imp 3147 5149
imp 5150 6
imp 5151 6
imp 70 5152
imp 5153 6
imp 5154 6
all 5155
imp 5156 6
imp 5157 6
all 5158
imp 5159 6
* 115 221
s 5161
= 12 5162
imp 5163 6
all 5164
imp 5165 6
* 2 5162
+ 5167 10
= 328 5168
imp 5169 6
all 5170
imp 5171 6
imp 5172 6
imp 5166 5173
imp 5174 6
imp 5175 1151
imp 5176 6
imp 5177 6
all 5178
imp 5179 6
imp 5180 6
all 5181
imp 5182 6
imp 5183 528
imp 5184 6
imp 5185 6
imp 193 5186
imp 5187 6
imp 5188 6
all 5189
imp 5190 6
imp 5191 6
all 5192
imp 5193 6
imp 1024 5194
all 5195
imp 5196 6
imp 1020 5197
imp 5198 6
imp 5199 6
imp 159 5200
imp 5201 6
imp 5202 6
all 5203
imp 5204 6
imp 5205 6
all 5206
imp 5207 6
* 10 4
+ 2 5209
= 30 5210
imp 1244 5211
imp 5208 5212
imp 3179 5213
all 5214
all 5215
all 5216
imp 5217 6
imp 5160 5218
imp 5219 6
imp 5220 6
imp 3140 5221
imp 5222 6
imp 5223 6
imp 5136 5224
imp 5225 6
imp 5226 6
imp 3074 5227
imp 5228 6
imp 5229 6
all 5230
imp 5231 6
imp 5232 6
all 5233
imp 5234 6
imp 5235 6
all 5236
imp 5237 6
imp 5238 6
all 5239
imp 5240 6
imp 1740 3310
imp 5242 6
imp 5243 6
imp 3238 5244
imp 5245 6
imp 5246 6
all 5247
imp 5248 6
imp 5249 6
all 5250
imp 5251 6
imp 5252 6
all 5253
imp 5254 6
imp 5255 6
all 5256
imp 5257 6
imp 5258 528
imp 5259 6
imp 5260 6
imp 193 5261
imp 5262 6
imp 5263 6
all 5264
imp 5265 6
imp 5266 6
all 5267
imp 5268 6
imp 3223 5269
all 5270
imp 5271 6
imp 3219 5272
imp 5273 6
imp 5274 6
imp 159 5275
imp 5276 6
imp 5277 6
all 5278
imp 5279 6
imp 5280 6
all 5281
imp 5282 6
* 259 71
* 5284 2
+ 30 5285
= 10 5286
imp 5287 6
imp 3458 5288
imp 5289 6
imp 5290 6
imp 3406 5291
imp 5292 6
imp 5293 6
imp 5283 5294
imp 5295 6
imp 5296 6
all 5297
imp 5298 6
imp 5299 6
all 5300
imp 5301 6
imp 5302 6
all 5303
imp 5304 6
all 5305
imp 5306 6
imp 5241 5307
imp 5308 6
imp 5309 6
all 5310
imp 5311 6
imp 5312 6
all 5313
imp 5314 6
spec 5114 10 2613
* 11 71
s 5317
= 32 5318
imp 5319 6
all 5320
imp 5321 6
* 2 5318
+ 5323 30
= 258 5324
imp 5325 6
all 5326
imp 5327 6
imp 5328 6
imp 5322 5329
imp 5330 6
imp 5331 2677
imp 254 5332
all 5333
all 5334
= 177 909
imp 5336 6
all 5337
imp 5338 6
imp 5339 6
imp 907 5340
imp 5341 6
imp 5342 2698
imp 254 5343
all 5344
all 5345
+ 973 2
= 5347 2712
imp 5348 6
all 5349
imp 5350 6
+ 2717 326
= 10 5352
imp 5353 6
all 5354
imp 5355 6
imp 5356 6
imp 5351 5357
imp 5358 6
imp 5359 6
imp 2709 5360
imp 5361 6
imp 5362 6
imp 70 5363
imp 5364 6
imp 5365 6
all 5366
imp 5367 6
imp 5368 6
all 5369
imp 5370 6
* 115 1031
s 5372
= 12 5373
imp 5374 6
all 5375
imp 5376 6
* 2 5373
+ 5378 10
= 221 5379
imp 5380 6
all 5381
imp 5382 6
imp 5383 6
imp 5377 5384
imp 5385 6
imp 5386 1151
imp 5387 6
imp 5388 6
all 5389
imp 5390 6
imp 5391 6
all 5392
imp 5393 6
imp 5394 528
imp 5395 6
imp 5396 6
imp 193 5397
imp 5398 6
imp 5399 6
all 5400
imp 5401 6
imp 5402 6
all 5403
imp 5404 6
imp 1024 5405
all 5406
imp 5407 6
imp 1020 5408
imp 5409 6
imp 5410 6
imp 159 5411
imp 5412 6
imp 5413 6
all 5414
imp 5415 6
imp 5416 6
all 5417
imp 5418 6
= 201 1204
imp 5420 6
all 5421
imp 5422 6
imp 5423 6
imp 1202 5424
imp 5425 6
imp 5426 1151
imp 5427 6
imp 5428 6
all 5429
imp 5430 6
imp 5431 6
all 5432
imp 5433 6
imp 5434 528
imp 5435 6
imp 5436 6
imp 193 5437
imp 5438 6
imp 5439 6
all 5440
imp 5441 6
imp 5442 6
all 5443
imp 5444 6
imp 1024 5445
all 5446
imp 5447 6
imp 1196 5448
imp 5449 6
imp 5450 6
imp 159 5451
imp 5452 6
imp 5453 6
all 5454
imp 5455 6
imp 5456 6
all 5457
imp 5458 6
* 10 326
+ 2 5460
= 30 5461
imp 5459 5462
imp 5419 5463
imp 2741 5464
all 5465
all 5466
all 5467
imp 5468 6
imp 5371 5469
imp 5470 6
imp 5471 6
imp 5346 5472
imp 5473 6
imp 5474 6
imp 5335 5475
imp 5476 6
imp 5477 6
imp 2623 5478
imp 5479 6
imp 5480 6
all 5481
imp 5482 6
imp 5483 6
all 5484
imp 5485 6
imp 5486 6
all 5487
imp 5488 6
imp 5489 6
all 5490
imp 5491 6
* 665 201
s 5493
= 3 5494
imp 5495 6
all 5496
imp 5497 6
* 2 5494
+ 5499 0
= 1031 5500
imp 5501 6
all 5502
imp 5503 6
imp 5504 6
imp 5498 5505
imp 5506 6
imp 5507 2870
imp 5508 6
imp 5509 6
imp 2800 5510
imp 5511 6
imp 5512 6
all 5513
imp 5514 6
imp 5515 6
all 5516
imp 5517 6
imp 5518 6
all 5519
imp 5520 6
imp 5521 6
all 5522
imp 5523 6
imp 5524 528
imp 5525 6
imp 5526 6
imp 193 5527
imp 5528 6
imp 5529 6
all 5530
imp 5531 6
imp 5532 6
all 5533
imp 5534 6
imp 2785 5535
all 5536
imp 5537 6
imp 2781 5538
imp 5539 6
imp 5540 6
imp 159 5541
imp 5542 6
imp 5543 6
all 5544
imp 5545 6
imp 5546 6
all 5547
imp 5548 6
= 194 1333
imp 5550 6
all 5551
imp 5552 6
imp 5553 6
imp 1331 5554
imp 5555 6
imp 5556 2870
imp 5557 6
imp 5558 6
imp 2800 5559
imp 5560 6
imp 5561 6
all 5562
imp 5563 6
imp 5564 6
all 5565
imp 5566 6
imp 5567 6
all 5568
imp 5569 6
imp 5570 6
all 5571
imp 5572 6
imp 5573 528
imp 5574 6
imp 5575 6
imp 193 5576
imp 5577 6
imp 5578 6
all 5579
imp 5580 6
imp 5581 6
all 5582
imp 5583 6
imp 2785 5584
all 5585
imp 5586 6
imp 2924 5587
imp 5588 6
imp 5589 6
imp 159 5590
imp 5591 6
imp 5592 6
all 5593
imp 5594 6
imp 5595 6
all 5596
imp 5597 6
* 72 177
* 5599 2
+ 30 5600
= 10 5601
imp 5602 6
imp 3025 5603
imp 5604 6
imp 5605 6
imp 5598 5606
imp 5607 6
imp 5608 6
imp 5549 5609
imp 5610 6
imp 5611 6
all 5612
imp 5613 6
imp 5614 6
all 5615
imp 5616 6
imp 5617 6
all 5618
imp 5619 6
all 5620
imp 5621 6
imp 5492 5622
imp 5623 6
imp 5624 6
all 5625
imp 5626 6
spec 5313 30 2613
= 116 2540
imp 5629 6
all 5630
imp 5631 6
+ 2545 40
= 10 5633
imp 5634 6
all 5635
imp 5636 6
imp 5637 6
imp 5632 5638
imp 5639 6
= 32 250
imp 5641 6
all 5642
imp 5643 6
= 755 222
imp 5645 6
all 5646
imp 5647 6
= 1314 2001
imp 5648 5649
+ 222 2
= 5651 20
imp 5652 6
all 5653
imp 5654 6
imp 5655 727
imp 5656 6
imp 5650 5657
imp 5658 6
+ 2461 2
= 5660 20
imp 5661 6
all 5662
imp 5663 6
imp 5664 289
= 760 2625
= 12 3258
imp 5667 6
all 5668
imp 5669 6
imp 5670 111
all 5671
all 5672
s 332
* 5674 30
s 5675
= 116 5676
imp 5677 6
all 5678
imp 5679 6
* 2 5676
+ 5681 40
= 10 5682
imp 5683 6
all 5684
imp 5685 6
imp 5686 6
imp 5680 5687
imp 5688 6
imp 5689 6
imp 5673 5690
imp 5691 6
imp 5692 6
imp 70 5693
imp 5694 6
imp 5695 6
all 5696
imp 5697 6
imp 5698 6
all 5699
imp 5700 6
imp 5701 828
imp 5702 6
imp 5703 6
imp 5666 5704
imp 5705 6
imp 5706 6
all 5707
imp 5708 6
imp 5709 6
all 5710
imp 5711 6
imp 5712 6
all 5713
imp 5714 6
imp 5715 6
all 5716
imp 5717 6
imp 5648 5718
imp 5719 6
imp 5665 5720
imp 5721 6
imp 5722 2092
imp 5723 6
imp 5724 6
imp 2164 5725
imp 5726 6
imp 5727 6
imp 5659 5728
imp 5729 6
imp 5730 6
all 5731
imp 5732 6
imp 5733 6
all 5734
imp 5735 6
imp 5736 6
all 5737
imp 5738 6
imp 5739 6
all 5740
imp 5741 6
imp 5742 528
imp 5743 6
imp 5744 6
imp 193 5745
imp 5746 6
imp 5747 6
all 5748
imp 5749 6
imp 5750 6
all 5751
imp 5752 6
imp 5644 5753
all 5754
imp 5755 6
imp 5640 5756
imp 5757 6
imp 5758 6
imp 159 5759
imp 5760 6
imp 5761 6
all 5762
imp 5763 6
imp 5764 6
all 5765
imp 5766 6
= 161 2540
imp 5768 6
all 5769
imp 5770 6
+ 2545 33
= 10 5772
imp 5773 6
all 5774
imp 5775 6
imp 5776 6
imp 5771 5777
imp 5778 6
imp 1340 5725
imp 5780 6
imp 5781 6
imp 5659 5782
imp 5783 6
imp 5784 6
all 5785
imp 5786 6
imp 5787 6
all 5788
imp 5789 6
imp 5790 6
all 5791
imp 5792 6
imp 5793 6
all 5794
imp 5795 6
imp 5796 528
imp 5797 6
imp 5798 6
imp 193 5799
imp 5800 6
imp 5801 6
all 5802
imp 5803 6
imp 5804 6
all 5805
imp 5806 6
imp 5644 5807
all 5808
imp 5809 6
imp 5779 5810
imp 5811 6
imp 5812 6
imp 159 5813
imp 5814 6
imp 5815 6
all 5816
imp 5817 6
imp 5818 6
all 5819
imp 5820 6
= 12 221
imp 5822 6
all 5823
imp 5824 6
imp 5825 1497
all 5826
all 5827
* 312 30
s 5829
= 3 5830
imp 5831 6
all 5832
imp 5833 6
* 2 5830
+ 5835 0
= 10 5836
imp 5837 6
all 5838
imp 5839 6
imp 5840 6
imp 5834 5841
imp 5842 6
imp 5843 6
imp 5828 5844
imp 5845 6
imp 5846 6
imp 70 5847
imp 5848 6
imp 5849 6
all 5850
imp 5851 6
imp 5852 6
all 5853
imp 5854 6
imp 5855 528
imp 5856 6
imp 5857 6
imp 193 5858
imp 5859 6
imp 5860 6
all 5861
imp 5862 6
imp 5863 6
all 5864
imp 5865 6
imp 2210 5866
all 5867
imp 5868 6
imp 427 5869
imp 5870 6
imp 5871 6
imp 159 5872
imp 5873 6
imp 5874 6
all 5875
imp 5876 6
imp 5877 6
all 5878
imp 5879 6
* 698 117
* 5881 2
+ 30 5882
= 10 5883
imp 5884 6
imp 5880 5885
imp 5886 6
imp 5887 6
imp 5821 5888
imp 5889 6
imp 5890 6
imp 5767 5891
imp 5892 6
imp 5893 6
all 5894
imp 5895 6
imp 5896 6
all 5897
imp 5898 6
imp 5899 6
all 5900
imp 5901 6
all 5902
imp 5903 6
imp 2597 5904
imp 5905 6
spec 5625 2 2613
mp 2597 2613 2613
= 3 1561
imp 5909 6
all 5910
imp 5911 6
+ 1566 0
= 10 5913
imp 5914 6
all 5915
imp 5916 6
imp 5917 6
imp 5912 5918
imp 5919 6
* 30 377
s 5921
+ 5922 2
= 5923 97
imp 5924 6
all 5925
imp 5926 6
+ 102 5921
= 33 5928
imp 5929 6
all 5930
imp 5931 6
imp 5932 6
imp 5927 5933
imp 5934 6
imp 91 5935
imp 409 5936
all 5937
all 5938
imp 5939 428
imp 5940 6
imp 5941 6
imp 70 5942
imp 5943 6
imp 5944 6
all 5945
imp 5946 6
imp 5947 6
all 5948
imp 5949 6
imp 5950 1424
imp 5951 6
imp 5952 6
imp 1635 5953
imp 5954 6
imp 5955 6
imp 1340 5956
imp 5957 6
imp 5958 6
imp 1593 5959
imp 5960 6
imp 5961 6
all 5962
imp 5963 6
imp 5964 6
all 5965
imp 5966 6
imp 5967 6
all 5968
imp 5969 6
imp 5970 6
all 5971
imp 5972 6
imp 5973 528
imp 5974 6
imp 5975 6
imp 193 5976
imp 5977 6
imp 5978 6
all 5979
imp 5980 6
imp 5981 6
all 5982
imp 5983 6
imp 1578 5984
all 5985
imp 5986 6
imp 5920 5987
imp 5988 6
imp 5989 6
imp 159 5990
imp 5991 6
imp 5992 6
all 5993
imp 5994 6
imp 5995 6
all 5996
imp 5997 6
imp 5998 6
all 5999
= 755 2001
imp 6001 6
all 6002
imp 6003 6
= 1314 312
imp 6004 6005
+ 2001 2
= 6007 20
imp 6008 6
all 6009
imp 6010 6
imp 6011 727
imp 6012 6
imp 6006 6013
imp 6014 6
* 665 377
s 6016
= 3 6017
imp 6018 6
all 6019
imp 6020 6
* 2 6017
+ 6022 0
= 194 6023
imp 6024 6
all 6025
imp 6026 6
imp 6027 6
imp 6021 6028
imp 6029 6
s 2001
+ 6031 2
= 6032 20
imp 6033 6
all 6034
imp 6035 6
imp 6036 289
= 760 2010
= 116 4399
imp 6039 6
all 6040
imp 6041 6
+ 4404 40
= 10 6043
imp 6044 6
all 6045
imp 6046 6
imp 6047 6
imp 6042 6048
imp 6049 6
imp 6050 6
imp 4396 6051
imp 6052 6
imp 6053 6
imp 70 6054
imp 6055 6
imp 6056 6
all 6057
imp 6058 6
imp 6059 6
all 6060
imp 6061 6
imp 6062 828
imp 6063 6
imp 6064 6
imp 6038 6065
imp 6066 6
imp 6067 6
all 6068
imp 6069 6
imp 6070 6
all 6071
imp 6072 6
imp 6073 6
all 6074
imp 6075 6
imp 6076 6
all 6077
imp 6078 6
imp 6004 6079
imp 6080 6
imp 6037 6081
imp 6082 6
imp 6083 1427
imp 6084 6
imp 6085 6
imp 6030 6086
imp 6087 6
imp 6088 6
imp 6015 6089
imp 6090 6
imp 6091 6
all 6092
imp 6093 6
imp 6094 6
all 6095
imp 6096 6
imp 6097 6
all 6098
imp 6099 6
imp 6100 6
all 6101
imp 6102 6
imp 6103 528
imp 6104 6
imp 6105 6
imp 193 6106
imp 6107 6
imp 6108 6
all 6109
imp 6110 6
imp 6111 6
all 6112
imp 6113 6
imp 736 6114
all 6115
imp 6116 6
imp 1309 6117
imp 6118 6
imp 6119 6
imp 159 6120
imp 6121 6
imp 6122 6
all 6123
imp 6124 6
imp 6125 6
all 6126
imp 6127 6
imp 6128 6
all 6129
imp 6130 6
imp 5722 1427
imp 6132 6
imp 6133 6
imp 2164 6134
imp 6135 6
imp 6136 6
imp 5659 6137
imp 6138 6
imp 6139 6
all 6140
imp 6141 6
imp 6142 6
all 6143
imp 6144 6
imp 6145 6
all 6146
imp 6147 6
imp 6148 6
all 6149
imp 6150 6
imp 6151 528
imp 6152 6
imp 6153 6
imp 193 6154
imp 6155 6
imp 6156 6
all 6157
imp 6158 6
imp 6159 6
all 6160
imp 6161 6
imp 736 6162
all 6163
imp 6164 6
imp 1309 6165
imp 6166 6
imp 6167 6
imp 159 6168
imp 6169 6
imp 6170 6
all 6171
imp 6172 6
imp 6173 6
all 6174
imp 6175 6
imp 6176 6
all 6177
imp 6178 6
all 6179
imp 5507 1430
imp 6181 6
imp 6182 6
imp 1325 6183
imp 6184 6
imp 6185 6
all 6186
imp 6187 6
imp 6188 6
all 6189
imp 6190 6
imp 6191 6
all 6192
imp 6193 6
imp 6194 6
all 6195
imp 6196 6
imp 6197 528
imp 6198 6
imp 6199 6
imp 193 6200
imp 6201 6
imp 6202 6
all 6203
imp 6204 6
imp 6205 6
all 6206
imp 6207 6
imp 736 6208
all 6209
imp 6210 6
imp 1309 6211
imp 6212 6
imp 6213 6
imp 159 6214
imp 6215 6
imp 6216 6
all 6217
imp 6218 6
imp 6219 6
all 6220
imp 6221 6
imp 6222 6
all 6223
imp 6224 6
all 6225
all 6226
= 221 1333
imp 6228 6
all 6229
imp 6230 6
imp 6231 6
imp 1331 6232
imp 6233 6
imp 6234 1430
imp 6235 6
imp 6236 6
imp 1325 6237
imp 6238 6
imp 6239 6
all 6240
imp 6241 6
imp 6242 6
all 6243
imp 6244 6
imp 6245 6
all 6246
imp 6247 6
imp 6248 6
all 6249
imp 6250 6
imp 6251 528
imp 6252 6
imp 6253 6
imp 193 6254
imp 6255 6
imp 6256 6
all 6257
imp 6258 6
imp 6259 6
all 6260
imp 6261 6
imp 736 6262
all 6263
imp 6264 6
imp 1309 6265
imp 6266 6
imp 6267 6
imp 159 6268
imp 6269 6
imp 6270 6
all 6271
imp 6272 6
imp 6273 6
all 6274
imp 6275 6
imp 6276 6
all 6277
imp 6278 6
all 6279
all 6280
all 6281
mp 1480 2613 2613
spec 1479 33 6283
spec 6282 0 6284
spec 6227 219 6285
spec 6180 2 6286
spec 6131 219 6287
* 30 1031
s 6289
+ 6290 2
= 6291 97
imp 6292 6
all 6293
imp 6294 6
+ 102 6289
= 33 6296
imp 6297 6
all 6298
imp 6299 6
imp 6300 6
imp 6295 6301
imp 6302 6
imp 91 6303
imp 409 6304
all 6305
all 6306
imp 6307 428
imp 6308 6
imp 6309 6
imp 70 6310
imp 6311 6
imp 6312 6
all 6313
imp 6314 6
imp 6315 6
all 6316
imp 6317 6
imp 6318 1424
imp 6319 6
imp 6320 6
imp 2867 6321
imp 6322 6
imp 6323 6
imp 5507 6324
imp 6325 6
imp 6326 6
imp 2800 6327
imp 6328 6
imp 6329 6
all 6330
imp 6331 6
imp 6332 6
all 6333
imp 6334 6
imp 6335 6
all 6336
imp 6337 6
imp 6338 6
all 6339
imp 6340 6
imp 6341 528
imp 6342 6
imp 6343 6
imp 193 6344
imp 6345 6
imp 6346 6
all 6347
imp 6348 6
imp 6349 6
all 6350
imp 6351 6
imp 2785 6352
all 6353
imp 6354 6
imp 2781 6355
imp 6356 6
imp 6357 6
imp 159 6358
imp 6359 6
imp 6360 6
all 6361
imp 6362 6
imp 6363 6
all 6364
imp 6365 6
imp 6030 6324
imp 6367 6
imp 6368 6
imp 2800 6369
imp 6370 6
imp 6371 6
all 6372
imp 6373 6
imp 6374 6
all 6375
imp 6376 6
imp 6377 6
all 6378
imp 6379 6
imp 6380 6
all 6381
imp 6382 6
imp 6383 528
imp 6384 6
imp 6385 6
imp 193 6386
imp 6387 6
imp 6388 6
all 6389
imp 6390 6
imp 6391 6
all 6392
imp 6393 6
imp 2785 6394
all 6395
imp 6396 6
imp 2924 6397
imp 6398 6
imp 6399 6
imp 159 6400
imp 6401 6
imp 6402 6
all 6403
imp 6404 6
imp 6405 6
all 6406
imp 6407 6
* 665 30
s 6409
= 3 6410
imp 6411 6
all 6412
imp 6413 6
* 2 6410
+ 6415 0
= 10 6416
imp 6417 6
all 6418
imp 6419 6
imp 6420 6
imp 6414 6421
imp 6422 6
= 32 117
imp 6424 6
all 6425
imp 6426 6
imp 6427 3011
all 6428
imp 6429 6
imp 6423 6430
imp 6431 6
imp 6432 6
imp 159 6433
imp 6434 6
imp 6435 6
all 6436
imp 6437 6
imp 6438 6
all 6439
imp 6440 6
imp 6441 5603
imp 6442 6
imp 6443 6
imp 6408 6444
imp 6445 6
imp 6446 6
imp 6366 6447
imp 6448 6
imp 6449 6
all 6450
imp 6451 6
imp 6452 6
all 6453
imp 6454 6
imp 6455 6
all 6456
imp 6457 6
= 3 262
imp 6459 6
all 6460
imp 6461 6
+ 267 0
= 10 6463
imp 6464 6
all 6465
imp 6466 6
imp 6467 6
imp 6462 6468
imp 6469 6
= 32 973
imp 6471 6
all 6472
imp 6473 6
* 665 4
s 6475
= 3 6476
imp 6477 6
all 6478
imp 6479 6
* 2 6476
+ 6481 0
= 566 6482
imp 6483 6
all 6484
imp 6485 6
imp 6486 6
imp 6480 6487
imp 6488 6
imp 6489 6086
imp 6490 6
imp 6491 6
imp 6015 6492
imp 6493 6
imp 6494 6
all 6495
imp 6496 6
imp 6497 6
all 6498
imp 6499 6
imp 6500 6
all 6501
imp 6502 6
imp 6503 6
all 6504
imp 6505 6
imp 6506 528
imp 6507 6
imp 6508 6
imp 193 6509
imp 6510 6
imp 6511 6
all 6512
imp 6513 6
imp 6514 6
all 6515
imp 6516 6
imp 6474 6517
all 6518
imp 6519 6
imp 6470 6520
imp 6521 6
imp 6522 6
imp 159 6523
imp 6524 6
imp 6525 6
all 6526
imp 6527 6
imp 6528 6
all 6529
imp 6530 6
imp 6531 6
all 6532
imp 736 5807
all 6534
imp 6535 6
imp 1309 6536
imp 6537 6
imp 6538 6
imp 159 6539
imp 6540 6
imp 6541 6
all 6542
imp 6543 6
imp 6544 6
all 6545
imp 6546 6
imp 6547 6
all 6548
imp 6549 6
imp 2867 1427
imp 6551 6
imp 6552 6
imp 6030 6553
imp 6554 6
imp 6555 6
imp 2800 6556
imp 6557 6
imp 6558 6
all 6559
imp 6560 6
imp 6561 6
all 6562
imp 6563 6
imp 6564 6
all 6565
imp 6566 6
imp 6567 6
all 6568
imp 6569 6
imp 6570 528
imp 6571 6
imp 6572 6
imp 193 6573
imp 6574 6
imp 6575 6
all 6576
imp 6577 6
imp 6578 6
all 6579
imp 6580 6
imp 736 6581
all 6582
imp 6583 6
imp 1309 6584
imp 6585 6
imp 6586 6
imp 159 6587
imp 6588 6
imp 6589 6
all 6590
imp 6591 6
imp 6592 6
all 6593
imp 6594 6
imp 6595 6
all 6596
imp 6597 6
all 6598
imp 2164 1430
imp 6600 6
imp 6601 6
imp 1325 6602
imp 6603 6
imp 6604 6
all 6605
imp 6606 6
imp 6607 6
all 6608
imp 6609 6
imp 6610 6
all 6611
imp 6612 6
imp 6613 6
all 6614
imp 6615 6
imp 6616 528
imp 6617 6
imp 6618 6
imp 193 6619
imp 6620 6
imp 6621 6
all 6622
imp 6623 6
imp 6624 6
all 6625
imp 6626 6
imp 736 6627
all 6628
imp 6629 6
imp 1309 6630
imp 6631 6
imp 6632 6
imp 159 6633
imp 6634 6
imp 6635 6
all 6636
imp 6637 6
imp 6638 6
all 6639
imp 6640 6
imp 6641 6
all 6642
imp 6643 6
all 6644
all 6645
= 1031 1333
imp 6647 6
all 6648
imp 6649 6
imp 6650 6
imp 1331 6651
imp 6652 6
imp 6653 1430
imp 6654 6
imp 6655 6
imp 1325 6656
imp 6657 6
imp 6658 6
all 6659
imp 6660 6
imp 6661 6
all 6662
imp 6663 6
imp 6664 6
all 6665
imp 6666 6
imp 6667 6
all 6668
imp 6669 6
imp 6670 528
imp 6671 6
imp 6672 6
imp 193 6673
imp 6674 6
imp 6675 6
all 6676
imp 6677 6
imp 6678 6
all 6679
imp 6680 6
imp 736 6681
all 6682
imp 6683 6
imp 1309 6684
imp 6685 6
imp 6686 6
imp 159 6687
imp 6688 6
imp 6689 6
all 6690
imp 6691 6
imp 6692 6
all 6693
imp 6694 6
imp 6695 6
all 6696
imp 6697 6
all 6698
all 6699
all 6700
spec 1479 0 6283
spec 6701 10 6702
spec 6646 665 6703
spec 6599 30 6704
spec 6550 665 6705
imp 3307 1668
imp 6707 6
imp 6708 6
imp 1740 6709
imp 6710 6
imp 6711 6
imp 3238 6712
imp 6713 6
imp 6714 6
all 6715
imp 6716 6
imp 6717 6
all 6718
imp 6719 6
imp 6720 6
all 6721
imp 6722 6
imp 6723 6
all 6724
imp 6725 6
imp 6726 528
imp 6727 6
imp 6728 6
imp 193 6729
imp 6730 6
imp 6731 6
all 6732
imp 6733 6
imp 6734 6
all 6735
imp 6736 6
imp 3223 6737
all 6738
imp 6739 6
imp 3219 6740
imp 6741 6
imp 6742 6
imp 159 6743
imp 6744 6
imp 6745 6
all 6746
imp 6747 6
imp 6748 6
all 6749
imp 6750 6
imp 2164 6709
imp 6752 6
imp 6753 6
imp 3238 6754
imp 6755 6
imp 6756 6
all 6757
imp 6758 6
imp 6759 6
all 6760
imp 6761 6
imp 6762 6
all 6763
imp 6764 6
imp 6765 6
all 6766
imp 6767 6
imp 6768 528
imp 6769 6
imp 6770 6
imp 193 6771
imp 6772 6
imp 6773 6
all 6774
imp 6775 6
imp 6776 6
all 6777
imp 6778 6
imp 3223 6779
all 6780
imp 6781 6
imp 3364 6782
imp 6783 6
imp 6784 6
imp 159 6785
imp 6786 6
imp 6787 6
all 6788
imp 6789 6
imp 6790 6
all 6791
imp 6792 6
imp 181 3444
all 6794
imp 6795 6
imp 565 6796
imp 6797 6
imp 6798 6
imp 159 6799
imp 6800 6
imp 6801 6
all 6802
imp 6803 6
imp 6804 6
all 6805
imp 6806 6
imp 6807 5288
imp 6808 6
imp 6809 6
imp 6793 6810
imp 6811 6
imp 6812 6
imp 6751 6813
imp 6814 6
imp 6815 6
all 6816
imp 6817 6
imp 6818 6
all 6819
imp 6820 6
imp 6821 6
all 6822
imp 6823 6
imp 5880 6
all 6825
imp 736 3011
all 6827
imp 6828 6
imp 1309 6829
imp 6830 6
imp 6831 6
imp 159 6832
imp 6833 6
imp 6834 6
all 6835
imp 6836 6
imp 6837 6
all 6838
imp 6839 6
imp 6840 6
all 6841
imp 6842 6
mp 1557 2613 2613
spec 1556 117 6844
spec 6843 10 6845
* 665 221
s 6847
= 3 6848
imp 6849 6
all 6850
imp 6851 6
* 2 6848
+ 6853 0
= 328 6854
imp 6855 6
all 6856
imp 6857 6
imp 6858 6
imp 6852 6859
imp 6860 6
* 30 328
s 6862
+ 6863 2
= 6864 97
imp 6865 6
all 6866
imp 6867 6
+ 102 6862
= 33 6869
imp 6870 6
all 6871
imp 6872 6
imp 6873 6
imp 6868 6874
imp 6875 6
imp 91 6876
imp 409 6877
all 6878
all 6879
imp 6880 428
imp 6881 6
imp 6882 6
imp 70 6883
imp 6884 6
imp 6885 6
all 6886
imp 6887 6
imp 6888 6
all 6889
imp 6890 6
imp 6891 1424
imp 6892 6
imp 6893 6
imp 3746 6894
imp 6895 6
imp 6896 6
imp 6861 6897
imp 6898 6
imp 6899 6
imp 3681 6900
imp 6901 6
imp 6902 6
all 6903
imp 6904 6
imp 6905 6
all 6906
imp 6907 6
imp 6908 6
all 6909
imp 6910 6
imp 6911 6
all 6912
imp 6913 6
imp 6914 528
imp 6915 6
imp 6916 6
imp 193 6917
imp 6918 6
imp 6919 6
all 6920
imp 6921 6
imp 6922 6
all 6923
imp 6924 6
imp 3666 6925
all 6926
imp 6927 6
imp 3662 6928
imp 6929 6
imp 6930 6
imp 159 6931
imp 6932 6
imp 6933 6
all 6934
imp 6935 6
imp 6936 6
all 6937
imp 6938 6
imp 5507 6897
imp 6940 6
imp 6941 6
imp 3681 6942
imp 6943 6
imp 6944 6
all 6945
imp 6946 6
imp 6947 6
all 6948
imp 6949 6
imp 6950 6
all 6951
imp 6952 6
imp 6953 6
all 6954
imp 6955 6
imp 6956 528
imp 6957 6
imp 6958 6
imp 193 6959
imp 6960 6
imp 6961 6
all 6962
imp 6963 6
imp 6964 6
all 6965
imp 6966 6
imp 3666 6967
all 6968
imp 6969 6
imp 3803 6970
imp 6971 6
imp 6972 6
imp 159 6973
imp 6974 6
imp 6975 6
all 6976
imp 6977 6
imp 6978 6
all 6979
imp 6980 6
* 698 30
s 6982
= 3 6983
imp 6984 6
all 6985
imp 6986 6
* 2 6983
+ 6988 0
= 10 6989
imp 6990 6
all 6991
imp 6992 6
imp 6993 6
imp 6987 6994
imp 6995 6
= 32 71
imp 6997 6
all 6998
imp 6999 6
imp 7000 3890
all 7001
imp 7002 6
imp 6996 7003
imp 7004 6
imp 7005 6
imp 159 7006
imp 7007 6
imp 7008 6
all 7009
imp 7010 6
imp 7011 6
all 7012
imp 7013 6
imp 7014 5086
imp 7015 6
imp 7016 6
imp 6981 7017
imp 7018 6
imp 7019 6
imp 6939 7020
imp 7021 6
imp 7022 6
all 7023
imp 7024 6
imp 7025 6
all 7026
imp 7027 6
imp 7028 6
all 7029
imp 7030 6
= 666 3150
imp 7032 6
all 7033
imp 7034 6
+ 3155 20
= 10 7036
imp 7037 6
all 7038
imp 7039 6
imp 7040 6
imp 7035 7041
imp 7042 6
imp 7043 6740
imp 7044 6
imp 7045 6
imp 159 7046
imp 7047 6
imp 7048 6
all 7049
imp 7050 6
imp 7051 6
all 7052
imp 7053 6
= 33 5286
imp 7055 6
imp 6807 7056
imp 7057 6
imp 7058 6
imp 6793 7059
imp 7060 6
imp 7061 6
imp 7054 7062
imp 7063 6
imp 7064 6
all 7065
imp 7066 6
imp 7067 6
all 7068
imp 7069 6
spec 7029 10 2613
= 220 2712
imp 7072 6
all 7073
imp 7074 6
+ 2717 13
= 10 7076
imp 7077 6
all 7078
imp 7079 6
imp 7080 6
imp 7075 7081
imp 7082 6
imp 7083 6355
imp 7084 6
imp 7085 6
imp 159 7086
imp 7087 6
imp 7088 6
all 7089
imp 7090 6
imp 7091 6
all 7092
imp 7093 6
imp 2781 6397
imp 7095 6
imp 7096 6
imp 159 7097
imp 7098 6
imp 7099 6
all 7100
imp 7101 6
imp 7102 6
all 7103
imp 7104 6
+ 10 5600
= 0 7106
imp 7107 6
imp 6441 7108
imp 7109 6
imp 7110 6
imp 7105 7111
imp 7112 6
imp 7113 6
imp 7094 7114
imp 7115 6
imp 7116 6
all 7117
imp 7118 6
spec 7068 30 2613
spec 7117 2 2613
mp 5767 2613 2613
mp 5821 2613 2613
mp 5880 2613 2613
imp 6441 7107
imp 7105 7125
imp 7094 7126
imp 6807 7055
imp 6793 7128
imp 7054 7129
all 7130
imp 7014 5085
imp 6981 7132
imp 6939 7133
all 7134
all 7135
imp 1608 4185
imp 7137 6
imp 7138 6
imp 4117 7139
imp 7140 6
imp 7141 6
all 7142
imp 7143 6
imp 7144 6
all 7145
imp 7146 6
imp 7147 6
all 7148
imp 7149 6
imp 7150 6
all 7151
imp 7152 6
imp 7153 528
imp 7154 6
imp 7155 6
imp 193 7156
imp 7157 6
imp 7158 6
all 7159
imp 7160 6
imp 7161 6
all 7162
imp 7163 6
imp 4102 7164
all 7165
imp 7166 6
imp 4098 7167
imp 7168 6
imp 7169 6
imp 159 7170
imp 7171 6
imp 7172 6
all 7173
imp 7174 6
imp 7175 6
all 7176
imp 7177 6
imp 1740 4185
imp 7179 6
imp 7180 6
imp 4117 7181
imp 7182 6
imp 7183 6
all 7184
imp 7185 6
imp 7186 6
all 7187
imp 7188 6
imp 7189 6
all 7190
imp 7191 6
imp 7192 6
all 7193
imp 7194 6
imp 7195 528
imp 7196 6
imp 7197 6
imp 193 7198
imp 7199 6
imp 7200 6
all 7201
imp 7202 6
imp 7203 6
all 7204
imp 7205 6
imp 4102 7206
all 7207
imp 7208 6
imp 4239 7209
imp 7210 6
imp 7211 6
imp 159 7212
imp 7213 6
imp 7214 6
all 7215
imp 7216 6
imp 7217 6
all 7218
imp 7219 6
imp 4340 4888
imp 7220 7221
imp 7178 7222
all 7223
all 7224
all 7225
* 6031 30
s 7227
= 666 7228
imp 7229 6
all 7230
imp 7231 6
* 2 7228
+ 7233 20
= 10 7234
imp 7235 6
all 7236
imp 7237 6
imp 7238 6
imp 7232 7239
imp 7240 6
= 32 222
imp 7242 6
all 7243
imp 7244 6
= 755 332
imp 7246 6
all 7247
imp 7248 6
= 1314 3246
imp 7249 7250
+ 332 2
= 7252 20
imp 7253 6
all 7254
imp 7255 6
imp 7256 727
imp 7257 6
imp 7251 7258
imp 7259 6
* 665 2624
s 7261
= 3 7262
imp 7263 6
all 7264
imp 7265 6
* 2 7262
+ 7267 0
= 340 7268
imp 7269 6
all 7270
imp 7271 6
imp 7272 6
imp 7266 7273
imp 7274 6
+ 5674 2
= 7276 20
imp 7277 6
all 7278
imp 7279 6
imp 7280 289
= 760 2809
v n33
s 7283
= 12 7284
imp 7285 6
all 7286
imp 7287 6
imp 7288 111
all 7289
all 7290
s 4126
* 7292 30
s 7293
= 116 7294
imp 7295 6
all 7296
imp 7297 6
* 2 7294
+ 7299 40
= 10 7300
imp 7301 6
all 7302
imp 7303 6
imp 7304 6
imp 7298 7305
imp 7306 6
imp 7307 6
imp 7291 7308
imp 7309 6
imp 7310 6
imp 70 7311
imp 7312 6
imp 7313 6
all 7314
imp 7315 6
imp 7316 6
all 7317
imp 7318 6
imp 7319 828
imp 7320 6
imp 7321 6
imp 7282 7322
imp 7323 6
imp 7324 6
all 7325
imp 7326 6
imp 7327 6
all 7328
imp 7329 6
imp 7330 6
all 7331
imp 7332 6
imp 7333 6
all 7334
imp 7335 6
imp 7249 7336
imp 7337 6
imp 7281 7338
imp 7339 6
imp 7340 1668
imp 7341 6
imp 7342 6
imp 7275 7343
imp 7344 6
imp 7345 6
imp 7260 7346
imp 7347 6
imp 7348 6
all 7349
imp 7350 6
imp 7351 6
all 7352
imp 7353 6
imp 7354 6
all 7355
imp 7356 6
imp 7357 6
all 7358
imp 7359 6
imp 7360 528
imp 7361 6
imp 7362 6
imp 193 7363
imp 7364 6
imp 7365 6
all 7366
imp 7367 6
imp 7368 6
all 7369
imp 7370 6
imp 7245 7371
all 7372
imp 7373 6
imp 7241 7374
imp 7375 6
imp 7376 6
imp 159 7377
imp 7378 6
imp 7379 6
all 7380
imp 7381 6
imp 7382 6
all 7383
imp 7384 6
= 220 7228
imp 7386 6
all 7387
imp 7388 6
+ 7233 13
= 10 7390
imp 7391 6
all 7392
imp 7393 6
imp 7394 6
imp 7389 7395
imp 7396 6
imp 1608 7343
imp 7398 6
imp 7399 6
imp 7260 7400
imp 7401 6
imp 7402 6
all 7403
imp 7404 6
imp 7405 6
all 7406
imp 7407 6
imp 7408 6
all 7409
imp 7410 6
imp 7411 6
all 7412
imp 7413 6
imp 7414 528
imp 7415 6
imp 7416 6
imp 193 7417
imp 7418 6
imp 7419 6
all 7420
imp 7421 6
imp 7422 6
all 7423
imp 7424 6
imp 7245 7425
all 7426
imp 7427 6
imp 7397 7428
imp 7429 6
imp 7430 6
imp 159 7431
imp 7432 6
imp 7433 6
all 7434
imp 7435 6
imp 7436 6
all 7437
imp 7438 6
= 116 7228
imp 7440 6
all 7441
imp 7442 6
+ 7233 40
= 10 7444
imp 7445 6
all 7446
imp 7447 6
imp 7448 6
imp 7443 7449
imp 7450 6
imp 7340 1827
imp 7452 6
imp 7453 6
imp 7275 7454
imp 7455 6
imp 7456 6
imp 7260 7457
imp 7458 6
imp 7459 6
all 7460
imp 7461 6
imp 7462 6
all 7463
imp 7464 6
imp 7465 6
all 7466
imp 7467 6
imp 7468 6
all 7469
imp 7470 6
imp 7471 528
imp 7472 6
imp 7473 6
imp 193 7474
imp 7475 6
imp 7476 6
all 7477
imp 7478 6
imp 7479 6
all 7480
imp 7481 6
imp 7245 7482
all 7483
imp 7484 6
imp 7451 7485
imp 7486 6
imp 7487 6
imp 159 7488
imp 7489 6
imp 7490 6
all 7491
imp 7492 6
imp 7493 6
all 7494
imp 7495 6
= 161 7228
imp 7497 6
all 7498
imp 7499 6
+ 7233 33
= 10 7501
imp 7502 6
all 7503
imp 7504 6
imp 7505 6
imp 7500 7506
imp 7507 6
imp 1608 7454
imp 7509 6
imp 7510 6
imp 7260 7511
imp 7512 6
imp 7513 6
all 7514
imp 7515 6
imp 7516 6
all 7517
imp 7518 6
imp 7519 6
all 7520
imp 7521 6
imp 7522 6
all 7523
imp 7524 6
imp 7525 528
imp 7526 6
imp 7527 6
imp 193 7528
imp 7529 6
imp 7530 6
all 7531
imp 7532 6
imp 7533 6
all 7534
imp 7535 6
imp 7245 7536
all 7537
imp 7538 6
imp 7508 7539
imp 7540 6
imp 7541 6
imp 159 7542
imp 7543 6
imp 7544 6
all 7545
imp 7546 6
imp 7547 6
all 7548
imp 7549 6
imp 2970 1942
all 7551
all 7552
imp 7553 2989
imp 7554 6
imp 7555 6
imp 70 7556
imp 7557 6
imp 7558 6
all 7559
imp 7560 6
imp 7561 6
all 7562
imp 7563 6
* 378 566
* 7565 2
+ 1958 7566
= 1957 7567
imp 7564 7568
imp 7550 7569
imp 7496 7570
imp 7439 7571
imp 7385 7572
all 7573
all 7574
all 7575
all 7576
all 7577
all 7578
= 32 329
imp 7580 6
all 7581
imp 7582 6
= 755 2818
imp 7584 6
all 7585
imp 7586 6
= 1314 332
imp 7587 7588
+ 2818 2
= 7590 20
imp 7591 6
all 7592
imp 7593 6
imp 7594 727
imp 7595 6
imp 7589 7596
imp 7597 6
* 665 340
s 7599
= 3 7600
imp 7601 6
all 7602
imp 7603 6
* 2 7600
+ 7605 0
= 3245 7606
imp 7607 6
all 7608
imp 7609 6
imp 7610 6
imp 7604 7611
imp 7612 6
+ 2819 2
= 7614 20
imp 7615 6
all 7616
imp 7617 6
imp 7618 289
= 760 3249
v n34
s 7621
= 12 7622
imp 7623 6
all 7624
imp 7625 6
imp 7626 111
all 7627
all 7628
s 4572
* 7630 30
s 7631
= 116 7632
imp 7633 6
all 7634
imp 7635 6
* 2 7632
+ 7637 40
= 10 7638
imp 7639 6
all 7640
imp 7641 6
imp 7642 6
imp 7636 7643
imp 7644 6
imp 7645 6
imp 7629 7646
imp 7647 6
imp 7648 6
imp 70 7649
imp 7650 6
imp 7651 6
all 7652
imp 7653 6
imp 7654 6
all 7655
imp 7656 6
imp 7657 828
imp 7658 6
imp 7659 6
imp 7620 7660
imp 7661 6
imp 7662 6
all 7663
imp 7664 6
imp 7665 6
all 7666
imp 7667 6
imp 7668 6
all 7669
imp 7670 6
imp 7671 6
all 7672
imp 7673 6
imp 7587 7674
imp 7675 6
imp 7619 7676
imp 7677 6
imp 7678 1668
imp 7679 6
imp 7680 6
imp 7613 7681
imp 7682 6
imp 7683 6
imp 7598 7684
imp 7685 6
imp 7686 6
all 7687
imp 7688 6
imp 7689 6
all 7690
imp 7691 6
imp 7692 6
all 7693
imp 7694 6
imp 7695 6
all 7696
imp 7697 6
imp 7698 528
imp 7699 6
imp 7700 6
imp 193 7701
imp 7702 6
imp 7703 6
all 7704
imp 7705 6
imp 7706 6
all 7707
imp 7708 6
imp 7583 7709
all 7710
imp 7711 6
imp 2476 7712
imp 7713 6
imp 7714 6
imp 159 7715
imp 7716 6
imp 7717 6
all 7718
imp 7719 6
imp 7720 6
all 7721
imp 7722 6
= 220 2463
imp 7724 6
all 7725
imp 7726 6
+ 2468 13
= 10 7728
imp 7729 6
all 7730
imp 7731 6
imp 7732 6
imp 7727 7733
imp 7734 6
* 665 211
s 7736
= 3 7737
imp 7738 6
all 7739
imp 7740 6
* 2 7737
+ 7742 0
= 2624 7743
imp 7744 6
all 7745
imp 7746 6
imp 7747 6
imp 7741 7748
imp 7749 6
imp 7750 7681
imp 7751 6
imp 7752 6
imp 7598 7753
imp 7754 6
imp 7755 6
all 7756
imp 7757 6
imp 7758 6
all 7759
imp 7760 6
imp 7761 6
all 7762
imp 7763 6
imp 7764 6
all 7765
imp 7766 6
imp 7767 528
imp 7768 6
imp 7769 6
imp 193 7770
imp 7771 6
imp 7772 6
all 7773
imp 7774 6
imp 7775 6
all 7776
imp 7777 6
imp 7583 7778
all 7779
imp 7780 6
imp 7735 7781
imp 7782 6
imp 7783 6
imp 159 7784
imp 7785 6
imp 7786 6
all 7787
imp 7788 6
imp 7789 6
all 7790
imp 7791 6
= 116 2463
imp 7793 6
all 7794
imp 7795 6
+ 2468 40
= 10 7797
imp 7798 6
all 7799
imp 7800 6
imp 7801 6
imp 7796 7802
imp 7803 6
imp 7678 1827
imp 7805 6
imp 7806 6
imp 7613 7807
imp 7808 6
imp 7809 6
imp 7598 7810
imp 7811 6
imp 7812 6
all 7813
imp 7814 6
imp 7815 6
all 7816
imp 7817 6
imp 7818 6
all 7819
imp 7820 6
imp 7821 6
all 7822
imp 7823 6
imp 7824 528
imp 7825 6
imp 7826 6
imp 193 7827
imp 7828 6
imp 7829 6
all 7830
imp 7831 6
imp 7832 6
all 7833
imp 7834 6
imp 7583 7835
all 7836
imp 7837 6
imp 7804 7838
imp 7839 6
imp 7840 6
imp 159 7841
imp 7842 6
imp 7843 6
all 7844
imp 7845 6
imp 7846 6
all 7847
imp 7848 6
= 161 2463
imp 7850 6
all 7851
imp 7852 6
+ 2468 33
= 10 7854
imp 7855 6
all 7856
imp 7857 6
imp 7858 6
imp 7853 7859
imp 7860 6
imp 7750 7807
imp 7862 6
imp 7863 6
imp 7598 7864
imp 7865 6
imp 7866 6
all 7867
imp 7868 6
imp 7869 6
all 7870
imp 7871 6
imp 7872 6
all 7873
imp 7874 6
imp 7875 6
all 7876
imp 7877 6
imp 7878 528
imp 7879 6
imp 7880 6
imp 193 7881
imp 7882 6
imp 7883 6
all 7884
imp 7885 6
imp 7886 6
all 7887
imp 7888 6
imp 7583 7889
all 7890
imp 7891 6
imp 7861 7892
imp 7893 6
imp 7894 6
imp 159 7895
imp 7896 6
imp 7897 6
all 7898
imp 7899 6
imp 7900 6
all 7901
imp 7902 6
imp 215 1942
all 7904
all 7905
imp 7906 3422
imp 7907 6
imp 7908 6
imp 70 7909
imp 7910 6
imp 7911 6
all 7912
imp 7913 6
imp 7914 6
all 7915
imp 7916 6
* 1061 13
* 7918 2
+ 1958 7919
= 1957 7920
imp 7917 7921
imp 7903 7922
imp 7849 7923
imp 7792 7924
imp 7723 7925
all 7926
all 7927
all 7928
all 7929
all 7930
all 7931
imp 7750 4631
imp 7933 6
imp 7934 6
imp 4563 7935
imp 7936 6
imp 7937 6
all 7938
imp 7939 6
imp 7940 6
all 7941
imp 7942 6
imp 7943 6
all 7944
imp 7945 6
imp 7946 6
all 7947
imp 7948 6
imp 7949 528
imp 7950 6
imp 7951 6
imp 193 7952
imp 7953 6
imp 7954 6
all 7955
imp 7956 6
imp 7957 6
all 7958
imp 7959 6
imp 4548 7960
all 7961
imp 7962 6
imp 4544 7963
imp 7964 6
imp 7965 6
imp 159 7966
imp 7967 6
imp 7968 6
all 7969
imp 7970 6
imp 7971 6
all 7972
imp 7973 6
imp 6861 4631
imp 7975 6
imp 7976 6
imp 4563 7977
imp 7978 6
imp 7979 6
all 7980
imp 7981 6
imp 7982 6
all 7983
imp 7984 6
imp 7985 6
all 7986
imp 7987 6
imp 7988 6
all 7989
imp 7990 6
imp 7991 528
imp 7992 6
imp 7993 6
imp 193 7994
imp 7995 6
imp 7996 6
all 7997
imp 7998 6
imp 7999 6
all 8000
imp 8001 6
imp 4548 8002
all 8003
imp 8004 6
imp 4685 8005
imp 8006 6
imp 8007 6
imp 159 8008
imp 8009 6
imp 8010 6
all 8011
imp 8012 6
imp 8013 6
all 8014
imp 8015 6
* 1982 33
* 8017 2
+ 30 8018
= 10 8019
imp 4786 8020
imp 8016 8021
imp 7974 8022
all 8023
all 8024
all 8025
all 8026
imp 7932 8027
* 665 3245
s 8029
= 3 8030
imp 8031 6
all 8032
imp 8033 6
* 2 8030
+ 8035 0
= 331 8036
imp 8037 6
all 8038
imp 8039 6
imp 8040 6
imp 8034 8041
imp 8042 6
imp 8043 1671
imp 8044 6
imp 8045 6
imp 1593 8046
imp 8047 6
imp 8048 6
all 8049
imp 8050 6
imp 8051 6
all 8052
imp 8053 6
imp 8054 6
all 8055
imp 8056 6
imp 8057 6
all 8058
imp 8059 6
imp 8060 528
imp 8061 6
imp 8062 6
imp 193 8063
imp 8064 6
imp 8065 6
all 8066
imp 8067 6
imp 8068 6
all 8069
imp 8070 6
imp 1578 8071
all 8072
imp 8073 6
imp 1574 8074
imp 8075 6
imp 8076 6
imp 159 8077
imp 8078 6
imp 8079 6
all 8080
imp 8081 6
imp 8082 6
all 8083
imp 8084 6
imp 7275 1671
imp 8086 6
imp 8087 6
imp 1593 8088
imp 8089 6
imp 8090 6
all 8091
imp 8092 6
imp 8093 6
all 8094
imp 8095 6
imp 8096 6
all 8097
imp 8098 6
imp 8099 6
all 8100
imp 8101 6
imp 8102 528
imp 8103 6
imp 8104 6
imp 193 8105
imp 8106 6
imp 8107 6
all 8108
imp 8109 6
imp 8110 6
all 8111
imp 8112 6
imp 1578 8113
all 8114
imp 8115 6
imp 1725 8116
imp 8117 6
imp 8118 6
imp 159 8119
imp 8120 6
imp 8121 6
all 8122
imp 8123 6
imp 8124 6
all 8125
imp 8126 6
imp 8043 1830
imp 8128 6
imp 8129 6
imp 1593 8130
imp 8131 6
imp 8132 6
all 8133
imp 8134 6
imp 8135 6
all 8136
imp 8137 6
imp 8138 6
all 8139
imp 8140 6
imp 8141 6
all 8142
imp 8143 6
imp 8144 528
imp 8145 6
imp 8146 6
imp 193 8147
imp 8148 6
imp 8149 6
all 8150
imp 8151 6
imp 8152 6
all 8153
imp 8154 6
imp 1578 8155
all 8156
imp 8157 6
imp 1794 8158
imp 8159 6
imp 8160 6
imp 159 8161
imp 8162 6
imp 8163 6
all 8164
imp 8165 6
imp 8166 6
all 8167
imp 8168 6
imp 7275 1830
imp 8170 6
imp 8171 6
imp 1593 8172
imp 8173 6
imp 8174 6
all 8175
imp 8176 6
imp 8177 6
all 8178
imp 8179 6
imp 8180 6
all 8181
imp 8182 6
imp 8183 6
all 8184
imp 8185 6
imp 8186 528
imp 8187 6
imp 8188 6
imp 193 8189
imp 8190 6
imp 8191 6
all 8192
imp 8193 6
imp 8194 6
all 8195
imp 8196 6
imp 1578 8197
all 8198
imp 8199 6
imp 1884 8200
imp 8201 6
imp 8202 6
imp 159 8203
imp 8204 6
imp 8205 6
all 8206
imp 8207 6
imp 8208 6
all 8209
imp 8210 6
imp 8211 1963
imp 8169 8212
imp 8127 8213
imp 8085 8214
all 8215
all 8216
all 8217
all 8218
all 8219
all 8220
imp 7275 2095
imp 8222 6
imp 8223 6
imp 1993 8224
imp 8225 6
imp 8226 6
all 8227
imp 8228 6
imp 8229 6
all 8230
imp 8231 6
imp 8232 6
all 8233
imp 8234 6
imp 8235 6
all 8236
imp 8237 6
imp 8238 528
imp 8239 6
imp 8240 6
imp 193 8241
imp 8242 6
imp 8243 6
all 8244
imp 8245 6
imp 8246 6
all 8247
imp 8248 6
imp 1977 8249
all 8250
imp 8251 6
imp 134 8252
imp 8253 6
imp 8254 6
imp 159 8255
imp 8256 6
imp 8257 6
all 8258
imp 8259 6
imp 8260 6
all 8261
imp 8262 6
imp 1608 2095
imp 8264 6
imp 8265 6
imp 1993 8266
imp 8267 6
imp 8268 6
all 8269
imp 8270 6
imp 8271 6
all 8272
imp 8273 6
imp 8274 6
all 8275
imp 8276 6
imp 8277 6
all 8278
imp 8279 6
imp 8280 528
imp 8281 6
imp 8282 6
imp 193 8283
imp 8284 6
imp 8285 6
all 8286
imp 8287 6
imp 8288 6
all 8289
imp 8290 6
imp 1977 8291
all 8292
imp 8293 6
imp 2149 8294
imp 8295 6
imp 8296 6
imp 159 8297
imp 8298 6
imp 8299 6
all 8300
imp 8301 6
imp 8302 6
all 8303
imp 8304 6
imp 8305 2267
imp 8263 8306
all 8307
all 8308
all 8309
all 8310
imp 8221 8311
all 8312
* 665 331
s 8314
= 3 8315
imp 8316 6
all 8317
imp 8318 6
* 2 8315
+ 8320 0
= 2817 8321
imp 8322 6
all 8323
imp 8324 6
imp 8325 6
imp 8319 8326
imp 8327 6
imp 8328 1671
imp 8329 6
imp 8330 6
imp 1593 8331
imp 8332 6
imp 8333 6
all 8334
imp 8335 6
imp 8336 6
all 8337
imp 8338 6
imp 8339 6
all 8340
imp 8341 6
imp 8342 6
all 8343
imp 8344 6
imp 8345 528
imp 8346 6
imp 8347 6
imp 193 8348
imp 8349 6
imp 8350 6
all 8351
imp 8352 6
imp 8353 6
all 8354
imp 8355 6
imp 1578 8356
all 8357
imp 8358 6
imp 1574 8359
imp 8360 6
imp 8361 6
imp 159 8362
imp 8363 6
imp 8364 6
all 8365
imp 8366 6
imp 8367 6
all 8368
imp 8369 6
= 3245 1733
imp 8371 6
all 8372
imp 8373 6
imp 8374 6
imp 1731 8375
imp 8376 6
imp 8377 1671
imp 8378 6
imp 8379 6
imp 1593 8380
imp 8381 6
imp 8382 6
all 8383
imp 8384 6
imp 8385 6
all 8386
imp 8387 6
imp 8388 6
all 8389
imp 8390 6
imp 8391 6
all 8392
imp 8393 6
imp 8394 528
imp 8395 6
imp 8396 6
imp 193 8397
imp 8398 6
imp 8399 6
all 8400
imp 8401 6
imp 8402 6
all 8403
imp 8404 6
imp 1578 8405
all 8406
imp 8407 6
imp 1725 8408
imp 8409 6
imp 8410 6
imp 159 8411
imp 8412 6
imp 8413 6
all 8414
imp 8415 6
imp 8416 6
all 8417
imp 8418 6
imp 8328 1830
imp 8420 6
imp 8421 6
imp 1593 8422
imp 8423 6
imp 8424 6
all 8425
imp 8426 6
imp 8427 6
all 8428
imp 8429 6
imp 8430 6
all 8431
imp 8432 6
imp 8433 6
all 8434
imp 8435 6
imp 8436 528
imp 8437 6
imp 8438 6
imp 193 8439
imp 8440 6
imp 8441 6
all 8442
imp 8443 6
imp 8444 6
all 8445
imp 8446 6
imp 1578 8447
all 8448
imp 8449 6
imp 1794 8450
imp 8451 6
imp 8452 6
imp 159 8453
imp 8454 6
imp 8455 6
all 8456
imp 8457 6
imp 8458 6
all 8459
imp 8460 6
imp 8377 1830
imp 8462 6
imp 8463 6
imp 1593 8464
imp 8465 6
imp 8466 6
all 8467
imp 8468 6
imp 8469 6
all 8470
imp 8471 6
imp 8472 6
all 8473
imp 8474 6
imp 8475 6
all 8476
imp 8477 6
imp 8478 528
imp 8479 6
imp 8480 6
imp 193 8481
imp 8482 6
imp 8483 6
all 8484
imp 8485 6
imp 8486 6
all 8487
imp 8488 6
imp 1578 8489
all 8490
imp 8491 6
imp 1884 8492
imp 8493 6
imp 8494 6
imp 159 8495
imp 8496 6
imp 8497 6
all 8498
imp 8499 6
imp 8500 6
all 8501
imp 8502 6
imp 8503 1963
imp 8461 8504
imp 8419 8505
imp 8370 8506
all 8507
all 8508
all 8509
all 8510
all 8511
all 8512
imp 7613 2095
imp 8514 6
imp 8515 6
imp 1993 8516
imp 8517 6
imp 8518 6
all 8519
imp 8520 6
imp 8521 6
all 8522
imp 8523 6
imp 8524 6
all 8525
imp 8526 6
imp 8527 6
all 8528
imp 8529 6
imp 8530 528
imp 8531 6
imp 8532 6
imp 193 8533
imp 8534 6
imp 8535 6
all 8536
imp 8537 6
imp 8538 6
all 8539
imp 8540 6
imp 1977 8541
all 8542
imp 8543 6
imp 134 8544
imp 8545 6
imp 8546 6
imp 159 8547
imp 8548 6
imp 8549 6
all 8550
imp 8551 6
imp 8552 6
all 8553
imp 8554 6
= 2624 2157
imp 8556 6
all 8557
imp 8558 6
imp 8559 6
imp 2155 8560
imp 8561 6
imp 8562 2095
imp 8563 6
imp 8564 6
imp 1993 8565
imp 8566 6
imp 8567 6
all 8568
imp 8569 6
imp 8570 6
all 8571
imp 8572 6
imp 8573 6
all 8574
imp 8575 6
imp 8576 6
all 8577
imp 8578 6
imp 8579 528
imp 8580 6
imp 8581 6
imp 193 8582
imp 8583 6
imp 8584 6
all 8585
imp 8586 6
imp 8587 6
all 8588
imp 8589 6
imp 1977 8590
all 8591
imp 8592 6
imp 2149 8593
imp 8594 6
imp 8595 6
imp 159 8596
imp 8597 6
imp 8598 6
all 8599
imp 8600 6
imp 8601 6
all 8602
imp 8603 6
imp 8604 2267
imp 8555 8605
all 8606
all 8607
all 8608
all 8609
imp 8513 8610
all 8611
all 8612
* 665 2817
s 8614
= 3 8615
imp 8616 6
all 8617
imp 8618 6
* 2 8615
+ 8620 0
= 3257 8621
imp 8622 6
all 8623
imp 8624 6
imp 8625 6
imp 8619 8626
imp 8627 6
imp 8628 1671
imp 8629 6
imp 8630 6
imp 1593 8631
imp 8632 6
imp 8633 6
all 8634
imp 8635 6
imp 8636 6
all 8637
imp 8638 6
imp 8639 6
all 8640
imp 8641 6
imp 8642 6
all 8643
imp 8644 6
imp 8645 528
imp 8646 6
imp 8647 6
imp 193 8648
imp 8649 6
imp 8650 6
all 8651
imp 8652 6
imp 8653 6
all 8654
imp 8655 6
imp 1578 8656
all 8657
imp 8658 6
imp 1574 8659
imp 8660 6
imp 8661 6
imp 159 8662
imp 8663 6
imp 8664 6
all 8665
imp 8666 6
imp 8667 6
all 8668
imp 8669 6
imp 8628 1830
imp 8671 6
imp 8672 6
imp 1593 8673
imp 8674 6
imp 8675 6
all 8676
imp 8677 6
imp 8678 6
all 8679
imp 8680 6
imp 8681 6
all 8682
imp 8683 6
imp 8684 6
all 8685
imp 8686 6
imp 8687 528
imp 8688 6
imp 8689 6
imp 193 8690
imp 8691 6
imp 8692 6
all 8693
imp 8694 6
imp 8695 6
all 8696
imp 8697 6
imp 1578 8698
all 8699
imp 8700 6
imp 1794 8701
imp 8702 6
imp 8703 6
imp 159 8704
imp 8705 6
imp 8706 6
all 8707
imp 8708 6
imp 8709 6
all 8710
imp 8711 6
imp 8712 1964
imp 1782 8713
imp 8670 8714
all 8715
all 8716
all 8717
all 8718
all 8719
all 8720
imp 8043 2095
imp 8722 6
imp 8723 6
imp 1993 8724
imp 8725 6
imp 8726 6
all 8727
imp 8728 6
imp 8729 6
all 8730
imp 8731 6
imp 8732 6
all 8733
imp 8734 6
imp 8735 6
all 8736
imp 8737 6
imp 8738 528
imp 8739 6
imp 8740 6
imp 193 8741
imp 8742 6
imp 8743 6
all 8744
imp 8745 6
imp 8746 6
all 8747
imp 8748 6
imp 1977 8749
all 8750
imp 8751 6
imp 134 8752
imp 8753 6
imp 8754 6
imp 159 8755
imp 8756 6
imp 8757 6
all 8758
imp 8759 6
imp 8760 6
all 8761
imp 8762 6
imp 8763 2268
all 8764
all 8765
all 8766
all 8767
imp 8721 8768
all 8769
all 8770
all 8771
= 2808 1601
imp 8773 6
all 8774
imp 8775 6
imp 8776 6
imp 1599 8777
imp 8778 6
imp 8779 1671
imp 8780 6
imp 8781 6
imp 1593 8782
imp 8783 6
imp 8784 6
all 8785
imp 8786 6
imp 8787 6
all 8788
imp 8789 6
imp 8790 6
all 8791
imp 8792 6
imp 8793 6
all 8794
imp 8795 6
imp 8796 528
imp 8797 6
imp 8798 6
imp 193 8799
imp 8800 6
imp 8801 6
all 8802
imp 8803 6
imp 8804 6
all 8805
imp 8806 6
imp 1578 8807
all 8808
imp 8809 6
imp 1574 8810
imp 8811 6
imp 8812 6
imp 159 8813
imp 8814 6
imp 8815 6
all 8816
imp 8817 6
imp 8818 6
all 8819
imp 8820 6
imp 8779 1830
imp 8822 6
imp 8823 6
imp 1593 8824
imp 8825 6
imp 8826 6
all 8827
imp 8828 6
imp 8829 6
all 8830
imp 8831 6
imp 8832 6
all 8833
imp 8834 6
imp 8835 6
all 8836
imp 8837 6
imp 8838 528
imp 8839 6
imp 8840 6
imp 193 8841
imp 8842 6
imp 8843 6
all 8844
imp 8845 6
imp 8846 6
all 8847
imp 8848 6
imp 1578 8849
all 8850
imp 8851 6
imp 1794 8852
imp 8853 6
imp 8854 6
imp 159 8855
imp 8856 6
imp 8857 6
all 8858
imp 8859 6
imp 8860 6
all 8861
imp 8862 6
imp 8863 1964
imp 1782 8864
imp 8821 8865
all 8866
all 8867
all 8868
all 8869
all 8870
all 8871
= 2817 1733
imp 8873 6
all 8874
imp 8875 6
imp 8876 6
imp 1731 8877
imp 8878 6
imp 8879 2095
imp 8880 6
imp 8881 6
imp 1993 8882
imp 8883 6
imp 8884 6
all 8885
imp 8886 6
imp 8887 6
all 8888
imp 8889 6
imp 8890 6
all 8891
imp 8892 6
imp 8893 6
all 8894
imp 8895 6
imp 8896 528
imp 8897 6
imp 8898 6
imp 193 8899
imp 8900 6
imp 8901 6
all 8902
imp 8903 6
imp 8904 6
all 8905
imp 8906 6
imp 1977 8907
all 8908
imp 8909 6
imp 134 8910
imp 8911 6
imp 8912 6
imp 159 8913
imp 8914 6
imp 8915 6
all 8916
imp 8917 6
imp 8918 6
all 8919
imp 8920 6
imp 8921 2268
all 8922
all 8923
all 8924
all 8925
imp 8872 8926
all 8927
all 8928
all 8929
all 8930
mp 2280 2613 2613
spec 2279 20 8932
spec 8931 13 8933
spec 8772 40 8934
spec 8613 33 8935
spec 8313 177 8936
spec 8028 117 8937
imp 210 1151
imp 8939 6
imp 8940 6
all 8941
imp 8942 6
imp 8943 6
all 8944
imp 8945 6
imp 8946 528
imp 8947 6
imp 8948 6
imp 193 8949
imp 8950 6
imp 8951 6
all 8952
imp 8953 6
imp 8954 6
all 8955
imp 8956 6
imp 1024 8957
all 8958
imp 8959 6
imp 1196 8960
imp 8961 6
imp 8962 6
imp 159 8963
imp 8964 6
imp 8965 6
all 8966
imp 8967 6
imp 8968 6
all 8969
imp 8970 6
imp 8971 2347
imp 5419 8972
imp 2741 8973
all 8974
all 8975
all 8976
imp 8977 7932
imp 1196 1173
imp 8979 6
imp 8980 6
imp 159 8981
imp 8982 6
imp 8983 6
all 8984
imp 8985 6
imp 8986 6
all 8987
imp 8988 6
imp 8989 2347
imp 5208 8990
imp 2285 8991
all 8992
all 8993
all 8994
imp 8995 8221
all 8996
* 115 328
s 8998
= 12 8999
imp 9000 6
all 9001
imp 9002 6
* 2 8999
+ 9004 10
= 211 9005
imp 9006 6
all 9007
imp 9008 6
imp 9009 6
imp 9003 9010
imp 9011 6
imp 9012 1151
imp 9013 6
imp 9014 6
all 9015
imp 9016 6
imp 9017 6
all 9018
imp 9019 6
imp 9020 528
imp 9021 6
imp 9022 6
imp 193 9023
imp 9024 6
imp 9025 6
all 9026
imp 9027 6
imp 9028 6
all 9029
imp 9030 6
imp 1024 9031
all 9032
imp 9033 6
imp 1020 9034
imp 9035 6
imp 9036 6
imp 159 9037
imp 9038 6
imp 9039 6
all 9040
imp 9041 6
imp 9042 6
all 9043
imp 9044 6
= 221 2304
imp 9046 6
all 9047
imp 9048 6
imp 9049 6
imp 2302 9050
imp 9051 6
imp 9052 1151
imp 9053 6
imp 9054 6
all 9055
imp 9056 6
imp 9057 6
all 9058
imp 9059 6
imp 9060 528
imp 9061 6
imp 9062 6
imp 193 9063
imp 9064 6
imp 9065 6
all 9066
imp 9067 6
imp 9068 6
all 9069
imp 9070 6
imp 1024 9071
all 9072
imp 9073 6
imp 1196 9074
imp 9075 6
imp 9076 6
imp 159 9077
imp 9078 6
imp 9079 6
all 9080
imp 9081 6
imp 9082 6
all 9083
imp 9084 6
imp 9085 2347
imp 9045 9086
imp 2285 9087
all 9088
all 9089
all 9090
imp 9091 8513
all 9092
all 9093
* 115 211
s 9095
= 12 9096
imp 9097 6
all 9098
imp 9099 6
* 2 9096
+ 9101 10
= 2624 9102
imp 9103 6
all 9104
imp 9105 6
imp 9106 6
imp 9100 9107
imp 9108 6
imp 9109 1151
imp 9110 6
imp 9111 6
all 9112
imp 9113 6
imp 9114 6
all 9115
imp 9116 6
imp 9117 528
imp 9118 6
imp 9119 6
imp 193 9120
imp 9121 6
imp 9122 6
all 9123
imp 9124 6
imp 9125 6
all 9126
imp 9127 6
imp 1024 9128
all 9129
imp 9130 6
imp 1020 9131
imp 9132 6
imp 9133 6
imp 159 9134
imp 9135 6
imp 9136 6
all 9137
imp 9138 6
imp 9139 6
all 9140
imp 9141 6
imp 9142 2348
imp 2285 9143
all 9144
all 9145
all 9146
imp 9147 8721
all 9148
all 9149
all 9150
= 340 1204
imp 9152 6
all 9153
imp 9154 6
imp 9155 6
imp 1202 9156
imp 9157 6
imp 9158 1151
imp 9159 6
imp 9160 6
all 9161
imp 9162 6
imp 9163 6
all 9164
imp 9165 6
imp 9166 528
imp 9167 6
imp 9168 6
imp 193 9169
imp 9170 6
imp 9171 6
all 9172
imp 9173 6
imp 9174 6
all 9175
imp 9176 6
imp 1024 9177
all 9178
imp 9179 6
imp 1020 9180
imp 9181 6
imp 9182 6
imp 159 9183
imp 9184 6
imp 9185 6
all 9186
imp 9187 6
imp 9188 6
all 9189
imp 9190 6
imp 9191 2348
imp 2285 9192
all 9193
all 9194
all 9195
imp 9196 8872
all 9197
all 9198
all 9199
all 9200
mp 2360 2613 2613
spec 2359 20 9202
spec 9201 13 9203
spec 9151 40 9204
spec 9094 33 9205
spec 8997 177 9206
spec 8978 117 9207
* 11 4
s 9209
= 32 9210
imp 9211 6
all 9212
imp 9213 6
* 2 9210
+ 9215 30
= 566 9216
imp 9217 6
all 9218
imp 9219 6
imp 9220 6
imp 9214 9221
imp 9222 6
imp 9223 3994
imp 3144 9224
all 9225
all 9226
imp 5132 4015
imp 3144 9228
all 9229
all 9230
imp 1196 5197
imp 9232 6
imp 9233 6
imp 159 9234
imp 9235 6
imp 9236 6
all 9237
imp 9238 6
imp 9239 6
all 9240
imp 9241 6
imp 9242 4854
imp 9142 9243
imp 4058 9244
all 9245
all 9246
all 9247
imp 9248 6
imp 4851 9249
imp 9250 6
imp 9251 6
imp 9231 9252
imp 9253 6
imp 9254 6
imp 9227 9255
imp 9256 6
imp 9257 6
imp 3953 9258
imp 9259 6
imp 9260 6
all 9261
imp 9262 6
imp 9263 6
all 9264
imp 9265 6
imp 9266 6
all 9267
imp 9268 6
imp 9269 6
all 9270
imp 9271 6
* 11 566
s 9273
= 32 9274
imp 9275 6
all 9276
imp 9277 6
* 2 9274
+ 9279 30
= 377 9280
imp 9281 6
all 9282
imp 9283 6
imp 9284 6
imp 9278 9285
imp 9286 6
imp 9287 4441
imp 3588 9288
all 9289
all 9290
= 4 909
imp 9292 6
all 9293
imp 9294 6
imp 9295 6
imp 907 9296
imp 9297 6
imp 9298 4462
imp 3588 9299
all 9300
all 9301
+ 1061 2
= 9303 4475
imp 9304 6
all 9305
imp 9306 6
+ 4480 194
= 10 9308
imp 9309 6
all 9310
imp 9311 6
imp 9312 6
imp 9307 9313
imp 9314 6
imp 9315 6
imp 4473 9316
imp 9317 6
imp 9318 6
imp 70 9319
imp 9320 6
imp 9321 6
all 9322
imp 9323 6
imp 9324 6
all 9325
imp 9326 6
* 115 2624
s 9328
= 12 9329
imp 9330 6
all 9331
imp 9332 6
* 2 9329
+ 9334 10
= 340 9335
imp 9336 6
all 9337
imp 9338 6
imp 9339 6
imp 9333 9340
imp 9341 6
imp 9342 1151
imp 9343 6
imp 9344 6
all 9345
imp 9346 6
imp 9347 6
all 9348
imp 9349 6
imp 9350 528
imp 9351 6
imp 9352 6
imp 193 9353
imp 9354 6
imp 9355 6
all 9356
imp 9357 6
imp 9358 6
all 9359
imp 9360 6
imp 1024 9361
all 9362
imp 9363 6
imp 1020 9364
imp 9365 6
imp 9366 6
imp 159 9367
imp 9368 6
imp 9369 6
all 9370
imp 9371 6
imp 9372 6
all 9373
imp 9374 6
= 211 1204
imp 9376 6
all 9377
imp 9378 6
imp 9379 6
imp 1202 9380
imp 9381 6
imp 9382 1151
imp 9383 6
imp 9384 6
all 9385
imp 9386 6
imp 9387 6
all 9388
imp 9389 6
imp 9390 528
imp 9391 6
imp 9392 6
imp 193 9393
imp 9394 6
imp 9395 6
all 9396
imp 9397 6
imp 9398 6
all 9399
imp 9400 6
imp 1024 9401
all 9402
imp 9403 6
imp 1196 9404
imp 9405 6
imp 9406 6
imp 159 9407
imp 9408 6
imp 9409 6
all 9410
imp 9411 6
imp 9412 6
all 9413
imp 9414 6
* 10 194
+ 2 9416
= 30 9417
imp 9415 9418
imp 9375 9419
imp 4504 9420
all 9421
all 9422
all 9423
imp 9424 6
imp 9327 9425
imp 9426 6
imp 9427 6
imp 9302 9428
imp 9429 6
imp 9430 6
imp 9291 9431
imp 9432 6
imp 9433 6
imp 4389 9434
imp 9435 6
imp 9436 6
all 9437
imp 9438 6
imp 9439 6
all 9440
imp 9441 6
imp 9442 6
all 9443
imp 9444 6
imp 9445 6
all 9446
imp 9447 6
= 201 2384
imp 9449 6
all 9450
imp 9451 6
imp 9452 6
imp 2382 9453
imp 9454 6
imp 9455 1151
imp 9456 6
imp 9457 6
all 9458
imp 9459 6
imp 9460 6
all 9461
imp 9462 6
imp 9463 528
imp 9464 6
imp 9465 6
imp 193 9466
imp 9467 6
imp 9468 6
all 9469
imp 9470 6
imp 9471 6
all 9472
imp 9473 6
imp 1024 9474
all 9475
imp 9476 6
imp 1196 9477
imp 9478 6
imp 9479 6
imp 159 9480
imp 9481 6
imp 9482 6
all 9483
imp 9484 6
imp 9485 6
all 9486
imp 9487 6
imp 9488 5462
imp 5419 9489
imp 2741 9490
all 9491
all 9492
all 9493
imp 9448 9494
= 3 222
imp 9496 6
all 9497
imp 9498 6
imp 9499 641
all 9500
all 9501
all 9502
* 11 377
s 9504
= 32 9505
imp 9506 6
all 9507
imp 9508 6
* 2 9505
+ 9510 30
= 194 9511
imp 9512 6
all 9513
imp 9514 6
imp 9515 6
imp 9509 9516
imp 9517 6
= 666 5676
imp 9519 6
all 9520
imp 9521 6
+ 5681 20
= 10 9523
imp 9524 6
all 9525
imp 9526 6
imp 9527 6
imp 9522 9528
imp 9529 6
imp 9530 6
imp 5673 9531
imp 9532 6
imp 9533 6
imp 70 9534
imp 9535 6
imp 9536 6
all 9537
imp 9538 6
imp 9539 6
all 9540
imp 9541 6
imp 9542 880
imp 9543 6
imp 9544 6
all 9545
imp 9546 6
imp 9547 6
all 9548
imp 9549 6
imp 9550 6
all 9551
imp 9552 6
imp 9553 6
all 9554
imp 9555 6
imp 9556 6
all 9557
imp 9558 6
imp 9518 9559
imp 4023 9560
all 9561
all 9562
imp 9542 943
imp 9564 6
imp 9565 6
all 9566
imp 9567 6
imp 9568 6
all 9569
imp 9570 6
imp 9571 6
all 9572
imp 9573 6
imp 9574 6
all 9575
imp 9576 6
imp 9577 6
all 9578
imp 9579 6
imp 916 9580
imp 4023 9581
all 9582
all 9583
= 12 329
imp 9585 6
all 9586
imp 9587 6
imp 9588 111
all 9589
all 9590
= 1585 7228
imp 9592 6
all 9593
imp 9594 6
+ 7233 201
= 10 9596
imp 9597 6
all 9598
imp 9599 6
imp 9600 6
imp 9595 9601
imp 9602 6
imp 9603 6
imp 9591 9604
imp 9605 6
imp 9606 6
imp 70 9607
imp 9608 6
imp 9609 6
all 9610
imp 9611 6
imp 9612 6
all 9613
imp 9614 6
= 1001 222
imp 9616 6
all 9617
imp 9618 6
* 115 340
s 9620
= 12 9621
imp 9622 6
all 9623
imp 9624 6
* 2 9621
+ 9626 10
= 3245 9627
imp 9628 6
all 9629
imp 9630 6
imp 9631 6
imp 9625 9632
imp 9633 6
imp 9634 1151
imp 9635 6
imp 9636 6
all 9637
imp 9638 6
imp 9639 6
all 9640
imp 9641 6
imp 9642 528
imp 9643 6
imp 9644 6
imp 193 9645
imp 9646 6
imp 9647 6
all 9648
imp 9649 6
imp 9650 6
all 9651
imp 9652 6
imp 1024 9653
all 9654
imp 9655 6
imp 1020 9656
imp 9657 6
imp 9658 6
imp 159 9659
imp 9660 6
imp 9661 6
all 9662
imp 9663 6
imp 9664 6
all 9665
imp 9666 6
* 10 201
+ 2 9668
= 30 9669
imp 1244 9670
imp 9667 9671
imp 9619 9672
all 9673
all 9674
all 9675
imp 9676 6
imp 9615 9677
imp 9678 6
imp 9679 6
imp 9584 9680
imp 9681 6
imp 9682 6
imp 9563 9683
imp 9684 6
imp 9685 6
imp 9503 9686
imp 9687 6
imp 9688 6
all 9689
imp 9690 6
imp 9691 6
all 9692
imp 9693 6
imp 9694 6
all 9695
imp 9696 6
imp 9697 6
all 9698
imp 9699 6
imp 2424 5211
imp 5208 9701
imp 3179 9702
all 9703
all 9704
all 9705
imp 9700 9706
all 9707
= 3 329
imp 9709 6
all 9710
imp 9711 6
imp 9712 641
all 9713
all 9714
all 9715
= 201 657
imp 9717 6
all 9718
imp 9719 6
imp 9720 6
imp 655 9721
imp 9722 6
= 666 2821
imp 9724 6
all 9725
imp 9726 6
+ 2826 20
= 10 9728
imp 9729 6
all 9730
imp 9731 6
imp 9732 6
imp 9727 9733
imp 9734 6
imp 9735 6
imp 2816 9736
imp 9737 6
imp 9738 6
imp 70 9739
imp 9740 6
imp 9741 6
all 9742
imp 9743 6
imp 9744 6
all 9745
imp 9746 6
imp 9747 880
imp 9748 6
imp 9749 6
all 9750
imp 9751 6
imp 9752 6
all 9753
imp 9754 6
imp 9755 6
all 9756
imp 9757 6
imp 9758 6
all 9759
imp 9760 6
imp 9761 6
all 9762
imp 9763 6
imp 9723 9764
imp 4470 9765
all 9766
all 9767
imp 9747 943
imp 9769 6
imp 9770 6
all 9771
imp 9772 6
imp 9773 6
all 9774
imp 9775 6
imp 9776 6
all 9777
imp 9778 6
imp 9779 6
all 9780
imp 9781 6
imp 9782 6
all 9783
imp 9784 6
imp 916 9785
imp 4470 9786
all 9787
all 9788
= 6007 2463
imp 9790 6
all 9791
imp 9792 6
+ 2468 1031
= 10 9794
imp 9795 6
all 9796
imp 9797 6
imp 9798 6
imp 9793 9799
imp 9800 6
imp 9801 6
imp 2460 9802
imp 9803 6
imp 9804 6
imp 70 9805
imp 9806 6
imp 9807 6
all 9808
imp 9809 6
imp 9810 6
all 9811
imp 9812 6
= 1001 329
imp 9814 6
all 9815
imp 9816 6
= 331 1033
imp 9818 6
all 9819
imp 9820 6
imp 9821 6
imp 1030 9822
imp 9823 6
imp 9824 1151
imp 9825 6
imp 9826 6
all 9827
imp 9828 6
imp 9829 6
all 9830
imp 9831 6
imp 9832 528
imp 9833 6
imp 9834 6
imp 193 9835
imp 9836 6
imp 9837 6
all 9838
imp 9839 6
imp 9840 6
all 9841
imp 9842 6
imp 1024 9843
all 9844
imp 9845 6
imp 1020 9846
imp 9847 6
imp 9848 6
imp 159 9849
imp 9850 6
imp 9851 6
all 9852
imp 9853 6
imp 9854 6
all 9855
imp 9856 6
* 10 1031
+ 2 9858
= 30 9859
imp 1244 9860
imp 9857 9861
imp 9817 9862
all 9863
all 9864
all 9865
imp 9866 6
imp 9813 9867
imp 9868 6
imp 9869 6
imp 9789 9870
imp 9871 6
imp 9872 6
imp 9768 9873
imp 9874 6
imp 9875 6
imp 9716 9876
imp 9877 6
imp 9878 6
all 9879
imp 9880 6
imp 9881 6
all 9882
imp 9883 6
imp 9884 6
all 9885
imp 9886 6
imp 9887 6
all 9888
imp 9889 6
= 211 2304
imp 9891 6
all 9892
imp 9893 6
imp 9894 6
imp 2302 9895
imp 9896 6
imp 9897 1151
imp 9898 6
imp 9899 6
all 9900
imp 9901 6
imp 9902 6
all 9903
imp 9904 6
imp 9905 528
imp 9906 6
imp 9907 6
imp 193 9908
imp 9909 6
imp 9910 6
all 9911
imp 9912 6
imp 9913 6
all 9914
imp 9915 6
imp 1024 9916
all 9917
imp 9918 6
imp 1020 9919
imp 9920 6
imp 9921 6
imp 159 9922
imp 9923 6
imp 9924 6
all 9925
imp 9926 6
imp 9927 6
all 9928
imp 9929 6
imp 2424 5002
imp 9930 9931
imp 3622 9932
all 9933
all 9934
all 9935
imp 9890 9936
all 9937
all 9938
= 3 2010
imp 9940 6
all 9941
imp 9942 6
imp 9943 641
all 9944
all 9945
all 9946
= 666 3261
imp 9948 6
all 9949
imp 9950 6
+ 3266 20
= 10 9952
imp 9953 6
all 9954
imp 9955 6
imp 9956 6
imp 9951 9957
imp 9958 6
imp 9959 6
imp 3256 9960
imp 9961 6
imp 9962 6
imp 70 9963
imp 9964 6
imp 9965 6
all 9966
imp 9967 6
imp 9968 6
all 9969
imp 9970 6
imp 9971 880
imp 9972 6
imp 9973 6
all 9974
imp 9975 6
imp 9976 6
all 9977
imp 9978 6
imp 9979 6
all 9980
imp 9981 6
imp 9982 6
all 9983
imp 9984 6
imp 9985 6
all 9986
imp 9987 6
imp 664 9988
imp 9588 9989
all 9990
all 9991
imp 9971 943
imp 9993 6
imp 9994 6
all 9995
imp 9996 6
imp 9997 6
all 9998
imp 9999 6
imp 10000 6
all 10001
imp 10002 6
imp 10003 6
all 10004
imp 10005 6
imp 10006 6
all 10007
imp 10008 6
imp 916 10009
imp 9588 10010
all 10011
all 10012
= 5651 2635
imp 10014 6
all 10015
imp 10016 6
+ 2640 221
= 10 10018
imp 10019 6
all 10020
imp 10021 6
imp 10022 6
imp 10017 10023
imp 10024 6
imp 10025 6
imp 2632 10026
imp 10027 6
imp 10028 6
imp 70 10029
imp 10030 6
imp 10031 6
all 10032
imp 10033 6
imp 10034 6
all 10035
imp 10036 6
= 1001 2010
imp 10038 6
all 10039
imp 10040 6
* 10 221
+ 2 10042
= 30 10043
imp 1244 10044
imp 1184 10045
imp 10041 10046
all 10047
all 10048
all 10049
imp 10050 6
imp 10037 10051
imp 10052 6
imp 10053 6
imp 10013 10054
imp 10055 6
imp 10056 6
imp 9992 10057
imp 10058 6
imp 10059 6
imp 9947 10060
imp 10061 6
imp 10062 6
all 10063
imp 10064 6
imp 10065 6
all 10066
imp 10067 6
imp 10068 6
all 10069
imp 10070 6
imp 10071 6
all 10072
imp 10073 6
imp 2424 4854
imp 2376 10075
imp 4058 10076
all 10077
all 10078
all 10079
imp 10074 10080
all 10081
all 10082
all 10083
= 3 2625
imp 10085 6
all 10086
imp 10087 6
imp 10088 641
all 10089
all 10090
all 10091
= 666 3700
imp 10093 6
all 10094
imp 10095 6
+ 3705 20
= 10 10097
imp 10098 6
all 10099
imp 10100 6
imp 10101 6
imp 10096 10102
imp 10103 6
imp 10104 6
imp 3697 10105
imp 10106 6
imp 10107 6
imp 70 10108
imp 10109 6
imp 10110 6
all 10111
imp 10112 6
imp 10113 6
all 10114
imp 10115 6
imp 10116 880
imp 10117 6
imp 10118 6
all 10119
imp 10120 6
imp 10121 6
all 10122
imp 10123 6
imp 10124 6
all 10125
imp 10126 6
imp 10127 6
all 10128
imp 10129 6
imp 10130 6
all 10131
imp 10132 6
imp 664 10133
imp 2457 10134
all 10135
all 10136
imp 10116 943
imp 10138 6
imp 10139 6
all 10140
imp 10141 6
imp 10142 6
all 10143
imp 10144 6
imp 10145 6
all 10146
imp 10147 6
imp 10148 6
all 10149
imp 10150 6
imp 10151 6
all 10152
imp 10153 6
imp 916 10154
imp 2457 10155
all 10156
all 10157
= 972 2013
imp 10159 6
all 10160
imp 10161 6
+ 2018 258
= 10 10163
imp 10164 6
all 10165
imp 10166 6
imp 10167 6
imp 10162 10168
imp 10169 6
imp 10170 6
imp 2009 10171
imp 10172 6
imp 10173 6
imp 70 10174
imp 10175 6
imp 10176 6
all 10177
imp 10178 6
imp 10179 6
all 10180
imp 10181 6
= 1001 2625
imp 10183 6
all 10184
imp 10185 6
imp 10186 1249
all 10187
all 10188
all 10189
imp 10190 6
imp 10182 10191
imp 10192 6
imp 10193 6
imp 10158 10194
imp 10195 6
imp 10196 6
imp 10137 10197
imp 10198 6
imp 10199 6
imp 10092 10200
imp 10201 6
imp 10202 6
all 10203
imp 10204 6
imp 10205 6
all 10206
imp 10207 6
imp 10208 6
all 10209
imp 10210 6
imp 10211 6
all 10212
imp 10213 6
imp 4504 2429
all 10215
all 10216
all 10217
imp 10214 10218
all 10219
all 10220
all 10221
all 10222
mp 2440 2613 2613
spec 2439 698 10224
spec 10223 117 10225
spec 10084 20 10226
spec 9939 13 10227
spec 9708 40 10228
spec 9495 33 10229
mp 9272 10230 2613
mp 2573 9208 10231
mp 7579 8938 10232
spec 7226 0 10233
spec 7136 10 10234
spec 7131 30 10235
spec 7127 2 10236
mp 5767 10237 2613
mp 5821 10238 2613
mp 5880 10239 2613
mp 5884 7124 10240
intro 10241
mp 5887 7123 10242
intro 10243
mp 5890 7122 10244
intro 10245
mp 5893 7121 10246
intro 10247
mp 7119 7120 10248
intro 10249
mp 7070 7071 10250
intro 10251
mp 7031 2613 10252
intro 10253
gen 10254
mp 6826 6846 10255
intro 10256
dne 10257
mp 6824 2613 10258
intro 10259
gen 10260
mp 6533 6706 10261
intro 10262
dne 10263
mp 6458 2613 10264
intro 10265
gen 10266
mp 6000 6288 10267
intro 10268
dne 10269
gen 10270
mp 5903 5908 10271
intro 10272
mp 5906 5907 10273
intro 10274
mp 5627 5628 10275
intro 10276
mp 5315 5316 10277
intro 10278
mp 5116 5117 10279
intro 10280
mp 4922 4923 10281
intro 10282
mp 4827 2613 10283
intro 10284
gen 10285
mp 2599 2613 10286
intro 10287
dne 10288
mp 4381 2613 10289
intro 10290
gen 10291
mp 2602 2613 10292
intro 10293
dne 10294
mp 3945 2613 10295
intro 10296
gen 10297
mp 2605 2613 10298
intro 10299
dne 10300
mp 3499 2613 10301
intro 10302
gen 10303
mp 2608 2613 10304
intro 10305
dne 10306
mp 3066 2613 10307
intro 10308
gen 10309
mp 2611 2615 10310
intro 10311
dne 10312
gen 10313
intro 10314
intro 10315
intro 10316
intro 10317
intro 10318
intro 10319
intro 10320
intro 2613
mp 2441 10321 10322
intro 10323
mp 2361 10324 10322
intro 10325
mp 2281 10326 10322
intro 10327
mp 1558 10328 10322
intro 10329
mp 1481 10330 10322
intro 10331
mp 1294 10332 10322"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (Peanis.negative target).denote Peanis.emptyEnv :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (Peanis.translate target).denote Peanis.emptyEnv :=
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
