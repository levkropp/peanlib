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
v n5
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n1
s 10
+ 11 2
v n3
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n4
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
z
s 30
s 31
+ 32 2
* 31 10
s 34
= 33 35
imp 36 6
all 37
imp 38 6
* 2 35
+ 40 31
= 0 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 39 46
imp 47 6
v n14
= 3 49
imp 50 6
all 51
imp 52 6
* 1 10
s 54
+ 55 2
s 1
* 57 13
s 58
= 56 59
imp 60 6
all 61
imp 62 6
* 2 59
+ 64 54
= 20 65
imp 66 6
all 67
imp 68 6
imp 69 6
imp 63 70
imp 71 6
imp 29 72
imp 53 73
all 74
all 75
v n7
s 77
+ 78 2
v n12
s 80
* 81 10
s 82
= 79 83
imp 84 6
all 85
imp 86 6
* 2 83
+ 88 77
= 0 89
imp 90 6
all 91
imp 92 6
imp 93 6
imp 87 94
imp 95 6
imp 96 6
imp 76 97
imp 98 6
imp 99 6
imp 48 100
imp 101 6
imp 102 6
all 103
imp 104 6
imp 105 6
all 106
imp 107 6
v n11
s 109
= 3 110
imp 111 6
all 112
imp 113 6
imp 114 73
all 115
all 116
v n6
s 118
+ 119 2
v n9
s 121
s 122
* 123 10
s 124
= 120 125
imp 126 6
all 127
imp 128 6
* 2 125
+ 130 118
= 0 131
imp 132 6
all 133
imp 134 6
imp 135 6
imp 129 136
imp 137 6
imp 138 6
imp 117 139
imp 140 6
imp 141 6
imp 48 142
imp 143 6
imp 144 6
all 145
imp 146 6
imp 147 6
all 148
imp 149 6
= 13 30
= 0 30
imp 151 152
+ 31 2
= 154 20
imp 155 6
all 156
imp 157 6
= 12 4
imp 159 6
all 160
imp 161 6
* 20 13
+ 163 2
= 164 4
imp 165 6
imp 162 166
imp 167 6
imp 168 6
all 169
imp 170 6
imp 158 171
imp 172 6
imp 153 173
imp 174 6
= 79 77
imp 176 6
all 177
imp 178 6
= 10 30
imp 179 180
+ 77 2
= 182 77
imp 183 6
all 184
imp 185 6
v n10
+ 187 13
= 188 187
v n15
= 3 190
imp 191 6
all 192
imp 193 6
imp 194 73
all 195
all 196
s 4
+ 198 2
v n13
s 200
* 201 10
s 202
= 199 203
imp 204 6
all 205
imp 206 6
* 2 203
+ 208 4
= 0 209
imp 210 6
all 211
imp 212 6
imp 213 6
imp 207 214
imp 215 6
imp 216 6
imp 197 217
imp 218 6
imp 219 6
imp 48 220
imp 221 6
imp 222 6
all 223
imp 224 6
imp 225 6
all 226
imp 227 6
s 20
+ 229 2
= 230 203
imp 231 6
all 232
imp 233 6
+ 208 20
= 0 235
imp 236 6
all 237
imp 238 6
imp 239 6
imp 234 240
imp 241 6
imp 242 6
imp 197 243
imp 244 6
imp 245 6
imp 48 246
imp 247 6
imp 248 6
all 249
imp 250 6
imp 251 6
all 252
imp 253 6
v n8
= 3 255
imp 256 6
all 257
imp 258 6
imp 259 73
all 260
all 261
s 13
+ 263 2
* 119 10
s 265
= 264 266
imp 267 6
all 268
imp 269 6
* 2 266
+ 271 13
= 0 272
imp 273 6
all 274
imp 275 6
imp 276 6
imp 270 277
imp 278 6
imp 279 6
imp 262 280
imp 281 6
imp 282 6
imp 48 283
imp 284 6
imp 285 6
all 286
imp 287 6
imp 288 6
all 289
imp 290 6
* 10 2
* 292 4
= 293 0
imp 294 6
imp 291 295
imp 296 6
imp 297 6
imp 254 298
imp 299 6
imp 300 6
imp 228 301
imp 302 6
imp 303 6
imp 189 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 309 6
all 310
imp 311 6
imp 312 6
all 313
imp 314 6
imp 315 6
all 316
imp 317 6
imp 186 318
imp 319 6
imp 181 320
imp 321 6
* 78 109
s 323
= 12 324
imp 325 6
all 326
imp 327 6
* 2 324
+ 329 10
= 80 330
imp 331 6
all 332
imp 333 6
imp 334 6
imp 328 335
imp 336 6
* 0 10
* 338 2
= 4 339
imp 340 6
imp 337 341
imp 342 6
imp 343 6
imp 322 344
imp 345 6
imp 346 6
imp 175 347
imp 348 6
imp 349 6
imp 150 350
imp 351 6
imp 352 6
imp 108 353
imp 354 6
imp 355 6
all 356
imp 357 6
imp 358 6
all 359
imp 360 6
imp 361 6
all 362
imp 363 6
imp 364 6
all 365
imp 366 6
imp 367 6
all 368
imp 369 6
imp 29 370
imp 9 371
all 372
all 373
imp 374 6
all 375
imp 376 6
imp 377 6
all 378
imp 379 6
all 380
all 381
all 382
= 264 121
imp 384 6
all 385
imp 386 6
* 263 80
s 388
= 3 389
imp 390 6
all 391
imp 392 6
* 2 389
+ 394 0
= 200 395
imp 396 6
all 397
imp 398 6
imp 399 6
imp 393 400
imp 401 6
* 263 187
s 403
= 12 404
imp 405 6
all 406
imp 407 6
* 2 404
+ 409 10
= 109 410
imp 411 6
all 412
imp 413 6
imp 414 6
imp 408 415
imp 416 6
= 292 30
s 187
= 3 419
imp 420 6
all 421
imp 422 6
imp 423 73
all 424
all 425
s 255
s 427
* 428 10
s 429
= 199 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 4
= 0 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
imp 443 6
imp 426 444
imp 445 6
imp 446 6
imp 48 447
imp 448 6
imp 449 6
all 450
imp 451 6
imp 452 6
all 453
imp 454 6
= 154 35
imp 456 6
all 457
imp 458 6
+ 40 30
= 0 460
imp 461 6
all 462
imp 463 6
imp 464 6
imp 459 465
imp 466 6
* 427 10
s 468
= 230 469
imp 470 6
all 471
imp 472 6
* 2 469
+ 474 20
= 0 475
imp 476 6
all 477
imp 478 6
imp 479 6
imp 473 480
imp 481 6
= 12 121
imp 483 6
all 484
imp 485 6
* 263 20
s 487
= 3 488
imp 489 6
all 490
imp 491 6
* 2 488
+ 493 0
= 4 494
imp 495 6
all 496
imp 497 6
imp 498 6
imp 492 499
imp 500 6
v n22
* 198 502
s 503
= 3 504
imp 505 6
all 506
imp 507 6
v n23
* 2 504
+ 510 0
= 509 511
imp 512 6
all 513
imp 514 6
imp 515 6
imp 508 516
imp 517 6
v n21
= 3 519
imp 520 6
all 521
imp 522 6
imp 523 73
all 524
all 525
v n19
s 527
* 528 10
s 529
= 120 530
imp 531 6
all 532
imp 533 6
* 2 530
+ 535 118
= 0 536
imp 537 6
all 538
imp 539 6
imp 540 6
imp 534 541
imp 542 6
imp 543 6
imp 526 544
imp 545 6
imp 546 6
imp 48 547
imp 548 6
imp 549 6
all 550
imp 551 6
imp 552 6
all 553
imp 554 6
= 3 201
imp 556 6
all 557
imp 558 6
imp 559 73
all 560
all 561
s 110
* 563 10
s 564
= 199 565
imp 566 6
all 567
imp 568 6
* 2 565
+ 570 4
= 0 571
imp 572 6
all 573
imp 574 6
imp 575 6
imp 569 576
imp 577 6
imp 578 6
imp 562 579
imp 580 6
imp 581 6
imp 48 582
imp 583 6
imp 584 6
all 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 152 180
= 154 13
imp 592 6
all 593
imp 594 6
= 12 20
imp 596 6
all 597
imp 598 6
* 13 0
+ 600 2
= 601 20
imp 602 6
imp 599 603
imp 604 6
imp 605 6
all 606
imp 607 6
imp 595 608
imp 609 6
imp 591 610
imp 611 6
v n17
s 613
s 614
+ 615 2
= 616 121
imp 617 6
all 618
imp 619 6
= 2 30
imp 620 621
+ 121 2
= 623 614
imp 624 6
all 625
imp 626 6
+ 80 13
v n20
s 629
= 628 630
v n25
s 632
= 3 633
imp 634 6
all 635
imp 636 6
imp 637 73
all 638
all 639
s 509
s 641
* 642 10
s 643
= 199 644
imp 645 6
all 646
imp 647 6
* 2 644
+ 649 4
= 0 650
imp 651 6
all 652
imp 653 6
imp 654 6
imp 648 655
imp 656 6
imp 657 6
imp 640 658
imp 659 6
imp 660 6
imp 48 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
= 3 613
imp 670 6
all 671
imp 672 6
imp 673 73
all 674
all 675
s 190
* 677 10
s 678
= 230 679
imp 680 6
all 681
imp 682 6
* 2 679
+ 684 20
= 0 685
imp 686 6
all 687
imp 688 6
imp 689 6
imp 683 690
imp 691 6
imp 692 6
imp 676 693
imp 694 6
imp 695 6
imp 48 696
imp 697 6
imp 698 6
all 699
imp 700 6
imp 701 6
all 702
imp 703 6
* 292 20
= 705 0
imp 706 6
imp 291 707
imp 708 6
imp 709 6
imp 704 710
imp 711 6
imp 712 6
imp 669 713
imp 714 6
imp 715 6
imp 631 716
imp 717 6
imp 718 6
all 719
imp 720 6
imp 721 6
all 722
imp 723 6
imp 724 6
all 725
imp 726 6
imp 727 6
all 728
imp 729 6
imp 627 730
imp 731 6
imp 622 732
imp 733 6
= 20 292
imp 735 6
imp 734 736
imp 737 6
imp 738 6
imp 612 739
imp 740 6
imp 741 6
imp 590 742
imp 743 6
imp 744 6
imp 555 745
imp 746 6
imp 747 6
all 748
imp 749 6
imp 750 6
all 751
imp 752 6
imp 753 6
all 754
imp 755 6
imp 756 6
all 757
imp 758 6
* 2 10
= 0 760
imp 761 6
imp 759 762
imp 763 6
imp 764 6
imp 518 765
imp 766 6
imp 767 6
all 768
imp 769 6
imp 770 6
all 771
imp 772 6
+ 0 10
s 774
+ 775 2
s 263
* 777 20
s 778
= 776 779
imp 780 6
all 781
imp 782 6
* 2 779
+ 784 774
= 4 785
imp 786 6
all 787
imp 788 6
imp 789 6
imp 783 790
imp 791 6
imp 792 6
imp 773 793
imp 794 6
imp 795 6
imp 501 796
imp 797 6
imp 798 6
all 799
imp 800 6
imp 801 6
all 802
imp 803 6
imp 486 804
all 805
imp 806 6
imp 482 807
imp 808 6
imp 809 6
imp 467 810
imp 811 6
imp 812 6
all 813
imp 814 6
imp 815 6
all 816
imp 817 6
= 264 469
imp 819 6
all 820
imp 821 6
+ 474 13
= 0 823
imp 824 6
all 825
imp 826 6
imp 827 6
imp 822 828
imp 829 6
* 198 629
s 831
= 3 832
imp 833 6
all 834
imp 835 6
* 2 832
+ 837 0
= 519 838
imp 839 6
all 840
imp 841 6
imp 842 6
imp 836 843
imp 844 6
imp 845 765
imp 846 6
imp 847 6
all 848
imp 849 6
imp 850 6
all 851
imp 852 6
imp 853 793
imp 854 6
imp 855 6
imp 501 856
imp 857 6
imp 858 6
all 859
imp 860 6
imp 861 6
all 862
imp 863 6
imp 486 864
all 865
imp 866 6
imp 830 867
imp 868 6
imp 869 6
imp 467 870
imp 871 6
imp 872 6
all 873
imp 874 6
imp 875 6
all 876
imp 877 6
+ 20 10
+ 0 2
+ 13 880
= 879 881
imp 882 6
imp 878 883
imp 884 6
imp 885 6
imp 818 886
imp 887 6
imp 888 6
imp 455 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 897 6
all 898
imp 899 6
imp 900 6
imp 418 901
imp 902 6
imp 417 903
imp 402 904
imp 387 905
all 906
all 907
all 908
* 1 118
s 910
= 12 911
imp 912 6
all 913
imp 914 6
* 2 911
+ 916 10
= 77 917
imp 918 6
all 919
imp 920 6
imp 921 6
imp 915 922
imp 923 6
= 79 679
imp 925 6
all 926
imp 927 6
+ 684 77
= 0 929
imp 930 6
all 931
imp 932 6
imp 933 6
imp 928 934
imp 935 6
imp 936 6
imp 676 937
imp 938 6
imp 939 6
imp 48 940
imp 941 6
imp 942 6
all 943
imp 944 6
imp 945 6
all 946
imp 947 6
v n16
* 78 949
s 950
= 12 951
imp 952 6
all 953
imp 954 6
* 2 951
+ 956 10
= 613 957
imp 958 6
all 959
imp 960 6
imp 961 6
imp 955 962
imp 963 6
imp 964 341
imp 965 6
imp 966 6
imp 322 967
imp 968 6
imp 969 6
imp 175 970
imp 971 6
imp 972 6
imp 150 973
imp 974 6
imp 975 6
imp 948 976
imp 977 6
imp 978 6
all 979
imp 980 6
imp 981 6
all 982
imp 983 6
imp 984 6
all 985
imp 986 6
imp 987 6
all 988
imp 989 6
imp 990 6
all 991
imp 992 6
imp 924 993
imp 259 994
all 995
all 996
* 1 20
s 998
= 12 999
imp 1000 6
all 1001
imp 1002 6
* 2 999
+ 1004 10
= 4 1005
imp 1006 6
all 1007
imp 1008 6
imp 1009 6
imp 1003 1010
imp 1011 6
* 78 49
s 1013
= 12 1014
imp 1015 6
all 1016
imp 1017 6
* 2 1014
+ 1019 10
= 190 1020
imp 1021 6
all 1022
imp 1023 6
imp 1024 6
imp 1018 1025
imp 1026 6
imp 1027 341
imp 1028 6
imp 1029 6
imp 322 1030
imp 1031 6
imp 1032 6
imp 175 1033
imp 1034 6
imp 1035 6
imp 150 1036
imp 1037 6
imp 1038 6
imp 948 1039
imp 1040 6
imp 1041 6
all 1042
imp 1043 6
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
all 1048
imp 1049 6
imp 1050 6
all 1051
imp 1052 6
imp 1053 6
all 1054
imp 1055 6
imp 1012 1056
imp 259 1057
all 1058
all 1059
= 3 187
imp 1061 6
all 1062
imp 1063 6
imp 1064 73
all 1065
all 1066
imp 830 6
imp 1067 1068
imp 1069 6
imp 1070 6
imp 48 1071
imp 1072 6
imp 1073 6
all 1074
imp 1075 6
imp 1076 6
all 1077
imp 1078 6
+ 13 2
= 1080 121
imp 1081 6
all 1082
imp 1083 6
* 198 10
s 1085
= 230 1086
imp 1087 6
all 1088
imp 1089 6
* 2 1086
+ 1091 20
= 0 1092
imp 1093 6
all 1094
imp 1095 6
imp 1096 6
imp 1090 1097
imp 1098 6
= 12 118
imp 1100 6
all 1101
imp 1102 6
* 198 49
s 1104
= 3 1105
imp 1106 6
all 1107
imp 1108 6
* 2 1105
+ 1110 0
= 190 1111
imp 1112 6
all 1113
imp 1114 6
imp 1115 6
imp 1109 1116
imp 1117 6
+ 419 2
= 1119 4
imp 1120 6
all 1121
imp 1122 6
imp 1123 621
+ 4 2
= 1125 187
imp 1126 6
all 1127
imp 1128 6
+ 255 13
= 1130 200
v n18
= 3 1132
imp 1133 6
all 1134
imp 1135 6
imp 1136 73
all 1137
all 1138
s 949
* 1140 10
s 1141
= 199 1142
imp 1143 6
all 1144
imp 1145 6
* 2 1142
+ 1147 4
= 0 1148
imp 1149 6
all 1150
imp 1151 6
imp 1152 6
imp 1146 1153
imp 1154 6
imp 1155 6
imp 1139 1156
imp 1157 6
imp 1158 6
imp 48 1159
imp 1160 6
imp 1161 6
all 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
= 3 200
imp 1168 6
all 1169
imp 1170 6
imp 1171 73
all 1172
all 1173
* 110 10
s 1175
= 230 1176
imp 1177 6
all 1178
imp 1179 6
* 2 1176
+ 1181 20
= 0 1182
imp 1183 6
all 1184
imp 1185 6
imp 1186 6
imp 1180 1187
imp 1188 6
imp 1189 6
imp 1174 1190
imp 1191 6
imp 1192 6
imp 48 1193
imp 1194 6
imp 1195 6
all 1196
imp 1197 6
imp 1198 6
all 1199
imp 1200 6
imp 1201 710
imp 1202 6
imp 1203 6
imp 1167 1204
imp 1205 6
imp 1206 6
imp 1131 1207
imp 1208 6
imp 1209 6
all 1210
imp 1211 6
imp 1212 6
all 1213
imp 1214 6
imp 1215 6
all 1216
imp 1217 6
imp 1218 6
all 1219
imp 1220 6
imp 1129 1221
imp 1222 6
imp 1124 1223
imp 1224 6
= 0 292
imp 1226 6
imp 1225 1227
imp 1228 6
imp 1229 6
imp 1118 1230
imp 1231 6
imp 1232 6
all 1233
imp 1234 6
imp 1235 6
all 1236
imp 1237 6
imp 1238 793
imp 1239 6
imp 1240 6
imp 501 1241
imp 1242 6
imp 1243 6
all 1244
imp 1245 6
imp 1246 6
all 1247
imp 1248 6
imp 1103 1249
all 1250
imp 1251 6
imp 1099 1252
imp 1253 6
imp 1254 6
imp 467 1255
imp 1256 6
imp 1257 6
all 1258
imp 1259 6
imp 1260 6
all 1261
imp 1262 6
= 264 1086
imp 1264 6
all 1265
imp 1266 6
+ 1091 13
= 0 1268
imp 1269 6
all 1270
imp 1271 6
imp 1272 6
imp 1267 1273
imp 1274 6
* 198 80
s 1276
= 3 1277
imp 1278 6
all 1279
imp 1280 6
* 2 1277
+ 1282 0
= 200 1283
imp 1284 6
all 1285
imp 1286 6
imp 1287 6
imp 1281 1288
imp 1289 6
imp 1290 1230
imp 1291 6
imp 1292 6
all 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
imp 1298 793
imp 1299 6
imp 1300 6
imp 501 1301
imp 1302 6
imp 1303 6
all 1304
imp 1305 6
imp 1306 6
all 1307
imp 1308 6
imp 1103 1309
all 1310
imp 1311 6
imp 1275 1312
imp 1313 6
imp 1314 6
imp 467 1315
imp 1316 6
imp 1317 6
all 1318
imp 1319 6
imp 1320 6
all 1321
imp 1322 6
* 0 13
+ 2 1324
= 10 1325
imp 1323 1326
imp 1263 1327
imp 1084 1328
all 1329
all 1330
all 1331
imp 1079 1332
imp 1060 1333
imp 997 1334
imp 909 1335
all 1336
all 1337
all 1338
all 1339
all 1340
all 1341
all 1342
all 1343
all 1344
all 1345
= 264 255
imp 1347 6
all 1348
imp 1349 6
* 263 118
s 1351
= 3 1352
imp 1353 6
all 1354
imp 1355 6
* 2 1352
+ 1357 0
= 77 1358
imp 1359 6
all 1360
imp 1361 6
imp 1362 6
imp 1356 1363
imp 1364 6
= 12 488
imp 1366 6
all 1367
imp 1368 6
+ 493 10
= 4 1370
imp 1371 6
all 1372
imp 1373 6
imp 1374 6
imp 1369 1375
imp 1376 6
* 198 949
s 1378
= 3 1379
imp 1380 6
all 1381
imp 1382 6
* 2 1379
+ 1384 0
= 613 1385
imp 1386 6
all 1387
imp 1388 6
imp 1389 6
imp 1383 1390
imp 1391 6
imp 1392 765
imp 1393 6
imp 1394 6
all 1395
imp 1396 6
imp 1397 6
all 1398
imp 1399 6
imp 1400 793
imp 1401 6
imp 1402 6
imp 501 1403
imp 1404 6
imp 1405 6
all 1406
imp 1407 6
imp 1408 6
all 1409
imp 1410 6
imp 486 1411
all 1412
imp 1413 6
imp 482 1414
imp 1415 6
imp 1416 6
imp 467 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
imp 1422 6
all 1423
imp 1424 6
imp 1118 765
imp 1426 6
imp 1427 6
all 1428
imp 1429 6
imp 1430 6
all 1431
imp 1432 6
imp 1433 793
imp 1434 6
imp 1435 6
imp 501 1436
imp 1437 6
imp 1438 6
all 1439
imp 1440 6
imp 1441 6
all 1442
imp 1443 6
imp 486 1444
all 1445
imp 1446 6
imp 830 1447
imp 1448 6
imp 1449 6
imp 467 1450
imp 1451 6
imp 1452 6
all 1453
imp 1454 6
imp 1455 6
all 1456
imp 1457 6
imp 1458 883
imp 1459 6
imp 1460 6
imp 1425 1461
imp 1462 6
imp 1463 6
imp 455 1464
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
imp 1475 6
imp 418 1476
imp 1477 6
imp 1377 1478
imp 1365 1479
imp 1350 1480
all 1481
all 1482
all 1483
imp 1484 6
all 1485
imp 1486 6
imp 1487 6
all 1488
imp 1489 6
imp 1490 6
all 1491
imp 1492 6
imp 1493 6
all 1494
imp 1495 6
all 1496
= 264 200
imp 1498 6
all 1499
imp 1500 6
imp 1501 1480
all 1502
all 1503
all 1504
= 3 80
imp 1506 6
all 1507
imp 1508 6
* 1 121
s 1510
= 12 1511
imp 1512 6
all 1513
imp 1514 6
* 2 1511
+ 1516 10
= 187 1517
imp 1518 6
all 1519
imp 1520 6
imp 1521 6
imp 1515 1522
imp 1523 6
= 79 530
imp 1525 6
all 1526
imp 1527 6
+ 535 77
= 0 1529
imp 1530 6
all 1531
imp 1532 6
imp 1533 6
imp 1528 1534
imp 1535 6
imp 1536 6
imp 526 1537
imp 1538 6
imp 1539 6
imp 48 1540
imp 1541 6
imp 1542 6
all 1543
imp 1544 6
imp 1545 6
all 1546
imp 1547 6
* 78 187
s 1549
= 12 1550
imp 1551 6
all 1552
imp 1553 6
* 2 1550
+ 1555 10
= 109 1556
imp 1557 6
all 1558
imp 1559 6
imp 1560 6
imp 1554 1561
imp 1562 6
imp 1563 341
imp 1564 6
imp 1565 6
imp 322 1566
imp 1567 6
imp 1568 6
imp 175 1569
imp 1570 6
imp 1571 6
imp 150 1572
imp 1573 6
imp 1574 6
imp 1548 1575
imp 1576 6
imp 1577 6
all 1578
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 1583 6
all 1584
imp 1585 6
imp 1586 6
all 1587
imp 1588 6
imp 1589 6
all 1590
imp 1591 6
imp 1524 1592
imp 1509 1593
all 1594
all 1595
* 1 77
s 1597
= 12 1598
imp 1599 6
all 1600
imp 1601 6
* 2 1598
+ 1603 10
= 255 1604
imp 1605 6
all 1606
imp 1607 6
imp 1608 6
imp 1602 1609
imp 1610 6
* 78 255
s 1612
= 12 1613
imp 1614 6
all 1615
imp 1616 6
* 2 1613
+ 1618 10
= 121 1619
imp 1620 6
all 1621
imp 1622 6
imp 1623 6
imp 1617 1624
imp 1625 6
imp 1626 341
imp 1627 6
imp 1628 6
imp 322 1629
imp 1630 6
imp 1631 6
imp 175 1632
imp 1633 6
imp 1634 6
imp 150 1635
imp 1636 6
imp 1637 6
imp 1548 1638
imp 1639 6
imp 1640 6
all 1641
imp 1642 6
imp 1643 6
all 1644
imp 1645 6
imp 1646 6
all 1647
imp 1648 6
imp 1649 6
all 1650
imp 1651 6
imp 1652 6
all 1653
imp 1654 6
imp 1611 1655
imp 1509 1656
all 1657
all 1658
+ 110 2
= 1660 83
imp 1661 6
all 1662
imp 1663 6
+ 88 109
= 0 1665
imp 1666 6
all 1667
imp 1668 6
imp 1669 6
imp 1664 1670
imp 1671 6
imp 1672 6
imp 76 1673
imp 1674 6
imp 1675 6
imp 48 1676
imp 1677 6
imp 1678 6
all 1679
imp 1680 6
imp 1681 6
all 1682
imp 1683 6
= 1080 200
imp 1685 6
all 1686
imp 1687 6
* 198 613
s 1689
= 3 1690
imp 1691 6
all 1692
imp 1693 6
* 2 1690
+ 1695 0
= 1132 1696
imp 1697 6
all 1698
imp 1699 6
imp 1700 6
imp 1694 1701
imp 1702 6
imp 1703 1230
imp 1704 6
imp 1705 6
all 1706
imp 1707 6
imp 1708 6
all 1709
imp 1710 6
imp 1711 793
imp 1712 6
imp 1713 6
imp 501 1714
imp 1715 6
imp 1716 6
all 1717
imp 1718 6
imp 1719 6
all 1720
imp 1721 6
imp 1103 1722
all 1723
imp 1724 6
imp 1099 1725
imp 1726 6
imp 1727 6
imp 467 1728
imp 1729 6
imp 1730 6
all 1731
imp 1732 6
imp 1733 6
all 1734
imp 1735 6
* 198 190
s 1737
= 3 1738
imp 1739 6
all 1740
imp 1741 6
* 2 1738
+ 1743 0
= 949 1744
imp 1745 6
all 1746
imp 1747 6
imp 1748 6
imp 1742 1749
imp 1750 6
imp 1751 1230
imp 1752 6
imp 1753 6
all 1754
imp 1755 6
imp 1756 6
all 1757
imp 1758 6
imp 1759 793
imp 1760 6
imp 1761 6
imp 501 1762
imp 1763 6
imp 1764 6
all 1765
imp 1766 6
imp 1767 6
all 1768
imp 1769 6
imp 1103 1770
all 1771
imp 1772 6
imp 1275 1773
imp 1774 6
imp 1775 6
imp 467 1776
imp 1777 6
imp 1778 6
all 1779
imp 1780 6
imp 1781 6
all 1782
imp 1783 6
* 0 109
+ 2 1785
= 10 1786
imp 1784 1787
imp 1736 1788
imp 1688 1789
all 1790
all 1791
all 1792
imp 1793 6
imp 1684 1794
imp 1795 6
imp 1796 6
imp 1659 1797
imp 1798 6
imp 1799 6
imp 1596 1800
imp 1801 6
imp 1802 6
imp 1505 1803
imp 1804 6
imp 1805 6
all 1806
imp 1807 6
imp 1808 6
all 1809
imp 1810 6
imp 1811 6
all 1812
imp 1813 6
imp 1814 6
all 1815
imp 1816 6
imp 1817 6
all 1818
imp 1819 6
imp 1820 6
all 1821
imp 1822 6
imp 1823 6
all 1824
imp 1825 6
imp 1826 6
all 1827
imp 1828 6
imp 1829 6
all 1830
imp 1831 6
all 1832
imp 1497 1833
imp 1346 1834
imp 383 1835"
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
+ 135 1
= 159 18
imp 160 89
all 161
imp 162 89
imp 163 117
all 164
all 165
all 166
s 17
+ 168 1
= 169 6
imp 170 89
all 171
imp 172 89
imp 108 173
all 174
all 175
= 7 5
imp 177 89
all 178
imp 179 89
imp 180 89
all 181
= 169 5
imp 183 89
all 184
imp 185 89
imp 104 89
imp 186 187
all 188
all 189
= 1 0
imp 191 89
s 1
= 5 193
imp 194 89
all 195
imp 196 89
imp 192 197
all 198
imp 108 89
= 8 17
imp 201 89
all 202
imp 203 89
imp 200 204
all 205
all 206
imp 187 186
imp 108 208
all 209
all 210
imp 204 104
imp 108 212
all 213
all 214
s 51
+ 216 1
* 51 5
s 218
= 217 219
imp 220 89
all 221
imp 222 89
* 1 219
+ 224 51
= 17 225
imp 226 89
all 227
imp 228 89
imp 229 89
imp 223 230
imp 231 89
= 169 0
imp 233 89
all 234
imp 235 89
* 168 112
s 237
= 7 238
imp 239 89
all 240
imp 241 89
* 1 238
+ 243 5
= 127 244
imp 245 89
all 246
imp 247 89
imp 248 89
imp 242 249
imp 250 89
* 168 5
s 252
+ 253 1
s 168
* 255 112
s 256
= 254 257
imp 258 89
all 259
imp 260 89
* 1 257
+ 262 252
= 127 263
imp 264 89
all 265
imp 266 89
imp 267 89
imp 261 268
imp 269 89
imp 251 270
imp 236 271
all 272
all 273
imp 232 89
imp 274 275
imp 276 89
imp 277 89
imp 232 278
imp 279 89
imp 280 89
all 281
imp 282 89
imp 283 89
all 284
imp 285 89
+ 51 1
= 287 6
imp 288 89
all 289
imp 290 89
all 291
= 287 17
imp 293 89
all 294
imp 295 89
= 287 5
imp 297 89
all 298
imp 299 89
= 287 69
imp 301 89
all 302
imp 303 89
imp 300 304
imp 296 305
all 306
all 307
* 112 1
= 309 17
imp 310 89
all 311
imp 312 89
= 309 69
imp 314 89
all 315
imp 316 89
imp 313 317
all 318
all 319
all 320
imp 173 108
all 322
all 323
= 25 69
imp 325 89
all 326
imp 327 89
imp 300 328
all 329
all 330
= 8 112
imp 332 89
all 333
imp 334 89
= 59 17
imp 336 89
all 337
imp 338 89
imp 335 339
imp 300 340
all 341
imp 121 89
imp 342 343
imp 344 89
imp 345 89
imp 300 346
imp 347 89
imp 348 89
all 349
imp 350 89
all 351
all 352
s 112
= 7 354
imp 355 89
all 356
imp 357 89
* 354 1
+ 359 5
= 360 17
imp 361 89
all 362
imp 363 89
imp 364 89
imp 358 365
imp 366 89
imp 367 89
all 368
imp 369 89
all 370
all 371
* 238 1
+ 373 5
= 374 127
imp 375 89
all 376
imp 377 89
imp 378 89
imp 242 379
imp 380 89
imp 381 251
all 382
all 383
all 384
all 385
imp 251 89
all 387
imp 388 89
all 389
all 390
all 391
imp 300 197
all 393
* 5 5
* 5 395
s 396
= 58 397
imp 398 89
all 399
imp 400 89
imp 300 401
all 402
* 112 17
* 404 59
* 148 70
= 405 406
all 407
all 408
all 409
all 410
= 287 127
imp 412 89
all 413
imp 414 89
= 8 127
imp 416 89
all 417
imp 418 89
v n5
= 59 420
imp 421 89
all 422
imp 423 89
imp 419 424
imp 300 425
all 426
= 25 112
imp 428 89
all 429
imp 430 89
= 7 17
imp 432 89
all 433
imp 434 89
* 168 420
s 436
* 437 5
* 354 420
s 439
* 440 1
s 441
= 438 442
imp 443 89
all 444
imp 445 89
imp 446 89
all 447
imp 448 89
imp 435 449
imp 431 450
imp 427 451
imp 415 452
all 453
all 454
all 455
all 456
s 70
* 5 458
+ 459 1
* 17 460
s 461
s 69
* 463 458
= 462 464
all 465
all 466
all 467
= 59 112
imp 469 89
all 470
imp 471 89
imp 204 472
imp 300 473
all 474
= 7 112
imp 476 89
all 477
imp 478 89
* 6 127
s 480
* 481 1
* 354 127
s 483
* 484 17
s 485
= 482 486
imp 487 89
all 488
imp 489 89
imp 479 490
all 491
imp 492 89
all 493
imp 494 89
imp 475 495
imp 296 496
all 497
all 498
s 359
+ 404 5
* 500 501
+ 17 502
* 1 501
+ 504 17
* 505 354
+ 506 5
= 503 507
all 508
all 509
all 510
all 511
= 169 484
imp 513 89
all 514
imp 515 89
* 1 484
+ 517 17
= 420 518
imp 519 89
all 520
imp 521 89
imp 522 89
imp 516 523
imp 524 89
* 484 1
= 526 5
imp 527 89
all 528
imp 529 89
+ 420 5
= 531 518
imp 532 89
all 533
imp 534 89
imp 535 89
imp 516 536
imp 537 89
imp 530 538
imp 525 539
all 540
all 541
all 542
all 543
all 544
= 287 112
imp 546 89
all 547
imp 548 89
= 59 127
imp 550 89
all 551
imp 552 89
imp 335 553
imp 300 554
all 555
= 5 518
imp 557 89
all 558
imp 559 89
imp 560 89
imp 516 561
imp 562 89
= 169 420
imp 564 89
all 565
imp 566 89
v n6
* 168 568
s 569
= 7 570
imp 571 89
all 572
imp 573 89
v n7
* 1 570
+ 576 5
= 575 577
imp 578 89
all 579
imp 580 89
imp 581 89
imp 574 582
imp 583 89
= 112 577
imp 585 89
all 586
imp 587 89
imp 588 89
imp 574 589
imp 590 89
imp 584 591
imp 567 592
all 593
all 594
imp 595 89
imp 563 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 335 601
imp 556 602
imp 549 603
all 604
all 605
all 606
all 607
imp 251 419
all 609
all 610
all 611
all 612
imp 200 435
all 614
all 615
s 127
+ 617 1
s 420
= 618 619
imp 620 89
all 621
imp 622 89
* 617 5
+ 624 112
= 625 420
* 617 1
+ 627 17
= 628 420
imp 629 204
imp 626 630
imp 623 631
all 632
all 633
all 634
all 635
all 636
all 637
= 169 354
imp 639 89
all 640
imp 641 89
+ 359 17
= 643 127
imp 644 89
all 645
imp 646 89
imp 647 89
imp 642 648
imp 649 89
= 360 127
imp 651 89
all 652
imp 653 89
imp 654 89
imp 358 655
imp 656 89
imp 657 104
imp 650 658
all 659
all 660
all 661
all 662
imp 251 381
all 664
all 665
all 666
all 667
= 7 484
imp 669 89
all 670
imp 671 89
+ 517 5
= 420 673
imp 674 89
all 675
imp 676 89
imp 677 89
imp 672 678
imp 679 89
imp 680 104
imp 525 681
all 682
all 683
all 684
all 685
all 686
= 128 5
imp 688 89
all 689
imp 690 89
* 168 127
s 692
= 7 693
imp 694 89
all 695
imp 696 89
* 1 693
+ 698 5
= 112 699
imp 700 89
all 701
imp 702 89
imp 703 89
imp 697 704
imp 705 89
imp 584 706
imp 567 707
all 708
all 709
imp 710 89
all 711
imp 712 89
imp 691 713
imp 342 714
imp 300 715
all 716
all 717
all 718
all 719
+ 354 1
s 624
= 721 722
imp 723 89
all 724
imp 725 89
* 1 722
+ 727 112
= 17 728
imp 729 89
all 730
imp 731 89
imp 732 89
imp 726 733
imp 734 89
= 169 568
imp 736 89
all 737
imp 738 89
* 168 575
s 740
= 7 741
imp 742 89
all 743
imp 744 89
v n8
* 1 741
+ 747 5
= 746 748
imp 749 89
all 750
imp 751 89
imp 752 89
imp 745 753
imp 754 89
imp 755 251
imp 739 756
all 757
all 758
imp 759 89
imp 735 760
imp 761 89
imp 762 89
all 763
imp 764 89
imp 765 89
all 766
imp 767 89
all 768
all 769
all 770
all 771
* 168 746
s 773
= 7 774
imp 775 89
all 776
imp 777 89
v n9
* 1 774
+ 780 5
= 779 781
imp 782 89
all 783
imp 784 89
imp 785 89
imp 778 786
imp 787 89
imp 788 584
imp 567 789
all 790
all 791
= 169 112
imp 793 89
all 794
imp 795 89
= 420 699
imp 797 89
all 798
imp 799 89
imp 800 89
imp 697 801
imp 802 89
imp 803 584
imp 796 804
imp 792 805
all 806
all 807
all 808
all 809
all 810
all 811
all 812
imp 739 271
all 814
all 815
imp 735 89
imp 816 817
imp 818 89
imp 819 89
imp 232 820
imp 821 89
imp 822 89
all 823
imp 824 89
imp 825 89
all 826
imp 827 89
s 568
= 169 829
imp 830 89
all 831
imp 832 89
imp 833 271
all 834
all 835
* 617 112
s 837
+ 838 1
s 617
* 840 5
s 841
= 839 842
imp 843 89
all 844
imp 845 89
* 1 842
+ 847 837
= 17 848
imp 849 89
all 850
imp 851 89
imp 852 89
imp 846 853
imp 854 89
imp 855 89
imp 836 856
imp 857 89
imp 858 89
imp 232 859
imp 860 89
imp 861 89
all 862
imp 863 89
imp 864 89
all 865
imp 866 89
imp 828 867
all 868
all 869
imp 828 89
all 871
imp 872 89
all 873
= 721 746
imp 875 89
all 876
imp 877 89
* 354 568
s 879
= 169 880
imp 881 89
all 882
imp 883 89
* 1 880
+ 885 17
= 575 886
imp 887 89
all 888
imp 889 89
imp 890 89
imp 884 891
imp 892 89
= 59 0
v n10
s 895
= 169 896
imp 897 89
all 898
imp 899 89
imp 900 271
all 901
all 902
+ 619 1
s 746
s 905
* 906 5
s 907
= 904 908
imp 909 89
all 910
imp 911 89
* 1 908
+ 913 420
= 17 914
imp 915 89
all 916
imp 917 89
imp 918 89
imp 912 919
imp 920 89
imp 921 89
imp 903 922
imp 923 89
imp 924 89
imp 232 925
imp 926 89
imp 927 89
all 928
imp 929 89
imp 930 89
all 931
imp 932 89
= 287 219
imp 934 89
all 935
imp 936 89
+ 224 0
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 937 943
imp 944 89
* 905 5
s 946
= 618 947
imp 948 89
all 949
imp 950 89
* 1 947
+ 952 127
= 17 953
imp 954 89
all 955
imp 956 89
imp 957 89
imp 951 958
imp 959 89
= 7 779
imp 961 89
all 962
imp 963 89
v n16
* 619 965
s 966
= 169 967
imp 968 89
all 969
imp 970 89
v n17
* 1 967
+ 973 17
= 972 974
imp 975 89
all 976
imp 977 89
imp 978 89
imp 971 979
imp 980 89
v n21
= 169 982
imp 983 89
all 984
imp 985 89
imp 986 271
all 987
all 988
+ 829 1
v n19
s 991
* 992 5
s 993
= 990 994
imp 995 89
all 996
imp 997 89
* 1 994
+ 999 568
= 17 1000
imp 1001 89
all 1002
imp 1003 89
imp 1004 89
imp 998 1005
imp 1006 89
imp 1007 89
imp 989 1008
imp 1009 89
imp 1010 89
imp 232 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 1016 89
all 1017
imp 1018 89
v n13
s 1020
= 169 1021
imp 1022 89
all 1023
imp 1024 89
imp 1025 271
all 1026
all 1027
v n11
s 1029
s 1030
* 1031 5
s 1032
= 904 1033
imp 1034 89
all 1035
imp 1036 89
* 1 1033
+ 1038 420
= 17 1039
imp 1040 89
all 1041
imp 1042 89
imp 1043 89
imp 1037 1044
imp 1045 89
imp 1046 89
imp 1028 1047
imp 1048 89
imp 1049 89
imp 232 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
= 17 0
= 5 0
imp 1059 1060
= 7 127
imp 1062 89
all 1063
imp 1064 89
+ 404 1
= 1066 127
imp 1067 89
imp 1065 1068
imp 1069 89
imp 1070 89
all 1071
imp 1072 89
imp 549 1073
imp 1074 89
imp 1061 1075
imp 1076 89
s 972
s 1078
+ 1079 1
= 1080 779
imp 1081 89
all 1082
imp 1083 89
imp 1084 191
+ 779 1
= 1086 1078
imp 1087 89
all 1088
imp 1089 89
v n12
+ 1091 112
v n20
s 1093
= 1092 1094
v n25
s 1096
= 169 1097
imp 1098 89
all 1099
imp 1100 89
imp 1101 271
all 1102
all 1103
v n23
s 1105
s 1106
* 1107 5
s 1108
= 904 1109
imp 1110 89
all 1111
imp 1112 89
* 1 1109
+ 1114 420
= 17 1115
imp 1116 89
all 1117
imp 1118 89
imp 1119 89
imp 1113 1120
imp 1121 89
imp 1122 89
imp 1104 1123
imp 1124 89
imp 1125 89
imp 232 1126
imp 1127 89
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
all 1132
imp 1133 89
= 169 972
imp 1135 89
all 1136
imp 1137 89
imp 1138 271
all 1139
all 1140
v n15
s 1142
* 1143 5
s 1144
= 618 1145
imp 1146 89
all 1147
imp 1148 89
* 1 1145
+ 1150 127
= 17 1151
imp 1152 89
all 1153
imp 1154 89
imp 1155 89
imp 1149 1156
imp 1157 89
imp 1158 89
imp 1141 1159
imp 1160 89
imp 1161 89
imp 232 1162
imp 1163 89
imp 1164 89
all 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
= 169 746
imp 1171 89
all 1172
imp 1173 89
imp 1174 271
all 1175
all 1176
* 829 5
s 1178
= 721 1179
imp 1180 89
all 1181
imp 1182 89
* 1 1179
+ 1184 112
= 17 1185
imp 1186 89
all 1187
imp 1188 89
imp 1189 89
imp 1183 1190
imp 1191 89
imp 1192 89
imp 1177 1193
imp 1194 89
imp 1195 89
imp 232 1196
imp 1197 89
imp 1198 89
all 1199
imp 1200 89
imp 1201 89
all 1202
imp 1203 89
* 59 127
= 1205 17
imp 1206 89
imp 1204 1207
imp 1208 89
imp 1209 89
imp 1170 1210
imp 1211 89
imp 1212 89
imp 1134 1213
imp 1214 89
imp 1215 89
imp 1095 1216
imp 1217 89
imp 1218 89
all 1219
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
imp 1224 89
all 1225
imp 1226 89
imp 1227 89
all 1228
imp 1229 89
imp 1090 1230
imp 1231 89
imp 1085 1232
imp 1233 89
= 127 59
imp 1235 89
imp 1234 1236
imp 1237 89
imp 1238 89
imp 1077 1239
imp 1240 89
imp 1241 89
imp 1058 1242
imp 1243 89
imp 1244 89
imp 1019 1245
imp 1246 89
imp 1247 89
all 1248
imp 1249 89
imp 1250 89
all 1251
imp 1252 89
imp 1253 89
all 1254
imp 1255 89
imp 1256 89
all 1257
imp 1258 89
= 17 64
imp 1260 89
imp 1259 1261
imp 1262 89
imp 1263 89
imp 981 1264
imp 1265 89
imp 1266 89
all 1267
imp 1268 89
imp 1269 89
all 1270
imp 1271 89
s 18
+ 1273 1
s 354
* 1275 127
s 1276
= 1274 1277
imp 1278 89
all 1279
imp 1280 89
* 1 1277
+ 1282 18
= 420 1283
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
imp 1281 1288
imp 1289 89
imp 1290 89
imp 1272 1291
imp 1292 89
imp 1293 89
imp 525 1294
imp 1295 89
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
all 1300
imp 1301 89
imp 964 1302
all 1303
imp 1304 89
imp 960 1305
imp 1306 89
imp 1307 89
imp 945 1308
imp 1309 89
imp 1310 89
all 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
= 721 947
imp 1317 89
all 1318
imp 1319 89
+ 952 112
= 17 1321
imp 1322 89
all 1323
imp 1324 89
imp 1325 89
imp 1320 1326
imp 1327 89
v n14
* 619 1329
s 1330
= 169 1331
imp 1332 89
all 1333
imp 1334 89
* 1 1331
+ 1336 17
= 1142 1337
imp 1338 89
all 1339
imp 1340 89
imp 1341 89
imp 1335 1342
imp 1343 89
imp 1344 1264
imp 1345 89
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
all 1350
imp 1351 89
imp 1352 1291
imp 1353 89
imp 1354 89
imp 525 1355
imp 1356 89
imp 1357 89
all 1358
imp 1359 89
imp 1360 89
all 1361
imp 1362 89
imp 964 1363
all 1364
imp 1365 89
imp 1328 1366
imp 1367 89
imp 1368 89
imp 945 1369
imp 1370 89
imp 1371 89
all 1372
imp 1373 89
imp 1374 89
all 1375
imp 1376 89
+ 127 5
+ 112 25
= 1378 1379
imp 1380 89
imp 1377 1381
imp 1382 89
imp 1383 89
imp 1316 1384
imp 1385 89
imp 1386 89
imp 933 1387
imp 1388 89
imp 1389 89
all 1390
imp 1391 89
imp 1392 89
all 1393
imp 1394 89
imp 1395 89
all 1396
imp 1397 89
imp 1398 89
imp 894 1399
imp 1400 89
imp 680 1401
imp 893 1402
imp 878 1403
all 1404
all 1405
all 1406
imp 1407 89
all 1408
imp 1409 89
imp 1410 89
all 1411
imp 1412 89
imp 1413 89
all 1414
imp 1415 89
imp 1416 89
all 1417
imp 1418 89
all 1419
imp 1420 1420
= 169 1329
imp 1422 89
all 1423
imp 1424 89
imp 1425 271
all 1426
all 1427
s 575
+ 1429 1
s 1091
* 1431 5
s 1432
= 1430 1433
imp 1434 89
all 1435
imp 1436 89
* 1 1433
+ 1438 575
= 17 1439
imp 1440 89
all 1441
imp 1442 89
imp 1443 89
imp 1437 1444
imp 1445 89
imp 1446 89
imp 1428 1447
imp 1448 89
imp 1449 89
imp 232 1450
imp 1451 89
imp 1452 89
all 1453
imp 1454 89
imp 1455 89
all 1456
imp 1457 89
= 169 1030
imp 1459 89
all 1460
imp 1461 89
imp 1462 271
all 1463
all 1464
s 779
s 1466
* 1467 5
s 1468
= 990 1469
imp 1470 89
all 1471
imp 1472 89
* 1 1469
+ 1474 568
= 17 1475
imp 1476 89
all 1477
imp 1478 89
imp 1479 89
imp 1473 1480
imp 1481 89
imp 1482 89
imp 1465 1483
imp 1484 89
imp 1485 89
imp 232 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
= 112 0
imp 1495 1059
= 7 420
imp 1497 89
all 1498
imp 1499 89
* 127 112
+ 1501 1
= 1502 420
imp 1503 89
imp 1500 1504
imp 1505 89
imp 1506 89
all 1507
imp 1508 89
imp 415 1509
imp 1510 89
imp 1496 1511
imp 1512 89
= 1430 575
imp 1514 89
all 1515
imp 1516 89
imp 1517 1060
+ 575 1
= 1519 575
imp 1520 89
all 1521
imp 1522 89
+ 895 112
= 1524 895
= 169 1142
imp 1526 89
all 1527
imp 1528 89
imp 1529 271
all 1530
all 1531
* 1021 5
s 1533
= 904 1534
imp 1535 89
all 1536
imp 1537 89
* 1 1534
+ 1539 420
= 17 1540
imp 1541 89
all 1542
imp 1543 89
imp 1544 89
imp 1538 1545
imp 1546 89
imp 1547 89
imp 1532 1548
imp 1549 89
imp 1550 89
imp 232 1551
imp 1552 89
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
all 1557
imp 1558 89
= 618 1534
imp 1560 89
all 1561
imp 1562 89
+ 1539 127
= 17 1564
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
imp 1563 1569
imp 1570 89
imp 1571 89
imp 1532 1572
imp 1573 89
imp 1574 89
imp 232 1575
imp 1576 89
imp 1577 89
all 1578
imp 1579 89
imp 1580 89
all 1581
imp 1582 89
* 59 420
= 1584 17
imp 1585 89
imp 1204 1586
imp 1587 89
imp 1588 89
imp 1583 1589
imp 1590 89
imp 1591 89
imp 1559 1592
imp 1593 89
imp 1594 89
imp 1525 1595
imp 1596 89
imp 1597 89
all 1598
imp 1599 89
imp 1600 89
all 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1523 1609
imp 1610 89
imp 1518 1611
imp 1612 89
* 1429 1029
s 1614
= 7 1615
imp 1616 89
all 1617
imp 1618 89
* 1 1615
+ 1620 5
= 1091 1621
imp 1622 89
all 1623
imp 1624 89
imp 1625 89
imp 1619 1626
imp 1627 89
= 420 82
imp 1629 89
imp 1628 1630
imp 1631 89
imp 1632 89
imp 1613 1633
imp 1634 89
imp 1635 89
imp 1513 1636
imp 1637 89
imp 1638 89
imp 1494 1639
imp 1640 89
imp 1641 89
imp 1458 1642
imp 1643 89
imp 1644 89
all 1645
imp 1646 89
imp 1647 89
all 1648
imp 1649 89
imp 1650 89
all 1651
imp 1652 89
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
all 1657
imp 1658 89
imp 251 1659
imp 567 1660
all 1661
all 1662
imp 1663 89
all 1664
imp 1665 89
imp 1666 89
all 1667
imp 1668 89
all 1669
all 1670
all 1671
imp 1672 1672
= 721 779
imp 1674 89
all 1675
imp 1676 89
* 354 1091
s 1678
= 169 1679
imp 1680 89
all 1681
imp 1682 89
* 1 1679
+ 1684 17
= 1020 1685
imp 1686 89
all 1687
imp 1688 89
imp 1689 89
imp 1683 1690
imp 1691 89
* 354 895
s 1693
= 7 1694
imp 1695 89
all 1696
imp 1697 89
* 1 1694
+ 1699 5
= 1029 1700
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
imp 1698 1705
imp 1706 89
v n22
* 619 1708
s 1709
= 169 1710
imp 1711 89
all 1712
imp 1713 89
* 1 1710
+ 1715 17
= 1105 1716
imp 1717 89
all 1718
imp 1719 89
imp 1720 89
imp 1714 1721
imp 1722 89
imp 1723 1264
imp 1724 89
imp 1725 89
all 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 1291
imp 1732 89
imp 1733 89
imp 525 1734
imp 1735 89
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
all 1740
imp 1741 89
imp 964 1742
all 1743
imp 1744 89
imp 960 1745
imp 1746 89
imp 1747 89
imp 945 1748
imp 1749 89
imp 1750 89
all 1751
imp 1752 89
imp 1753 89
all 1754
imp 1755 89
* 619 1093
s 1757
= 169 1758
imp 1759 89
all 1760
imp 1761 89
* 1 1758
+ 1763 17
= 982 1764
imp 1765 89
all 1766
imp 1767 89
imp 1768 89
imp 1762 1769
imp 1770 89
imp 1771 1264
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 1291
imp 1780 89
imp 1781 89
imp 525 1782
imp 1783 89
imp 1784 89
all 1785
imp 1786 89
imp 1787 89
all 1788
imp 1789 89
imp 964 1790
all 1791
imp 1792 89
imp 1328 1793
imp 1794 89
imp 1795 89
imp 945 1796
imp 1797 89
imp 1798 89
all 1799
imp 1800 89
imp 1801 89
all 1802
imp 1803 89
imp 1804 1381
imp 1805 89
imp 1806 89
imp 1756 1807
imp 1808 89
imp 1809 89
imp 933 1810
imp 1811 89
imp 1812 89
all 1813
imp 1814 89
imp 1815 89
all 1816
imp 1817 89
imp 1818 89
all 1819
imp 1820 89
imp 1821 89
imp 894 1822
imp 1823 89
imp 1707 1824
imp 1692 1825
imp 1677 1826
all 1827
all 1828
all 1829
= 1430 1145
imp 1831 89
all 1832
imp 1833 89
+ 1150 575
= 17 1835
imp 1836 89
all 1837
imp 1838 89
imp 1839 89
imp 1834 1840
imp 1841 89
imp 1842 89
imp 1141 1843
imp 1844 89
imp 1845 89
imp 232 1846
imp 1847 89
imp 1848 89
all 1849
imp 1850 89
imp 1851 89
all 1852
imp 1853 89
* 1429 965
s 1855
= 7 1856
imp 1857 89
all 1858
imp 1859 89
* 1 1856
+ 1861 5
= 972 1862
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
imp 1860 1867
imp 1868 89
imp 1869 1630
imp 1870 89
imp 1871 89
imp 1613 1872
imp 1873 89
imp 1874 89
imp 1513 1875
imp 1876 89
imp 1877 89
imp 1494 1878
imp 1879 89
imp 1880 89
imp 1854 1881
imp 1882 89
imp 1883 89
all 1884
imp 1885 89
imp 1886 89
all 1887
imp 1888 89
imp 1889 89
all 1890
imp 1891 89
imp 1892 89
all 1893
imp 1894 89
imp 1895 89
all 1896
imp 1897 89
imp 584 1898
imp 1174 1899
all 1900
all 1901
* 1429 1329
s 1903
= 7 1904
imp 1905 89
all 1906
imp 1907 89
* 1 1904
+ 1909 5
= 1142 1910
imp 1911 89
all 1912
imp 1913 89
imp 1914 89
imp 1908 1915
imp 1916 89
imp 1917 1630
imp 1918 89
imp 1919 89
imp 1613 1920
imp 1921 89
imp 1922 89
imp 1513 1923
imp 1924 89
imp 1925 89
imp 1494 1926
imp 1927 89
imp 1928 89
imp 1854 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 89
all 1941
imp 1942 89
imp 1943 89
all 1944
imp 1945 89
imp 803 1946
imp 1174 1947
all 1948
all 1949
= 169 895
imp 1951 89
all 1952
imp 1953 89
imp 1954 271
all 1955
all 1956
imp 1328 89
imp 1957 1958
imp 1959 89
imp 1960 89
imp 232 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1966 89
all 1967
imp 1968 89
= 113 779
imp 1970 89
all 1971
imp 1972 89
* 619 5
s 1974
= 618 1975
imp 1976 89
all 1977
imp 1978 89
* 1 1975
+ 1980 127
= 17 1981
imp 1982 89
all 1983
imp 1984 89
imp 1985 89
imp 1979 1986
imp 1987 89
= 7 568
imp 1989 89
all 1990
imp 1991 89
+ 896 1
= 1993 420
imp 1994 89
all 1995
imp 1996 89
imp 1997 191
+ 420 1
= 1999 895
imp 2000 89
all 2001
imp 2002 89
+ 746 112
= 2004 1020
v n18
= 169 2006
imp 2007 89
all 2008
imp 2009 89
imp 2010 271
all 2011
all 2012
s 965
* 2014 5
s 2015
= 904 2016
imp 2017 89
all 2018
imp 2019 89
* 1 2016
+ 2021 420
= 17 2022
imp 2023 89
all 2024
imp 2025 89
imp 2026 89
imp 2020 2027
imp 2028 89
imp 2029 89
imp 2013 2030
imp 2031 89
imp 2032 89
imp 232 2033
imp 2034 89
imp 2035 89
all 2036
imp 2037 89
imp 2038 89
all 2039
imp 2040 89
= 169 1020
imp 2042 89
all 2043
imp 2044 89
imp 2045 271
all 2046
all 2047
* 1030 5
s 2049
= 618 2050
imp 2051 89
all 2052
imp 2053 89
* 1 2050
+ 2055 127
= 17 2056
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
imp 2054 2061
imp 2062 89
imp 2063 89
imp 2048 2064
imp 2065 89
imp 2066 89
imp 232 2067
imp 2068 89
imp 2069 89
all 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 1210
imp 2076 89
imp 2077 89
imp 2041 2078
imp 2079 89
imp 2080 89
imp 2005 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2089 89
all 2090
imp 2091 89
imp 2092 89
all 2093
imp 2094 89
imp 2003 2095
imp 2096 89
imp 1998 2097
imp 2098 89
= 17 59
imp 2100 89
imp 2099 2101
imp 2102 89
imp 2103 89
imp 1344 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 89
all 2110
imp 2111 89
imp 2112 1291
imp 2113 89
imp 2114 89
imp 525 2115
imp 2116 89
imp 2117 89
all 2118
imp 2119 89
imp 2120 89
all 2121
imp 2122 89
imp 1992 2123
all 2124
imp 2125 89
imp 1988 2126
imp 2127 89
imp 2128 89
imp 945 2129
imp 2130 89
imp 2131 89
all 2132
imp 2133 89
imp 2134 89
all 2135
imp 2136 89
= 721 1975
imp 2138 89
all 2139
imp 2140 89
+ 1980 112
= 17 2142
imp 2143 89
all 2144
imp 2145 89
imp 2146 89
imp 2141 2147
imp 2148 89
* 619 1091
s 2150
= 169 2151
imp 2152 89
all 2153
imp 2154 89
* 1 2151
+ 2156 17
= 1020 2157
imp 2158 89
all 2159
imp 2160 89
imp 2161 89
imp 2155 2162
imp 2163 89
imp 2164 2104
imp 2165 89
imp 2166 89
all 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 1291
imp 2173 89
imp 2174 89
imp 525 2175
imp 2176 89
imp 2177 89
all 2178
imp 2179 89
imp 2180 89
all 2181
imp 2182 89
imp 1992 2183
all 2184
imp 2185 89
imp 2149 2186
imp 2187 89
imp 2188 89
imp 945 2189
imp 2190 89
imp 2191 89
all 2192
imp 2193 89
imp 2194 89
all 2195
imp 2196 89
* 17 112
+ 1 2198
= 5 2199
imp 2197 2200
imp 2137 2201
imp 1973 2202
all 2203
all 2204
all 2205
imp 1969 2206
imp 1950 2207
imp 1902 2208
imp 1830 2209
all 2210
all 2211
all 2212
all 2213
all 2214
all 2215
all 2216
all 2217
all 2218
all 2219
imp 2220 2220
hyp
spec 873 1 2222
= 721 1329
imp 2224 89
all 2225
imp 2226 89
imp 2227 1403
all 2228
all 2229
all 2230
* 168 779
s 2232
= 7 2233
imp 2234 89
all 2235
imp 2236 89
* 1 2233
+ 2238 5
= 895 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 89
imp 2237 2244
imp 2245 89
= 169 1708
imp 2247 89
all 2248
imp 2249 89
imp 2250 271
all 2251
all 2252
* 1094 5
s 2254
= 1430 2255
imp 2256 89
all 2257
imp 2258 89
* 1 2255
+ 2260 575
= 17 2261
imp 2262 89
all 2263
imp 2264 89
imp 2265 89
imp 2259 2266
imp 2267 89
imp 2268 89
imp 2253 2269
imp 2270 89
imp 2271 89
imp 232 2272
imp 2273 89
imp 2274 89
all 2275
imp 2276 89
imp 2277 89
all 2278
imp 2279 89
* 1429 895
s 2281
= 7 2282
imp 2283 89
all 2284
imp 2285 89
* 1 2282
+ 2287 5
= 1029 2288
imp 2289 89
all 2290
imp 2291 89
imp 2292 89
imp 2286 2293
imp 2294 89
imp 2295 1630
imp 2296 89
imp 2297 89
imp 1613 2298
imp 2299 89
imp 2300 89
imp 1513 2301
imp 2302 89
imp 2303 89
imp 1494 2304
imp 2305 89
imp 2306 89
imp 2280 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
imp 2312 89
all 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
imp 2321 89
all 2322
imp 2323 89
imp 2246 2324
imp 2045 2325
all 2326
all 2327
* 1429 746
s 2329
= 7 2330
imp 2331 89
all 2332
imp 2333 89
* 1 2330
+ 2335 5
= 779 2336
imp 2337 89
all 2338
imp 2339 89
imp 2340 89
imp 2334 2341
imp 2342 89
imp 2343 1630
imp 2344 89
imp 2345 89
imp 1613 2346
imp 2347 89
imp 2348 89
imp 1513 2349
imp 2350 89
imp 2351 89
imp 1494 2352
imp 2353 89
imp 2354 89
imp 2280 2355
imp 2356 89
imp 2357 89
all 2358
imp 2359 89
imp 2360 89
all 2361
imp 2362 89
imp 2363 89
all 2364
imp 2365 89
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
all 2370
imp 2371 89
imp 755 2372
imp 2045 2373
all 2374
all 2375
+ 1030 1
= 2377 1534
imp 2378 89
all 2379
imp 2380 89
+ 1539 1029
= 17 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2381 2387
imp 2388 89
imp 2389 89
imp 1532 2390
imp 2391 89
imp 2392 89
imp 232 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
all 2399
imp 2400 89
= 113 1329
imp 2402 89
all 2403
imp 2404 89
* 619 972
s 2406
= 169 2407
imp 2408 89
all 2409
imp 2410 89
* 1 2407
+ 2412 17
= 2006 2413
imp 2414 89
all 2415
imp 2416 89
imp 2417 89
imp 2411 2418
imp 2419 89
imp 2420 2104
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2425 89
all 2426
imp 2427 89
imp 2428 1291
imp 2429 89
imp 2430 89
imp 525 2431
imp 2432 89
imp 2433 89
all 2434
imp 2435 89
imp 2436 89
all 2437
imp 2438 89
imp 1992 2439
all 2440
imp 2441 89
imp 1988 2442
imp 2443 89
imp 2444 89
imp 945 2445
imp 2446 89
imp 2447 89
all 2448
imp 2449 89
imp 2450 89
all 2451
imp 2452 89
* 619 1142
s 2454
= 169 2455
imp 2456 89
all 2457
imp 2458 89
* 1 2455
+ 2460 17
= 965 2461
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
imp 2459 2466
imp 2467 89
imp 2468 2104
imp 2469 89
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
all 2474
imp 2475 89
imp 2476 1291
imp 2477 89
imp 2478 89
imp 525 2479
imp 2480 89
imp 2481 89
all 2482
imp 2483 89
imp 2484 89
all 2485
imp 2486 89
imp 1992 2487
all 2488
imp 2489 89
imp 2149 2490
imp 2491 89
imp 2492 89
imp 945 2493
imp 2494 89
imp 2495 89
all 2496
imp 2497 89
imp 2498 89
all 2499
imp 2500 89
* 17 1029
+ 1 2502
= 5 2503
imp 2501 2504
imp 2453 2505
imp 2405 2506
all 2507
all 2508
all 2509
imp 2510 89
imp 2401 2511
imp 2512 89
imp 2513 89
imp 2376 2514
imp 2515 89
imp 2516 89
imp 2328 2517
imp 2518 89
imp 2519 89
imp 2231 2520
imp 2521 89
imp 2522 89
all 2523
imp 2524 89
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
all 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2534 89
all 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 89
all 2544
imp 2545 89
imp 2546 89
all 2547
imp 2548 89
imp 1677 1403
all 2550
all 2551
all 2552
imp 2553 89
all 2554
imp 2555 89
imp 2556 89
all 2557
imp 2558 89
imp 2559 89
all 2560
imp 2561 89
imp 2562 89
all 2563
mp 1420 2222 2222
spec 1419 5 2565
= 721 1142
imp 2567 89
all 2568
imp 2569 89
imp 2570 1403
all 2571
all 2572
all 2573
= 169 1105
imp 2575 89
all 2576
imp 2577 89
imp 2578 271
all 2579
all 2580
s 982
* 2582 5
s 2583
= 1430 2584
imp 2585 89
all 2586
imp 2587 89
* 1 2584
+ 2589 575
= 17 2590
imp 2591 89
all 2592
imp 2593 89
imp 2594 89
imp 2588 2595
imp 2596 89
imp 2597 89
imp 2581 2598
imp 2599 89
imp 2600 89
imp 232 2601
imp 2602 89
imp 2603 89
all 2604
imp 2605 89
imp 2606 89
all 2607
imp 2608 89
imp 2609 2307
imp 2610 89
imp 2611 89
all 2612
imp 2613 89
imp 2614 89
all 2615
imp 2616 89
imp 2617 89
all 2618
imp 2619 89
imp 2620 89
all 2621
imp 2622 89
imp 2623 89
all 2624
imp 2625 89
imp 2246 2626
imp 1425 2627
all 2628
all 2629
imp 2609 2355
imp 2631 89
imp 2632 89
all 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
imp 2638 89
all 2639
imp 2640 89
imp 2641 89
all 2642
imp 2643 89
imp 2644 89
all 2645
imp 2646 89
imp 755 2647
imp 1425 2648
all 2649
all 2650
= 169 965
imp 2652 89
all 2653
imp 2654 89
imp 2655 271
all 2656
all 2657
s 1329
* 2659 5
s 2660
= 2377 2661
imp 2662 89
all 2663
imp 2664 89
* 1 2661
+ 2666 1029
= 17 2667
imp 2668 89
all 2669
imp 2670 89
imp 2671 89
imp 2665 2672
imp 2673 89
imp 2674 89
imp 2658 2675
imp 2676 89
imp 2677 89
imp 232 2678
imp 2679 89
imp 2680 89
all 2681
imp 2682 89
imp 2683 89
all 2684
imp 2685 89
= 113 1142
imp 2687 89
all 2688
imp 2689 89
imp 2690 2506
all 2691
all 2692
all 2693
imp 2694 89
imp 2686 2695
imp 2696 89
imp 2697 89
imp 2651 2698
imp 2699 89
imp 2700 89
imp 2630 2701
imp 2702 89
imp 2703 89
imp 2574 2704
imp 2705 89
imp 2706 89
all 2707
imp 2708 89
imp 2709 89
all 2710
imp 2711 89
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
all 2716
imp 2717 89
imp 2718 89
all 2719
imp 2720 89
imp 2721 89
all 2722
imp 2723 89
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
all 2728
imp 2729 89
imp 2730 89
all 2731
imp 2732 89
= 721 965
imp 2734 89
all 2735
imp 2736 89
imp 2737 1403
all 2738
all 2739
all 2740
v n24
= 169 2742
imp 2743 89
all 2744
imp 2745 89
imp 2746 271
all 2747
all 2748
s 1708
* 2750 5
s 2751
= 1430 2752
imp 2753 89
all 2754
imp 2755 89
* 1 2752
+ 2757 575
= 17 2758
imp 2759 89
all 2760
imp 2761 89
imp 2762 89
imp 2756 2763
imp 2764 89
imp 2765 89
imp 2749 2766
imp 2767 89
imp 2768 89
imp 232 2769
imp 2770 89
imp 2771 89
all 2772
imp 2773 89
imp 2774 89
all 2775
imp 2776 89
imp 2777 2307
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2785 89
all 2786
imp 2787 89
imp 2788 89
all 2789
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2246 2794
imp 1529 2795
all 2796
all 2797
imp 2777 2355
imp 2799 89
imp 2800 89
all 2801
imp 2802 89
imp 2803 89
all 2804
imp 2805 89
imp 2806 89
all 2807
imp 2808 89
imp 2809 89
all 2810
imp 2811 89
imp 2812 89
all 2813
imp 2814 89
imp 755 2815
imp 1529 2816
all 2817
all 2818
= 2377 1145
imp 2820 89
all 2821
imp 2822 89
+ 1150 1029
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
imp 2831 89
imp 1141 2832
imp 2833 89
imp 2834 89
imp 232 2835
imp 2836 89
imp 2837 89
all 2838
imp 2839 89
imp 2840 89
all 2841
imp 2842 89
= 113 965
imp 2844 89
all 2845
imp 2846 89
imp 2847 2506
all 2848
all 2849
all 2850
imp 2851 89
imp 2843 2852
imp 2853 89
imp 2854 89
imp 2819 2855
imp 2856 89
imp 2857 89
imp 2798 2858
imp 2859 89
imp 2860 89
imp 2741 2861
imp 2862 89
imp 2863 89
all 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
imp 2875 89
all 2876
imp 2877 89
imp 2878 89
all 2879
imp 2880 89
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
all 2885
imp 2886 89
imp 2887 89
all 2888
imp 2889 89
= 721 972
imp 2891 89
all 2892
imp 2893 89
imp 2894 1403
all 2895
all 2896
all 2897
= 169 1096
imp 2899 89
all 2900
imp 2901 89
imp 2902 271
all 2903
all 2904
* 1106 5
s 2906
= 1430 2907
imp 2908 89
all 2909
imp 2910 89
* 1 2907
+ 2912 575
= 17 2913
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
imp 2911 2918
imp 2919 89
imp 2920 89
imp 2905 2921
imp 2922 89
imp 2923 89
imp 232 2924
imp 2925 89
imp 2926 89
all 2927
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 2307
imp 2933 89
imp 2934 89
all 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 2943 89
all 2944
imp 2945 89
imp 2946 89
all 2947
imp 2948 89
imp 2246 2949
imp 2655 2950
all 2951
all 2952
imp 2932 2355
imp 2954 89
imp 2955 89
all 2956
imp 2957 89
imp 2958 89
all 2959
imp 2960 89
imp 2961 89
all 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 755 2970
imp 2655 2971
all 2972
all 2973
= 2377 2016
imp 2975 89
all 2976
imp 2977 89
+ 2021 1029
= 17 2979
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
imp 2978 2984
imp 2985 89
imp 2986 89
imp 2013 2987
imp 2988 89
imp 2989 89
imp 232 2990
imp 2991 89
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
all 2996
imp 2997 89
= 113 972
imp 2999 89
all 3000
imp 3001 89
imp 3002 2506
all 3003
all 3004
all 3005
imp 3006 89
imp 2998 3007
imp 3008 89
imp 3009 89
imp 2974 3010
imp 3011 89
imp 3012 89
imp 2953 3013
imp 3014 89
imp 3015 89
imp 2898 3016
imp 3017 89
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
all 3022
imp 3023 89
imp 3024 89
all 3025
imp 3026 89
imp 3027 89
all 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
imp 3033 89
all 3034
imp 3035 89
imp 3036 89
all 3037
imp 3038 89
imp 3039 89
all 3040
imp 3041 89
imp 3042 89
all 3043
imp 3044 89
= 721 2006
imp 3046 89
all 3047
imp 3048 89
imp 3049 1403
all 3050
all 3051
all 3052
v n26
= 169 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 271
all 3059
all 3060
s 2742
* 3062 5
s 3063
= 1430 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 575
= 17 3070
imp 3071 89
all 3072
imp 3073 89
imp 3074 89
imp 3068 3075
imp 3076 89
imp 3077 89
imp 3061 3078
imp 3079 89
imp 3080 89
imp 232 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 2307
imp 3090 89
imp 3091 89
all 3092
imp 3093 89
imp 3094 89
all 3095
imp 3096 89
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
all 3101
imp 3102 89
imp 3103 89
all 3104
imp 3105 89
imp 2246 3106
imp 1138 3107
all 3108
all 3109
imp 3089 2355
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
all 3116
imp 3117 89
imp 3118 89
all 3119
imp 3120 89
imp 3121 89
all 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 755 3127
imp 1138 3128
all 3129
all 3130
= 169 991
imp 3132 89
all 3133
imp 3134 89
imp 3135 271
all 3136
all 3137
* 1078 5
s 3139
= 2377 3140
imp 3141 89
all 3142
imp 3143 89
* 1 3140
+ 3145 1029
= 17 3146
imp 3147 89
all 3148
imp 3149 89
imp 3150 89
imp 3144 3151
imp 3152 89
imp 3153 89
imp 3138 3154
imp 3155 89
imp 3156 89
imp 232 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
imp 3162 89
all 3163
imp 3164 89
= 113 2006
imp 3166 89
all 3167
imp 3168 89
imp 3169 2506
all 3170
all 3171
all 3172
imp 3173 89
imp 3165 3174
imp 3175 89
imp 3176 89
imp 3131 3177
imp 3178 89
imp 3179 89
imp 3110 3180
imp 3181 89
imp 3182 89
imp 3053 3183
imp 3184 89
imp 3185 89
all 3186
imp 3187 89
imp 3188 89
all 3189
imp 3190 89
imp 3191 89
all 3192
imp 3193 89
imp 3194 89
all 3195
imp 3196 89
imp 3197 89
all 3198
imp 3199 89
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
all 3204
imp 3205 89
imp 3206 89
all 3207
imp 3208 89
imp 3209 89
all 3210
imp 3211 89
= 1430 3140
imp 3213 89
all 3214
imp 3215 89
+ 3145 575
= 17 3217
imp 3218 89
all 3219
imp 3220 89
imp 3221 89
imp 3216 3222
imp 3223 89
imp 3224 89
imp 3138 3225
imp 3226 89
imp 3227 89
imp 232 3228
imp 3229 89
imp 3230 89
all 3231
imp 3232 89
imp 3233 89
all 3234
imp 3235 89
* 1429 1091
s 3237
= 7 3238
imp 3239 89
all 3240
imp 3241 89
* 1 3238
+ 3243 5
= 1020 3244
imp 3245 89
all 3246
imp 3247 89
imp 3248 89
imp 3242 3249
imp 3250 89
imp 3251 1630
imp 3252 89
imp 3253 89
imp 1613 3254
imp 3255 89
imp 3256 89
imp 1513 3257
imp 3258 89
imp 3259 89
imp 1494 3260
imp 3261 89
imp 3262 89
imp 3236 3263
imp 3264 89
imp 3265 89
all 3266
imp 3267 89
imp 3268 89
all 3269
imp 3270 89
imp 3271 89
all 3272
imp 3273 89
imp 3274 89
all 3275
imp 3276 89
imp 3277 89
all 3278
imp 3279 89
imp 251 3280
imp 1954 3281
all 3282
all 3283
imp 3284 89
all 3285
imp 3286 89
imp 3287 89
all 3288
* 1429 1020
s 3290
= 7 3291
imp 3292 89
all 3293
imp 3294 89
* 1 3291
+ 3296 5
= 1329 3297
imp 3298 89
all 3299
imp 3300 89
imp 3301 89
imp 3295 3302
imp 3303 89
imp 3304 1630
imp 3305 89
imp 3306 89
imp 1613 3307
imp 3308 89
imp 3309 89
imp 1513 3310
imp 3311 89
imp 3312 89
imp 1494 3313
imp 3314 89
imp 3315 89
imp 1458 3316
imp 3317 89
imp 3318 89
all 3319
imp 3320 89
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
imp 3330 89
all 3331
imp 3332 89
imp 251 3333
imp 567 3334
all 3335
all 3336
imp 3337 89
all 3338
imp 3339 89
imp 3340 89
all 3341
imp 3342 89
= 1142 1621
imp 3344 89
all 3345
imp 3346 89
imp 3347 89
imp 1619 3348
imp 3349 89
imp 3350 1630
imp 3351 89
imp 3352 89
imp 1613 3353
imp 3354 89
imp 3355 89
imp 1513 3356
imp 3357 89
imp 3358 89
imp 1494 3359
imp 3360 89
imp 3361 89
imp 1458 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
all 3371
imp 3372 89
imp 3373 89
all 3374
imp 3375 89
imp 3376 89
all 3377
imp 3378 89
imp 251 3379
imp 567 3380
all 3381
all 3382
imp 3383 89
all 3384
imp 3385 89
imp 3386 89
all 3387
imp 3388 89
all 3389
mp 1672 2222 2222
spec 1671 112 3391
spec 3390 17 3392
spec 3343 420 3393
= 721 991
imp 3395 89
all 3396
imp 3397 89
imp 3398 1403
all 3399
all 3400
all 3401
v n27
= 169 3403
imp 3404 89
all 3405
imp 3406 89
imp 3407 271
all 3408
all 3409
* 1097 5
s 3411
= 1430 3412
imp 3413 89
all 3414
imp 3415 89
* 1 3412
+ 3417 575
= 17 3418
imp 3419 89
all 3420
imp 3421 89
imp 3422 89
imp 3416 3423
imp 3424 89
imp 3425 89
imp 3410 3426
imp 3427 89
imp 3428 89
imp 232 3429
imp 3430 89
imp 3431 89
all 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 2307
imp 3438 89
imp 3439 89
all 3440
imp 3441 89
imp 3442 89
all 3443
imp 3444 89
imp 3445 89
all 3446
imp 3447 89
imp 3448 89
all 3449
imp 3450 89
imp 3451 89
all 3452
imp 3453 89
imp 2246 3454
imp 2010 3455
all 3456
all 3457
imp 3437 2355
imp 3459 89
imp 3460 89
all 3461
imp 3462 89
imp 3463 89
all 3464
imp 3465 89
imp 3466 89
all 3467
imp 3468 89
imp 3469 89
all 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 755 3475
imp 2010 3476
all 3477
all 3478
= 169 1093
imp 3480 89
all 3481
imp 3482 89
imp 3483 271
all 3484
all 3485
s 2006
* 3487 5
s 3488
= 2377 3489
imp 3490 89
all 3491
imp 3492 89
* 1 3489
+ 3494 1029
= 17 3495
imp 3496 89
all 3497
imp 3498 89
imp 3499 89
imp 3493 3500
imp 3501 89
imp 3502 89
imp 3486 3503
imp 3504 89
imp 3505 89
imp 232 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
= 113 991
imp 3515 89
all 3516
imp 3517 89
imp 3518 2506
all 3519
all 3520
all 3521
imp 3522 89
imp 3514 3523
imp 3524 89
imp 3525 89
imp 3479 3526
imp 3527 89
imp 3528 89
imp 3458 3529
imp 3530 89
imp 3531 89
imp 3402 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
imp 3537 89
all 3538
imp 3539 89
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
all 3544
imp 3545 89
imp 3546 89
all 3547
imp 3548 89
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
= 721 1093
imp 3562 89
all 3563
imp 3564 89
imp 3565 1403
all 3566
all 3567
all 3568
v n28
= 169 3570
imp 3571 89
all 3572
imp 3573 89
imp 3574 271
all 3575
all 3576
s 3054
* 3578 5
s 3579
= 1430 3580
imp 3581 89
all 3582
imp 3583 89
* 1 3580
+ 3585 575
= 17 3586
imp 3587 89
all 3588
imp 3589 89
imp 3590 89
imp 3584 3591
imp 3592 89
imp 3593 89
imp 3577 3594
imp 3595 89
imp 3596 89
imp 232 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 2307
imp 3606 89
imp 3607 89
all 3608
imp 3609 89
imp 3610 89
all 3611
imp 3612 89
imp 3613 89
all 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 2246 3622
imp 3135 3623
all 3624
all 3625
imp 3605 2355
imp 3627 89
imp 3628 89
all 3629
imp 3630 89
imp 3631 89
all 3632
imp 3633 89
imp 3634 89
all 3635
imp 3636 89
imp 3637 89
all 3638
imp 3639 89
imp 3640 89
all 3641
imp 3642 89
imp 755 3643
imp 3135 3644
all 3645
all 3646
= 2377 994
imp 3648 89
all 3649
imp 3650 89
+ 999 1029
= 17 3652
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
imp 3651 3657
imp 3658 89
imp 3659 89
imp 989 3660
imp 3661 89
imp 3662 89
imp 232 3663
imp 3664 89
imp 3665 89
all 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
= 113 1093
imp 3672 89
all 3673
imp 3674 89
imp 3675 2506
all 3676
all 3677
all 3678
imp 3679 89
imp 3671 3680
imp 3681 89
imp 3682 89
imp 3647 3683
imp 3684 89
imp 3685 89
imp 3626 3686
imp 3687 89
imp 3688 89
imp 3569 3689
imp 3690 89
imp 3691 89
all 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
imp 3700 89
all 3701
imp 3702 89
imp 3703 89
all 3704
imp 3705 89
imp 3706 89
all 3707
imp 3708 89
imp 3709 89
all 3710
imp 3711 89
imp 3712 89
all 3713
imp 3714 89
imp 3715 89
all 3716
imp 3717 89
= 169 1091
imp 3719 89
all 3720
imp 3721 89
= 1430 994
imp 3723 89
all 3724
imp 3725 89
+ 999 575
= 17 3727
imp 3728 89
all 3729
imp 3730 89
imp 3731 89
imp 3726 3732
imp 3733 89
imp 3734 89
imp 989 3735
imp 3736 89
imp 3737 89
imp 232 3738
imp 3739 89
imp 3740 89
all 3741
imp 3742 89
imp 3743 89
all 3744
imp 3745 89
imp 3746 3263
imp 3747 89
imp 3748 89
all 3749
imp 3750 89
imp 3751 89
all 3752
imp 3753 89
imp 3754 89
all 3755
imp 3756 89
imp 3757 89
all 3758
imp 3759 89
imp 3760 89
all 3761
imp 3762 89
imp 251 3763
imp 3722 3764
all 3765
all 3766
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
spec 3343 575 3393
= 721 982
imp 3774 89
all 3775
imp 3776 89
imp 3777 1403
all 3778
all 3779
all 3780
v n29
= 169 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 271
all 3787
all 3788
s 3403
* 3790 5
s 3791
= 1430 3792
imp 3793 89
all 3794
imp 3795 89
* 1 3792
+ 3797 575
= 17 3798
imp 3799 89
all 3800
imp 3801 89
imp 3802 89
imp 3796 3803
imp 3804 89
imp 3805 89
imp 3789 3806
imp 3807 89
imp 3808 89
imp 232 3809
imp 3810 89
imp 3811 89
all 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 2307
imp 3818 89
imp 3819 89
all 3820
imp 3821 89
imp 3822 89
all 3823
imp 3824 89
imp 3825 89
all 3826
imp 3827 89
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
all 3832
imp 3833 89
imp 2246 3834
imp 3483 3835
all 3836
all 3837
imp 3817 2355
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
imp 3846 89
all 3847
imp 3848 89
imp 3849 89
all 3850
imp 3851 89
imp 3852 89
all 3853
imp 3854 89
imp 755 3855
imp 3483 3856
all 3857
all 3858
= 2377 2255
imp 3860 89
all 3861
imp 3862 89
+ 2260 1029
= 17 3864
imp 3865 89
all 3866
imp 3867 89
imp 3868 89
imp 3863 3869
imp 3870 89
imp 3871 89
imp 2253 3872
imp 3873 89
imp 3874 89
imp 232 3875
imp 3876 89
imp 3877 89
all 3878
imp 3879 89
imp 3880 89
all 3881
imp 3882 89
= 113 982
imp 3884 89
all 3885
imp 3886 89
imp 3887 2506
all 3888
all 3889
all 3890
imp 3891 89
imp 3883 3892
imp 3893 89
imp 3894 89
imp 3859 3895
imp 3896 89
imp 3897 89
imp 3838 3898
imp 3899 89
imp 3900 89
imp 3781 3901
imp 3902 89
imp 3903 89
all 3904
imp 3905 89
imp 3906 89
all 3907
imp 3908 89
imp 3909 89
all 3910
imp 3911 89
imp 3912 89
all 3913
imp 3914 89
imp 3915 89
all 3916
imp 3917 89
imp 3918 89
all 3919
imp 3920 89
imp 3921 89
all 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
= 721 1708
imp 3931 89
all 3932
imp 3933 89
imp 3934 1403
all 3935
all 3936
all 3937
v n30
= 169 3939
imp 3940 89
all 3941
imp 3942 89
imp 3943 271
all 3944
all 3945
s 3570
* 3947 5
s 3948
= 1430 3949
imp 3950 89
all 3951
imp 3952 89
* 1 3949
+ 3954 575
= 17 3955
imp 3956 89
all 3957
imp 3958 89
imp 3959 89
imp 3953 3960
imp 3961 89
imp 3962 89
imp 3946 3963
imp 3964 89
imp 3965 89
imp 232 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 2307
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 89
all 3980
imp 3981 89
imp 3982 89
all 3983
imp 3984 89
imp 3985 89
all 3986
imp 3987 89
imp 3988 89
all 3989
imp 3990 89
imp 2246 3991
imp 986 3992
all 3993
all 3994
imp 3974 2355
imp 3996 89
imp 3997 89
all 3998
imp 3999 89
imp 4000 89
all 4001
imp 4002 89
imp 4003 89
all 4004
imp 4005 89
imp 4006 89
all 4007
imp 4008 89
imp 4009 89
all 4010
imp 4011 89
imp 755 4012
imp 986 4013
all 4014
all 4015
= 2377 2584
imp 4017 89
all 4018
imp 4019 89
+ 2589 1029
= 17 4021
imp 4022 89
all 4023
imp 4024 89
imp 4025 89
imp 4020 4026
imp 4027 89
imp 4028 89
imp 2581 4029
imp 4030 89
imp 4031 89
imp 232 4032
imp 4033 89
imp 4034 89
all 4035
imp 4036 89
imp 4037 89
all 4038
imp 4039 89
= 113 1708
imp 4041 89
all 4042
imp 4043 89
imp 4044 2506
all 4045
all 4046
all 4047
imp 4048 89
imp 4040 4049
imp 4050 89
imp 4051 89
imp 4016 4052
imp 4053 89
imp 4054 89
imp 3995 4055
imp 4056 89
imp 4057 89
imp 3938 4058
imp 4059 89
imp 4060 89
all 4061
imp 4062 89
imp 4063 89
all 4064
imp 4065 89
imp 4066 89
all 4067
imp 4068 89
imp 4069 89
all 4070
imp 4071 89
imp 4072 89
all 4073
imp 4074 89
imp 4075 89
all 4076
imp 4077 89
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
all 4082
imp 4083 89
imp 4084 89
all 4085
imp 4086 89
+ 992 1
= 4088 2255
imp 4089 89
all 4090
imp 4091 89
+ 2260 991
= 17 4093
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
imp 4092 4098
imp 4099 89
imp 4100 89
imp 2253 4101
imp 4102 89
imp 4103 89
imp 232 4104
imp 4105 89
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
all 4110
imp 4111 89
* 17 991
+ 1 4113
= 5 4114
imp 2501 4115
imp 2453 4116
imp 3887 4117
all 4118
all 4119
all 4120
imp 4121 89
imp 4112 4122
imp 4123 89
imp 4124 89
imp 3859 4125
imp 4126 89
imp 4127 89
imp 3838 4128
imp 4129 89
imp 4130 89
imp 3781 4131
imp 4132 89
imp 4133 89
all 4134
imp 4135 89
imp 4136 89
all 4137
imp 4138 89
imp 4139 89
all 4140
imp 4141 89
imp 4142 89
all 4143
imp 4144 89
imp 4145 89
all 4146
imp 4147 89
imp 4148 89
all 4149
imp 4150 89
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
all 4155
imp 4156 89
spec 4085 746 2222
= 1020 2239
imp 4159 89
all 4160
imp 4161 89
imp 4162 89
imp 2237 4163
imp 4164 89
imp 4165 3622
imp 3135 4166
all 4167
all 4168
+ 3487 1
= 4170 994
imp 4171 89
all 4172
imp 4173 89
+ 999 2006
= 17 4175
imp 4176 89
all 4177
imp 4178 89
imp 4179 89
imp 4174 4180
imp 4181 89
imp 4182 89
imp 989 4183
imp 4184 89
imp 4185 89
imp 232 4186
imp 4187 89
imp 4188 89
all 4189
imp 4190 89
imp 4191 89
all 4192
imp 4193 89
= 982 2413
imp 4195 89
all 4196
imp 4197 89
imp 4198 89
imp 2411 4199
imp 4200 89
imp 4201 2104
imp 4202 89
imp 4203 89
all 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 1291
imp 4210 89
imp 4211 89
imp 525 4212
imp 4213 89
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 1992 4220
all 4221
imp 4222 89
imp 1988 4223
imp 4224 89
imp 4225 89
imp 945 4226
imp 4227 89
imp 4228 89
all 4229
imp 4230 89
imp 4231 89
all 4232
imp 4233 89
* 17 2006
+ 1 4235
= 5 4236
imp 2501 4237
imp 4234 4238
imp 3675 4239
all 4240
all 4241
all 4242
imp 4243 89
imp 4194 4244
imp 4245 89
imp 4246 89
imp 3647 4247
imp 4248 89
imp 4249 89
imp 4169 4250
imp 4251 89
imp 4252 89
imp 3569 4253
imp 4254 89
imp 4255 89
all 4256
imp 4257 89
imp 4258 89
all 4259
imp 4260 89
imp 4261 89
all 4262
imp 4263 89
imp 4264 89
all 4265
imp 4266 89
imp 4267 89
all 4268
imp 4269 89
imp 4270 89
all 4271
imp 4272 89
imp 4273 89
all 4274
imp 4275 89
spec 4155 112 2222
* 168 1029
s 4278
= 7 4279
imp 4280 89
all 4281
imp 4282 89
* 1 4279
+ 4284 5
= 1091 4285
imp 4286 89
all 4287
imp 4288 89
imp 4289 89
imp 4283 4290
imp 4291 89
imp 4292 3454
imp 2010 4293
all 4294
all 4295
+ 1078 1
= 4297 3489
imp 4298 89
all 4299
imp 4300 89
+ 3494 972
= 17 4302
imp 4303 89
all 4304
imp 4305 89
imp 4306 89
imp 4301 4307
imp 4308 89
imp 4309 89
imp 3486 4310
imp 4311 89
imp 4312 89
imp 232 4313
imp 4314 89
imp 4315 89
all 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
* 619 991
s 4322
= 169 4323
imp 4324 89
all 4325
imp 4326 89
* 1 4323
+ 4328 17
= 1093 4329
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 4327 4334
imp 4335 89
imp 4336 2104
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 89
all 4342
imp 4343 89
imp 4344 1291
imp 4345 89
imp 4346 89
imp 525 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 1992 4355
all 4356
imp 4357 89
imp 1988 4358
imp 4359 89
imp 4360 89
imp 945 4361
imp 4362 89
imp 4363 89
all 4364
imp 4365 89
imp 4366 89
all 4367
imp 4368 89
* 17 972
+ 1 4370
= 5 4371
imp 2501 4372
imp 4369 4373
imp 3518 4374
all 4375
all 4376
all 4377
imp 4378 89
imp 4321 4379
imp 4380 89
imp 4381 89
imp 3479 4382
imp 4383 89
imp 4384 89
imp 4296 4385
imp 4386 89
imp 4387 89
imp 3402 4388
imp 4389 89
imp 4390 89
all 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 89
all 4400
imp 4401 89
imp 4402 89
all 4403
imp 4404 89
imp 4405 89
all 4406
imp 4407 89
spec 4274 17 2222
* 168 895
s 4410
= 7 4411
imp 4412 89
all 4413
imp 4414 89
* 1 4411
+ 4416 5
= 1029 4417
imp 4418 89
all 4419
imp 4420 89
imp 4421 89
imp 4415 4422
imp 4423 89
imp 4424 3106
imp 1138 4425
all 4426
all 4427
= 779 748
imp 4429 89
all 4430
imp 4431 89
imp 4432 89
imp 745 4433
imp 4434 89
imp 4435 3127
imp 1138 4436
all 4437
all 4438
+ 2014 1
= 4440 3140
imp 4441 89
all 4442
imp 4443 89
+ 3145 965
= 17 4445
imp 4446 89
all 4447
imp 4448 89
imp 4449 89
imp 4444 4450
imp 4451 89
imp 4452 89
imp 3138 4453
imp 4454 89
imp 4455 89
imp 232 4456
imp 4457 89
imp 4458 89
all 4459
imp 4460 89
imp 4461 89
all 4462
imp 4463 89
* 619 2006
s 4465
= 169 4466
imp 4467 89
all 4468
imp 4469 89
* 1 4466
+ 4471 17
= 991 4472
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
imp 4470 4477
imp 4478 89
imp 4479 2104
imp 4480 89
imp 4481 89
all 4482
imp 4483 89
imp 4484 89
all 4485
imp 4486 89
imp 4487 1291
imp 4488 89
imp 4489 89
imp 525 4490
imp 4491 89
imp 4492 89
all 4493
imp 4494 89
imp 4495 89
all 4496
imp 4497 89
imp 1992 4498
all 4499
imp 4500 89
imp 1988 4501
imp 4502 89
imp 4503 89
imp 945 4504
imp 4505 89
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
all 4510
imp 4511 89
= 972 2461
imp 4513 89
all 4514
imp 4515 89
imp 4516 89
imp 2459 4517
imp 4518 89
imp 4519 2104
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
imp 4524 89
all 4525
imp 4526 89
imp 4527 1291
imp 4528 89
imp 4529 89
imp 525 4530
imp 4531 89
imp 4532 89
all 4533
imp 4534 89
imp 4535 89
all 4536
imp 4537 89
imp 1992 4538
all 4539
imp 4540 89
imp 2149 4541
imp 4542 89
imp 4543 89
imp 945 4544
imp 4545 89
imp 4546 89
all 4547
imp 4548 89
imp 4549 89
all 4550
imp 4551 89
* 17 965
+ 1 4553
= 5 4554
imp 4552 4555
imp 4512 4556
imp 3169 4557
all 4558
all 4559
all 4560
imp 4561 89
imp 4464 4562
imp 4563 89
imp 4564 89
imp 4439 4565
imp 4566 89
imp 4567 89
imp 4428 4568
imp 4569 89
imp 4570 89
imp 3053 4571
imp 4572 89
imp 4573 89
all 4574
imp 4575 89
imp 4576 89
all 4577
imp 4578 89
imp 4579 89
all 4580
imp 4581 89
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
all 4586
imp 4587 89
spec 4406 5 2222
+ 1143 1
= 4590 2016
imp 4591 89
all 4592
imp 4593 89
+ 2021 1142
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 89
imp 2013 4603
imp 4604 89
imp 4605 89
imp 232 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
* 17 1142
+ 1 4615
= 5 4616
imp 2501 4617
imp 2453 4618
imp 3002 4619
all 4620
all 4621
all 4622
imp 4623 89
imp 4614 4624
imp 4625 89
imp 4626 89
imp 2974 4627
imp 4628 89
imp 4629 89
imp 2953 4630
imp 4631 89
imp 4632 89
imp 2898 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
all 4645
imp 4646 89
spec 4586 1 2222
= 1329 886
imp 4649 89
all 4650
imp 4651 89
imp 4652 89
imp 884 4653
imp 4654 89
= 2742 974
imp 4656 89
all 4657
imp 4658 89
imp 4659 89
imp 971 4660
imp 4661 89
imp 4662 1264
imp 4663 89
imp 4664 89
all 4665
imp 4666 89
imp 4667 89
all 4668
imp 4669 89
imp 4670 1291
imp 4671 89
imp 4672 89
imp 525 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 964 4681
all 4682
imp 4683 89
imp 960 4684
imp 4685 89
imp 4686 89
imp 945 4687
imp 4688 89
imp 4689 89
all 4690
imp 4691 89
imp 4692 89
all 4693
imp 4694 89
imp 4695 1384
imp 4696 89
imp 4697 89
imp 933 4698
imp 4699 89
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
all 4704
imp 4705 89
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 894 4710
imp 4711 89
imp 680 4712
imp 4655 4713
imp 2737 4714
all 4715
all 4716
all 4717
= 2006 2288
imp 4719 89
all 4720
imp 4721 89
imp 4722 89
imp 2286 4723
imp 4724 89
imp 4725 1630
imp 4726 89
imp 4727 89
imp 1613 4728
imp 4729 89
imp 4730 89
imp 1513 4731
imp 4732 89
imp 4733 89
imp 1494 4734
imp 4735 89
imp 4736 89
imp 2777 4737
imp 4738 89
imp 4739 89
all 4740
imp 4741 89
imp 4742 89
all 4743
imp 4744 89
imp 4745 89
all 4746
imp 4747 89
imp 4748 89
all 4749
imp 4750 89
imp 4751 89
all 4752
imp 4753 89
imp 788 4754
imp 1529 4755
all 4756
all 4757
imp 584 2815
imp 1529 4759
all 4760
all 4761
+ 2659 1
= 4763 1145
imp 4764 89
all 4765
imp 4766 89
+ 1150 1329
= 17 4768
imp 4769 89
all 4770
imp 4771 89
imp 4772 89
imp 4767 4773
imp 4774 89
imp 4775 89
imp 1141 4776
imp 4777 89
imp 4778 89
imp 232 4779
imp 4780 89
imp 4781 89
all 4782
imp 4783 89
imp 4784 89
all 4785
imp 4786 89
imp 981 2104
imp 4788 89
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
all 4793
imp 4794 89
imp 4795 1291
imp 4796 89
imp 4797 89
imp 525 4798
imp 4799 89
imp 4800 89
all 4801
imp 4802 89
imp 4803 89
all 4804
imp 4805 89
imp 1992 4806
all 4807
imp 4808 89
imp 1988 4809
imp 4810 89
imp 4811 89
imp 945 4812
imp 4813 89
imp 4814 89
all 4815
imp 4816 89
imp 4817 89
all 4818
imp 4819 89
imp 2149 2126
imp 4821 89
imp 4822 89
imp 945 4823
imp 4824 89
imp 4825 89
all 4826
imp 4827 89
imp 4828 89
all 4829
imp 4830 89
* 17 1329
+ 1 4832
= 5 4833
imp 4831 4834
imp 4820 4835
imp 2847 4836
all 4837
all 4838
all 4839
imp 4840 89
imp 4787 4841
imp 4842 89
imp 4843 89
imp 4762 4844
imp 4845 89
imp 4846 89
imp 4758 4847
imp 4848 89
imp 4849 89
imp 4718 4850
imp 4851 89
imp 4852 89
all 4853
imp 4854 89
imp 4855 89
all 4856
imp 4857 89
imp 4858 89
all 4859
imp 4860 89
spec 4645 575 2222
imp 1756 1384
imp 4863 89
imp 4864 89
imp 933 4865
imp 4866 89
imp 4867 89
all 4868
imp 4869 89
imp 4870 89
all 4871
imp 4872 89
imp 4873 89
all 4874
imp 4875 89
imp 4876 89
imp 894 4877
imp 4878 89
imp 680 4879
imp 1692 4880
imp 2570 4881
all 4882
all 4883
all 4884
imp 2609 1881
imp 4886 89
imp 4887 89
all 4888
imp 4889 89
imp 4890 89
all 4891
imp 4892 89
imp 4893 89
all 4894
imp 4895 89
imp 4896 89
all 4897
imp 4898 89
imp 4899 89
all 4900
imp 4901 89
imp 755 4902
imp 1425 4903
all 4904
all 4905
= 7 437
imp 4907 89
all 4908
imp 4909 89
* 1 437
+ 4911 5
= 568 4912
imp 4913 89
all 4914
imp 4915 89
imp 4916 89
imp 4910 4917
imp 4918 89
imp 4919 2647
imp 1425 4920
all 4921
all 4922
+ 1021 1
= 4924 2661
imp 4925 89
all 4926
imp 4927 89
+ 2666 1020
= 17 4929
imp 4930 89
all 4931
imp 4932 89
imp 4933 89
imp 4928 4934
imp 4935 89
imp 4936 89
imp 2658 4937
imp 4938 89
imp 4939 89
imp 232 4940
imp 4941 89
imp 4942 89
all 4943
imp 4944 89
imp 4945 89
all 4946
imp 4947 89
imp 1988 2490
imp 4949 89
imp 4950 89
imp 945 4951
imp 4952 89
imp 4953 89
all 4954
imp 4955 89
imp 4956 89
all 4957
imp 4958 89
* 619 1020
s 4960
= 169 4961
imp 4962 89
all 4963
imp 4964 89
* 1 4961
+ 4966 17
= 1329 4967
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
imp 4965 4972
imp 4973 89
imp 4974 2104
imp 4975 89
imp 4976 89
all 4977
imp 4978 89
imp 4979 89
all 4980
imp 4981 89
imp 4982 1291
imp 4983 89
imp 4984 89
imp 525 4985
imp 4986 89
imp 4987 89
all 4988
imp 4989 89
imp 4990 89
all 4991
imp 4992 89
imp 1992 4993
all 4994
imp 4995 89
imp 2149 4996
imp 4997 89
imp 4998 89
imp 945 4999
imp 5000 89
imp 5001 89
all 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
* 17 1020
+ 1 5008
= 5 5009
imp 5007 5010
imp 4959 5011
imp 2690 5012
all 5013
all 5014
all 5015
imp 5016 89
imp 4948 5017
imp 5018 89
imp 5019 89
imp 4923 5020
imp 5021 89
imp 5022 89
imp 4906 5023
imp 5024 89
imp 5025 89
imp 4885 5026
imp 5027 89
imp 5028 89
all 5029
imp 5030 89
imp 5031 89
all 5032
imp 5033 89
spec 4859 568 2222
* 354 1029
s 5036
= 169 5037
imp 5038 89
all 5039
imp 5040 89
* 1 5037
+ 5042 17
= 1091 5043
imp 5044 89
all 5045
imp 5046 89
imp 5047 89
imp 5041 5048
imp 5049 89
= 895 673
imp 5051 89
all 5052
imp 5053 89
imp 5054 89
imp 672 5055
imp 5056 89
* 619 982
s 5058
= 169 5059
imp 5060 89
all 5061
imp 5062 89
* 1 5059
+ 5064 17
= 1708 5065
imp 5066 89
all 5067
imp 5068 89
imp 5069 89
imp 5063 5070
imp 5071 89
imp 5072 1264
imp 5073 89
imp 5074 89
all 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 1291
imp 5081 89
imp 5082 89
imp 525 5083
imp 5084 89
imp 5085 89
all 5086
imp 5087 89
imp 5088 89
all 5089
imp 5090 89
imp 964 5091
all 5092
imp 5093 89
imp 960 5094
imp 5095 89
imp 5096 89
imp 945 5097
imp 5098 89
imp 5099 89
all 5100
imp 5101 89
imp 5102 89
all 5103
imp 5104 89
= 1093 1337
imp 5106 89
all 5107
imp 5108 89
imp 5109 89
imp 1335 5110
imp 5111 89
imp 5112 1264
imp 5113 89
imp 5114 89
all 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 1291
imp 5121 89
imp 5122 89
imp 525 5123
imp 5124 89
imp 5125 89
all 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 964 5131
all 5132
imp 5133 89
imp 1328 5134
imp 5135 89
imp 5136 89
imp 945 5137
imp 5138 89
imp 5139 89
all 5140
imp 5141 89
imp 5142 89
all 5143
imp 5144 89
imp 5145 1381
imp 5146 89
imp 5147 89
imp 5105 5148
imp 5149 89
imp 5150 89
imp 933 5151
imp 5152 89
imp 5153 89
all 5154
imp 5155 89
imp 5156 89
all 5157
imp 5158 89
imp 5159 89
all 5160
imp 5161 89
imp 5162 89
imp 894 5163
imp 5164 89
imp 5057 5165
imp 5050 5166
imp 2227 5167
all 5168
all 5169
all 5170
* 1429 1142
s 5172
= 7 5173
imp 5174 89
all 5175
imp 5176 89
* 1 5173
+ 5178 5
= 965 5179
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
imp 5177 5184
imp 5185 89
imp 5186 1630
imp 5187 89
imp 5188 89
imp 1613 5189
imp 5190 89
imp 5191 89
imp 1513 5192
imp 5193 89
imp 5194 89
imp 1494 5195
imp 5196 89
imp 5197 89
imp 2280 5198
imp 5199 89
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
all 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
imp 5212 89
all 5213
imp 5214 89
imp 584 5215
imp 2045 5216
all 5217
all 5218
= 1329 2336
imp 5220 89
all 5221
imp 5222 89
imp 5223 89
imp 2334 5224
imp 5225 89
imp 5226 1630
imp 5227 89
imp 5228 89
imp 1613 5229
imp 5230 89
imp 5231 89
imp 1513 5232
imp 5233 89
imp 5234 89
imp 1494 5235
imp 5236 89
imp 5237 89
imp 2280 5238
imp 5239 89
imp 5240 89
all 5241
imp 5242 89
imp 5243 89
all 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
imp 5252 89
all 5253
imp 5254 89
imp 803 5255
imp 2045 5256
all 5257
all 5258
+ 1431 1
= 5260 1534
imp 5261 89
all 5262
imp 5263 89
+ 1539 1091
= 17 5265
imp 5266 89
all 5267
imp 5268 89
imp 5269 89
imp 5264 5270
imp 5271 89
imp 5272 89
imp 1532 5273
imp 5274 89
imp 5275 89
imp 232 5276
imp 5277 89
imp 5278 89
all 5279
imp 5280 89
imp 5281 89
all 5282
imp 5283 89
* 17 1091
+ 1 5285
= 5 5286
imp 2197 5287
imp 2137 5288
imp 2405 5289
all 5290
all 5291
all 5292
imp 5293 89
imp 5284 5294
imp 5295 89
imp 5296 89
imp 5259 5297
imp 5298 89
imp 5299 89
imp 5219 5300
imp 5301 89
imp 5302 89
imp 5171 5303
imp 5304 89
imp 5305 89
all 5306
imp 5307 89
spec 5032 420 2222
= 721 1020
imp 5310 89
all 5311
imp 5312 89
= 169 1694
imp 5314 89
all 5315
imp 5316 89
+ 1699 17
= 1029 5318
imp 5319 89
all 5320
imp 5321 89
imp 5322 89
imp 5317 5323
imp 5324 89
* 354 746
s 5326
= 7 5327
imp 5328 89
all 5329
imp 5330 89
* 1 5327
+ 5332 5
= 779 5333
imp 5334 89
all 5335
imp 5336 89
imp 5337 89
imp 5331 5338
imp 5339 89
imp 960 1793
imp 5341 89
imp 5342 89
imp 945 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
imp 5348 89
all 5349
imp 5350 89
imp 4479 1264
imp 5352 89
imp 5353 89
all 5354
imp 5355 89
imp 5356 89
all 5357
imp 5358 89
imp 5359 1291
imp 5360 89
imp 5361 89
imp 525 5362
imp 5363 89
imp 5364 89
all 5365
imp 5366 89
imp 5367 89
all 5368
imp 5369 89
imp 964 5370
all 5371
imp 5372 89
imp 1328 5373
imp 5374 89
imp 5375 89
imp 945 5376
imp 5377 89
imp 5378 89
all 5379
imp 5380 89
imp 5381 89
all 5382
imp 5383 89
imp 5384 1381
imp 5385 89
imp 5386 89
imp 5351 5387
imp 5388 89
imp 5389 89
imp 933 5390
imp 5391 89
imp 5392 89
all 5393
imp 5394 89
imp 5395 89
all 5396
imp 5397 89
imp 5398 89
all 5399
imp 5400 89
imp 5401 89
imp 894 5402
imp 5403 89
imp 5340 5404
imp 5325 5405
imp 5313 5406
all 5407
all 5408
all 5409
imp 3746 1929
imp 5411 89
imp 5412 89
all 5413
imp 5414 89
imp 5415 89
all 5416
imp 5417 89
imp 5418 89
all 5419
imp 5420 89
imp 5421 89
all 5422
imp 5423 89
imp 5424 89
all 5425
imp 5426 89
imp 4919 5427
imp 3722 5428
all 5429
all 5430
= 2377 1433
imp 5432 89
all 5433
imp 5434 89
+ 1438 1029
= 17 5436
imp 5437 89
all 5438
imp 5439 89
imp 5440 89
imp 5435 5441
imp 5442 89
imp 5443 89
imp 1428 5444
imp 5445 89
imp 5446 89
imp 232 5447
imp 5448 89
imp 5449 89
all 5450
imp 5451 89
imp 5452 89
all 5453
imp 5454 89
= 113 1020
imp 5456 89
all 5457
imp 5458 89
imp 1988 4996
imp 5460 89
imp 5461 89
imp 945 5462
imp 5463 89
imp 5464 89
all 5465
imp 5466 89
imp 5467 89
all 5468
imp 5469 89
* 619 1029
s 5471
= 169 5472
imp 5473 89
all 5474
imp 5475 89
* 1 5472
+ 5477 17
= 1091 5478
imp 5479 89
all 5480
imp 5481 89
imp 5482 89
imp 5476 5483
imp 5484 89
imp 5485 2104
imp 5486 89
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
all 5491
imp 5492 89
imp 5493 1291
imp 5494 89
imp 5495 89
imp 525 5496
imp 5497 89
imp 5498 89
all 5499
imp 5500 89
imp 5501 89
all 5502
imp 5503 89
imp 1992 5504
all 5505
imp 5506 89
imp 2149 5507
imp 5508 89
imp 5509 89
imp 945 5510
imp 5511 89
imp 5512 89
all 5513
imp 5514 89
imp 5515 89
all 5516
imp 5517 89
imp 5518 2504
imp 5470 5519
imp 5459 5520
all 5521
all 5522
all 5523
imp 5524 89
imp 5455 5525
imp 5526 89
imp 5527 89
imp 3767 5528
imp 5529 89
imp 5530 89
imp 5431 5531
imp 5532 89
imp 5533 89
imp 5410 5534
imp 5535 89
spec 5306 127 2222
mp 5410 2222 2222
mp 5431 2222 2222
mp 3767 2222 2222
mp 5455 2222 2222
* 354 779
s 5542
= 7 5543
imp 5544 89
all 5545
imp 5546 89
* 1 5543
+ 5548 5
= 895 5549
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
imp 5547 5554
imp 5555 89
imp 4336 1264
imp 5557 89
imp 5558 89
all 5559
imp 5560 89
imp 5561 89
all 5562
imp 5563 89
imp 5564 1291
imp 5565 89
imp 5566 89
imp 525 5567
imp 5568 89
imp 5569 89
all 5570
imp 5571 89
imp 5572 89
all 5573
imp 5574 89
imp 964 5575
all 5576
imp 5577 89
imp 1328 5578
imp 5579 89
imp 5580 89
imp 945 5581
imp 5582 89
imp 5583 89
all 5584
imp 5585 89
imp 5586 89
all 5587
imp 5588 89
imp 5589 1381
imp 5590 89
imp 5591 89
imp 5105 5592
imp 5593 89
imp 5594 89
imp 933 5595
imp 5596 89
imp 5597 89
all 5598
imp 5599 89
imp 5600 89
all 5601
imp 5602 89
imp 5603 89
all 5604
imp 5605 89
imp 5606 89
imp 894 5607
imp 5608 89
imp 5556 5609
imp 5050 5610
imp 2227 5611
all 5612
all 5613
all 5614
imp 2280 3316
imp 5616 89
imp 5617 89
all 5618
imp 5619 89
imp 5620 89
all 5621
imp 5622 89
imp 5623 89
all 5624
imp 5625 89
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
all 5630
imp 5631 89
imp 803 5632
imp 2045 5633
all 5634
all 5635
= 721 1534
imp 5637 89
all 5638
imp 5639 89
+ 1539 112
= 17 5641
imp 5642 89
all 5643
imp 5644 89
imp 5645 89
imp 5640 5646
imp 5647 89
imp 5648 89
imp 1532 5649
imp 5650 89
imp 5651 89
imp 232 5652
imp 5653 89
imp 5654 89
all 5655
imp 5656 89
imp 5657 89
all 5658
imp 5659 89
imp 2405 2202
all 5661
all 5662
all 5663
imp 5660 5664
imp 5636 5665
imp 5219 5666
imp 5615 5667
imp 2570 1826
all 5669
all 5670
all 5671
= 568 699
imp 5673 89
all 5674
imp 5675 89
imp 5676 89
imp 697 5677
imp 5678 89
imp 2609 1929
imp 5680 89
imp 5681 89
all 5682
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
all 5691
imp 5692 89
imp 5693 89
all 5694
imp 5695 89
imp 5679 5696
imp 1425 5697
all 5698
all 5699
= 721 2661
imp 5701 89
all 5702
imp 5703 89
+ 2666 112
= 17 5705
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
imp 5704 5710
imp 5711 89
imp 5712 89
imp 2658 5713
imp 5714 89
imp 5715 89
imp 232 5716
imp 5717 89
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
all 5722
imp 5723 89
= 1329 2157
imp 5725 89
all 5726
imp 5727 89
imp 5728 89
imp 2155 5729
imp 5730 89
imp 5731 2104
imp 5732 89
imp 5733 89
all 5734
imp 5735 89
imp 5736 89
all 5737
imp 5738 89
imp 5739 1291
imp 5740 89
imp 5741 89
imp 525 5742
imp 5743 89
imp 5744 89
all 5745
imp 5746 89
imp 5747 89
all 5748
imp 5749 89
imp 1992 5750
all 5751
imp 5752 89
imp 2149 5753
imp 5754 89
imp 5755 89
imp 945 5756
imp 5757 89
imp 5758 89
all 5759
imp 5760 89
imp 5761 89
all 5762
imp 5763 89
imp 5764 2200
imp 4959 5765
imp 2690 5766
all 5767
all 5768
all 5769
imp 5724 5770
imp 5700 5771
imp 4906 5772
imp 5672 5773
all 5774
* 354 1020
s 5776
= 169 5777
imp 5778 89
all 5779
imp 5780 89
* 1 5777
+ 5782 17
= 1329 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
= 7 5037
imp 5791 89
all 5792
imp 5793 89
+ 5042 5
= 1091 5795
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
imp 5794 5800
imp 5801 89
* 619 1105
s 5803
= 169 5804
imp 5805 89
all 5806
imp 5807 89
* 1 5804
+ 5809 17
= 2742 5810
imp 5811 89
all 5812
imp 5813 89
imp 5814 89
imp 5808 5815
imp 5816 89
imp 5817 1264
imp 5818 89
imp 5819 89
all 5820
imp 5821 89
imp 5822 89
all 5823
imp 5824 89
imp 5825 1291
imp 5826 89
imp 5827 89
imp 525 5828
imp 5829 89
imp 5830 89
all 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 964 5836
all 5837
imp 5838 89
imp 960 5839
imp 5840 89
imp 5841 89
imp 945 5842
imp 5843 89
imp 5844 89
all 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 1328 5094
imp 5851 89
imp 5852 89
imp 945 5853
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 89
all 5859
imp 5860 89
imp 5861 1381
imp 5862 89
imp 5863 89
imp 5850 5864
imp 5865 89
imp 5866 89
imp 933 5867
imp 5868 89
imp 5869 89
all 5870
imp 5871 89
imp 5872 89
all 5873
imp 5874 89
imp 5875 89
all 5876
imp 5877 89
imp 5878 89
imp 894 5879
imp 5880 89
imp 5802 5881
imp 5790 5882
imp 2737 5883
all 5884
all 5885
all 5886
* 1429 972
s 5888
= 7 5889
imp 5890 89
all 5891
imp 5892 89
* 1 5889
+ 5894 5
= 2006 5895
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 5893 5900
imp 5901 89
imp 5902 1630
imp 5903 89
imp 5904 89
imp 1613 5905
imp 5906 89
imp 5907 89
imp 1513 5908
imp 5909 89
imp 5910 89
imp 1494 5911
imp 5912 89
imp 5913 89
imp 2777 5914
imp 5915 89
imp 5916 89
all 5917
imp 5918 89
imp 5919 89
all 5920
imp 5921 89
imp 5922 89
all 5923
imp 5924 89
imp 5925 89
all 5926
imp 5927 89
imp 5928 89
all 5929
imp 5930 89
imp 788 5931
imp 1529 5932
all 5933
all 5934
imp 2777 5198
imp 5936 89
imp 5937 89
all 5938
imp 5939 89
imp 5940 89
all 5941
imp 5942 89
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
all 5947
imp 5948 89
imp 5949 89
all 5950
imp 5951 89
imp 803 5952
imp 1529 5953
all 5954
all 5955
= 721 1145
imp 5957 89
all 5958
imp 5959 89
+ 1150 112
= 17 5961
imp 5962 89
all 5963
imp 5964 89
imp 5965 89
imp 5960 5966
imp 5967 89
imp 5968 89
imp 1141 5969
imp 5970 89
imp 5971 89
imp 232 5972
imp 5973 89
imp 5974 89
all 5975
imp 5976 89
imp 5977 89
all 5978
imp 5979 89
imp 4820 2201
imp 2847 5981
all 5982
all 5983
all 5984
imp 5980 5985
imp 5956 5986
imp 5935 5987
imp 5887 5988
all 5989
all 5990
* 354 1329
s 5992
= 169 5993
imp 5994 89
all 5995
imp 5996 89
* 1 5993
+ 5998 17
= 1142 5999
imp 6000 89
all 6001
imp 6002 89
imp 6003 89
imp 5997 6004
imp 6005 89
= 7 1679
imp 6007 89
all 6008
imp 6009 89
+ 1684 5
= 1020 6011
imp 6012 89
all 6013
imp 6014 89
imp 6015 89
imp 6010 6016
imp 6017 89
* 619 2742
s 6019
= 169 6020
imp 6021 89
all 6022
imp 6023 89
* 1 6020
+ 6025 17
= 1096 6026
imp 6027 89
all 6028
imp 6029 89
imp 6030 89
imp 6024 6031
imp 6032 89
imp 6033 1264
imp 6034 89
imp 6035 89
all 6036
imp 6037 89
imp 6038 89
all 6039
imp 6040 89
imp 6041 1291
imp 6042 89
imp 6043 89
imp 525 6044
imp 6045 89
imp 6046 89
all 6047
imp 6048 89
imp 6049 89
all 6050
imp 6051 89
imp 964 6052
all 6053
imp 6054 89
imp 960 6055
imp 6056 89
imp 6057 89
imp 945 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 1328 1745
imp 6067 89
imp 6068 89
imp 945 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 1381
imp 6078 89
imp 6079 89
imp 6066 6080
imp 6081 89
imp 6082 89
imp 933 6083
imp 6084 89
imp 6085 89
all 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
imp 6091 89
all 6092
imp 6093 89
imp 6094 89
imp 894 6095
imp 6096 89
imp 6018 6097
imp 6006 6098
imp 2894 6099
all 6100
all 6101
all 6102
= 895 577
imp 6104 89
all 6105
imp 6106 89
imp 6107 89
imp 574 6108
imp 6109 89
* 1429 2006
s 6111
= 7 6112
imp 6113 89
all 6114
imp 6115 89
* 1 6112
+ 6117 5
= 991 6118
imp 6119 89
all 6120
imp 6121 89
imp 6122 89
imp 6116 6123
imp 6124 89
imp 6125 1630
imp 6126 89
imp 6127 89
imp 1613 6128
imp 6129 89
imp 6130 89
imp 1513 6131
imp 6132 89
imp 6133 89
imp 1494 6134
imp 6135 89
imp 6136 89
imp 2932 6137
imp 6138 89
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
all 6143
imp 6144 89
imp 6145 89
all 6146
imp 6147 89
imp 6148 89
all 6149
imp 6150 89
imp 6151 89
all 6152
imp 6153 89
imp 6110 6154
imp 2655 6155
all 6156
all 6157
imp 2932 1881
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 89
all 6164
imp 6165 89
imp 6166 89
all 6167
imp 6168 89
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
all 6173
imp 6174 89
imp 803 6175
imp 2655 6176
all 6177
all 6178
= 721 2016
imp 6180 89
all 6181
imp 6182 89
+ 2021 112
= 17 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6183 6189
imp 6190 89
imp 6191 89
imp 2013 6192
imp 6193 89
imp 6194 89
imp 232 6195
imp 6196 89
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
all 6201
imp 6202 89
= 2006 1337
imp 6204 89
all 6205
imp 6206 89
imp 6207 89
imp 1335 6208
imp 6209 89
imp 6210 2104
imp 6211 89
imp 6212 89
all 6213
imp 6214 89
imp 6215 89
all 6216
imp 6217 89
imp 6218 1291
imp 6219 89
imp 6220 89
imp 525 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
imp 6226 89
all 6227
imp 6228 89
imp 1992 6229
all 6230
imp 6231 89
imp 1988 6232
imp 6233 89
imp 6234 89
imp 945 6235
imp 6236 89
imp 6237 89
all 6238
imp 6239 89
imp 6240 89
all 6241
imp 6242 89
imp 6243 2201
imp 3002 6244
all 6245
all 6246
all 6247
imp 6203 6248
imp 6179 6249
imp 6158 6250
imp 6103 6251
all 6252
all 6253
all 6254
* 354 1142
s 6256
= 169 6257
imp 6258 89
all 6259
imp 6260 89
* 1 6257
+ 6262 17
= 965 6263
imp 6264 89
all 6265
imp 6266 89
imp 6267 89
imp 6261 6268
imp 6269 89
= 7 5777
imp 6271 89
all 6272
imp 6273 89
+ 5782 5
= 1329 6275
imp 6276 89
all 6277
imp 6278 89
imp 6279 89
imp 6274 6280
imp 6281 89
* 619 1096
s 6283
= 169 6284
imp 6285 89
all 6286
imp 6287 89
* 1 6284
+ 6289 17
= 3054 6290
imp 6291 89
all 6292
imp 6293 89
imp 6294 89
imp 6288 6295
imp 6296 89
imp 6297 1264
imp 6298 89
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
all 6303
imp 6304 89
imp 6305 1291
imp 6306 89
imp 6307 89
imp 525 6308
imp 6309 89
imp 6310 89
all 6311
imp 6312 89
imp 6313 89
all 6314
imp 6315 89
imp 964 6316
all 6317
imp 6318 89
imp 960 6319
imp 6320 89
imp 6321 89
imp 945 6322
imp 6323 89
imp 6324 89
all 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 1328 5839
imp 6331 89
imp 6332 89
imp 945 6333
imp 6334 89
imp 6335 89
all 6336
imp 6337 89
imp 6338 89
all 6339
imp 6340 89
imp 6341 1381
imp 6342 89
imp 6343 89
imp 6330 6344
imp 6345 89
imp 6346 89
imp 933 6347
imp 6348 89
imp 6349 89
all 6350
imp 6351 89
imp 6352 89
all 6353
imp 6354 89
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 894 6359
imp 6360 89
imp 6282 6361
imp 6270 6362
imp 3049 6363
all 6364
all 6365
all 6366
* 1429 991
s 6368
= 7 6369
imp 6370 89
all 6371
imp 6372 89
* 1 6369
+ 6374 5
= 1093 6375
imp 6376 89
all 6377
imp 6378 89
imp 6379 89
imp 6373 6380
imp 6381 89
imp 6382 1630
imp 6383 89
imp 6384 89
imp 1613 6385
imp 6386 89
imp 6387 89
imp 1513 6388
imp 6389 89
imp 6390 89
imp 1494 6391
imp 6392 89
imp 6393 89
imp 3089 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6402 89
all 6403
imp 6404 89
imp 6405 89
all 6406
imp 6407 89
imp 6408 89
all 6409
imp 6410 89
imp 584 6411
imp 1138 6412
all 6413
all 6414
imp 3089 5914
imp 6416 89
imp 6417 89
all 6418
imp 6419 89
imp 6420 89
all 6421
imp 6422 89
imp 6423 89
all 6424
imp 6425 89
imp 6426 89
all 6427
imp 6428 89
imp 6429 89
all 6430
imp 6431 89
imp 803 6432
imp 1138 6433
all 6434
all 6435
= 721 3140
imp 6437 89
all 6438
imp 6439 89
+ 3145 112
= 17 6441
imp 6442 89
all 6443
imp 6444 89
imp 6445 89
imp 6440 6446
imp 6447 89
imp 6448 89
imp 3138 6449
imp 6450 89
imp 6451 89
imp 232 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 89
all 6458
imp 6459 89
imp 3169 2202
all 6461
all 6462
all 6463
imp 6460 6464
imp 6436 6465
imp 6415 6466
imp 6367 6467
all 6468
all 6469
all 6470
all 6471
* 354 965
s 6473
= 169 6474
imp 6475 89
all 6476
imp 6477 89
* 1 6474
+ 6479 17
= 972 6480
imp 6481 89
all 6482
imp 6483 89
imp 6484 89
imp 6478 6485
imp 6486 89
= 7 5993
imp 6488 89
all 6489
imp 6490 89
+ 5998 5
= 1142 6492
imp 6493 89
all 6494
imp 6495 89
imp 6496 89
imp 6491 6497
imp 6498 89
* 619 3054
s 6500
= 169 6501
imp 6502 89
all 6503
imp 6504 89
* 1 6501
+ 6506 17
= 3403 6507
imp 6508 89
all 6509
imp 6510 89
imp 6511 89
imp 6505 6512
imp 6513 89
imp 6514 1264
imp 6515 89
imp 6516 89
all 6517
imp 6518 89
imp 6519 89
all 6520
imp 6521 89
imp 6522 1291
imp 6523 89
imp 6524 89
imp 525 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
imp 964 6533
all 6534
imp 6535 89
imp 960 6536
imp 6537 89
imp 6538 89
imp 945 6539
imp 6540 89
imp 6541 89
all 6542
imp 6543 89
imp 6544 89
all 6545
imp 6546 89
imp 1328 6055
imp 6548 89
imp 6549 89
imp 945 6550
imp 6551 89
imp 6552 89
all 6553
imp 6554 89
imp 6555 89
all 6556
imp 6557 89
imp 6558 1381
imp 6559 89
imp 6560 89
imp 6547 6561
imp 6562 89
imp 6563 89
imp 933 6564
imp 6565 89
imp 6566 89
all 6567
imp 6568 89
imp 6569 89
all 6570
imp 6571 89
imp 6572 89
all 6573
imp 6574 89
imp 6575 89
imp 894 6576
imp 6577 89
imp 6499 6578
imp 6487 6579
imp 1677 6580
all 6581
all 6582
all 6583
* 1429 1093
s 6585
= 7 6586
imp 6587 89
all 6588
imp 6589 89
* 1 6586
+ 6591 5
= 982 6592
imp 6593 89
all 6594
imp 6595 89
imp 6596 89
imp 6590 6597
imp 6598 89
imp 6599 1630
imp 6600 89
imp 6601 89
imp 1613 6602
imp 6603 89
imp 6604 89
imp 1513 6605
imp 6606 89
imp 6607 89
imp 1494 6608
imp 6609 89
imp 6610 89
imp 1854 6611
imp 6612 89
imp 6613 89
all 6614
imp 6615 89
imp 6616 89
all 6617
imp 6618 89
imp 6619 89
all 6620
imp 6621 89
imp 6622 89
all 6623
imp 6624 89
imp 6625 89
all 6626
imp 6627 89
imp 584 6628
imp 1174 6629
all 6630
all 6631
imp 1854 6137
imp 6633 89
imp 6634 89
all 6635
imp 6636 89
imp 6637 89
all 6638
imp 6639 89
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
all 6644
imp 6645 89
imp 6646 89
all 6647
imp 6648 89
imp 803 6649
imp 1174 6650
all 6651
all 6652
imp 6653 2207
imp 6632 6654
imp 6584 6655
all 6656
all 6657
all 6658
all 6659
all 6660
* 354 972
s 6662
= 169 6663
imp 6664 89
all 6665
imp 6666 89
* 1 6663
+ 6668 17
= 2006 6669
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
imp 6667 6674
imp 6675 89
= 965 1700
imp 6677 89
all 6678
imp 6679 89
imp 6680 89
imp 1698 6681
imp 6682 89
* 619 3403
s 6684
= 169 6685
imp 6686 89
all 6687
imp 6688 89
* 1 6685
+ 6690 17
= 3570 6691
imp 6692 89
all 6693
imp 6694 89
imp 6695 89
imp 6689 6696
imp 6697 89
imp 6698 1264
imp 6699 89
imp 6700 89
all 6701
imp 6702 89
imp 6703 89
all 6704
imp 6705 89
imp 6706 1291
imp 6707 89
imp 6708 89
imp 525 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 964 6717
all 6718
imp 6719 89
imp 960 6720
imp 6721 89
imp 6722 89
imp 945 6723
imp 6724 89
imp 6725 89
all 6726
imp 6727 89
imp 6728 89
all 6729
imp 6730 89
= 3054 1764
imp 6732 89
all 6733
imp 6734 89
imp 6735 89
imp 1762 6736
imp 6737 89
imp 6738 1264
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6746 1291
imp 6747 89
imp 6748 89
imp 525 6749
imp 6750 89
imp 6751 89
all 6752
imp 6753 89
imp 6754 89
all 6755
imp 6756 89
imp 964 6757
all 6758
imp 6759 89
imp 1328 6760
imp 6761 89
imp 6762 89
imp 945 6763
imp 6764 89
imp 6765 89
all 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 1381
imp 6772 89
imp 6773 89
imp 6731 6774
imp 6775 89
imp 6776 89
imp 933 6777
imp 6778 89
imp 6779 89
all 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
imp 894 6789
imp 6790 89
imp 6683 6791
imp 6676 6792
imp 1677 6793
all 6794
all 6795
all 6796
* 1429 982
s 6798
= 7 6799
imp 6800 89
all 6801
imp 6802 89
* 1 6799
+ 6804 5
= 1708 6805
imp 6806 89
all 6807
imp 6808 89
imp 6809 89
imp 6803 6810
imp 6811 89
imp 6812 1630
imp 6813 89
imp 6814 89
imp 1613 6815
imp 6816 89
imp 6817 89
imp 1513 6818
imp 6819 89
imp 6820 89
imp 1494 6821
imp 6822 89
imp 6823 89
imp 1854 6824
imp 6825 89
imp 6826 89
all 6827
imp 6828 89
imp 6829 89
all 6830
imp 6831 89
imp 6832 89
all 6833
imp 6834 89
imp 6835 89
all 6836
imp 6837 89
imp 6838 89
all 6839
imp 6840 89
imp 584 6841
imp 1174 6842
all 6843
all 6844
= 1093 1910
imp 6846 89
all 6847
imp 6848 89
imp 6849 89
imp 1908 6850
imp 6851 89
imp 6852 1630
imp 6853 89
imp 6854 89
imp 1613 6855
imp 6856 89
imp 6857 89
imp 1513 6858
imp 6859 89
imp 6860 89
imp 1494 6861
imp 6862 89
imp 6863 89
imp 1854 6864
imp 6865 89
imp 6866 89
all 6867
imp 6868 89
imp 6869 89
all 6870
imp 6871 89
imp 6872 89
all 6873
imp 6874 89
imp 6875 89
all 6876
imp 6877 89
imp 6878 89
all 6879
imp 6880 89
imp 803 6881
imp 1174 6882
all 6883
all 6884
imp 6885 2207
imp 6845 6886
imp 6797 6887
all 6888
all 6889
all 6890
all 6891
all 6892
all 6893
* 354 2006
s 6895
= 169 6896
imp 6897 89
all 6898
imp 6899 89
* 1 6896
+ 6901 17
= 991 6902
imp 6903 89
all 6904
imp 6905 89
imp 6906 89
imp 6900 6907
imp 6908 89
* 619 3570
s 6910
= 169 6911
imp 6912 89
all 6913
imp 6914 89
* 1 6911
+ 6916 17
= 3782 6917
imp 6918 89
all 6919
imp 6920 89
imp 6921 89
imp 6915 6922
imp 6923 89
imp 6924 1264
imp 6925 89
imp 6926 89
all 6927
imp 6928 89
imp 6929 89
all 6930
imp 6931 89
imp 6932 1291
imp 6933 89
imp 6934 89
imp 525 6935
imp 6936 89
imp 6937 89
all 6938
imp 6939 89
imp 6940 89
all 6941
imp 6942 89
imp 964 6943
all 6944
imp 6945 89
imp 960 6946
imp 6947 89
imp 6948 89
imp 945 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6954 89
all 6955
imp 6956 89
imp 6957 1807
imp 6958 89
imp 6959 89
imp 933 6960
imp 6961 89
imp 6962 89
all 6963
imp 6964 89
imp 6965 89
all 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
imp 894 6972
imp 6973 89
imp 1707 6974
imp 6909 6975
imp 1677 6976
all 6977
all 6978
all 6979
* 1429 1708
s 6981
= 7 6982
imp 6983 89
all 6984
imp 6985 89
* 1 6982
+ 6987 5
= 1105 6988
imp 6989 89
all 6990
imp 6991 89
imp 6992 89
imp 6986 6993
imp 6994 89
imp 6995 1630
imp 6996 89
imp 6997 89
imp 1613 6998
imp 6999 89
imp 7000 89
imp 1513 7001
imp 7002 89
imp 7003 89
imp 1494 7004
imp 7005 89
imp 7006 89
imp 1854 7007
imp 7008 89
imp 7009 89
all 7010
imp 7011 89
imp 7012 89
all 7013
imp 7014 89
imp 7015 89
all 7016
imp 7017 89
imp 7018 89
all 7019
imp 7020 89
imp 7021 89
all 7022
imp 7023 89
imp 584 7024
imp 1174 7025
all 7026
all 7027
imp 7028 2208
imp 6980 7029
all 7030
all 7031
all 7032
all 7033
all 7034
all 7035
all 7036
= 1093 1685
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 1683 7042
imp 7043 89
= 3939 1716
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 1714 7049
imp 7050 89
imp 7051 1264
imp 7052 89
imp 7053 89
all 7054
imp 7055 89
imp 7056 89
all 7057
imp 7058 89
imp 7059 1291
imp 7060 89
imp 7061 89
imp 525 7062
imp 7063 89
imp 7064 89
all 7065
imp 7066 89
imp 7067 89
all 7068
imp 7069 89
imp 964 7070
all 7071
imp 7072 89
imp 960 7073
imp 7074 89
imp 7075 89
imp 945 7076
imp 7077 89
imp 7078 89
all 7079
imp 7080 89
imp 7081 89
all 7082
imp 7083 89
imp 7084 1807
imp 7085 89
imp 7086 89
imp 933 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
imp 7092 89
all 7093
imp 7094 89
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 894 7099
imp 7100 89
imp 1707 7101
imp 7044 7102
imp 1677 7103
all 7104
all 7105
all 7106
= 2742 1862
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
imp 1860 7112
imp 7113 89
imp 7114 1630
imp 7115 89
imp 7116 89
imp 1613 7117
imp 7118 89
imp 7119 89
imp 1513 7120
imp 7121 89
imp 7122 89
imp 1494 7123
imp 7124 89
imp 7125 89
imp 1854 7126
imp 7127 89
imp 7128 89
all 7129
imp 7130 89
imp 7131 89
all 7132
imp 7133 89
imp 7134 89
all 7135
imp 7136 89
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
all 7141
imp 7142 89
imp 584 7143
imp 1174 7144
all 7145
all 7146
imp 7147 2208
imp 7107 7148
all 7149
all 7150
all 7151
all 7152
all 7153
all 7154
all 7155
all 7156
mp 2220 2222 2222
spec 2219 575 7158
spec 7157 568 7159
spec 7037 420 7160
spec 6894 127 7161
spec 6661 779 7162
spec 6472 112 7163
spec 6255 17 7164
spec 5991 5 7165
spec 5775 1 7166
spec 5668 746 7167
mp 5410 7168 2222
mp 5431 7169 2222
mp 3767 7170 2222
mp 5455 7171 2222
mp 5524 5541 7172
intro 7173
mp 5527 5540 7174
intro 7175
mp 5530 5539 7176
intro 7177
mp 5533 5538 7178
intro 7179
mp 5536 5537 7180
intro 7181
mp 5308 5309 7182
intro 7183
mp 5034 5035 7184
intro 7185
mp 4861 4862 7186
intro 7187
mp 4647 4648 7188
intro 7189
mp 4588 4589 7190
intro 7191
mp 4408 4409 7192
intro 7193
mp 4276 4277 7194
intro 7195
mp 4157 4158 7196
intro 7197
mp 4087 2222 7198
intro 7199
gen 7200
mp 3769 2222 7201
intro 7202
dne 7203
mp 3930 2222 7204
intro 7205
gen 7206
mp 3772 3773 7207
intro 7208
dne 7209
mp 3718 2222 7210
intro 7211
gen 7212
mp 3286 2222 7213
intro 7214
dne 7215
mp 3561 2222 7216
intro 7217
gen 7218
mp 3289 3394 7219
intro 7220
dne 7221
mp 3212 2222 7222
intro 7223
gen 7224
mp 2555 2222 7225
intro 7226
dne 7227
mp 3045 2222 7228
intro 7229
gen 7230
mp 2558 2222 7231
intro 7232
dne 7233
mp 2890 2222 7234
intro 7235
gen 7236
mp 2561 2222 7237
intro 7238
dne 7239
mp 2733 2222 7240
intro 7241
gen 7242
mp 2564 2566 7243
intro 7244
dne 7245
mp 2549 2222 7246
intro 7247
gen 7248
mp 872 2223 7249
intro 7250
dne 7251
gen 7252
intro 7253
intro 7254
intro 7255
intro 7256
intro 2222
mp 2221 7257 7258
intro 7259
mp 1673 7260 7258
intro 7261
mp 1421 7262 7258
intro 7263
= 721 842
imp 7265 89
all 7266
imp 7267 89
+ 847 112
= 17 7269
imp 7270 89
all 7271
imp 7272 89
imp 7273 89
imp 7268 7274
imp 7275 89
imp 7276 89
imp 836 7277
imp 7278 89
imp 7279 89
imp 232 7280
imp 7281 89
imp 7282 89
all 7283
imp 7284 89
imp 7285 89
all 7286
imp 7287 89
imp 7288 89
all 7289
imp 7290 89
imp 873 7291
all 7292
= 721 219
imp 7294 89
all 7295
imp 7296 89
+ 224 112
= 17 7298
imp 7299 89
all 7300
imp 7301 89
imp 7302 89
imp 7297 7303
imp 7304 89
imp 7305 89
imp 274 7306
imp 7307 89
imp 7308 89
imp 232 7309
imp 7310 89
imp 7311 89
all 7312
imp 7313 89
imp 7314 89
all 7315
imp 7316 89
imp 7317 89
all 7318
imp 7319 89
ind 873
spec 7318 51 2222
mp 286 7322 2222
intro 7323
mp 7320 7321 7324
= 169 1429
imp 7326 89
all 7327
imp 7328 89
imp 7329 271
all 7330
all 7331
s 619
* 7333 5
s 7334
= 721 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 112
= 17 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
imp 7348 89
imp 7332 7349
imp 7350 89
imp 7351 89
imp 232 7352
imp 7353 89
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
all 7358
imp 7359 89
imp 7360 89
all 7361
imp 7362 89
spec 7361 58 2222
= 169 575
imp 7365 89
all 7366
imp 7367 89
imp 7368 271
all 7369
all 7370
imp 2149 89
imp 7371 7372
imp 7373 89
imp 7374 89
imp 232 7375
imp 7376 89
imp 7377 89
all 7378
imp 7379 89
imp 7380 89
all 7381
imp 7382 89
* 619 112
s 7384
+ 7385 1
= 7386 7335
imp 7387 89
all 7388
imp 7389 89
+ 7340 7384
= 17 7391
imp 7392 89
all 7393
imp 7394 89
imp 7395 89
imp 7390 7396
imp 7397 89
imp 7398 89
imp 7332 7399
imp 7400 89
imp 7401 89
imp 232 7402
imp 7403 89
imp 7404 89
all 7405
imp 7406 89
imp 7407 89
all 7408
imp 7409 89
imp 7383 7410
spec 869 5 2222
spec 7411 1 7412
mp 828 7413 2222
mp 867 7364 7414
intro 7415
mp 7363 2222 7416
intro 7417
gen 7418
mp 872 2222 7419
intro 7420
dne 7421
intro 7422
gen 7423
mp 7293 7325 7424
mp 874 7264 7425
intro 7426
* 619 127
s 7428
+ 7429 1
= 7430 7335
imp 7431 89
all 7432
imp 7433 89
+ 7340 7428
= 17 7435
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 7434 7440
imp 7441 89
imp 7442 89
imp 7332 7443
imp 7444 89
imp 7445 89
imp 232 7446
imp 7447 89
imp 7448 89
all 7449
imp 7450 89
imp 7451 89
all 7452
imp 7453 89
= 169 905
imp 7455 89
all 7456
imp 7457 89
imp 7458 271
all 7459
all 7460
* 829 420
s 7462
+ 7463 1
s 829
* 7465 5
s 7466
= 7464 7467
imp 7468 89
all 7469
imp 7470 89
* 1 7467
+ 7472 7462
= 17 7473
imp 7474 89
all 7475
imp 7476 89
imp 7477 89
imp 7471 7478
imp 7479 89
imp 7480 89
imp 7461 7481
imp 7482 89
imp 7483 89
imp 232 7484
imp 7485 89
imp 7486 89
all 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 4919 251
imp 7458 7493
all 7494
all 7495
imp 7496 89
imp 7480 7497
imp 7498 89
imp 7499 89
all 7500
imp 7501 89
imp 7502 89
all 7503
s 1429
* 7505 5
s 7506
= 721 7507
imp 7508 89
all 7509
imp 7510 89
* 1 7507
+ 7512 112
= 17 7513
imp 7514 89
all 7515
imp 7516 89
imp 7517 89
imp 7511 7518
imp 7519 89
= 169 1466
imp 7521 89
all 7522
imp 7523 89
imp 584 251
imp 7524 7525
all 7526
all 7527
imp 7528 89
imp 7520 7529
imp 7530 89
imp 7531 89
all 7532
imp 7533 89
imp 7534 89
all 7535
imp 7536 89
* 354 17
imp 4435 251
imp 739 7539
all 7540
all 7541
imp 7542 89
imp 735 7543
imp 7544 89
imp 7545 89
all 7546
imp 7547 89
imp 7548 89
all 7549
imp 7550 89
all 7551
all 7552
spec 771 5 2222
spec 7553 1 7554
spec 769 354 7555
spec 7537 7538 7556
imp 7524 271
all 7558
all 7559
* 1429 568
s 7561
+ 7562 1
= 7563 7507
imp 7564 89
all 7565
imp 7566 89
+ 7512 7561
= 17 7568
imp 7569 89
all 7570
imp 7571 89
imp 7572 89
imp 7567 7573
imp 7574 89
imp 7575 89
imp 7560 7576
imp 7577 89
imp 7578 89
imp 232 7579
imp 7580 89
imp 7581 89
all 7582
imp 7583 89
imp 7584 89
all 7585
imp 7586 89
* 905 575
s 7588
+ 7589 1
= 7590 908
imp 7591 89
all 7592
imp 7593 89
+ 913 7588
= 17 7595
imp 7596 89
all 7597
imp 7598 89
imp 7599 89
imp 7594 7600
imp 7601 89
imp 7602 89
imp 903 7603
imp 7604 89
imp 7605 89
imp 232 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
= 112 225
imp 7615 89
all 7616
imp 7617 89
imp 7618 89
imp 223 7619
imp 7620 89
= 420 244
imp 7622 89
all 7623
imp 7624 89
imp 7625 89
imp 242 7626
imp 7627 89
= 420 263
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 261 7633
imp 7634 89
imp 7628 7635
imp 7524 7636
all 7637
all 7638
= 112 7568
imp 7640 89
all 7641
imp 7642 89
imp 7643 89
imp 7567 7644
imp 7645 89
imp 7646 89
imp 7639 7647
imp 7648 89
imp 7649 89
imp 7621 7650
imp 7651 89
imp 7652 89
all 7653
imp 7654 89
spec 7612 5 2222
spec 7653 1 2222
* 51 112
s 7658
= 217 7659
imp 7660 89
all 7661
imp 7662 89
* 1 7659
+ 7664 51
= 127 7665
imp 7666 89
all 7667
imp 7668 89
imp 7669 89
imp 7663 7670
imp 7671 89
= 287 829
imp 7673 89
all 7674
imp 7675 89
= 287 1429
imp 7677 89
all 7678
imp 7679 89
* 51 127
s 7681
= 7 7682
imp 7683 89
all 7684
imp 7685 89
* 1 7682
+ 7687 5
= 420 7688
imp 7689 89
all 7690
imp 7691 89
imp 7692 89
imp 7686 7693
imp 7694 89
* 51 17
s 7696
= 7 7697
imp 7698 89
all 7699
imp 7700 89
* 1 7697
+ 7702 5
= 112 7703
imp 7704 89
all 7705
imp 7706 89
imp 7707 89
imp 7701 7708
imp 7709 89
imp 7695 7710
imp 7680 7711
spec 7495 0 2222
spec 7712 51 7713
spec 291 420 2222
mp 7676 7714 7715
mp 7672 7716 2222
mp 232 2222 7717
= 5 575
imp 7719 89
* 255 420
s 7721
= 254 7722
imp 7723 89
all 7724
imp 7725 89
* 1 7722
+ 7727 252
= 568 7728
imp 7729 89
all 7730
imp 7731 89
imp 7732 89
imp 7726 7733
imp 7734 89
+ 255 1
= 7736 905
imp 7737 89
all 7738
imp 7739 89
+ 1275 1
= 7741 1466
imp 7742 89
all 7743
imp 7744 89
* 1275 568
s 7746
= 7 7747
imp 7748 89
all 7749
imp 7750 89
* 1 7747
+ 7752 5
= 575 7753
imp 7754 89
all 7755
imp 7756 89
imp 7757 89
imp 7751 7758
imp 7759 89
= 7 1277
imp 7761 89
all 7762
imp 7763 89
+ 1282 5
= 420 7765
imp 7766 89
all 7767
imp 7768 89
imp 7769 89
imp 7764 7770
imp 7771 89
imp 7760 7772
imp 7745 7773
imp 755 4919
imp 900 7775
all 7776
spec 7777 6 2222
spec 7774 58 7778
= 721 5
imp 7780 89
all 7781
imp 7782 89
= 7741 6
imp 7784 89
all 7785
imp 7786 89
imp 7783 7787
spec 175 6 2222
spec 7788 575 7789
mp 1174 7790 2222
mp 7740 7779 7791
= 7 880
imp 7793 89
all 7794
imp 7795 89
+ 885 5
= 575 7797
imp 7798 89
all 7799
imp 7800 89
imp 7801 89
imp 7796 7802
imp 7803 89
* 354 5
s 7805
+ 7806 1
= 7807 7747
imp 7808 89
all 7809
imp 7810 89
+ 7752 7805
= 575 7812
imp 7813 89
all 7814
imp 7815 89
imp 7816 89
imp 7811 7817
imp 7818 89
imp 7804 7819
imp 1677 7820
* 255 575
s 7822
= 254 7823
imp 7824 89
all 7825
imp 7826 89
* 1 7823
+ 7828 252
= 746 7829
imp 7830 89
all 7831
imp 7832 89
imp 7833 89
imp 7827 7834
imp 7835 89
imp 755 7836
imp 1954 7837
all 7838
spec 7839 5 2222
spec 7821 1 7840
mp 1174 7841 2222
all 7777
imp 1462 789
all 7844
all 7845
= 721 1466
imp 7847 89
all 7848
imp 7849 89
imp 680 7804
imp 7850 7851
imp 7846 7852
= 169 1431
imp 7854 89
all 7855
imp 7856 89
imp 2246 755
imp 7857 7858
all 7859
all 7860
imp 4919 755
imp 900 7862
imp 7861 7863
all 7864
imp 4424 788
imp 567 7866
all 7867
all 7868
imp 584 788
imp 796 7870
imp 7869 7871
all 7872
all 7873
imp 4292 6110
imp 567 7875
all 7876
all 7877
= 746 699
imp 7879 89
all 7880
imp 7881 89
imp 7882 89
imp 697 7883
imp 7884 89
imp 7885 2246
imp 796 7886
imp 7878 7887
all 7888
all 7889
all 7890
* 168 1091
s 7892
= 7 7893
imp 7894 89
all 7895
imp 7896 89
* 1 7893
+ 7898 5
= 1020 7899
imp 7900 89
all 7901
imp 7902 89
imp 7903 89
imp 7897 7904
imp 7905 89
imp 7906 584
imp 567 7907
all 7908
all 7909
imp 803 4424
imp 796 7911
imp 7910 7912
all 7913
all 7914
all 7915
all 7916
= 1329 781
imp 7918 89
all 7919
imp 7920 89
imp 7921 89
imp 778 7922
imp 7923 89
imp 7924 584
imp 567 7925
all 7926
all 7927
= 1091 577
imp 7929 89
all 7930
imp 7931 89
imp 7932 89
imp 574 7933
imp 7934 89
imp 803 7935
imp 796 7936
imp 7928 7937
all 7938
all 7939
all 7940
all 7941
all 7942
spec 812 420 2222
spec 7943 127 7944
spec 7917 112 7945
spec 7891 17 7946
spec 7874 1429 7947
spec 7865 5 7948
spec 7853 1 7949
mp 7843 7950 2222
mp 7458 7951 2222
mp 251 7952 2222
mp 4919 7842 7953
mp 7735 7792 7954
intro 7955
= 25 746
imp 7957 89
all 7958
imp 7959 89
= 17 1
imp 7961 89
imp 7962 7783
imp 121 7963
spec 210 5 2222
spec 7964 575 7965
= 721 6
imp 7967 89
all 7968
imp 7969 89
imp 7970 121
spec 323 5 2222
spec 7971 575 7972
mp 7458 7973 2222
mp 7960 7966 7974
mp 7720 7975 2222
mp 1174 7956 7976
mp 270 2222 7977
intro 7978
* 6 17
s 7980
+ 7981 1
s 6
* 7983 127
s 7984
= 7982 7985
imp 7986 89
all 7987
imp 7988 89
* 1 7985
+ 7990 7980
= 420 7991
imp 7992 89
all 7993
imp 7994 89
imp 7995 89
imp 7989 7996
imp 7997 89
= 1 17
refl 5
law 8000
subst 7999 5 575 2222 8001
* 1466 5
s 8003
+ 8004 1
* 1467 127
s 8006
= 8005 8007
imp 8008 89
all 8009
imp 8010 89
* 1 8007
+ 8012 8003
= 420 8013
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
imp 8011 8018
imp 8019 89
* 905 112
s 8021
= 7 8022
imp 8023 89
all 8024
imp 8025 89
* 1 8022
+ 8027 5
= 127 8028
imp 8029 89
all 8030
imp 8031 89
imp 8032 89
imp 8026 8033
imp 8034 89
= 1430 8022
imp 8036 89
all 8037
imp 8038 89
+ 8027 575
= 127 8040
imp 8041 89
all 8042
imp 8043 89
imp 8044 89
imp 8039 8045
imp 8046 89
+ 905 1
* 1466 127
s 8049
= 8048 8050
imp 8051 89
all 8052
imp 8053 89
* 1 8050
+ 8055 746
= 420 8056
imp 8057 89
all 8058
imp 8059 89
imp 8060 89
imp 8054 8061
imp 8062 89
= 7 8050
imp 8064 89
all 8065
imp 8066 89
+ 8055 5
= 420 8068
imp 8069 89
all 8070
imp 8071 89
imp 8072 89
imp 8067 8073
imp 8074 89
= 575 1
imp 8075 8076
imp 8063 8077
* 896 420
s 8079
= 169 8080
imp 8081 89
all 8082
imp 8083 89
* 1 8080
+ 8085 17
= 568 8086
imp 8087 89
all 8088
imp 8089 89
imp 8090 89
imp 8084 8091
imp 8092 89
= 7 8080
imp 8094 89
all 8095
imp 8096 89
+ 8085 5
= 568 8098
imp 8099 89
all 8100
imp 8101 89
imp 8102 89
imp 8097 8103
imp 8104 89
imp 8105 104
imp 8093 8106
all 8107
imp 7804 104
imp 893 8109
all 8110
all 8111
= 746 518
imp 8113 89
all 8114
imp 8115 89
imp 8116 89
imp 516 8117
imp 8118 89
= 746 673
imp 8120 89
all 8121
imp 8122 89
imp 8123 89
imp 672 8124
imp 8125 89
imp 8126 104
imp 8119 8127
all 8128
all 8129
all 8130
spec 686 112 2222
spec 8131 17 8132
spec 8112 575 8133
spec 8108 568 8134
spec 8078 1 8135
* 905 420
s 8137
= 1430 8138
imp 8139 89
all 8140
imp 8141 89
* 1 8138
+ 8143 575
= 568 8144
imp 8145 89
all 8146
imp 8147 89
imp 8148 89
imp 8142 8149
imp 8150 89
= 8048 905
imp 8152 89
all 8153
imp 8154 89
+ 1466 1
= 8156 1466
imp 8157 89
all 8158
imp 8159 89
* 1466 568
s 8161
= 7 8162
imp 8163 89
all 8164
imp 8165 89
* 1 8162
+ 8167 5
= 575 8168
imp 8169 89
all 8170
imp 8171 89
imp 8172 89
imp 8166 8173
imp 8174 89
imp 8175 8075
imp 8160 8176
spec 7777 575 2222
spec 8177 568 8178
spec 92 1429 2222
mp 8155 8179 8180
mp 8151 8181 2222
mp 8047 8136 8182
= 169 481
imp 8184 89
all 8185
imp 8186 89
* 1 481
+ 8188 17
= 420 8189
imp 8190 89
all 8191
imp 8192 89
imp 8193 89
imp 8187 8194
imp 8195 89
subst 8196 5 575 2222 2222
mp 8035 8183 8197
subst 8020 568 1 8198 2222
subst 7998 575 5 8002 8199
mp 270 2222 8200
intro 8201
mp 7720 7979 8202
intro 8203
dne 8204
intro 8205
intro 8206
gen 8207
gen 8208
mp 7461 2222 8209
mp 7480 8210 2222
intro 8211
mp 7483 7718 8212
intro 8213
mp 7486 7657 8214
intro 8215
mp 7655 7656 8216
intro 8217
intro 8218
mp 7496 2222 2222
intro 8220
intro 8221
mp 7498 2222 8222
intro 8223
dne 8224
mp 7496 8219 8225
intro 8226
mp 7480 2222 2222
intro 8228
intro 8229
mp 7498 2222 8230
intro 8231
dne 8232
mp 7480 8227 8233
intro 8234
mp 7499 8235 2222
mp 7614 2222 8236
intro 8237
gen 8238
mp 7501 2222 8239
intro 8240
dne 8241
mp 7587 2222 8242
intro 8243
gen 8244
mp 7504 7557 8245
intro 8246
dne 8247
intro 8248
mp 735 2222 2222
intro 8250
intro 8251
mp 818 2222 8252
intro 8253
dne 8254
mp 735 8249 8255
intro 8256
mp 816 2222 2222
intro 8258
intro 8259
mp 818 2222 8260
intro 8261
dne 8262
mp 816 8257 8263
intro 8264
mp 819 2222 2222
intro 8266
intro 8267
mp 821 2222 8268
intro 8269
dne 8270
mp 819 8265 8271
intro 8272
mp 232 2222 2222
intro 8274
intro 8275
mp 821 2222 8276
intro 8277
dne 8278
mp 232 8273 8279
intro 8280
mp 822 8281 2222
mp 7492 2222 8282
intro 8283
gen 8284
mp 824 2222 8285
intro 8286
dne 8287
mp 7454 2222 8288
intro 8289
gen 8290
mp 827 2222 8291
intro 8292
dne 8293
intro 8294
gen 8295
gen 8296
mp 870 7427 8297
intro 8298
* 354 575
s 8300
= 7 8301
imp 8302 89
all 8303
imp 8304 89
* 1 8301
+ 8306 5
= 746 8307
imp 8308 89
all 8309
imp 8310 89
imp 8311 89
imp 8305 8312
imp 8313 89
imp 8314 89
all 8315
imp 788 89
all 8317
imp 8318 89
= 895 244
imp 8320 89
all 8321
imp 8322 89
imp 8323 89
imp 242 8324
imp 8325 89
imp 8326 89
all 8327
imp 8328 89
all 8329
spec 391 568 2222
spec 8330 420 8331
spec 8319 5 8332
= 169 8301
imp 8334 89
all 8335
imp 8336 89
+ 8306 17
= 746 8338
imp 8339 89
all 8340
imp 8341 89
imp 8342 89
imp 8337 8343
imp 8344 89
* 617 746
s 8346
= 7 8347
imp 8348 89
all 8349
imp 8350 89
* 1 8347
+ 8352 5
= 779 8353
imp 8354 89
all 8355
imp 8356 89
imp 8357 89
imp 8351 8358
imp 8359 89
= 169 440
imp 8361 89
all 8362
imp 8363 89
* 1 440
+ 8365 17
= 568 8366
imp 8367 89
all 8368
imp 8369 89
imp 8370 89
imp 8364 8371
imp 8372 89
= 7 440
imp 8374 89
all 8375
imp 8376 89
+ 8365 5
= 568 8378
imp 8379 89
all 8380
imp 8381 89
imp 8382 89
imp 8377 8383
imp 8384 89
* 617 568
s 8386
= 169 8387
imp 8388 89
all 8389
imp 8390 89
* 1 8387
+ 8392 17
= 575 8393
imp 8394 89
all 8395
imp 8396 89
imp 8397 89
imp 8391 8398
imp 8399 89
= 7 8387
imp 8401 89
all 8402
imp 8403 89
+ 8392 5
= 575 8405
imp 8406 89
all 8407
imp 8408 89
imp 8409 89
imp 8404 8410
imp 8411 89
imp 8412 104
imp 8400 8413
* 619 575
s 8415
= 169 8416
imp 8417 89
all 8418
imp 8419 89
* 1 8416
+ 8421 17
= 746 8422
imp 8423 89
all 8424
imp 8425 89
imp 8426 89
imp 8420 8427
imp 8428 89
= 7 8416
imp 8430 89
all 8431
imp 8432 89
+ 8421 5
= 746 8434
imp 8435 89
all 8436
imp 8437 89
imp 8438 89
imp 8433 8439
imp 8440 89
imp 8441 104
imp 8429 8442
all 8443
= 169 5327
imp 8445 89
all 8446
imp 8447 89
+ 5332 17
= 779 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8448 8454
imp 8455 89
imp 5340 104
imp 8456 8457
all 8458
all 8459
= 895 518
imp 8461 89
all 8462
imp 8463 89
imp 8464 89
imp 516 8465
imp 8466 89
imp 5057 104
imp 8467 8468
all 8469
all 8470
all 8471
spec 686 420 2222
spec 8472 127 8473
spec 8460 17 8474
spec 8444 1 8475
spec 8414 5 8476
= 721 127
imp 8478 89
all 8479
imp 8480 89
= 618 420
imp 8482 89
all 8483
imp 8484 89
imp 8360 8412
imp 8485 8486
imp 739 7858
all 8488
spec 8489 17 2222
spec 8487 1 8490
mp 8481 8491 2222
mp 8314 8492 2222
mp 8385 8477 8493
mp 8373 8494 2222
subst 8360 1 5 8495 2222
mp 8345 2222 8496
intro 8497
gen 8498
mp 8316 8333 8499
intro 8500
dne 8501
intro 8502
intro 8503
intro 8504
gen 8505
gen 8506
gen 8507
gen 8508
gen 8509
gen 8510
gen 8511
mp 813 8299 8512
intro 8513
imp 419 339
imp 300 8515
all 8516
+ 420 17
+ 8518 1
= 8519 5
imp 8520 89
all 8521
imp 8522 89
imp 8523 89
imp 8517 8524
imp 8525 89
imp 8526 89
imp 300 8527
imp 8528 89
imp 8529 89
all 8530
+ 568 112
+ 8532 1
= 8533 5
imp 8534 89
all 8535
imp 8536 89
imp 8537 89
imp 342 8538
imp 8539 89
imp 8540 89
imp 300 8541
imp 8542 89
imp 8543 89
all 8544
imp 8545 89
spec 352 113 2222
spec 8546 5 8547
imp 788 251
imp 7368 8549
all 8550
all 8551
imp 8552 89
imp 1988 8553
imp 8554 89
imp 8555 89
all 8556
imp 8557 89
imp 8558 89
all 8559
imp 8560 89
imp 755 706
imp 739 8562
all 8563
all 8564
imp 8565 89
all 8566
= 1999 5
imp 8568 89
all 8569
imp 8570 89
= 8 420
imp 8572 89
all 8573
imp 8574 89
imp 8575 339
imp 300 8576
all 8577
+ 568 1
= 8579 5
imp 8580 89
all 8581
imp 8582 89
imp 788 706
imp 7368 8584
all 8585
all 8586
imp 8587 89
all 8588
imp 8589 89
imp 8583 8590
imp 8578 8591
imp 300 8592
= 1519 5
imp 8594 89
all 8595
imp 8596 89
imp 2246 706
imp 567 8598
all 8599
all 8600
imp 8601 89
all 8602
imp 8603 89
imp 8597 8604
imp 342 8605
imp 300 8606
all 8607
+ 746 1
= 8609 5
imp 8610 89
all 8611
imp 8612 89
= 1029 577
imp 8614 89
all 8615
imp 8616 89
imp 8617 89
imp 574 8618
imp 8619 89
imp 8620 706
imp 567 8621
all 8622
all 8623
imp 8624 89
all 8625
imp 8626 89
imp 8613 8627
imp 342 8628
imp 300 8629
all 8630
all 8631
spec 719 127 2222
spec 8632 112 8633
spec 8608 17 8634
spec 8593 1 8635
mp 300 8636 2222
mp 8517 8637 2222
= 1999 8518
imp 8639 89
all 8640
imp 8641 89
= 8579 8532
imp 8643 89
all 8644
imp 8645 89
imp 8537 8583
imp 8646 8647
= 1519 17
imp 8649 89
all 8650
imp 8651 89
imp 108 8597
imp 8652 8653
all 8654
spec 125 127 2222
spec 8655 1378 8656
spec 8648 1 8657
= 1378 1378
spec 8640 5 2222
refl 1378
law 8661
mp 8659 8660 8662
intro 8663
mp 8642 8658 8664
mp 8523 8665 2222
mp 8571 8638 8666
= 904 1179
imp 8668 89
all 8669
imp 8670 89
+ 1184 420
= 17 8672
imp 8673 89
all 8674
imp 8675 89
imp 8676 89
imp 8671 8677
imp 8678 89
imp 2246 251
imp 1174 8680
all 8681
all 8682
imp 8683 89
imp 8679 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
= 618 7385
imp 8693 89
all 8694
imp 8695 89
* 1 7385
+ 8697 127
= 5 8698
imp 8699 89
all 8700
imp 8701 89
imp 8702 89
imp 8696 8703
imp 8704 89
= 127 4912
imp 8706 89
all 8707
imp 8708 89
imp 8709 89
imp 4910 8710
imp 8711 89
= 112 4912
imp 8713 89
all 8714
imp 8715 89
imp 8716 89
imp 4910 8717
imp 8718 89
imp 8712 8719
imp 7368 8720
all 8721
all 8722
imp 8723 89
imp 8705 8724
imp 8725 89
imp 8726 89
all 8727
imp 8575 472
imp 300 8729
all 8730
= 8 568
imp 8732 89
all 8733
imp 8734 89
imp 8735 553
imp 300 8736
all 8737
* 829 127
s 8739
= 169 8740
imp 8741 89
all 8742
imp 8743 89
* 1 8740
+ 8745 17
= 5 8746
imp 8747 89
all 8748
imp 8749 89
imp 8750 89
imp 8744 8751
imp 8752 89
= 420 577
imp 8754 89
all 8755
imp 8756 89
imp 8757 89
imp 574 8758
imp 8759 89
imp 8760 591
imp 1174 8761
all 8762
all 8763
imp 8764 89
imp 8753 8765
imp 8766 89
imp 8767 89
all 8768
imp 8769 89
imp 335 8770
imp 8738 8771
imp 549 8772
imp 335 424
imp 300 8774
all 8775
= 5 8366
imp 8777 89
all 8778
imp 8779 89
imp 8780 89
imp 8364 8781
imp 8782 89
= 568 748
imp 8784 89
all 8785
imp 8786 89
imp 8787 89
imp 745 8788
imp 8789 89
= 112 748
imp 8791 89
all 8792
imp 8793 89
imp 8794 89
imp 745 8795
imp 8796 89
imp 8790 8797
imp 567 8798
all 8799
all 8800
imp 8801 89
imp 8783 8802
imp 8803 89
imp 8804 89
all 8805
imp 8806 89
imp 419 8807
imp 8776 8808
imp 415 8809
all 8810
spec 607 1 2222
spec 606 5 8812
spec 8811 112 8813
spec 8773 17 8814
mp 296 8815 2222
mp 8731 8816 2222
= 8533 17
imp 8818 89
all 8819
imp 8820 89
= 113 8532
imp 8822 89
all 8823
imp 8824 89
+ 575 127
= 128 8826
imp 8827 89
all 8828
imp 8829 89
+ 8826 1
= 8831 5
imp 8832 89
all 8833
imp 8834 89
imp 8835 691
imp 8830 8836
= 1999 17
imp 8838 89
all 8839
imp 8840 89
imp 108 8571
imp 8841 8842
all 8843
spec 125 17 2222
spec 8844 8518 8845
spec 8837 5 8846
+ 17 420
= 8848 8518
spec 8823 420 2222
+ 1 112
= 113 8851
spec 15 17 2222
spec 8852 420 8853
mp 8849 8850 8854
intro 8855
mp 8825 8847 8856
mp 8821 8857 2222
mp 117 8817 8858
* 1429 5
s 8860
= 990 8861
imp 8862 89
all 8863
imp 8864 89
* 1 8861
+ 8866 568
= 17 8867
imp 8868 89
all 8869
imp 8870 89
imp 8871 89
imp 8865 8872
imp 8873 89
= 169 779
imp 8875 89
all 8876
imp 8877 89
imp 4424 251
imp 8878 8879
all 8880
all 8881
imp 8882 89
imp 8874 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
spec 8889 1 2222
imp 788 8719
imp 7368 8893
all 8894
all 8895
imp 8896 89
imp 8705 8897
imp 8898 89
spec 8687 17 2222
mp 8705 2222 2222
= 420 7797
imp 8902 89
all 8903
imp 8904 89
imp 8905 89
imp 7796 8906
imp 8907 89
= 127 7797
imp 8909 89
all 8910
imp 8911 89
imp 8912 89
imp 7796 8913
imp 8914 89
imp 8908 8915
imp 878 8916
= 420 748
imp 8918 89
all 8919
imp 8920 89
imp 8921 89
imp 745 8922
imp 8923 89
imp 8790 8924
imp 8878 8925
all 8926
spec 8927 5 2222
spec 8917 1 8928
mp 7368 8929 2222
imp 5556 8908
imp 878 8931
imp 4424 8790
imp 8878 8933
all 8934
spec 8935 5 2222
spec 8932 1 8936
mp 7368 8937 2222
mp 788 8938 2222
mp 8712 8930 8939
intro 8940
intro 8941
gen 8942
gen 8943
mp 8896 8901 8944
intro 8945
mp 8899 8900 8946
intro 8947
mp 8689 8892 8948
intro 8949
intro 8950
mp 8723 2222 2222
intro 8952
intro 8953
mp 8725 2222 8954
intro 8955
dne 8956
mp 8723 8951 8957
intro 8958
intro 8901
intro 8960
mp 8725 2222 8961
intro 8962
dne 8963
mp 8705 8959 8964
intro 8965
mp 8726 8966 2222
mp 8891 2222 8967
intro 8968
gen 8969
mp 8728 8859 8970
intro 8971
dne 8972
mp 8692 2222 8973
intro 8974
gen 8975
mp 8567 8667 8976
intro 8977
dne 8978
intro 8979
mp 8523 2222 2222
intro 8981
intro 8982
mp 8525 2222 8983
intro 8984
dne 8985
mp 8523 8980 8986
intro 8987
mp 8517 2222 2222
intro 8989
intro 8990
mp 8525 2222 8991
intro 8992
dne 8993
mp 8517 8988 8994
intro 8995
mp 8526 2222 2222
intro 8997
intro 8998
mp 8528 2222 8999
intro 9000
dne 9001
mp 8526 8996 9002
intro 9003
mp 300 2222 2222
intro 9005
intro 9006
mp 8528 2222 9007
intro 9008
dne 9009
mp 300 9004 9010
intro 9011
mp 8529 9012 2222
mp 8561 2222 9013
intro 9014
gen 9015
mp 8531 8548 9016
intro 9017
dne 9018
gen 9019
gen 9020
gen 9021
gen 9022
mp 772 8514 9023
intro 9024
= 169 127
imp 9026 89
all 9027
imp 9028 89
imp 755 8719
imp 9029 9030
all 9031
all 9032
imp 9033 89
all 9034
imp 9035 89
imp 335 9036
all 9037
= 25 17
imp 9039 89
all 9040
imp 9041 89
spec 9037 5 2222
spec 92 5 2222
mp 9042 9043 9044
intro 9045
= 169 617
imp 9047 89
all 9048
imp 9049 89
imp 9050 9030
all 9051
all 9052
imp 9053 89
all 9054
imp 9055 89
imp 479 9056
imp 9037 9057
all 9058
= 2 17
imp 9060 89
all 9061
imp 9062 89
imp 236 707
all 9064
all 9065
imp 9066 89
all 9067
imp 9068 89
imp 9063 9069
ind 9037
= 0 244
imp 9072 89
all 9073
imp 9074 89
imp 9075 89
imp 242 9076
imp 9077 89
imp 4919 9078
imp 236 9079
all 9080
all 9081
spec 9067 0 2222
= 169 17
imp 9084 89
all 9085
imp 9086 89
spec 181 5 2222
= 721 0
imp 9089 89
all 9090
imp 9091 89
imp 97 7783
imp 9092 9093
= 618 17
imp 9095 89
all 9096
imp 9097 89
= 618 5
imp 9099 89
all 9100
imp 9101 89
imp 108 9102
imp 9098 9103
all 9104
spec 125 6 2222
spec 9105 0 9106
spec 9094 5 9107
mp 236 9108 2222
spec 97 5 2222
mp 9063 9109 9110
mp 9087 9088 9111
intro 9112
dne 9113
intro 9114
intro 9115
gen 9116
gen 9117
mp 9082 9083 9118
intro 9119
intro 9120
mp 9070 9071 9121
mp 335 2222 2222
= 169 619
imp 9124 89
all 9125
imp 9126 89
imp 788 591
imp 9127 9128
all 9129
all 9130
imp 9131 89
all 9132
imp 9133 89
imp 7804 89
all 9135
imp 755 89
all 9137
imp 9138 89
= 779 244
imp 9140 89
all 9141
imp 9142 89
imp 9143 89
imp 242 9144
imp 9145 89
imp 9146 89
all 9147
imp 9148 89
all 9149
spec 391 420 2222
spec 9150 127 9151
spec 9139 5 9152
imp 2246 8797
imp 833 9154
all 9155
all 9156
imp 9157 89
all 9158
imp 9159 89
* 617 420
s 9161
= 169 9162
imp 9163 89
all 9164
imp 9165 89
* 1 9162
+ 9167 17
= 5 9168
imp 9169 89
all 9170
imp 9171 89
imp 9172 89
imp 9166 9173
imp 9174 89
imp 8924 8797
imp 739 9176
all 9177
all 9178
imp 9179 89
imp 9175 9180
imp 9181 89
imp 9182 89
all 9183
= 287 420
imp 9185 89
all 9186
imp 9187 89
= 59 568
imp 9189 89
all 9190
imp 9191 89
imp 8575 9192
imp 300 9193
all 9194
* 619 568
s 9196
= 169 9197
imp 9198 89
all 9199
imp 9200 89
* 1 9197
+ 9202 17
= 5 9203
imp 9204 89
all 9205
imp 9206 89
imp 9207 89
imp 9201 9208
imp 9209 89
= 568 781
imp 9211 89
all 9212
imp 9213 89
imp 9214 89
imp 778 9215
imp 9216 89
= 112 781
imp 9218 89
all 9219
imp 9220 89
imp 9221 89
imp 778 9222
imp 9223 89
imp 9217 9224
imp 7368 9225
all 9226
all 9227
imp 9228 89
imp 9210 9229
imp 9230 89
imp 9231 89
all 9232
imp 9233 89
imp 8575 9234
imp 9195 9235
imp 9188 9236
= 287 568
imp 9238 89
all 9239
imp 9240 89
= 59 575
imp 9242 89
all 9243
imp 9244 89
imp 335 9245
imp 300 9246
all 9247
= 5 8338
imp 9249 89
all 9250
imp 9251 89
imp 9252 89
imp 8337 9253
imp 9254 89
= 575 2239
imp 9256 89
all 9257
imp 9258 89
imp 9259 89
imp 2237 9260
imp 9261 89
= 112 2239
imp 9263 89
all 9264
imp 9265 89
imp 9266 89
imp 2237 9267
imp 9268 89
imp 9262 9269
imp 567 9270
all 9271
all 9272
imp 9273 89
imp 9255 9274
imp 9275 89
imp 9276 89
all 9277
imp 9278 89
imp 8735 9279
imp 9248 9280
imp 9241 9281
all 9282
= 746 577
imp 9284 89
all 9285
imp 9286 89
imp 9287 89
imp 574 9288
imp 9289 89
imp 9290 591
imp 567 9291
all 9292
all 9293
imp 9294 89
imp 563 9295
imp 9296 89
imp 9297 89
all 9298
imp 9299 89
imp 335 9300
imp 556 9301
imp 549 9302
all 9303
all 9304
spec 607 5 2222
spec 9305 112 9306
spec 9283 17 9307
spec 9237 1 9308
mp 415 9309 2222
= 8 575
imp 9311 89
all 9312
imp 9313 89
imp 9314 9192
imp 300 9315
spec 9316 1 2222
mp 300 9317 2222
= 128 568
imp 9319 89
all 9320
imp 9321 89
= 25 420
imp 9323 89
all 9324
imp 9325 89
imp 8571 108
imp 9326 9327
spec 125 1 2222
spec 124 112 9329
spec 9328 420 9330
mp 419 9331 2222
mp 9322 9332 2222
mp 8735 9318 9333
intro 9334
intro 9335
gen 9336
mp 427 9310 9337
= 1519 127
imp 9339 89
all 9340
imp 9341 89
imp 8613 108
imp 7960 9343
spec 124 568 9329
spec 9344 112 9345
* 617 575
s 9347
= 7 9348
imp 9349 89
all 9350
imp 9351 89
* 1 9348
+ 9353 5
= 746 9354
imp 9355 89
all 9356
imp 9357 89
imp 9358 89
imp 9352 9359
imp 9360 89
= 8 746
imp 9362 89
all 9363
imp 9364 89
imp 9361 9365
= 8 779
imp 9367 89
all 9368
imp 9369 89
imp 788 9370
all 9371
= 8 895
imp 9373 89
all 9374
imp 9375 89
imp 8326 9376
all 9377
all 9378
spec 612 568 2222
spec 9379 420 9380
spec 9372 17 9381
spec 9366 1 9382
mp 7804 9383 2222
mp 9314 9346 9384
mp 9342 9385 2222
mp 419 9338 9386
imp 4424 9224
imp 7329 9388
all 9389
all 9390
imp 9391 89
all 9392
imp 9393 89
spec 9392 1 2222
= 5 420
imp 9396 89
= 721 575
imp 9398 89
all 9399
imp 9400 89
= 568 5333
imp 9402 89
all 9403
imp 9404 89
imp 9405 89
imp 5331 9406
imp 9407 89
= 127 5333
imp 9409 89
all 9410
imp 9411 89
imp 9412 89
imp 5331 9413
imp 9414 89
imp 9408 9415
imp 9401 9416
= 420 2239
imp 9418 89
all 9419
imp 9420 89
imp 9421 89
imp 2237 9422
imp 9423 89
imp 9262 9424
imp 1174 9425
all 9426
spec 9427 5 2222
spec 9417 1 9428
mp 739 9429 2222
imp 1707 9408
imp 9401 9431
imp 4292 9262
imp 1174 9433
all 9434
spec 9435 5 2222
spec 9432 1 9436
mp 739 9437 2222
mp 2246 9438 2222
mp 8924 9430 9439
intro 9440
= 25 568
imp 9442 89
all 9443
imp 9444 89
spec 7964 420 7965
spec 7971 420 7972
mp 833 9447 2222
mp 9445 9446 9448
mp 9397 9449 2222
mp 739 9441 9450
mp 8797 2222 9451
intro 9452
* 6 746
s 9454
= 169 9455
imp 9456 89
all 9457
imp 9458 89
* 1 9455
+ 9460 17
= 127 9461
imp 9462 89
all 9463
imp 9464 89
imp 9465 89
imp 9459 9466
imp 9467 89
subst 7999 5 420 2222 8001
* 829 779
s 9470
= 7 9471
imp 9472 89
all 9473
imp 9474 89
* 1 9471
+ 9476 5
= 895 9477
imp 9478 89
all 9479
imp 9480 89
imp 9481 89
imp 9475 9482
imp 9483 89
= 127 2336
imp 9485 89
all 9486
imp 9487 89
imp 9488 89
imp 2334 9489
imp 9490 89
= 618 9471
imp 9492 89
all 9493
imp 9494 89
+ 9476 127
= 895 9496
imp 9497 89
all 9498
imp 9499 89
imp 9500 89
imp 9495 9501
imp 9502 89
= 904 2282
imp 9504 89
all 9505
imp 9506 89
+ 2287 420
= 1029 9508
imp 9509 89
all 9510
imp 9511 89
imp 9512 89
imp 9507 9513
imp 9514 89
= 127 1
imp 2295 9516
imp 9515 9517
* 905 1029
s 9519
= 169 9520
imp 9521 89
all 9522
imp 9523 89
* 1 9520
+ 9525 17
= 1091 9526
imp 9527 89
all 9528
imp 9529 89
imp 9530 89
imp 9524 9531
imp 9532 89
= 7 9520
imp 9534 89
all 9535
imp 9536 89
+ 9525 5
= 1091 9538
imp 9539 89
all 9540
imp 9541 89
imp 9542 89
imp 9537 9543
imp 9544 89
imp 9545 104
imp 9533 9546
all 9547
imp 6018 104
imp 1692 9549
all 9550
all 9551
= 1329 518
imp 9553 89
all 9554
imp 9555 89
imp 9556 89
imp 516 9557
imp 9558 89
= 1329 673
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 672 9564
imp 9565 89
imp 9566 104
imp 9559 9567
all 9568
all 9569
all 9570
spec 686 779 2222
spec 9571 746 9572
spec 9552 420 9573
spec 9548 112 9574
spec 9518 1 9575
mp 9503 9576 2222
mp 9484 9577 2222
subst 9491 112 1 9578 2222
intro 9579
* 6 895
s 9581
= 169 9582
imp 9583 89
all 9584
imp 9585 89
* 1 9582
+ 9587 17
= 1029 9588
imp 9589 89
all 9590
imp 9591 89
imp 9592 89
imp 9586 9593
imp 9594 89
= 1 568
refl 420
law 9597
subst 9596 420 5 9469 9598
subst 9595 5 420 9599 2222
mp 9484 9580 9600
subst 9468 420 5 9469 9601
mp 8797 2222 9602
intro 9603
mp 9397 9453 9604
intro 9605
dne 9606
intro 9607
intro 9608
gen 9609
gen 9610
mp 9157 9395 9611
intro 9612
intro 9613
mp 9179 2222 2222
intro 9615
intro 9616
mp 9181 2222 9617
intro 9618
dne 9619
mp 9179 9614 9620
intro 9621
mp 9175 2222 2222
intro 9623
intro 9624
mp 9181 2222 9625
intro 9626
dne 9627
mp 9175 9622 9628
intro 9629
mp 9182 9630 2222
mp 9394 2222 9631
intro 9632
gen 9633
mp 9184 9387 9634
intro 9635
dne 9636
mp 9160 2222 9637
intro 9638
gen 9639
mp 9136 9153 9640
intro 9641
dne 9642
mp 9134 2222 9643
intro 9644
gen 9645
mp 9035 9123 9646
intro 9647
dne 9648
intro 9649
= 25 168
imp 9651 89
all 9652
imp 9653 89
imp 186 108
imp 9654 9655
spec 124 193 9329
spec 9656 17 9657
spec 102 1 2222
mp 102 9658 9659
mp 479 9660 2222
mp 335 9650 9661
intro 9662
intro 9663
gen 9664
mp 9059 9122 9665
mp 9038 9046 9666
intro 9667
intro 9668
intro 9669
gen 9670
gen 9671
gen 9672
gen 9673
mp 720 9025 9674
intro 9675
+ 526 5
= 9677 420
imp 9678 89
all 9679
imp 9680 89
imp 9681 89
imp 672 9682
imp 9683 89
+ 526 17
= 9685 420
imp 9686 89
all 9687
imp 9688 89
imp 9689 89
imp 516 9690
imp 9691 89
= 721 9162
imp 9693 89
all 9694
imp 9695 89
* 9162 1
+ 9697 112
= 9698 568
imp 9699 89
all 9700
imp 9701 89
imp 9702 89
imp 9696 9703
imp 9704 89
= 7 9162
imp 9706 89
all 9707
imp 9708 89
+ 9697 5
= 9710 568
imp 9711 89
all 9712
imp 9713 89
imp 9714 89
imp 9709 9715
imp 9716 89
imp 9717 7961
imp 9705 9718
* 9197 1
+ 9720 17
= 9721 575
imp 9722 89
all 9723
imp 9724 89
imp 9725 89
imp 9201 9726
imp 9727 89
= 7 9197
imp 9729 89
all 9730
imp 9731 89
+ 9720 5
= 9733 575
imp 9734 89
all 9735
imp 9736 89
imp 9737 89
imp 9732 9738
imp 9739 89
imp 9740 104
imp 9728 9741
all 9742
= 643 746
imp 9744 89
all 9745
imp 9746 89
imp 9747 89
imp 642 9748
imp 9749 89
= 360 746
imp 9751 89
all 9752
imp 9753 89
imp 9754 89
imp 358 9755
imp 9756 89
imp 9757 104
imp 9750 9758
all 9759
all 9760
spec 662 127 2222
spec 9761 237 9762
spec 9743 5 9763
spec 9719 1 9764
+ 9167 5
= 568 9766
imp 9767 89
all 9768
imp 9769 89
imp 9770 89
imp 9709 9771
imp 9772 89
imp 9773 9717
* 570 1
+ 9775 5
= 9776 575
imp 9777 89
all 9778
imp 9779 89
imp 9780 89
imp 574 9781
imp 9782 89
imp 584 9783
all 9784
= 746 244
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
imp 242 9790
imp 9791 89
= 374 746
imp 9793 89
all 9794
imp 9795 89
imp 9796 89
imp 242 9797
imp 9798 89
imp 9792 9799
all 9800
all 9801
spec 667 127 2222
spec 9802 112 9803
spec 9785 17 9804
spec 9774 5 9805
mp 525 9806 2222
mp 9692 9765 9807
spec 9774 1 9805
mp 680 9809 2222
mp 9684 9808 9810
intro 9811
intro 9812
gen 9813
gen 9814
gen 9815
gen 9816
gen 9817
mp 687 9676 9818
intro 9819
mp 242 2222 2222
intro 9821
intro 9822
mp 250 2222 9823
intro 9824
dne 9825
mp 242 2222 9826
mp 248 2222 2222
intro 9828
intro 9829
mp 250 2222 9830
intro 9831
dne 9832
spec 9687 1 2222
* 484 5
+ 9835 17
= 9836 1
= 1 420
refl 127
law 9839
subst 9838 127 244 2222 9840
= 9836 42
= 526 517
spec 66 238 2222
spec 9843 1 9844
refl 374
law 9846
subst 9842 373 243 9845 9847
subst 9837 244 127 9841 9848
mp 375 9834 9849
intro 9850
mp 9689 2222 9851
intro 9852
gen 9853
mp 247 9833 9854
intro 9855
dne 9856
mp 378 9827 9857
intro 9858
intro 9859
gen 9860
gen 9861
gen 9862
gen 9863
mp 668 9820 9864
intro 9865
imp 629 89
all 9867
= 112 17
+ 624 17
= 625 9870
+ 1 127
= 9872 8851
= 127 112
imp 9873 9874
+ 1 420
= 9876 13
= 420 5
imp 9877 9878
all 9879
spec 46 112 2222
spec 9880 17 9881
spec 9875 624 9882
* 619 17
+ 9884 127
= 9885 1
= 568 1
* 619 1
+ 9888 112
+ 9884 112
= 9889 9890
= 1 5
imp 335 7961
imp 121 9893
spec 214 5 2222
spec 9894 1 9895
= 721 619
imp 9897 89
all 9898
imp 9899 89
= 618 829
imp 9901 89
all 9902
imp 9903 89
+ 1974 112
= 9905 568
+ 9888 127
= 9907 568
imp 9908 204
imp 9906 9909
imp 9904 9910
= 904 1429
imp 9912 89
all 9913
imp 9914 89
+ 1178 127
= 9916 575
* 829 1
+ 9918 420
= 9919 575
imp 9920 204
imp 9917 9921
imp 9915 9922
all 9923
= 990 905
imp 9925 89
all 9926
imp 9927 89
+ 8860 420
= 9929 746
* 1429 1
+ 9931 17
= 9932 746
imp 9933 204
imp 9930 9934
imp 9928 9935
all 9936
all 9937
= 618 1466
imp 9939 89
all 9940
imp 9941 89
+ 946 112
= 9943 779
* 905 1
+ 9945 17
= 9946 779
imp 9947 204
imp 9944 9948
imp 9942 9949
all 9950
all 9951
all 9952
= 625 895
= 628 895
imp 9955 204
imp 9954 9956
imp 623 9957
all 9958
all 9959
all 9960
all 9961
spec 637 420 2222
spec 9962 127 9963
spec 9953 17 9964
spec 9938 112 9965
spec 9924 1 9966
spec 9911 5 9967
mp 9900 9968 2222
mp 629 9969 2222
mp 626 9970 2222
mp 108 9896 9971
= 904 829
imp 9973 89
all 9974
imp 9975 89
= 9885 568
= 9889 568
imp 9978 335
imp 9977 9979
imp 9976 9980
= 990 1429
imp 9982 89
all 9983
imp 9984 89
+ 1178 420
= 9986 575
+ 9918 127
= 9988 575
imp 9989 204
imp 9987 9990
imp 9985 9991
all 9992
= 1430 905
imp 9994 89
all 9995
imp 9996 89
+ 8860 568
= 9998 746
imp 9999 9934
imp 9997 10000
all 10001
all 10002
spec 9953 112 9964
spec 10003 17 10004
spec 9993 5 10005
spec 9981 1 10006
mp 623 10007 2222
mp 626 10008 2222
mp 629 10009 2222
mp 204 9972 10010
subst 7999 5 1 10011 8001
refl 1
law 10013
subst 9892 1 5 10012 10014
refl 9870
law 10016
subst 9891 5 1 10015 10017
= 1 9905
refl 628
law 10020
subst 10019 628 420 2222 10021
subst 9887 628 9870 10018 10022
subst 9886 420 9870 10023 2222
mp 9871 9883 10024
mp 9869 2222 10025
intro 10026
gen 10027
mp 9868 2222 10028
intro 10029
dne 10030
mp 37 2222 10031
intro 10032
gen 10033
mp 646 2222 10034
intro 10035
dne 10036
intro 10037
mp 654 2222 2222
intro 10039
intro 10040
mp 656 2222 10041
intro 10042
dne 10043
mp 654 10038 10044
intro 10045
mp 358 2222 2222
intro 10047
intro 10048
mp 656 2222 10049
intro 10050
dne 10051
mp 358 10046 10052
intro 10053
mp 657 10054 2222
intro 10055
mp 647 2222 2222
intro 10057
intro 10058
mp 649 2222 10059
intro 10060
dne 10061
mp 647 10056 10062
intro 10063
mp 642 2222 2222
intro 10065
intro 10066
mp 649 2222 10067
intro 10068
dne 10069
mp 642 10064 10070
intro 10071
mp 650 10072 2222
intro 10073
intro 10074
gen 10075
gen 10076
gen 10077
gen 10078
mp 663 9866 10079
intro 10080
s 9885
+ 10082 1
= 10083 9885
imp 10084 89
all 10085
imp 10086 89
spec 181 625 2222
+ 9905 1
= 10089 9885
imp 10090 89
all 10091
imp 10092 89
= 10083 9905
imp 10094 89
all 10095
imp 10096 89
* 829 112
+ 10098 420
s 10099
+ 10100 1
* 829 17
+ 10102 127
= 10101 10103
imp 10104 89
all 10105
imp 10106 89
+ 10103 1
= 10108 5
imp 10109 89
all 10110
imp 10111 89
= 10101 5
imp 10113 89
all 10114
imp 10115 89
imp 10112 10116
imp 10107 10117
* 1429 127
+ 10119 568
s 10120
+ 10121 1
= 10122 17
imp 10123 89
all 10124
imp 10125 89
= 10122 5
imp 10127 89
all 10128
imp 10129 89
imp 108 10130
imp 10126 10131
all 10132
s 625
spec 125 10134 2222
spec 10133 628 10135
spec 10118 625 10136
+ 9884 619
+ 10138 1
= 10139 9905
imp 10140 89
all 10141
imp 10142 89
= 10083 10138
imp 10144 89
all 10145
imp 10146 89
+ 10098 829
= 10101 10148
imp 10149 89
all 10150
imp 10151 89
+ 10148 1
= 10153 5
imp 10154 89
all 10155
imp 10156 89
imp 10157 10116
imp 10152 10158
+ 624 617
spec 10133 10160 10135
spec 10159 628 10161
+ 9884 617
+ 10163 1
= 10164 10138
imp 10165 89
all 10166
imp 10167 89
= 10083 10163
imp 10169 89
all 10170
imp 10171 89
+ 10098 619
= 10101 10173
imp 10174 89
all 10175
imp 10176 89
+ 10173 1
= 10178 5
imp 10179 89
all 10180
imp 10181 89
imp 10182 10116
imp 10177 10183
+ 624 354
spec 10133 10185 10135
spec 10184 10160 10186
= 10134 10185
= 10082 1
imp 10189 10116
spec 110 10134 2222
spec 10190 10185 10191
= 1 10163
addS 624 112
law 10194
refl 10185
law 10196
subst 10193 10185 10134 10195 10197
mp 10188 10192 10198
mp 10172 10187 10199
+ 9884 1
= 10201 9884
imp 10202 89
all 10203
imp 10204 89
+ 10098 1
= 10206 10098
imp 10207 89
all 10208
imp 10209 89
= 904 5
imp 10211 89
all 10212
imp 10213 89
+ 10098 5
= 10178 10215
imp 10216 89
all 10217
imp 10218 89
imp 10214 10219
imp 10210 10220
+ 10119 1
= 10222 10119
imp 10223 89
all 10224
imp 10225 89
+ 10119 17
+ 10227 1
+ 10119 5
= 10228 10229
imp 10230 89
all 10231
imp 10232 89
imp 108 10233
imp 10226 10234
all 10235
+ 8137 1
= 10237 112
imp 10238 89
all 10239
imp 10240 89
+ 8137 17
+ 10242 1
= 10243 135
imp 10244 89
all 10245
imp 10246 89
imp 108 10247
imp 10241 10248
all 10249
all 10250
spec 144 624 2222
spec 10251 624 10252
spec 10236 354 10253
spec 10221 617 10254
spec 92 624 2222
mp 10205 10255 10256
mp 623 10257 2222
mp 10168 10200 10258
mp 10147 10162 10259
+ 1974 1
= 10261 9905
imp 10262 89
all 10263
imp 10264 89
= 10139 1974
imp 10266 89
all 10267
imp 10268 89
= 10153 10102
imp 10270 89
all 10271
imp 10272 89
+ 10102 1
= 10274 5
imp 10275 89
all 10276
imp 10277 89
imp 10278 10157
imp 10273 10279
+ 10119 1429
+ 10281 1
= 10282 17
imp 10283 89
all 10284
imp 10285 89
= 10282 5
imp 10287 89
all 10288
imp 10289 89
imp 108 10290
imp 10286 10291
all 10292
spec 125 10160 2222
spec 10293 627 10294
spec 10280 628 10295
* 619 168
+ 10297 1
= 10298 1974
imp 10299 89
all 10300
imp 10301 89
= 10139 10297
imp 10303 89
all 10304
imp 10305 89
* 829 354
= 10153 10307
imp 10308 89
all 10309
imp 10310 89
+ 10307 1
= 10312 5
imp 10313 89
all 10314
imp 10315 89
imp 10316 10157
imp 10311 10317
* 617 6
spec 10293 10319 10294
spec 10318 627 10320
= 10160 10319
= 10138 1
imp 10323 10157
spec 110 10160 2222
spec 10324 10319 10325
= 1 10297
mulS 617 5
law 10328
refl 10319
law 10330
subst 10327 10319 10160 10329 10331
mp 10322 10326 10332
mp 10306 10321 10333
= 904 619
imp 10335 89
all 10336
imp 10337 89
= 990 829
imp 10339 89
all 10340
imp 10341 89
= 10312 1178
imp 10343 89
all 10344
imp 10345 89
imp 7783 10346
imp 10342 10347
= 1430 1429
imp 10349 89
all 10350
imp 10351 89
* 1429 17
+ 10353 1
= 10354 8860
imp 10355 89
all 10356
imp 10357 89
imp 108 10358
imp 10352 10359
all 10360
= 8048 112
imp 10362 89
all 10363
imp 10364 89
* 905 17
+ 10366 1
= 10367 148
imp 10368 89
all 10369
imp 10370 89
imp 108 10371
imp 10365 10372
all 10373
all 10374
spec 157 617 2222
spec 10375 617 10376
spec 10361 6 10377
spec 10348 1 10378
spec 92 617 2222
mp 10338 10379 10380
mp 186 10381 2222
mp 10302 10334 10382
mp 10269 10296 10383
= 628 628
spec 10263 17 2222
mp 10385 10386 10021
intro 10387
mp 10265 10384 10388
mp 10143 10260 10389
mp 10097 10137 10390
= 628 625
= 9905 1
imp 10393 10112
spec 110 628 2222
spec 10394 625 10395
= 1 9885
refl 625
law 10398
subst 10397 625 420 2222 10399
subst 10393 420 625 10400 2222
mp 10392 10396 10401
mp 10093 10391 10402
mp 10087 10088 10403
intro 10404
imp 204 89
spec 615 1 2222
spec 614 5 10407
mp 10406 10408 2222
mp 186 10405 10409
intro 10410
dne 10411
intro 10412
intro 10413
intro 10414
gen 10415
gen 10416
gen 10417
gen 10418
gen 10419
gen 10420
mp 638 10081 10421
intro 10422
imp 9892 89
spec 210 1 2222
spec 209 5 10425
imp 343 335
spec 206 5 2222
spec 10427 1 10428
mp 200 10429 2222
mp 204 10426 10430
imp 7961 121
spec 110 5 2222
spec 10432 1 10433
subst 9892 1 5 2222 10014
mp 104 10434 10435
mp 108 2222 10436
intro 10437
mp 10424 10431 10438
intro 10439
gen 10440
gen 10441
mp 616 10423 10442
intro 10443
+ 5 243
= 10445 127
spec 9324 243 2222
* 5 484
+ 17 10448
= 10449 1
= 25 42
spec 15 5 2222
spec 10451 243 10452
subst 10450 244 127 9841 10453
mp 10446 10447 10454
intro 10455
mp 9326 2222 10456
intro 10457
gen 10458
mp 247 9833 10459
intro 10460
dne 10461
intro 10462
gen 10463
gen 10464
gen 10465
gen 10466
mp 613 10444 10467
intro 10468
* 6 420
s 10470
* 10471 1
* 9162 17
s 10473
= 10472 10474
imp 10475 89
all 10476
imp 10477 89
imp 1065 10478
all 10479
imp 10480 89
all 10481
imp 204 424
imp 300 10483
all 10484
* 6 568
s 10486
* 10487 1
* 880 17
s 10489
= 10488 10490
imp 10491 89
all 10492
imp 10493 89
imp 479 10494
all 10495
imp 10496 89
all 10497
imp 10498 89
imp 10485 10499
imp 415 10500
spec 498 17 2222
spec 10501 5 10502
mp 549 10503 2222
mp 556 10504 2222
+ 9167 112
= 5 10506
imp 10507 89
all 10508
imp 10509 89
imp 10510 89
imp 9696 10511
imp 10512 89
imp 755 8797
imp 739 10514
all 10515
all 10516
imp 10517 89
imp 10513 10518
imp 10519 89
imp 10520 89
all 10521
imp 10522 89
s 9835
* 483 420
+ 10525 17
* 10524 10526
+ 420 10527
= 10528 518
imp 10529 89
all 10530
imp 10531 89
imp 10532 89
imp 516 10533
imp 10534 89
* 9197 112
s 10536
* 9196 575
+ 10538 127
* 10537 10539
+ 575 10540
= 10541 577
imp 10542 89
all 10543
imp 10544 89
imp 10545 89
imp 574 10546
imp 10547 89
imp 584 10548
imp 567 10549
all 10550
all 10551
imp 10552 89
imp 10535 10553
imp 10554 89
s 373
* 237 127
+ 10557 5
* 10556 10558
+ 127 10559
spec 10521 10560 2222
= 25 483
imp 10562 89
all 10563
imp 10564 89
imp 121 7970
spec 175 5 2222
spec 10566 237 10567
= 128 483
imp 10569 89
all 10570
imp 10571 89
= 25 127
imp 10573 89
all 10574
imp 10575 89
= 113 420
imp 10577 89
all 10578
imp 10579 89
imp 8571 121
imp 10580 10581
= 128 17
imp 10583 89
all 10584
imp 10585 89
imp 108 691
imp 10586 10587
all 10588
spec 125 5 2222
spec 10589 112 10590
spec 10582 237 10591
mp 10576 10592 2222
+ 7681 1
= 10594 483
imp 10595 89
all 10596
imp 10597 89
= 128 7681
imp 10599 89
all 10600
imp 10601 89
* 51 420
= 1999 10603
imp 10604 89
all 10605
imp 10606 89
+ 10603 1
= 10608 5
imp 10609 89
all 10610
imp 10611 89
imp 10612 8571
imp 10607 10613
= 8579 17
imp 10615 89
all 10616
imp 10617 89
imp 108 8583
imp 10618 10619
all 10620
spec 125 112 2222
spec 10621 7658 10622
spec 10614 237 10623
= 112 7658
imp 9516 8571
spec 110 112 2222
spec 10626 7658 10627
= 1 7681
spec 56 112 2222
refl 7658
law 10631
subst 10629 7658 112 10630 10632
mp 10625 10628 10633
mp 10602 10624 10634
= 128 127
imp 10636 89
all 10637
imp 10638 89
= 287 354
imp 10640 89
all 10641
imp 10642 89
= 287 617
imp 10644 89
all 10645
imp 10646 89
= 10608 624
imp 10648 89
all 10649
imp 10650 89
imp 8571 10651
imp 10647 10652
= 287 619
imp 10654 89
all 10655
imp 10656 89
+ 7696 1
= 10658 1974
imp 10659 89
all 10660
imp 10661 89
imp 108 10662
imp 10657 10663
all 10664
= 10658 148
imp 10666 89
all 10667
imp 10668 89
imp 108 10669
imp 549 10670
all 10671
all 10672
spec 157 51 2222
spec 10673 168 10674
spec 10665 112 10675
spec 10653 112 10676
spec 291 17 2222
mp 10643 10677 10678
spec 92 112 2222
mp 10639 10679 10680
mp 10598 10635 10681
mp 10572 10593 10682
mp 10565 10568 10683
mp 516 2222 10684
* 1 10558
+ 10686 127
* 10687 238
+ 10688 5
= 10560 10689
spec 10530 10687 2222
s 526
* 10692 10526
+ 420 10693
* 1 10526
+ 10695 420
* 10696 484
+ 10697 17
= 10694 10698
s 9697
* 9161 568
+ 10701 5
* 10700 10702
+ 568 10703
* 1 10702
+ 10705 568
* 10706 9162
+ 10707 5
= 10704 10708
all 10709
s 9720
* 9196 17
+ 10712 5
* 10711 10713
+ 17 10714
* 1 10713
+ 10716 17
* 10717 9197
+ 10718 5
= 10715 10719
all 10720
all 10721
spec 511 237 2222
spec 10722 127 10723
spec 10710 5 10724
spec 10699 1 10725
mp 10690 10691 10726
intro 10727
mp 10532 10685 10728
intro 10729
mp 10535 2222 10730
= 9775 10540
imp 10732 89
all 10733
imp 10734 89
* 8301 1
= 10736 5
imp 10737 89
all 10738
imp 10739 89
+ 746 5
= 10741 8338
imp 10742 89
all 10743
imp 10744 89
imp 10745 89
imp 8337 10746
imp 10747 89
imp 10740 10748
imp 8345 10749
+ 10701 112
* 10474 10751
= 169 8347
imp 10753 89
all 10754
imp 10755 89
+ 8352 17
= 779 10757
imp 10758 89
all 10759
imp 10760 89
imp 10761 89
imp 10756 10762
imp 10763 89
* 8347 1
= 10765 5
imp 10766 89
all 10767
imp 10768 89
+ 779 5
= 10770 10757
imp 10771 89
all 10772
imp 10773 89
imp 10774 89
imp 10756 10775
imp 10776 89
imp 10769 10777
imp 10764 10778
all 10779
= 169 5543
imp 10781 89
all 10782
imp 10783 89
+ 5548 17
= 895 10785
imp 10786 89
all 10787
imp 10788 89
imp 10789 89
imp 10784 10790
imp 10791 89
* 5543 1
= 10793 5
imp 10794 89
all 10795
imp 10796 89
+ 895 5
= 10798 10785
imp 10799 89
all 10800
imp 10801 89
imp 10802 89
imp 10784 10803
imp 10804 89
imp 10797 10805
imp 10792 10806
all 10807
all 10808
= 1029 518
imp 10810 89
all 10811
imp 10812 89
imp 10813 89
imp 516 10814
imp 10815 89
+ 1029 5
= 10817 518
imp 10818 89
all 10819
imp 10820 89
imp 10821 89
imp 516 10822
imp 10823 89
imp 530 10824
imp 10816 10825
all 10826
all 10827
all 10828
spec 544 568 2222
spec 10829 420 10830
spec 10809 5 10831
spec 10780 1 10832
spec 10750 10752 10833
mp 584 10834 2222
= 9775 10537
imp 10836 89
all 10837
imp 10838 89
* 829 575
s 10840
* 10841 127
s 10842
= 10736 10843
imp 10844 89
all 10845
imp 10846 89
* 10843 5
= 10736 10848
imp 10849 89
all 10850
imp 10851 89
imp 10847 10852
= 10765 17
imp 10854 89
all 10855
imp 10856 89
= 10765 69
imp 10858 89
all 10859
imp 10860 89
imp 10857 10861
all 10862
spec 320 10471 2222
spec 10863 10474 10864
spec 10853 10751 10865
* 6 575
s 10867
* 10868 1
= 10869 10843
imp 10870 89
all 10871
imp 10872 89
imp 1992 10873
spec 10874 5 2222
mp 567 10875 2222
mp 10839 10866 10876
mp 10735 10835 10877
intro 10878
intro 10879
gen 10880
gen 10881
mp 10552 10731 10882
intro 10883
mp 10555 10561 10884
intro 10885
mp 10523 2222 10886
intro 10887
gen 10888
mp 10482 10505 10889
intro 10890
dne 10891
intro 10892
intro 10893
intro 10894
gen 10895
gen 10896
gen 10897
gen 10898
mp 608 10469 10899
intro 10900
mp 516 2222 2222
intro 10902
intro 10903
mp 524 2222 10904
intro 10905
dne 10906
mp 516 2222 10907
mp 522 2222 2222
intro 10909
intro 10910
mp 524 2222 10911
intro 10912
dne 10913
+ 568 17
= 10915 10506
imp 10916 89
all 10917
imp 10918 89
= 9697 17
imp 10920 89
all 10921
+ 575 112
+ 9202 127
= 10923 10924
imp 10925 89
all 10926
imp 10927 89
* 8 9162
+ 10929 112
= 10915 10930
spec 10926 8 2222
* 18 9197
+ 10933 127
= 8851 10934
* 5 9162
+ 10936 112
= 1 575
refl 568
law 10939
subst 10938 568 10937 2222 10940
* 17 9197
+ 10942 127
+ 10943 1
= 10944 10934
= 1 112
* 9197 5
= 1 10947
refl 9697
law 10949
subst 10948 9697 17 2222 10950
refl 17
law 10952
subst 10946 17 9697 10951 10953
+ 10943 10947
= 10955 1
* 127 420
* 1 10957
* 1 420
* 5 10957
* 5 420
+ 10961 112
+ 10960 10962
+ 5 10963
+ 10959 10964
+ 10958 10965
+ 1 10966
= 1 10934
= 10934 1
+ 10960 10961
+ 5 10970
+ 10959 10971
+ 10958 10972
+ 1 10973
+ 10974 112
* 420 568
* 5 10976
* 5 568
* 17 10976
* 17 568
+ 10979 10980
+ 17 10981
+ 10978 10982
+ 10977 10983
+ 5 10984
+ 10985 127
= 10986 1
+ 10973 112
+ 1 10988
+ 10984 127
+ 5 10990
= 10991 8
= 10990 1
+ 10972 112
+ 10958 10994
+ 10983 127
+ 10977 10996
+ 10977 1
= 10997 10998
= 10996 1
+ 10971 112
+ 10959 11001
+ 10982 127
+ 10978 11003
+ 10978 1
= 11004 11005
= 11003 1
+ 10970 112
+ 5 11008
+ 10981 127
+ 17 11010
= 11011 25
+ 10981 1
+ 10980 1
+ 10979 11014
= 11013 11015
* 568 575
* 112 11017
+ 11018 5
+ 11019 1
+ 11018 8
= 11020 11021
all 11022
spec 23 10960 2222
spec 11023 10961 11024
spec 11016 112 11025
refl 11009
law 11027
subst 11012 11008 10963 11026 11028
+ 10982 1
+ 17 11013
= 11030 11031
+ 112 8
= 159 11033
all 11034
spec 23 5 2222
spec 11035 10970 11036
spec 11032 112 11037
subst 11007 11009 10964 11029 11038
refl 11002
law 11040
subst 11006 11001 10964 11039 11041
+ 10983 1
+ 10978 11030
= 11043 11044
* 17 575
+ 11046 5
+ 11047 1
+ 11046 8
= 11048 11049
all 11050
spec 23 10959 2222
spec 11051 10971 11052
spec 11045 112 11053
subst 11000 11002 10965 11042 11054
refl 10995
law 11056
subst 10999 10994 10965 11055 11057
+ 10984 1
+ 10977 11043
= 11059 11060
* 17 11017
+ 11062 5
+ 11063 1
+ 11062 8
= 11064 11065
all 11066
spec 23 10958 2222
spec 11067 10972 11068
spec 11061 112 11069
subst 10993 10995 10966 11058 11070
refl 10989
law 11072
subst 10992 10988 10966 11071 11073
+ 10985 1
+ 5 11059
= 11075 11076
spec 23 1 2222
spec 22 10973 11078
spec 11077 112 11079
subst 10987 10989 10967 11074 11080
= 10934 9872
= 10933 1
+ 10957 420
+ 51 11084
* 13 11085
+ 5 17
+ 10976 568
+ 51 11088
* 11087 11089
= 11090 1
+ 10958 10959
+ 1 11092
+ 11093 10971
+ 10977 10978
+ 5 11095
+ 11096 10982
= 11097 1
+ 11092 10971
+ 1 11099
+ 11095 10982
+ 5 11101
= 11102 8
+ 11095 1
+ 10977 11005
= 11104 11105
spec 11067 10959 11068
spec 11106 10971 11107
refl 11100
law 11109
subst 11103 11099 10973 11108 11110
+ 11096 1
+ 5 11104
= 11112 11113
spec 22 11092 11078
spec 11114 10971 11115
subst 11098 11100 10974 11111 11116
* 1 11085
* 5 11085
+ 11118 11119
* 5 11089
* 17 11089
+ 11121 11122
= 11123 1
+ 11093 11119
+ 11096 11122
= 11126 11112
= 11122 1
* 5 51
* 5 11084
+ 11129 11130
* 17 51
* 17 11088
+ 11132 11133
= 11134 1
+ 5 11130
+ 17 11133
= 11137 25
+ 10976 1
* 17 11139
+ 10979 70
= 11140 11141
* 112 8
+ 148 309
= 11143 11144
all 11145
spec 74 5 2222
spec 11146 10957 11147
spec 11142 420 11148
refl 11136
law 11150
subst 11138 11130 10970 11149 11151
+ 1 11133
= 11134 11153
spec 53 5 2222
refl 11131
law 11156
subst 11154 11129 5 11155 11157
subst 11135 11136 10971 11152 11158
* 17 287
+ 11132 70
= 11160 11161
spec 11146 51 11147
spec 11162 11084 11163
subst 11128 11131 10971 11159 11164
refl 11125
law 11166
subst 11127 11119 10971 11165 11167
+ 1 11122
= 11123 11169
= 11121 1
* 1 11084
+ 52 11172
* 5 11088
+ 11129 11174
= 11175 1
+ 1 11172
+ 5 11174
= 11178 8
* 5 11139
+ 10977 59
= 11180 11181
spec 74 1 2222
spec 73 10957 11183
spec 11182 420 11184
refl 11177
law 11186
subst 11179 11172 11092 11185 11187
+ 1 11174
= 11175 11189
spec 53 1 2222
refl 11173
law 11192
subst 11190 52 1 11191 11193
subst 11176 11177 11093 11188 11194
* 5 287
+ 11129 59
= 11196 11197
spec 73 51 11183
spec 11198 11084 11199
subst 11171 11173 11093 11195 11200
refl 11120
law 11202
subst 11170 11118 11093 11201 11203
subst 11124 11125 11094 11168 11204
* 11087 1
+ 59 70
= 11206 11207
spec 80 1 2222
spec 79 5 11209
spec 11208 11085 11210
subst 11091 11120 11094 11205 11211
subst 11091 11094 10974 11117 11212
* 13 9162
* 11087 9197
= 11215 11206
= 9197 1
+ 11084 51
+ 11088 51
= 11219 1
+ 51 420
+ 10957 11221
+ 10976 287
+ 51 11139
= 11223 11224
+ 11017 8
+ 11017 1
+ 5 11227
= 11226 11228
all 11229
spec 34 10957 2222
spec 11230 51 11231
spec 11225 420 11232
+ 420 51
+ 10957 11234
+ 568 51
+ 10976 11236
= 11237 11139
+ 1 568
= 8579 11239
spec 15 420 2222
spec 11240 51 11241
refl 11235
law 11243
subst 11238 11234 11221 11242 11244
+ 11088 1
+ 10976 8579
= 11246 11247
+ 11017 5
+ 11249 1
= 11250 11226
all 11251
spec 23 10957 2222
spec 11252 420 11253
spec 11248 51 11254
subst 11220 11235 11222 11245 11255
subst 11220 11222 11085 11233 11256
s 11084
= 1 11219
+ 11084 0
s 11260
+ 11088 0
s 11262
= 11263 193
add0 11084
law 11265
refl 11261
law 11267
subst 11264 11260 11084 11266 11268
addS 11084 0
law 11270
subst 11220 11261 11258 11269 11271
refl 11218
law 11273
subst 11259 11218 11258 11272 11274
= 9197 193
= 9196 1
+ 51 127
* 11278 420
* 11221 568
= 11280 1
+ 420 10957
spec 11240 10957 11241
+ 10603 10957
* 51 568
+ 11285 10976
+ 1 10976
= 11286 11287
spec 56 420 2222
refl 11284
law 11290
subst 11288 10603 420 11289 11291
* 11221 1
* 420 1
+ 55 11294
= 11293 11295
+ 51 5
* 11297 1
+ 55 59
= 11298 11299
all 11300
spec 80 51 2222
spec 11301 127 11302
spec 11296 420 11303
subst 11281 11284 11282 11292 11304
subst 11281 11282 11084 11283 11305
* 1 568
= 9196 11307
= 619 1
+ 127 51
= 1999 9876
spec 15 127 2222
spec 11311 51 11312
= 1 11234
= 11234 1
+ 127 0
s 11316
+ 420 0
s 11318
= 11319 193
add0 127
law 11321
refl 11317
law 11323
subst 11320 11316 127 11322 11324
addS 127 0
law 11326
subst 11315 11317 617 11325 11327
refl 11310
law 11329
subst 11314 11310 617 11328 11330
subst 11309 11310 11278 11313 11331
refl 9161
law 11333
subst 11308 617 11278 11332 11334
subst 11277 11279 11084 11306 11335
refl 9162
law 11337
subst 11276 9161 11084 11336 11338
subst 11217 11258 11218 11275 11339
subst 11217 11218 11085 11257 11340
refl 11214
law 11342
subst 11216 9162 11085 11341 11343
= 10933 9202
spec 10451 1 10452
refl 10929
law 11347
subst 11345 8 13 11346 11348
subst 11083 11214 11086 11344 11349
subst 11083 11086 10974 11213 11350
refl 10930
law 11352
subst 11082 10929 10974 11351 11353
subst 10969 10975 10967 11081 11354
subst 10968 10930 10967 11355 11353
+ 10964 11093
+ 10980 127
+ 10979 11358
+ 17 11359
+ 11360 11096
= 11361 1
+ 10959 10963
+ 10958 11363
+ 1 11364
+ 5 11365
+ 10978 11359
+ 10977 11367
+ 5 11368
+ 17 11369
= 11370 1
+ 5 11364
+ 1 11372
+ 17 11368
+ 5 11374
= 11375 8
= 11374 1
+ 5 11363
+ 10958 11378
+ 17 11367
+ 10977 11380
= 11381 10998
+ 17 11005
+ 10978 25
= 11383 11384
+ 5 113
= 11033 11386
all 11387
spec 34 5 2222
spec 11388 10959 11389
spec 11385 10963 11390
refl 11379
law 11392
subst 11382 11378 10965 11391 11393
+ 17 10998
+ 10977 25
= 11395 11396
spec 11388 10958 11389
spec 11397 11363 11398
subst 11377 11379 10966 11394 11399
refl 11373
law 11401
subst 11376 11372 10966 11400 11402
spec 11388 1 11389
spec 32 11364 11404
subst 11371 11373 10967 11403 11405
+ 10963 11093
+ 5 11407
+ 11359 11096
+ 17 11409
= 11410 25
= 11409 1
+ 10959 10962
+ 10958 11413
+ 1 11414
+ 10960 11415
+ 10978 11358
+ 10977 11417
+ 5 11418
+ 10979 11419
= 11420 1
+ 10960 11414
+ 1 11422
+ 10979 11418
+ 5 11424
= 11425 8
= 11424 1
+ 10960 11413
+ 10958 11428
+ 10979 11417
+ 10977 11430
= 11431 10998
+ 10979 11005
+ 10979 1
+ 10978 11434
= 11433 11435
+ 11018 1
+ 5 11437
= 11021 11438
all 11439
spec 34 10960 2222
spec 11440 10959 11441
spec 11436 10962 11442
refl 11429
law 11444
subst 11432 11428 11363 11443 11445
+ 10979 10998
+ 10977 11434
= 11447 11448
spec 11440 10958 11441
spec 11449 11413 11450
subst 11427 11429 11364 11446 11451
refl 11423
law 11453
subst 11426 11422 11364 11452 11454
+ 10979 8
+ 5 11434
= 11456 11457
spec 11440 1 11441
spec 11458 11414 11459
subst 11421 11423 11365 11455 11460
+ 10962 11093
+ 10960 11462
+ 11358 11096
+ 10979 11464
= 11465 11434
= 11464 1
+ 10959 112
+ 10958 11468
+ 1 11469
+ 10961 11470
+ 10978 127
+ 10977 11472
+ 5 11473
+ 10980 11474
= 11475 1
+ 10961 11469
+ 1 11477
+ 10980 11473
+ 5 11479
= 11480 8
= 11479 1
+ 10961 11468
+ 10958 11483
+ 10980 11472
+ 10977 11485
= 11486 10998
+ 10980 11005
+ 10978 11014
= 11488 11489
* 112 575
+ 11491 8
+ 11491 1
+ 5 11493
= 11492 11494
all 11495
spec 34 10961 2222
spec 11496 10959 11497
spec 11490 112 11498
refl 11484
law 11500
subst 11487 11483 11413 11499 11501
+ 10980 10998
+ 10977 11014
= 11503 11504
spec 11496 10958 11497
spec 11505 11468 11506
subst 11482 11484 11414 11502 11507
refl 11478
law 11509
subst 11481 11477 11414 11508 11510
+ 10980 8
+ 5 11014
= 11512 11513
spec 11496 1 11497
spec 11514 11469 11515
subst 11476 11478 11415 11511 11516
+ 112 11093
+ 10961 11518
+ 127 11096
+ 10980 11520
= 11521 11014
= 11520 1
+ 112 11092
+ 1 11524
+ 127 11095
+ 5 11526
= 11527 8
= 11526 1
+ 112 10959
+ 10958 11530
+ 127 10978
+ 10977 11532
= 11533 10998
= 128 9872
spec 15 112 2222
spec 11535 10959 11536
refl 11531
law 11538
subst 11534 11530 11468 11537 11539
+ 127 10998
+ 10977 128
= 11541 11542
+ 420 8
+ 5 1999
= 11544 11545
all 11546
spec 34 112 2222
spec 11547 10958 11548
spec 11543 10959 11549
subst 11529 11531 11469 11540 11550
refl 11525
law 11552
subst 11528 11524 11469 11551 11553
+ 127 8
+ 5 128
= 11555 11556
spec 11547 1 11548
spec 11557 11092 11558
subst 11523 11525 11470 11554 11559
refl 11519
law 11561
subst 11522 11518 11470 11560 11562
+ 11358 1
+ 10980 128
= 11564 11565
+ 11491 5
+ 11567 1
= 11568 11492
all 11569
spec 23 10961 2222
spec 11570 112 11571
spec 11566 11093 11572
subst 11467 11519 11471 11563 11573
subst 11467 11471 11415 11517 11574
refl 11463
law 11576
subst 11466 11462 11415 11575 11577
+ 11359 1
+ 10979 11564
= 11579 11580
spec 11023 10962 11024
spec 11581 11093 11582
subst 11412 11463 11416 11578 11583
subst 11412 11416 11365 11461 11584
refl 11408
law 11586
subst 11411 11407 11365 11585 11587
+ 11360 1
+ 17 11579
= 11589 11590
spec 11035 10963 11036
spec 11591 11093 11592
subst 11362 11408 11366 11588 11593
subst 11362 11366 10967 11406 11594
+ 10964 9697
+ 11360 10947
= 11597 11589
= 10947 1
* 11085 1
* 11089 5
= 11601 1
* 11084 1
+ 55 11603
* 11088 5
+ 218 11605
= 11606 1
+ 1 11603
+ 5 11605
= 11609 8
= 11605 1
* 10957 1
+ 11612 11294
* 10976 5
* 568 5
+ 11614 11615
= 11616 1
+ 10958 11294
+ 10977 11615
= 11619 10998
* 568 1
= 11621 11307
spec 66 420 2222
spec 11622 1 11623
refl 11618
law 11625
subst 11620 11294 10959 11624 11626
+ 1 11615
= 11616 11628
= 11614 1
* 127 10959
* 420 10978
= 11632 1
* 1 127
* 11634 420
* 10961 1
* 5 11294
= 11636 11637
spec 86 1 2222
spec 85 127 11639
spec 11638 420 11640
* 127 1
* 11642 420
* 420 5
* 11644 568
= 11645 11307
= 11294 10959
spec 66 127 2222
spec 11647 1 11648
refl 11643
law 11650
subst 11646 11642 11634 11649 11651
= 1 11645
* 11644 1
* 420 59
= 11654 11655
* 11615 1
* 568 59
= 11657 11658
all 11659
spec 86 127 2222
spec 11660 1 11661
spec 11656 420 11662
subst 11653 11643 11631 11663 11651
subst 11633 11643 11635 11652 11664
subst 11633 11635 10958 11641 11665
* 127 11294
* 420 11615
= 11668 11294
refl 11667
law 11670
subst 11669 11294 10959 11624 11671
* 10976 1
* 420 11621
= 11673 11674
spec 11660 420 11661
spec 11675 1 11676
subst 11630 11667 11631 11672 11677
subst 11630 11631 10958 11666 11678
refl 11613
law 11680
subst 11629 11612 10958 11679 11681
subst 11617 11618 11092 11627 11682
* 11088 1
+ 11673 11621
= 11684 11685
* 11249 1
* 11017 1
+ 11688 59
= 11687 11689
all 11690
spec 80 10957 2222
spec 11691 420 11692
spec 11686 1 11693
subst 11611 11613 11092 11683 11694
refl 11608
law 11696
subst 11610 11603 11092 11695 11697
+ 1 11605
= 11606 11699
spec 56 1 2222
refl 11604
law 11702
subst 11700 55 1 11701 11703
subst 11607 11608 11093 11698 11704
* 11089 1
+ 55 11684
= 11706 11707
spec 11301 11084 11302
spec 11708 1 11709
subst 11602 11604 11093 11705 11710
= 10947 64
subst 11712 9162 11085 11341 10950
subst 11599 11600 11093 11711 11713
refl 11596
law 11715
subst 11598 9697 11093 11714 11716
+ 1 10947
= 10955 11718
= 10943 1
= 10943 9872
= 10942 1
= 10942 70
refl 10936
law 11724
subst 11723 9162 11085 11341 11725
subst 11722 11119 10971 11165 11726
refl 10937
law 11728
subst 11721 10936 10971 11727 11729
subst 11720 11001 10964 11039 11730
+ 10937 9697
refl 11732
law 11733
subst 11719 10937 10964 11731 11734
subst 10956 11596 11357 11717 11735
subst 10956 11357 10967 11595 11736
subst 10956 10967 10930 11356 11737
subst 10945 9697 17 10954 11738
subst 10935 10937 568 10941 11739
mp 10931 10932 11740
intro 11741
mp 10928 2222 11742
intro 11743
gen 11744
mp 10922 2222 11745
intro 11746
dne 11747
mp 10919 2222 11748
intro 11749
gen 11750
mp 521 10914 11751
intro 11752
dne 11753
mp 535 10908 11754
intro 11755
intro 11756
intro 11757
gen 11758
gen 11759
gen 11760
gen 11761
gen 11762
mp 545 10901 11763
intro 11764
+ 1501 17
* 722 11766
+ 112 11767
= 11768 1
* 5 112
* 1 11770
* 1 2198
* 112 112
* 17 11773
* 1 11774
+ 17 2198
+ 5 11776
+ 11775 11777
+ 11772 11778
+ 11771 11779
+ 64 11780
* 5 11766
+ 11782 112
* 11783 617
+ 11784 17
= 1 11785
= 11785 1
+ 11775 11776
+ 11772 11788
+ 11771 11789
+ 64 11790
+ 11791 5
* 5 17
* 17 127
* 5 11794
* 112 127
* 5 11796
* 127 127
* 112 11798
* 5 11799
+ 112 11796
+ 11800 11801
+ 11797 11802
+ 11795 11803
+ 11793 11804
+ 11805 17
= 11806 1
+ 11790 5
+ 64 11808
+ 11804 17
+ 11793 11810
+ 11793 1
= 11811 11812
= 11810 1
+ 11789 5
+ 11771 11815
+ 11803 17
+ 11795 11817
+ 11795 1
= 11818 11819
= 11817 1
+ 11788 5
+ 11772 11822
+ 11802 17
+ 11797 11824
+ 11797 1
= 11825 11826
= 11824 1
+ 11776 5
+ 11775 11829
+ 11801 17
+ 11800 11831
+ 11800 1
= 11832 11833
= 11831 1
+ 5 2198
+ 17 11836
+ 17 113
= 1379 11838
all 11557
spec 34 17 2222
spec 11840 5 11841
spec 11839 2198 11842
+ 2198 5
+ 17 11844
+ 11796 17
+ 112 11846
= 11847 113
+ 11796 1
+ 1 11796
= 11849 11850
spec 15 2198 2222
spec 11851 5 11852
refl 11845
law 11854
subst 11848 11844 11836 11853 11855
+ 11801 1
+ 112 11849
= 11857 11858
+ 1378 1
= 11860 11555
all 11861
spec 23 17 2222
spec 11862 2198 11863
spec 11859 5 11864
subst 11835 11845 11837 11856 11865
subst 11835 11837 11777 11843 11866
refl 11830
law 11868
subst 11834 11829 11777 11867 11869
+ 11802 1
+ 11800 11857
= 11871 11872
* 420 420
* 127 11874
* 17 11875
+ 11876 5
+ 11877 1
+ 11876 8
= 11878 11879
all 11880
spec 23 11775 2222
spec 11881 11776 11882
spec 11873 5 11883
subst 11828 11830 11778 11870 11884
refl 11823
law 11886
subst 11827 11822 11778 11885 11887
+ 11803 1
+ 11797 11871
= 11889 11890
* 17 10957
+ 11892 5
+ 11893 1
+ 11892 8
= 11894 11895
all 11896
spec 23 11772 2222
spec 11897 11788 11898
spec 11891 5 11899
subst 11821 11823 11779 11888 11900
refl 11816
law 11902
subst 11820 11815 11779 11901 11903
+ 11804 1
+ 11795 11889
= 11905 11906
* 112 420
* 17 11908
+ 11909 5
+ 11910 1
+ 11909 8
= 11911 11912
all 11913
spec 23 11771 2222
spec 11914 11789 11915
spec 11907 5 11916
subst 11814 11816 11780 11904 11917
refl 11809
law 11919
subst 11813 11808 11780 11918 11920
+ 11805 1
+ 11793 11905
= 11922 11923
+ 11844 1
+ 2198 8
= 11925 11926
all 11927
spec 23 64 2222
spec 11928 11790 11929
spec 11924 5 11930
subst 11807 11809 11781 11921 11931
= 11785 42
= 11784 1
+ 11772 17
+ 64 11935
+ 51 112
* 11936 11937
+ 11797 112
+ 11793 11939
* 11940 11278
= 11941 1
+ 64 11771
+ 11943 11789
+ 11793 11795
+ 11945 1
+ 11793 11819
= 11946 11947
spec 11928 11771 11929
spec 11948 11789 11949
* 64 11937
* 11935 11937
+ 11951 11952
* 11793 11278
* 11939 11278
+ 11954 11955
= 11956 1
+ 11943 11952
+ 11945 11955
= 11959 11946
= 11955 1
+ 11772 11775
+ 11962 11776
+ 11797 11800
+ 11964 1
+ 11797 11833
= 11965 11966
spec 11897 11775 11898
spec 11967 11776 11968
* 11772 11937
* 17 11937
+ 11970 11971
* 11797 11278
* 112 11278
+ 11973 11974
= 11975 1
+ 11962 11971
+ 11964 11974
= 11978 11965
= 11974 1
+ 11132 2198
* 112 51
+ 11982 11796
= 11983 11850
spec 53 17 2222
refl 11981
law 11986
subst 11984 11132 17 11985 11987
* 112 287
+ 11982 309
= 11989 11990
* 127 8
* 127 5
+ 11993 11642
= 11992 11994
all 11995
spec 74 17 2222
spec 11996 51 11997
spec 11991 112 11998
subst 11980 11981 11776 11988 11999
refl 11977
law 12001
subst 11979 11971 11776 12000 12002
+ 1 11974
= 11975 12004
= 11973 1
* 11772 51
* 11772 112
+ 12007 12008
* 11797 51
* 11797 127
+ 12010 12011
= 12012 1
+ 11772 12008
+ 11797 12011
= 12015 11826
= 12011 1
* 2198 112
* 1 12018
* 11796 127
* 5 12020
= 12021 59
* 11796 1
* 112 11642
= 12023 12024
* 11993 1
* 127 59
= 12026 12027
all 12028
spec 86 17 2222
spec 12029 112 12030
spec 12025 112 12031
refl 12019
law 12033
subst 12022 12018 11774 12032 12034
* 11797 1
* 5 12023
= 12036 12037
spec 85 2198 11639
spec 12038 112 12039
subst 12017 12019 11775 12035 12040
refl 12014
law 12042
subst 12016 12008 11775 12041 12043
+ 1 12011
= 12012 12045
spec 53 11772 2222
refl 12009
law 12048
subst 12046 12007 11772 12047 12049
subst 12013 12014 11962 12044 12050
* 11797 287
+ 12010 12036
= 12052 12053
* 11892 8
* 11892 5
* 11892 1
+ 12056 12057
= 12055 12058
all 12059
spec 74 11772 2222
spec 12060 51 12061
spec 12054 112 12062
subst 12006 12009 11962 12051 12063
refl 11972
law 12065
subst 12005 11970 11962 12064 12066
subst 11976 11977 11963 12003 12067
* 11939 1
+ 12036 309
= 12069 12070
* 11893 1
+ 12057 59
= 12072 12073
all 12074
spec 80 11772 2222
spec 12075 17 12076
spec 12071 11937 12077
subst 11961 11972 11963 12068 12078
subst 11961 11963 11789 11969 12079
refl 11958
law 12081
subst 11960 11952 11789 12080 12082
+ 1 11955
= 11956 12084
= 11954 1
* 64 51
* 64 112
+ 12087 12088
* 11793 51
* 11793 127
+ 12090 12091
= 12092 1
+ 64 12088
+ 11793 12091
= 12095 11812
* 11793 1
* 5 70
= 12097 12098
spec 85 5 11639
spec 12099 112 12100
refl 12094
law 12102
subst 12096 12088 11771 12101 12103
+ 1 12091
= 12092 12105
spec 53 64 2222
refl 12089
law 12108
subst 12106 12087 64 12107 12109
subst 12093 12094 11943 12104 12110
* 11793 287
+ 12090 12097
= 12112 12113
* 2198 8
* 2198 5
* 2198 1
+ 12116 12117
= 12115 12118
all 12119
spec 74 64 2222
spec 12120 51 12121
spec 12114 112 12122
subst 12086 12089 11943 12111 12123
refl 11953
law 12125
subst 12085 11951 11943 12124 12126
subst 11957 11958 11944 12083 12127
* 11940 1
+ 12097 12069
= 12129 12130
* 11844 1
+ 12117 59
= 12132 12133
all 12134
spec 80 64 2222
spec 12135 11935 12136
spec 12131 11937 12137
subst 11942 11953 11944 12128 12138
subst 11942 11944 11791 11950 12139
* 11936 354
* 11940 617
= 12142 12129
= 617 1
+ 112 51
spec 11535 51 11536
= 1 11310
= 11310 1
+ 112 0
s 12149
= 11317 193
add0 112
law 12152
refl 12150
law 12154
subst 12151 12149 112 12153 12155
addS 112 0
law 12157
subst 12148 12150 354 12156 12158
refl 12145
law 12160
subst 12147 12145 354 12159 12161
subst 12144 12145 11937 12146 12162
refl 12141
law 12164
subst 12143 354 11937 12163 12165
* 1 617
= 11784 12167
= 11783 1
+ 64 11772
+ 12170 17
+ 11793 11797
+ 12172 1
+ 11793 11826
= 12173 12174
spec 11928 11772 11929
spec 12175 17 12176
= 11783 8851
= 11782 1
* 1 11836
* 5 25
+ 11793 59
= 12181 12182
spec 73 5 11183
spec 12183 2198 12184
= 11782 59
= 11766 1
= 11766 42
= 11642 11634
spec 66 112 2222
spec 12189 17 12190
refl 501
law 12192
subst 12188 404 2198 12191 12193
subst 12187 11844 11836 11853 12194
refl 504
law 12196
subst 12186 501 11836 12195 12197
subst 12179 12180 12170 12185 12198
refl 505
law 12200
subst 12178 504 12170 12199 12201
subst 12169 12171 11936 12177 12202
refl 506
law 12204
subst 12168 505 11936 12203 12205
subst 11934 12141 11938 12166 12206
subst 11934 11938 11791 12140 12207
refl 507
law 12209
subst 11933 506 11791 12208 12210
subst 11787 11792 11781 11932 12211
subst 11786 507 11781 12212 12210
+ 11775 11836
+ 11772 12214
+ 11771 12215
+ 64 12216
+ 17 12217
+ 17 11796
+ 11800 12219
+ 11797 12220
+ 11795 12221
+ 11793 12222
+ 112 12223
= 12224 1
+ 17 12216
+ 64 12226
+ 112 12222
+ 11793 12228
= 12229 11812
= 12228 1
+ 17 12215
+ 11771 12232
+ 112 12221
+ 11795 12234
= 12235 11819
= 12234 1
+ 17 12214
+ 11772 12238
+ 112 12220
+ 11797 12240
= 12241 11826
= 12240 1
+ 11775 11837
+ 112 12219
+ 11800 12245
= 12246 11833
refl 12244
law 12248
subst 12247 11837 11777 11843 12249
+ 112 11833
+ 11800 113
= 12251 12252
spec 11840 11775 11841
spec 12253 11836 12254
subst 12243 12244 11778 12250 12255
refl 12239
law 12257
subst 12242 12238 11778 12256 12258
+ 112 11826
+ 11797 113
= 12260 12261
spec 11840 11772 11841
spec 12262 12214 12263
subst 12237 12239 11779 12259 12264
refl 12233
law 12266
subst 12236 12232 11779 12265 12267
+ 112 11819
+ 11795 113
= 12269 12270
spec 11840 11771 11841
spec 12271 12215 12272
subst 12231 12233 11780 12268 12273
refl 12227
law 12275
subst 12230 12226 11780 12274 12276
+ 112 11812
+ 11793 113
= 12278 12279
spec 11840 64 11841
spec 12280 12216 12281
subst 12225 12227 11781 12277 12282
= 11768 113
= 11767 1
* 1 112
+ 1 12286
+ 51 12287
* 12288 11836
* 5 127
+ 5 12290
+ 51 12291
* 12292 12219
= 12293 1
+ 11771 11962
+ 64 12295
+ 11836 12296
+ 11795 11964
+ 11793 12298
+ 12219 12299
= 12300 1
+ 11775 2198
+ 11772 12302
+ 11771 12303
+ 64 12304
+ 5 12305
+ 11800 11796
+ 11797 12307
+ 11795 12308
+ 11793 12309
+ 17 12310
= 12311 1
+ 5 12304
+ 64 12313
+ 17 12309
+ 11793 12315
= 12316 11812
= 12315 1
+ 5 12303
+ 11771 12319
+ 17 12308
+ 11795 12321
= 12322 11819
= 12321 1
+ 5 12302
+ 11772 12325
+ 17 12307
+ 11797 12327
= 12328 11826
+ 17 11833
+ 11800 25
= 12330 12331
spec 11388 11775 11389
spec 12332 2198 12333
refl 12326
law 12335
subst 12329 12325 12214 12334 12336
+ 17 11826
+ 11797 25
= 12338 12339
spec 11388 11772 11389
spec 12340 12302 12341
subst 12324 12326 12215 12337 12342
refl 12320
law 12344
subst 12323 12319 12215 12343 12345
+ 17 11819
+ 11795 25
= 12347 12348
spec 11388 11771 11389
spec 12349 12303 12350
subst 12318 12320 12216 12346 12351
refl 12314
law 12353
subst 12317 12313 12216 12352 12354
+ 17 11812
+ 11793 25
= 12356 12357
spec 11388 64 11389
spec 12358 12304 12359
subst 12312 12314 12217 12355 12360
+ 2198 12296
+ 5 12362
+ 11796 12299
+ 17 12364
= 12365 25
= 12364 1
+ 2198 12295
+ 64 12368
+ 11796 12298
+ 11793 12370
= 12371 11812
= 12370 1
+ 2198 11962
+ 11771 12374
+ 11796 11964
+ 11795 12376
= 12377 11819
= 12376 1
+ 2198 11775
+ 11772 12380
+ 11796 11800
+ 11797 12382
= 12383 11826
spec 11851 11775 11852
refl 12381
law 12386
subst 12384 12380 12302 12385 12387
+ 11796 11826
+ 11797 11849
= 12389 12390
+ 10957 8
+ 10957 1
+ 5 12393
= 12392 12394
all 12395
spec 34 2198 2222
spec 12396 11772 12397
spec 12391 11775 12398
subst 12379 12381 12303 12388 12399
refl 12375
law 12401
subst 12378 12374 12303 12400 12402
+ 11796 11819
+ 11795 11849
= 12404 12405
spec 12396 11771 12397
spec 12406 11962 12407
subst 12373 12375 12304 12403 12408
refl 12369
law 12410
subst 12372 12368 12304 12409 12411
+ 11796 11812
+ 11793 11849
= 12413 12414
spec 12396 64 12397
spec 12415 12295 12416
subst 12367 12369 12305 12412 12417
refl 12363
law 12419
subst 12366 12362 12305 12418 12420
+ 12219 1
+ 17 11849
= 12422 12423
spec 11035 2198 11036
spec 12424 12296 12425
subst 12301 12363 12306 12421 12426
subst 12301 12306 12217 12361 12427
* 51 11836
* 12287 11836
+ 12429 12430
* 51 12219
* 12291 12219
+ 12432 12433
= 12434 1
+ 11836 12430
+ 12219 12433
= 12437 12422
= 12433 1
+ 11771 11775
+ 12170 12440
+ 11795 11800
+ 12172 12442
= 12443 1
+ 11772 12440
+ 64 12445
+ 11797 12442
+ 11793 12447
= 12448 11812
+ 11797 11819
+ 11795 11826
= 12450 12451
+ 11892 1
+ 5 12453
= 11895 12454
all 12455
spec 34 11772 2222
spec 12456 11771 12457
spec 12452 11775 12458
refl 12446
law 12460
subst 12449 12445 12295 12459 12461
spec 12175 12440 12176
subst 12444 12446 12296 12462 12463
* 12286 11836
+ 12180 12465
* 5 12219
* 12290 12219
+ 12467 12468
= 12469 1
+ 12170 12465
+ 12172 12468
= 12472 12173
= 12468 1
* 12286 5
* 12286 2198
+ 12475 12476
* 12290 17
* 12290 11796
+ 12478 12479
= 12480 1
+ 11771 12476
+ 11795 12479
= 12483 11819
= 12479 1
* 112 2198
* 1 12486
* 127 11796
* 5 12488
= 12489 59
= 12488 1
* 404 112
* 1501 127
= 12493 11634
refl 12492
law 12495
subst 12494 404 2198 12191 12496
= 1 12493
* 1501 1
* 127 309
= 12499 12500
all 11656
spec 86 112 2222
spec 12502 17 12503
spec 12501 112 12504
subst 12498 12492 12486 12505 12496
subst 12491 12492 12018 12497 12506
subst 12491 12018 11774 12032 12507
refl 12487
law 12509
subst 12490 12486 11774 12508 12510
* 12290 1
* 5 11642
= 12512 12513
spec 85 112 11639
spec 12514 2198 12515
subst 12485 12487 11775 12511 12516
refl 12482
law 12518
subst 12484 12476 11775 12517 12519
+ 1 12479
= 12480 12521
= 12478 1
* 1 148
* 5 146
= 12525 59
spec 12189 5 12190
refl 12524
law 12528
subst 12526 148 11770 12527 12529
spec 12514 5 12515
subst 12523 12524 11771 12530 12531
refl 12477
law 12533
subst 12522 12475 11771 12532 12534
subst 12481 12482 12440 12520 12535
* 12290 25
+ 12478 12512
= 12537 12538
* 17 420
* 12540 8
* 12540 5
* 12540 1
+ 12542 12543
= 12541 12544
all 12545
spec 74 12286 2222
spec 12546 5 12547
spec 12539 2198 12548
subst 12474 12477 12440 12536 12549
refl 12471
law 12551
subst 12473 12465 12440 12550 12552
+ 1 12468
= 12469 12554
refl 12466
law 12556
subst 12555 12180 12170 12185 12557
subst 12470 12471 12441 12553 12558
* 12291 1
+ 59 12512
= 12560 12561
spec 79 12286 11209
spec 12562 11836 12563
subst 12439 12466 12441 12559 12564
subst 12439 12441 12296 12464 12565
refl 12436
law 12567
subst 12438 12430 12296 12566 12568
+ 1 12433
= 12434 12570
= 12432 1
* 51 2198
+ 218 12573
* 51 11796
+ 7696 12575
= 12576 1
+ 5 12573
+ 17 12575
= 12579 25
spec 56 2198 2222
refl 12578
law 12582
subst 12580 12573 2198 12581 12583
+ 1 12575
= 12576 12585
spec 56 5 2222
refl 12574
law 12588
subst 12586 218 5 12587 12589
subst 12577 12578 11836 12584 12590
* 51 25
+ 7696 55
= 12592 12593
* 51 8
+ 218 55
= 12595 12596
all 12597
spec 74 51 2222
spec 12598 5 12599
spec 12594 2198 12600
subst 12572 12574 11836 12591 12601
refl 12431
law 12603
subst 12571 12429 11836 12602 12604
subst 12435 12436 12297 12569 12605
* 12292 1
+ 55 12560
= 12607 12608
spec 11301 12287 11302
spec 12609 11836 12610
subst 12294 12431 12297 12606 12611
subst 12294 12297 12217 12428 12612
* 12288 501
* 12292 11766
= 12615 12607
refl 12614
law 12617
subst 12616 501 11836 12195 12618
* 1 11766
= 11767 12620
= 722 1
+ 12287 51
+ 12291 51
= 12624 1
+ 51 12286
+ 1 12626
+ 5 287
+ 51 8
= 12628 12629
spec 34 1 2222
spec 33 51 12631
spec 12630 12286 12632
+ 12286 51
+ 1 12634
+ 12290 51
+ 5 12636
= 12637 8
+ 12290 1
+ 1 12290
= 12639 12640
spec 15 12286 2222
spec 12641 51 12642
refl 12635
law 12644
subst 12638 12634 12626 12643 12645
+ 12291 1
+ 5 12639
= 12647 12648
spec 22 12286 11078
spec 12649 51 12650
subst 12625 12635 12627 12646 12651
subst 12625 12627 12288 12633 12652
s 12287
= 1 12624
+ 12287 0
s 12656
+ 12291 0
s 12658
= 12659 193
add0 12287
law 12661
refl 12657
law 12663
subst 12660 12656 12287 12662 12664
addS 12287 0
law 12666
subst 12625 12657 12654 12665 12667
refl 12623
law 12669
subst 12655 12623 12654 12668 12670
= 722 193
= 624 1
* 11937 1
* 11278 5
= 12675 1
+ 55 309
+ 218 11993
= 12678 1
+ 1 309
+ 5 11993
= 12681 8
spec 12189 1 12190
refl 12680
law 12684
subst 12682 309 12286 12683 12685
+ 1 11993
= 12678 12687
refl 12677
law 12689
subst 12688 55 1 11701 12690
subst 12679 12680 12287 12686 12691
* 11278 1
+ 55 11642
= 12693 12694
spec 11301 112 11302
spec 12695 1 12696
subst 12676 12677 12287 12692 12697
= 624 64
refl 359
law 12700
subst 12699 354 11937 12163 12701
subst 12673 12674 12287 12698 12702
refl 500
law 12704
subst 12672 359 12287 12703 12705
subst 12622 12654 12623 12671 12706
subst 12622 12623 12288 12653 12707
refl 502
law 12709
subst 12621 500 12288 12708 12710
subst 12285 12614 12289 12619 12711
subst 12285 12289 12217 12613 12712
refl 503
law 12714
subst 12284 502 12217 12713 12715
subst 11769 12218 11781 12283 12716
subst 11769 11781 507 12213 12717
gen 12718
gen 12719
gen 12720
gen 12721
mp 512 11765 12722
intro 12723
imp 479 10478
all 12725
imp 12726 89
all 12727
imp 12728 89
imp 204 12729
all 12730
spec 12730 1 2222
spec 92 1 2222
mp 92 12732 12733
intro 12734
imp 358 10478
all 12736
imp 12737 89
all 12738
imp 12739 89
imp 435 12740
imp 12730 12741
all 12742
= 7 0
imp 12744 89
all 12745
imp 12746 89
imp 12747 490
all 12748
imp 12749 89
all 12750
imp 12751 89
imp 97 12752
ind 12730
* 6 112
s 12755
* 12756 1
* 238 0
s 12758
= 12757 12759
imp 12760 89
all 12761
imp 12762 89
imp 12747 12763
all 12764
spec 12750 0 2222
spec 181 1 2222
imp 97 186
imp 236 12768
= 721 17
imp 12770 89
all 12771
imp 12772 89
imp 108 7783
imp 12773 12774
all 12775
spec 125 193 2222
spec 12776 0 12777
spec 12769 1 12778
mp 12747 12779 2222
spec 97 1 2222
mp 97 12780 12781
mp 180 12767 12782
intro 12783
dne 12784
intro 12785
gen 12786
mp 12765 12766 12787
intro 12788
intro 12789
mp 12753 12754 12790
spec 9656 5 9657
mp 102 12792 9659
mp 435 12793 2222
mp 204 2222 12794
= 7 617
imp 12796 89
all 12797
imp 12798 89
* 9197 17
s 12800
= 10488 12801
imp 12802 89
all 12803
imp 12804 89
imp 12799 12805
all 12806
imp 12807 89
all 12808
imp 12809 89
* 440 5
= 12811 10700
imp 12812 89
all 12813
imp 12814 89
imp 12815 89
all 12816
= 113 112
imp 12818 89
all 12819
imp 12820 89
* 570 5
= 12822 10711
imp 12823 89
all 12824
imp 12825 89
imp 12826 89
all 12827
imp 12828 89
imp 1065 12829
imp 10639 12830
imp 9195 12831
imp 9188 12832
imp 8735 9245
imp 300 12834
all 12835
* 741 5
s 10736
= 12837 12838
imp 12839 89
all 12840
imp 12841 89
imp 12842 89
all 12843
imp 12844 89
imp 435 12845
imp 9326 12846
imp 12836 12847
imp 9241 12848
all 12849
= 287 575
imp 12851 89
all 12852
imp 12853 89
= 59 746
imp 12855 89
all 12856
imp 12857 89
imp 419 12858
imp 300 12859
all 12860
* 774 5
* 5327 1
s 12863
= 12862 12864
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
all 12869
imp 12870 89
imp 435 12871
imp 431 12872
imp 12861 12873
imp 12854 12874
all 12875
all 12876
spec 456 112 2222
spec 12877 17 12878
spec 12850 17 12879
spec 12833 5 12880
mp 415 12881 2222
mp 427 12882 2222
spec 92 17 2222
mp 12821 12883 12884
mp 796 12885 2222
= 7 619
imp 12887 89
all 12888
imp 12889 89
* 10841 17
s 12891
= 10869 12892
imp 12893 89
all 12894
imp 12895 89
imp 12890 12896
all 12897
imp 12898 89
all 12899
imp 12900 89
= 7 829
imp 12902 89
all 12903
imp 12904 89
* 9455 1
* 2330 17
s 12907
= 12906 12908
imp 12909 89
all 12910
imp 12911 89
imp 12905 12912
all 12913
imp 12914 89
all 12915
imp 12916 89
* 127 12892
+ 12918 17
* 10841 12919
s 12920
= 10869 12921
imp 12922 89
all 12923
imp 12924 89
imp 12890 12925
all 12926
* 17 10700
+ 12928 1
spec 12915 12929 2222
* 774 1
= 12931 5
imp 12932 89
all 12933
imp 12934 89
s 10947
* 10537 12936
* 112 12936
+ 12938 5
* 9197 12939
s 12940
= 1 12921
* 10841 1
s 12943
* 127 12944
+ 12945 1
* 10841 12946
s 12947
* 10843 12944
= 12948 12949
* 2330 1
s 12951
* 5 12952
+ 12953 1
* 2330 12954
s 12955
* 2330 5
s 12957
* 12958 12952
= 12956 12959
all 12960
spec 467 9197 2222
spec 12961 112 12962
spec 12950 5 12963
refl 12941
law 12965
subst 12942 12941 12937 12964 12966
= 1 127
imp 12968 89
* 10843 12892
= 10869 12970
imp 12971 89
all 12972
imp 12973 89
* 2330 420
s 12975
= 12931 12976
imp 12977 89
all 12978
imp 12979 89
* 12976 5
= 12931 12981
imp 12982 89
all 12983
imp 12984 89
imp 12980 12985
= 10793 17
imp 12987 89
all 12988
imp 12989 89
= 10793 69
imp 12991 89
all 12992
imp 12993 89
imp 12990 12994
all 12995
* 193 568
s 12997
spec 320 12998 2222
spec 12996 10537 12999
spec 12986 12936 13000
= 12906 12976
imp 13002 89
all 13003
imp 13004 89
imp 1992 13005
spec 13006 1 2222
spec 209 127 10425
spec 323 1 2222
spec 322 127 13009
mp 12890 13010 2222
mp 8575 13008 13011
mp 12969 13012 2222
mp 1500 13007 13013
mp 10873 13001 13014
mp 12974 2222 13015
intro 13016
* 2330 112
s 13018
* 12976 13019
= 12906 13020
imp 13021 89
all 13022
imp 13023 89
subst 9892 1 127 2222 10014
* 829 746
s 13026
* 13027 1
= 13028 5
imp 13029 89
all 13030
imp 13031 89
* 12936 10537
= 1 12970
* 10843 1
* 1 10843
= 13035 13036
spec 66 10537 2222
spec 13037 12936 13038
refl 12937
law 13040
subst 13034 12937 13033 13039 13041
* 8416 1
= 13043 12892
imp 13044 89
all 13045
imp 13046 89
= 13028 13019
imp 13048 89
all 13049
imp 13050 89
* 13019 5
= 13028 13052
imp 13053 89
all 13054
imp 13055 89
imp 13051 13056
* 1429 779
s 13058
* 13059 1
= 13060 17
imp 13061 89
all 13062
imp 13063 89
= 13060 69
imp 13065 89
all 13066
imp 13067 89
imp 13064 13068
all 13069
spec 320 8387 2222
spec 13070 12936 13071
spec 13057 10537 13072
* 8387 17
= 13074 12936
spec 13045 17 2222
mp 13075 13076 2222
intro 13077
mp 13047 13073 13078
subst 13032 13033 12937 13042 13079
subst 13024 127 1 13025 13080
mp 12974 2222 13081
intro 13082
mp 12969 13017 13083
intro 13084
dne 13085
subst 12935 12937 12941 12967 13086
intro 13087
gen 13088
mp 12927 12930 13089
intro 13090
mp 12917 2222 13091
intro 13092
gen 13093
mp 12814 2222 13094
intro 13095
dne 13096
mp 12901 2222 13097
intro 13098
gen 13099
mp 12817 12886 13100
intro 13101
dne 13102
mp 12810 2222 13103
intro 13104
gen 13105
mp 12728 12795 13106
intro 13107
dne 13108
intro 13109
intro 13110
gen 13111
mp 12743 12791 13112
mp 12731 12735 13113
intro 13114
intro 13115
gen 13116
gen 13117
mp 499 12724 13118
intro 13119
s 148
* 17 13121
+ 13122 5
* 112 13123
s 13124
= 13125 1
* 17 17
* 5 13127
* 1 13128
* 1 17
+ 13130 11793
+ 13129 13131
+ 51 13132
s 404
* 13134 13121
= 1 13135
= 13135 1
+ 51 11793
+ 51 13130
* 13138 13139
+ 51 2198
+ 51 11770
* 13141 13142
= 13143 1
+ 13129 11793
+ 13139 13145
* 5 11774
+ 13147 2198
+ 13142 13148
= 13149 1
+ 13130 13145
+ 51 13151
+ 11770 13148
+ 51 13153
= 13154 287
+ 13147 1
+ 11770 13156
+ 11770 1
+ 13147 13158
= 13157 13159
+ 11794 8
+ 11794 1
+ 5 13162
= 13161 13163
all 13164
spec 34 13130 2222
spec 13165 13129 13166
spec 13160 11793 13167
refl 13152
law 13169
subst 13155 13151 13132 13168 13170
+ 13142 1
+ 51 13158
= 13172 13173
+ 11297 1
= 13175 12629
all 13176
spec 23 51 2222
spec 13177 13130 13178
spec 13174 13145 13179
subst 13150 13152 13133 13171 13180
* 51 13139
* 11793 13139
+ 13182 13183
* 51 13142
* 2198 13142
+ 13185 13186
= 13187 1
+ 13139 13183
+ 13142 13186
= 13190 13172
= 13186 1
+ 11793 13129
+ 2198 1
= 13194 2199
spec 15 11793 2222
spec 13195 13129 13196
* 11793 13130
+ 12090 13198
* 2198 51
* 2198 11770
+ 13200 13201
= 13202 1
+ 11793 13198
+ 2198 13201
= 13205 13194
= 13201 1
* 1 13127
* 5 13208
* 5 11773
* 17 13210
= 13211 1
* 64 13127
spec 12099 13127 12100
* 59 13127
* 69 11773
* 1 11773
= 13216 13217
= 70 13130
spec 66 5 2222
spec 13219 1 13220
refl 13215
law 13222
subst 13218 59 64 13221 13223
= 1 13216
* 148 1
* 112 59
= 13226 13227
all 13228
spec 86 5 2222
spec 13229 1 13230
spec 84 13127 13231
subst 13225 13215 13209 13232 13223
subst 13212 13215 13213 13224 13233
subst 13212 13213 13129 13214 13234
* 17 13130
* 5 13236
* 112 11770
* 17 13238
= 13239 70
= 13238 1
* 13130 17
* 11770 1
* 5 309
= 13243 13244
spec 85 17 11639
spec 13245 17 13246
* 70 17
* 148 112
= 13249 12286
= 309 12286
spec 66 17 2222
spec 13251 1 13252
refl 13248
law 13254
subst 13250 70 13130 13253 13255
= 1 13249
spec 12029 1 12030
spec 13228 17 13258
subst 13257 13248 13236 13259 13255
subst 13241 13248 13242 13256 13260
subst 13241 13242 13208 13247 13261
refl 13237
law 13263
subst 13240 13236 13208 13262 13264
* 17 309
= 12117 13266
spec 13229 17 13230
spec 13267 13130 13268
subst 13207 13237 13209 13265 13269
subst 13207 13209 13129 13235 13270
refl 13204
law 13272
subst 13206 13198 13129 13271 13273
+ 1 13201
= 13202 13275
spec 53 11793 2222
refl 13199
law 13278
subst 13276 12090 11793 13277 13279
subst 13203 13204 13193 13274 13280
* 2198 287
+ 13200 12117
= 13282 13283
* 11796 8
* 11796 5
+ 13286 12023
= 13285 13287
all 13288
spec 74 11793 2222
spec 13289 51 13290
spec 13284 13130 13291
subst 13192 13199 13193 13281 13292
subst 13192 13193 13145 13197 13293
refl 13189
law 13295
subst 13191 13183 13145 13294 13296
+ 1 13186
= 13187 13298
= 13185 1
* 51 51
* 51 13130
+ 13301 13302
* 51 11770
+ 13301 13304
= 13305 1
+ 51 13302
+ 51 13304
= 13308 287
spec 56 13130 2222
refl 13307
law 13311
subst 13309 13302 13130 13310 13312
+ 1 13304
= 13305 13314
spec 56 51 2222
refl 13303
law 13317
subst 13315 13301 51 13316 13318
subst 13306 13307 13139 13313 13319
* 51 287
+ 13301 55
= 13321 13322
spec 12598 51 12599
spec 13323 13130 13324
subst 13300 13303 13139 13320 13325
refl 13184
law 13327
subst 13299 13182 13139 13326 13328
subst 13188 13189 13146 13297 13329
* 13141 1
+ 55 12117
= 13331 13332
spec 11301 11793 11302
spec 13333 13139 13334
subst 13144 13184 13146 13330 13335
subst 13144 13146 13133 13181 13336
* 13138 458
* 13141 13121
= 13339 13331
= 13121 1
+ 13130 51
+ 1 11770
= 13158 13343
spec 15 13130 2222
spec 13344 51 13345
s 13130
+ 11770 51
= 1 13348
= 13348 1
+ 13130 0
s 13351
+ 11770 0
s 13353
= 13354 193
add0 13130
law 13356
refl 13352
law 13358
subst 13355 13351 13130 13357 13359
addS 13130 0
law 13361
subst 13350 13352 13347 13360 13362
refl 13342
law 13364
subst 13349 13342 13347 13363 13365
= 13121 193
refl 458
law 13368
subst 13367 70 13130 13253 13369
subst 13341 13347 13342 13366 13370
subst 13341 13342 13139 13346 13371
refl 13338
law 13373
subst 13340 458 13139 13372 13374
* 1 13121
= 13135 13376
= 13134 1
+ 11793 51
spec 13195 51 13196
s 11793
+ 2198 51
= 1 13382
= 13382 1
+ 11793 0
s 13385
+ 2198 0
s 13387
= 13388 193
add0 11793
law 13390
refl 13386
law 13392
subst 13389 13385 11793 13391 13393
addS 11793 0
law 13395
subst 13384 13386 13381 13394 13396
refl 13379
law 13398
subst 13383 13379 13381 13397 13399
= 13134 193
spec 13251 5 13252
refl 463
law 13403
subst 13401 69 11793 13402 13404
subst 13378 13381 13379 13400 13405
subst 13378 13379 13138 13380 13406
refl 464
law 13408
subst 13377 463 13138 13407 13409
subst 13137 13338 13140 13375 13410
subst 13137 13140 13133 13337 13411
subst 13136 464 13133 13412 13409
+ 13132 51
+ 11770 2198
+ 13147 13415
+ 13416 51
= 13417 1
+ 51 13131
+ 13129 13419
+ 13147 287
+ 51 13156
= 13421 13422
* 17 11799
+ 13424 8
+ 13424 1
+ 5 13426
= 13425 13427
all 13428
spec 34 13129 2222
spec 13429 51 13430
spec 13423 13131 13431
+ 13131 51
+ 13129 13433
+ 13415 51
+ 13147 13435
= 13436 13156
= 13435 1
+ 13130 13138
+ 11770 287
= 13440 13173
spec 13165 51 13166
spec 13441 11793 13442
+ 13130 13379
+ 11770 13382
= 13445 13158
refl 13444
law 13447
subst 13446 13379 13138 13380 13448
+ 13415 1
+ 11770 13194
= 13450 13451
+ 11794 5
+ 13453 1
= 13454 13161
all 13455
spec 23 13130 2222
spec 13456 11793 13457
spec 13452 51 13458
subst 13438 13444 13439 13449 13459
subst 13438 13439 13419 13443 13460
refl 13434
law 13462
subst 13437 13433 13419 13461 13463
+ 13416 1
+ 13147 13450
= 13465 13466
+ 13424 5
+ 13468 1
= 13469 13425
all 13470
spec 23 13129 2222
spec 13471 13131 13472
spec 13467 51 13473
subst 13418 13434 13420 13464 13474
subst 13418 13420 13133 13432 13475
s 13132
= 1 13417
+ 13132 0
s 13479
+ 13416 0
s 13481
= 13482 193
add0 13132
law 13484
refl 13480
law 13486
subst 13483 13479 13132 13485 13487
addS 13132 0
law 13489
subst 13418 13480 13477 13488 13490
refl 13414
law 13492
subst 13478 13414 13477 13491 13493
= 13125 193
= 13124 1
* 1 11793
+ 13497 5
+ 1 13498
* 17 13499
* 5 2198
+ 13501 17
+ 5 13502
* 112 13503
= 13504 1
* 17 13498
+ 70 13506
* 112 13502
+ 148 13508
= 13509 1
+ 13130 13506
+ 11770 13508
= 13512 13158
= 13508 1
* 17 13497
+ 13515 69
* 112 13501
+ 13517 404
= 13518 1
+ 13129 69
+ 13147 404
= 13521 13156
refl 13520
law 13523
subst 13522 69 11793 13402 13524
+ 1 404
= 13518 13526
= 13517 1
* 17 11793
* 1 13529
* 5 12486
= 13531 59
= 12486 1
* 11793 17
spec 13267 17 13268
* 69 17
= 12492 12286
refl 13536
law 13538
subst 13537 69 11793 13402 13539
= 1 12492
* 404 1
* 112 70
= 13542 13543
spec 12029 5 12030
spec 13544 17 13545
subst 13541 13536 13529 13546 13539
subst 13533 13536 13534 13540 13547
subst 13533 13534 13128 13535 13548
refl 13530
law 13550
subst 13532 13529 13128 13549 13551
* 13130 11793
spec 13245 11793 13246
* 70 11793
* 148 2198
= 13556 11772
refl 13555
law 13558
subst 13557 70 13130 13253 13559
= 1 13556
spec 13228 11793 13258
subst 13561 13555 13515 13562 13559
subst 13528 13555 13553 13560 13563
subst 13528 13553 13530 13554 13564
subst 13528 13530 13129 13552 13565
refl 13516
law 13567
subst 13527 13515 13129 13566 13568
subst 13519 13520 13145 13525 13569
+ 13501 1
* 112 13571
+ 13517 309
= 13572 13573
spec 11996 13497 11997
spec 13574 5 13575
subst 13514 13516 13145 13570 13576
refl 13511
law 13578
subst 13513 13506 13145 13577 13579
+ 1 13508
= 13509 13581
refl 13507
law 13583
subst 13582 70 13130 13253 13584
subst 13510 13511 13151 13580 13585
spec 11996 1 11997
spec 11145 13498 13587
subst 13505 13507 13151 13586 13588
subst 13505 13151 13132 13168 13589
= 13124 309
= 13123 1
+ 13498 1
+ 13502 5
= 13594 1
+ 13497 13
+ 13501 8
+ 5 13571
= 13597 13598
* 17 11796
+ 13600 8
+ 13600 1
+ 5 13602
= 13601 13603
all 13604
spec 34 13497 2222
spec 13605 1 13606
spec 13599 5 13607
+ 13497 8
+ 13501 18
= 13610 13571
refl 13609
law 13612
subst 13611 8 13 11346 13613
+ 13502 1
+ 13501 25
= 13615 13616
+ 13600 5
+ 13618 1
= 13619 13601
all 13620
spec 23 13497 2222
spec 13621 5 13622
spec 13617 1 13623
subst 13595 13609 13596 13614 13624
subst 13595 13596 13499 13608 13625
= 13123 13
= 13122 1
* 5 13139
* 17 13142
= 13630 1
+ 5 13497
spec 10451 13497 10452
* 5 13130
+ 11129 13634
* 17 11770
+ 11132 13636
= 13637 1
+ 5 13634
+ 17 13636
= 13640 25
= 13636 1
* 64 17
spec 12099 17 12100
* 59 17
* 69 112
= 13646 12286
refl 13645
law 13648
subst 13647 59 64 13221 13649
= 1 13646
spec 84 17 13231
subst 13651 13645 13634 13652 13649
subst 13642 13645 13643 13650 13653
subst 13642 13643 13497 13644 13654
refl 13639
law 13656
subst 13641 13634 13497 13655 13657
+ 1 13636
= 13637 13659
refl 13635
law 13661
subst 13660 11129 5 11155 13662
subst 13638 13639 13632 13658 13663
spec 11162 13130 11163
subst 13631 13635 13632 13664 13665
subst 13631 13632 13498 13633 13666
= 13122 70
refl 459
law 13669
subst 13668 458 13139 13372 13670
subst 13628 13629 13498 13667 13671
refl 460
law 13673
subst 13627 459 13498 13672 13674
subst 13592 13593 13499 13626 13675
refl 461
law 13677
subst 13591 460 13499 13676 13678
subst 13496 13500 13132 13590 13679
refl 462
law 13681
subst 13495 461 13132 13680 13682
subst 13126 13477 13414 13494 13683
subst 13126 13414 13133 13476 13684
subst 13126 13133 464 13413 13685
gen 13686
gen 13687
gen 13688
mp 468 13120 13689
intro 13690
* 880 5
* 8387 1
s 13693
= 13692 13694
imp 13695 89
all 13696
imp 13697 89
imp 13698 89
all 13699
imp 13700 89
= 58 420
imp 13702 89
all 13703
spec 9194 193 2222
spec 291 1 2222
mp 291 13705 13706
= 113 127
imp 13708 89
all 13709
imp 13710 89
imp 691 186
imp 9029 13712
spec 12776 17 12777
spec 13713 112 13714
+ 193 5
= 13716 17
spec 477 5 2222
+ 6 17
= 13719 1
+ 51 13
+ 168 5
= 1 13722
= 13722 1
+ 51 17
+ 13725 5
= 13726 1
+ 51 18
= 13728 287
refl 12629
law 13730
subst 13729 8 13 11346 13731
+ 13725 1
+ 51 25
= 13733 13734
spec 13177 5 13178
spec 13735 1 13736
subst 13727 12629 13721 13732 13737
= 13722 13
= 168 1
+ 5 51
spec 10451 51 10452
+ 17 51
= 1 13743
= 13743 1
+ 5 0
s 13746
+ 17 0
s 13748
= 13749 193
add0 5
law 13751
refl 13747
law 13753
subst 13750 13746 5 13752 13754
addS 5 0
law 13756
subst 13745 13747 6 13755 13757
refl 13741
law 13759
subst 13744 13741 6 13758 13760
subst 13740 13741 11297 13742 13761
refl 7
law 13763
subst 13739 6 11297 13762 13764
subst 13724 13175 13721 13738 13765
subst 13723 7 13721 13766 13764
+ 287 5
spec 13177 1 13178
spec 13176 5 13769
= 13719 42
= 6 1
+ 1 51
spec 15 1 2222
spec 14 51 13774
= 1 13741
= 13741 1
+ 1 0
s 13778
= 13747 193
add0 1
law 13781
refl 13779
law 13783
subst 13780 13778 1 13782 13784
addS 1 0
law 13786
subst 13777 13779 193 13785 13787
refl 13773
law 13789
subst 13776 13773 193 13788 13790
subst 13772 13773 287 13775 13791
refl 13716
law 13793
subst 13771 193 287 13792 13794
subst 13720 13768 13721 13770 13795
subst 13720 13721 7 13767 13796
subst 13720 7 17 2222 13797
mp 13717 13718 13798
intro 13799
mp 479 13715 13800
mp 13711 13801 2222
mp 1065 13707 13802
* 9348 5
s 13043
= 13804 13805
imp 13806 89
all 13807
imp 13808 89
imp 13809 89
all 13810
imp 13811 89
* 880 1
* 879 879
* 879 13814
s 13815
= 13813 13816
imp 13817 89
all 13818
= 287 879
imp 13820 89
all 13821
imp 13822 89
spec 402 436 2222
= 287 624
imp 13825 89
all 13826
imp 13827 89
imp 300 13828
imp 10647 13829
spec 307 168 2222
spec 13830 420 13831
mp 10643 13832 10678
mp 9241 13833 2222
mp 13823 13824 13834
* 619 746
s 13836
* 13837 5
s 13028
= 13838 13839
imp 13840 89
all 13841
imp 13842 89
imp 13843 89
all 13844
imp 13845 89
* 617 17
* 617 9347
* 13847 13848
+ 13849 5
* 9348 13850
= 13851 13805
imp 13852 89
all 13853
imp 13854 89
* 354 879
* 7805 13856
+ 13857 1
spec 13844 13858 2222
* 880 13858
* 8387 13857
s 13861
= 13860 13862
spec 13853 13857 2222
= 13851 1
* 880 13857
+ 13866 13813
* 9348 13849
+ 13868 13804
= 13869 1
+ 13866 13816
* 9347 9347
* 9347 13872
s 13873
+ 13868 13874
= 13875 1
* 569 13857
s 13877
+ 13866 13878
* 8300 13849
s 13880
+ 13868 13881
= 13882 1
+ 880 569
* 13884 13857
s 13885
+ 9348 8300
* 13887 13849
s 13888
* 1 13849
s 13890
= 13889 13891
= 1 8416
= 8416 1
+ 354 168
* 13895 568
s 13896
+ 617 354
* 13898 575
s 13899
= 13900 1
+ 879 569
s 13902
= 1 13887
+ 9348 1
+ 9347 1
s 13906
= 13905 13907
spec 11 879 2222
spec 13908 569 13909
refl 13884
law 13911
subst 13904 13884 13903 13910 13912
= 13900 193
* 13898 1
+ 627 359
= 13915 13916
+ 619 5
* 13918 1
+ 9888 59
= 13919 13920
all 13921
spec 80 354 2222
spec 13922 168 13923
spec 13917 568 13924
refl 13897
law 13926
subst 13914 13896 13902 13925 13927
subst 13901 13903 13884 13913 13928
* 1 575
s 13930
= 8416 13931
+ 354 17
s 13933
= 1 13898
addS 354 17
law 13936
refl 13895
law 13938
subst 13935 13895 13934 13937 13939
= 619 193
+ 617 112
= 1 13942
refl 13933
law 13944
subst 13943 13933 127 2222 13945
refl 617
law 13947
subst 13941 127 13933 13946 13948
subst 11309 13934 13895 13940 13949
refl 8387
law 13951
subst 13932 617 13895 13950 13952
subst 13894 13897 13884 13929 13953
subst 13893 8387 13884 13954 13952
refl 13886
law 13956
subst 13892 13884 8387 13955 13957
+ 13866 13877
s 13959
+ 13868 13880
s 13961
= 13962 193
= 1 13888
* 13887 1
* 9348 1
* 8300 1
+ 13966 13967
= 13965 13968
+ 13837 5
* 13970 1
* 13837 1
+ 13972 59
= 13971 13973
all 13974
spec 80 880 2222
spec 13975 569 13976
spec 13969 13857 13977
refl 13885
law 13979
subst 13964 13885 13959 13978 13980
refl 13960
law 13982
subst 13963 13959 13885 13981 13983
addS 13866 13877
law 13985
subst 13883 13960 13886 13984 13986
subst 13883 13886 13862 13958 13987
+ 13868 193
= 13875 13989
= 1 13880
= 13880 1
* 168 7805
* 568 13856
* 13993 13994
* 575 13848
* 1 13996
= 13997 13873
* 354 13847
= 1 13999
= 13999 1
* 354 252
* 617 7538
= 14003 627
refl 14002
law 14005
subst 14004 252 568 2222 14006
+ 13501 11770
+ 11793 14008
+ 5 14009
= 1 14003
= 14003 1
+ 5 11793
* 11937 14013
* 11278 11776
= 14015 1
+ 14013 14008
+ 11776 1
+ 17 13194
= 14018 14019
spec 11035 11793 11036
spec 14020 14008 14021
* 51 14013
* 112 14013
+ 14023 14024
* 51 11776
* 127 11776
+ 14026 14027
= 14028 1
+ 14013 14024
+ 11776 14027
= 14031 14018
= 14027 1
+ 11770 13501
+ 1 11794
= 13162 14035
spec 15 11770 2222
spec 14036 13501 14037
* 112 11793
+ 148 14039
* 127 2198
+ 146 14041
= 14042 1
+ 11770 14039
+ 11794 14041
= 14045 13162
= 14041 1
* 5 404
* 17 1501
= 14049 70
refl 14048
law 14051
subst 14050 404 2198 12191 14052
* 11770 17
* 11794 1
* 17 11642
= 14055 14056
spec 13229 112 13230
spec 14057 17 14058
* 148 17
* 146 112
= 14061 12286
refl 14060
law 14063
subst 14062 148 11770 12527 14064
= 1 14061
* 146 1
* 127 70
= 14067 14068
spec 12502 5 12503
spec 14069 17 14070
subst 14066 14060 14039 14071 14064
subst 14047 14060 14054 14065 14072
subst 14047 14054 14048 14059 14073
subst 14047 14048 13501 14053 14074
refl 14044
law 14076
subst 14046 14039 13501 14075 14077
+ 1 14041
= 14042 14079
refl 14040
law 14081
subst 14080 148 11770 12527 14082
subst 14043 14044 14034 14078 14083
* 127 25
+ 146 11642
= 14085 14086
* 420 8
+ 11644 11294
= 14088 14089
all 14090
spec 74 112 2222
spec 14091 5 14092
spec 14087 11793 14093
subst 14033 14040 14034 14084 14094
subst 14033 14034 14008 14038 14095
refl 14030
law 14097
subst 14032 14024 14008 14096 14098
+ 1 14027
= 14028 14100
= 14026 1
* 51 11793
+ 218 14103
+ 7696 12573
= 14105 1
+ 5 14103
+ 17 12573
= 14108 25
spec 56 11793 2222
refl 14107
law 14111
subst 14109 14103 11793 14110 14112
+ 1 12573
= 14105 14114
refl 14104
law 14116
subst 14115 218 5 12587 14117
subst 14106 14107 14013 14113 14118
spec 12594 11793 12600
subst 14102 14104 14013 14119 14120
refl 14025
law 14122
subst 14101 14023 14013 14121 14123
subst 14029 14030 14017 14099 14124
spec 12695 14013 12696
subst 14016 14025 14017 14125 14126
subst 14016 14017 14010 14022 14127
* 11937 252
* 11278 7538
= 14130 12693
= 7538 1
* 13725 5
* 11937 17
= 14134 1
+ 218 69
+ 7696 404
= 14137 1
+ 5 69
+ 17 404
= 14140 25
refl 14139
law 14142
subst 14141 69 11793 13402 14143
= 14137 13526
refl 14136
law 14146
subst 14145 218 5 12587 14147
subst 14138 14139 14013 14144 14148
= 12674 12677
spec 11301 17 11302
spec 14150 5 14151
subst 14135 14136 14013 14149 14152
= 7538 13130
= 354 1
spec 8852 51 8853
= 1 12145
= 12145 1
= 12150 193
add0 17
law 14160
refl 13749
law 14162
subst 14159 13748 17 14161 14163
addS 17 0
law 14165
subst 14158 13749 168 14164 14166
refl 13743
law 14168
subst 14157 13743 168 14167 14169
subst 14155 13743 13725 14156 14170
refl 252
law 14172
subst 14154 168 13725 14171 14173
subst 14132 14133 14013 14153 14174
refl 14129
law 14176
subst 14131 252 14013 14175 14177
* 1 7538
= 14003 14179
subst 14180 354 11937 12163 14006
subst 14012 14129 14014 14178 14181
subst 14012 14014 14010 14128 14182
subst 14011 14002 14010 14183 14006
+ 5 11770
* 13725 14185
+ 17 11794
* 11937 14187
= 14188 1
+ 11793 13501
+ 14185 14190
+ 2198 13600
+ 14187 14192
= 14193 1
+ 11770 14190
+ 5 14195
+ 11794 14192
+ 17 14197
= 14198 25
= 14197 1
+ 11793 14034
+ 11794 13600
+ 2198 14202
= 14203 13194
refl 14201
law 14205
subst 14204 14034 14008 14038 14206
+ 11794 13194
+ 2198 13162
= 14208 14209
+ 11908 8
+ 11908 1
+ 5 14212
= 14211 14213
all 14214
spec 34 11770 2222
spec 14215 11793 14216
spec 14210 13501 14217
subst 14200 14201 14009 14207 14218
refl 14196
law 14220
subst 14199 14195 14009 14219 14221
+ 14187 1
+ 17 13162
= 14223 14224
spec 11035 11770 11036
spec 14225 14190 14226
subst 14194 14196 14010 14222 14227
* 51 14185
* 17 14185
+ 14229 14230
* 51 14187
* 112 14187
+ 14232 14233
= 14234 1
+ 14185 14230
+ 14187 14233
= 14237 14223
= 14233 1
+ 69 13636
* 112 11794
+ 404 14241
= 14242 1
+ 11793 13636
+ 2198 14241
= 14245 13194
= 14241 1
* 11793 112
spec 13267 112 13268
* 404 127
= 14250 11634
refl 13646
law 14252
subst 14251 69 11793 13402 14253
= 1 14250
spec 13544 112 13545
subst 14255 13646 13636 14256 14253
subst 14247 13646 14248 14254 14257
subst 14247 14248 13501 14249 14258
refl 14244
law 14260
subst 14246 13636 13501 14259 14261
+ 1 14241
= 14242 14263
refl 14240
law 14265
subst 14264 69 11793 13402 14266
subst 14243 14244 14190 14262 14267
* 112 25
+ 404 309
= 14269 14270
spec 11996 5 11997
spec 14271 11770 14272
subst 14239 14240 14190 14268 14273
refl 14236
law 14275
subst 14238 14230 14190 14274 14276
+ 1 14233
= 14234 14278
= 14232 1
+ 218 13304
* 51 11794
+ 7696 14282
= 14283 1
+ 5 13304
+ 17 14282
= 14286 25
spec 56 11770 2222
refl 14285
law 14289
subst 14287 13304 11770 14288 14290
+ 1 14282
= 14283 14292
refl 14281
law 14294
subst 14293 218 5 12587 14295
subst 14284 14285 14185 14291 14296
spec 12594 11770 12600
subst 14280 14281 14185 14297 14298
refl 14231
law 14300
subst 14279 14229 14185 14299 14301
subst 14235 14236 14191 14277 14302
spec 14150 14185 14151
subst 14189 14231 14191 14303 14304
subst 14189 14191 14010 14228 14305
* 13725 7805
* 11937 13847
= 14308 12674
= 13847 1
* 11937 5
* 11278 17
= 14312 1
+ 218 148
+ 7696 146
= 14315 1
+ 5 148
+ 17 146
= 14318 25
refl 14317
law 14320
subst 14319 148 11770 12527 14321
+ 1 146
= 14315 14323
refl 14314
law 14325
subst 14324 218 5 12587 14326
subst 14316 14317 14185 14322 14327
spec 12695 5 12696
subst 14313 14314 14185 14328 14329
= 13847 13130
refl 7805
law 14332
subst 14331 354 11937 12163 14333
subst 14310 14311 14185 14330 14334
refl 14307
law 14336
subst 14309 7805 14185 14335 14337
* 1 13847
= 13999 14339
refl 13993
law 14341
subst 14340 168 13725 14171 14342
subst 14001 14307 14186 14338 14343
subst 14001 14186 14010 14306 14344
subst 14001 14010 14002 14184 14345
subst 14001 14002 879 14007 14346
subst 14000 13993 879 14347 14342
* 9347 1
= 14349 13873
= 1 13996
= 13996 1
* 568 354
* 14353 879
* 575 617
* 14355 9347
* 1 9347
= 14356 14357
* 575 1
= 14359 13930
spec 66 568 2222
spec 14360 354 14361
refl 14354
law 14363
subst 14358 14353 879 14362 14364
= 1 14356
* 14355 1
* 575 627
= 14367 14368
* 746 5
* 14370 1
* 746 59
= 14371 14372
all 14373
spec 86 568 2222
spec 14374 354 14375
spec 14369 879 14376
subst 14366 14354 13994 14377 14364
subst 14352 14354 13814 14365 14378
refl 13994
law 14380
subst 14351 13994 13814 14379 14381
refl 13815
law 14383
subst 14350 13814 13994 14382 14384
subst 13998 879 13993 14348 14385
* 13847 1
* 8300 14387
* 13999 14359
= 14388 14389
* 8346 59
* 746 1
* 624 14392
= 14391 14393
all 14394
* 9884 59
* 1974 70
= 14396 14397
all 14398
all 14399
spec 410 168 2222
spec 14400 568 14401
spec 14395 7805 14402
spec 14390 13856 14403
subst 13992 13995 13815 14386 14404
refl 13877
law 14406
subst 13991 13877 13815 14405 14407
refl 13871
law 14409
subst 13990 13815 13877 14408 14410
subst 13876 13879 13862 13988 14411
+ 13868 1
= 13869 14413
refl 13867
law 14415
subst 14414 13813 13816 2222 14416
subst 13870 13871 13862 14412 14417
+ 13849 1
* 9348 14419
+ 13868 13966
= 14420 14421
* 13837 8
+ 13838 13972
= 14423 14424
all 14425
spec 74 880 2222
spec 14426 13857 14427
spec 14422 1 14428
subst 13865 13867 13862 14418 14429
mp 13863 13864 14430
intro 14431
mp 13855 13859 14432
intro 14433
mp 13846 2222 14434
intro 14435
gen 14436
mp 13819 13835 14437
intro 14438
dne 14439
mp 13812 2222 14440
intro 14441
gen 14442
mp 13704 13803 14443
intro 14444
dne 14445
mp 13701 2222 14446
intro 14447
gen 14448
mp 434 2222 14449
intro 14450
dne 14451
intro 14452
intro 14453
intro 14454
intro 14455
gen 14456
gen 14457
gen 14458
gen 14459
mp 457 13691 14460
intro 14461
* 1501 69
= 14463 1
* 112 83
* 112 69
* 127 14466
= 14467 1
* 112 12098
* 146 148
= 1 14470
spec 14069 70 14070
refl 406
law 14473
subst 14471 406 14469 14472 14474
= 14467 11642
= 14466 1
* 17 148
= 1 14478
= 14478 1
= 14478 70
refl 12098
law 14482
subst 14481 70 13130 13253 14483
subst 14480 13634 13497 13655 14484
subst 14479 12098 13497 14485 14483
* 17 64
= 14039 1
* 1 69
= 14048 59
refl 14489
law 14491
subst 14490 69 11793 13402 14492
* 13130 5
spec 13245 5 13246
* 70 5
= 14060 13130
refl 14496
law 14498
subst 14497 70 13130 13253 14499
= 1 14060
spec 13228 5 13258
subst 14501 14496 14487 14502 14499
subst 14488 14496 14494 14500 14503
subst 14488 14494 14489 14495 14504
subst 14488 14489 13497 14493 14505
= 14466 309
refl 83
law 14508
subst 14507 59 64 13221 14509
subst 14477 14487 13497 14506 14510
subst 14477 13497 12098 14486 14511
refl 14465
law 14513
subst 14476 83 12098 14512 14514
subst 14468 14469 406 14475 14515
spec 12501 59 12504
subst 14464 14465 406 14516 14517
gen 14518
gen 14519
gen 14520
gen 14521
mp 411 14462 14522
intro 14523
spec 393 1 2222
mp 300 14525 2222
* 168 1
* 17 13127
s 14528
= 14527 14529
imp 14530 89
all 14531
imp 14532 89
s 59
* 6 14534
= 14535 397
spec 14531 14534 2222
s 64
* 193 14538
* 1 1
* 1 14540
s 14541
= 14539 14542
subst 7999 5 193 2222 8001
* 6 5
s 14545
* 7983 14546
= 14547 1
+ 14540 14541
+ 14540 14549
+ 14540 14550
+ 1 14551
+ 1 14552
+ 1 14553
+ 51 14554
+ 51 14555
* 193 193
* 193 14557
s 14558
* 6 6
* 6 14560
s 14561
= 1 14562
= 14562 1
+ 14555 51
+ 395 396
+ 395 14566
+ 395 14567
+ 5 14568
+ 5 14569
+ 5 14570
+ 51 14571
+ 14572 51
= 14573 1
+ 14554 51
+ 51 14575
+ 14571 51
+ 51 14577
= 14578 287
= 14577 1
+ 51 14553
+ 1 14581
spec 12630 14553 12632
+ 14553 51
+ 1 14584
+ 14570 51
+ 5 14586
= 14587 8
= 14586 1
+ 51 14552
+ 1 14590
spec 12630 14552 12632
+ 14552 51
+ 1 14593
+ 14569 51
+ 5 14595
= 14596 8
= 14595 1
+ 51 14551
+ 1 14599
spec 12630 14551 12632
+ 14551 51
+ 1 14602
+ 14568 51
+ 5 14604
= 14605 8
= 14604 1
+ 51 14550
+ 14540 14608
+ 395 287
+ 395 1
+ 51 14611
= 14610 14612
+ 13127 8
+ 13127 1
+ 5 14615
= 14614 14616
all 14617
spec 34 14540 2222
spec 14618 51 14619
spec 14613 14550 14620
+ 14550 51
+ 14540 14622
+ 14567 51
+ 395 14624
= 14625 14611
= 14624 1
+ 51 14549
+ 14540 14628
spec 14613 14549 14620
+ 14549 51
+ 14540 14631
+ 14566 51
+ 395 14633
= 14634 14611
= 14633 1
+ 51 14541
+ 14540 14637
spec 14613 14541 14620
+ 14541 51
+ 14540 14640
+ 396 51
+ 395 14642
= 14643 14611
+ 396 1
+ 1 396
= 14645 14646
spec 15 14541 2222
spec 14647 51 14648
refl 14641
law 14650
subst 14644 14640 14637 14649 14651
+ 14566 1
+ 395 14645
= 14653 14654
+ 13127 5
+ 14656 1
= 14657 14614
all 14658
spec 23 14540 2222
spec 14659 14541 14660
spec 14655 51 14661
subst 14636 14641 14638 14652 14662
subst 14636 14638 14628 14639 14663
refl 14632
law 14665
subst 14635 14631 14628 14664 14666
+ 14567 1
+ 395 14653
= 14668 14669
spec 14659 14549 14660
spec 14670 51 14671
subst 14627 14632 14629 14667 14672
subst 14627 14629 14608 14630 14673
refl 14623
law 14675
subst 14626 14622 14608 14674 14676
+ 14568 1
+ 395 14668
= 14678 14679
spec 14659 14550 14660
spec 14680 51 14681
subst 14607 14623 14609 14677 14682
subst 14607 14609 14599 14621 14683
refl 14603
law 14685
subst 14606 14602 14599 14684 14686
+ 14569 1
+ 5 14678
= 14688 14689
spec 22 14551 11078
spec 14690 51 14691
subst 14598 14603 14600 14687 14692
subst 14598 14600 14590 14601 14693
refl 14594
law 14695
subst 14597 14593 14590 14694 14696
+ 14570 1
+ 5 14688
= 14698 14699
spec 22 14552 11078
spec 14700 51 14701
subst 14589 14594 14591 14697 14702
subst 14589 14591 14581 14592 14703
refl 14585
law 14705
subst 14588 14584 14581 14704 14706
+ 14571 1
+ 5 14698
= 14708 14709
spec 22 14553 11078
spec 14710 51 14711
subst 14580 14585 14582 14707 14712
subst 14580 14582 14555 14583 14713
refl 14576
law 14715
subst 14579 14575 14555 14714 14716
+ 14572 1
+ 51 14708
= 14718 14719
spec 13177 14554 13178
spec 14720 51 14721
subst 14574 14576 14556 14717 14722
s 14555
= 1 14573
+ 14555 0
s 14726
+ 14572 0
s 14728
= 14729 193
add0 14555
law 14731
refl 14727
law 14733
subst 14730 14726 14555 14732 14734
addS 14555 0
law 14736
subst 14574 14727 14724 14735 14737
refl 14565
law 14739
subst 14725 14565 14724 14738 14740
= 14562 193
= 14561 1
+ 1 14540
+ 1 14744
+ 51 14745
* 287 14746
+ 5 395
+ 5 14748
+ 51 14749
* 11297 14750
= 14751 1
+ 1 14550
+ 14746 14753
+ 5 14567
+ 14750 14755
= 14756 1
+ 14745 14753
+ 51 14758
+ 14749 14755
+ 51 14760
= 14761 287
= 14760 1
+ 14744 14753
+ 1 14764
+ 14748 14755
+ 5 14766
= 14767 8
= 14766 1
+ 14540 14753
+ 1 14770
+ 395 14755
+ 5 14772
= 14773 8
+ 395 8
+ 5 14611
= 14775 14776
spec 14618 1 14619
spec 14777 14550 14778
refl 14771
law 14780
subst 14774 14770 14552 14779 14781
+ 14748 1
= 14783 14776
spec 22 14540 11078
spec 14784 14753 14785
subst 14769 14771 14553 14782 14786
refl 14765
law 14788
subst 14768 14764 14553 14787 14789
+ 14749 1
+ 5 14783
= 14791 14792
spec 22 14744 11078
spec 14793 14753 14794
subst 14763 14765 14554 14790 14795
refl 14759
law 14797
subst 14762 14758 14554 14796 14798
+ 14750 1
+ 51 14791
= 14800 14801
spec 13177 14745 13178
spec 14802 14753 14803
subst 14757 14759 14555 14799 14804
* 51 14746
* 1 14746
+ 14806 14807
* 51 14750
* 5 14750
+ 14809 14810
= 14811 1
+ 14746 14807
+ 14750 14810
= 14814 14800
= 14810 1
* 1 14745
+ 52 14817
* 5 14749
+ 11129 14819
= 14820 1
+ 1 14817
+ 5 14819
= 14823 8
= 14819 1
* 1 14744
+ 14540 14826
* 5 14748
+ 395 14828
= 14829 14611
* 5 8
+ 395 59
= 14831 14832
spec 73 1 11183
spec 14833 14540 14834
refl 14827
law 14836
subst 14830 14826 14549 14835 14837
spec 14833 14744 14834
subst 14825 14827 14550 14838 14839
refl 14822
law 14841
subst 14824 14817 14550 14840 14842
+ 1 14819
= 14820 14844
refl 14818
law 14846
subst 14845 52 1 11191 14847
subst 14821 14822 14753 14843 14848
spec 11198 14745 11199
subst 14816 14818 14753 14849 14850
refl 14813
law 14852
subst 14815 14807 14753 14851 14853
+ 1 14810
= 14811 14855
= 14809 1
* 51 14745
+ 13301 14858
* 51 14749
+ 13301 14860
= 14861 1
+ 51 14858
+ 51 14860
= 14864 287
= 14860 1
* 51 14744
+ 55 14867
* 51 14748
+ 218 14869
= 14870 1
+ 1 14867
+ 5 14869
= 14873 8
= 14869 1
* 51 14540
+ 55 14876
* 51 395
+ 218 14878
= 14879 1
+ 1 14876
+ 5 14878
= 14882 8
spec 56 14540 2222
refl 14881
law 14885
subst 14883 14876 14540 14884 14886
+ 1 14878
= 14879 14888
refl 14877
law 14890
subst 14889 55 1 11701 14891
subst 14880 14881 14744 14887 14892
spec 12598 1 12599
spec 12597 14540 14894
subst 14875 14877 14744 14893 14895
refl 14872
law 14897
subst 14874 14867 14744 14896 14898
+ 1 14869
= 14870 14900
refl 14868
law 14902
subst 14901 55 1 11701 14903
subst 14871 14872 14745 14899 14904
spec 12597 14744 14894
subst 14866 14868 14745 14905 14906
refl 14863
law 14908
subst 14865 14858 14745 14907 14909
+ 1 14860
= 14861 14911
refl 14859
law 14913
subst 14912 13301 51 13316 14914
subst 14862 14863 14746 14910 14915
spec 13323 14745 13324
subst 14857 14859 14746 14916 14917
refl 14808
law 14919
subst 14856 14806 14746 14918 14920
subst 14812 14813 14754 14854 14921
spec 11301 1 11302
spec 11300 14746 14923
subst 14752 14808 14754 14922 14924
subst 14752 14754 14555 14805 14925
* 287 14557
* 11297 14560
= 14928 11298
= 14560 1
* 287 287
* 11297 11297
= 14932 1
+ 287 14744
spec 13176 14744 13769
* 1 287
+ 13321 14936
* 51 11297
* 5 11297
+ 14938 14939
= 14940 1
+ 287 14936
+ 11297 14939
= 14943 13175
= 14939 1
+ 52 14540
+ 11129 395
+ 1 395
= 14947 14948
refl 14946
law 14950
subst 14949 52 1 11191 14951
spec 11198 1 11199
subst 14945 14946 14744 14952 14953
refl 14942
law 14955
subst 14944 14936 14744 14954 14956
+ 1 14939
= 14940 14958
= 14938 1
+ 13301 218
= 14961 1
+ 51 55
+ 51 218
= 14964 287
refl 14963
law 14966
subst 14965 55 1 11701 14967
+ 1 218
= 14961 14969
refl 13322
law 14971
subst 14970 13301 51 13316 14972
subst 14962 14963 287 14968 14973
spec 13323 1 13324
subst 14960 13322 287 14974 14975
refl 14937
law 14977
subst 14959 13321 287 14976 14978
subst 14941 14942 14934 14957 14979
spec 11300 287 14923
subst 14933 14937 14934 14980 14981
subst 14933 14934 14746 14935 14982
* 287 193
* 11297 6
= 14985 11298
refl 14984
law 14987
subst 14986 193 287 13792 14988
* 1 6
= 14560 14990
refl 14557
law 14992
subst 14991 193 287 13792 14993
subst 14930 14984 14931 14989 14994
subst 14930 14931 14746 14983 14995
refl 14927
law 14997
subst 14929 14557 14746 14996 14998
* 1 14560
= 14561 15000
refl 14558
law 15002
subst 15001 193 287 13792 15003
subst 14743 14927 14747 14999 15004
subst 14743 14747 14555 14926 15005
refl 14559
law 15007
subst 14742 14558 14555 15006 15008
subst 14564 14724 14565 14741 15009
subst 14564 14565 14556 14723 15010
subst 14563 14559 14556 15011 15008
+ 51 287
+ 51 14744
* 15013 15014
+ 51 11297
+ 51 14748
* 15016 15017
= 15018 1
+ 1 14753
+ 51 15020
+ 15014 15021
+ 5 14755
+ 51 15023
+ 15017 15024
= 15025 1
+ 14744 15021
+ 51 15027
+ 14748 15024
+ 51 15029
= 15030 287
= 15029 1
+ 14540 15021
+ 1 15033
+ 395 15024
+ 5 15035
= 15036 8
= 15035 1
+ 14540 15020
+ 51 15039
+ 395 15023
+ 51 15041
= 15042 287
= 15041 1
spec 14777 14753 14778
subst 15044 14771 14553 14782 15045
refl 15040
law 15047
subst 15043 15039 14553 15046 15048
spec 14613 15020 14620
subst 15038 15040 14581 15049 15050
refl 15034
law 15052
subst 15037 15033 14581 15051 15053
spec 14784 15021 14785
subst 15032 15034 14582 15054 15055
subst 15032 14582 14555 14583 15056
refl 15028
law 15058
subst 15031 15027 14555 15057 15059
+ 15017 1
+ 51 14783
= 15061 15062
spec 13177 14744 13178
spec 15063 15021 15064
subst 15026 15028 14556 15060 15065
* 51 15014
* 287 15014
+ 15067 15068
* 51 15017
* 11297 15017
+ 15070 15071
= 15072 1
+ 15014 15068
+ 15017 15071
= 15075 15061
= 15071 1
+ 1 14549
+ 15014 15078
+ 5 14566
+ 15017 15080
= 15081 1
+ 14744 15078
+ 51 15083
+ 14748 15080
+ 51 15085
= 15086 287
= 15085 1
+ 14540 15078
+ 1 15089
+ 395 15080
+ 5 15091
= 15092 8
spec 14777 14549 14778
refl 15090
law 15095
subst 15093 15089 14753 15094 15096
spec 14784 15078 14785
subst 15088 15090 15020 15097 15098
refl 15084
law 15100
subst 15087 15083 15020 15099 15101
spec 15063 15078 15064
subst 15082 15084 15021 15102 15103
* 1 15014
+ 15067 15105
* 5 15017
+ 15070 15107
= 15108 1
+ 15014 15105
+ 15017 15107
= 15111 15061
= 15107 1
+ 52 14826
+ 11129 14828
= 15115 1
+ 1 14826
+ 5 14828
= 15118 8
refl 15117
law 15120
subst 15119 14826 14549 14835 15121
+ 1 14828
= 15115 15123
refl 15114
law 15125
subst 15124 52 1 11191 15126
subst 15116 15117 15078 15122 15127
spec 11198 14744 11199
subst 15113 15114 15078 15128 15129
refl 15110
law 15131
subst 15112 15105 15078 15130 15132
+ 1 15107
= 15108 15134
= 15070 1
+ 13301 14867
+ 13301 14869
= 15138 1
+ 51 14867
+ 51 14869
= 15141 287
refl 15140
law 15143
subst 15142 14867 14744 14896 15144
= 15138 14900
refl 15137
law 15147
subst 15146 13301 51 13316 15148
subst 15139 15140 15014 15145 15149
spec 13323 14744 13324
subst 15136 15137 15014 15150 15151
refl 15106
law 15153
subst 15135 15067 15014 15152 15154
subst 15109 15110 15079 15133 15155
spec 11300 15014 14923
subst 15077 15106 15079 15156 15157
subst 15077 15079 15021 15104 15158
refl 15074
law 15160
subst 15076 15068 15021 15159 15161
+ 1 15071
= 15072 15163
refl 15069
law 15165
subst 15164 15067 15014 15152 15166
subst 15073 15074 15022 15162 15167
* 15016 1
+ 55 11298
= 15169 15170
spec 11301 287 11302
spec 15171 15014 15172
subst 15019 15069 15022 15168 15173
subst 15019 15022 14556 15066 15174
* 193 1
s 15176
* 15013 15177
* 15016 14546
= 15179 15169
= 14546 1
+ 14744 51
+ 14748 51
= 15183 1
+ 51 14540
+ 1 15185
spec 12630 14540 12632
+ 14540 51
+ 1 15188
+ 395 51
+ 5 15190
= 15191 8
= 14611 14948
spec 15 14540 2222
spec 15193 51 15194
refl 15189
law 15196
subst 15192 15188 15185 15195 15197
spec 14784 51 14785
subst 15184 15189 15186 15198 15199
subst 15184 15186 15014 15187 15200
s 14744
= 1 15183
+ 14744 0
s 15204
+ 14748 0
s 15206
= 15207 193
add0 14744
law 15209
refl 15205
law 15211
subst 15208 15204 14744 15210 15212
addS 14744 0
law 15214
subst 15184 15205 15202 15213 15215
refl 15182
law 15217
subst 15203 15182 15202 15216 15218
= 14546 193
= 14545 1
* 287 1
* 11297 5
= 15223 1
+ 55 14540
+ 218 395
= 15226 14948
refl 15225
law 15228
subst 15227 55 1 11701 15229
spec 11300 1 14923
subst 15224 15225 14744 15230 15231
= 14545 64
refl 15176
law 15234
subst 15233 193 287 13792 15235
subst 15221 15222 14744 15232 15236
refl 15177
law 15238
subst 15220 15176 14744 15237 15239
subst 15181 15202 15182 15219 15240
subst 15181 15182 15014 15201 15241
refl 15178
law 15243
subst 15180 15177 15014 15242 15244
* 1 14546
= 14547 15246
s 193
= 7983 1
+ 287 51
+ 11297 51
= 15251 1
+ 51 13773
+ 51 13741
= 15254 287
refl 15253
law 15256
subst 15255 13773 287 13775 15257
spec 13176 51 13769
subst 15252 15253 15013 15258 15259
s 287
= 1 15251
+ 287 0
s 15263
+ 11297 0
s 15265
= 15266 193
add0 287
law 15268
refl 15264
law 15270
subst 15267 15263 287 15269 15271
addS 287 0
law 15273
subst 15252 15264 15261 15272 15274
refl 15250
law 15276
subst 15262 15250 15261 15275 15277
= 7983 193
refl 15248
law 15280
subst 15279 193 287 13792 15281
subst 15249 15261 15250 15278 15282
subst 15249 15250 15013 15260 15283
* 15248 15177
refl 15285
law 15286
subst 15247 15248 15013 15284 15287
subst 14548 15178 15015 15245 15288
subst 14548 15015 14556 15175 15289
subst 14548 14556 14559 15012 15290
subst 14543 193 5 14544 15291
mp 14536 14537 15292
intro 15293
mp 14533 2222 15294
intro 15295
gen 15296
mp 196 14526 15297
intro 15298
dne 15299
intro 15300
gen 15301
mp 403 14524 15302
intro 15303
spec 198 1 2222
= 0 1
imp 15306 89
imp 300 15307
spec 189 0 2222
spec 15308 1 15309
mp 300 15310 2222
subst 9892 1 0 2222 10014
mp 15306 15311 15312
intro 15313
mp 192 15305 15314
intro 15315
gen 15316
mp 394 15304 15317
intro 15318
imp 381 89
all 15320
= 9677 17
imp 15322 89
all 15323
imp 15324 89
imp 15325 89
imp 672 15326
imp 15327 89
imp 15328 89
all 15329
imp 15330 89
* 193 5
spec 371 15332 2222
spec 15331 17 15333
imp 680 89
all 15335
imp 15336 89
spec 15335 1 2222
imp 9684 680
* 437 1
+ 15340 5
= 15341 568
imp 15342 89
all 15343
imp 15344 89
imp 15345 89
imp 4910 15346
imp 15347 89
imp 15348 4919
all 15349
= 374 575
imp 15351 89
all 15352
imp 15353 89
imp 15354 89
imp 242 15355
imp 15356 89
= 575 244
imp 15358 89
all 15359
imp 15360 89
imp 15361 89
imp 242 15362
imp 15363 89
imp 15357 15364
all 15365
all 15366
spec 385 112 2222
spec 15367 17 15368
spec 15350 5 15369
spec 15339 1 15370
mp 381 15371 2222
mp 251 15338 15372
intro 15373
mp 15337 2222 15374
intro 15375
gen 15376
mp 15321 15334 15377
intro 15378
dne 15379
gen 15380
gen 15381
gen 15382
mp 392 15319 15383
intro 15384
mp 380 2222 9823
intro 15386
dne 15387
mp 242 2222 15388
mp 378 2222 2222
intro 15390
intro 15391
mp 380 2222 15392
intro 15393
dne 15394
spec 520 1 2222
= 420 1
= 1 9836
subst 15398 374 127 2222 9847
subst 15397 374 244 9848 15399
mp 245 15396 15400
intro 15401
mp 522 2222 15402
intro 15403
gen 15404
mp 377 15395 15405
intro 15406
dne 15407
mp 248 15389 15408
intro 15409
intro 15410
gen 15411
gen 15412
gen 15413
gen 15414
mp 386 15385 15415
intro 15416
= 360 168
imp 15418 89
all 15419
imp 15420 89
imp 15421 89
imp 358 15422
imp 15423 89
imp 15424 89
all 15425
imp 15426 89
imp 370 15427
all 15428
= 7 168
imp 15430 89
all 15431
imp 15432 89
+ 14527 5
= 15434 0
imp 15435 89
all 15436
imp 15437 89
imp 15438 89
imp 15433 15439
imp 15440 89
imp 15441 89
all 15442
imp 15443 89
ind 370
+ 58 0
= 15446 0
imp 15447 89
all 15448
imp 15449 89
imp 15450 89
imp 291 15451
imp 15452 89
spec 15442 0 2222
mp 291 2222 13706
* 193 0
+ 15456 0
= 15457 0
spec 15448 0 2222
* 6 0
+ 15460 0
= 15461 1
mul0 193
law 15463
add0 15456
law 15465
subst 15462 15456 0 15464 15466
mp 15458 15459 15467
intro 15468
mp 15450 15455 15469
intro 15470
mp 15453 15454 15471
intro 15472
mp 15444 15445 15473
+ 627 5
= 15475 354
imp 15476 89
all 15477
imp 15478 89
imp 15479 89
imp 12799 15480
imp 15481 89
imp 15482 89
all 15483
imp 15484 89
mp 364 2222 2222
intro 15486
intro 15487
mp 366 2222 15488
intro 15489
dne 15490
+ 9888 5
= 15492 617
imp 15493 89
all 15494
imp 15495 89
imp 15496 89
imp 12890 15497
imp 15498 89
imp 15499 89
all 15500
imp 15501 89
= 6 354
imp 15503 89
= 7736 617
imp 15505 89
all 15506
imp 15507 89
+ 627 168
= 15509 354
imp 15510 89
all 15511
imp 15512 89
imp 15513 89
imp 15508 15514
imp 15515 89
spec 15500 6 2222
imp 13740 89
= 7741 5
imp 15519 89
all 15520
imp 15521 89
imp 15518 15522
imp 7783 15523
spec 210 6 2222
spec 15524 354 15525
mp 9050 15526 2222
mp 15504 15527 2222
mp 15508 2222 15528
+ 359 6
= 15530 168
spec 15511 1 2222
+ 624 168
= 15533 1
s 360
s 9870
= 15536 193
refl 15535
law 15538
subst 15537 360 17 2222 15539
addS 359 5
law 15541
subst 15534 15535 168 15540 15542
mp 15531 15532 15543
intro 15544
mp 15513 15529 15545
intro 15546
mp 15516 15517 15547
intro 15548
mp 15502 2222 15549
intro 15550
+ 627 0
= 15552 354
imp 15553 89
all 15554
imp 15555 89
imp 15556 89
imp 10647 15557
imp 15558 89
spec 15500 0 2222
spec 291 112 2222
mp 10647 2222 15561
* 354 193
+ 15563 0
= 15564 168
spec 15554 193 2222
+ 10319 0
= 15567 1
+ 359 354
= 10160 1
+ 64 1
+ 64 168
= 15571 15572
= 1 617
= 1 168
refl 6
law 15576
subst 15575 6 354 2222 15577
refl 354
law 15579
subst 15574 354 6 15578 15580
+ 58 6
refl 15582
law 15583
subst 15573 6 354 15581 15584
subst 15570 15530 168 15543 15585
mulS 354 1
law 15587
add0 15563
law 15589
subst 15568 15563 15569 15588 15590
subst 15568 15569 168 15586 15591
mp 15565 15566 15592
intro 15593
mp 15556 15562 15594
intro 15595
mp 15559 15560 15596
intro 15597
mp 15502 2222 15598
intro 15599
mp 15504 15551 15600
intro 15601
dne 15602
mp 15502 2222 15603
intro 15604
gen 15605
mp 363 15491 15606
intro 15607
dne 15608
intro 15609
mp 366 2222 10049
intro 15611
dne 15612
mp 358 15610 15613
mp 15485 2222 15614
intro 15615
gen 15616
mp 369 2222 15617
intro 15618
dne 15619
intro 15620
gen 15621
mp 15429 15474 15622
gen 15623
mp 372 15417 15624
intro 15625
= 8 354
imp 15627 89
all 15628
imp 15629 89
imp 15630 339
imp 300 15631
all 15632
imp 15633 343
imp 15634 89
imp 15635 89
imp 300 15636
imp 15637 89
imp 15638 89
all 15639
imp 15640 89
imp 351 15641
all 15642
= 8 0
imp 15644 89
all 15645
imp 15646 89
imp 15647 339
imp 300 15648
all 15649
imp 15650 200
imp 15651 89
imp 15652 89
imp 300 15653
imp 15654 89
imp 15655 89
all 15656
imp 15657 89
ind 351
= 59 168
imp 15660 89
all 15661
imp 15662 89
imp 15647 15663
imp 300 15664
all 15665
imp 102 89
imp 15666 15667
imp 15668 89
imp 15669 89
imp 291 15670
imp 15671 89
spec 15656 193 2222
= 287 0
imp 15674 89
all 15675
imp 15676 89
spec 181 0 2222
imp 108 300
imp 296 15679
all 15680
spec 125 51 2222
spec 15681 1 15682
spec 15680 0 15683
mp 300 15684 2222
mp 15647 15685 2222
mp 15677 15678 15686
intro 15687
dne 15688
intro 15689
intro 15690
gen 15691
mp 15666 2222 15692
mp 102 15693 9659
intro 15694
mp 15669 15455 15695
intro 15696
mp 15672 15673 15697
intro 15698
mp 15658 15659 15699
= 8 617
imp 15701 89
all 15702
imp 15703 89
imp 15704 339
imp 300 15705
all 15706
imp 691 89
imp 15707 15708
imp 15709 89
imp 15710 89
imp 300 15711
imp 15712 89
imp 15713 89
all 15714
imp 15715 89
* 5 168
= 287 15717
imp 15718 89
all 15719
imp 15720 89
* 17 354
= 59 15722
imp 15723 89
all 15724
imp 15725 89
imp 15630 15726
imp 300 15727
all 15728
= 113 15717
imp 15730 89
all 15731
imp 15732 89
imp 15733 89
imp 15729 15734
imp 15735 89
imp 15736 89
imp 15721 15737
imp 15738 89
spec 15714 14990 2222
= 287 168
imp 15741 89
all 15742
imp 15743 89
spec 307 1 2222
spec 306 6 15745
mp 300 15746 2222
spec 291 5 2222
mp 15744 15747 15748
mp 15721 2222 15749
imp 15575 89
= 70 112
imp 15752 89
all 15753
imp 15754 89
= 70 148
imp 15756 89
all 15757
imp 15758 89
imp 15755 15759
spec 320 1 2222
spec 319 5 15761
spec 15760 168 15762
imp 419 472
imp 300 15764
spec 15765 1 2222
mp 300 15766 2222
spec 322 17 13009
spec 209 168 10425
mp 15630 15769 2222
mp 15751 15770 2222
mp 358 15768 15771
mp 335 15767 15772
mp 339 15763 15773
mp 15726 2222 15774
intro 15775
= 64 15717
spec 15724 5 2222
= 13130 15722
subst 9892 1 168 2222 10014
* 1 354
= 359 15781
spec 66 168 2222
spec 15782 5 15783
subst 15779 168 1 15780 15784
mp 15777 15778 15785
intro 15786
mp 15726 2222 15787
intro 15788
mp 15751 15776 15789
intro 15790
dne 15791
intro 15792
intro 15793
gen 15794
mp 15729 2222 15795
= 8 15717
imp 15797 89
all 15798
imp 15799 89
spec 8844 1 8845
spec 10588 14990 15801
mp 121 15802 2222
spec 330 1 2222
spec 329 6 15804
mp 15744 15805 15748
mp 15800 15803 15806
mp 15733 15796 15807
intro 15808
mp 15736 15750 15809
intro 15810
mp 15739 15740 15811
intro 15812
intro 15813
mp 121 2222 2222
intro 15815
intro 15816
mp 344 2222 15817
intro 15818
dne 15819
mp 121 15814 15820
intro 15821
mp 342 2222 2222
intro 15823
intro 15824
mp 344 2222 15825
intro 15826
dne 15827
mp 342 15822 15828
intro 15829
mp 345 2222 2222
intro 15831
intro 15832
mp 347 2222 15833
intro 15834
dne 15835
mp 345 15830 15836
intro 15837
mp 347 2222 9007
intro 15839
dne 15840
mp 300 15838 15841
intro 15842
mp 348 15843 2222
mp 15716 2222 15844
intro 15845
gen 15846
mp 350 2222 15847
intro 15848
dne 15849
intro 15850
gen 15851
mp 15643 15700 15852
gen 15853
mp 353 15626 15854
intro 15855
+ 11132 1
= 15857 69
imp 15858 89
all 15859
imp 15860 89
= 25 11132
imp 15862 89
all 15863
imp 15864 89
= 113 11982
imp 15866 89
all 15867
imp 15868 89
+ 11982 1
= 15870 5
imp 15871 89
all 15872
imp 15873 89
imp 15874 121
imp 15869 15875
spec 10589 11129 10590
spec 15876 59 15877
= 5 11129
spec 10432 11129 10433
= 1 11132
refl 11129
law 15882
subst 15881 11129 5 11155 15883
mp 15879 15880 15884
mp 15865 15878 15885
= 15870 148
imp 15887 89
all 15888
imp 15889 89
imp 300 15890
imp 12821 15891
= 147 11993
imp 15893 89
all 15894
imp 15895 89
imp 108 15896
imp 10639 15897
all 15898
= 1999 112
imp 15900 89
all 15901
imp 15902 89
* 420 17
+ 15904 1
= 15905 148
imp 15906 89
all 15907
imp 15908 89
imp 108 15909
imp 15903 15910
all 15911
all 15912
spec 157 5 2222
spec 15913 5 15914
spec 15899 51 15915
spec 15892 1 15916
mp 9042 15917 9044
mp 300 15918 2222
mp 15861 15886 15919
intro 15920
gen 15921
gen 15922
mp 331 15856 15923
intro 15924
+ 13743 1
= 15926 13741
imp 15927 89
all 15928
imp 15929 89
= 11860 18
imp 15931 89
all 15932
imp 15933 89
imp 15934 10586
all 15935
spec 166 5 2222
spec 15936 1 15937
spec 164 51 15938
= 169 13741
imp 15940 89
all 15941
imp 15942 89
= 15926 168
imp 15944 89
all 15945
imp 15946 89
+ 12145 1
= 15948 354
imp 15949 89
all 15950
imp 15951 89
= 15948 5
imp 15953 89
all 15954
imp 15955 89
imp 7783 15956
imp 15952 15957
+ 11310 1
= 15959 17
imp 15960 89
all 15961
imp 15962 89
= 15959 5
imp 15964 89
all 15965
imp 15966 89
imp 108 15967
imp 15963 15968
all 15969
spec 125 13741 2222
spec 15970 6 15971
spec 15958 13773 15972
= 13741 6
imp 13745 15956
spec 110 13741 2222
spec 15975 6 15976
subst 15575 6 11297 13762 15577
subst 13745 11297 6 15978 13742
mp 15974 15977 15979
mp 15947 15973 15980
= 7 13741
imp 15982 89
all 15983
imp 15984 89
= 721 168
imp 15986 89
all 15987
imp 15988 89
imp 186 7783
imp 15989 15990
spec 9105 193 9106
spec 15991 13773 15992
mp 173 15993 2222
= 193 13773
imp 13772 186
spec 110 193 2222
spec 15996 13773 15997
subst 13776 13773 287 13775 13790
subst 13772 287 13773 15999 13792
mp 15995 15998 16000
mp 15985 15994 16001
mp 15943 15981 16002
mp 15930 15939 16003
intro 16004
gen 16005
gen 16006
mp 324 15925 16007
intro 16008
= 11642 404
imp 16010 89
all 16011
imp 16012 89
* 112 64
= 16014 69
spec 16011 64 2222
* 127 11793
= 16017 1
* 309 5
* 11993 17
= 16020 13130
refl 16019
law 16022
subst 16021 309 17 2222 16023
= 1 16020
spec 12502 1 12503
spec 12028 5 16026
subst 16025 16019 16014 16027 16023
subst 16018 16019 69 16024 16028
mp 16015 16016 16029
intro 16030
mp 16013 2222 16031
intro 16032
gen 16033
mp 312 2222 16034
intro 16035
dne 16036
intro 16037
gen 16038
gen 16039
gen 16040
mp 321 16009 16041
intro 16042
+ 13301 1
= 16044 69
imp 16045 89
all 16046
imp 16047 89
= 287 13301
imp 16049 89
all 16050
imp 16051 89
= 16044 5
imp 16053 89
all 16054
imp 16055 89
imp 16056 300
imp 16052 16057
spec 15681 13301 15682
spec 16058 59 16059
= 51 13301
= 51 1
imp 16062 300
spec 110 51 2222
spec 16063 13301 16064
= 1 13301
refl 13301
law 16067
subst 16066 13301 51 13316 16068
mp 16061 16065 16069
mp 16052 16060 16070
= 16044 148
imp 16072 89
all 16073
imp 16074 89
imp 300 16075
imp 549 16076
= 10658 11993
imp 16078 89
all 16079
imp 16080 89
imp 108 16081
imp 415 16082
all 16083
spec 10673 5 10674
spec 16084 51 16085
spec 16077 1 16086
mp 296 16087 2222
mp 300 16088 2222
mp 16048 16071 16089
intro 16090
intro 16091
gen 16092
gen 16093
mp 308 16043 16094
intro 16095
imp 97 291
spec 175 0 2222
spec 16097 1 16098
mp 97 16099 12781
gen 16100
mp 292 16096 16101
intro 16102
= 51 225
imp 16104 89
all 16105
imp 16106 89
imp 16107 89
imp 223 16108
imp 16109 89
= 51 244
imp 16111 89
all 16112
imp 16113 89
imp 16114 89
imp 242 16115
imp 16116 89
= 51 263
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
imp 261 16122
imp 16123 89
imp 16117 16124
imp 236 16125
all 16126
all 16127
imp 16110 89
imp 16128 16129
imp 16130 89
imp 16131 89
imp 16110 16132
imp 16133 89
imp 16134 89
all 16135
imp 16136 89
spec 284 51 2222
s 13301
= 217 16139
imp 16140 89
all 16141
imp 16142 89
* 1 16139
+ 16144 51
= 51 16145
imp 16146 89
all 16147
imp 16148 89
imp 16149 89
imp 16143 16150
imp 16151 89
* 168 51
s 16153
= 7 16154
imp 16155 89
all 16156
imp 16157 89
* 1 16154
+ 16159 5
= 51 16160
imp 16161 89
all 16162
imp 16163 89
imp 16164 89
imp 16158 16165
imp 16166 89
* 255 51
s 16168
= 254 16169
imp 16170 89
all 16171
imp 16172 89
* 1 16169
+ 16174 252
= 51 16175
imp 16176 89
all 16177
imp 16178 89
imp 16179 89
imp 16173 16180
imp 16181 89
imp 16167 16182
imp 236 16183
all 16184
all 16185
imp 16152 89
imp 16186 16187
imp 16188 89
imp 16189 89
imp 16152 16190
imp 16191 89
spec 16135 51 2222
+ 216 0
= 16194 16139
spec 16141 0 2222
= 16194 1
+ 51 51
= 1 16139
= 16139 1
= 1 16198
= 16198 1
+ 51 0
s 16203
= 16204 193
add0 51
law 16206
refl 16204
law 16208
subst 16205 16203 51 16207 16209
addS 51 0
law 16211
subst 16202 16204 216 16210 16212
refl 16198
law 16214
subst 16201 16198 216 16213 16215
= 16139 193
refl 16139
law 16218
subst 16217 13301 51 13316 16219
subst 16200 216 16198 16216 16220
subst 16199 16139 16198 16221 16219
+ 16198 0
add0 16198
law 16224
= 16194 13778
refl 16194
law 16227
subst 16226 216 16198 16216 16228
subst 16197 16223 16198 16225 16229
subst 16197 16198 16139 16222 16230
mp 16195 16196 16231
intro 16232
mp 16143 2222 16233
* 0 16139
+ 16235 51
= 51 16236
spec 16147 0 2222
= 1 16236
= 16236 1
+ 0 51
spec 3 51 2222
= 16236 13773
= 16235 1
* 0 16198
spec 49 16198 2222
= 16235 48
refl 16235
law 16248
subst 16247 16139 16198 16221 16249
subst 16244 16245 0 16246 16250
refl 16236
law 16252
subst 16243 16235 0 16251 16253
subst 16240 16241 51 16242 16254
subst 16239 16236 51 16255 16253
mp 16237 16238 16256
intro 16257
mp 16149 16234 16258
intro 16259
mp 16152 2222 16260
mp 16186 2222 9118
mp 16152 16262 16260
intro 16263
mp 16189 16261 16264
intro 16265
mp 16192 16193 16266
intro 16267
mp 16137 16138 16268
intro 16269
mp 286 16103 16270
intro 16271
spec 9105 1 9106
spec 12775 5 16273
spec 7964 1 7965
mp 108 16275 2222
mp 187 16276 2222
mp 186 16274 16277
mp 204 16278 2222
mp 9087 9088 16279
intro 16280
dne 16281
intro 16282
intro 16283
gen 16284
gen 16285
mp 215 16272 16286
intro 16287
mp 192 15305 2222
= 618 112
imp 16290 89
all 16291
imp 16292 89
spec 16291 1 2222
+ 617 5
= 16295 1
= 1 133
refl 135
law 16298
subst 16297 135 17 2222 16299
subst 10946 17 135 16300 10953
= 16295 128
+ 51 8851
+ 112 193
+ 127 6
= 1 16305
= 16305 1
+ 112 287
+ 127 11297
= 16309 1
+ 51 113
+ 51 1378
= 16312 287
spec 11535 1 11536
refl 16311
law 16315
subst 16313 113 8851 16314 16316
+ 127 287
+ 51 128
= 16318 16319
spec 11547 51 11548
spec 16320 1 16321
subst 16310 16311 16303 16317 16322
= 16305 128
refl 16304
law 16325
subst 16324 193 287 13792 16326
subst 16307 16308 16303 16323 16327
subst 16306 16304 16303 16328 16326
+ 11937 1
+ 11278 5
= 16331 1
+ 11278 1
= 16333 16319
spec 13177 112 13178
spec 16334 1 16335
subst 16332 16311 16303 16317 16336
= 16295 13
refl 721
law 16339
subst 16338 354 11937 12163 16340
subst 16296 16330 16303 16337 16341
subst 16296 16303 16304 16329 16342
subst 16302 193 5 14544 16343
subst 16296 135 17 16301 16344
mp 12770 16294 16345
intro 16346
mp 16293 2222 16347
intro 16348
gen 16349
mp 196 16289 16350
intro 16351
dne 16352
mp 12773 2222 16353
intro 16354
= 112 1
= 112 113
= 1 12149
refl 13748
law 16359
subst 16358 13748 17 14161 16360
subst 16357 0 1 15312 16361
subst 16356 25 5 2222 16362
mp 37 2222 16363
intro 16364
dne 16365
mp 12773 2222 16366
intro 16367
mp 192 16355 16368
intro 16369
dne 16370
mp 12773 2222 16371
intro 16372
gen 16373
mp 107 2222 16374
intro 16375
dne 16376
intro 16377
intro 16378
gen 16379
gen 16380
mp 211 16288 16381
intro 16382
imp 186 89
= 8 168
imp 16385 89
all 16386
imp 16387 89
imp 16384 16388
all 16389
imp 206 16390
all 16391
imp 97 89
imp 16393 15647
all 16394
ind 206
mp 97 2222 12781
intro 16397
dne 16398
intro 16399
gen 16400
mp 16395 16396 16401
= 25 354
imp 16403 89
all 16404
imp 16405 89
spec 175 1 2222
spec 174 17 16407
imp 15708 419
spec 16409 1 2222
= 618 6
imp 16411 89
all 16412
imp 16413 89
imp 691 16414
spec 175 17 2222
spec 16415 1 16416
mp 121 16417 2222
subst 9102 193 5 14544 16418
mp 12773 2222 16419
intro 16420
mp 343 16410 16421
mp 335 16408 16422
subst 15704 193 5 14544 16423
mp 16406 2222 16424
intro 16425
gen 16426
mp 196 16289 16427
intro 16428
dne 16429
mp 16388 2222 16430
intro 16431
spec 97 6 2222
subst 15630 0 1 15312 16433
mp 16388 2222 16434
intro 16435
mp 192 16432 16436
intro 16437
dne 16438
intro 16439
gen 16440
intro 16441
gen 16442
mp 16392 16402 16443
mp 207 16383 16444
intro 16445
= 193 0
imp 16447 89
= 6 193
imp 16449 89
all 16450
imp 16451 89
imp 16448 16452
imp 198 16453
all 16454
= 0 0
imp 16456 89
= 0 193
imp 16458 89
all 16459
imp 16460 89
imp 16457 16461
ind 198
refl 0
law 16464
mp 16456 2222 16465
intro 16466
dne 16467
intro 16468
mp 16462 16463 16469
= 193 193
spec 16450 1 2222
refl 193
law 16473
mp 16471 16472 16474
intro 16475
intro 16476
intro 16477
gen 16478
mp 16455 16470 16479
mp 199 16446 16480
intro 16481
mp 186 16274 2222
spec 110 1 2222
spec 109 5 16484
subst 7999 5 1 2222 8001
mp 9892 16485 16486
mp 204 16483 16487
mp 9087 9088 16488
intro 16489
intro 16490
gen 16491
gen 16492
mp 190 16482 16493
intro 16494
nz 1
law 16496
+ 5 193
= 16498 13746
+ 1 6
= 16500 13778
= 6 0
imp 16501 16502
+ 1 168
= 16504 13
= 168 5
imp 16505 16506
all 16507
spec 46 193 2222
spec 16508 0 16509
spec 16503 5 16510
+ 17 6
= 16512 1
= 1 13748
refl 13746
law 16515
subst 16514 13746 5 13752 16516
subst 13724 5 13746 16517 2222
+ 17 11297
= 16519 1
+ 17 287
= 16521 13734
spec 11388 51 11389
spec 16522 1 16523
subst 16520 12629 13721 13732 16524
= 16512 25
refl 16498
law 16527
subst 16526 193 287 13792 16528
subst 16513 12628 13721 16525 16529
subst 16513 13721 7 13767 16530
subst 16513 7 13746 16518 16531
mp 16499 16511 16532
mp 16447 16497 16533
mp 89 2222 16534
intro 16535
gen 16536
mp 179 2222 16537
intro 16538
dne 16539
intro 16540
gen 16541
mp 182 16495 16542
intro 16543
spec 15987 1 2222
+ 354 5
= 16546 193
= 1 135
refl 25
law 16549
subst 16548 25 5 2222 16550
subst 7999 5 25 16551 8001
= 16546 1
+ 51 42
s 25
s 135
= 1 16556
= 16556 1
+ 42 51
+ 5 112
+ 16560 51
= 16561 1
+ 1 13725
spec 12630 17 12632
+ 1 13743
+ 5 12145
= 16566 8
refl 16565
law 16568
subst 16567 13743 13725 14156 16569
+ 16560 1
= 16571 11386
spec 22 17 11078
spec 16572 51 16573
subst 16562 16565 16563 16570 16574
subst 16562 16563 16554 16564 16575
s 42
= 1 16561
+ 42 0
s 16579
+ 16560 0
s 16581
= 16582 193
add0 42
law 16584
refl 16580
law 16586
subst 16583 16579 42 16585 16587
addS 42 0
law 16589
subst 16562 16580 16577 16588 16590
refl 16559
law 16592
subst 16578 16559 16577 16591 16593
= 16556 193
spec 8852 1 8853
refl 16555
law 16597
subst 16595 25 42 16596 16598
subst 16558 16577 16559 16594 16599
subst 16558 16559 16554 16576 16600
subst 16557 16555 16554 16601 16598
+ 11937 5
= 16603 1
+ 51 135
= 16605 287
refl 13734
law 16607
subst 16606 25 42 16596 16608
= 16330 16311
spec 13177 17 13178
spec 16610 1 16611
subst 16604 13734 16554 16609 16612
= 16546 13
refl 169
law 16615
subst 16614 168 13725 14171 16616
subst 16553 13733 16554 16613 16617
subst 16553 16554 16555 16602 16618
subst 16547 25 5 16552 16619
mp 170 16545 16620
intro 16621
mp 15989 2222 16622
intro 16623
gen 16624
mp 107 2222 16625
intro 16626
dne 16627
intro 16628
gen 16629
gen 16630
mp 176 16544 16631
intro 16632
spec 130 1 2222
+ 113 5
= 16635 18
= 11860 113
= 1378 112
imp 16637 16638
= 8519 8
= 8518 5
imp 16640 16641
all 16642
spec 40 113 2222
spec 16643 17 16644
spec 16639 5 16645
+ 1378 17
= 16647 1
+ 1 16560
+ 133 5
= 1 16650
= 16650 1
+ 17 127
+ 16653 5
= 16654 1
+ 5 8851
spec 32 112 11404
+ 17 1378
= 16658 25
refl 11386
law 16660
subst 16659 113 8851 16314 16661
+ 16653 1
+ 17 128
= 16663 16664
spec 11035 112 11036
spec 16665 1 16666
subst 16655 11386 16656 16662 16667
subst 16655 16656 16649 16657 16668
= 16650 13
spec 11535 5 11536
refl 159
law 16672
subst 16670 135 16560 16671 16673
subst 16652 16571 16649 16669 16674
subst 16651 159 16649 16675 16673
+ 8851 5
+ 5 127
+ 16678 17
= 16679 1
+ 1 135
+ 5 133
= 16682 8
refl 16681
law 16684
subst 16683 135 16560 16671 16685
+ 16678 1
= 16687 11556
spec 22 112 11078
spec 16688 5 16689
subst 16680 16681 16649 16686 16690
= 16647 42
refl 16635
law 16693
subst 16692 113 8851 16314 16694
subst 16648 16677 16649 16691 16695
subst 16648 16649 159 16676 16696
subst 16648 159 18 2222 16697
mp 16636 16646 16698
mp 114 16634 16699
intro 16700
mp 132 2222 16701
intro 16702
gen 16703
mp 162 2222 16704
intro 16705
dne 16706
intro 16707
gen 16708
gen 16709
gen 16710
mp 167 16633 16711
intro 16712
* 420 112
+ 16714 1
= 16715 146
imp 16716 89
all 16717
imp 16718 89
* 568 127
+ 16720 1
= 16721 16714
imp 16722 89
all 16723
imp 16724 89
+ 11770 11642
+ 16714 16726
= 16727 146
spec 16723 16726 2222
+ 11794 64
+ 16720 16730
= 16731 12286
= 1 10915
refl 531
law 16734
subst 16733 531 127 2222 16735
subst 9838 127 531 16736 9840
* 10915 5
+ 11794 16738
+ 16720 16739
* 10915 1
= 16740 16741
= 1 1378
refl 113
law 16744
subst 16743 113 17 2222 16745
subst 10946 17 113 16746 10953
= 16740 1
+ 11770 11908
+ 10959 16749
+ 64 16750
* 531 113
* 10915 1378
= 1 16753
= 16753 1
+ 5 420
* 16756 8851
+ 17 568
* 16758 16678
= 16759 1
+ 64 11770
+ 10959 11908
+ 16761 16762
+ 11793 11794
* 127 568
+ 10978 16765
+ 16764 16766
= 16767 1
+ 11770 16762
+ 64 16769
+ 11794 16766
+ 11793 16771
= 16772 11812
+ 11794 11005
+ 10978 13162
= 16774 16775
spec 14215 10959 14216
spec 16776 11908 16777
refl 16770
law 16779
subst 16773 16769 16750 16778 16780
+ 16764 1
+ 11793 13162
= 16782 16783
spec 11928 11770 11929
spec 16784 16762 16785
subst 16768 16770 16751 16781 16786
* 5 8851
* 420 8851
+ 16788 16789
* 17 16678
* 568 16678
+ 16791 16792
= 16793 1
+ 16761 16789
+ 16764 16792
= 16796 16782
= 16792 1
+ 11294 16714
+ 11615 16720
= 16800 1
+ 10959 16714
+ 10978 16720
= 16803 11005
spec 11622 112 11623
refl 16802
law 16806
subst 16804 16714 11908 16805 16807
+ 1 16720
= 16800 16809
refl 16799
law 16811
subst 16810 11294 10959 11624 16812
subst 16801 16802 16762 16808 16813
* 568 8
+ 11615 11621
= 16815 16816
* 575 8
* 575 5
+ 16819 14359
= 16818 16820
all 16821
spec 74 420 2222
spec 16822 1 16823
spec 16817 112 16824
subst 16798 16799 16762 16814 16825
refl 16795
law 16827
subst 16797 16789 16762 16826 16828
+ 1 16792
= 16793 16830
= 16791 1
+ 59 11770
+ 69 11794
= 16834 14035
refl 16833
law 16836
subst 16835 59 64 13221 16837
spec 11146 1 11147
spec 72 112 16839
subst 16832 16833 16761 16838 16840
refl 16790
law 16842
subst 16831 16788 16761 16841 16843
subst 16794 16795 16763 16829 16844
* 16758 1
+ 70 11621
= 16846 16847
* 135 1
+ 309 59
= 16849 16850
all 16851
spec 80 5 2222
spec 16852 420 16853
spec 16848 8851 16854
subst 16760 16790 16763 16845 16855
subst 16760 16763 16751 16787 16856
* 16756 113
* 16758 1378
= 16859 16846
refl 16858
law 16861
subst 16860 113 8851 16314 16862
* 1 1378
= 16753 16864
spec 11240 5 11241
refl 16752
law 16867
subst 16865 531 16756 16866 16868
subst 16755 16858 16757 16863 16869
subst 16755 16757 16751 16857 16870
subst 16754 16752 16751 16871 16868
+ 10959 11770
+ 64 16873
+ 11908 16874
+ 10978 11794
+ 11793 16876
+ 16765 16877
= 16878 1
+ 11908 16873
+ 64 16880
+ 16765 16876
+ 11793 16882
= 16883 11812
= 16882 1
+ 11908 11770
+ 10959 16886
+ 16765 11794
+ 10978 16888
= 16889 11005
+ 16765 1
+ 1 16765
= 16891 16892
spec 15 11908 2222
spec 16893 11770 16894
refl 16887
law 16896
subst 16890 16886 16749 16895 16897
+ 16765 11005
+ 10978 16891
= 16899 16900
* 420 575
+ 16902 8
+ 16902 1
+ 5 16904
= 16903 16905
all 16906
spec 34 11908 2222
spec 16907 10959 16908
spec 16901 11770 16909
subst 16885 16887 16750 16898 16910
refl 16881
law 16912
subst 16884 16880 16750 16911 16913
+ 16765 11812
+ 11793 16891
= 16915 16916
spec 16907 64 16908
spec 16917 16873 16918
subst 16879 16881 16751 16914 16919
* 531 1
+ 11770 16921
+ 11908 16922
+ 16765 16739
= 16924 16891
= 16739 1
+ 64 10959
+ 11770 16927
+ 11793 10978
+ 11794 16929
= 16930 1
+ 11770 10959
+ 64 16932
+ 11794 10978
+ 11793 16934
= 16935 11812
spec 14036 10959 14037
refl 16933
law 16938
subst 16936 16932 16873 16937 16939
+ 11794 11812
= 16941 16783
spec 14215 64 14216
spec 16942 10959 16943
subst 16931 16933 16874 16940 16944
= 16739 13162
= 16738 1
* 16756 1
* 16758 5
= 16949 1
+ 59 11294
+ 69 11615
= 16952 1
+ 64 11294
+ 11793 11615
= 16955 11812
refl 16954
law 16957
subst 16956 11294 10959 11624 16958
= 16952 11628
refl 16951
law 16961
subst 16960 59 64 13221 16962
subst 16953 16954 16927 16959 16963
spec 16848 1 16854
subst 16950 16951 16927 16964 16965
= 16738 64
refl 16921
law 16968
subst 16967 531 16756 16866 16969
subst 16947 16948 16927 16966 16970
refl 16922
law 16972
subst 16946 16921 16927 16971 16973
subst 16926 16928 16874 16945 16974
refl 16923
law 16976
subst 16925 16922 16874 16975 16977
+ 1 16739
= 16740 16979
+ 16714 16922
refl 16981
law 16982
subst 16980 16714 11908 16805 16983
subst 16748 16923 16875 16978 16984
subst 16748 16875 16751 16920 16985
subst 16748 16751 16752 16872 16986
subst 16742 113 17 16747 16987
subst 16732 531 127 16737 16988
mp 16728 16729 16989
intro 16990
mp 16725 2222 16991
intro 16992
gen 16993
mp 116 2222 16994
intro 16995
dne 16996
mp 16719 2222 16997
intro 16998
gen 16999
mp 131 2222 17000
intro 17001
dne 17002
intro 17003
intro 17004
gen 17005
gen 17006
gen 17007
gen 17008
mp 158 16713 17009
intro 17010
+ 420 112
+ 17012 1
= 17013 133
imp 17014 89
all 17015
imp 17016 89
+ 568 127
+ 17018 1
= 17019 17012
imp 17020 89
all 17021
imp 17022 89
+ 17012 8
= 17024 133
spec 17021 8 2222
+ 17018 18
= 17027 8851
+ 10915 1
= 17027 17029
= 17027 1
+ 112 420
+ 5 17032
+ 1 17033
+ 531 113
+ 10915 1378
= 1 17036
= 17036 1
+ 16756 8851
+ 16758 16678
= 17040 1
+ 1 17032
+ 5 17042
spec 32 17032 11404
+ 420 8851
+ 5 17045
+ 568 16678
+ 17 17047
= 17048 25
= 17047 1
+ 1 17012
+ 5 17018
= 17052 8
spec 11240 112 11241
refl 17051
law 17055
subst 17053 17012 17032 17054 17056
+ 568 8
+ 5 8579
= 17058 17059
+ 575 8
+ 5 1519
= 17061 17062
all 17063
spec 34 420 2222
spec 17064 1 17065
spec 17060 112 17066
subst 17050 17051 17042 17057 17067
refl 17046
law 17069
subst 17049 17045 17042 17068 17070
+ 16758 1
+ 17 8579
= 17072 17073
spec 11035 420 11036
spec 17074 8851 17075
subst 17041 17046 17043 17071 17076
subst 17041 17043 17034 17044 17077
+ 16756 113
+ 16758 1378
= 17080 17072
refl 17079
law 17082
subst 17081 113 8851 16314 17083
+ 1 1378
= 17036 17085
refl 17035
law 17087
subst 17086 531 16756 16866 17088
subst 17038 17079 17039 17084 17089
subst 17038 17039 17034 17078 17090
subst 17037 17035 17034 17091 17088
+ 17032 13
+ 127 568
+ 17094 11087
= 17095 1
+ 1 16756
+ 112 17097
+ 5 16758
+ 127 17099
= 17100 1
+ 112 16756
+ 1 17102
+ 127 16758
+ 5 17104
= 17105 8
+ 127 25
= 17107 16664
spec 11547 5 11548
spec 17108 420 17109
refl 17103
law 17111
subst 17106 17102 17033 17110 17112
spec 11557 16756 11558
subst 17101 17103 17034 17113 17114
+ 420 13
+ 112 17116
+ 568 11087
+ 127 17118
= 17119 128
= 17118 1
+ 1 531
+ 5 10915
= 17123 8
refl 17122
law 17125
subst 17124 531 16756 16866 17126
spec 17060 5 17066
subst 17121 17122 17097 17127 17128
refl 17117
law 17130
subst 17120 17116 17097 17129 17131
+ 17094 1
+ 127 8579
= 17133 17134
+ 531 1
= 17136 11544
all 17137
spec 23 112 2222
spec 17138 420 17139
spec 17135 13 17140
subst 17096 17117 17098 17132 17141
subst 17096 17098 17034 17115 17142
+ 17032 8
+ 17094 18
= 17145 17133
refl 17144
law 17147
subst 17146 8 13 11346 17148
+ 1 18
= 17027 17150
refl 17024
law 17152
subst 17151 17012 17032 17054 17153
subst 17031 17144 17093 17149 17154
subst 17031 17093 17034 17143 17155
subst 17031 17034 17035 17092 17156
subst 17030 113 17 16747 17157
subst 17028 531 127 16737 17158
mp 17025 17026 17159
intro 17160
mp 17023 2222 17161
intro 17162
gen 17163
mp 116 2222 17164
intro 17165
dne 17166
mp 17017 2222 17167
intro 17168
gen 17169
mp 131 2222 17170
intro 17171
dne 17172
intro 17173
intro 17174
gen 17175
gen 17176
gen 17177
gen 17178
mp 145 17011 17179
intro 17180
= 11555 17
spec 15901 8 2222
+ 420 18
= 17184 1
= 17184 13
= 1 8518
subst 17187 1378 112 2222 8662
refl 112
law 17189
subst 12968 112 1378 17188 17190
+ 1 16678
+ 8518 5
= 1 17193
= 17193 1
+ 8848 5
= 17196 1
+ 5 9872
spec 32 127 11404
+ 17 531
= 17200 25
spec 11311 1 11312
refl 11556
law 17203
subst 17201 128 9872 17202 17204
+ 8848 1
+ 17 1999
= 17206 17207
spec 11035 127 11036
spec 17208 1 17209
subst 17197 11556 17198 17205 17210
subst 17197 17198 17192 17199 17211
= 17193 13
spec 11311 5 11312
refl 11860
law 17215
subst 17213 1378 16678 17214 17216
subst 17195 16687 17192 17212 17217
subst 17194 11860 17192 17218 17216
+ 127 13
+ 420 11087
= 17221 1
+ 5 8518
= 17223 8
refl 17085
law 17225
subst 17224 1378 16678 17214 17226
all 17060
spec 34 127 2222
spec 17228 1 17229
spec 11546 5 17230
subst 17222 17085 17192 17227 17231
= 17184 1999
refl 11555
law 17234
subst 17233 8 13 11346 17235
subst 17185 17220 17192 17232 17236
subst 17185 17192 11860 17219 17237
subst 17186 1378 112 17191 17238
subst 17185 113 17 16747 17239
mp 17182 17183 17240
intro 17241
mp 15903 2222 17242
intro 17243
gen 17244
mp 116 2222 17245
intro 17246
dne 17247
mp 10586 2222 17248
intro 17249
gen 17250
mp 116 2222 17251
intro 17252
dne 17253
intro 17254
intro 17255
gen 17256
gen 17257
gen 17258
mp 126 17181 17259
intro 17260
= 13746 1
spec 106 0 2222
= 13748 1
subst 17264 5 1 2222 13752
mp 17262 17263 17265
intro 17266
intro 17267
gen 17268
gen 17269
mp 111 17261 17270
intro 17271
= 13773 193
spec 100 51 2222
= 1 6
subst 17275 193 287 13792 16474
subst 13777 287 193 17276 13775
mp 17273 17274 17277
intro 17278
gen 17279
mp 103 17272 17280
intro 17281
spec 95 1 2222
spec 3 1 2222
mp 3 17283 17284
intro 17285
gen 17286
mp 98 17282 17287
intro 17288
= 13778 1
spec 90 0 2222
mp 17290 17291 13782
intro 17292
gen 17293
mp 93 17289 17294
intro 17295
* 69 193
* 5 193
* 17 17298
= 17297 17299
imp 84 17300
all 17301
* 59 0
* 1 0
* 5 17304
= 17303 17305
ind 84
* 69 0
= 17308 1
* 5 0
* 17 0
= 17311 70
= 1 17310
mul0 1
law 17314
refl 17304
law 17316
subst 17313 17304 0 17315 17317
refl 17310
law 17319
subst 17312 0 17304 17318 17320
= 1 17311
mul0 5
law 17323
subst 17322 17310 0 17324 17320
subst 15306 17310 17305 17321 17325
mul0 59
law 17327
subst 17309 0 17305 17326 17328
mp 17306 17307 17329
* 404 6
= 17331 1
+ 82 69
* 404 5
+ 17334 404
= 17335 1
+ 83 69
+ 14466 404
= 17338 1
+ 59 5
* 17 17340
+ 69 17
* 112 17342
= 17343 309
* 17 6
= 1 17345
mulS 5 1
law 17347
refl 17298
law 17349
subst 17346 17298 17340 17348 17350
refl 17341
law 17352
subst 17344 17340 17298 17351 17353
= 1 17343
+ 69 1
* 112 17356
+ 14466 309
= 17357 17358
spec 11996 59 11997
spec 17359 5 17360
subst 17355 17341 17337 17361 17353
subst 17339 17341 17299 17354 17362
= 17335 13526
refl 17333
law 17365
subst 17364 82 83 2222 17366
subst 17336 17337 17299 17363 17367
mulS 69 1
law 17369
subst 17332 17333 17299 17368 17370
intro 17371
gen 17372
mp 17302 17330 17373
gen 17374
gen 17375
mp 87 17296 17376
intro 17377
+ 112 17
* 17379 5
= 17380 1
* 1 18
* 5 17379
= 17383 1
+ 13130 64
+ 11770 11793
= 17386 1
+ 70 64
+ 148 11793
+ 148 1
= 17389 17390
spec 66 1 2222
spec 65 5 17392
refl 17388
law 17394
subst 17391 64 59 17393 17395
+ 1 11793
= 17386 17397
spec 65 17 17392
refl 17385
law 17400
subst 17398 13130 70 17399 17401
subst 17387 17388 77 17396 17402
* 5 113
+ 11770 59
= 17404 17405
spec 73 17 11183
spec 17406 5 17407
subst 17384 17385 77 17403 17408
* 17379 1
* 1 17379
= 17410 17411
spec 66 18 2222
spec 17412 1 17413
subst 17381 17382 77 17409 17414
gen 17415
gen 17416
gen 17417
mp 81 17378 17418
intro 17419
* 17 16498
* 17 193
+ 69 17422
= 17421 17423
imp 72 17424
all 17425
* 5 13778
+ 59 17310
= 17427 17428
ind 72
* 17 13746
= 17431 1
= 69 1
+ 59 0
+ 69 0
= 17435 17356
refl 17434
law 17437
subst 17436 0 17310 17325 17438
= 1 17435
add0 59
law 17441
subst 17440 17434 59 17442 17438
subst 17433 17434 17428 17439 17443
= 17431 70
refl 17427
law 17446
subst 17445 13778 1 13782 17447
subst 17432 59 17428 17444 17448
mp 17429 17430 17449
* 112 16512
= 17451 1
* 17 9
* 112 1273
= 17454 1
+ 68 17
* 112 18
+ 17457 112
= 17458 1
+ 71 17
+ 404 148
+ 17461 112
= 17462 1
+ 70 17
+ 69 17464
+ 148 112
+ 404 17466
= 17467 1066
* 112 6
= 1 17469
mulS 17 1
law 17471
refl 17422
law 17473
subst 17470 17422 17464 17472 17474
refl 17465
law 17476
subst 17468 17464 17422 17475 17477
+ 17461 1
+ 404 17390
= 17479 17480
+ 1501 5
+ 17482 1
+ 1501 8
= 17483 17484
all 17485
spec 23 69 2222
spec 17486 70 17487
spec 17481 17 17488
subst 17463 17465 17423 17478 17489
= 17458 8851
refl 17456
law 17492
subst 17491 68 71 2222 17493
subst 17459 17460 17423 17490 17494
mulS 17 8
law 17496
subst 17455 17456 17423 17495 17497
= 17451 309
addS 5 1
law 17500
refl 17421
law 17502
subst 17499 16498 9 17501 17503
subst 17452 17453 17423 17498 17504
intro 17505
gen 17506
mp 17426 17450 17507
gen 17508
gen 17509
mp 75 17420 17510
intro 17511
= 17298 15332
imp 65 17513
all 17514
= 17304 48
ind 65
= 17310 1
* 0 5
= 1 17519
spec 49 1 2222
refl 48
law 17522
subst 17520 48 0 17521 17523
subst 17518 0 48 17524 17315
mp 17516 17517 17525
= 17345 1
= 17342 1
+ 64 5
= 1 7980
spec 62 1 2222
spec 61 5 17531
refl 15332
law 17533
subst 17530 15332 17529 17532 17534
= 17342 42
refl 17340
law 17537
subst 17536 59 64 2222 17538
subst 17528 17529 15332 17535 17539
subst 17527 17340 15332 17540 17348
intro 17541
gen 17542
mp 17515 17526 17543
gen 17544
mp 67 17512 17545
intro 17546
* 6 193
+ 17298 193
= 17548 17549
imp 61 17550
all 17551
+ 17304 0
= 15456 17553
ind 61
= 15460 1
+ 17310 0
= 1 17557
add0 17304
law 17559
refl 17553
law 17561
subst 17558 17553 17304 17560 17562
subst 15306 17304 17553 17563 17318
subst 17556 0 17553 17564 15464
mp 17554 17555 17565
* 168 6
= 17567 1
+ 252 168
= 17569 1
+ 60 6
+ 69 5
+ 17572 168
= 17573 1
+ 60 5
s 17575
+ 17572 17
s 17577
= 17578 1
+ 17340 1
s 17580
+ 17342 5
s 17582
= 17583 1
+ 17340 193
+ 17342 6
= 17586 16500
refl 17585
law 17588
subst 17587 17340 17298 17351 17589
= 1 17586
addS 17340 1
law 17592
subst 17591 17585 17581 17593 17589
subst 17584 17585 17549 17590 17594
= 17578 193
+ 17572 1
+ 17356 5
= 17597 17598
+ 501 1
+ 1066 5
= 17600 17601
all 17602
spec 29 59 2222
spec 17603 1 17604
spec 17599 5 17605
refl 17576
law 17607
subst 17596 17575 17580 17606 17608
subst 17579 17581 17549 17595 17609
addS 60 5
law 17611
subst 17574 17576 17549 17610 17612
= 17569 16504
subst 17614 58 60 2222 15584
subst 17570 17571 17549 17613 17615
mulS 6 1
law 17617
subst 17568 15582 17549 17616 17618
intro 17619
gen 17620
mp 17552 17566 17621
gen 17622
mp 63 17547 17623
intro 17624
* 51 193
= 17626 193
imp 56 17627
all 17628
* 51 0
= 17630 0
ind 56
mul0 51
law 17633
mp 17631 17632 17634
* 51 6
= 17636 1
+ 55 51
+ 218 51
= 17639 1
+ 55 0
s 17641
+ 218 0
s 17643
= 17644 1
s 55
= 219 193
refl 17646
law 17648
subst 17647 55 1 2222 17649
= 17644 193
add0 55
law 17652
refl 17642
law 17654
subst 17651 17641 55 17653 17655
subst 17645 17646 193 17650 17656
addS 55 0
law 17658
subst 17640 17642 193 17657 17659
mulS 51 1
law 17661
subst 17637 17638 193 17660 17662
intro 17663
gen 17664
mp 17629 17635 17665
mp 57 17625 17666
intro 17667
= 11129 1
+ 17304 1
+ 17310 5
= 17671 1
= 17671 13
refl 17670
law 17674
subst 17673 17304 0 17315 17675
subst 17672 2 1 17284 17676
mulS 1 0
law 17678
subst 17669 17670 1 17677 17679
gen 17680
mp 54 17668 17681
intro 17682
* 0 193
= 17684 0
imp 49 17685
all 17686
* 0 0
= 17688 0
ind 49
mul0 0
law 17691
mp 17689 17690 17692
* 0 6
= 17694 1
+ 48 0
+ 17519 0
= 17697 1
add0 48
law 17699
subst 17698 48 0 2222 17700
mulS 0 1
law 17702
subst 17695 17696 0 17701 17703
intro 17704
gen 17705
mp 17687 17693 17706
mp 50 17683 17707
intro 17708
= 113 25
imp 17710 9869
= 128 8
= 127 5
imp 17712 17713
all 17714
spec 40 17 2222
spec 17715 5 17716
spec 17711 1 17717
= 135 1
= 16560 1
spec 14 5 13774
subst 17720 13 8 17721 2222
subst 17719 42 8 17722 16596
mp 36 17718 17723
intro 17724
gen 17725
gen 17726
gen 17727
mp 47 17709 17728
intro 17729
+ 17 193
= 17731 16498
imp 17732 37
imp 38 17733
all 17734
= 13746 13778
imp 17736 104
ind 38
subst 17264 13778 1 13782 2222
subst 7961 13746 1 17739 16517
intro 17740
mp 17737 17738 17741
= 16555 9
inj 25 8
law 17744
+ 112 6
= 17746 1
subst 17747 16498 9 17501 2222
= 1 17746
addS 17 1
law 17750
refl 17731
law 17752
subst 17749 17731 16555 17751 17753
subst 16558 17731 9 17748 17754
mp 17743 17745 17755
mp 36 2222 17756
intro 17757
intro 17758
gen 17759
mp 17735 17742 17760
gen 17761
gen 17762
mp 41 17730 17763
intro 17764
+ 112 18
= 17766 1
+ 17379 5
= 17768 1
+ 11087 1
+ 17 112
+ 17771 1
= 17772 11838
spec 11035 17 11036
spec 17773 1 17774
= 17768 13
spec 8852 5 8853
refl 19
law 17778
subst 17776 18 11087 17777 17779
subst 17769 17770 31 17775 17780
= 1 17768
+ 17379 1
= 17783 1379
spec 11862 5 11863
spec 17784 1 17785
subst 17782 19 20 17786 17779
subst 17767 19 31 17781 17787
gen 17788
gen 17789
gen 17790
mp 35 17765 17791
intro 17792
+ 17 13
+ 135 17
= 1 17795
spec 11862 1 11863
spec 11034 5 17797
refl 26
law 17799
subst 17796 26 17794 17798 17800
= 17766 113
refl 20
law 17803
subst 17802 8 13 11346 17804
subst 17767 17794 26 17801 17805
subst 17769 20 26 17806 17786
gen 17807
gen 17808
gen 17809
mp 30 17793 17810
intro 17811
+ 18 193
+ 17 16498
= 17813 17814
imp 21 17815
all 17816
+ 8 0
+ 5 13778
= 17818 17819
ind 21
+ 18 0
= 17822 1
= 18 25
= 1 13746
refl 13778
law 17826
subst 17825 13778 1 13782 17827
refl 8
law 17829
subst 17824 1 13778 17828 17830
add0 8
law 17832
subst 17823 8 17819 17831 17833
mp 17820 17821 17834
+ 17379 6
= 17836 1
s 19
s 17768
= 17839 1
s 20
s 17766
= 17842 1
+ 17 9
+ 112 1273
= 17845 113
= 1 16512
subst 17847 16498 9 17501 16528
refl 17844
law 17849
subst 17846 9 16498 17848 17850
= 1 17845
addS 17 8
law 17853
subst 17852 17844 17841 17854 17850
subst 17843 17844 17814 17851 17855
= 17839 193
refl 17838
law 17858
subst 17857 19 20 2222 17859
subst 17840 17841 17814 17856 17860
addS 18 1
law 17862
subst 17837 17838 17814 17861 17863
intro 17864
gen 17865
mp 17817 17835 17866
gen 17867
gen 17868
mp 24 17812 17869
intro 17870
= 16498 13716
imp 14 17872
all 17873
= 13778 2
ind 14
+ 0 5
= 1 17877
refl 2
law 17879
subst 17878 2 1 17284 17880
subst 17262 1 2 17881 13782
mp 17875 17876 17882
= 1273 1
s 13
= 1 13719
spec 11 1 2222
spec 10 5 17887
subst 17886 13716 17885 17888 13794
= 1273 193
refl 9
law 17891
subst 17890 8 13 2222 17892
subst 17884 17885 13716 17889 17893
subst 16513 9 13716 17894 17501
intro 17895
gen 17896
mp 17874 17883 17897
gen 17898
mp 16 17871 17899
intro 17900
+ 6 193
s 16498
= 17902 17903
imp 10 17904
all 17905
+ 193 0
= 17907 13779
ind 10
+ 6 0
= 17910 1
subst 16449 1 13778 17828 16474
add0 193
law 17913
subst 17911 193 13779 17912 17914
mp 17908 17909 17915
+ 168 6
= 17917 1
s 7
s 13722
= 17920 1
s 9
s 1273
= 17923 193
refl 17922
law 17925
subst 17924 9 16498 17848 17926
= 17920 193
refl 17919
law 17929
subst 17928 7 9 2222 17930
subst 17921 17922 17903 17927 17931
addS 6 1
law 17933
subst 17918 17919 17903 17932 17934
intro 17935
gen 17936
mp 17906 17916 17937
gen 17938
mp 12 17901 17939
intro 17940
+ 0 193
= 17942 193
imp 3 17943
all 17944
+ 0 0
= 17946 0
ind 3
add0 0
law 17949
mp 17947 17948 17950
+ 0 6
= 17952 1
s 2
s 17877
= 17955 193
refl 17954
law 17957
subst 17956 2 1 2222 17958
addS 0 1
law 17960
subst 17953 17954 193 17959 17961
intro 17962
gen 17963
mp 17945 17951 17964
mp 4 17941 17965"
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
