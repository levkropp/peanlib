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
v n8
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n10
= 12 13
imp 14 6
all 15
imp 16 6
v n1
s 18
+ 19 2
* 11 4
s 21
= 20 22
imp 23 6
all 24
imp 25 6
v n9
* 2 22
+ 28 18
= 27 29
imp 30 6
all 31
imp 32 6
imp 33 6
imp 26 34
imp 35 6
z
s 37
s 38
+ 39 2
* 38 18
s 41
= 40 42
imp 43 6
all 44
imp 45 6
* 2 42
+ 47 38
= 10 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 46 53
imp 54 6
v n19
= 12 56
imp 57 6
all 58
imp 59 6
v n3
* 11 61
s 62
= 20 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 18
= 0 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
* 11 18
s 77
+ 78 2
s 11
* 80 61
s 81
= 79 82
imp 83 6
all 84
imp 85 6
* 2 82
+ 87 77
= 0 88
imp 89 6
all 90
imp 91 6
imp 92 6
imp 86 93
imp 94 6
imp 76 95
imp 60 96
all 97
all 98
v n7
s 100
+ 101 2
v n17
s 103
* 104 18
s 105
= 102 106
imp 107 6
all 108
imp 109 6
* 2 106
+ 111 100
= 10 112
imp 113 6
all 114
imp 115 6
imp 116 6
imp 110 117
imp 118 6
imp 119 6
imp 99 120
imp 121 6
imp 122 6
imp 55 123
imp 124 6
imp 125 6
all 126
imp 127 6
imp 128 6
all 129
imp 130 6
v n11
s 132
= 12 133
imp 134 6
all 135
imp 136 6
imp 137 96
all 138
all 139
v n6
s 141
+ 142 2
s 27
s 144
* 145 18
s 146
= 143 147
imp 148 6
all 149
imp 150 6
* 2 147
+ 152 141
= 10 153
imp 154 6
all 155
imp 156 6
imp 157 6
imp 151 158
imp 159 6
imp 160 6
imp 140 161
imp 162 6
imp 163 6
imp 55 164
imp 165 6
imp 166 6
all 167
imp 168 6
imp 169 6
all 170
imp 171 6
= 61 37
= 10 37
imp 173 174
+ 38 2
= 176 0
imp 177 6
all 178
imp 179 6
v n5
= 20 181
imp 182 6
all 183
imp 184 6
* 0 61
+ 186 2
= 187 181
imp 188 6
imp 185 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 180 194
imp 195 6
imp 175 196
imp 197 6
= 102 100
imp 199 6
all 200
imp 201 6
= 18 37
imp 202 203
+ 100 2
= 205 100
imp 206 6
all 207
imp 208 6
+ 13 61
= 210 13
v n15
= 12 212
imp 213 6
all 214
imp 215 6
imp 216 96
all 217
all 218
s 181
+ 220 2
v n13
s 222
* 223 18
s 224
= 221 225
imp 226 6
all 227
imp 228 6
* 2 225
+ 230 181
= 10 231
imp 232 6
all 233
imp 234 6
imp 235 6
imp 229 236
imp 237 6
imp 238 6
imp 219 239
imp 240 6
imp 241 6
imp 55 242
imp 243 6
imp 244 6
all 245
imp 246 6
imp 247 6
all 248
imp 249 6
= 3 225
imp 251 6
all 252
imp 253 6
+ 230 0
= 10 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 254 260
imp 261 6
imp 262 6
imp 219 263
imp 264 6
imp 265 6
imp 55 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
= 12 4
imp 275 6
all 276
imp 277 6
imp 278 96
all 279
all 280
s 61
+ 282 2
* 142 18
s 284
= 283 285
imp 286 6
all 287
imp 288 6
* 2 285
+ 290 61
= 10 291
imp 292 6
all 293
imp 294 6
imp 295 6
imp 289 296
imp 297 6
imp 298 6
imp 281 299
imp 300 6
imp 301 6
imp 55 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
* 18 2
* 311 181
= 312 10
imp 313 6
imp 310 314
imp 315 6
imp 316 6
imp 274 317
imp 318 6
imp 319 6
imp 250 320
imp 321 6
imp 322 6
imp 211 323
imp 324 6
imp 325 6
all 326
imp 327 6
imp 328 6
all 329
imp 330 6
imp 331 6
all 332
imp 333 6
imp 334 6
all 335
imp 336 6
imp 209 337
imp 338 6
imp 204 339
imp 340 6
v n16
* 101 342
s 343
= 20 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 18
= 103 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
* 10 18
* 358 2
= 181 359
imp 360 6
imp 357 361
imp 362 6
imp 363 6
imp 341 364
imp 365 6
imp 366 6
imp 198 367
imp 368 6
imp 369 6
imp 172 370
imp 371 6
imp 372 6
imp 131 373
imp 374 6
imp 375 6
all 376
imp 377 6
imp 378 6
all 379
imp 380 6
imp 381 6
all 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 36 390
imp 17 391
all 392
all 393
v n12
= 12 395
imp 396 6
all 397
imp 398 6
imp 399 96
all 400
all 401
s 13
* 403 18
s 404
= 283 405
imp 406 6
all 407
imp 408 6
* 2 405
+ 410 61
= 10 411
imp 412 6
all 413
imp 414 6
imp 415 6
imp 409 416
imp 417 6
imp 418 6
imp 402 419
imp 420 6
imp 421 6
imp 55 422
imp 423 6
imp 424 6
all 425
imp 426 6
imp 427 6
all 428
imp 429 6
* 142 4
s 431
= 12 432
imp 433 6
all 434
imp 435 6
* 2 432
+ 437 10
= 27 438
imp 439 6
all 440
imp 441 6
imp 442 6
imp 436 443
imp 444 6
= 102 141
imp 446 6
all 447
imp 448 6
= 2 37
imp 449 450
+ 141 2
= 452 100
imp 453 6
all 454
imp 455 6
+ 27 61
= 457 13
v n14
= 12 459
imp 460 6
all 461
imp 462 6
imp 463 96
all 464
all 465
s 395
* 467 18
s 468
= 3 469
imp 470 6
all 471
imp 472 6
* 2 469
+ 474 0
= 10 475
imp 476 6
all 477
imp 478 6
imp 479 6
imp 473 480
imp 481 6
imp 482 6
imp 466 483
imp 484 6
imp 485 6
imp 55 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 311 0
= 495 10
imp 496 6
imp 310 497
imp 498 6
imp 499 6
imp 494 500
imp 501 6
imp 502 6
imp 250 503
imp 504 6
imp 505 6
imp 458 506
imp 507 6
imp 508 6
all 509
imp 510 6
imp 511 6
all 512
imp 513 6
imp 514 6
all 515
imp 516 6
imp 517 6
all 518
imp 519 6
imp 456 520
imp 521 6
imp 451 522
imp 523 6
= 0 311
imp 525 6
imp 524 526
imp 527 6
imp 528 6
imp 445 529
imp 530 6
imp 531 6
all 532
imp 533 6
imp 534 6
all 535
imp 536 6
= 12 103
imp 538 6
all 539
imp 540 6
imp 541 96
all 542
all 543
s 212
* 545 18
s 546
= 102 547
imp 548 6
all 549
imp 550 6
* 2 547
+ 552 100
= 10 553
imp 554 6
all 555
imp 556 6
imp 557 6
imp 551 558
imp 559 6
imp 560 6
imp 544 561
imp 562 6
imp 563 6
imp 55 564
imp 565 6
imp 566 6
all 567
imp 568 6
imp 569 6
all 570
imp 571 6
= 12 223
imp 573 6
all 574
imp 575 6
imp 576 96
all 577
all 578
s 133
* 580 18
s 581
= 143 582
imp 583 6
all 584
imp 585 6
* 2 582
+ 587 141
= 10 588
imp 589 6
all 590
imp 591 6
imp 592 6
imp 586 593
imp 594 6
imp 595 6
imp 579 596
imp 597 6
imp 598 6
imp 55 599
imp 600 6
imp 601 6
all 602
imp 603 6
imp 604 6
all 605
imp 606 6
+ 403 2
= 608 27
imp 609 6
all 610
imp 611 6
imp 612 203
+ 27 2
= 614 13
imp 615 6
all 616
imp 617 6
+ 395 61
= 619 222
v n18
= 12 621
imp 622 6
all 623
imp 624 6
imp 625 96
all 626
all 627
s 342
* 629 18
s 630
= 221 631
imp 632 6
all 633
imp 634 6
* 2 631
+ 636 181
= 10 637
imp 638 6
all 639
imp 640 6
imp 641 6
imp 635 642
imp 643 6
imp 644 6
imp 628 645
imp 646 6
imp 647 6
imp 55 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 653 6
all 654
imp 655 6
= 3 547
imp 657 6
all 658
imp 659 6
+ 552 0
= 10 661
imp 662 6
all 663
imp 664 6
imp 665 6
imp 660 666
imp 667 6
imp 668 6
imp 544 669
imp 670 6
imp 671 6
imp 55 672
imp 673 6
imp 674 6
all 675
imp 676 6
imp 677 6
all 678
imp 679 6
imp 680 317
imp 681 6
imp 682 6
imp 656 683
imp 684 6
imp 685 6
imp 620 686
imp 687 6
imp 688 6
all 689
imp 690 6
imp 691 6
all 692
imp 693 6
imp 694 6
all 695
imp 696 6
imp 697 6
all 698
imp 699 6
imp 618 700
imp 701 6
imp 613 702
imp 703 6
* 144 459
s 705
= 20 706
imp 707 6
all 708
imp 709 6
* 2 706
+ 711 18
= 212 712
imp 713 6
all 714
imp 715 6
imp 716 6
imp 710 717
imp 718 6
= 141 359
imp 720 6
imp 719 721
imp 722 6
imp 723 6
imp 704 724
imp 725 6
imp 726 6
imp 198 727
imp 728 6
imp 729 6
imp 607 730
imp 731 6
imp 732 6
imp 572 733
imp 734 6
imp 735 6
all 736
imp 737 6
imp 738 6
all 739
imp 740 6
imp 741 6
all 742
imp 743 6
imp 744 6
all 745
imp 746 6
imp 747 6
all 748
imp 749 6
= 10 18
imp 750 751
imp 537 752
imp 430 753
imp 394 754
imp 9 755
all 756
all 757
all 758
all 759
all 760
all 761
all 762
all 763
all 764
all 765
= 283 0
imp 767 6
all 768
imp 769 6
* 220 4
s 771
= 12 772
imp 773 6
all 774
imp 775 6
* 2 772
+ 777 10
= 27 778
imp 779 6
all 780
imp 781 6
imp 782 6
imp 776 783
imp 784 6
= 102 181
imp 786 6
all 787
imp 788 6
imp 789 450
+ 181 2
= 791 100
imp 792 6
all 793
imp 794 6
+ 4 61
= 796 13
= 12 222
imp 798 6
all 799
imp 800 6
imp 801 96
all 802
all 803
* 133 18
s 805
= 3 806
imp 807 6
all 808
imp 809 6
* 2 806
+ 811 0
= 10 812
imp 813 6
all 814
imp 815 6
imp 816 6
imp 810 817
imp 818 6
imp 819 6
imp 804 820
imp 821 6
imp 822 6
imp 55 823
imp 824 6
imp 825 6
all 826
imp 827 6
imp 828 6
all 829
imp 830 6
imp 831 500
imp 832 6
imp 833 6
imp 250 834
imp 835 6
imp 836 6
imp 797 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 845 6
all 846
imp 847 6
imp 848 6
all 849
imp 850 6
imp 795 851
imp 852 6
imp 790 853
imp 854 6
= 61 311
imp 856 6
imp 855 857
imp 858 6
imp 859 6
imp 785 860
imp 861 6
imp 862 6
all 863
imp 864 6
imp 865 6
all 866
imp 867 6
= 12 467
imp 869 6
all 870
imp 871 6
imp 872 96
all 873
all 874
s 403
* 876 18
s 877
= 143 878
imp 879 6
all 880
imp 881 6
* 2 878
+ 883 141
= 10 884
imp 885 6
all 886
imp 887 6
imp 888 6
imp 882 889
imp 890 6
imp 891 6
imp 875 892
imp 893 6
imp 894 6
imp 55 895
imp 896 6
imp 897 6
all 898
imp 899 6
imp 900 6
all 901
imp 902 6
= 608 4
imp 904 6
all 905
imp 906 6
imp 907 203
+ 4 2
= 909 13
imp 910 6
all 911
imp 912 6
+ 132 61
= 914 222
= 12 342
imp 916 6
all 917
imp 918 6
imp 919 96
all 920
all 921
s 459
* 923 18
s 924
= 3 925
imp 926 6
all 927
imp 928 6
* 2 925
+ 930 0
= 10 931
imp 932 6
all 933
imp 934 6
imp 935 6
imp 929 936
imp 937 6
imp 938 6
imp 922 939
imp 940 6
imp 941 6
imp 55 942
imp 943 6
imp 944 6
all 945
imp 946 6
imp 947 6
all 948
imp 949 6
imp 950 317
imp 951 6
imp 952 6
imp 656 953
imp 954 6
imp 955 6
imp 915 956
imp 957 6
imp 958 6
all 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 913 970
imp 971 6
imp 908 972
imp 973 6
s 4
* 975 459
s 976
= 20 977
imp 978 6
all 979
imp 980 6
* 2 977
+ 982 18
= 212 983
imp 984 6
all 985
imp 986 6
imp 987 6
imp 981 988
imp 989 6
imp 990 361
imp 991 6
imp 992 6
imp 974 993
imp 994 6
imp 995 6
imp 198 996
imp 997 6
imp 998 6
imp 903 999
imp 1000 6
imp 1001 6
imp 572 1002
imp 1003 6
imp 1004 6
all 1005
imp 1006 6
imp 1007 6
all 1008
imp 1009 6
imp 1010 6
all 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
= 18 2
imp 1019 1020
imp 868 1021
imp 770 1022
all 1023
all 1024
all 1025
= 176 42
imp 1027 6
all 1028
imp 1029 6
+ 47 37
= 10 1031
imp 1032 6
all 1033
imp 1034 6
imp 1035 6
imp 1030 1036
imp 1037 6
* 220 18
s 1039
= 3 1040
imp 1041 6
all 1042
imp 1043 6
* 2 1040
+ 1045 0
= 10 1046
imp 1047 6
all 1048
imp 1049 6
imp 1050 6
imp 1044 1051
imp 1052 6
= 20 141
imp 1054 6
all 1055
imp 1056 6
* 282 0
s 1058
= 12 1059
imp 1060 6
all 1061
imp 1062 6
* 2 1059
+ 1064 10
= 181 1065
imp 1066 6
all 1067
imp 1068 6
imp 1069 6
imp 1063 1070
imp 1071 6
* 220 395
s 1073
= 12 1074
imp 1075 6
all 1076
imp 1077 6
* 2 1074
+ 1079 10
= 222 1080
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
imp 1078 1085
imp 1086 6
+ 133 2
= 1088 181
imp 1089 6
all 1090
imp 1091 6
imp 1092 450
= 791 132
imp 1094 6
all 1095
imp 1096 6
= 796 459
= 221 106
imp 1099 6
all 1100
imp 1101 6
+ 111 181
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1102 1108
imp 1109 6
imp 1110 6
imp 99 1111
imp 1112 6
imp 1113 6
imp 55 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 834
imp 1123 6
imp 1124 6
imp 1098 1125
imp 1126 6
imp 1127 6
all 1128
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
imp 1097 1139
imp 1140 6
imp 1093 1141
imp 1142 6
= 10 311
imp 1144 6
imp 1143 1145
imp 1146 6
imp 1147 6
imp 1087 1148
imp 1149 6
imp 1150 6
all 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
+ 10 18
s 1157
+ 1158 2
s 282
* 1160 0
s 1161
= 1159 1162
imp 1163 6
all 1164
imp 1165 6
* 2 1162
+ 1167 1157
= 181 1168
imp 1169 6
all 1170
imp 1171 6
imp 1172 6
imp 1166 1173
imp 1174 6
imp 1175 6
imp 1156 1176
imp 1177 6
imp 1178 6
imp 1072 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
imp 1184 6
all 1185
imp 1186 6
imp 1057 1187
all 1188
imp 1189 6
imp 1053 1190
imp 1191 6
imp 1192 6
imp 1038 1193
imp 1194 6
imp 1195 6
all 1196
imp 1197 6
imp 1198 6
all 1199
imp 1200 6
= 283 1040
imp 1202 6
all 1203
imp 1204 6
+ 1045 61
= 10 1206
imp 1207 6
all 1208
imp 1209 6
imp 1210 6
imp 1205 1211
imp 1212 6
v n21
= 12 1214
imp 1215 6
all 1216
imp 1217 6
imp 1218 96
all 1219
all 1220
s 56
* 1222 18
s 1223
= 102 1224
imp 1225 6
all 1226
imp 1227 6
* 2 1224
+ 1229 100
= 10 1230
imp 1231 6
all 1232
imp 1233 6
imp 1234 6
imp 1228 1235
imp 1236 6
imp 1237 6
imp 1221 1238
imp 1239 6
imp 1240 6
imp 55 1241
imp 1242 6
imp 1243 6
all 1244
imp 1245 6
imp 1246 6
all 1247
imp 1248 6
+ 923 2
= 1250 4
imp 1251 6
all 1252
imp 1253 6
imp 1254 203
= 909 459
imp 1256 6
all 1257
imp 1258 6
= 914 103
v n22
= 12 1261
imp 1262 6
all 1263
imp 1264 6
imp 1265 96
all 1266
all 1267
v n20
s 1269
* 1270 18
s 1271
= 221 1272
imp 1273 6
all 1274
imp 1275 6
* 2 1272
+ 1277 181
= 10 1278
imp 1279 6
all 1280
imp 1281 6
imp 1282 6
imp 1276 1283
imp 1284 6
imp 1285 6
imp 1268 1286
imp 1287 6
imp 1288 6
imp 55 1289
imp 1290 6
imp 1291 6
all 1292
imp 1293 6
imp 1294 6
all 1295
imp 1296 6
imp 1297 953
imp 1298 6
imp 1299 6
imp 1260 1300
imp 1301 6
imp 1302 6
all 1303
imp 1304 6
imp 1305 6
all 1306
imp 1307 6
imp 1308 6
all 1309
imp 1310 6
imp 1311 6
all 1312
imp 1313 6
imp 1259 1314
imp 1315 6
imp 1255 1316
imp 1317 6
* 975 621
s 1319
= 20 1320
imp 1321 6
all 1322
imp 1323 6
* 2 1320
+ 1325 18
= 56 1326
imp 1327 6
all 1328
imp 1329 6
imp 1330 6
imp 1324 1331
imp 1332 6
imp 1333 361
imp 1334 6
imp 1335 6
imp 1318 1336
imp 1337 6
imp 1338 6
imp 198 1339
imp 1340 6
imp 1341 6
imp 903 1342
imp 1343 6
imp 1344 6
imp 1249 1345
imp 1346 6
imp 1347 6
all 1348
imp 1349 6
imp 1350 6
all 1351
imp 1352 6
imp 1353 6
all 1354
imp 1355 6
imp 1356 6
all 1357
imp 1358 6
imp 1359 6
all 1360
imp 1361 6
imp 1362 1176
imp 1363 6
imp 1364 6
imp 1072 1365
imp 1366 6
imp 1367 6
all 1368
imp 1369 6
imp 1370 6
all 1371
imp 1372 6
imp 1057 1373
all 1374
imp 1375 6
imp 1213 1376
imp 1377 6
imp 1378 6
imp 1038 1379
imp 1380 6
imp 1381 6
all 1382
imp 1383 6
imp 1384 6
all 1385
imp 1386 6
imp 1387 1020
imp 1201 1388
all 1389
all 1390
imp 1026 1391
all 1392
all 1393
all 1394
all 1395
all 1396
all 1397
all 1398
+ 0 2
= 1400 4
imp 1401 6
all 1402
imp 1403 6
= 221 285
imp 1405 6
all 1406
imp 1407 6
+ 290 181
= 10 1409
imp 1410 6
all 1411
imp 1412 6
imp 1413 6
imp 1408 1414
imp 1415 6
= 20 100
imp 1417 6
all 1418
imp 1419 6
* 220 222
s 1421
= 12 1422
imp 1423 6
all 1424
imp 1425 6
* 2 1422
+ 1427 10
= 459 1428
imp 1429 6
all 1430
imp 1431 6
imp 1432 6
imp 1426 1433
imp 1434 6
+ 467 2
= 1436 181
imp 1437 6
all 1438
imp 1439 6
imp 1440 450
= 791 395
imp 1442 6
all 1443
imp 1444 6
= 796 212
= 12 1269
imp 1447 6
all 1448
imp 1449 6
imp 1450 96
all 1451
all 1452
s 621
* 1454 18
s 1455
= 221 1456
imp 1457 6
all 1458
imp 1459 6
* 2 1456
+ 1461 181
= 10 1462
imp 1463 6
all 1464
imp 1465 6
imp 1466 6
imp 1460 1467
imp 1468 6
imp 1469 6
imp 1453 1470
imp 1471 6
imp 1472 6
imp 55 1473
imp 1474 6
imp 1475 6
all 1476
imp 1477 6
imp 1478 6
all 1479
imp 1480 6
imp 1481 834
imp 1482 6
imp 1483 6
imp 1446 1484
imp 1485 6
imp 1486 6
all 1487
imp 1488 6
imp 1489 6
all 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
imp 1495 6
all 1496
imp 1497 6
imp 1445 1498
imp 1499 6
imp 1441 1500
imp 1501 6
imp 1502 1145
imp 1503 6
imp 1504 6
imp 1435 1505
imp 1506 6
imp 1507 6
all 1508
imp 1509 6
imp 1510 6
all 1511
imp 1512 6
imp 1513 1176
imp 1514 6
imp 1515 6
imp 1072 1516
imp 1517 6
imp 1518 6
all 1519
imp 1520 6
imp 1521 6
all 1522
imp 1523 6
imp 1420 1524
all 1525
imp 1526 6
imp 1416 1527
imp 1528 6
imp 1529 6
imp 1038 1530
imp 1531 6
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
= 3 285
imp 1539 6
all 1540
imp 1541 6
+ 290 0
= 10 1543
imp 1544 6
all 1545
imp 1546 6
imp 1547 6
imp 1542 1548
imp 1549 6
= 102 1272
imp 1551 6
all 1552
imp 1553 6
+ 1277 100
= 10 1555
imp 1556 6
all 1557
imp 1558 6
imp 1559 6
imp 1554 1560
imp 1561 6
imp 1562 6
imp 1268 1563
imp 1564 6
imp 1565 6
imp 55 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
+ 545 2
= 1575 4
imp 1576 6
all 1577
imp 1578 6
imp 1579 203
= 909 212
imp 1581 6
all 1582
imp 1583 6
= 914 621
v n23
= 12 1586
imp 1587 6
all 1588
imp 1589 6
imp 1590 96
all 1591
all 1592
s 1214
* 1594 18
s 1595
= 221 1596
imp 1597 6
all 1598
imp 1599 6
* 2 1596
+ 1601 181
= 10 1602
imp 1603 6
all 1604
imp 1605 6
imp 1606 6
imp 1600 1607
imp 1608 6
imp 1609 6
imp 1593 1610
imp 1611 6
imp 1612 6
imp 55 1613
imp 1614 6
imp 1615 6
all 1616
imp 1617 6
imp 1618 6
all 1619
imp 1620 6
imp 1621 953
imp 1622 6
imp 1623 6
imp 1585 1624
imp 1625 6
imp 1626 6
all 1627
imp 1628 6
imp 1629 6
all 1630
imp 1631 6
imp 1632 6
all 1633
imp 1634 6
imp 1635 6
all 1636
imp 1637 6
imp 1584 1638
imp 1639 6
imp 1580 1640
imp 1641 6
* 975 56
s 1643
= 20 1644
imp 1645 6
all 1646
imp 1647 6
* 2 1644
+ 1649 18
= 1269 1650
imp 1651 6
all 1652
imp 1653 6
imp 1654 6
imp 1648 1655
imp 1656 6
imp 1657 361
imp 1658 6
imp 1659 6
imp 1642 1660
imp 1661 6
imp 1662 6
imp 198 1663
imp 1664 6
imp 1665 6
imp 903 1666
imp 1667 6
imp 1668 6
imp 1574 1669
imp 1670 6
imp 1671 6
all 1672
imp 1673 6
imp 1674 6
all 1675
imp 1676 6
imp 1677 6
all 1678
imp 1679 6
imp 1680 6
all 1681
imp 1682 6
imp 1683 6
all 1684
imp 1685 6
imp 1686 1176
imp 1687 6
imp 1688 6
imp 1072 1689
imp 1690 6
imp 1691 6
all 1692
imp 1693 6
imp 1694 6
all 1695
imp 1696 6
imp 1420 1697
all 1698
imp 1699 6
imp 1550 1700
imp 1701 6
imp 1702 6
imp 1038 1703
imp 1704 6
imp 1705 6
all 1706
imp 1707 6
imp 1708 6
all 1709
imp 1710 6
imp 1711 751
imp 1538 1712
imp 430 1713
imp 394 1714
imp 1404 1715
all 1716
all 1717
all 1718
all 1719
all 1720
all 1721
all 1722
all 1723
all 1724
all 1725
imp 1399 1726
imp 766 1727"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n3
+ 76 1
= 77 17
bot
imp 78 79
all 80
imp 81 79
= 25 5
imp 83 79
all 84
imp 85 79
= 77 5
imp 87 79
all 88
imp 89 79
imp 86 90
imp 82 91
all 92
all 93
all 94
s 76
+ 96 1
v n4
= 97 98
imp 99 79
all 100
imp 101 79
s 17
+ 103 1
v n5
s 105
v n8
* 106 107
s 108
= 104 109
imp 110 79
all 111
imp 112 79
v n9
* 1 109
+ 115 17
= 114 116
imp 117 79
all 118
imp 119 79
imp 120 79
imp 113 121
imp 122 79
v n7
s 124
+ 125 1
= 126 105
imp 127 79
all 128
imp 129 79
= 1 0
imp 130 131
+ 105 1
= 133 124
imp 134 79
all 135
imp 136 79
+ 107 76
v n10
= 138 139
s 39
+ 141 1
* 39 5
s 143
= 142 144
imp 145 79
all 146
imp 147 79
* 1 144
+ 149 39
= 17 150
imp 151 79
all 152
imp 153 79
imp 154 79
imp 148 155
imp 156 79
v n15
= 104 158
imp 159 79
all 160
imp 161 79
* 103 76
s 163
= 7 164
imp 165 79
all 166
imp 167 79
* 1 164
+ 169 5
= 98 170
imp 171 79
all 172
imp 173 79
imp 174 79
imp 168 175
imp 176 79
* 103 5
s 178
+ 179 1
s 103
* 181 76
s 182
= 180 183
imp 184 79
all 185
imp 186 79
* 1 183
+ 188 178
= 98 189
imp 190 79
all 191
imp 192 79
imp 193 79
imp 187 194
imp 195 79
imp 177 196
imp 162 197
all 198
all 199
+ 106 1
v n13
s 202
* 203 5
s 204
= 201 205
imp 206 79
all 207
imp 208 79
* 1 205
+ 210 105
= 17 211
imp 212 79
all 213
imp 214 79
imp 215 79
imp 209 216
imp 217 79
imp 218 79
imp 200 219
imp 220 79
imp 221 79
imp 157 222
imp 223 79
imp 224 79
all 225
imp 226 79
imp 227 79
all 228
imp 229 79
= 104 202
imp 231 79
all 232
imp 233 79
imp 234 197
all 235
all 236
s 98
+ 238 1
v n11
s 240
* 241 5
s 242
= 239 243
imp 244 79
all 245
imp 246 79
* 1 243
+ 248 98
= 17 249
imp 250 79
all 251
imp 252 79
imp 253 79
imp 247 254
imp 255 79
imp 256 79
imp 237 257
imp 258 79
imp 259 79
imp 157 260
imp 261 79
imp 262 79
all 263
imp 264 79
imp 265 79
all 266
imp 267 79
= 104 107
imp 269 79
all 270
imp 271 79
imp 272 197
all 273
all 274
v n6
s 276
* 277 5
s 278
= 97 279
imp 280 79
all 281
imp 282 79
* 1 279
+ 284 76
= 17 285
imp 286 79
all 287
imp 288 79
imp 289 79
imp 283 290
imp 291 79
imp 292 79
imp 275 293
imp 294 79
imp 295 79
imp 157 296
imp 297 79
imp 298 79
all 299
imp 300 79
imp 301 79
all 302
imp 303 79
* 47 98
= 305 17
imp 306 79
imp 304 307
imp 308 79
imp 309 79
imp 268 310
imp 311 79
imp 312 79
imp 230 313
imp 314 79
imp 315 79
imp 140 316
imp 317 79
imp 318 79
all 319
imp 320 79
imp 321 79
all 322
imp 323 79
imp 324 79
all 325
imp 326 79
imp 327 79
all 328
imp 329 79
imp 137 330
imp 331 79
imp 132 332
imp 333 79
= 76 47
imp 335 79
imp 334 336
imp 337 79
imp 338 79
imp 123 339
imp 340 79
imp 341 79
all 342
imp 343 79
imp 344 79
all 345
imp 346 79
v n17
= 104 348
imp 349 79
all 350
imp 351 79
imp 352 197
all 353
all 354
s 158
* 356 5
s 357
= 126 358
imp 359 79
all 360
imp 361 79
* 1 358
+ 363 124
= 17 364
imp 365 79
all 366
imp 367 79
imp 368 79
imp 362 369
imp 370 79
imp 371 79
imp 355 372
imp 373 79
imp 374 79
imp 157 375
imp 376 79
imp 377 79
all 378
imp 379 79
imp 380 79
all 381
imp 382 79
v n12
s 384
= 104 385
imp 386 79
all 387
imp 388 79
imp 389 197
all 390
all 391
+ 277 1
s 139
s 394
* 395 5
s 396
= 393 397
imp 398 79
all 399
imp 400 79
* 1 397
+ 402 276
= 17 403
imp 404 79
all 405
imp 406 79
imp 407 79
imp 401 408
imp 409 79
imp 410 79
imp 392 411
imp 412 79
imp 413 79
imp 157 414
imp 415 79
imp 416 79
all 417
imp 418 79
imp 419 79
all 420
imp 421 79
= 76 0
= 17 0
imp 423 424
+ 39 1
= 426 98
imp 427 79
all 428
imp 429 79
= 7 105
imp 431 79
all 432
imp 433 79
* 98 76
+ 435 1
= 436 105
imp 437 79
imp 434 438
imp 439 79
imp 440 79
all 441
imp 442 79
imp 430 443
imp 444 79
imp 425 445
imp 446 79
+ 394 1
= 448 107
imp 449 79
all 450
imp 451 79
= 5 0
imp 452 453
+ 107 1
= 455 139
imp 456 79
all 457
imp 458 79
+ 240 76
= 460 202
v n18
= 104 462
imp 463 79
all 464
imp 465 79
imp 466 197
all 467
all 468
v n16
s 470
* 471 5
s 472
= 201 473
imp 474 79
all 475
imp 476 79
* 1 473
+ 478 105
= 17 479
imp 480 79
all 481
imp 482 79
imp 483 79
imp 477 484
imp 485 79
imp 486 79
imp 469 487
imp 488 79
imp 489 79
imp 157 490
imp 491 79
imp 492 79
all 493
imp 494 79
imp 495 79
all 496
imp 497 79
= 104 470
imp 499 79
all 500
imp 501 79
imp 502 197
all 503
all 504
v n14
s 506
* 507 5
s 508
= 239 509
imp 510 79
all 511
imp 512 79
* 1 509
+ 514 98
= 17 515
imp 516 79
all 517
imp 518 79
imp 519 79
imp 513 520
imp 521 79
imp 522 79
imp 505 523
imp 524 79
imp 525 79
imp 157 526
imp 527 79
imp 528 79
all 529
imp 530 79
imp 531 79
all 532
imp 533 79
* 47 105
= 535 17
imp 536 79
imp 304 537
imp 538 79
imp 539 79
imp 534 540
imp 541 79
imp 542 79
imp 498 543
imp 544 79
imp 545 79
imp 461 546
imp 547 79
imp 548 79
all 549
imp 550 79
imp 551 79
all 552
imp 553 79
imp 554 79
all 555
imp 556 79
imp 557 79
all 558
imp 559 79
imp 459 560
imp 561 79
imp 454 562
imp 563 79
s 107
* 565 506
s 566
= 7 567
imp 568 79
all 569
imp 570 79
* 1 567
+ 572 5
= 158 573
imp 574 79
all 575
imp 576 79
imp 577 79
imp 571 578
imp 579 79
= 105 70
imp 581 79
imp 580 582
imp 583 79
imp 584 79
imp 564 585
imp 586 79
imp 587 79
imp 447 588
imp 589 79
imp 590 79
imp 422 591
imp 592 79
imp 593 79
imp 383 594
imp 595 79
imp 596 79
all 597
imp 598 79
imp 599 79
all 600
imp 601 79
imp 602 79
all 603
imp 604 79
imp 605 79
all 606
imp 607 79
imp 608 79
all 609
imp 610 79
= 5 1
imp 611 612
imp 347 613
imp 102 614
all 615
all 616
all 617
= 426 144
imp 619 79
all 620
imp 621 79
+ 149 0
= 17 623
imp 624 79
all 625
imp 626 79
imp 627 79
imp 622 628
imp 629 79
* 106 5
s 631
= 239 632
imp 633 79
all 634
imp 635 79
* 1 632
+ 637 98
= 17 638
imp 639 79
all 640
imp 641 79
imp 642 79
imp 636 643
imp 644 79
= 7 276
imp 646 79
all 647
imp 648 79
* 96 98
s 650
= 104 651
imp 652 79
all 653
imp 654 79
* 1 651
+ 656 17
= 105 657
imp 658 79
all 659
imp 660 79
imp 661 79
imp 655 662
imp 663 79
* 106 384
s 665
= 104 666
imp 667 79
all 668
imp 669 79
* 1 666
+ 671 17
= 202 672
imp 673 79
all 674
imp 675 79
imp 676 79
imp 670 677
imp 678 79
+ 241 1
= 680 105
imp 681 79
all 682
imp 683 79
imp 684 131
= 133 240
imp 686 79
all 687
imp 688 79
= 138 506
v n19
= 104 691
imp 692 79
all 693
imp 694 79
imp 695 197
all 696
all 697
s 348
* 699 5
s 700
= 201 701
imp 702 79
all 703
imp 704 79
* 1 701
+ 706 105
= 17 707
imp 708 79
all 709
imp 710 79
imp 711 79
imp 705 712
imp 713 79
imp 714 79
imp 698 715
imp 716 79
imp 717 79
imp 157 718
imp 719 79
imp 720 79
all 721
imp 722 79
imp 723 79
all 724
imp 725 79
imp 726 313
imp 727 79
imp 728 79
imp 690 729
imp 730 79
imp 731 79
all 732
imp 733 79
imp 734 79
all 735
imp 736 79
imp 737 79
all 738
imp 739 79
imp 740 79
all 741
imp 742 79
imp 689 743
imp 744 79
imp 685 745
imp 746 79
= 17 47
imp 748 79
imp 747 749
imp 750 79
imp 751 79
imp 679 752
imp 753 79
imp 754 79
all 755
imp 756 79
imp 757 79
all 758
imp 759 79
s 18
+ 761 1
s 96
* 763 98
s 764
= 762 765
imp 766 79
all 767
imp 768 79
* 1 765
+ 770 18
= 105 771
imp 772 79
all 773
imp 774 79
imp 775 79
imp 769 776
imp 777 79
imp 778 79
imp 760 779
imp 780 79
imp 781 79
imp 664 782
imp 783 79
imp 784 79
all 785
imp 786 79
imp 787 79
all 788
imp 789 79
imp 649 790
all 791
imp 792 79
imp 645 793
imp 794 79
imp 795 79
imp 630 796
imp 797 79
imp 798 79
all 799
imp 800 79
imp 801 79
all 802
imp 803 79
= 97 632
imp 805 79
all 806
imp 807 79
+ 637 76
= 17 809
imp 810 79
all 811
imp 812 79
imp 813 79
imp 808 814
imp 815 79
v n21
= 104 817
imp 818 79
all 819
imp 820 79
imp 821 197
all 822
all 823
s 691
* 825 5
s 826
= 126 827
imp 828 79
all 829
imp 830 79
* 1 827
+ 832 124
= 17 833
imp 834 79
all 835
imp 836 79
imp 837 79
imp 831 838
imp 839 79
imp 840 79
imp 824 841
imp 842 79
imp 843 79
imp 157 844
imp 845 79
imp 846 79
all 847
imp 848 79
imp 849 79
all 850
imp 851 79
+ 507 1
= 853 107
imp 854 79
all 855
imp 856 79
imp 857 453
= 455 506
imp 859 79
all 860
imp 861 79
= 460 348
v n22
= 104 864
imp 865 79
all 866
imp 867 79
imp 868 197
all 869
all 870
v n20
s 872
* 873 5
s 874
= 201 875
imp 876 79
all 877
imp 878 79
* 1 875
+ 880 105
= 17 881
imp 882 79
all 883
imp 884 79
imp 885 79
imp 879 886
imp 887 79
imp 888 79
imp 871 889
imp 890 79
imp 891 79
imp 157 892
imp 893 79
imp 894 79
all 895
imp 896 79
imp 897 79
all 898
imp 899 79
imp 900 543
imp 901 79
imp 902 79
imp 863 903
imp 904 79
imp 905 79
all 906
imp 907 79
imp 908 79
all 909
imp 910 79
imp 911 79
all 912
imp 913 79
imp 914 79
all 915
imp 916 79
imp 862 917
imp 918 79
imp 858 919
imp 920 79
* 565 462
s 922
= 7 923
imp 924 79
all 925
imp 926 79
* 1 923
+ 928 5
= 691 929
imp 930 79
all 931
imp 932 79
imp 933 79
imp 927 934
imp 935 79
imp 936 582
imp 937 79
imp 938 79
imp 921 939
imp 940 79
imp 941 79
imp 447 942
imp 943 79
imp 944 79
imp 422 945
imp 946 79
imp 947 79
imp 852 948
imp 949 79
imp 950 79
all 951
imp 952 79
imp 953 79
all 954
imp 955 79
imp 956 79
all 957
imp 958 79
imp 959 79
all 960
imp 961 79
imp 962 79
all 963
imp 964 79
imp 965 779
imp 966 79
imp 967 79
imp 664 968
imp 969 79
imp 970 79
all 971
imp 972 79
imp 973 79
all 974
imp 975 79
imp 649 976
all 977
imp 978 79
imp 816 979
imp 980 79
imp 981 79
imp 630 982
imp 983 79
imp 984 79
all 985
imp 986 79
imp 987 79
all 988
imp 989 79
imp 990 612
imp 804 991
all 992
all 993
imp 618 994
all 995
all 996
all 997
all 998
all 999
all 1000
all 1001
imp 1002 1002
= 239 107
imp 1004 79
all 1005
imp 1006 79
= 104 139
imp 1008 79
all 1009
imp 1010 79
* 103 107
s 1012
= 7 1013
imp 1014 79
all 1015
imp 1016 79
* 1 1013
+ 1018 5
= 114 1019
imp 1020 79
all 1021
imp 1022 79
imp 1023 79
imp 1017 1024
imp 1025 79
= 126 701
imp 1027 79
all 1028
imp 1029 79
+ 706 124
= 17 1031
imp 1032 79
all 1033
imp 1034 79
imp 1035 79
imp 1030 1036
imp 1037 79
imp 1038 79
imp 698 1039
imp 1040 79
imp 1041 79
imp 157 1042
imp 1043 79
imp 1044 79
all 1045
imp 1046 79
imp 1047 79
all 1048
imp 1049 79
= 104 241
imp 1051 79
all 1052
imp 1053 79
imp 1054 197
all 1055
all 1056
s 114
s 1058
* 1059 5
s 1060
= 393 1061
imp 1062 79
all 1063
imp 1064 79
* 1 1061
+ 1066 276
= 17 1067
imp 1068 79
all 1069
imp 1070 79
imp 1071 79
imp 1065 1072
imp 1073 79
imp 1074 79
imp 1057 1075
imp 1076 79
imp 1077 79
imp 157 1078
imp 1079 79
imp 1080 79
all 1081
imp 1082 79
imp 1083 79
all 1084
imp 1085 79
= 126 124
imp 1087 79
all 1088
imp 1089 79
imp 1090 453
+ 124 1
= 1092 124
imp 1093 79
all 1094
imp 1095 79
+ 139 76
= 1097 139
= 239 205
imp 1099 79
all 1100
imp 1101 79
+ 210 98
= 17 1103
imp 1104 79
all 1105
imp 1106 79
imp 1107 79
imp 1102 1108
imp 1109 79
imp 1110 79
imp 200 1111
imp 1112 79
imp 1113 79
imp 157 1114
imp 1115 79
imp 1116 79
all 1117
imp 1118 79
imp 1119 79
all 1120
imp 1121 79
imp 1122 540
imp 1123 79
imp 1124 79
imp 230 1125
imp 1126 79
imp 1127 79
imp 1098 1128
imp 1129 79
imp 1130 79
all 1131
imp 1132 79
imp 1133 79
all 1134
imp 1135 79
imp 1136 79
all 1137
imp 1138 79
imp 1139 79
all 1140
imp 1141 79
imp 1096 1142
imp 1143 79
imp 1091 1144
imp 1145 79
* 125 470
s 1147
= 7 1148
imp 1149 79
all 1150
imp 1151 79
* 1 1148
+ 1153 5
= 348 1154
imp 1155 79
all 1156
imp 1157 79
imp 1158 79
imp 1152 1159
imp 1160 79
imp 1161 582
imp 1162 79
imp 1163 79
imp 1146 1164
imp 1165 79
imp 1166 79
imp 447 1167
imp 1168 79
imp 1169 79
imp 1086 1170
imp 1171 79
imp 1172 79
imp 1050 1173
imp 1174 79
imp 1175 79
all 1176
imp 1177 79
imp 1178 79
all 1179
imp 1180 79
imp 1181 79
all 1182
imp 1183 79
imp 1184 79
all 1185
imp 1186 79
imp 1187 79
all 1188
imp 1189 79
imp 1026 1190
imp 1011 1191
all 1192
all 1193
= 104 384
imp 1195 79
all 1196
imp 1197 79
imp 1198 197
all 1199
all 1200
* 394 5
s 1202
= 97 1203
imp 1204 79
all 1205
imp 1206 79
* 1 1203
+ 1208 76
= 17 1209
imp 1210 79
all 1211
imp 1212 79
imp 1213 79
imp 1207 1214
imp 1215 79
imp 1216 79
imp 1201 1217
imp 1218 79
imp 1219 79
imp 157 1220
imp 1221 79
imp 1222 79
all 1223
imp 1224 79
imp 1225 79
all 1226
imp 1227 79
* 277 107
s 1229
= 104 1230
imp 1231 79
all 1232
imp 1233 79
* 1 1230
+ 1235 17
= 114 1236
imp 1237 79
all 1238
imp 1239 79
imp 1240 79
imp 1234 1241
imp 1242 79
= 126 276
imp 1244 79
all 1245
imp 1246 79
imp 1247 131
+ 276 1
= 1249 124
imp 1250 79
all 1251
imp 1252 79
+ 114 76
= 1254 139
= 104 506
imp 1256 79
all 1257
imp 1258 79
imp 1259 197
all 1260
all 1261
* 385 5
s 1263
= 239 1264
imp 1265 79
all 1266
imp 1267 79
* 1 1264
+ 1269 98
= 17 1270
imp 1271 79
all 1272
imp 1273 79
imp 1274 79
imp 1268 1275
imp 1276 79
imp 1277 79
imp 1262 1278
imp 1279 79
imp 1280 79
imp 157 1281
imp 1282 79
imp 1283 79
all 1284
imp 1285 79
imp 1286 79
all 1287
imp 1288 79
imp 1289 310
imp 1290 79
imp 1291 79
imp 230 1292
imp 1293 79
imp 1294 79
imp 1255 1295
imp 1296 79
imp 1297 79
all 1298
imp 1299 79
imp 1300 79
all 1301
imp 1302 79
imp 1303 79
all 1304
imp 1305 79
imp 1306 79
all 1307
imp 1308 79
imp 1253 1309
imp 1310 79
imp 1248 1311
imp 1312 79
= 98 47
imp 1314 79
imp 1313 1315
imp 1316 79
imp 1317 79
imp 1243 1318
imp 1319 79
imp 1320 79
all 1321
imp 1322 79
imp 1323 79
all 1324
imp 1325 79
= 104 203
imp 1327 79
all 1328
imp 1329 79
imp 1330 197
all 1331
all 1332
s 241
* 1334 5
s 1335
= 393 1336
imp 1337 79
all 1338
imp 1339 79
* 1 1336
+ 1341 276
= 17 1342
imp 1343 79
all 1344
imp 1345 79
imp 1346 79
imp 1340 1347
imp 1348 79
imp 1349 79
imp 1333 1350
imp 1351 79
imp 1352 79
imp 157 1353
imp 1354 79
imp 1355 79
all 1356
imp 1357 79
imp 1358 79
all 1359
imp 1360 79
= 448 114
imp 1362 79
all 1363
imp 1364 79
imp 1365 453
+ 114 1
= 1367 139
imp 1368 79
all 1369
imp 1370 79
+ 384 76
= 1372 202
= 239 358
imp 1374 79
all 1375
imp 1376 79
+ 363 98
= 17 1378
imp 1379 79
all 1380
imp 1381 79
imp 1382 79
imp 1377 1383
imp 1384 79
imp 1385 79
imp 355 1386
imp 1387 79
imp 1388 79
imp 157 1389
imp 1390 79
imp 1391 79
all 1392
imp 1393 79
imp 1394 79
all 1395
imp 1396 79
imp 1397 540
imp 1398 79
imp 1399 79
imp 498 1400
imp 1401 79
imp 1402 79
imp 1373 1403
imp 1404 79
imp 1405 79
all 1406
imp 1407 79
imp 1408 79
all 1409
imp 1410 79
imp 1411 79
all 1412
imp 1413 79
imp 1414 79
all 1415
imp 1416 79
imp 1371 1417
imp 1418 79
imp 1366 1419
imp 1420 79
* 1058 506
s 1422
= 7 1423
imp 1424 79
all 1425
imp 1426 79
* 1 1423
+ 1428 5
= 158 1429
imp 1430 79
all 1431
imp 1432 79
imp 1433 79
imp 1427 1434
imp 1435 79
= 276 70
imp 1437 79
imp 1436 1438
imp 1439 79
imp 1440 79
imp 1421 1441
imp 1442 79
imp 1443 79
imp 447 1444
imp 1445 79
imp 1446 79
imp 1361 1447
imp 1448 79
imp 1449 79
imp 383 1450
imp 1451 79
imp 1452 79
all 1453
imp 1454 79
imp 1455 79
all 1456
imp 1457 79
imp 1458 79
all 1459
imp 1460 79
imp 1461 79
all 1462
imp 1463 79
imp 1464 79
all 1465
imp 1466 79
= 17 5
imp 1467 1468
imp 1326 1469
imp 1228 1470
imp 1194 1471
imp 1007 1472
all 1473
all 1474
all 1475
all 1476
all 1477
all 1478
all 1479
all 1480
all 1481
all 1482
imp 1483 1483
= 239 279
imp 1485 79
all 1486
imp 1487 79
+ 284 98
= 17 1489
imp 1490 79
all 1491
imp 1492 79
imp 1493 79
imp 1488 1494
imp 1495 79
= 7 124
imp 1497 79
all 1498
imp 1499 79
= 126 875
imp 1501 79
all 1502
imp 1503 79
+ 880 124
= 17 1505
imp 1506 79
all 1507
imp 1508 79
imp 1509 79
imp 1504 1510
imp 1511 79
imp 1512 79
imp 871 1513
imp 1514 79
imp 1515 79
imp 157 1516
imp 1517 79
imp 1518 79
all 1519
imp 1520 79
imp 1521 79
all 1522
imp 1523 79
+ 356 1
= 1525 107
imp 1526 79
all 1527
imp 1528 79
imp 1529 453
= 455 158
imp 1531 79
all 1532
imp 1533 79
= 460 462
v n23
= 104 1536
imp 1537 79
all 1538
imp 1539 79
imp 1540 197
all 1541
all 1542
s 817
* 1544 5
s 1545
= 201 1546
imp 1547 79
all 1548
imp 1549 79
* 1 1546
+ 1551 105
= 17 1552
imp 1553 79
all 1554
imp 1555 79
imp 1556 79
imp 1550 1557
imp 1558 79
imp 1559 79
imp 1543 1560
imp 1561 79
imp 1562 79
imp 157 1563
imp 1564 79
imp 1565 79
all 1566
imp 1567 79
imp 1568 79
all 1569
imp 1570 79
imp 1571 543
imp 1572 79
imp 1573 79
imp 1535 1574
imp 1575 79
imp 1576 79
all 1577
imp 1578 79
imp 1579 79
all 1580
imp 1581 79
imp 1582 79
all 1583
imp 1584 79
imp 1585 79
all 1586
imp 1587 79
imp 1534 1588
imp 1589 79
imp 1530 1590
imp 1591 79
* 565 691
s 1593
= 7 1594
imp 1595 79
all 1596
imp 1597 79
* 1 1594
+ 1599 5
= 872 1600
imp 1601 79
all 1602
imp 1603 79
imp 1604 79
imp 1598 1605
imp 1606 79
imp 1607 582
imp 1608 79
imp 1609 79
imp 1592 1610
imp 1611 79
imp 1612 79
imp 447 1613
imp 1614 79
imp 1615 79
imp 422 1616
imp 1617 79
imp 1618 79
imp 1524 1619
imp 1620 79
imp 1621 79
all 1622
imp 1623 79
imp 1624 79
all 1625
imp 1626 79
imp 1627 79
all 1628
imp 1629 79
imp 1630 79
all 1631
imp 1632 79
imp 1633 79
all 1634
imp 1635 79
imp 1636 779
imp 1637 79
imp 1638 79
imp 664 1639
imp 1640 79
imp 1641 79
all 1642
imp 1643 79
imp 1644 79
all 1645
imp 1646 79
imp 1500 1647
all 1648
imp 1649 79
imp 1496 1650
imp 1651 79
imp 1652 79
imp 630 1653
imp 1654 79
imp 1655 79
all 1656
imp 1657 79
imp 1658 79
all 1659
imp 1660 79
= 201 279
imp 1662 79
all 1663
imp 1664 79
+ 284 105
= 17 1666
imp 1667 79
all 1668
imp 1669 79
imp 1670 79
imp 1665 1671
imp 1672 79
* 106 202
s 1674
= 104 1675
imp 1676 79
all 1677
imp 1678 79
* 1 1675
+ 1680 17
= 506 1681
imp 1682 79
all 1683
imp 1684 79
imp 1685 79
imp 1679 1686
imp 1687 79
+ 385 1
= 1689 105
imp 1690 79
all 1691
imp 1692 79
imp 1693 131
= 133 384
imp 1695 79
all 1696
imp 1697 79
= 138 158
= 104 872
imp 1700 79
all 1701
imp 1702 79
imp 1703 197
all 1704
all 1705
s 462
* 1707 5
s 1708
= 201 1709
imp 1710 79
all 1711
imp 1712 79
* 1 1709
+ 1714 105
= 17 1715
imp 1716 79
all 1717
imp 1718 79
imp 1719 79
imp 1713 1720
imp 1721 79
imp 1722 79
imp 1706 1723
imp 1724 79
imp 1725 79
imp 157 1726
imp 1727 79
imp 1728 79
all 1729
imp 1730 79
imp 1731 79
all 1732
imp 1733 79
imp 1734 313
imp 1735 79
imp 1736 79
imp 1699 1737
imp 1738 79
imp 1739 79
all 1740
imp 1741 79
imp 1742 79
all 1743
imp 1744 79
imp 1745 79
all 1746
imp 1747 79
imp 1748 79
all 1749
imp 1750 79
imp 1698 1751
imp 1752 79
imp 1694 1753
imp 1754 79
imp 1755 749
imp 1756 79
imp 1757 79
imp 1688 1758
imp 1759 79
imp 1760 79
all 1761
imp 1762 79
imp 1763 79
all 1764
imp 1765 79
imp 1766 779
imp 1767 79
imp 1768 79
imp 664 1769
imp 1770 79
imp 1771 79
all 1772
imp 1773 79
imp 1774 79
all 1775
imp 1776 79
imp 1500 1777
all 1778
imp 1779 79
imp 1673 1780
imp 1781 79
imp 1782 79
imp 630 1783
imp 1784 79
imp 1785 79
all 1786
imp 1787 79
imp 1788 79
all 1789
imp 1790 79
* 125 5
s 1792
= 393 1793
imp 1794 79
all 1795
imp 1796 79
* 1 1793
+ 1798 276
= 17 1799
imp 1800 79
all 1801
imp 1802 79
imp 1803 79
imp 1797 1804
imp 1805 79
= 7 107
imp 1807 79
all 1808
imp 1809 79
* 106 506
s 1811
= 104 1812
imp 1813 79
all 1814
imp 1815 79
* 1 1812
+ 1817 17
= 158 1818
imp 1819 79
all 1820
imp 1821 79
imp 1822 79
imp 1816 1823
imp 1824 79
+ 203 1
= 1826 105
imp 1827 79
all 1828
imp 1829 79
imp 1830 131
= 133 202
imp 1832 79
all 1833
imp 1834 79
= 138 470
= 201 827
imp 1837 79
all 1838
imp 1839 79
+ 832 105
= 17 1841
imp 1842 79
all 1843
imp 1844 79
imp 1845 79
imp 1840 1846
imp 1847 79
imp 1848 79
imp 824 1849
imp 1850 79
imp 1851 79
imp 157 1852
imp 1853 79
imp 1854 79
all 1855
imp 1856 79
imp 1857 79
all 1858
imp 1859 79
imp 1860 313
imp 1861 79
imp 1862 79
imp 1836 1863
imp 1864 79
imp 1865 79
all 1866
imp 1867 79
imp 1868 79
all 1869
imp 1870 79
imp 1871 79
all 1872
imp 1873 79
imp 1874 79
all 1875
imp 1876 79
imp 1835 1877
imp 1878 79
imp 1831 1879
imp 1880 79
imp 1881 749
imp 1882 79
imp 1883 79
imp 1825 1884
imp 1885 79
imp 1886 79
all 1887
imp 1888 79
imp 1889 79
all 1890
imp 1891 79
imp 1892 779
imp 1893 79
imp 1894 79
imp 664 1895
imp 1896 79
imp 1897 79
all 1898
imp 1899 79
imp 1900 79
all 1901
imp 1902 79
imp 1810 1903
all 1904
imp 1905 79
imp 1806 1906
imp 1907 79
imp 1908 79
imp 630 1909
imp 1910 79
imp 1911 79
all 1912
imp 1913 79
imp 1914 79
all 1915
imp 1916 79
= 97 1793
imp 1918 79
all 1919
imp 1920 79
+ 1798 76
= 17 1922
imp 1923 79
all 1924
imp 1925 79
imp 1926 79
imp 1921 1927
imp 1928 79
= 126 1546
imp 1930 79
all 1931
imp 1932 79
+ 1551 124
= 17 1934
imp 1935 79
all 1936
imp 1937 79
imp 1938 79
imp 1933 1939
imp 1940 79
imp 1941 79
imp 1543 1942
imp 1943 79
imp 1944 79
imp 157 1945
imp 1946 79
imp 1947 79
all 1948
imp 1949 79
imp 1950 79
all 1951
imp 1952 79
+ 471 1
= 1954 107
imp 1955 79
all 1956
imp 1957 79
imp 1958 453
= 455 470
imp 1960 79
all 1961
imp 1962 79
= 460 691
v n24
= 104 1965
imp 1966 79
all 1967
imp 1968 79
imp 1969 197
all 1970
all 1971
s 864
* 1973 5
s 1974
= 201 1975
imp 1976 79
all 1977
imp 1978 79
* 1 1975
+ 1980 105
= 17 1981
imp 1982 79
all 1983
imp 1984 79
imp 1985 79
imp 1979 1986
imp 1987 79
imp 1988 79
imp 1972 1989
imp 1990 79
imp 1991 79
imp 157 1992
imp 1993 79
imp 1994 79
all 1995
imp 1996 79
imp 1997 79
all 1998
imp 1999 79
imp 2000 543
imp 2001 79
imp 2002 79
imp 1964 2003
imp 2004 79
imp 2005 79
all 2006
imp 2007 79
imp 2008 79
all 2009
imp 2010 79
imp 2011 79
all 2012
imp 2013 79
imp 2014 79
all 2015
imp 2016 79
imp 1963 2017
imp 2018 79
imp 1959 2019
imp 2020 79
* 565 872
s 2022
= 7 2023
imp 2024 79
all 2025
imp 2026 79
* 1 2023
+ 2028 5
= 817 2029
imp 2030 79
all 2031
imp 2032 79
imp 2033 79
imp 2027 2034
imp 2035 79
imp 2036 582
imp 2037 79
imp 2038 79
imp 2021 2039
imp 2040 79
imp 2041 79
imp 447 2042
imp 2043 79
imp 2044 79
imp 422 2045
imp 2046 79
imp 2047 79
imp 1953 2048
imp 2049 79
imp 2050 79
all 2051
imp 2052 79
imp 2053 79
all 2054
imp 2055 79
imp 2056 79
all 2057
imp 2058 79
imp 2059 79
all 2060
imp 2061 79
imp 2062 79
all 2063
imp 2064 79
imp 2065 779
imp 2066 79
imp 2067 79
imp 664 2068
imp 2069 79
imp 2070 79
all 2071
imp 2072 79
imp 2073 79
all 2074
imp 2075 79
imp 1810 2076
all 2077
imp 2078 79
imp 1929 2079
imp 2080 79
imp 2081 79
imp 630 2082
imp 2083 79
imp 2084 79
all 2085
imp 2086 79
imp 2087 79
all 2088
imp 2089 79
= 76 1
imp 2090 2091
imp 1917 2092
* 565 5
s 2094
= 239 2095
imp 2096 79
all 2097
imp 2098 79
* 1 2095
+ 2100 98
= 17 2101
imp 2102 79
all 2103
imp 2104 79
imp 2105 79
imp 2099 2106
imp 2107 79
= 7 114
imp 2109 79
all 2110
imp 2111 79
* 106 158
s 2113
= 104 2114
imp 2115 79
all 2116
imp 2117 79
* 1 2114
+ 2119 17
= 470 2120
imp 2121 79
all 2122
imp 2123 79
imp 2124 79
imp 2118 2125
imp 2126 79
= 853 105
imp 2128 79
all 2129
imp 2130 79
imp 2131 131
= 133 506
imp 2133 79
all 2134
imp 2135 79
= 138 348
imp 900 313
imp 2138 79
imp 2139 79
imp 2137 2140
imp 2141 79
imp 2142 79
all 2143
imp 2144 79
imp 2145 79
all 2146
imp 2147 79
imp 2148 79
all 2149
imp 2150 79
imp 2151 79
all 2152
imp 2153 79
imp 2136 2154
imp 2155 79
imp 2132 2156
imp 2157 79
imp 2158 749
imp 2159 79
imp 2160 79
imp 2127 2161
imp 2162 79
imp 2163 79
all 2164
imp 2165 79
imp 2166 79
all 2167
imp 2168 79
imp 2169 779
imp 2170 79
imp 2171 79
imp 664 2172
imp 2173 79
imp 2174 79
all 2175
imp 2176 79
imp 2177 79
all 2178
imp 2179 79
imp 2112 2180
all 2181
imp 2182 79
imp 2108 2183
imp 2184 79
imp 2185 79
imp 630 2186
imp 2187 79
imp 2188 79
all 2189
imp 2190 79
imp 2191 79
all 2192
imp 2193 79
= 97 2095
imp 2195 79
all 2196
imp 2197 79
+ 2100 76
= 17 2199
imp 2200 79
all 2201
imp 2202 79
imp 2203 79
imp 2198 2204
imp 2205 79
= 126 1975
imp 2207 79
all 2208
imp 2209 79
+ 1980 124
= 17 2211
imp 2212 79
all 2213
imp 2214 79
imp 2215 79
imp 2210 2216
imp 2217 79
imp 2218 79
imp 1972 2219
imp 2220 79
imp 2221 79
imp 157 2222
imp 2223 79
imp 2224 79
all 2225
imp 2226 79
imp 2227 79
all 2228
imp 2229 79
+ 699 1
= 2231 107
imp 2232 79
all 2233
imp 2234 79
imp 2235 453
= 455 348
imp 2237 79
all 2238
imp 2239 79
= 460 872
v n25
= 104 2242
imp 2243 79
all 2244
imp 2245 79
imp 2246 197
all 2247
all 2248
s 1536
* 2250 5
s 2251
= 201 2252
imp 2253 79
all 2254
imp 2255 79
* 1 2252
+ 2257 105
= 17 2258
imp 2259 79
all 2260
imp 2261 79
imp 2262 79
imp 2256 2263
imp 2264 79
imp 2265 79
imp 2249 2266
imp 2267 79
imp 2268 79
imp 157 2269
imp 2270 79
imp 2271 79
all 2272
imp 2273 79
imp 2274 79
all 2275
imp 2276 79
imp 2277 543
imp 2278 79
imp 2279 79
imp 2241 2280
imp 2281 79
imp 2282 79
all 2283
imp 2284 79
imp 2285 79
all 2286
imp 2287 79
imp 2288 79
all 2289
imp 2290 79
imp 2291 79
all 2292
imp 2293 79
imp 2240 2294
imp 2295 79
imp 2236 2296
imp 2297 79
* 565 817
s 2299
= 7 2300
imp 2301 79
all 2302
imp 2303 79
* 1 2300
+ 2305 5
= 864 2306
imp 2307 79
all 2308
imp 2309 79
imp 2310 79
imp 2304 2311
imp 2312 79
imp 2313 582
imp 2314 79
imp 2315 79
imp 2298 2316
imp 2317 79
imp 2318 79
imp 447 2319
imp 2320 79
imp 2321 79
imp 422 2322
imp 2323 79
imp 2324 79
imp 2230 2325
imp 2326 79
imp 2327 79
all 2328
imp 2329 79
imp 2330 79
all 2331
imp 2332 79
imp 2333 79
all 2334
imp 2335 79
imp 2336 79
all 2337
imp 2338 79
imp 2339 79
all 2340
imp 2341 79
imp 2342 779
imp 2343 79
imp 2344 79
imp 664 2345
imp 2346 79
imp 2347 79
all 2348
imp 2349 79
imp 2350 79
all 2351
imp 2352 79
imp 2112 2353
all 2354
imp 2355 79
imp 2206 2356
imp 2357 79
imp 2358 79
imp 630 2359
imp 2360 79
imp 2361 79
all 2362
imp 2363 79
imp 2364 79
all 2365
imp 2366 79
imp 2367 612
imp 2194 2368
all 2369
= 97 124
imp 2371 79
all 2372
imp 2373 79
* 106 240
s 2375
= 104 2376
imp 2377 79
all 2378
imp 2379 79
* 1 2376
+ 2381 17
= 384 2382
imp 2383 79
all 2384
imp 2385 79
imp 2386 79
imp 2380 2387
imp 2388 79
= 448 105
imp 2390 79
all 2391
imp 2392 79
imp 2393 131
= 133 139
imp 2395 79
all 2396
imp 2397 79
= 138 202
imp 498 313
imp 2400 79
imp 2401 79
imp 2399 2402
imp 2403 79
imp 2404 79
all 2405
imp 2406 79
imp 2407 79
all 2408
imp 2409 79
imp 2410 79
all 2411
imp 2412 79
imp 2413 79
all 2414
imp 2415 79
imp 2398 2416
imp 2417 79
imp 2394 2418
imp 2419 79
imp 2420 336
imp 2421 79
imp 2422 79
imp 2389 2423
imp 2424 79
imp 2425 79
all 2426
imp 2427 79
imp 2428 79
all 2429
imp 2430 79
= 126 1709
imp 2432 79
all 2433
imp 2434 79
+ 1714 124
= 17 2436
imp 2437 79
all 2438
imp 2439 79
imp 2440 79
imp 2435 2441
imp 2442 79
imp 2443 79
imp 1706 2444
imp 2445 79
imp 2446 79
imp 157 2447
imp 2448 79
imp 2449 79
all 2450
imp 2451 79
imp 2452 79
all 2453
imp 2454 79
= 1826 107
imp 2456 79
all 2457
imp 2458 79
imp 2459 453
= 455 202
imp 2461 79
all 2462
imp 2463 79
= 460 470
imp 1860 543
imp 2466 79
imp 2467 79
imp 2465 2468
imp 2469 79
imp 2470 79
all 2471
imp 2472 79
imp 2473 79
all 2474
imp 2475 79
imp 2476 79
all 2477
imp 2478 79
imp 2479 79
all 2480
imp 2481 79
imp 2464 2482
imp 2483 79
imp 2460 2484
imp 2485 79
* 565 348
s 2487
= 7 2488
imp 2489 79
all 2490
imp 2491 79
* 1 2488
+ 2493 5
= 462 2494
imp 2495 79
all 2496
imp 2497 79
imp 2498 79
imp 2492 2499
imp 2500 79
imp 2501 582
imp 2502 79
imp 2503 79
imp 2486 2504
imp 2505 79
imp 2506 79
imp 447 2507
imp 2508 79
imp 2509 79
imp 422 2510
imp 2511 79
imp 2512 79
imp 2455 2513
imp 2514 79
imp 2515 79
all 2516
imp 2517 79
imp 2518 79
all 2519
imp 2520 79
imp 2521 79
all 2522
imp 2523 79
imp 2524 79
all 2525
imp 2526 79
imp 2527 79
all 2528
imp 2529 79
imp 2530 612
imp 2431 2531
imp 2374 2532
all 2533
all 2534
all 2535
imp 747 336
imp 2537 79
imp 2538 79
imp 679 2539
imp 2540 79
imp 2541 79
all 2542
imp 2543 79
imp 2544 79
all 2545
imp 2546 79
imp 965 612
imp 2547 2548
imp 102 2549
all 2550
all 2551
all 2552
* 106 470
s 2554
= 104 2555
imp 2556 79
all 2557
imp 2558 79
* 1 2555
+ 2560 17
= 348 2561
imp 2562 79
all 2563
imp 2564 79
imp 2565 79
imp 2559 2566
imp 2567 79
= 1525 105
imp 2569 79
all 2570
imp 2571 79
imp 2572 131
= 133 158
imp 2574 79
all 2575
imp 2576 79
= 138 462
imp 1571 313
imp 2579 79
imp 2580 79
imp 2578 2581
imp 2582 79
imp 2583 79
all 2584
imp 2585 79
imp 2586 79
all 2587
imp 2588 79
imp 2589 79
all 2590
imp 2591 79
imp 2592 79
all 2593
imp 2594 79
imp 2577 2595
imp 2596 79
imp 2573 2597
imp 2598 79
imp 2599 749
imp 2600 79
imp 2601 79
imp 2568 2602
imp 2603 79
imp 2604 79
all 2605
imp 2606 79
imp 2607 79
all 2608
imp 2609 79
imp 2610 779
imp 2611 79
imp 2612 79
imp 664 2613
imp 2614 79
imp 2615 79
all 2616
imp 2617 79
imp 2618 79
all 2619
imp 2620 79
imp 649 2621
all 2622
imp 2623 79
imp 645 2624
imp 2625 79
imp 2626 79
imp 630 2627
imp 2628 79
imp 2629 79
all 2630
imp 2631 79
imp 2632 79
all 2633
imp 2634 79
= 126 2252
imp 2636 79
all 2637
imp 2638 79
+ 2257 124
= 17 2640
imp 2641 79
all 2642
imp 2643 79
imp 2644 79
imp 2639 2645
imp 2646 79
imp 2647 79
imp 2249 2648
imp 2649 79
imp 2650 79
imp 157 2651
imp 2652 79
imp 2653 79
all 2654
imp 2655 79
imp 2656 79
all 2657
imp 2658 79
+ 1707 1
= 2660 107
imp 2661 79
all 2662
imp 2663 79
imp 2664 453
= 455 462
imp 2666 79
all 2667
imp 2668 79
= 460 817
v n26
= 104 2671
imp 2672 79
all 2673
imp 2674 79
imp 2675 197
all 2676
all 2677
s 1965
* 2679 5
s 2680
= 201 2681
imp 2682 79
all 2683
imp 2684 79
* 1 2681
+ 2686 105
= 17 2687
imp 2688 79
all 2689
imp 2690 79
imp 2691 79
imp 2685 2692
imp 2693 79
imp 2694 79
imp 2678 2695
imp 2696 79
imp 2697 79
imp 157 2698
imp 2699 79
imp 2700 79
all 2701
imp 2702 79
imp 2703 79
all 2704
imp 2705 79
imp 2706 543
imp 2707 79
imp 2708 79
imp 2670 2709
imp 2710 79
imp 2711 79
all 2712
imp 2713 79
imp 2714 79
all 2715
imp 2716 79
imp 2717 79
all 2718
imp 2719 79
imp 2720 79
all 2721
imp 2722 79
imp 2669 2723
imp 2724 79
imp 2665 2725
imp 2726 79
* 565 864
s 2728
= 7 2729
imp 2730 79
all 2731
imp 2732 79
* 1 2729
+ 2734 5
= 1536 2735
imp 2736 79
all 2737
imp 2738 79
imp 2739 79
imp 2733 2740
imp 2741 79
imp 2742 582
imp 2743 79
imp 2744 79
imp 2727 2745
imp 2746 79
imp 2747 79
imp 447 2748
imp 2749 79
imp 2750 79
imp 422 2751
imp 2752 79
imp 2753 79
imp 2659 2754
imp 2755 79
imp 2756 79
all 2757
imp 2758 79
imp 2759 79
all 2760
imp 2761 79
imp 2762 79
all 2763
imp 2764 79
imp 2765 79
all 2766
imp 2767 79
imp 2768 79
all 2769
imp 2770 79
imp 2771 779
imp 2772 79
imp 2773 79
imp 664 2774
imp 2775 79
imp 2776 79
all 2777
imp 2778 79
imp 2779 79
all 2780
imp 2781 79
imp 649 2782
all 2783
imp 2784 79
imp 816 2785
imp 2786 79
imp 2787 79
imp 630 2788
imp 2789 79
imp 2790 79
all 2791
imp 2792 79
imp 2793 79
all 2794
imp 2795 79
imp 2796 612
imp 2635 2797
all 2798
all 2799
imp 2553 2800
imp 1688 339
imp 2802 79
imp 2803 79
all 2804
imp 2805 79
imp 2806 79
all 2807
imp 2808 79
imp 564 1610
imp 2810 79
imp 2811 79
imp 447 2812
imp 2813 79
imp 2814 79
imp 422 2815
imp 2816 79
imp 2817 79
imp 1524 2818
imp 2819 79
imp 2820 79
all 2821
imp 2822 79
imp 2823 79
all 2824
imp 2825 79
imp 2826 79
all 2827
imp 2828 79
imp 2829 79
all 2830
imp 2831 79
imp 2832 79
all 2833
imp 2834 79
imp 2835 612
imp 2809 2836
imp 102 2837
all 2838
all 2839
all 2840
* 106 348
s 2842
= 104 2843
imp 2844 79
all 2845
imp 2846 79
* 1 2843
+ 2848 17
= 462 2849
imp 2850 79
all 2851
imp 2852 79
imp 2853 79
imp 2847 2854
imp 2855 79
imp 2856 752
imp 2857 79
imp 2858 79
all 2859
imp 2860 79
imp 2861 79
all 2862
imp 2863 79
imp 2864 779
imp 2865 79
imp 2866 79
imp 664 2867
imp 2868 79
imp 2869 79
all 2870
imp 2871 79
imp 2872 79
all 2873
imp 2874 79
imp 649 2875
all 2876
imp 2877 79
imp 645 2878
imp 2879 79
imp 2880 79
imp 630 2881
imp 2882 79
imp 2883 79
all 2884
imp 2885 79
imp 2886 79
all 2887
imp 2888 79
= 126 2681
imp 2890 79
all 2891
imp 2892 79
+ 2686 124
= 17 2894
imp 2895 79
all 2896
imp 2897 79
imp 2898 79
imp 2893 2899
imp 2900 79
imp 2901 79
imp 2678 2902
imp 2903 79
imp 2904 79
imp 157 2905
imp 2906 79
imp 2907 79
all 2908
imp 2909 79
imp 2910 79
all 2911
imp 2912 79
* 565 1536
s 2914
= 7 2915
imp 2916 79
all 2917
imp 2918 79
* 1 2915
+ 2920 5
= 1965 2921
imp 2922 79
all 2923
imp 2924 79
imp 2925 79
imp 2919 2926
imp 2927 79
imp 2928 582
imp 2929 79
imp 2930 79
imp 921 2931
imp 2932 79
imp 2933 79
imp 447 2934
imp 2935 79
imp 2936 79
imp 422 2937
imp 2938 79
imp 2939 79
imp 2913 2940
imp 2941 79
imp 2942 79
all 2943
imp 2944 79
imp 2945 79
all 2946
imp 2947 79
imp 2948 79
all 2949
imp 2950 79
imp 2951 79
all 2952
imp 2953 79
imp 2954 79
all 2955
imp 2956 79
imp 2957 779
imp 2958 79
imp 2959 79
imp 664 2960
imp 2961 79
imp 2962 79
all 2963
imp 2964 79
imp 2965 79
all 2966
imp 2967 79
imp 649 2968
all 2969
imp 2970 79
imp 816 2971
imp 2972 79
imp 2973 79
imp 630 2974
imp 2975 79
imp 2976 79
all 2977
imp 2978 79
imp 2979 79
all 2980
imp 2981 79
imp 2982 612
imp 2889 2983
all 2984
all 2985
imp 2841 2986
all 2987
= 158 116
imp 2989 79
all 2990
imp 2991 79
imp 2992 79
imp 113 2993
imp 2994 79
imp 2995 339
imp 2996 79
imp 2997 79
all 2998
imp 2999 79
imp 3000 79
all 3001
imp 3002 79
imp 564 2039
imp 3004 79
imp 3005 79
imp 447 3006
imp 3007 79
imp 3008 79
imp 422 3009
imp 3010 79
imp 3011 79
imp 1953 3012
imp 3013 79
imp 3014 79
all 3015
imp 3016 79
imp 3017 79
all 3018
imp 3019 79
imp 3020 79
all 3021
imp 3022 79
imp 3023 79
all 3024
imp 3025 79
imp 3026 79
all 3027
imp 3028 79
imp 3029 612
imp 3003 3030
imp 102 3031
all 3032
all 3033
all 3034
= 691 672
imp 3036 79
all 3037
imp 3038 79
imp 3039 79
imp 670 3040
imp 3041 79
imp 3042 752
imp 3043 79
imp 3044 79
all 3045
imp 3046 79
imp 3047 79
all 3048
imp 3049 79
imp 3050 779
imp 3051 79
imp 3052 79
imp 664 3053
imp 3054 79
imp 3055 79
all 3056
imp 3057 79
imp 3058 79
all 3059
imp 3060 79
imp 649 3061
all 3062
imp 3063 79
imp 645 3064
imp 3065 79
imp 3066 79
imp 630 3067
imp 3068 79
imp 3069 79
all 3070
imp 3071 79
imp 3072 79
all 3073
imp 3074 79
v n27
= 104 3076
imp 3077 79
all 3078
imp 3079 79
imp 3080 197
all 3081
all 3082
s 2242
* 3084 5
s 3085
= 126 3086
imp 3087 79
all 3088
imp 3089 79
* 1 3086
+ 3091 124
= 17 3092
imp 3093 79
all 3094
imp 3095 79
imp 3096 79
imp 3090 3097
imp 3098 79
imp 3099 79
imp 3083 3100
imp 3101 79
imp 3102 79
imp 157 3103
imp 3104 79
imp 3105 79
all 3106
imp 3107 79
imp 3108 79
all 3109
imp 3110 79
* 565 1965
s 3112
= 7 3113
imp 3114 79
all 3115
imp 3116 79
* 1 3113
+ 3118 5
= 2242 3119
imp 3120 79
all 3121
imp 3122 79
imp 3123 79
imp 3117 3124
imp 3125 79
imp 3126 582
imp 3127 79
imp 3128 79
imp 921 3129
imp 3130 79
imp 3131 79
imp 447 3132
imp 3133 79
imp 3134 79
imp 422 3135
imp 3136 79
imp 3137 79
imp 3111 3138
imp 3139 79
imp 3140 79
all 3141
imp 3142 79
imp 3143 79
all 3144
imp 3145 79
imp 3146 79
all 3147
imp 3148 79
imp 3149 79
all 3150
imp 3151 79
imp 3152 79
all 3153
imp 3154 79
imp 3155 779
imp 3156 79
imp 3157 79
imp 664 3158
imp 3159 79
imp 3160 79
all 3161
imp 3162 79
imp 3163 79
all 3164
imp 3165 79
imp 649 3166
all 3167
imp 3168 79
imp 816 3169
imp 3170 79
imp 3171 79
imp 630 3172
imp 3173 79
imp 3174 79
all 3175
imp 3176 79
imp 3177 79
all 3178
imp 3179 79
imp 3180 612
imp 3075 3181
all 3182
all 3183
imp 3035 3184
all 3185
all 3186
imp 564 2316
imp 3188 79
imp 3189 79
imp 447 3190
imp 3191 79
imp 3192 79
imp 422 3193
imp 3194 79
imp 3195 79
imp 2230 3196
imp 3197 79
imp 3198 79
all 3199
imp 3200 79
imp 3201 79
all 3202
imp 3203 79
imp 3204 79
all 3205
imp 3206 79
imp 3207 79
all 3208
imp 3209 79
imp 3210 79
all 3211
imp 3212 79
imp 3213 612
imp 347 3214
imp 102 3215
all 3216
all 3217
all 3218
v n28
= 104 3220
imp 3221 79
all 3222
imp 3223 79
imp 3224 197
all 3225
all 3226
s 2671
* 3228 5
s 3229
= 126 3230
imp 3231 79
all 3232
imp 3233 79
* 1 3230
+ 3235 124
= 17 3236
imp 3237 79
all 3238
imp 3239 79
imp 3240 79
imp 3234 3241
imp 3242 79
imp 3243 79
imp 3227 3244
imp 3245 79
imp 3246 79
imp 157 3247
imp 3248 79
imp 3249 79
all 3250
imp 3251 79
imp 3252 79
all 3253
imp 3254 79
* 565 2242
s 3256
= 7 3257
imp 3258 79
all 3259
imp 3260 79
* 1 3257
+ 3262 5
= 2671 3263
imp 3264 79
all 3265
imp 3266 79
imp 3267 79
imp 3261 3268
imp 3269 79
imp 3270 582
imp 3271 79
imp 3272 79
imp 921 3273
imp 3274 79
imp 3275 79
imp 447 3276
imp 3277 79
imp 3278 79
imp 422 3279
imp 3280 79
imp 3281 79
imp 3255 3282
imp 3283 79
imp 3284 79
all 3285
imp 3286 79
imp 3287 79
all 3288
imp 3289 79
imp 3290 79
all 3291
imp 3292 79
imp 3293 79
all 3294
imp 3295 79
imp 3296 79
all 3297
imp 3298 79
imp 3299 779
imp 3300 79
imp 3301 79
imp 664 3302
imp 3303 79
imp 3304 79
all 3305
imp 3306 79
imp 3307 79
all 3308
imp 3309 79
imp 649 3310
all 3311
imp 3312 79
imp 816 3313
imp 3314 79
imp 3315 79
imp 630 3316
imp 3317 79
imp 3318 79
all 3319
imp 3320 79
imp 3321 79
all 3322
imp 3323 79
imp 3324 612
imp 804 3325
all 3326
all 3327
imp 3219 3328
all 3329
all 3330
all 3331
imp 564 2745
imp 3333 79
imp 3334 79
imp 447 3335
imp 3336 79
imp 3337 79
imp 422 3338
imp 3339 79
imp 3340 79
imp 383 3341
imp 3342 79
imp 3343 79
all 3344
imp 3345 79
imp 3346 79
all 3347
imp 3348 79
imp 3349 79
all 3350
imp 3351 79
imp 3352 79
all 3353
imp 3354 79
imp 3355 79
all 3356
imp 3357 79
imp 3358 612
imp 347 3359
imp 102 3360
all 3361
all 3362
all 3363
* 565 2671
s 3365
= 7 3366
imp 3367 79
all 3368
imp 3369 79
* 1 3366
+ 3371 5
= 3076 3372
imp 3373 79
all 3374
imp 3375 79
imp 3376 79
imp 3370 3377
imp 3378 79
imp 3379 582
imp 3380 79
imp 3381 79
imp 921 3382
imp 3383 79
imp 3384 79
imp 447 3385
imp 3386 79
imp 3387 79
imp 422 3388
imp 3389 79
imp 3390 79
imp 852 3391
imp 3392 79
imp 3393 79
all 3394
imp 3395 79
imp 3396 79
all 3397
imp 3398 79
imp 3399 79
all 3400
imp 3401 79
imp 3402 79
all 3403
imp 3404 79
imp 3405 79
all 3406
imp 3407 79
imp 3408 779
imp 3409 79
imp 3410 79
imp 664 3411
imp 3412 79
imp 3413 79
all 3414
imp 3415 79
imp 3416 79
all 3417
imp 3418 79
imp 649 3419
all 3420
imp 3421 79
imp 816 3422
imp 3423 79
imp 3424 79
imp 630 3425
imp 3426 79
imp 3427 79
all 3428
imp 3429 79
imp 3430 79
all 3431
imp 3432 79
imp 3433 612
imp 804 3434
all 3435
all 3436
imp 3364 3437
all 3438
all 3439
all 3440
all 3441
= 1965 573
imp 3443 79
all 3444
imp 3445 79
imp 3446 79
imp 571 3447
imp 3448 79
imp 3449 582
imp 3450 79
imp 3451 79
imp 564 3452
imp 3453 79
imp 3454 79
imp 447 3455
imp 3456 79
imp 3457 79
imp 422 3458
imp 3459 79
imp 3460 79
imp 383 3461
imp 3462 79
imp 3463 79
all 3464
imp 3465 79
imp 3466 79
all 3467
imp 3468 79
imp 3469 79
all 3470
imp 3471 79
imp 3472 79
all 3473
imp 3474 79
imp 3475 79
all 3476
imp 3477 79
imp 3478 612
imp 347 3479
imp 102 3480
all 3481
all 3482
all 3483
= 3220 929
imp 3485 79
all 3486
imp 3487 79
imp 3488 79
imp 927 3489
imp 3490 79
imp 3491 582
imp 3492 79
imp 3493 79
imp 921 3494
imp 3495 79
imp 3496 79
imp 447 3497
imp 3498 79
imp 3499 79
imp 422 3500
imp 3501 79
imp 3502 79
imp 852 3503
imp 3504 79
imp 3505 79
all 3506
imp 3507 79
imp 3508 79
all 3509
imp 3510 79
imp 3511 79
all 3512
imp 3513 79
imp 3514 79
all 3515
imp 3516 79
imp 3517 79
all 3518
imp 3519 79
imp 3520 779
imp 3521 79
imp 3522 79
imp 664 3523
imp 3524 79
imp 3525 79
all 3526
imp 3527 79
imp 3528 79
all 3529
imp 3530 79
imp 649 3531
all 3532
imp 3533 79
imp 816 3534
imp 3535 79
imp 3536 79
imp 630 3537
imp 3538 79
imp 3539 79
all 3540
imp 3541 79
imp 3542 79
all 3543
imp 3544 79
imp 3545 612
imp 804 3546
all 3547
all 3548
imp 3484 3549
all 3550
all 3551
all 3552
all 3553
all 3554
hyp
mp 1002 3556 3556
spec 1001 114 3557
spec 3555 107 3558
spec 3442 124 3559
spec 3332 276 3560
spec 3187 105 3561
spec 2988 98 3562
spec 2801 76 3563
= 393 205
imp 3565 79
all 3566
imp 3567 79
+ 210 276
= 17 3569
imp 3570 79
all 3571
imp 3572 79
imp 3573 79
imp 3568 3574
imp 3575 79
imp 3576 79
imp 200 3577
imp 3578 79
imp 3579 79
imp 157 3580
imp 3581 79
imp 3582 79
all 3583
imp 3584 79
imp 3585 79
all 3586
imp 3587 79
* 103 240
s 3589
= 7 3590
imp 3591 79
all 3592
imp 3593 79
* 1 3590
+ 3595 5
= 384 3596
imp 3597 79
all 3598
imp 3599 79
imp 3600 79
imp 3594 3601
imp 3602 79
* 125 691
s 3604
= 7 3605
imp 3606 79
all 3607
imp 3608 79
* 1 3605
+ 3610 5
= 872 3611
imp 3612 79
all 3613
imp 3614 79
imp 3615 79
imp 3609 3616
imp 3617 79
imp 3618 582
imp 3619 79
imp 3620 79
imp 1146 3621
imp 3622 79
imp 3623 79
imp 447 3624
imp 3625 79
imp 3626 79
imp 1086 3627
imp 3628 79
imp 3629 79
imp 1524 3630
imp 3631 79
imp 3632 79
all 3633
imp 3634 79
imp 3635 79
all 3636
imp 3637 79
imp 3638 79
all 3639
imp 3640 79
imp 3641 79
all 3642
imp 3643 79
imp 3644 79
all 3645
imp 3646 79
imp 3603 3647
imp 234 3648
all 3649
all 3650
= 97 240
imp 3652 79
all 3653
imp 3654 79
= 239 384
imp 3656 79
all 3657
imp 3658 79
* 103 384
s 3660
= 7 3661
imp 3662 79
all 3663
imp 3664 79
* 1 3661
+ 3666 5
= 202 3667
imp 3668 79
all 3669
imp 3670 79
imp 3671 79
imp 3665 3672
imp 3673 79
* 125 872
s 3675
= 7 3676
imp 3677 79
all 3678
imp 3679 79
* 1 3676
+ 3681 5
= 817 3682
imp 3683 79
all 3684
imp 3685 79
imp 3686 79
imp 3680 3687
imp 3688 79
imp 3689 582
imp 3690 79
imp 3691 79
imp 1146 3692
imp 3693 79
imp 3694 79
imp 447 3695
imp 3696 79
imp 3697 79
imp 1086 3698
imp 3699 79
imp 3700 79
imp 1953 3701
imp 3702 79
imp 3703 79
all 3704
imp 3705 79
imp 3706 79
all 3707
imp 3708 79
imp 3709 79
all 3710
imp 3711 79
imp 3712 79
all 3713
imp 3714 79
imp 3715 79
all 3716
imp 3717 79
imp 3674 3718
imp 1259 3719
all 3720
all 3721
= 97 509
imp 3723 79
all 3724
imp 3725 79
+ 514 76
= 17 3727
imp 3728 79
all 3729
imp 3730 79
imp 3731 79
imp 3726 3732
imp 3733 79
imp 3734 79
imp 505 3735
imp 3736 79
imp 3737 79
imp 157 3738
imp 3739 79
imp 3740 79
all 3741
imp 3742 79
imp 3743 79
all 3744
imp 3745 79
* 277 384
s 3747
= 104 3748
imp 3749 79
all 3750
imp 3751 79
* 1 3748
+ 3753 17
= 202 3754
imp 3755 79
all 3756
imp 3757 79
imp 3758 79
imp 3752 3759
imp 3760 79
= 680 276
imp 3762 79
all 3763
imp 3764 79
imp 3765 131
= 1249 240
imp 3767 79
all 3768
imp 3769 79
= 1254 506
imp 726 1292
imp 3772 79
imp 3773 79
imp 3771 3774
imp 3775 79
imp 3776 79
all 3777
imp 3778 79
imp 3779 79
all 3780
imp 3781 79
imp 3782 79
all 3783
imp 3784 79
imp 3785 79
all 3786
imp 3787 79
imp 3770 3788
imp 3789 79
imp 3766 3790
imp 3791 79
imp 3792 1315
imp 3793 79
imp 3794 79
imp 3761 3795
imp 3796 79
imp 3797 79
all 3798
imp 3799 79
imp 3800 79
all 3801
imp 3802 79
= 853 114
imp 3804 79
all 3805
imp 3806 79
imp 3807 453
= 1367 506
imp 3809 79
all 3810
imp 3811 79
= 1372 348
imp 900 1400
imp 3814 79
imp 3815 79
imp 3813 3816
imp 3817 79
imp 3818 79
all 3819
imp 3820 79
imp 3821 79
all 3822
imp 3823 79
imp 3824 79
all 3825
imp 3826 79
imp 3827 79
all 3828
imp 3829 79
imp 3812 3830
imp 3831 79
imp 3808 3832
imp 3833 79
* 1058 462
s 3835
= 7 3836
imp 3837 79
all 3838
imp 3839 79
* 1 3836
+ 3841 5
= 691 3842
imp 3843 79
all 3844
imp 3845 79
imp 3846 79
imp 3840 3847
imp 3848 79
imp 3849 1438
imp 3850 79
imp 3851 79
imp 3834 3852
imp 3853 79
imp 3854 79
imp 447 3855
imp 3856 79
imp 3857 79
imp 1361 3858
imp 3859 79
imp 3860 79
imp 852 3861
imp 3862 79
imp 3863 79
all 3864
imp 3865 79
imp 3866 79
all 3867
imp 3868 79
imp 3869 79
all 3870
imp 3871 79
imp 3872 79
all 3873
imp 3874 79
imp 3875 79
all 3876
imp 3877 79
imp 3878 1468
imp 3803 3879
imp 3746 3880
imp 3722 3881
imp 3659 3882
= 201 202
imp 3884 79
all 3885
imp 3886 79
* 103 202
s 3888
= 7 3889
imp 3890 79
all 3891
imp 3892 79
* 1 3889
+ 3894 5
= 506 3895
imp 3896 79
all 3897
imp 3898 79
imp 3899 79
imp 3893 3900
imp 3901 79
* 125 817
s 3903
= 7 3904
imp 3905 79
all 3906
imp 3907 79
* 1 3904
+ 3909 5
= 864 3910
imp 3911 79
all 3912
imp 3913 79
imp 3914 79
imp 3908 3915
imp 3916 79
imp 3917 582
imp 3918 79
imp 3919 79
imp 1146 3920
imp 3921 79
imp 3922 79
imp 447 3923
imp 3924 79
imp 3925 79
imp 1086 3926
imp 3927 79
imp 3928 79
imp 2230 3929
imp 3930 79
imp 3931 79
all 3932
imp 3933 79
imp 3934 79
all 3935
imp 3936 79
imp 3937 79
all 3938
imp 3939 79
imp 3940 79
all 3941
imp 3942 79
imp 3943 79
all 3944
imp 3945 79
imp 3902 3946
imp 162 3947
all 3948
all 3949
= 97 358
imp 3951 79
all 3952
imp 3953 79
+ 363 76
= 17 3955
imp 3956 79
all 3957
imp 3958 79
imp 3959 79
imp 3954 3960
imp 3961 79
imp 3962 79
imp 355 3963
imp 3964 79
imp 3965 79
imp 157 3966
imp 3967 79
imp 3968 79
all 3969
imp 3970 79
imp 3971 79
all 3972
imp 3973 79
* 125 202
s 3975
= 104 3976
imp 3977 79
all 3978
imp 3979 79
* 1 3976
+ 3981 17
= 506 3982
imp 3983 79
all 3984
imp 3985 79
imp 3986 79
imp 3980 3987
imp 3988 79
= 1689 124
imp 3990 79
all 3991
imp 3992 79
imp 3993 131
= 1092 384
imp 3995 79
all 3996
imp 3997 79
= 1097 158
imp 1122 310
imp 4000 79
imp 4001 79
imp 1734 4002
imp 4003 79
imp 4004 79
imp 3999 4005
imp 4006 79
imp 4007 79
all 4008
imp 4009 79
imp 4010 79
all 4011
imp 4012 79
imp 4013 79
all 4014
imp 4015 79
imp 4016 79
all 4017
imp 4018 79
imp 3998 4019
imp 4020 79
imp 3994 4021
imp 4022 79
= 105 47
imp 4024 79
imp 4023 4025
imp 4026 79
imp 4027 79
imp 3989 4028
imp 4029 79
imp 4030 79
all 4031
imp 4032 79
imp 4033 79
all 4034
imp 4035 79
= 104 507
imp 4037 79
all 4038
imp 4039 79
imp 4040 197
all 4041
all 4042
s 385
* 4044 5
s 4045
= 393 4046
imp 4047 79
all 4048
imp 4049 79
* 1 4046
+ 4051 276
= 17 4052
imp 4053 79
all 4054
imp 4055 79
imp 4056 79
imp 4050 4057
imp 4058 79
imp 4059 79
imp 4043 4060
imp 4061 79
imp 4062 79
imp 157 4063
imp 4064 79
imp 4065 79
all 4066
imp 4067 79
imp 4068 79
all 4069
imp 4070 79
= 1525 139
imp 4072 79
all 4073
imp 4074 79
imp 4075 453
+ 139 1
= 4077 158
imp 4078 79
all 4079
imp 4080 79
+ 202 76
= 4082 462
= 239 473
imp 4084 79
all 4085
imp 4086 79
+ 478 98
= 17 4088
imp 4089 79
all 4090
imp 4091 79
imp 4092 79
imp 4087 4093
imp 4094 79
imp 4095 79
imp 469 4096
imp 4097 79
imp 4098 79
imp 157 4099
imp 4100 79
imp 4101 79
all 4102
imp 4103 79
imp 4104 79
all 4105
imp 4106 79
imp 4107 540
imp 4108 79
imp 4109 79
imp 1571 4110
imp 4111 79
imp 4112 79
imp 4083 4113
imp 4114 79
imp 4115 79
all 4116
imp 4117 79
imp 4118 79
all 4119
imp 4120 79
imp 4121 79
all 4122
imp 4123 79
imp 4124 79
all 4125
imp 4126 79
imp 4081 4127
imp 4128 79
imp 4076 4129
imp 4130 79
* 394 691
s 4132
= 7 4133
imp 4134 79
all 4135
imp 4136 79
* 1 4133
+ 4138 5
= 872 4139
imp 4140 79
all 4141
imp 4142 79
imp 4143 79
imp 4137 4144
imp 4145 79
imp 4146 1438
imp 4147 79
imp 4148 79
imp 4131 4149
imp 4150 79
imp 4151 79
imp 447 4152
imp 4153 79
imp 4154 79
imp 4071 4155
imp 4156 79
imp 4157 79
imp 1524 4158
imp 4159 79
imp 4160 79
all 4161
imp 4162 79
imp 4163 79
all 4164
imp 4165 79
imp 4166 79
all 4167
imp 4168 79
imp 4169 79
all 4170
imp 4171 79
imp 4172 79
all 4173
imp 4174 79
= 76 5
imp 4175 4176
imp 4036 4177
imp 3974 4178
imp 3950 4179
imp 3887 4180
all 4181
= 393 506
imp 4183 79
all 4184
imp 4185 79
* 103 506
s 4187
= 7 4188
imp 4189 79
all 4190
imp 4191 79
* 1 4188
+ 4193 5
= 158 4194
imp 4195 79
all 4196
imp 4197 79
imp 4198 79
imp 4192 4199
imp 4200 79
* 125 864
s 4202
= 7 4203
imp 4204 79
all 4205
imp 4206 79
* 1 4203
+ 4208 5
= 1536 4209
imp 4210 79
all 4211
imp 4212 79
imp 4213 79
imp 4207 4214
imp 4215 79
imp 4216 582
imp 4217 79
imp 4218 79
imp 1146 4219
imp 4220 79
imp 4221 79
imp 447 4222
imp 4223 79
imp 4224 79
imp 1086 4225
imp 4226 79
imp 4227 79
imp 2659 4228
imp 4229 79
imp 4230 79
all 4231
imp 4232 79
imp 4233 79
all 4234
imp 4235 79
imp 4236 79
all 4237
imp 4238 79
imp 4239 79
all 4240
imp 4241 79
imp 4242 79
all 4243
imp 4244 79
imp 4201 4245
imp 502 4246
all 4247
all 4248
= 97 473
imp 4250 79
all 4251
imp 4252 79
+ 478 76
= 17 4254
imp 4255 79
all 4256
imp 4257 79
imp 4258 79
imp 4253 4259
imp 4260 79
imp 4261 79
imp 469 4262
imp 4263 79
imp 4264 79
imp 157 4265
imp 4266 79
imp 4267 79
all 4268
imp 4269 79
imp 4270 79
all 4271
imp 4272 79
= 104 567
imp 4274 79
all 4275
imp 4276 79
+ 572 17
= 158 4278
imp 4279 79
all 4280
imp 4281 79
imp 4282 79
imp 4277 4283
imp 4284 79
imp 2459 131
imp 534 310
imp 4287 79
imp 4288 79
imp 1860 4289
imp 4290 79
imp 4291 79
imp 2465 4292
imp 4293 79
imp 4294 79
all 4295
imp 4296 79
imp 4297 79
all 4298
imp 4299 79
imp 4300 79
all 4301
imp 4302 79
imp 4303 79
all 4304
imp 4305 79
imp 2464 4306
imp 4307 79
imp 4286 4308
imp 4309 79
imp 4310 1315
imp 4311 79
imp 4312 79
imp 4285 4313
imp 4314 79
imp 4315 79
all 4316
imp 4317 79
imp 4318 79
all 4319
imp 4320 79
= 104 356
imp 4322 79
all 4323
imp 4324 79
imp 4325 197
all 4326
all 4327
s 203
* 4329 5
s 4330
= 393 4331
imp 4332 79
all 4333
imp 4334 79
* 1 4331
+ 4336 276
= 17 4337
imp 4338 79
all 4339
imp 4340 79
imp 4341 79
imp 4335 4342
imp 4343 79
imp 4344 79
imp 4328 4345
imp 4346 79
imp 4347 79
imp 157 4348
imp 4349 79
imp 4350 79
all 4351
imp 4352 79
imp 4353 79
all 4354
imp 4355 79
= 1954 240
imp 4357 79
all 4358
imp 4359 79
imp 4360 453
+ 240 1
= 4362 470
imp 4363 79
all 4364
imp 4365 79
+ 506 76
= 4367 691
= 239 701
imp 4369 79
all 4370
imp 4371 79
+ 706 98
= 17 4373
imp 4374 79
all 4375
imp 4376 79
imp 4377 79
imp 4372 4378
imp 4379 79
imp 4380 79
imp 698 4381
imp 4382 79
imp 4383 79
imp 157 4384
imp 4385 79
imp 4386 79
all 4387
imp 4388 79
imp 4389 79
all 4390
imp 4391 79
imp 4392 540
imp 4393 79
imp 4394 79
imp 2000 4395
imp 4396 79
imp 4397 79
imp 4368 4398
imp 4399 79
imp 4400 79
all 4401
imp 4402 79
imp 4403 79
all 4404
imp 4405 79
imp 4406 79
all 4407
imp 4408 79
imp 4409 79
all 4410
imp 4411 79
imp 4366 4412
imp 4413 79
imp 4361 4414
imp 4415 79
* 241 872
s 4417
= 7 4418
imp 4419 79
all 4420
imp 4421 79
* 1 4418
+ 4423 5
= 817 4424
imp 4425 79
all 4426
imp 4427 79
imp 4428 79
imp 4422 4429
imp 4430 79
imp 4431 1438
imp 4432 79
imp 4433 79
imp 4416 4434
imp 4435 79
imp 4436 79
imp 447 4437
imp 4438 79
imp 4439 79
imp 4356 4440
imp 4441 79
imp 4442 79
imp 1953 4443
imp 4444 79
imp 4445 79
all 4446
imp 4447 79
imp 4448 79
all 4449
imp 4450 79
imp 4451 79
all 4452
imp 4453 79
imp 4454 79
all 4455
imp 4456 79
imp 4457 79
all 4458
imp 4459 79
imp 4460 1468
imp 4321 4461
imp 4273 4462
imp 4249 4463
imp 4186 4464
all 4465
all 4466
= 239 158
imp 4468 79
all 4469
imp 4470 79
* 103 158
s 4472
= 7 4473
imp 4474 79
all 4475
imp 4476 79
* 1 4473
+ 4478 5
= 470 4479
imp 4480 79
all 4481
imp 4482 79
imp 4483 79
imp 4477 4484
imp 4485 79
* 125 1536
s 4487
= 7 4488
imp 4489 79
all 4490
imp 4491 79
* 1 4488
+ 4493 5
= 1965 4494
imp 4495 79
all 4496
imp 4497 79
imp 4498 79
imp 4492 4499
imp 4500 79
imp 4501 582
imp 4502 79
imp 4503 79
imp 1146 4504
imp 4505 79
imp 4506 79
imp 447 4507
imp 4508 79
imp 4509 79
imp 1086 4510
imp 4511 79
imp 4512 79
imp 2913 4513
imp 4514 79
imp 4515 79
all 4516
imp 4517 79
imp 4518 79
all 4519
imp 4520 79
imp 4521 79
all 4522
imp 4523 79
imp 4524 79
all 4525
imp 4526 79
imp 4527 79
all 4528
imp 4529 79
imp 4486 4530
imp 352 4531
all 4532
all 4533
= 97 701
imp 4535 79
all 4536
imp 4537 79
+ 706 76
= 17 4539
imp 4540 79
all 4541
imp 4542 79
imp 4543 79
imp 4538 4544
imp 4545 79
imp 4546 79
imp 698 4547
imp 4548 79
imp 4549 79
imp 157 4550
imp 4551 79
imp 4552 79
all 4553
imp 4554 79
imp 4555 79
all 4556
imp 4557 79
* 277 158
s 4559
= 104 4560
imp 4561 79
all 4562
imp 4563 79
* 1 4560
+ 4565 17
= 470 4566
imp 4567 79
all 4568
imp 4569 79
imp 4570 79
imp 4564 4571
imp 4572 79
= 853 276
imp 4574 79
all 4575
imp 4576 79
imp 4577 131
= 1249 506
imp 4579 79
all 4580
imp 4581 79
= 1254 348
imp 900 1292
imp 4584 79
imp 4585 79
imp 4583 4586
imp 4587 79
imp 4588 79
all 4589
imp 4590 79
imp 4591 79
all 4592
imp 4593 79
imp 4594 79
all 4595
imp 4596 79
imp 4597 79
all 4598
imp 4599 79
imp 4582 4600
imp 4601 79
imp 4578 4602
imp 4603 79
imp 4604 1315
imp 4605 79
imp 4606 79
imp 4573 4607
imp 4608 79
imp 4609 79
all 4610
imp 4611 79
imp 4612 79
all 4613
imp 4614 79
= 2231 114
imp 4616 79
all 4617
imp 4618 79
imp 4619 453
= 1367 348
imp 4621 79
all 4622
imp 4623 79
= 1372 872
imp 2277 1400
imp 4626 79
imp 4627 79
imp 4625 4628
imp 4629 79
imp 4630 79
all 4631
imp 4632 79
imp 4633 79
all 4634
imp 4635 79
imp 4636 79
all 4637
imp 4638 79
imp 4639 79
all 4640
imp 4641 79
imp 4624 4642
imp 4643 79
imp 4620 4644
imp 4645 79
* 1058 817
s 4647
= 7 4648
imp 4649 79
all 4650
imp 4651 79
* 1 4648
+ 4653 5
= 864 4654
imp 4655 79
all 4656
imp 4657 79
imp 4658 79
imp 4652 4659
imp 4660 79
imp 4661 1438
imp 4662 79
imp 4663 79
imp 4646 4664
imp 4665 79
imp 4666 79
imp 447 4667
imp 4668 79
imp 4669 79
imp 1361 4670
imp 4671 79
imp 4672 79
imp 2230 4673
imp 4674 79
imp 4675 79
all 4676
imp 4677 79
imp 4678 79
all 4679
imp 4680 79
imp 4681 79
all 4682
imp 4683 79
imp 4684 79
all 4685
imp 4686 79
imp 4687 79
all 4688
imp 4689 79
imp 4690 1468
imp 4615 4691
imp 4558 4692
imp 4534 4693
imp 4471 4694
all 4695
all 4696
all 4697
= 239 470
imp 4699 79
all 4700
imp 4701 79
* 103 470
s 4703
= 7 4704
imp 4705 79
all 4706
imp 4707 79
* 1 4704
+ 4709 5
= 348 4710
imp 4711 79
all 4712
imp 4713 79
imp 4714 79
imp 4708 4715
imp 4716 79
* 125 1965
s 4718
= 7 4719
imp 4720 79
all 4721
imp 4722 79
* 1 4719
+ 4724 5
= 2242 4725
imp 4726 79
all 4727
imp 4728 79
imp 4729 79
imp 4723 4730
imp 4731 79
imp 4732 582
imp 4733 79
imp 4734 79
imp 1146 4735
imp 4736 79
imp 4737 79
imp 447 4738
imp 4739 79
imp 4740 79
imp 1086 4741
imp 4742 79
imp 4743 79
imp 3111 4744
imp 4745 79
imp 4746 79
all 4747
imp 4748 79
imp 4749 79
all 4750
imp 4751 79
imp 4752 79
all 4753
imp 4754 79
imp 4755 79
all 4756
imp 4757 79
imp 4758 79
all 4759
imp 4760 79
imp 4717 4761
imp 466 4762
all 4763
all 4764
= 97 1709
imp 4766 79
all 4767
imp 4768 79
+ 1714 76
= 17 4770
imp 4771 79
all 4772
imp 4773 79
imp 4774 79
imp 4769 4775
imp 4776 79
imp 4777 79
imp 1706 4778
imp 4779 79
imp 4780 79
imp 157 4781
imp 4782 79
imp 4783 79
all 4784
imp 4785 79
imp 4786 79
all 4787
imp 4788 79
* 277 470
s 4790
= 104 4791
imp 4792 79
all 4793
imp 4794 79
* 1 4791
+ 4796 17
= 348 4797
imp 4798 79
all 4799
imp 4800 79
imp 4801 79
imp 4795 4802
imp 4803 79
imp 4804 1318
imp 4805 79
imp 4806 79
all 4807
imp 4808 79
imp 4809 79
all 4810
imp 4811 79
* 1058 864
s 4813
= 7 4814
imp 4815 79
all 4816
imp 4817 79
* 1 4814
+ 4819 5
= 1536 4820
imp 4821 79
all 4822
imp 4823 79
imp 4824 79
imp 4818 4825
imp 4826 79
imp 4827 1438
imp 4828 79
imp 4829 79
imp 1421 4830
imp 4831 79
imp 4832 79
imp 447 4833
imp 4834 79
imp 4835 79
imp 1361 4836
imp 4837 79
imp 4838 79
imp 2659 4839
imp 4840 79
imp 4841 79
all 4842
imp 4843 79
imp 4844 79
all 4845
imp 4846 79
imp 4847 79
all 4848
imp 4849 79
imp 4850 79
all 4851
imp 4852 79
imp 4853 79
all 4854
imp 4855 79
imp 4856 1468
imp 4812 4857
imp 4789 4858
imp 4765 4859
imp 4702 4860
all 4861
all 4862
all 4863
all 4864
= 239 348
imp 4866 79
all 4867
imp 4868 79
= 462 1019
imp 4870 79
all 4871
imp 4872 79
imp 4873 79
imp 1017 4874
imp 4875 79
* 125 2242
s 4877
= 7 4878
imp 4879 79
all 4880
imp 4881 79
* 1 4878
+ 4883 5
= 2671 4884
imp 4885 79
all 4886
imp 4887 79
imp 4888 79
imp 4882 4889
imp 4890 79
imp 4891 582
imp 4892 79
imp 4893 79
imp 1146 4894
imp 4895 79
imp 4896 79
imp 447 4897
imp 4898 79
imp 4899 79
imp 1086 4900
imp 4901 79
imp 4902 79
imp 3255 4903
imp 4904 79
imp 4905 79
all 4906
imp 4907 79
imp 4908 79
all 4909
imp 4910 79
imp 4911 79
all 4912
imp 4913 79
imp 4914 79
all 4915
imp 4916 79
imp 4917 79
all 4918
imp 4919 79
imp 4876 4920
imp 695 4921
all 4922
all 4923
= 97 827
imp 4925 79
all 4926
imp 4927 79
+ 832 76
= 17 4929
imp 4930 79
all 4931
imp 4932 79
imp 4933 79
imp 4928 4934
imp 4935 79
imp 4936 79
imp 824 4937
imp 4938 79
imp 4939 79
imp 157 4940
imp 4941 79
imp 4942 79
all 4943
imp 4944 79
imp 4945 79
all 4946
imp 4947 79
= 462 1236
imp 4949 79
all 4950
imp 4951 79
imp 4952 79
imp 1234 4953
imp 4954 79
imp 4955 1318
imp 4956 79
imp 4957 79
all 4958
imp 4959 79
imp 4960 79
all 4961
imp 4962 79
* 1058 1536
s 4964
= 7 4965
imp 4966 79
all 4967
imp 4968 79
* 1 4965
+ 4970 5
= 1965 4971
imp 4972 79
all 4973
imp 4974 79
imp 4975 79
imp 4969 4976
imp 4977 79
imp 4978 1438
imp 4979 79
imp 4980 79
imp 1421 4981
imp 4982 79
imp 4983 79
imp 447 4984
imp 4985 79
imp 4986 79
imp 1361 4987
imp 4988 79
imp 4989 79
imp 2913 4990
imp 4991 79
imp 4992 79
all 4993
imp 4994 79
imp 4995 79
all 4996
imp 4997 79
imp 4998 79
all 4999
imp 5000 79
imp 5001 79
all 5002
imp 5003 79
imp 5004 79
all 5005
imp 5006 79
imp 5007 1468
imp 4963 5008
imp 4948 5009
imp 4924 5010
imp 4869 5011
all 5012
all 5013
all 5014
all 5015
all 5016
= 239 462
imp 5018 79
all 5019
imp 5020 79
v n29
= 104 5022
imp 5023 79
all 5024
imp 5025 79
imp 5026 197
all 5027
all 5028
s 3076
* 5030 5
s 5031
= 126 5032
imp 5033 79
all 5034
imp 5035 79
* 1 5032
+ 5037 124
= 17 5038
imp 5039 79
all 5040
imp 5041 79
imp 5042 79
imp 5036 5043
imp 5044 79
imp 5045 79
imp 5029 5046
imp 5047 79
imp 5048 79
imp 157 5049
imp 5050 79
imp 5051 79
all 5052
imp 5053 79
imp 5054 79
all 5055
imp 5056 79
* 125 2671
s 5058
= 7 5059
imp 5060 79
all 5061
imp 5062 79
* 1 5059
+ 5064 5
= 3076 5065
imp 5066 79
all 5067
imp 5068 79
imp 5069 79
imp 5063 5070
imp 5071 79
imp 5072 582
imp 5073 79
imp 5074 79
imp 1146 5075
imp 5076 79
imp 5077 79
imp 447 5078
imp 5079 79
imp 5080 79
imp 1086 5081
imp 5082 79
imp 5083 79
imp 5057 5084
imp 5085 79
imp 5086 79
all 5087
imp 5088 79
imp 5089 79
all 5090
imp 5091 79
imp 5092 79
all 5093
imp 5094 79
imp 5095 79
all 5096
imp 5097 79
imp 5098 79
all 5099
imp 5100 79
imp 1026 5101
imp 1703 5102
all 5103
all 5104
= 97 875
imp 5106 79
all 5107
imp 5108 79
+ 880 76
= 17 5110
imp 5111 79
all 5112
imp 5113 79
imp 5114 79
imp 5109 5115
imp 5116 79
imp 5117 79
imp 871 5118
imp 5119 79
imp 5120 79
imp 157 5121
imp 5122 79
imp 5123 79
all 5124
imp 5125 79
imp 5126 79
all 5127
imp 5128 79
* 1058 1965
s 5130
= 7 5131
imp 5132 79
all 5133
imp 5134 79
* 1 5131
+ 5136 5
= 2242 5137
imp 5138 79
all 5139
imp 5140 79
imp 5141 79
imp 5135 5142
imp 5143 79
imp 5144 1438
imp 5145 79
imp 5146 79
imp 1421 5147
imp 5148 79
imp 5149 79
imp 447 5150
imp 5151 79
imp 5152 79
imp 1361 5153
imp 5154 79
imp 5155 79
imp 3111 5156
imp 5157 79
imp 5158 79
all 5159
imp 5160 79
imp 5161 79
all 5162
imp 5163 79
imp 5164 79
all 5165
imp 5166 79
imp 5167 79
all 5168
imp 5169 79
imp 5170 79
all 5171
imp 5172 79
imp 5173 1468
imp 1326 5174
imp 5129 5175
imp 5105 5176
imp 5021 5177
all 5178
all 5179
all 5180
all 5181
all 5182
all 5183
* 125 3076
s 5185
= 7 5186
imp 5187 79
all 5188
imp 5189 79
* 1 5186
+ 5191 5
= 3220 5192
imp 5193 79
all 5194
imp 5195 79
imp 5196 79
imp 5190 5197
imp 5198 79
imp 5199 582
imp 5200 79
imp 5201 79
imp 1146 5202
imp 5203 79
imp 5204 79
imp 447 5205
imp 5206 79
imp 5207 79
imp 1086 5208
imp 5209 79
imp 5210 79
imp 1050 5211
imp 5212 79
imp 5213 79
all 5214
imp 5215 79
imp 5216 79
all 5217
imp 5218 79
imp 5219 79
all 5220
imp 5221 79
imp 5222 79
all 5223
imp 5224 79
imp 5225 79
all 5226
imp 5227 79
imp 1026 5228
imp 1011 5229
all 5230
all 5231
* 1058 2242
s 5233
= 7 5234
imp 5235 79
all 5236
imp 5237 79
* 1 5234
+ 5239 5
= 2671 5240
imp 5241 79
all 5242
imp 5243 79
imp 5244 79
imp 5238 5245
imp 5246 79
imp 5247 1438
imp 5248 79
imp 5249 79
imp 1421 5250
imp 5251 79
imp 5252 79
imp 447 5253
imp 5254 79
imp 5255 79
imp 1361 5256
imp 5257 79
imp 5258 79
imp 383 5259
imp 5260 79
imp 5261 79
all 5262
imp 5263 79
imp 5264 79
all 5265
imp 5266 79
imp 5267 79
all 5268
imp 5269 79
imp 5270 79
all 5271
imp 5272 79
imp 5273 79
all 5274
imp 5275 79
imp 5276 1468
imp 1326 5277
imp 1228 5278
imp 5232 5279
imp 1007 5280
all 5281
all 5282
all 5283
all 5284
all 5285
all 5286
all 5287
= 5022 1154
imp 5289 79
all 5290
imp 5291 79
imp 5292 79
imp 1152 5293
imp 5294 79
imp 5295 582
imp 5296 79
imp 5297 79
imp 1146 5298
imp 5299 79
imp 5300 79
imp 447 5301
imp 5302 79
imp 5303 79
imp 1086 5304
imp 5305 79
imp 5306 79
imp 1050 5307
imp 5308 79
imp 5309 79
all 5310
imp 5311 79
imp 5312 79
all 5313
imp 5314 79
imp 5315 79
all 5316
imp 5317 79
imp 5318 79
all 5319
imp 5320 79
imp 5321 79
all 5322
imp 5323 79
imp 1026 5324
imp 1011 5325
all 5326
all 5327
= 3076 1429
imp 5329 79
all 5330
imp 5331 79
imp 5332 79
imp 1427 5333
imp 5334 79
imp 5335 1438
imp 5336 79
imp 5337 79
imp 1421 5338
imp 5339 79
imp 5340 79
imp 447 5341
imp 5342 79
imp 5343 79
imp 1361 5344
imp 5345 79
imp 5346 79
imp 383 5347
imp 5348 79
imp 5349 79
all 5350
imp 5351 79
imp 5352 79
all 5353
imp 5354 79
imp 5355 79
all 5356
imp 5357 79
imp 5358 79
all 5359
imp 5360 79
imp 5361 79
all 5362
imp 5363 79
imp 5364 1468
imp 1326 5365
imp 1228 5366
imp 5328 5367
imp 1007 5368
all 5369
all 5370
all 5371
all 5372
all 5373
all 5374
all 5375
all 5376
mp 1483 3556 3556
spec 1482 384 5378
spec 5377 240 5379
spec 5288 139 5380
spec 5184 114 5381
spec 5017 107 5382
spec 4865 124 5383
spec 4698 17 5384
spec 4467 5 5385
spec 4182 1 5386
spec 3883 76 5387
= 1092 240
imp 5389 79
all 5390
imp 5391 79
= 455 5
imp 5393 79
all 5394
imp 5395 79
= 239 5
imp 5397 79
all 5398
imp 5399 79
imp 5396 5400
imp 1007 5401
= 201 17
imp 5403 79
all 5404
imp 5405 79
= 201 5
imp 5407 79
all 5408
imp 5409 79
imp 86 5410
imp 5406 5411
all 5412
spec 94 103 3556
spec 5413 276 5414
spec 5402 139 5415
mp 2374 5416 3556
mp 5392 5417 3556
mp 3655 5388 5418
mp 3651 5419 3556
mp 3588 5420 3556
mp 2431 5421 3556
mp 2530 5422 3556
intro 5423
intro 5424
intro 5425
gen 5426
gen 5427
gen 5428
mp 2536 3564 5429
spec 2370 17 5430
spec 2093 5 5431
mp 1791 5432 3556
mp 1661 5433 3556
intro 5434
intro 5435
intro 5436
intro 5437
intro 5438
gen 5439
gen 5440
gen 5441
gen 5442
gen 5443
gen 5444
gen 5445
gen 5446
gen 5447
gen 5448
intro 5449
intro 5450
intro 5451
intro 3556
mp 1484 5452 5453
intro 5454
mp 1003 5455 5453
intro 5456
+ 98 1
= 5458 17
imp 5459 79
all 5460
imp 5461 79
= 133 76
imp 5463 79
all 5464
imp 5465 79
+ 98 8
= 5467 17
spec 5464 8 3556
+ 105 18
= 5470 1
= 1 76
+ 98 5
= 1 5473
refl 77
law 5475
subst 5474 77 17 3556 5476
refl 17
law 5478
subst 5472 17 77 5477 5479
= 5470 13
= 1 98
+ 105 17
= 1 5483
refl 5473
law 5485
subst 5484 5473 76 3556 5486
refl 76
law 5488
subst 5482 76 5473 5487 5489
+ 5 98
+ 1 5491
+ 5473 1
+ 5483 5
= 1 5494
= 5494 1
+ 5491 1
+ 17 105
+ 5498 5
= 5499 1
+ 1 98
+ 5 5501
+ 76 8
+ 5 77
= 5503 5504
all 5505
spec 34 5 3556
spec 5506 1 5507
spec 32 98 5508
+ 5 5458
+ 105 5
+ 17 5511
= 5512 25
+ 1 105
= 133 5514
spec 15 98 3556
spec 5515 1 5516
refl 5510
law 5518
subst 5513 5458 5501 5517 5519
+ 5498 1
+ 17 133
= 5521 5522
+ 76 5
+ 5524 1
= 5525 5503
all 5526
spec 23 5 3556
spec 5527 98 5528
spec 5523 1 5529
subst 5500 5510 5502 5520 5530
subst 5500 5502 5492 5509 5531
= 5494 13
spec 5515 5 5516
refl 5493
law 5535
subst 5533 5473 5491 5534 5536
subst 5496 5497 5492 5532 5537
subst 5495 5493 5492 5538 5536
+ 98 13
+ 5 17
+ 105 5541
= 5542 1
+ 1 5473
+ 5 5483
= 5545 8
refl 5544
law 5547
subst 5546 5473 5491 5534 5548
+ 105 8
+ 5 133
= 5550 5551
+ 276 8
+ 5 1249
= 5553 5554
all 5555
spec 34 98 3556
spec 5556 1 5557
spec 5552 5 5558
subst 5543 5544 5492 5549 5559
= 5470 133
+ 1 17
= 25 5562
spec 15 5 3556
spec 5563 1 5564
refl 5467
law 5566
subst 5561 8 13 5565 5567
subst 5471 5540 5492 5560 5568
subst 5471 5492 5493 5539 5569
subst 5481 5473 76 5490 5570
subst 5471 77 17 5480 5571
mp 5468 5469 5572
intro 5573
mp 5466 3556 5574
intro 5575
gen 5576
mp 81 3556 5577
intro 5578
dne 5579
mp 5462 3556 5580
intro 5581
gen 5582
mp 81 3556 5583
intro 5584
dne 5585
intro 5586
intro 5587
gen 5588
gen 5589
gen 5590
mp 95 5457 5591
intro 5592
s 1
* 57 5594
* 5 5594
* 17 5596
= 5595 5597
imp 72 5598
all 5599
* 47 0
* 1 0
* 5 5602
= 5601 5603
ind 72
* 57 0
= 5606 1
= 0 1
* 5 0
* 17 0
= 5610 58
= 1 5609
mul0 1
law 5613
refl 5602
law 5615
subst 5612 5602 0 5614 5616
refl 5609
law 5618
subst 5611 0 5602 5617 5619
= 1 5610
mul0 5
law 5622
subst 5621 5609 0 5623 5619
subst 5608 5609 5603 5620 5624
mul0 47
law 5626
subst 5607 0 5603 5625 5627
mp 5604 5605 5628
* 76 17
* 5630 6
= 5631 1
+ 70 57
* 5630 5
+ 5634 5630
= 5635 1
+ 71 57
* 76 57
+ 5638 5630
= 5639 1
+ 47 5
* 17 5641
+ 57 17
* 76 5643
* 76 1
= 5644 5645
* 17 6
= 1 5647
mulS 5 1
law 5649
refl 5596
law 5651
subst 5648 5596 5641 5650 5652
refl 5642
law 5654
subst 5646 5641 5596 5653 5655
= 1 5644
+ 57 1
* 76 5658
+ 5638 5645
= 5659 5660
* 98 8
* 98 5
* 98 1
+ 5663 5664
= 5662 5665
all 5666
spec 62 17 3556
spec 5667 47 5668
spec 5661 5 5669
subst 5657 5642 5637 5670 5655
subst 5640 5642 5597 5656 5671
+ 1 5630
= 5635 5673
refl 5633
law 5675
subst 5674 70 71 3556 5676
subst 5636 5637 5597 5672 5677
mulS 57 1
law 5679
subst 5632 5633 5597 5678 5680
intro 5681
gen 5682
mp 5600 5629 5683
gen 5684
gen 5685
mp 75 5593 5686
intro 5687
+ 76 17
* 5689 5
= 5690 1
* 1 18
* 5 5689
= 5693 1
* 1 17
+ 5695 52
* 5 76
* 5 17
+ 5697 5698
= 5699 1
+ 58 52
* 76 5
+ 5702 5698
+ 5702 1
= 5703 5704
spec 54 1 3556
spec 53 5 5706
refl 5701
law 5708
subst 5705 52 47 5707 5709
+ 1 5698
= 5699 5711
spec 53 17 5706
refl 5696
law 5714
subst 5712 5695 58 5713 5715
subst 5700 5701 65 5710 5716
* 5 77
+ 5697 47
= 5718 5719
spec 62 1 3556
spec 61 17 5721
spec 5720 5 5722
subst 5694 5696 65 5717 5723
* 5689 1
* 1 5689
= 5725 5726
spec 54 18 3556
spec 5727 1 5728
subst 5691 5692 65 5724 5729
gen 5730
gen 5731
gen 5732
mp 69 5688 5733
intro 5734
+ 5 5594
* 17 5736
* 17 5594
+ 57 5738
= 5737 5739
imp 60 5740
all 5741
+ 1 0
* 5 5743
+ 47 5609
= 5744 5745
ind 60
+ 5 0
* 17 5748
= 5749 1
= 57 1
+ 47 0
+ 57 0
= 5753 5658
refl 5752
law 5755
subst 5754 0 5609 5624 5756
= 1 5753
add0 47
law 5759
subst 5758 5752 47 5760 5756
subst 5751 5752 5745 5757 5761
= 5749 58
add0 1
law 5764
refl 5744
law 5766
subst 5763 5743 1 5765 5767
subst 5750 47 5745 5762 5768
mp 5746 5747 5769
+ 17 6
* 76 5771
= 5772 1
* 17 9
* 76 761
= 5775 1
+ 56 17
* 76 18
+ 5778 76
= 5779 1
+ 59 17
+ 5630 5702
+ 5782 76
= 5783 1
+ 58 17
+ 57 5785
+ 5702 76
+ 5630 5787
+ 5630 1
= 5788 5789
* 76 6
= 1 5791
mulS 17 1
law 5793
refl 5738
law 5795
subst 5792 5738 5785 5794 5796
refl 5786
law 5798
subst 5790 5785 5738 5797 5799
+ 5782 1
+ 5630 5704
= 5801 5802
+ 435 5
+ 5804 1
+ 435 8
= 5805 5806
all 5807
spec 23 57 3556
spec 5808 58 5809
spec 5803 17 5810
subst 5784 5786 5739 5800 5811
+ 1 76
= 5779 5813
refl 5777
law 5815
subst 5814 56 59 3556 5816
subst 5780 5781 5739 5812 5817
mulS 17 8
law 5819
subst 5776 5777 5739 5818 5820
= 5772 5645
addS 5 1
law 5823
refl 5737
law 5825
subst 5822 5736 9 5824 5826
subst 5773 5774 5739 5821 5827
intro 5828
gen 5829
mp 5742 5770 5830
gen 5831
gen 5832
mp 63 5735 5833
intro 5834
* 5594 5
= 5596 5836
imp 53 5837
all 5838
= 5602 36
ind 53
= 5609 1
* 0 5
= 1 5843
spec 37 1 3556
refl 36
law 5846
subst 5844 36 0 5845 5847
subst 5842 0 36 5848 5614
mp 5840 5841 5849
= 5647 1
= 5643 1
+ 52 5
* 6 17
= 1 5854
spec 50 1 3556
spec 49 5 5856
refl 5836
law 5858
subst 5855 5836 5853 5857 5859
= 5643 5562
refl 5641
law 5862
subst 5861 47 52 3556 5863
subst 5852 5853 5836 5860 5864
subst 5851 5641 5836 5865 5650
intro 5866
gen 5867
mp 5839 5850 5868
gen 5869
mp 55 5835 5870
intro 5871
* 6 5594
+ 5596 5594
= 5873 5874
imp 49 5875
all 5876
* 5594 0
+ 5602 0
= 5878 5879
ind 49
* 6 0
= 5882 1
+ 5609 0
= 1 5884
add0 5602
law 5886
refl 5879
law 5888
subst 5885 5879 5602 5887 5889
subst 5608 5602 5879 5890 5617
mul0 5594
law 5892
subst 5883 0 5879 5891 5893
mp 5880 5881 5894
* 103 6
= 5896 1
+ 46 6
+ 178 103
= 5899 1
+ 48 6
+ 57 5
+ 5902 103
= 5903 1
+ 48 5
s 5905
+ 5902 17
s 5907
= 5908 1
+ 5641 1
s 5910
+ 5643 5
s 5912
= 5913 1
+ 5641 5594
+ 5643 6
+ 1 6
= 5916 5917
refl 5915
law 5919
subst 5918 5641 5596 5653 5920
= 1 5916
addS 5641 1
law 5923
subst 5922 5915 5911 5924 5920
subst 5914 5915 5874 5921 5925
= 5908 5594
+ 5902 1
+ 5658 5
= 5928 5929
+ 5630 5
+ 5931 1
+ 5789 5
= 5932 5933
all 5934
spec 29 47 3556
spec 5935 1 5936
spec 5930 5 5937
refl 5906
law 5939
subst 5927 5905 5910 5938 5940
subst 5909 5911 5874 5926 5941
addS 48 5
law 5943
subst 5904 5906 5874 5942 5944
+ 1 103
= 5899 5946
refl 5898
law 5948
subst 5947 46 48 3556 5949
subst 5900 5901 5874 5945 5950
mulS 6 1
law 5952
subst 5897 5898 5874 5951 5953
intro 5954
gen 5955
mp 5877 5895 5956
gen 5957
mp 51 5872 5958
intro 5959
* 39 5594
= 5961 5594
imp 44 5962
all 5963
* 39 0
= 5965 0
ind 44
mul0 39
law 5968
mp 5966 5967 5969
* 39 6
= 5971 1
+ 43 39
+ 143 39
= 5974 1
+ 43 0
s 5976
+ 143 0
s 5978
= 5979 1
s 43
= 144 5594
refl 5981
law 5983
subst 5982 43 1 3556 5984
= 5979 5594
add0 43
law 5987
refl 5977
law 5989
subst 5986 5976 43 5988 5990
subst 5980 5981 5594 5985 5991
addS 43 0
law 5993
subst 5975 5977 5594 5992 5994
mulS 39 1
law 5996
subst 5972 5973 5594 5995 5997
intro 5998
gen 5999
mp 5964 5970 6000
mp 45 5960 6001
intro 6002
* 5 39
= 6004 1
+ 5602 1
+ 5609 5
= 6007 1
spec 3 1 3556
= 6007 13
refl 6006
law 6011
subst 6010 5602 0 5614 6012
subst 6008 2 1 6009 6013
mulS 1 0
law 6015
subst 6005 6006 1 6014 6016
gen 6017
mp 42 6003 6018
intro 6019
* 0 5594
= 6021 0
imp 37 6022
all 6023
* 0 0
= 6025 0
ind 37
mul0 0
law 6028
mp 6026 6027 6029
* 0 6
= 6031 1
+ 36 0
+ 5843 0
= 6034 1
add0 36
law 6036
subst 6035 36 0 3556 6037
mulS 0 1
law 6039
subst 6032 6033 0 6038 6040
intro 6041
gen 6042
mp 6024 6030 6043
mp 38 6020 6044
intro 6045
+ 76 18
= 6047 1
+ 5689 5
= 6049 1
+ 5541 1
+ 17 76
+ 6052 1
+ 17 77
= 6053 6054
spec 5527 17 5528
spec 6055 1 6056
= 6049 13
= 77 5813
spec 15 17 3556
spec 6059 5 6060
refl 19
law 6062
subst 6058 18 5541 6061 6063
subst 6050 6051 31 6057 6064
= 1 6049
+ 5689 1
+ 76 25
= 6067 6068
= 5493 5467
all 6070
spec 23 17 3556
spec 6071 5 6072
spec 6069 1 6073
subst 6066 19 20 6074 6063
subst 6048 19 31 6065 6075
gen 6076
gen 6077
gen 6078
mp 35 6046 6079
intro 6080
+ 17 13
+ 5524 17
= 1 6083
spec 6071 1 6072
spec 5526 5 6085
refl 26
law 6087
subst 6084 26 6082 6086 6088
= 6047 77
refl 20
law 6091
subst 6090 8 13 5565 6092
subst 6048 6082 26 6089 6093
subst 6050 20 26 6094 6074
gen 6095
gen 6096
gen 6097
mp 30 6081 6098
intro 6099
+ 18 5594
+ 17 5736
= 6101 6102
imp 21 6103
all 6104
+ 8 0
+ 5 5743
= 6106 6107
ind 21
+ 18 0
= 6110 1
= 18 25
= 1 5748
refl 5743
law 6114
subst 6113 5743 1 5765 6115
refl 8
law 6117
subst 6112 1 5743 6116 6118
add0 8
law 6120
subst 6111 8 6107 6119 6121
mp 6108 6109 6122
+ 5689 6
= 6124 1
s 19
s 6049
= 6127 1
s 20
s 6047
= 6130 1
+ 17 9
+ 76 761
= 6133 77
= 1 5771
refl 5736
law 6136
subst 6135 5736 9 5824 6137
refl 6132
law 6139
subst 6134 9 5736 6138 6140
= 1 6133
addS 17 8
law 6143
subst 6142 6132 6129 6144 6140
subst 6131 6132 6102 6141 6145
= 6127 5594
refl 6126
law 6148
subst 6147 19 20 3556 6149
subst 6128 6129 6102 6146 6150
addS 18 1
law 6152
subst 6125 6126 6102 6151 6153
intro 6154
gen 6155
mp 6105 6123 6156
gen 6157
gen 6158
mp 24 6100 6159
intro 6160
+ 5594 5
= 5736 6162
imp 14 6163
all 6164
= 5743 2
ind 14
= 5748 1
+ 0 5
= 1 6169
refl 2
law 6171
subst 6170 2 1 6009 6172
subst 6168 1 2 6173 5765
mp 6166 6167 6174
= 5771 1
= 761 1
s 13
+ 6 17
= 1 6179
spec 11 1 3556
spec 10 5 6181
refl 6162
law 6183
subst 6180 6162 6178 6182 6184
= 761 5594
refl 9
law 6187
subst 6186 8 13 3556 6188
subst 6177 6178 6162 6185 6189
subst 6176 9 6162 6190 5824
intro 6191
gen 6192
mp 6165 6175 6193
gen 6194
mp 16 6161 6195
intro 6196
+ 6 5594
s 5736
= 6198 6199
imp 10 6200
all 6201
+ 5594 0
s 5743
= 6203 6204
ind 10
+ 6 0
= 6207 1
= 6 5594
refl 5594
law 6210
subst 6209 1 5743 6116 6211
add0 5594
law 6213
subst 6208 5594 6204 6212 6214
mp 6205 6206 6215
+ 103 6
= 6217 1
s 7
+ 103 5
s 6220
= 6221 1
s 9
s 761
= 6224 5594
refl 6223
law 6226
subst 6225 9 5736 6138 6227
= 6221 5594
refl 6219
law 6230
subst 6229 7 9 3556 6231
subst 6222 6223 6199 6228 6232
addS 6 1
law 6234
subst 6218 6219 6199 6233 6235
intro 6236
gen 6237
mp 6202 6216 6238
gen 6239
mp 12 6197 6240
intro 6241
+ 0 5594
= 6243 5594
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
s 6169
= 6256 5594
refl 6255
law 6258
subst 6257 2 1 3556 6259
addS 0 1
law 6261
subst 6254 6255 5594 6260 6262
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
