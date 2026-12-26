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
v n4
= 3 4
bot
imp 5 6
all 7
imp 8 6
z
s 10
s 11
+ 12 2
v n1
* 11 14
s 15
= 13 16
imp 17 6
all 18
imp 19 6
v n2
* 2 16
+ 22 11
= 21 23
imp 24 6
all 25
imp 26 6
imp 27 6
imp 20 28
imp 29 6
s 21
+ 31 2
v n17
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
* 31 0
s 40
= 39 41
imp 42 6
all 43
imp 44 6
* 2 41
+ 46 14
= 4 47
imp 48 6
all 49
imp 50 6
imp 51 6
imp 45 52
imp 53 6
* 31 14
s 55
+ 56 2
s 31
* 58 0
s 59
= 57 60
imp 61 6
all 62
imp 63 6
* 2 60
+ 65 55
= 4 66
imp 67 6
all 68
imp 69 6
imp 70 6
imp 64 71
imp 72 6
imp 54 73
imp 37 74
all 75
all 76
v n7
s 78
+ 79 2
v n15
s 81
* 82 14
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 78
= 21 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 77 98
imp 99 6
imp 100 6
imp 30 101
imp 102 6
imp 103 6
all 104
imp 105 6
imp 106 6
all 107
imp 108 6
v n12
s 110
= 32 111
imp 112 6
all 113
imp 114 6
imp 115 74
all 116
all 117
v n6
s 119
+ 120 2
v n10
s 122
s 123
* 124 14
s 125
= 121 126
imp 127 6
all 128
imp 129 6
* 2 126
+ 131 119
= 21 132
imp 133 6
all 134
imp 135 6
imp 136 6
imp 130 137
imp 138 6
imp 139 6
imp 118 140
imp 141 6
imp 142 6
imp 30 143
imp 144 6
imp 145 6
all 146
imp 147 6
imp 148 6
all 149
imp 150 6
= 0 10
= 21 10
imp 152 153
+ 11 2
= 155 4
imp 156 6
all 157
imp 158 6
v n5
= 39 160
imp 161 6
all 162
imp 163 6
* 4 0
+ 165 2
= 166 160
imp 167 6
imp 164 168
imp 169 6
imp 170 6
all 171
imp 172 6
imp 159 173
imp 174 6
imp 154 175
imp 176 6
s 111
+ 178 2
v n8
= 179 180
imp 181 6
all 182
imp 183 6
= 14 10
imp 184 185
+ 180 2
= 187 111
imp 188 6
all 189
imp 190 6
v n11
+ 192 0
= 193 82
v n20
s 195
= 32 196
imp 197 6
all 198
imp 199 6
imp 200 74
all 201
all 202
s 160
+ 204 2
v n18
s 206
s 207
* 208 14
s 209
= 205 210
imp 211 6
all 212
imp 213 6
* 2 210
+ 215 160
= 21 216
imp 217 6
all 218
imp 219 6
imp 220 6
imp 214 221
imp 222 6
imp 223 6
imp 203 224
imp 225 6
imp 226 6
imp 30 227
imp 228 6
imp 229 6
all 230
imp 231 6
imp 232 6
all 233
imp 234 6
v n16
= 32 236
imp 237 6
all 238
imp 239 6
imp 240 74
all 241
all 242
s 4
+ 244 2
v n14
s 246
* 247 14
s 248
= 245 249
imp 250 6
all 251
imp 252 6
* 2 249
+ 254 4
= 21 255
imp 256 6
all 257
imp 258 6
imp 259 6
imp 253 260
imp 261 6
imp 262 6
imp 243 263
imp 264 6
imp 265 6
imp 30 266
imp 267 6
imp 268 6
all 269
imp 270 6
imp 271 6
all 272
imp 273 6
= 32 180
imp 275 6
all 276
imp 277 6
imp 278 74
all 279
all 280
* 120 14
s 282
= 3 283
imp 284 6
all 285
imp 286 6
* 2 283
+ 288 0
= 21 289
imp 290 6
all 291
imp 292 6
imp 293 6
imp 287 294
imp 295 6
imp 296 6
imp 281 297
imp 298 6
imp 299 6
imp 30 300
imp 301 6
imp 302 6
all 303
imp 304 6
imp 305 6
all 306
imp 307 6
* 14 2
* 309 160
= 310 21
imp 311 6
imp 308 312
imp 313 6
imp 314 6
imp 274 315
imp 316 6
imp 317 6
imp 235 318
imp 319 6
imp 320 6
imp 194 321
imp 322 6
imp 323 6
all 324
imp 325 6
imp 326 6
all 327
imp 328 6
imp 329 6
all 330
imp 331 6
imp 332 6
all 333
imp 334 6
imp 191 335
imp 336 6
imp 186 337
imp 338 6
s 180
* 340 246
s 341
= 39 342
imp 343 6
all 344
imp 345 6
* 2 342
+ 347 14
= 81 348
imp 349 6
all 350
imp 351 6
imp 352 6
imp 346 353
imp 354 6
* 21 14
* 356 2
= 119 357
imp 358 6
imp 355 359
imp 360 6
imp 361 6
imp 339 362
imp 363 6
imp 364 6
imp 177 365
imp 366 6
imp 367 6
imp 151 368
imp 369 6
imp 370 6
imp 109 371
imp 372 6
imp 373 6
all 374
imp 375 6
imp 376 6
all 377
imp 378 6
imp 379 6
all 380
imp 381 6
imp 382 6
all 383
imp 384 6
imp 385 6
all 386
imp 387 6
* 204 192
s 389
= 32 390
imp 391 6
all 392
imp 393 6
* 2 390
+ 395 21
= 110 396
imp 397 6
all 398
imp 399 6
imp 400 6
imp 394 401
imp 402 6
= 121 84
imp 404 6
all 405
imp 406 6
+ 89 119
= 21 408
imp 409 6
all 410
imp 411 6
imp 412 6
imp 407 413
imp 414 6
imp 415 6
imp 77 416
imp 417 6
imp 418 6
imp 30 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
v n13
s 428
= 32 429
imp 430 6
all 431
imp 432 6
imp 433 74
all 434
all 435
s 192
s 437
* 438 14
s 439
= 205 440
imp 441 6
all 442
imp 443 6
* 2 440
+ 445 160
= 21 446
imp 447 6
all 448
imp 449 6
imp 450 6
imp 444 451
imp 452 6
imp 453 6
imp 436 454
imp 455 6
imp 456 6
imp 30 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 153 185
= 155 0
imp 467 6
all 468
imp 469 6
= 39 4
imp 471 6
all 472
imp 473 6
* 0 21
+ 475 2
= 476 4
imp 477 6
imp 474 478
imp 479 6
imp 480 6
all 481
imp 482 6
imp 470 483
imp 484 6
imp 466 485
imp 486 6
s 429
+ 488 2
v n9
= 489 490
imp 491 6
all 492
imp 493 6
= 2 10
imp 494 495
+ 490 2
= 497 429
imp 498 6
all 499
imp 500 6
+ 110 0
s 236
= 502 503
v n21
s 505
= 32 506
imp 507 6
all 508
imp 509 6
imp 510 74
all 511
all 512
v n19
s 514
s 515
* 516 14
s 517
= 205 518
imp 519 6
all 520
imp 521 6
* 2 518
+ 523 160
= 21 524
imp 525 6
all 526
imp 527 6
imp 528 6
imp 522 529
imp 530 6
imp 531 6
imp 513 532
imp 533 6
imp 534 6
imp 30 535
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 6
all 541
imp 542 6
= 245 84
imp 544 6
all 545
imp 546 6
+ 89 4
= 21 548
imp 549 6
all 550
imp 551 6
imp 552 6
imp 547 553
imp 554 6
imp 555 6
imp 77 556
imp 557 6
imp 558 6
imp 30 559
imp 560 6
imp 561 6
all 562
imp 563 6
imp 564 6
all 565
imp 566 6
* 309 4
= 568 21
imp 569 6
imp 308 570
imp 571 6
imp 572 6
imp 567 573
imp 574 6
imp 575 6
imp 543 576
imp 577 6
imp 578 6
imp 504 579
imp 580 6
imp 581 6
all 582
imp 583 6
imp 584 6
all 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 6
all 591
imp 592 6
imp 501 593
imp 594 6
imp 496 595
imp 596 6
= 4 309
imp 598 6
imp 597 599
imp 600 6
imp 601 6
imp 487 602
imp 603 6
imp 604 6
imp 465 605
imp 606 6
imp 607 6
imp 427 608
imp 609 6
imp 610 6
all 611
imp 612 6
imp 613 6
all 614
imp 615 6
imp 616 6
all 617
imp 618 6
imp 619 6
all 620
imp 621 6
* 2 14
= 21 623
imp 624 6
imp 622 625
imp 626 6
imp 627 6
imp 403 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
* 14 4
* 160 2
= 637 638
imp 636 639
imp 388 640
imp 9 641
all 642
all 643
all 644
= 155 16
imp 646 6
all 647
imp 648 6
+ 22 10
= 21 650
imp 651 6
all 652
imp 653 6
imp 654 6
imp 649 655
imp 656 6
* 204 14
s 658
= 245 659
imp 660 6
all 661
imp 662 6
* 2 659
+ 664 4
= 21 665
imp 666 6
all 667
imp 668 6
imp 669 6
imp 663 670
imp 671 6
= 39 119
imp 673 6
all 674
imp 675 6
* 1 4
s 677
= 32 678
imp 679 6
all 680
imp 681 6
* 2 678
+ 683 21
= 160 684
imp 685 6
all 686
imp 687 6
imp 688 6
imp 682 689
imp 690 6
= 32 505
imp 692 6
all 693
imp 694 6
imp 695 74
all 696
all 697
* 515 14
s 699
= 80 700
imp 701 6
all 702
imp 703 6
* 2 700
+ 705 78
= 21 706
imp 707 6
all 708
imp 709 6
imp 710 6
imp 704 711
imp 712 6
imp 713 6
imp 698 714
imp 715 6
imp 716 6
imp 30 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 6
all 723
imp 724 6
s 503
+ 726 2
= 727 180
imp 728 6
all 729
imp 730 6
imp 731 185
= 187 503
imp 733 6
all 734
imp 735 6
= 193 515
v n24
s 738
= 32 739
imp 740 6
all 741
imp 742 6
imp 743 74
all 744
all 745
v n22
s 747
s 748
* 749 14
s 750
= 205 751
imp 752 6
all 753
imp 754 6
* 2 751
+ 756 160
= 21 757
imp 758 6
all 759
imp 760 6
imp 761 6
imp 755 762
imp 763 6
imp 764 6
imp 746 765
imp 766 6
imp 767 6
imp 30 768
imp 769 6
imp 770 6
all 771
imp 772 6
imp 773 6
all 774
imp 775 6
imp 776 318
imp 777 6
imp 778 6
imp 737 779
imp 780 6
imp 781 6
all 782
imp 783 6
imp 784 6
all 785
imp 786 6
imp 787 6
all 788
imp 789 6
imp 790 6
all 791
imp 792 6
imp 736 793
imp 794 6
imp 732 795
imp 796 6
* 340 206
s 798
= 39 799
imp 800 6
all 801
imp 802 6
* 2 799
+ 804 14
= 514 805
imp 806 6
all 807
imp 808 6
imp 809 6
imp 803 810
imp 811 6
= 160 357
imp 813 6
imp 812 814
imp 815 6
imp 816 6
imp 797 817
imp 818 6
imp 819 6
imp 177 820
imp 821 6
imp 822 6
imp 151 823
imp 824 6
imp 825 6
imp 725 826
imp 827 6
imp 828 6
all 829
imp 830 6
imp 831 6
all 832
imp 833 6
imp 834 6
all 835
imp 836 6
imp 837 6
all 838
imp 839 6
imp 840 6
all 841
imp 842 6
+ 21 14
s 844
+ 845 2
s 1
* 847 4
s 848
= 846 849
imp 850 6
all 851
imp 852 6
* 2 849
+ 854 844
= 160 855
imp 856 6
all 857
imp 858 6
imp 859 6
imp 853 860
imp 861 6
imp 862 6
imp 843 863
imp 864 6
imp 865 6
imp 691 866
imp 867 6
imp 868 6
all 869
imp 870 6
imp 871 6
all 872
imp 873 6
imp 676 874
all 875
imp 876 6
imp 672 877
imp 878 6
imp 879 6
imp 657 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
= 3 659
imp 889 6
all 890
imp 891 6
+ 664 0
= 21 893
imp 894 6
all 895
imp 896 6
imp 897 6
imp 892 898
imp 899 6
* 204 81
s 901
= 32 902
imp 903 6
all 904
imp 905 6
* 2 902
+ 907 21
= 236 908
imp 909 6
all 910
imp 911 6
imp 912 6
imp 906 913
imp 914 6
= 121 700
imp 916 6
all 917
imp 918 6
+ 705 119
= 21 920
imp 921 6
all 922
imp 923 6
imp 924 6
imp 919 925
imp 926 6
imp 927 6
imp 698 928
imp 929 6
imp 930 6
imp 30 931
imp 932 6
imp 933 6
all 934
imp 935 6
imp 936 6
all 937
imp 938 6
s 33
s 940
+ 941 2
= 942 490
imp 943 6
all 944
imp 945 6
imp 946 495
= 497 940
imp 948 6
all 949
imp 950 6
= 502 196
v n25
s 953
= 32 954
imp 955 6
all 956
imp 957 6
imp 958 74
all 959
all 960
v n23
s 962
s 963
* 964 14
s 965
= 205 966
imp 967 6
all 968
imp 969 6
* 2 966
+ 971 160
= 21 972
imp 973 6
all 974
imp 975 6
imp 976 6
imp 970 977
imp 978 6
imp 979 6
imp 961 980
imp 981 6
imp 982 6
imp 30 983
imp 984 6
imp 985 6
all 986
imp 987 6
imp 988 6
all 989
imp 990 6
imp 991 576
imp 992 6
imp 993 6
imp 952 994
imp 995 6
imp 996 6
all 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 951 1008
imp 1009 6
imp 947 1010
imp 1011 6
imp 1012 599
imp 1013 6
imp 1014 6
imp 487 1015
imp 1016 6
imp 1017 6
imp 465 1018
imp 1019 6
imp 1020 6
imp 939 1021
imp 1022 6
imp 1023 6
all 1024
imp 1025 6
imp 1026 6
all 1027
imp 1028 6
imp 1029 6
all 1030
imp 1031 6
imp 1032 6
all 1033
imp 1034 6
imp 1035 625
imp 1036 6
imp 1037 6
imp 915 1038
imp 1039 6
imp 1040 6
all 1041
imp 1042 6
imp 1043 6
all 1044
imp 1045 6
imp 1046 863
imp 1047 6
imp 1048 6
imp 691 1049
imp 1050 6
imp 1051 6
all 1052
imp 1053 6
imp 1054 6
all 1055
imp 1056 6
imp 676 1057
all 1058
imp 1059 6
imp 900 1060
imp 1061 6
imp 1062 6
imp 657 1063
imp 1064 6
imp 1065 6
all 1066
imp 1067 6
imp 1068 6
all 1069
imp 1070 6
* 14 0
* 4 2
= 1072 1073
imp 1071 1074
imp 888 1075
all 1076
all 1077
imp 645 1078
all 1079
all 1080
all 1081
all 1082
all 1083
all 1084
all 1085"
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
s 316
+ 350 1
= 351 319
imp 352 76
all 353
imp 354 76
+ 324 316
= 17 356
imp 357 76
all 358
imp 359 76
imp 360 76
imp 355 361
imp 362 76
v n17
= 147 364
imp 365 76
all 366
imp 367 76
* 146 5
s 369
+ 370 1
s 146
* 372 99
s 373
= 371 374
imp 375 76
all 376
imp 377 76
* 1 374
+ 379 369
= 114 380
imp 381 76
all 382
imp 383 76
imp 384 76
imp 378 385
imp 386 76
imp 267 387
imp 368 388
all 389
all 390
v n7
s 392
+ 393 1
v n15
s 395
* 396 5
s 397
= 394 398
imp 399 76
all 400
imp 401 76
* 1 398
+ 403 392
= 17 404
imp 405 76
all 406
imp 407 76
imp 408 76
imp 402 409
imp 410 76
imp 411 76
imp 391 412
imp 413 76
imp 414 76
imp 363 415
imp 416 76
imp 417 76
all 418
imp 419 76
imp 420 76
all 421
imp 422 76
v n12
s 424
= 147 425
imp 426 76
all 427
imp 428 76
imp 429 388
all 430
all 431
v n6
s 433
+ 434 1
v n10
s 436
s 437
* 438 5
s 439
= 435 440
imp 441 76
all 442
imp 443 76
* 1 440
+ 445 433
= 17 446
imp 447 76
all 448
imp 449 76
imp 450 76
imp 444 451
imp 452 76
imp 453 76
imp 432 454
imp 455 76
imp 456 76
imp 363 457
imp 458 76
imp 459 76
all 460
imp 461 76
imp 462 76
all 463
imp 464 76
= 99 0
= 17 0
imp 466 467
= 317 114
imp 469 76
all 470
imp 471 76
= 7 200
imp 473 76
all 474
imp 475 76
* 114 99
+ 477 1
= 478 200
imp 479 76
imp 476 480
imp 481 76
imp 482 76
all 483
imp 484 76
imp 472 485
imp 486 76
imp 468 487
imp 488 76
+ 425 1
v n8
= 490 491
imp 492 76
all 493
imp 494 76
= 5 0
imp 495 496
+ 491 1
= 498 424
imp 499 76
all 500
imp 501 76
v n11
+ 503 99
= 504 395
v n20
= 147 506
imp 507 76
all 508
imp 509 76
imp 510 388
all 511
all 512
+ 201 1
v n18
s 515
* 516 5
s 517
= 514 518
imp 519 76
all 520
imp 521 76
* 1 518
+ 523 200
= 17 524
imp 525 76
all 526
imp 527 76
imp 528 76
imp 522 529
imp 530 76
imp 531 76
imp 513 532
imp 533 76
imp 534 76
imp 363 535
imp 536 76
imp 537 76
all 538
imp 539 76
imp 540 76
all 541
imp 542 76
v n16
= 147 544
imp 545 76
all 546
imp 547 76
imp 548 388
all 549
all 550
v n14
s 552
* 553 5
s 554
= 199 555
imp 556 76
all 557
imp 558 76
* 1 555
+ 560 114
= 17 561
imp 562 76
all 563
imp 564 76
imp 565 76
imp 559 566
imp 567 76
imp 568 76
imp 551 569
imp 570 76
imp 571 76
imp 363 572
imp 573 76
imp 574 76
all 575
imp 576 76
imp 577 76
all 578
imp 579 76
= 147 491
imp 581 76
all 582
imp 583 76
imp 584 388
all 585
all 586
* 434 5
s 588
= 333 589
imp 590 76
all 591
imp 592 76
* 1 589
+ 594 99
= 17 595
imp 596 76
all 597
imp 598 76
imp 599 76
imp 593 600
imp 601 76
imp 602 76
imp 587 603
imp 604 76
imp 605 76
imp 363 606
imp 607 76
imp 608 76
all 609
imp 610 76
imp 611 76
all 612
imp 613 76
* 52 200
= 615 17
imp 616 76
imp 614 617
imp 618 76
imp 619 76
imp 580 620
imp 621 76
imp 622 76
imp 543 623
imp 624 76
imp 625 76
imp 505 626
imp 627 76
imp 628 76
all 629
imp 630 76
imp 631 76
all 632
imp 633 76
imp 634 76
all 635
imp 636 76
imp 637 76
all 638
imp 639 76
imp 502 640
imp 641 76
imp 497 642
imp 643 76
s 491
* 645 552
s 646
= 7 647
imp 648 76
all 649
imp 650 76
* 1 647
+ 652 5
= 395 653
imp 654 76
all 655
imp 656 76
imp 657 76
imp 651 658
imp 659 76
* 62 1
= 200 661
imp 662 76
imp 660 663
imp 664 76
imp 665 76
imp 644 666
imp 667 76
imp 668 76
imp 489 669
imp 670 76
imp 671 76
imp 465 672
imp 673 76
imp 674 76
imp 423 675
imp 676 76
imp 677 76
all 678
imp 679 76
imp 680 76
all 681
imp 682 76
imp 683 76
all 684
imp 685 76
imp 686 76
all 687
imp 688 76
imp 689 76
all 690
imp 691 76
s 18
+ 693 1
s 221
* 695 114
s 696
= 694 697
imp 698 76
all 699
imp 700 76
* 1 697
+ 702 18
= 200 703
imp 704 76
all 705
imp 706 76
imp 707 76
imp 701 708
imp 709 76
imp 710 76
imp 692 711
imp 712 76
imp 713 76
imp 296 714
imp 715 76
imp 716 76
all 717
imp 718 76
imp 719 76
all 720
imp 721 76
imp 349 722
all 723
imp 724 76
imp 345 725
imp 726 76
imp 727 76
imp 332 728
imp 729 76
imp 730 76
all 731
imp 732 76
imp 733 76
all 734
imp 735 76
imp 736 161
all 737
all 738
all 739
all 740
all 741
* 201 436
s 743
= 147 744
imp 745 76
all 746
imp 747 76
* 1 744
+ 749 17
= 503 750
imp 751 76
all 752
imp 753 76
imp 754 76
imp 748 755
imp 756 76
= 435 398
imp 758 76
all 759
imp 760 76
+ 403 433
= 17 762
imp 763 76
all 764
imp 765 76
imp 766 76
imp 761 767
imp 768 76
imp 769 76
imp 391 770
imp 771 76
imp 772 76
imp 363 773
imp 774 76
imp 775 76
all 776
imp 777 76
imp 778 76
all 779
imp 780 76
v n13
s 782
= 147 783
imp 784 76
all 785
imp 786 76
imp 787 388
all 788
all 789
s 503
s 791
* 792 5
s 793
= 514 794
imp 795 76
all 796
imp 797 76
* 1 794
+ 799 200
= 17 800
imp 801 76
all 802
imp 803 76
imp 804 76
imp 798 805
imp 806 76
imp 807 76
imp 790 808
imp 809 76
imp 810 76
imp 363 811
imp 812 76
imp 813 76
all 814
imp 815 76
imp 816 76
all 817
imp 818 76
imp 467 496
= 317 99
imp 821 76
all 822
imp 823 76
= 7 114
imp 825 76
all 826
imp 827 76
* 99 17
+ 829 1
= 830 114
imp 831 76
imp 828 832
imp 833 76
imp 834 76
all 835
imp 836 76
imp 824 837
imp 838 76
imp 820 839
imp 840 76
s 783
+ 842 1
v n9
= 843 844
imp 845 76
all 846
imp 847 76
imp 848 161
+ 844 1
= 850 783
imp 851 76
all 852
imp 853 76
+ 424 99
s 544
= 855 856
v n21
s 858
= 147 859
imp 860 76
all 861
imp 862 76
imp 863 388
all 864
all 865
v n19
s 867
s 868
* 869 5
s 870
= 514 871
imp 872 76
all 873
imp 874 76
* 1 871
+ 876 200
= 17 877
imp 878 76
all 879
imp 880 76
imp 881 76
imp 875 882
imp 883 76
imp 884 76
imp 866 885
imp 886 76
imp 887 76
imp 363 888
imp 889 76
imp 890 76
all 891
imp 892 76
imp 893 76
all 894
imp 895 76
= 199 398
imp 897 76
all 898
imp 899 76
+ 403 114
= 17 901
imp 902 76
all 903
imp 904 76
imp 905 76
imp 900 906
imp 907 76
imp 908 76
imp 391 909
imp 910 76
imp 911 76
imp 363 912
imp 913 76
imp 914 76
all 915
imp 916 76
imp 917 76
all 918
imp 919 76
* 52 114
= 921 17
imp 922 76
imp 614 923
imp 924 76
imp 925 76
imp 920 926
imp 927 76
imp 928 76
imp 896 929
imp 930 76
imp 931 76
imp 857 932
imp 933 76
imp 934 76
all 935
imp 936 76
imp 937 76
all 938
imp 939 76
imp 940 76
all 941
imp 942 76
imp 943 76
all 944
imp 945 76
imp 854 946
imp 947 76
imp 849 948
imp 949 76
= 114 52
imp 951 76
imp 950 952
imp 953 76
imp 954 76
imp 841 955
imp 956 76
imp 957 76
imp 819 958
imp 959 76
imp 960 76
imp 781 961
imp 962 76
imp 963 76
all 964
imp 965 76
imp 966 76
all 967
imp 968 76
imp 969 76
all 970
imp 971 76
imp 972 76
all 973
imp 974 76
= 17 57
imp 976 76
imp 975 977
imp 978 76
imp 979 76
imp 757 980
imp 981 76
imp 982 76
all 983
imp 984 76
imp 985 76
all 986
imp 987 76
imp 988 711
imp 989 76
imp 990 76
imp 296 991
imp 992 76
imp 993 76
all 994
imp 995 76
imp 996 76
all 997
imp 998 76
imp 349 999
all 1000
imp 1001 76
imp 345 1002
imp 1003 76
imp 1004 76
imp 332 1005
imp 1006 76
imp 1007 76
all 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
imp 1013 161
all 1014
all 1015
all 1016
all 1017
s 198
* 1019 5
s 1020
= 333 1021
imp 1022 76
all 1023
imp 1024 76
* 1 1021
+ 1026 99
= 17 1027
imp 1028 76
all 1029
imp 1030 76
imp 1031 76
imp 1025 1032
imp 1033 76
= 7 201
imp 1035 76
all 1036
imp 1037 76
= 147 515
imp 1039 76
all 1040
imp 1041 76
imp 1042 388
all 1043
all 1044
* 856 5
s 1046
= 394 1047
imp 1048 76
all 1049
imp 1050 76
* 1 1047
+ 1052 392
= 17 1053
imp 1054 76
all 1055
imp 1056 76
imp 1057 76
imp 1051 1058
imp 1059 76
imp 1060 76
imp 1045 1061
imp 1062 76
imp 1063 76
imp 363 1064
imp 1065 76
imp 1066 76
all 1067
imp 1068 76
imp 1069 76
all 1070
imp 1071 76
+ 783 1
= 1073 491
imp 1074 76
all 1075
imp 1076 76
imp 1077 496
= 498 782
imp 1079 76
all 1080
imp 1081 76
= 504 544
= 147 858
imp 1084 76
all 1085
imp 1086 76
imp 1087 388
all 1088
all 1089
* 868 5
s 1091
= 514 1092
imp 1093 76
all 1094
imp 1095 76
* 1 1092
+ 1097 200
= 17 1098
imp 1099 76
all 1100
imp 1101 76
imp 1102 76
imp 1096 1103
imp 1104 76
imp 1105 76
imp 1090 1106
imp 1107 76
imp 1108 76
imp 363 1109
imp 1110 76
imp 1111 76
all 1112
imp 1113 76
imp 1114 76
all 1115
imp 1116 76
imp 1117 623
imp 1118 76
imp 1119 76
imp 1083 1120
imp 1121 76
imp 1122 76
all 1123
imp 1124 76
imp 1125 76
all 1126
imp 1127 76
imp 1128 76
all 1129
imp 1130 76
imp 1131 76
all 1132
imp 1133 76
imp 1082 1134
imp 1135 76
imp 1078 1136
imp 1137 76
* 645 395
s 1139
= 7 1140
imp 1141 76
all 1142
imp 1143 76
* 1 1140
+ 1145 5
= 544 1146
imp 1147 76
all 1148
imp 1149 76
imp 1150 76
imp 1144 1151
imp 1152 76
imp 1153 663
imp 1154 76
imp 1155 76
imp 1138 1156
imp 1157 76
imp 1158 76
imp 489 1159
imp 1160 76
imp 1161 76
imp 465 1162
imp 1163 76
imp 1164 76
imp 1072 1165
imp 1166 76
imp 1167 76
all 1168
imp 1169 76
imp 1170 76
all 1171
imp 1172 76
imp 1173 76
all 1174
imp 1175 76
imp 1176 76
all 1177
imp 1178 76
imp 1179 76
all 1180
imp 1181 76
imp 1182 711
imp 1183 76
imp 1184 76
imp 296 1185
imp 1186 76
imp 1187 76
all 1188
imp 1189 76
imp 1190 76
all 1191
imp 1192 76
imp 1038 1193
all 1194
imp 1195 76
imp 1034 1196
imp 1197 76
imp 1198 76
imp 332 1199
imp 1200 76
imp 1201 76
all 1202
imp 1203 76
imp 1204 76
all 1205
imp 1206 76
= 199 589
imp 1208 76
all 1209
imp 1210 76
+ 594 114
= 17 1212
imp 1213 76
all 1214
imp 1215 76
imp 1216 76
imp 1211 1217
imp 1218 76
= 7 392
imp 1220 76
all 1221
imp 1222 76
= 394 518
imp 1224 76
all 1225
imp 1226 76
+ 523 392
= 17 1228
imp 1229 76
all 1230
imp 1231 76
imp 1232 76
imp 1227 1233
imp 1234 76
imp 1235 76
imp 513 1236
imp 1237 76
imp 1238 76
imp 363 1239
imp 1240 76
imp 1241 76
all 1242
imp 1243 76
imp 1244 76
all 1245
imp 1246 76
+ 396 1
= 1248 491
imp 1249 76
all 1250
imp 1251 76
imp 1252 496
= 498 395
imp 1254 76
all 1255
imp 1256 76
= 504 515
v n23
= 147 1259
imp 1260 76
all 1261
imp 1262 76
imp 1263 388
all 1264
all 1265
* 859 5
s 1267
= 514 1268
imp 1269 76
all 1270
imp 1271 76
* 1 1268
+ 1273 200
= 17 1274
imp 1275 76
all 1276
imp 1277 76
imp 1278 76
imp 1272 1279
imp 1280 76
imp 1281 76
imp 1266 1282
imp 1283 76
imp 1284 76
imp 363 1285
imp 1286 76
imp 1287 76
all 1288
imp 1289 76
imp 1290 76
all 1291
imp 1292 76
imp 1293 623
imp 1294 76
imp 1295 76
imp 1258 1296
imp 1297 76
imp 1298 76
all 1299
imp 1300 76
imp 1301 76
all 1302
imp 1303 76
imp 1304 76
all 1305
imp 1306 76
imp 1307 76
all 1308
imp 1309 76
imp 1257 1310
imp 1311 76
imp 1253 1312
imp 1313 76
* 645 364
s 1315
= 7 1316
imp 1317 76
all 1318
imp 1319 76
* 1 1316
+ 1321 5
= 515 1322
imp 1323 76
all 1324
imp 1325 76
imp 1326 76
imp 1320 1327
imp 1328 76
imp 1329 663
imp 1330 76
imp 1331 76
imp 1314 1332
imp 1333 76
imp 1334 76
imp 489 1335
imp 1336 76
imp 1337 76
imp 465 1338
imp 1339 76
imp 1340 76
imp 1247 1341
imp 1342 76
imp 1343 76
all 1344
imp 1345 76
imp 1346 76
all 1347
imp 1348 76
imp 1349 76
all 1350
imp 1351 76
imp 1352 76
all 1353
imp 1354 76
imp 1355 76
all 1356
imp 1357 76
imp 1358 711
imp 1359 76
imp 1360 76
imp 296 1361
imp 1362 76
imp 1363 76
all 1364
imp 1365 76
imp 1366 76
all 1367
imp 1368 76
imp 1223 1369
all 1370
imp 1371 76
imp 1219 1372
imp 1373 76
imp 1374 76
imp 332 1375
imp 1376 76
imp 1377 76
all 1378
imp 1379 76
imp 1380 76
all 1381
imp 1382 76
= 147 395
imp 1384 76
all 1385
imp 1386 76
imp 1387 388
all 1388
all 1389
* 783 5
s 1391
= 394 1392
imp 1393 76
all 1394
imp 1395 76
* 1 1392
+ 1397 392
= 17 1398
imp 1399 76
all 1400
imp 1401 76
imp 1402 76
imp 1396 1403
imp 1404 76
imp 1405 76
imp 1390 1406
imp 1407 76
imp 1408 76
imp 363 1409
imp 1410 76
imp 1411 76
all 1412
imp 1413 76
imp 1414 76
all 1415
imp 1416 76
= 435 794
imp 1418 76
all 1419
imp 1420 76
+ 799 433
= 17 1422
imp 1423 76
all 1424
imp 1425 76
imp 1426 76
imp 1421 1427
imp 1428 76
imp 1429 76
imp 790 1430
imp 1431 76
imp 1432 76
imp 363 1433
imp 1434 76
imp 1435 76
all 1436
imp 1437 76
imp 1438 76
all 1439
imp 1440 76
+ 437 1
= 1442 844
imp 1443 76
all 1444
imp 1445 76
imp 1446 496
= 850 436
imp 1448 76
all 1449
imp 1450 76
= 855 782
= 514 1047
imp 1453 76
all 1454
imp 1455 76
+ 1052 200
= 17 1457
imp 1458 76
all 1459
imp 1460 76
imp 1461 76
imp 1456 1462
imp 1463 76
imp 1464 76
imp 1045 1465
imp 1466 76
imp 1467 76
imp 363 1468
imp 1469 76
imp 1470 76
all 1471
imp 1472 76
imp 1473 76
all 1474
imp 1475 76
imp 920 620
imp 1477 76
imp 1478 76
imp 1476 1479
imp 1480 76
imp 1481 76
imp 1452 1482
imp 1483 76
imp 1484 76
all 1485
imp 1486 76
imp 1487 76
all 1488
imp 1489 76
imp 1490 76
all 1491
imp 1492 76
imp 1493 76
all 1494
imp 1495 76
imp 1451 1496
imp 1497 76
imp 1447 1498
imp 1499 76
s 844
* 1501 424
s 1502
= 7 1503
imp 1504 76
all 1505
imp 1506 76
* 1 1503
+ 1508 5
= 782 1509
imp 1510 76
all 1511
imp 1512 76
imp 1513 76
imp 1507 1514
imp 1515 76
imp 1516 663
imp 1517 76
imp 1518 76
imp 1500 1519
imp 1520 76
imp 1521 76
imp 489 1522
imp 1523 76
imp 1524 76
imp 1441 1525
imp 1526 76
imp 1527 76
imp 1417 1528
imp 1529 76
imp 1530 76
all 1531
imp 1532 76
imp 1533 76
all 1534
imp 1535 76
imp 1536 76
all 1537
imp 1538 76
imp 1539 76
all 1540
imp 1541 76
imp 1542 76
all 1543
imp 1544 76
= 17 8
imp 1546 76
imp 1545 1547
imp 1548 76
imp 1549 76
imp 1383 1550
imp 1551 76
imp 1552 76
all 1553
imp 1554 76
imp 1555 76
all 1556
imp 1557 76
imp 1207 1558
all 1559
all 1560
all 1561
all 1562
all 1563
all 1564
* 201 503
s 1566
= 147 1567
imp 1568 76
all 1569
imp 1570 76
* 1 1567
+ 1572 17
= 424 1573
imp 1574 76
all 1575
imp 1576 76
imp 1577 76
imp 1571 1578
imp 1579 76
= 435 1047
imp 1581 76
all 1582
imp 1583 76
+ 1052 433
= 17 1585
imp 1586 76
all 1587
imp 1588 76
imp 1589 76
imp 1584 1590
imp 1591 76
imp 1592 76
imp 1045 1593
imp 1594 76
imp 1595 76
imp 363 1596
imp 1597 76
imp 1598 76
all 1599
imp 1600 76
imp 1601 76
all 1602
imp 1603 76
s 553
+ 1605 1
= 1606 844
imp 1607 76
all 1608
imp 1609 76
imp 1610 161
= 850 553
imp 1612 76
all 1613
imp 1614 76
s 364
= 855 1616
v n22
s 1618
= 147 1619
imp 1620 76
all 1621
imp 1622 76
imp 1623 388
all 1624
all 1625
s 506
s 1627
* 1628 5
s 1629
= 514 1630
imp 1631 76
all 1632
imp 1633 76
* 1 1630
+ 1635 200
= 17 1636
imp 1637 76
all 1638
imp 1639 76
imp 1640 76
imp 1634 1641
imp 1642 76
imp 1643 76
imp 1626 1644
imp 1645 76
imp 1646 76
imp 363 1647
imp 1648 76
imp 1649 76
all 1650
imp 1651 76
imp 1652 76
all 1653
imp 1654 76
imp 1655 929
imp 1656 76
imp 1657 76
imp 1617 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1663 76
all 1664
imp 1665 76
imp 1666 76
all 1667
imp 1668 76
imp 1669 76
all 1670
imp 1671 76
imp 1615 1672
imp 1673 76
imp 1611 1674
imp 1675 76
imp 1676 952
imp 1677 76
imp 1678 76
imp 841 1679
imp 1680 76
imp 1681 76
imp 819 1682
imp 1683 76
imp 1684 76
imp 1604 1685
imp 1686 76
imp 1687 76
all 1688
imp 1689 76
imp 1690 76
all 1691
imp 1692 76
imp 1693 76
all 1694
imp 1695 76
imp 1696 76
all 1697
imp 1698 76
imp 1699 977
imp 1700 76
imp 1701 76
imp 1580 1702
imp 1703 76
imp 1704 76
all 1705
imp 1706 76
imp 1707 76
all 1708
imp 1709 76
imp 1710 711
imp 1711 76
imp 1712 76
imp 296 1713
imp 1714 76
imp 1715 76
all 1716
imp 1717 76
imp 1718 76
all 1719
imp 1720 76
imp 1038 1721
all 1722
imp 1723 76
imp 1034 1724
imp 1725 76
imp 1726 76
imp 332 1727
imp 1728 76
imp 1729 76
all 1730
imp 1731 76
imp 1732 76
all 1733
imp 1734 76
* 201 782
s 1736
= 147 1737
imp 1738 76
all 1739
imp 1740 76
* 1 1737
+ 1742 17
= 552 1743
imp 1744 76
all 1745
imp 1746 76
imp 1747 76
imp 1741 1748
imp 1749 76
= 435 518
imp 1751 76
all 1752
imp 1753 76
+ 523 433
= 17 1755
imp 1756 76
all 1757
imp 1758 76
imp 1759 76
imp 1754 1760
imp 1761 76
imp 1762 76
imp 513 1763
imp 1764 76
imp 1765 76
imp 363 1766
imp 1767 76
imp 1768 76
all 1769
imp 1770 76
imp 1771 76
all 1772
imp 1773 76
s 856
+ 1775 1
= 1776 844
imp 1777 76
all 1778
imp 1779 76
imp 1780 161
= 850 856
imp 1782 76
all 1783
imp 1784 76
= 855 868
v n24
s 1787
= 147 1788
imp 1789 76
all 1790
imp 1791 76
imp 1792 388
all 1793
all 1794
s 1619
* 1796 5
s 1797
= 514 1798
imp 1799 76
all 1800
imp 1801 76
* 1 1798
+ 1803 200
= 17 1804
imp 1805 76
all 1806
imp 1807 76
imp 1808 76
imp 1802 1809
imp 1810 76
imp 1811 76
imp 1795 1812
imp 1813 76
imp 1814 76
imp 363 1815
imp 1816 76
imp 1817 76
all 1818
imp 1819 76
imp 1820 76
all 1821
imp 1822 76
imp 1823 929
imp 1824 76
imp 1825 76
imp 1786 1826
imp 1827 76
imp 1828 76
all 1829
imp 1830 76
imp 1831 76
all 1832
imp 1833 76
imp 1834 76
all 1835
imp 1836 76
imp 1837 76
all 1838
imp 1839 76
imp 1785 1840
imp 1841 76
imp 1781 1842
imp 1843 76
imp 1844 952
imp 1845 76
imp 1846 76
imp 841 1847
imp 1848 76
imp 1849 76
imp 819 1850
imp 1851 76
imp 1852 76
imp 1774 1853
imp 1854 76
imp 1855 76
all 1856
imp 1857 76
imp 1858 76
all 1859
imp 1860 76
imp 1861 76
all 1862
imp 1863 76
imp 1864 76
all 1865
imp 1866 76
imp 1867 977
imp 1868 76
imp 1869 76
imp 1750 1870
imp 1871 76
imp 1872 76
all 1873
imp 1874 76
imp 1875 76
all 1876
imp 1877 76
imp 1878 711
imp 1879 76
imp 1880 76
imp 296 1881
imp 1882 76
imp 1883 76
all 1884
imp 1885 76
imp 1886 76
all 1887
imp 1888 76
imp 1223 1889
all 1890
imp 1891 76
imp 1219 1892
imp 1893 76
imp 1894 76
imp 332 1895
imp 1896 76
imp 1897 76
all 1898
imp 1899 76
imp 1900 76
all 1901
imp 1902 76
* 434 491
s 1904
= 147 1905
imp 1906 76
all 1907
imp 1908 76
* 1 1905
+ 1910 17
= 844 1911
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
imp 1909 1916
imp 1917 76
= 435 1392
imp 1919 76
all 1920
imp 1921 76
+ 1397 433
= 17 1923
imp 1924 76
all 1925
imp 1926 76
imp 1927 76
imp 1922 1928
imp 1929 76
imp 1930 76
imp 1390 1931
imp 1932 76
imp 1933 76
imp 363 1934
imp 1935 76
imp 1936 76
all 1937
imp 1938 76
imp 1939 76
all 1940
imp 1941 76
= 147 553
imp 1943 76
all 1944
imp 1945 76
imp 1946 388
all 1947
all 1948
s 425
* 1950 5
s 1951
= 514 1952
imp 1953 76
all 1954
imp 1955 76
* 1 1952
+ 1957 200
= 17 1958
imp 1959 76
all 1960
imp 1961 76
imp 1962 76
imp 1956 1963
imp 1964 76
imp 1965 76
imp 1949 1966
imp 1967 76
imp 1968 76
imp 363 1969
imp 1970 76
imp 1971 76
all 1972
imp 1973 76
imp 1974 76
all 1975
imp 1976 76
+ 792 1
= 1978 436
imp 1979 76
all 1980
imp 1981 76
imp 1982 161
+ 436 1
= 1984 791
imp 1985 76
all 1986
imp 1987 76
+ 782 99
= 1989 553
= 147 868
imp 1991 76
all 1992
imp 1993 76
imp 1994 388
all 1995
all 1996
s 1616
* 1998 5
s 1999
= 514 2000
imp 2001 76
all 2002
imp 2003 76
* 1 2000
+ 2005 200
= 17 2006
imp 2007 76
all 2008
imp 2009 76
imp 2010 76
imp 2004 2011
imp 2012 76
imp 2013 76
imp 1997 2014
imp 2015 76
imp 2016 76
imp 363 2017
imp 2018 76
imp 2019 76
all 2020
imp 2021 76
imp 2022 76
all 2023
imp 2024 76
= 199 1047
imp 2026 76
all 2027
imp 2028 76
+ 1052 114
= 17 2030
imp 2031 76
all 2032
imp 2033 76
imp 2034 76
imp 2029 2035
imp 2036 76
imp 2037 76
imp 1045 2038
imp 2039 76
imp 2040 76
imp 363 2041
imp 2042 76
imp 2043 76
all 2044
imp 2045 76
imp 2046 76
all 2047
imp 2048 76
imp 2049 926
imp 2050 76
imp 2051 76
imp 2025 2052
imp 2053 76
imp 2054 76
imp 1990 2055
imp 2056 76
imp 2057 76
all 2058
imp 2059 76
imp 2060 76
all 2061
imp 2062 76
imp 2063 76
all 2064
imp 2065 76
imp 2066 76
all 2067
imp 2068 76
imp 1988 2069
imp 2070 76
imp 1983 2071
imp 2072 76
imp 2073 952
imp 2074 76
imp 2075 76
imp 841 2076
imp 2077 76
imp 2078 76
imp 1977 2079
imp 2080 76
imp 2081 76
imp 1942 2082
imp 2083 76
imp 2084 76
all 2085
imp 2086 76
imp 2087 76
all 2088
imp 2089 76
imp 2090 76
all 2091
imp 2092 76
imp 2093 76
all 2094
imp 2095 76
imp 2096 977
imp 2097 76
imp 2098 76
imp 1918 2099
imp 2100 76
imp 2101 76
all 2102
imp 2103 76
imp 2104 76
all 2105
imp 2106 76
imp 2107 1547
imp 2108 76
imp 2109 76
imp 1903 2110
imp 2111 76
imp 2112 76
all 2113
imp 2114 76
imp 2115 76
all 2116
imp 2117 76
imp 1735 2118
all 2119
all 2120
all 2121
all 2122
all 2123
= 333 114
imp 2125 76
all 2126
imp 2127 76
+ 1950 1
= 2129 491
imp 2130 76
all 2131
imp 2132 76
imp 2133 496
= 498 425
imp 2135 76
all 2136
imp 2137 76
= 504 396
= 147 1627
imp 2140 76
all 2141
imp 2142 76
imp 2143 388
all 2144
all 2145
s 516
* 2147 5
s 2148
= 514 2149
imp 2150 76
all 2151
imp 2152 76
* 1 2149
+ 2154 200
= 17 2155
imp 2156 76
all 2157
imp 2158 76
imp 2159 76
imp 2153 2160
imp 2161 76
imp 2162 76
imp 2146 2163
imp 2164 76
imp 2165 76
imp 363 2166
imp 2167 76
imp 2168 76
all 2169
imp 2170 76
imp 2171 76
all 2172
imp 2173 76
imp 2174 623
imp 2175 76
imp 2176 76
imp 2139 2177
imp 2178 76
imp 2179 76
all 2180
imp 2181 76
imp 2182 76
all 2183
imp 2184 76
imp 2185 76
all 2186
imp 2187 76
imp 2188 76
all 2189
imp 2190 76
imp 2138 2191
imp 2192 76
imp 2134 2193
imp 2194 76
= 433 661
imp 2196 76
imp 660 2197
imp 2198 76
imp 2199 76
imp 2195 2200
imp 2201 76
imp 2202 76
imp 489 2203
imp 2204 76
imp 2205 76
imp 465 2206
imp 2207 76
imp 2208 76
imp 423 2209
imp 2210 76
imp 2211 76
all 2212
imp 2213 76
imp 2214 76
all 2215
imp 2216 76
imp 2217 76
all 2218
imp 2219 76
imp 2220 76
all 2221
imp 2222 76
imp 2223 76
all 2224
imp 2225 76
imp 1580 980
imp 2227 76
imp 2228 76
all 2229
imp 2230 76
imp 2231 76
all 2232
imp 2233 76
* 5 114
* 200 1
= 2235 2236
imp 2234 2237
imp 2226 2238
imp 2128 2239
all 2240
all 2241
all 2242
* 201 5
s 2244
= 199 2245
imp 2246 76
all 2247
imp 2248 76
* 1 2245
+ 2250 114
= 17 2251
imp 2252 76
all 2253
imp 2254 76
imp 2255 76
imp 2249 2256
imp 2257 76
= 7 433
imp 2259 76
all 2260
imp 2261 76
= 394 1092
imp 2263 76
all 2264
imp 2265 76
+ 1097 392
= 17 2267
imp 2268 76
all 2269
imp 2270 76
imp 2271 76
imp 2266 2272
imp 2273 76
imp 2274 76
imp 1090 2275
imp 2276 76
imp 2277 76
imp 363 2278
imp 2279 76
imp 2280 76
all 2281
imp 2282 76
imp 2283 76
all 2284
imp 2285 76
= 1776 491
imp 2287 76
all 2288
imp 2289 76
imp 2290 496
= 498 856
imp 2292 76
all 2293
imp 2294 76
= 504 868
imp 1823 623
imp 2297 76
imp 2298 76
imp 2296 2299
imp 2300 76
imp 2301 76
all 2302
imp 2303 76
imp 2304 76
all 2305
imp 2306 76
imp 2307 76
all 2308
imp 2309 76
imp 2310 76
all 2311
imp 2312 76
imp 2295 2313
imp 2314 76
imp 2291 2315
imp 2316 76
* 645 515
s 2318
= 7 2319
imp 2320 76
all 2321
imp 2322 76
* 1 2319
+ 2324 5
= 867 2325
imp 2326 76
all 2327
imp 2328 76
imp 2329 76
imp 2323 2330
imp 2331 76
imp 2332 663
imp 2333 76
imp 2334 76
imp 2317 2335
imp 2336 76
imp 2337 76
imp 489 2338
imp 2339 76
imp 2340 76
imp 465 2341
imp 2342 76
imp 2343 76
imp 2286 2344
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
imp 2355 76
all 2356
imp 2357 76
imp 2358 76
all 2359
imp 2360 76
imp 2361 711
imp 2362 76
imp 2363 76
imp 296 2364
imp 2365 76
imp 2366 76
all 2367
imp 2368 76
imp 2369 76
all 2370
imp 2371 76
imp 2262 2372
all 2373
imp 2374 76
imp 2258 2375
imp 2376 76
imp 2377 76
imp 332 2378
imp 2379 76
imp 2380 76
all 2381
imp 2382 76
imp 2383 76
all 2384
imp 2385 76
= 333 2245
imp 2387 76
all 2388
imp 2389 76
+ 2250 99
= 17 2391
imp 2392 76
all 2393
imp 2394 76
imp 2395 76
imp 2390 2396
imp 2397 76
* 201 395
s 2399
= 147 2400
imp 2401 76
all 2402
imp 2403 76
* 1 2400
+ 2405 17
= 544 2406
imp 2407 76
all 2408
imp 2409 76
imp 2410 76
imp 2404 2411
imp 2412 76
= 435 1092
imp 2414 76
all 2415
imp 2416 76
+ 1097 433
= 17 2418
imp 2419 76
all 2420
imp 2421 76
imp 2422 76
imp 2417 2423
imp 2424 76
imp 2425 76
imp 1090 2426
imp 2427 76
imp 2428 76
imp 363 2429
imp 2430 76
imp 2431 76
all 2432
imp 2433 76
imp 2434 76
all 2435
imp 2436 76
+ 1998 1
= 2438 844
imp 2439 76
all 2440
imp 2441 76
imp 2442 161
= 850 1616
imp 2444 76
all 2445
imp 2446 76
= 855 1627
v n25
s 2449
= 147 2450
imp 2451 76
all 2452
imp 2453 76
imp 2454 388
all 2455
all 2456
s 1259
s 2458
* 2459 5
s 2460
= 514 2461
imp 2462 76
all 2463
imp 2464 76
* 1 2461
+ 2466 200
= 17 2467
imp 2468 76
all 2469
imp 2470 76
imp 2471 76
imp 2465 2472
imp 2473 76
imp 2474 76
imp 2457 2475
imp 2476 76
imp 2477 76
imp 363 2478
imp 2479 76
imp 2480 76
all 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
imp 2486 929
imp 2487 76
imp 2488 76
imp 2448 2489
imp 2490 76
imp 2491 76
all 2492
imp 2493 76
imp 2494 76
all 2495
imp 2496 76
imp 2497 76
all 2498
imp 2499 76
imp 2500 76
all 2501
imp 2502 76
imp 2447 2503
imp 2504 76
imp 2443 2505
imp 2506 76
imp 2507 952
imp 2508 76
imp 2509 76
imp 841 2510
imp 2511 76
imp 2512 76
imp 819 2513
imp 2514 76
imp 2515 76
imp 2437 2516
imp 2517 76
imp 2518 76
all 2519
imp 2520 76
imp 2521 76
all 2522
imp 2523 76
imp 2524 76
all 2525
imp 2526 76
imp 2527 76
all 2528
imp 2529 76
imp 2530 977
imp 2531 76
imp 2532 76
imp 2413 2533
imp 2534 76
imp 2535 76
all 2536
imp 2537 76
imp 2538 76
all 2539
imp 2540 76
imp 2541 711
imp 2542 76
imp 2543 76
imp 296 2544
imp 2545 76
imp 2546 76
all 2547
imp 2548 76
imp 2549 76
all 2550
imp 2551 76
imp 2262 2552
all 2553
imp 2554 76
imp 2398 2555
imp 2556 76
imp 2557 76
imp 332 2558
imp 2559 76
imp 2560 76
all 2561
imp 2562 76
imp 2563 76
all 2564
imp 2565 76
* 5 99
* 114 1
= 2567 2568
imp 2566 2569
imp 2386 2570
all 2571
all 2572
imp 2243 2573
= 333 198
imp 2575 76
all 2576
imp 2577 76
imp 2578 2239
all 2579
all 2580
all 2581
s 201
* 2583 5
s 2584
= 199 2585
imp 2586 76
all 2587
imp 2588 76
* 1 2585
+ 2590 114
= 17 2591
imp 2592 76
all 2593
imp 2594 76
imp 2595 76
imp 2589 2596
imp 2597 76
= 7 434
imp 2599 76
all 2600
imp 2601 76
imp 2602 2372
all 2603
imp 2604 76
imp 2598 2605
imp 2606 76
imp 2607 76
imp 332 2608
imp 2609 76
imp 2610 76
all 2611
imp 2612 76
imp 2613 76
all 2614
imp 2615 76
= 333 2585
imp 2617 76
all 2618
imp 2619 76
+ 2590 99
= 17 2621
imp 2622 76
all 2623
imp 2624 76
imp 2625 76
imp 2620 2626
imp 2627 76
imp 2602 2552
all 2629
imp 2630 76
imp 2628 2631
imp 2632 76
imp 2633 76
imp 332 2634
imp 2635 76
imp 2636 76
all 2637
imp 2638 76
imp 2639 76
all 2640
imp 2641 76
imp 2642 2569
imp 2616 2643
all 2644
all 2645
imp 2582 2646
imp 2574 2647
all 2648
= 333 0
imp 2650 76
all 2651
imp 2652 76
= 394 555
imp 2654 76
all 2655
imp 2656 76
+ 560 392
= 17 2658
imp 2659 76
all 2660
imp 2661 76
imp 2662 76
imp 2657 2663
imp 2664 76
imp 2665 76
imp 551 2666
imp 2667 76
imp 2668 76
imp 363 2669
imp 2670 76
imp 2671 76
all 2672
imp 2673 76
imp 2674 76
all 2675
imp 2676 76
= 1978 491
imp 2678 76
all 2679
imp 2680 76
imp 2681 496
= 498 791
imp 2683 76
all 2684
imp 2685 76
= 504 553
imp 2025 623
imp 2688 76
imp 2689 76
imp 2687 2690
imp 2691 76
imp 2692 76
all 2693
imp 2694 76
imp 2695 76
all 2696
imp 2697 76
imp 2698 76
all 2699
imp 2700 76
imp 2701 76
all 2702
imp 2703 76
imp 2686 2704
imp 2705 76
imp 2682 2706
imp 2707 76
* 645 782
s 2709
= 7 2710
imp 2711 76
all 2712
imp 2713 76
* 1 2710
+ 2715 5
= 552 2716
imp 2717 76
all 2718
imp 2719 76
imp 2720 76
imp 2714 2721
imp 2722 76
imp 2723 2197
imp 2724 76
imp 2725 76
imp 2708 2726
imp 2727 76
imp 2728 76
imp 489 2729
imp 2730 76
imp 2731 76
imp 465 2732
imp 2733 76
imp 2734 76
imp 2677 2735
imp 2736 76
imp 2737 76
all 2738
imp 2739 76
imp 2740 76
all 2741
imp 2742 76
imp 2743 76
all 2744
imp 2745 76
imp 2746 76
all 2747
imp 2748 76
imp 2749 76
all 2750
imp 2751 76
= 435 555
imp 2753 76
all 2754
imp 2755 76
+ 560 433
= 17 2757
imp 2758 76
all 2759
imp 2760 76
imp 2761 76
imp 2756 2762
imp 2763 76
imp 2764 76
imp 551 2765
imp 2766 76
imp 2767 76
imp 363 2768
imp 2769 76
imp 2770 76
all 2771
imp 2772 76
imp 2773 76
all 2774
imp 2775 76
= 2129 844
imp 2777 76
all 2778
imp 2779 76
imp 2780 161
= 850 425
imp 2782 76
all 2783
imp 2784 76
= 855 396
imp 2174 929
imp 2787 76
imp 2788 76
imp 2786 2789
imp 2790 76
imp 2791 76
all 2792
imp 2793 76
imp 2794 76
all 2795
imp 2796 76
imp 2797 76
all 2798
imp 2799 76
imp 2800 76
all 2801
imp 2802 76
imp 2785 2803
imp 2804 76
imp 2781 2805
imp 2806 76
imp 2807 952
imp 2808 76
imp 2809 76
imp 841 2810
imp 2811 76
imp 2812 76
imp 819 2813
imp 2814 76
imp 2815 76
imp 2776 2816
imp 2817 76
imp 2818 76
all 2819
imp 2820 76
imp 2821 76
all 2822
imp 2823 76
imp 2824 76
all 2825
imp 2826 76
imp 2827 76
all 2828
imp 2829 76
imp 2830 977
imp 2831 76
imp 2832 76
imp 757 2833
imp 2834 76
imp 2835 76
all 2836
imp 2837 76
imp 2838 76
all 2839
imp 2840 76
imp 2841 2569
imp 2752 2842
imp 2653 2843
all 2844
all 2845
all 2846
= 199 319
imp 2848 76
all 2849
imp 2850 76
+ 324 114
= 17 2852
imp 2853 76
all 2854
imp 2855 76
imp 2856 76
imp 2851 2857
imp 2858 76
s 396
+ 2860 1
= 2861 491
imp 2862 76
all 2863
imp 2864 76
imp 2865 496
= 498 396
imp 2867 76
all 2868
imp 2869 76
= 504 516
= 147 2458
imp 2872 76
all 2873
imp 2874 76
imp 2875 388
all 2876
all 2877
s 859
* 2879 5
s 2880
= 514 2881
imp 2882 76
all 2883
imp 2884 76
* 1 2881
+ 2886 200
= 17 2887
imp 2888 76
all 2889
imp 2890 76
imp 2891 76
imp 2885 2892
imp 2893 76
imp 2894 76
imp 2878 2895
imp 2896 76
imp 2897 76
imp 363 2898
imp 2899 76
imp 2900 76
all 2901
imp 2902 76
imp 2903 76
all 2904
imp 2905 76
imp 2906 623
imp 2907 76
imp 2908 76
imp 2871 2909
imp 2910 76
imp 2911 76
all 2912
imp 2913 76
imp 2914 76
all 2915
imp 2916 76
imp 2917 76
all 2918
imp 2919 76
imp 2920 76
all 2921
imp 2922 76
imp 2870 2923
imp 2924 76
imp 2866 2925
imp 2926 76
imp 2927 1332
imp 2928 76
imp 2929 76
imp 489 2930
imp 2931 76
imp 2932 76
imp 465 2933
imp 2934 76
imp 2935 76
imp 1247 2936
imp 2937 76
imp 2938 76
all 2939
imp 2940 76
imp 2941 76
all 2942
imp 2943 76
imp 2944 76
all 2945
imp 2946 76
imp 2947 76
all 2948
imp 2949 76
imp 2950 76
all 2951
imp 2952 76
imp 2953 711
imp 2954 76
imp 2955 76
imp 296 2956
imp 2957 76
imp 2958 76
all 2959
imp 2960 76
imp 2961 76
all 2962
imp 2963 76
imp 349 2964
all 2965
imp 2966 76
imp 2859 2967
imp 2968 76
imp 2969 76
imp 332 2970
imp 2971 76
imp 2972 76
all 2973
imp 2974 76
imp 2975 76
all 2976
imp 2977 76
* 201 552
s 2979
= 147 2980
imp 2981 76
all 2982
imp 2983 76
* 1 2980
+ 2985 17
= 395 2986
imp 2987 76
all 2988
imp 2989 76
imp 2990 76
imp 2984 2991
imp 2992 76
imp 2993 1870
imp 2994 76
imp 2995 76
all 2996
imp 2997 76
imp 2998 76
all 2999
imp 3000 76
imp 3001 711
imp 3002 76
imp 3003 76
imp 296 3004
imp 3005 76
imp 3006 76
all 3007
imp 3008 76
imp 3009 76
all 3010
imp 3011 76
imp 349 3012
all 3013
imp 3014 76
imp 345 3015
imp 3016 76
imp 3017 76
imp 332 3018
imp 3019 76
imp 3020 76
all 3021
imp 3022 76
imp 3023 76
all 3024
imp 3025 76
* 5 17
* 99 1
= 3027 3028
imp 3026 3029
imp 2978 3030
all 3031
all 3032
imp 2847 3033
ind 2574
* 1 99
* 114 5
= 3036 3037
= 1 17
imp 349 2372
all 3040
imp 3041 76
imp 345 3042
imp 3043 76
imp 3044 76
imp 332 3045
imp 3046 76
imp 3047 76
all 3048
imp 3049 76
imp 3050 76
all 3051
imp 3052 76
imp 3053 161
= 147 1618
imp 3055 76
all 3056
imp 3057 76
imp 3058 388
all 3059
all 3060
* 1627 5
s 3062
= 394 3063
imp 3064 76
all 3065
imp 3066 76
* 1 3063
+ 3068 392
= 17 3069
imp 3070 76
all 3071
imp 3072 76
imp 3073 76
imp 3067 3074
imp 3075 76
imp 3076 76
imp 3061 3077
imp 3078 76
imp 3079 76
imp 363 3080
imp 3081 76
imp 3082 76
all 3083
imp 3084 76
imp 3085 76
all 3086
imp 3087 76
* 645 867
s 3089
= 7 3090
imp 3091 76
all 3092
imp 3093 76
* 1 3090
+ 3095 5
= 506 3096
imp 3097 76
all 3098
imp 3099 76
imp 3100 76
imp 3094 3101
imp 3102 76
imp 3103 663
imp 3104 76
imp 3105 76
imp 644 3106
imp 3107 76
imp 3108 76
imp 489 3109
imp 3110 76
imp 3111 76
imp 465 3112
imp 3113 76
imp 3114 76
imp 3088 3115
imp 3116 76
imp 3117 76
all 3118
imp 3119 76
imp 3120 76
all 3121
imp 3122 76
imp 3123 76
all 3124
imp 3125 76
imp 3126 76
all 3127
imp 3128 76
imp 3129 76
all 3130
imp 3131 76
imp 3132 711
imp 3133 76
imp 3134 76
imp 296 3135
imp 3136 76
imp 3137 76
all 3138
imp 3139 76
imp 3140 76
all 3141
imp 3142 76
imp 349 3143
all 3144
imp 3145 76
imp 345 3146
imp 3147 76
imp 3148 76
imp 332 3149
imp 3150 76
imp 3151 76
all 3152
imp 3153 76
imp 3154 76
all 3155
imp 3156 76
imp 3157 161
all 3158
* 645 506
s 3160
= 7 3161
imp 3162 76
all 3163
imp 3164 76
* 1 3161
+ 3166 5
= 858 3167
imp 3168 76
all 3169
imp 3170 76
imp 3171 76
imp 3165 3172
imp 3173 76
imp 3174 663
imp 3175 76
imp 3176 76
imp 644 3177
imp 3178 76
imp 3179 76
imp 489 3180
imp 3181 76
imp 3182 76
imp 465 3183
imp 3184 76
imp 3185 76
imp 423 3186
imp 3187 76
imp 3188 76
all 3189
imp 3190 76
imp 3191 76
all 3192
imp 3193 76
imp 3194 76
all 3195
imp 3196 76
imp 3197 76
all 3198
imp 3199 76
imp 3200 76
all 3201
imp 3202 76
imp 3203 711
imp 3204 76
imp 3205 76
imp 296 3206
imp 3207 76
imp 3208 76
all 3209
imp 3210 76
imp 3211 76
all 3212
imp 3213 76
imp 349 3214
all 3215
imp 3216 76
imp 345 3217
imp 3218 76
imp 3219 76
imp 332 3220
imp 3221 76
imp 3222 76
all 3223
imp 3224 76
imp 3225 76
all 3226
imp 3227 76
imp 3228 161
all 3229
all 3230
= 1618 653
imp 3232 76
all 3233
imp 3234 76
imp 3235 76
imp 651 3236
imp 3237 76
imp 3238 663
imp 3239 76
imp 3240 76
imp 644 3241
imp 3242 76
imp 3243 76
imp 489 3244
imp 3245 76
imp 3246 76
imp 465 3247
imp 3248 76
imp 3249 76
imp 423 3250
imp 3251 76
imp 3252 76
all 3253
imp 3254 76
imp 3255 76
all 3256
imp 3257 76
imp 3258 76
all 3259
imp 3260 76
imp 3261 76
all 3262
imp 3263 76
imp 3264 76
all 3265
imp 3266 76
imp 3267 711
imp 3268 76
imp 3269 76
imp 296 3270
imp 3271 76
imp 3272 76
all 3273
imp 3274 76
imp 3275 76
all 3276
imp 3277 76
imp 349 3278
all 3279
imp 3280 76
imp 345 3281
imp 3282 76
imp 3283 76
imp 332 3284
imp 3285 76
imp 3286 76
all 3287
imp 3288 76
imp 3289 76
all 3290
imp 3291 76
imp 3292 161
all 3293
all 3294
all 3295
hyp
spec 741 392 3297
spec 3296 433 3298
spec 3231 200 3299
spec 3159 198 3300
spec 3054 5 3301
mp 2978 3302 3297
refl 5
law 3304
subst 3039 5 0 3303 3305
* 0 99
= 3307 2568
= 1 5
imp 349 2552
all 3310
imp 3311 76
imp 345 3312
imp 3313 76
imp 3314 76
imp 332 3315
imp 3316 76
imp 3317 76
all 3318
imp 3319 76
imp 3320 76
all 3321
imp 3322 76
imp 3323 161
* 201 544
s 3325
= 147 3326
imp 3327 76
all 3328
imp 3329 76
* 1 3326
+ 3331 17
= 364 3332
imp 3333 76
all 3334
imp 3335 76
imp 3336 76
imp 3330 3337
imp 3338 76
imp 3339 980
imp 3340 76
imp 3341 76
all 3342
imp 3343 76
imp 3344 76
all 3345
imp 3346 76
imp 3347 711
imp 3348 76
imp 3349 76
imp 296 3350
imp 3351 76
imp 3352 76
all 3353
imp 3354 76
imp 3355 76
all 3356
imp 3357 76
imp 349 3358
all 3359
imp 3360 76
imp 345 3361
imp 3362 76
imp 3363 76
imp 332 3364
imp 3365 76
imp 3366 76
all 3367
imp 3368 76
imp 3369 76
all 3370
imp 3371 76
imp 3372 161
all 3373
= 515 750
imp 3375 76
all 3376
imp 3377 76
imp 3378 76
imp 748 3379
imp 3380 76
imp 3381 980
imp 3382 76
imp 3383 76
all 3384
imp 3385 76
imp 3386 76
all 3387
imp 3388 76
imp 3389 711
imp 3390 76
imp 3391 76
imp 296 3392
imp 3393 76
imp 3394 76
all 3395
imp 3396 76
imp 3397 76
all 3398
imp 3399 76
imp 349 3400
all 3401
imp 3402 76
imp 345 3403
imp 3404 76
imp 3405 76
imp 332 3406
imp 3407 76
imp 3408 76
all 3409
imp 3410 76
imp 3411 76
all 3412
imp 3413 76
imp 3414 161
all 3415
all 3416
spec 1017 392 3297
spec 3417 433 3418
spec 3374 114 3419
spec 3324 1 3420
mp 3026 3421 3297
refl 1
law 3423
subst 3309 1 0 3422 3424
= 3307 1
* 99 0
* 114 0
= 1 3428
mul0 99
law 3430
refl 3427
law 3432
subst 3429 3427 0 3431 3433
spec 49 17 3297
subst 3426 0 3427 3434 3435
subst 3308 0 1 3425 3436
subst 3038 0 5 3306 3437
intro 3438
intro 3439
gen 3440
gen 3441
intro 3442
mp 3034 3035 3443
* 393 5
s 3445
= 199 3446
imp 3447 76
all 3448
imp 3449 76
* 1 3446
+ 3451 114
= 17 3452
imp 3453 76
all 3454
imp 3455 76
imp 3456 76
imp 3450 3457
imp 3458 76
= 7 491
imp 3460 76
all 3461
imp 3462 76
= 394 1268
imp 3464 76
all 3465
imp 3466 76
+ 1273 392
= 17 3468
imp 3469 76
all 3470
imp 3471 76
imp 3472 76
imp 3467 3473
imp 3474 76
imp 3475 76
imp 1266 3476
imp 3477 76
imp 3478 76
imp 363 3479
imp 3480 76
imp 3481 76
all 3482
imp 3483 76
imp 3484 76
all 3485
imp 3486 76
+ 2147 1
= 3488 491
imp 3489 76
all 3490
imp 3491 76
imp 3492 496
= 498 516
imp 3494 76
all 3495
imp 3496 76
= 504 859
v n26
s 3499
= 147 3500
imp 3501 76
all 3502
imp 3503 76
imp 3504 388
all 3505
all 3506
s 1788
* 3508 5
s 3509
= 514 3510
imp 3511 76
all 3512
imp 3513 76
* 1 3510
+ 3515 200
= 17 3516
imp 3517 76
all 3518
imp 3519 76
imp 3520 76
imp 3514 3521
imp 3522 76
imp 3523 76
imp 3507 3524
imp 3525 76
imp 3526 76
imp 363 3527
imp 3528 76
imp 3529 76
all 3530
imp 3531 76
imp 3532 76
all 3533
imp 3534 76
imp 3535 623
imp 3536 76
imp 3537 76
imp 3498 3538
imp 3539 76
imp 3540 76
all 3541
imp 3542 76
imp 3543 76
all 3544
imp 3545 76
imp 3546 76
all 3547
imp 3548 76
imp 3549 76
all 3550
imp 3551 76
imp 3497 3552
imp 3553 76
imp 3493 3554
imp 3555 76
imp 3556 3177
imp 3557 76
imp 3558 76
imp 489 3559
imp 3560 76
imp 3561 76
imp 465 3562
imp 3563 76
imp 3564 76
imp 3487 3565
imp 3566 76
imp 3567 76
all 3568
imp 3569 76
imp 3570 76
all 3571
imp 3572 76
imp 3573 76
all 3574
imp 3575 76
imp 3576 76
all 3577
imp 3578 76
imp 3579 76
all 3580
imp 3581 76
imp 3582 711
imp 3583 76
imp 3584 76
imp 296 3585
imp 3586 76
imp 3587 76
all 3588
imp 3589 76
imp 3590 76
all 3591
imp 3592 76
imp 3463 3593
all 3594
imp 3595 76
imp 3459 3596
imp 3597 76
imp 3598 76
imp 332 3599
imp 3600 76
imp 3601 76
all 3602
imp 3603 76
imp 3604 76
all 3605
imp 3606 76
= 435 1952
imp 3608 76
all 3609
imp 3610 76
+ 1957 433
= 17 3612
imp 3613 76
all 3614
imp 3615 76
imp 3616 76
imp 3611 3617
imp 3618 76
imp 3619 76
imp 1949 3620
imp 3621 76
imp 3622 76
imp 363 3623
imp 3624 76
imp 3625 76
all 3626
imp 3627 76
imp 3628 76
all 3629
imp 3630 76
= 843 436
imp 3632 76
all 3633
imp 3634 76
imp 3635 496
= 1984 783
imp 3637 76
all 3638
imp 3639 76
= 1989 856
imp 2049 620
imp 3642 76
imp 3643 76
imp 896 3644
imp 3645 76
imp 3646 76
imp 3641 3647
imp 3648 76
imp 3649 76
all 3650
imp 3651 76
imp 3652 76
all 3653
imp 3654 76
imp 3655 76
all 3656
imp 3657 76
imp 3658 76
all 3659
imp 3660 76
imp 3640 3661
imp 3662 76
imp 3636 3663
imp 3664 76
* 437 395
s 3666
= 7 3667
imp 3668 76
all 3669
imp 3670 76
* 1 3667
+ 3672 5
= 544 3673
imp 3674 76
all 3675
imp 3676 76
imp 3677 76
imp 3671 3678
imp 3679 76
imp 3680 663
imp 3681 76
imp 3682 76
imp 3665 3683
imp 3684 76
imp 3685 76
imp 489 3686
imp 3687 76
imp 3688 76
imp 3631 3689
imp 3690 76
imp 3691 76
imp 1072 3692
imp 3693 76
imp 3694 76
all 3695
imp 3696 76
imp 3697 76
all 3698
imp 3699 76
imp 3700 76
all 3701
imp 3702 76
imp 3703 76
all 3704
imp 3705 76
imp 3706 76
all 3707
imp 3708 76
= 99 8
imp 3710 76
imp 3709 3711
imp 3712 76
imp 3713 76
imp 3607 3714
imp 3715 76
imp 3716 76
all 3717
imp 3718 76
imp 3719 76
all 3720
s 434
* 3722 5
s 3723
= 333 3724
imp 3725 76
all 3726
imp 3727 76
* 1 3724
+ 3729 99
= 17 3730
imp 3731 76
all 3732
imp 3733 76
imp 3734 76
imp 3728 3735
imp 3736 76
= 7 393
imp 3738 76
all 3739
imp 3740 76
= 2438 491
imp 3742 76
all 3743
imp 3744 76
imp 3745 496
= 498 1616
imp 3747 76
all 3748
imp 3749 76
= 504 1627
imp 2486 623
imp 3752 76
imp 3753 76
imp 3751 3754
imp 3755 76
imp 3756 76
all 3757
imp 3758 76
imp 3759 76
all 3760
imp 3761 76
imp 3762 76
all 3763
imp 3764 76
imp 3765 76
all 3766
imp 3767 76
imp 3750 3768
imp 3769 76
imp 3746 3770
imp 3771 76
imp 3772 3106
imp 3773 76
imp 3774 76
imp 489 3775
imp 3776 76
imp 3777 76
imp 465 3778
imp 3779 76
imp 3780 76
imp 3088 3781
imp 3782 76
imp 3783 76
all 3784
imp 3785 76
imp 3786 76
all 3787
imp 3788 76
imp 3789 76
all 3790
imp 3791 76
imp 3792 76
all 3793
imp 3794 76
imp 3795 76
all 3796
imp 3797 76
imp 3798 711
imp 3799 76
imp 3800 76
imp 296 3801
imp 3802 76
imp 3803 76
all 3804
imp 3805 76
imp 3806 76
all 3807
imp 3808 76
imp 3741 3809
all 3810
imp 3811 76
imp 3737 3812
imp 3813 76
imp 3814 76
imp 332 3815
imp 3816 76
imp 3817 76
all 3818
imp 3819 76
imp 3820 76
all 3821
imp 3822 76
* 645 5
s 3824
= 199 3825
imp 3826 76
all 3827
imp 3828 76
* 1 3825
+ 3830 114
= 17 3831
imp 3832 76
all 3833
imp 3834 76
imp 3835 76
imp 3829 3836
imp 3837 76
= 7 844
imp 3839 76
all 3840
imp 3841 76
= 147 1787
imp 3843 76
all 3844
imp 3845 76
imp 3846 388
all 3847
all 3848
* 1619 5
s 3850
= 394 3851
imp 3852 76
all 3853
imp 3854 76
* 1 3851
+ 3856 392
= 17 3857
imp 3858 76
all 3859
imp 3860 76
imp 3861 76
imp 3855 3862
imp 3863 76
imp 3864 76
imp 3849 3865
imp 3866 76
imp 3867 76
imp 363 3868
imp 3869 76
imp 3870 76
all 3871
imp 3872 76
imp 3873 76
all 3874
imp 3875 76
+ 869 1
= 3877 491
imp 3878 76
all 3879
imp 3880 76
imp 3881 496
= 498 868
imp 3883 76
all 3884
imp 3885 76
= 504 1619
v n27
s 3888
= 147 3889
imp 3890 76
all 3891
imp 3892 76
imp 3893 388
all 3894
all 3895
s 2450
* 3897 5
s 3898
= 514 3899
imp 3900 76
all 3901
imp 3902 76
* 1 3899
+ 3904 200
= 17 3905
imp 3906 76
all 3907
imp 3908 76
imp 3909 76
imp 3903 3910
imp 3911 76
imp 3912 76
imp 3896 3913
imp 3914 76
imp 3915 76
imp 363 3916
imp 3917 76
imp 3918 76
all 3919
imp 3920 76
imp 3921 76
all 3922
imp 3923 76
imp 3924 623
imp 3925 76
imp 3926 76
imp 3887 3927
imp 3928 76
imp 3929 76
all 3930
imp 3931 76
imp 3932 76
all 3933
imp 3934 76
imp 3935 76
all 3936
imp 3937 76
imp 3938 76
all 3939
imp 3940 76
imp 3886 3941
imp 3942 76
imp 3882 3943
imp 3944 76
* 645 858
s 3946
= 7 3947
imp 3948 76
all 3949
imp 3950 76
* 1 3947
+ 3952 5
= 1618 3953
imp 3954 76
all 3955
imp 3956 76
imp 3957 76
imp 3951 3958
imp 3959 76
imp 3960 663
imp 3961 76
imp 3962 76
imp 3945 3963
imp 3964 76
imp 3965 76
imp 489 3966
imp 3967 76
imp 3968 76
imp 465 3969
imp 3970 76
imp 3971 76
imp 3876 3972
imp 3973 76
imp 3974 76
all 3975
imp 3976 76
imp 3977 76
all 3978
imp 3979 76
imp 3980 76
all 3981
imp 3982 76
imp 3983 76
all 3984
imp 3985 76
imp 3986 76
all 3987
imp 3988 76
imp 3989 711
imp 3990 76
imp 3991 76
imp 296 3992
imp 3993 76
imp 3994 76
all 3995
imp 3996 76
imp 3997 76
all 3998
imp 3999 76
imp 3842 4000
all 4001
imp 4002 76
imp 3838 4003
imp 4004 76
imp 4005 76
imp 332 4006
imp 4007 76
imp 4008 76
all 4009
imp 4010 76
imp 4011 76
all 4012
imp 4013 76
= 147 867
imp 4015 76
all 4016
imp 4017 76
imp 4018 388
all 4019
all 4020
* 1616 5
s 4022
= 394 4023
imp 4024 76
all 4025
imp 4026 76
* 1 4023
+ 4028 392
= 17 4029
imp 4030 76
all 4031
imp 4032 76
imp 4033 76
imp 4027 4034
imp 4035 76
imp 4036 76
imp 4021 4037
imp 4038 76
imp 4039 76
imp 363 4040
imp 4041 76
imp 4042 76
all 4043
imp 4044 76
imp 4045 76
all 4046
imp 4047 76
= 147 396
imp 4049 76
all 4050
imp 4051 76
imp 4052 388
all 4053
all 4054
* 842 5
s 4056
= 435 4057
imp 4058 76
all 4059
imp 4060 76
* 1 4057
+ 4062 433
= 17 4063
imp 4064 76
all 4065
imp 4066 76
imp 4067 76
imp 4061 4068
imp 4069 76
imp 4070 76
imp 4055 4071
imp 4072 76
imp 4073 76
imp 363 4074
imp 4075 76
imp 4076 76
all 4077
imp 4078 76
imp 4079 76
all 4080
imp 4081 76
= 1606 503
imp 4083 76
all 4084
imp 4085 76
imp 4086 496
+ 503 1
= 4088 553
imp 4089 76
all 4090
imp 4091 76
+ 552 99
= 4093 1616
= 199 4023
imp 4095 76
all 4096
imp 4097 76
+ 4028 114
= 17 4099
imp 4100 76
all 4101
imp 4102 76
imp 4103 76
imp 4098 4104
imp 4105 76
imp 4106 76
imp 4021 4107
imp 4108 76
imp 4109 76
imp 363 4110
imp 4111 76
imp 4112 76
all 4113
imp 4114 76
imp 4115 76
all 4116
imp 4117 76
imp 4118 620
imp 4119 76
imp 4120 76
imp 1655 4121
imp 4122 76
imp 4123 76
imp 4094 4124
imp 4125 76
imp 4126 76
all 4127
imp 4128 76
imp 4129 76
all 4130
imp 4131 76
imp 4132 76
all 4133
imp 4134 76
imp 4135 76
all 4136
imp 4137 76
imp 4092 4138
imp 4139 76
imp 4087 4140
imp 4141 76
* 791 544
s 4143
= 7 4144
imp 4145 76
all 4146
imp 4147 76
* 1 4144
+ 4149 5
= 364 4150
imp 4151 76
all 4152
imp 4153 76
imp 4154 76
imp 4148 4155
imp 4156 76
imp 4157 663
imp 4158 76
imp 4159 76
imp 4142 4160
imp 4161 76
imp 4162 76
imp 489 4163
imp 4164 76
imp 4165 76
imp 4082 4166
imp 4167 76
imp 4168 76
imp 4048 4169
imp 4170 76
imp 4171 76
all 4172
imp 4173 76
imp 4174 76
all 4175
imp 4176 76
imp 4177 76
all 4178
imp 4179 76
imp 4180 76
all 4181
imp 4182 76
imp 4183 76
all 4184
imp 4185 76
imp 4186 1547
imp 4187 76
imp 4188 76
imp 4014 4189
imp 4190 76
imp 4191 76
all 4192
imp 4193 76
imp 4194 76
all 4195
imp 4196 76
imp 3823 4197
imp 1038 3593
all 4199
imp 4200 76
imp 1034 4201
imp 4202 76
imp 4203 76
imp 332 4204
imp 4205 76
imp 4206 76
all 4207
imp 4208 76
imp 4209 76
all 4210
imp 4211 76
= 147 2449
imp 4213 76
all 4214
imp 4215 76
imp 4216 388
all 4217
all 4218
* 2458 5
s 4220
= 394 4221
imp 4222 76
all 4223
imp 4224 76
* 1 4221
+ 4226 392
= 17 4227
imp 4228 76
all 4229
imp 4230 76
imp 4231 76
imp 4225 4232
imp 4233 76
imp 4234 76
imp 4219 4235
imp 4236 76
imp 4237 76
imp 363 4238
imp 4239 76
imp 4240 76
all 4241
imp 4242 76
imp 4243 76
all 4244
imp 4245 76
+ 1628 1
= 4247 491
imp 4248 76
all 4249
imp 4250 76
imp 4251 496
= 498 1627
imp 4253 76
all 4254
imp 4255 76
= 504 2458
v n28
s 4258
= 147 4259
imp 4260 76
all 4261
imp 4262 76
imp 4263 388
all 4264
all 4265
s 3500
* 4267 5
s 4268
= 514 4269
imp 4270 76
all 4271
imp 4272 76
* 1 4269
+ 4274 200
= 17 4275
imp 4276 76
all 4277
imp 4278 76
imp 4279 76
imp 4273 4280
imp 4281 76
imp 4282 76
imp 4266 4283
imp 4284 76
imp 4285 76
imp 363 4286
imp 4287 76
imp 4288 76
all 4289
imp 4290 76
imp 4291 76
all 4292
imp 4293 76
imp 4294 623
imp 4295 76
imp 4296 76
imp 4257 4297
imp 4298 76
imp 4299 76
all 4300
imp 4301 76
imp 4302 76
all 4303
imp 4304 76
imp 4305 76
all 4306
imp 4307 76
imp 4308 76
all 4309
imp 4310 76
imp 4256 4311
imp 4312 76
imp 4252 4313
imp 4314 76
* 645 1618
s 4316
= 7 4317
imp 4318 76
all 4319
imp 4320 76
* 1 4317
+ 4322 5
= 1259 4323
imp 4324 76
all 4325
imp 4326 76
imp 4327 76
imp 4321 4328
imp 4329 76
imp 4330 663
imp 4331 76
imp 4332 76
imp 4315 4333
imp 4334 76
imp 4335 76
imp 489 4336
imp 4337 76
imp 4338 76
imp 465 4339
imp 4340 76
imp 4341 76
imp 4246 4342
imp 4343 76
imp 4344 76
all 4345
imp 4346 76
imp 4347 76
all 4348
imp 4349 76
imp 4350 76
all 4351
imp 4352 76
imp 4353 76
all 4354
imp 4355 76
imp 4356 76
all 4357
imp 4358 76
imp 4359 711
imp 4360 76
imp 4361 76
imp 296 4362
imp 4363 76
imp 4364 76
all 4365
imp 4366 76
imp 4367 76
all 4368
imp 4369 76
imp 1223 4370
all 4371
imp 4372 76
imp 1219 4373
imp 4374 76
imp 4375 76
imp 332 4376
imp 4377 76
imp 4378 76
all 4379
imp 4380 76
imp 4381 76
all 4382
imp 4383 76
= 2861 844
imp 4385 76
all 4386
imp 4387 76
imp 4388 496
= 850 396
imp 4390 76
all 4391
imp 4392 76
= 855 516
imp 2906 1479
imp 4395 76
imp 4396 76
imp 4394 4397
imp 4398 76
imp 4399 76
all 4400
imp 4401 76
imp 4402 76
all 4403
imp 4404 76
imp 4405 76
all 4406
imp 4407 76
imp 4408 76
all 4409
imp 4410 76
imp 4393 4411
imp 4412 76
imp 4389 4413
imp 4414 76
* 1501 364
s 4416
= 7 4417
imp 4418 76
all 4419
imp 4420 76
* 1 4417
+ 4422 5
= 515 4423
imp 4424 76
all 4425
imp 4426 76
imp 4427 76
imp 4421 4428
imp 4429 76
imp 4430 663
imp 4431 76
imp 4432 76
imp 4415 4433
imp 4434 76
imp 4435 76
imp 489 4436
imp 4437 76
imp 4438 76
imp 1441 4439
imp 4440 76
imp 4441 76
imp 1247 4442
imp 4443 76
imp 4444 76
all 4445
imp 4446 76
imp 4447 76
all 4448
imp 4449 76
imp 4450 76
all 4451
imp 4452 76
imp 4453 76
all 4454
imp 4455 76
imp 4456 76
all 4457
imp 4458 76
imp 4459 1547
imp 4460 76
imp 4461 76
imp 4384 4462
imp 4463 76
imp 4464 76
all 4465
imp 4466 76
imp 4467 76
all 4468
imp 4469 76
imp 4212 4470
all 4471
imp 1138 3963
imp 4473 76
imp 4474 76
imp 489 4475
imp 4476 76
imp 4477 76
imp 465 4478
imp 4479 76
imp 4480 76
imp 3876 4481
imp 4482 76
imp 4483 76
all 4484
imp 4485 76
imp 4486 76
all 4487
imp 4488 76
imp 4489 76
all 4490
imp 4491 76
imp 4492 76
all 4493
imp 4494 76
imp 4495 76
all 4496
imp 4497 76
imp 4498 711
imp 4499 76
imp 4500 76
imp 296 4501
imp 4502 76
imp 4503 76
all 4504
imp 4505 76
imp 4506 76
all 4507
imp 4508 76
imp 1038 4509
all 4510
imp 4511 76
imp 1034 4512
imp 4513 76
imp 4514 76
imp 332 4515
imp 4516 76
imp 4517 76
all 4518
imp 4519 76
imp 4520 76
all 4521
imp 4522 76
= 147 3499
imp 4524 76
all 4525
imp 4526 76
imp 4527 388
all 4528
all 4529
* 1788 5
s 4531
= 394 4532
imp 4533 76
all 4534
imp 4535 76
* 1 4532
+ 4537 392
= 17 4538
imp 4539 76
all 4540
imp 4541 76
imp 4542 76
imp 4536 4543
imp 4544 76
imp 4545 76
imp 4530 4546
imp 4547 76
imp 4548 76
imp 363 4549
imp 4550 76
imp 4551 76
all 4552
imp 4553 76
imp 4554 76
all 4555
imp 4556 76
* 645 1259
s 4558
= 7 4559
imp 4560 76
all 4561
imp 4562 76
* 1 4559
+ 4564 5
= 1787 4565
imp 4566 76
all 4567
imp 4568 76
imp 4569 76
imp 4563 4570
imp 4571 76
imp 4572 663
imp 4573 76
imp 4574 76
imp 1314 4575
imp 4576 76
imp 4577 76
imp 489 4578
imp 4579 76
imp 4580 76
imp 465 4581
imp 4582 76
imp 4583 76
imp 4557 4584
imp 4585 76
imp 4586 76
all 4587
imp 4588 76
imp 4589 76
all 4590
imp 4591 76
imp 4592 76
all 4593
imp 4594 76
imp 4595 76
all 4596
imp 4597 76
imp 4598 76
all 4599
imp 4600 76
imp 4601 711
imp 4602 76
imp 4603 76
imp 296 4604
imp 4605 76
imp 4606 76
all 4607
imp 4608 76
imp 4609 76
all 4610
imp 4611 76
imp 1223 4612
all 4613
imp 4614 76
imp 1219 4615
imp 4616 76
imp 4617 76
imp 332 4618
imp 4619 76
imp 4620 76
all 4621
imp 4622 76
imp 4623 76
all 4624
imp 4625 76
* 1501 515
s 4627
= 7 4628
imp 4629 76
all 4630
imp 4631 76
* 1 4628
+ 4633 5
= 867 4634
imp 4635 76
all 4636
imp 4637 76
imp 4638 76
imp 4632 4639
imp 4640 76
imp 4641 663
imp 4642 76
imp 4643 76
imp 1500 4644
imp 4645 76
imp 4646 76
imp 489 4647
imp 4648 76
imp 4649 76
imp 1441 4650
imp 4651 76
imp 4652 76
imp 2286 4653
imp 4654 76
imp 4655 76
all 4656
imp 4657 76
imp 4658 76
all 4659
imp 4660 76
imp 4661 76
all 4662
imp 4663 76
imp 4664 76
all 4665
imp 4666 76
imp 4667 76
all 4668
imp 4669 76
imp 4670 1547
imp 4671 76
imp 4672 76
imp 4626 4673
imp 4674 76
imp 4675 76
all 4676
imp 4677 76
imp 4678 76
all 4679
imp 4680 76
imp 4523 4681
all 4682
all 4683
imp 1138 4333
imp 4685 76
imp 4686 76
imp 489 4687
imp 4688 76
imp 4689 76
imp 465 4690
imp 4691 76
imp 4692 76
imp 1072 4693
imp 4694 76
imp 4695 76
all 4696
imp 4697 76
imp 4698 76
all 4699
imp 4700 76
imp 4701 76
all 4702
imp 4703 76
imp 4704 76
all 4705
imp 4706 76
imp 4707 76
all 4708
imp 4709 76
imp 4710 711
imp 4711 76
imp 4712 76
imp 296 4713
imp 4714 76
imp 4715 76
all 4716
imp 4717 76
imp 4718 76
all 4719
imp 4720 76
imp 1038 4721
all 4722
imp 4723 76
imp 1034 4724
imp 4725 76
imp 4726 76
imp 332 4727
imp 4728 76
imp 4729 76
all 4730
imp 4731 76
imp 4732 76
all 4733
imp 4734 76
* 645 1787
s 4736
= 7 4737
imp 4738 76
all 4739
imp 4740 76
* 1 4737
+ 4742 5
= 2449 4743
imp 4744 76
all 4745
imp 4746 76
imp 4747 76
imp 4741 4748
imp 4749 76
imp 4750 663
imp 4751 76
imp 4752 76
imp 1314 4753
imp 4754 76
imp 4755 76
imp 489 4756
imp 4757 76
imp 4758 76
imp 465 4759
imp 4760 76
imp 4761 76
imp 1247 4762
imp 4763 76
imp 4764 76
all 4765
imp 4766 76
imp 4767 76
all 4768
imp 4769 76
imp 4770 76
all 4771
imp 4772 76
imp 4773 76
all 4774
imp 4775 76
imp 4776 76
all 4777
imp 4778 76
imp 4779 711
imp 4780 76
imp 4781 76
imp 296 4782
imp 4783 76
imp 4784 76
all 4785
imp 4786 76
imp 4787 76
all 4788
imp 4789 76
imp 1223 4790
all 4791
imp 4792 76
imp 1219 4793
imp 4794 76
imp 4795 76
imp 332 4796
imp 4797 76
imp 4798 76
all 4799
imp 4800 76
imp 4801 76
all 4802
imp 4803 76
* 1501 867
s 4805
= 7 4806
imp 4807 76
all 4808
imp 4809 76
* 1 4806
+ 4811 5
= 506 4812
imp 4813 76
all 4814
imp 4815 76
imp 4816 76
imp 4810 4817
imp 4818 76
imp 4819 663
imp 4820 76
imp 4821 76
imp 1500 4822
imp 4823 76
imp 4824 76
imp 489 4825
imp 4826 76
imp 4827 76
imp 1441 4828
imp 4829 76
imp 4830 76
imp 1417 4831
imp 4832 76
imp 4833 76
all 4834
imp 4835 76
imp 4836 76
all 4837
imp 4838 76
imp 4839 76
all 4840
imp 4841 76
imp 4842 76
all 4843
imp 4844 76
imp 4845 76
all 4846
imp 4847 76
imp 4848 1547
imp 4849 76
imp 4850 76
imp 4804 4851
imp 4852 76
imp 4853 76
all 4854
imp 4855 76
imp 4856 76
all 4857
imp 4858 76
imp 4735 4859
all 4860
all 4861
all 4862
= 1787 1146
imp 4864 76
all 4865
imp 4866 76
imp 4867 76
imp 1144 4868
imp 4869 76
imp 4870 663
imp 4871 76
imp 4872 76
imp 1138 4873
imp 4874 76
imp 4875 76
imp 489 4876
imp 4877 76
imp 4878 76
imp 465 4879
imp 4880 76
imp 4881 76
imp 1072 4882
imp 4883 76
imp 4884 76
all 4885
imp 4886 76
imp 4887 76
all 4888
imp 4889 76
imp 4890 76
all 4891
imp 4892 76
imp 4893 76
all 4894
imp 4895 76
imp 4896 76
all 4897
imp 4898 76
imp 4899 711
imp 4900 76
imp 4901 76
imp 296 4902
imp 4903 76
imp 4904 76
all 4905
imp 4906 76
imp 4907 76
all 4908
imp 4909 76
imp 1038 4910
all 4911
imp 4912 76
imp 1034 4913
imp 4914 76
imp 4915 76
imp 332 4916
imp 4917 76
imp 4918 76
all 4919
imp 4920 76
imp 4921 76
all 4922
imp 4923 76
= 3499 1322
imp 4925 76
all 4926
imp 4927 76
imp 4928 76
imp 1320 4929
imp 4930 76
imp 4931 663
imp 4932 76
imp 4933 76
imp 1314 4934
imp 4935 76
imp 4936 76
imp 489 4937
imp 4938 76
imp 4939 76
imp 465 4940
imp 4941 76
imp 4942 76
imp 1247 4943
imp 4944 76
imp 4945 76
all 4946
imp 4947 76
imp 4948 76
all 4949
imp 4950 76
imp 4951 76
all 4952
imp 4953 76
imp 4954 76
all 4955
imp 4956 76
imp 4957 76
all 4958
imp 4959 76
imp 4960 711
imp 4961 76
imp 4962 76
imp 296 4963
imp 4964 76
imp 4965 76
all 4966
imp 4967 76
imp 4968 76
all 4969
imp 4970 76
imp 1223 4971
all 4972
imp 4973 76
imp 1219 4974
imp 4975 76
imp 4976 76
imp 332 4977
imp 4978 76
imp 4979 76
all 4980
imp 4981 76
imp 4982 76
all 4983
imp 4984 76
= 858 1509
imp 4986 76
all 4987
imp 4988 76
imp 4989 76
imp 1507 4990
imp 4991 76
imp 4992 663
imp 4993 76
imp 4994 76
imp 1500 4995
imp 4996 76
imp 4997 76
imp 489 4998
imp 4999 76
imp 5000 76
imp 1441 5001
imp 5002 76
imp 5003 76
imp 1417 5004
imp 5005 76
imp 5006 76
all 5007
imp 5008 76
imp 5009 76
all 5010
imp 5011 76
imp 5012 76
all 5013
imp 5014 76
imp 5015 76
all 5016
imp 5017 76
imp 5018 76
all 5019
imp 5020 76
imp 5021 1547
imp 5022 76
imp 5023 76
imp 4985 5024
imp 5025 76
imp 5026 76
all 5027
imp 5028 76
imp 5029 76
all 5030
imp 5031 76
imp 4924 5032
all 5033
all 5034
all 5035
all 5036
spec 1564 491 3297
spec 5037 392 5038
spec 4863 433 5039
spec 4684 201 5040
spec 4472 17 5041
spec 4198 5 5042
mp 2616 5043 3297
* 17 114
* 200 5
= 5045 5046
* 99 200
* 433 17
= 5048 5049
* 1501 5
s 5051
= 199 5052
imp 5053 76
all 5054
imp 5055 76
* 1 5052
+ 5057 114
= 17 5058
imp 5059 76
all 5060
imp 5061 76
imp 5062 76
imp 5056 5063
imp 5064 76
= 7 436
imp 5066 76
all 5067
imp 5068 76
* 201 867
s 5070
= 147 5071
imp 5072 76
all 5073
imp 5074 76
* 1 5071
+ 5076 17
= 506 5077
imp 5078 76
all 5079
imp 5080 76
imp 5081 76
imp 5075 5082
imp 5083 76
= 435 4221
imp 5085 76
all 5086
imp 5087 76
+ 4226 433
= 17 5089
imp 5090 76
all 5091
imp 5092 76
imp 5093 76
imp 5088 5094
imp 5095 76
imp 5096 76
imp 4219 5097
imp 5098 76
imp 5099 76
imp 363 5100
imp 5101 76
imp 5102 76
all 5103
imp 5104 76
imp 5105 76
all 5106
imp 5107 76
+ 2879 1
= 5109 844
imp 5110 76
all 5111
imp 5112 76
imp 5113 161
= 850 859
imp 5115 76
all 5116
imp 5117 76
= 855 1788
v n29
s 5120
= 147 5121
imp 5122 76
all 5123
imp 5124 76
imp 5125 388
all 5126
all 5127
s 3889
* 5129 5
s 5130
= 514 5131
imp 5132 76
all 5133
imp 5134 76
* 1 5131
+ 5136 200
= 17 5137
imp 5138 76
all 5139
imp 5140 76
imp 5141 76
imp 5135 5142
imp 5143 76
imp 5144 76
imp 5128 5145
imp 5146 76
imp 5147 76
imp 363 5148
imp 5149 76
imp 5150 76
all 5151
imp 5152 76
imp 5153 76
all 5154
imp 5155 76
imp 5156 929
imp 5157 76
imp 5158 76
imp 5119 5159
imp 5160 76
imp 5161 76
all 5162
imp 5163 76
imp 5164 76
all 5165
imp 5166 76
imp 5167 76
all 5168
imp 5169 76
imp 5170 76
all 5171
imp 5172 76
imp 5118 5173
imp 5174 76
imp 5114 5175
imp 5176 76
imp 5177 952
imp 5178 76
imp 5179 76
imp 841 5180
imp 5181 76
imp 5182 76
imp 819 5183
imp 5184 76
imp 5185 76
imp 5108 5186
imp 5187 76
imp 5188 76
all 5189
imp 5190 76
imp 5191 76
all 5192
imp 5193 76
imp 5194 76
all 5195
imp 5196 76
imp 5197 76
all 5198
imp 5199 76
imp 5200 977
imp 5201 76
imp 5202 76
imp 5084 5203
imp 5204 76
imp 5205 76
all 5206
imp 5207 76
imp 5208 76
all 5209
imp 5210 76
imp 5211 711
imp 5212 76
imp 5213 76
imp 296 5214
imp 5215 76
imp 5216 76
all 5217
imp 5218 76
imp 5219 76
all 5220
imp 5221 76
imp 5069 5222
all 5223
imp 5224 76
imp 5065 5225
imp 5226 76
imp 5227 76
imp 332 5228
imp 5229 76
imp 5230 76
all 5231
imp 5232 76
imp 5233 76
all 5234
imp 5235 76
* 1501 552
s 5237
= 147 5238
imp 5239 76
all 5240
imp 5241 76
* 1 5238
+ 5243 17
= 395 5244
imp 5245 76
all 5246
imp 5247 76
imp 5248 76
imp 5242 5249
imp 5250 76
= 147 1616
imp 5252 76
all 5253
imp 5254 76
imp 5255 388
all 5256
all 5257
* 2860 5
s 5259
= 514 5260
imp 5261 76
all 5262
imp 5263 76
* 1 5260
+ 5265 200
= 17 5266
imp 5267 76
all 5268
imp 5269 76
imp 5270 76
imp 5264 5271
imp 5272 76
imp 5273 76
imp 5258 5274
imp 5275 76
imp 5276 76
imp 363 5277
imp 5278 76
imp 5279 76
all 5280
imp 5281 76
imp 5282 76
all 5283
imp 5284 76
= 1776 782
imp 5286 76
all 5287
imp 5288 76
imp 5289 161
+ 782 1
= 5291 856
imp 5292 76
all 5293
imp 5294 76
+ 544 99
= 5296 868
= 199 1092
imp 5298 76
all 5299
imp 5300 76
+ 1097 114
= 17 5302
imp 5303 76
all 5304
imp 5305 76
imp 5306 76
imp 5301 5307
imp 5308 76
imp 5309 76
imp 1090 5310
imp 5311 76
imp 5312 76
imp 363 5313
imp 5314 76
imp 5315 76
all 5316
imp 5317 76
imp 5318 76
all 5319
imp 5320 76
imp 5321 926
imp 5322 76
imp 5323 76
imp 1823 5324
imp 5325 76
imp 5326 76
imp 5297 5327
imp 5328 76
imp 5329 76
all 5330
imp 5331 76
imp 5332 76
all 5333
imp 5334 76
imp 5335 76
all 5336
imp 5337 76
imp 5338 76
all 5339
imp 5340 76
imp 5295 5341
imp 5342 76
imp 5290 5343
imp 5344 76
imp 5345 952
imp 5346 76
imp 5347 76
imp 841 5348
imp 5349 76
imp 5350 76
imp 5285 5351
imp 5352 76
imp 5353 76
imp 1774 5354
imp 5355 76
imp 5356 76
all 5357
imp 5358 76
imp 5359 76
all 5360
imp 5361 76
imp 5362 76
all 5363
imp 5364 76
imp 5365 76
all 5366
imp 5367 76
imp 5368 977
imp 5369 76
imp 5370 76
imp 5251 5371
imp 5372 76
imp 5373 76
all 5374
imp 5375 76
imp 5376 76
all 5377
imp 5378 76
= 114 8
imp 5380 76
imp 5379 5381
imp 5382 76
imp 5383 76
imp 5236 5384
imp 5385 76
imp 5386 76
all 5387
imp 5388 76
imp 5389 76
all 5390
s 393
* 5392 5
s 5393
= 514 5394
imp 5395 76
all 5396
imp 5397 76
* 1 5394
+ 5399 200
= 17 5400
imp 5401 76
all 5402
imp 5403 76
imp 5404 76
imp 5398 5405
imp 5406 76
= 7 645
imp 5408 76
all 5409
imp 5410 76
* 201 364
s 5412
= 147 5413
imp 5414 76
all 5415
imp 5416 76
* 1 5413
+ 5418 17
= 515 5419
imp 5420 76
all 5421
imp 5422 76
imp 5423 76
imp 5417 5424
imp 5425 76
= 435 1268
imp 5427 76
all 5428
imp 5429 76
+ 1273 433
= 17 5431
imp 5432 76
all 5433
imp 5434 76
imp 5435 76
imp 5430 5436
imp 5437 76
imp 5438 76
imp 1266 5439
imp 5440 76
imp 5441 76
imp 363 5442
imp 5443 76
imp 5444 76
all 5445
imp 5446 76
imp 5447 76
all 5448
imp 5449 76
= 3877 844
imp 5451 76
all 5452
imp 5453 76
imp 5454 161
= 850 868
imp 5456 76
all 5457
imp 5458 76
= 855 1619
imp 3924 929
imp 5461 76
imp 5462 76
imp 5460 5463
imp 5464 76
imp 5465 76
all 5466
imp 5467 76
imp 5468 76
all 5469
imp 5470 76
imp 5471 76
all 5472
imp 5473 76
imp 5474 76
all 5475
imp 5476 76
imp 5459 5477
imp 5478 76
imp 5455 5479
imp 5480 76
imp 5481 952
imp 5482 76
imp 5483 76
imp 841 5484
imp 5485 76
imp 5486 76
imp 819 5487
imp 5488 76
imp 5489 76
imp 5450 5490
imp 5491 76
imp 5492 76
all 5493
imp 5494 76
imp 5495 76
all 5496
imp 5497 76
imp 5498 76
all 5499
imp 5500 76
imp 5501 76
all 5502
imp 5503 76
imp 5504 977
imp 5505 76
imp 5506 76
imp 5426 5507
imp 5508 76
imp 5509 76
all 5510
imp 5511 76
imp 5512 76
all 5513
imp 5514 76
imp 5515 711
imp 5516 76
imp 5517 76
imp 296 5518
imp 5519 76
imp 5520 76
all 5521
imp 5522 76
imp 5523 76
all 5524
imp 5525 76
imp 5411 5526
all 5527
imp 5528 76
imp 5407 5529
imp 5530 76
imp 5531 76
imp 332 5532
imp 5533 76
imp 5534 76
all 5535
imp 5536 76
imp 5537 76
all 5538
imp 5539 76
s 645
* 5541 5
s 5542
= 333 5543
imp 5544 76
all 5545
imp 5546 76
* 1 5543
+ 5548 99
= 17 5549
imp 5550 76
all 5551
imp 5552 76
imp 5553 76
imp 5547 5554
imp 5555 76
= 7 1501
imp 5557 76
all 5558
imp 5559 76
* 201 515
s 5561
= 147 5562
imp 5563 76
all 5564
imp 5565 76
* 1 5562
+ 5567 17
= 867 5568
imp 5569 76
all 5570
imp 5571 76
imp 5572 76
imp 5566 5573
imp 5574 76
= 435 3851
imp 5576 76
all 5577
imp 5578 76
+ 3856 433
= 17 5580
imp 5581 76
all 5582
imp 5583 76
imp 5584 76
imp 5579 5585
imp 5586 76
imp 5587 76
imp 3849 5588
imp 5589 76
imp 5590 76
imp 363 5591
imp 5592 76
imp 5593 76
all 5594
imp 5595 76
imp 5596 76
all 5597
imp 5598 76
= 4247 844
imp 5600 76
all 5601
imp 5602 76
imp 5603 161
= 850 1627
imp 5605 76
all 5606
imp 5607 76
= 855 2458
imp 4294 929
imp 5610 76
imp 5611 76
imp 5609 5612
imp 5613 76
imp 5614 76
all 5615
imp 5616 76
imp 5617 76
all 5618
imp 5619 76
imp 5620 76
all 5621
imp 5622 76
imp 5623 76
all 5624
imp 5625 76
imp 5608 5626
imp 5627 76
imp 5604 5628
imp 5629 76
imp 5630 952
imp 5631 76
imp 5632 76
imp 841 5633
imp 5634 76
imp 5635 76
imp 819 5636
imp 5637 76
imp 5638 76
imp 5599 5639
imp 5640 76
imp 5641 76
all 5642
imp 5643 76
imp 5644 76
all 5645
imp 5646 76
imp 5647 76
all 5648
imp 5649 76
imp 5650 76
all 5651
imp 5652 76
imp 5653 977
imp 5654 76
imp 5655 76
imp 5575 5656
imp 5657 76
imp 5658 76
all 5659
imp 5660 76
imp 5661 76
all 5662
imp 5663 76
imp 5664 711
imp 5665 76
imp 5666 76
imp 296 5667
imp 5668 76
imp 5669 76
all 5670
imp 5671 76
imp 5672 76
all 5673
imp 5674 76
imp 5560 5675
all 5676
imp 5677 76
imp 5556 5678
imp 5679 76
imp 5680 76
imp 332 5681
imp 5682 76
imp 5683 76
all 5684
imp 5685 76
imp 5686 76
all 5687
imp 5688 76
* 437 5
s 5690
= 199 5691
imp 5692 76
all 5693
imp 5694 76
* 1 5691
+ 5696 114
= 17 5697
imp 5698 76
all 5699
imp 5700 76
imp 5701 76
imp 5695 5702
imp 5703 76
= 7 503
imp 5705 76
all 5706
imp 5707 76
* 201 506
s 5709
= 147 5710
imp 5711 76
all 5712
imp 5713 76
* 1 5710
+ 5715 17
= 858 5716
imp 5717 76
all 5718
imp 5719 76
imp 5720 76
imp 5714 5721
imp 5722 76
= 435 4532
imp 5724 76
all 5725
imp 5726 76
+ 4537 433
= 17 5728
imp 5729 76
all 5730
imp 5731 76
imp 5732 76
imp 5727 5733
imp 5734 76
imp 5735 76
imp 4530 5736
imp 5737 76
imp 5738 76
imp 363 5739
imp 5740 76
imp 5741 76
all 5742
imp 5743 76
imp 5744 76
all 5745
imp 5746 76
+ 1796 1
= 5748 844
imp 5749 76
all 5750
imp 5751 76
imp 5752 161
= 850 1619
imp 5754 76
all 5755
imp 5756 76
= 855 2450
v n30
s 5759
= 147 5760
imp 5761 76
all 5762
imp 5763 76
imp 5764 388
all 5765
all 5766
s 4259
* 5768 5
s 5769
= 514 5770
imp 5771 76
all 5772
imp 5773 76
* 1 5770
+ 5775 200
= 17 5776
imp 5777 76
all 5778
imp 5779 76
imp 5780 76
imp 5774 5781
imp 5782 76
imp 5783 76
imp 5767 5784
imp 5785 76
imp 5786 76
imp 363 5787
imp 5788 76
imp 5789 76
all 5790
imp 5791 76
imp 5792 76
all 5793
imp 5794 76
imp 5795 929
imp 5796 76
imp 5797 76
imp 5758 5798
imp 5799 76
imp 5800 76
all 5801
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
imp 5757 5812
imp 5813 76
imp 5753 5814
imp 5815 76
imp 5816 952
imp 5817 76
imp 5818 76
imp 841 5819
imp 5820 76
imp 5821 76
imp 819 5822
imp 5823 76
imp 5824 76
imp 5747 5825
imp 5826 76
imp 5827 76
all 5828
imp 5829 76
imp 5830 76
all 5831
imp 5832 76
imp 5833 76
all 5834
imp 5835 76
imp 5836 76
all 5837
imp 5838 76
imp 5839 977
imp 5840 76
imp 5841 76
imp 5723 5842
imp 5843 76
imp 5844 76
all 5845
imp 5846 76
imp 5847 76
all 5848
imp 5849 76
imp 5850 711
imp 5851 76
imp 5852 76
imp 296 5853
imp 5854 76
imp 5855 76
all 5856
imp 5857 76
imp 5858 76
all 5859
imp 5860 76
imp 5708 5861
all 5862
imp 5863 76
imp 5704 5864
imp 5865 76
imp 5866 76
imp 332 5867
imp 5868 76
imp 5869 76
all 5870
imp 5871 76
imp 5872 76
all 5873
imp 5874 76
= 147 3667
imp 5876 76
all 5877
imp 5878 76
+ 3672 17
= 544 5880
imp 5881 76
all 5882
imp 5883 76
imp 5884 76
imp 5879 5885
imp 5886 76
= 147 516
imp 5888 76
all 5889
imp 5890 76
imp 5891 388
all 5892
all 5893
* 1775 5
s 5895
= 514 5896
imp 5897 76
all 5898
imp 5899 76
* 1 5896
+ 5901 200
= 17 5902
imp 5903 76
all 5904
imp 5905 76
imp 5906 76
imp 5900 5907
imp 5908 76
imp 5909 76
imp 5894 5910
imp 5911 76
imp 5912 76
imp 363 5913
imp 5914 76
imp 5915 76
all 5916
imp 5917 76
imp 5918 76
all 5919
imp 5920 76
= 2438 552
imp 5922 76
all 5923
imp 5924 76
imp 5925 161
+ 552 1
= 5927 1616
imp 5928 76
all 5929
imp 5930 76
+ 364 99
= 5932 1627
= 199 3063
imp 5934 76
all 5935
imp 5936 76
+ 3068 114
= 17 5938
imp 5939 76
all 5940
imp 5941 76
imp 5942 76
imp 5937 5943
imp 5944 76
imp 5945 76
imp 3061 5946
imp 5947 76
imp 5948 76
imp 363 5949
imp 5950 76
imp 5951 76
all 5952
imp 5953 76
imp 5954 76
all 5955
imp 5956 76
imp 5957 926
imp 5958 76
imp 5959 76
imp 2486 5960
imp 5961 76
imp 5962 76
imp 5933 5963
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
imp 5931 5977
imp 5978 76
imp 5926 5979
imp 5980 76
imp 5981 952
imp 5982 76
imp 5983 76
imp 841 5984
imp 5985 76
imp 5986 76
imp 5921 5987
imp 5988 76
imp 5989 76
imp 2437 5990
imp 5991 76
imp 5992 76
all 5993
imp 5994 76
imp 5995 76
all 5996
imp 5997 76
imp 5998 76
all 5999
imp 6000 76
imp 6001 76
all 6002
imp 6003 76
imp 6004 977
imp 6005 76
imp 6006 76
imp 5887 6007
imp 6008 76
imp 6009 76
all 6010
imp 6011 76
imp 6012 76
all 6013
imp 6014 76
imp 6015 1547
imp 6016 76
imp 6017 76
imp 5875 6018
imp 6019 76
imp 6020 76
all 6021
imp 6022 76
imp 6023 76
all 6024
imp 6025 76
imp 5689 6026
imp 1038 5222
all 6028
imp 6029 76
imp 1034 6030
imp 6031 76
imp 6032 76
imp 332 6033
imp 6034 76
imp 6035 76
all 6036
imp 6037 76
imp 6038 76
all 6039
imp 6040 76
* 201 858
s 6042
= 147 6043
imp 6044 76
all 6045
imp 6046 76
* 1 6043
+ 6048 17
= 1618 6049
imp 6050 76
all 6051
imp 6052 76
imp 6053 76
imp 6047 6054
imp 6055 76
= 147 3888
imp 6057 76
all 6058
imp 6059 76
imp 6060 388
all 6061
all 6062
* 2450 5
s 6064
= 435 6065
imp 6066 76
all 6067
imp 6068 76
* 1 6065
+ 6070 433
= 17 6071
imp 6072 76
all 6073
imp 6074 76
imp 6075 76
imp 6069 6076
imp 6077 76
imp 6078 76
imp 6063 6079
imp 6080 76
imp 6081 76
imp 363 6082
imp 6083 76
imp 6084 76
all 6085
imp 6086 76
imp 6087 76
all 6088
imp 6089 76
+ 2459 1
= 6091 844
imp 6092 76
all 6093
imp 6094 76
imp 6095 161
= 850 2458
imp 6097 76
all 6098
imp 6099 76
= 855 3500
v n31
s 6102
= 147 6103
imp 6104 76
all 6105
imp 6106 76
imp 6107 388
all 6108
all 6109
s 5121
* 6111 5
s 6112
= 514 6113
imp 6114 76
all 6115
imp 6116 76
* 1 6113
+ 6118 200
= 17 6119
imp 6120 76
all 6121
imp 6122 76
imp 6123 76
imp 6117 6124
imp 6125 76
imp 6126 76
imp 6110 6127
imp 6128 76
imp 6129 76
imp 363 6130
imp 6131 76
imp 6132 76
all 6133
imp 6134 76
imp 6135 76
all 6136
imp 6137 76
imp 6138 929
imp 6139 76
imp 6140 76
imp 6101 6141
imp 6142 76
imp 6143 76
all 6144
imp 6145 76
imp 6146 76
all 6147
imp 6148 76
imp 6149 76
all 6150
imp 6151 76
imp 6152 76
all 6153
imp 6154 76
imp 6100 6155
imp 6156 76
imp 6096 6157
imp 6158 76
imp 6159 952
imp 6160 76
imp 6161 76
imp 841 6162
imp 6163 76
imp 6164 76
imp 819 6165
imp 6166 76
imp 6167 76
imp 6090 6168
imp 6169 76
imp 6170 76
all 6171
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
imp 6182 977
imp 6183 76
imp 6184 76
imp 6056 6185
imp 6186 76
imp 6187 76
all 6188
imp 6189 76
imp 6190 76
all 6191
imp 6192 76
imp 6193 711
imp 6194 76
imp 6195 76
imp 296 6196
imp 6197 76
imp 6198 76
all 6199
imp 6200 76
imp 6201 76
all 6202
imp 6203 76
imp 1223 6204
all 6205
imp 6206 76
imp 1219 6207
imp 6208 76
imp 6209 76
imp 332 6210
imp 6211 76
imp 6212 76
all 6213
imp 6214 76
imp 6215 76
all 6216
imp 6217 76
* 434 544
s 6219
= 147 6220
imp 6221 76
all 6222
imp 6223 76
* 1 6220
+ 6225 17
= 364 6226
imp 6227 76
all 6228
imp 6229 76
imp 6230 76
imp 6224 6231
imp 6232 76
= 435 3063
imp 6234 76
all 6235
imp 6236 76
+ 3068 433
= 17 6238
imp 6239 76
all 6240
imp 6241 76
imp 6242 76
imp 6237 6243
imp 6244 76
imp 6245 76
imp 3061 6246
imp 6247 76
imp 6248 76
imp 363 6249
imp 6250 76
imp 6251 76
all 6252
imp 6253 76
imp 6254 76
all 6255
imp 6256 76
= 3488 436
imp 6258 76
all 6259
imp 6260 76
imp 6261 161
= 1984 516
imp 6263 76
all 6264
imp 6265 76
= 1989 859
imp 3535 2052
imp 6268 76
imp 6269 76
imp 6267 6270
imp 6271 76
imp 6272 76
all 6273
imp 6274 76
imp 6275 76
all 6276
imp 6277 76
imp 6278 76
all 6279
imp 6280 76
imp 6281 76
all 6282
imp 6283 76
imp 6266 6284
imp 6285 76
imp 6262 6286
imp 6287 76
imp 6288 952
imp 6289 76
imp 6290 76
imp 841 6291
imp 6292 76
imp 6293 76
imp 1977 6294
imp 6295 76
imp 6296 76
imp 6257 6297
imp 6298 76
imp 6299 76
all 6300
imp 6301 76
imp 6302 76
all 6303
imp 6304 76
imp 6305 76
all 6306
imp 6307 76
imp 6308 76
all 6309
imp 6310 76
imp 6311 977
imp 6312 76
imp 6313 76
imp 6233 6314
imp 6315 76
imp 6316 76
all 6317
imp 6318 76
imp 6319 76
all 6320
imp 6321 76
imp 6322 1547
imp 6323 76
imp 6324 76
imp 6218 6325
imp 6326 76
imp 6327 76
all 6328
imp 6329 76
imp 6330 76
all 6331
imp 6332 76
imp 6041 6333
all 6334
imp 5723 1702
imp 6336 76
imp 6337 76
all 6338
imp 6339 76
imp 6340 76
all 6341
imp 6342 76
imp 6343 711
imp 6344 76
imp 6345 76
imp 296 6346
imp 6347 76
imp 6348 76
all 6349
imp 6350 76
imp 6351 76
all 6352
imp 6353 76
imp 1038 6354
all 6355
imp 6356 76
imp 1034 6357
imp 6358 76
imp 6359 76
imp 332 6360
imp 6361 76
imp 6362 76
all 6363
imp 6364 76
imp 6365 76
all 6366
imp 6367 76
* 201 1618
s 6369
= 147 6370
imp 6371 76
all 6372
imp 6373 76
* 1 6370
+ 6375 17
= 1259 6376
imp 6377 76
all 6378
imp 6379 76
imp 6380 76
imp 6374 6381
imp 6382 76
imp 6383 1870
imp 6384 76
imp 6385 76
all 6386
imp 6387 76
imp 6388 76
all 6389
imp 6390 76
imp 6391 711
imp 6392 76
imp 6393 76
imp 296 6394
imp 6395 76
imp 6396 76
all 6397
imp 6398 76
imp 6399 76
all 6400
imp 6401 76
imp 1223 6402
all 6403
imp 6404 76
imp 1219 6405
imp 6406 76
imp 6407 76
imp 332 6408
imp 6409 76
imp 6410 76
all 6411
imp 6412 76
imp 6413 76
all 6414
imp 6415 76
* 434 364
s 6417
= 147 6418
imp 6419 76
all 6420
imp 6421 76
* 1 6418
+ 6423 17
= 515 6424
imp 6425 76
all 6426
imp 6427 76
imp 6428 76
imp 6422 6429
imp 6430 76
imp 6431 2099
imp 6432 76
imp 6433 76
all 6434
imp 6435 76
imp 6436 76
all 6437
imp 6438 76
imp 6439 1547
imp 6440 76
imp 6441 76
imp 6416 6442
imp 6443 76
imp 6444 76
all 6445
imp 6446 76
imp 6447 76
all 6448
imp 6449 76
imp 6368 6450
all 6451
all 6452
= 1618 1573
imp 6454 76
all 6455
imp 6456 76
imp 6457 76
imp 1571 6458
imp 6459 76
imp 6460 1702
imp 6461 76
imp 6462 76
all 6463
imp 6464 76
imp 6465 76
all 6466
imp 6467 76
imp 6468 711
imp 6469 76
imp 6470 76
imp 296 6471
imp 6472 76
imp 6473 76
all 6474
imp 6475 76
imp 6476 76
all 6477
imp 6478 76
imp 1038 6479
all 6480
imp 6481 76
imp 1034 6482
imp 6483 76
imp 6484 76
imp 332 6485
imp 6486 76
imp 6487 76
all 6488
imp 6489 76
imp 6490 76
all 6491
imp 6492 76
= 1787 1743
imp 6494 76
all 6495
imp 6496 76
imp 6497 76
imp 1741 6498
imp 6499 76
imp 6500 1870
imp 6501 76
imp 6502 76
all 6503
imp 6504 76
imp 6505 76
all 6506
imp 6507 76
imp 6508 711
imp 6509 76
imp 6510 76
imp 296 6511
imp 6512 76
imp 6513 76
all 6514
imp 6515 76
imp 6516 76
all 6517
imp 6518 76
imp 1223 6519
all 6520
imp 6521 76
imp 1219 6522
imp 6523 76
imp 6524 76
imp 332 6525
imp 6526 76
imp 6527 76
all 6528
imp 6529 76
imp 6530 76
all 6531
imp 6532 76
= 867 1911
imp 6534 76
all 6535
imp 6536 76
imp 6537 76
imp 1909 6538
imp 6539 76
imp 6540 2099
imp 6541 76
imp 6542 76
all 6543
imp 6544 76
imp 6545 76
all 6546
imp 6547 76
imp 6548 1547
imp 6549 76
imp 6550 76
imp 6533 6551
imp 6552 76
imp 6553 76
all 6554
imp 6555 76
imp 6556 76
all 6557
imp 6558 76
imp 6493 6559
all 6560
all 6561
all 6562
spec 2123 436 3297
spec 6563 844 6564
spec 6453 392 6565
spec 6335 114 6566
spec 6027 17 6567
mp 5540 6568 3297
* 114 433
* 392 99
= 6570 6571
* 200 392
* 491 114
= 6573 6574
* 99 392
* 491 5
= 6576 6577
* 17 392
* 491 1
= 6579 6580
* 1 491
* 844 200
= 6582 6583
+ 99 17
= 1 433
refl 200
law 6587
subst 6586 200 6585 3297 6588
+ 114 99
* 6590 491
* 844 1
= 6591 6592
= 1 200
refl 114
law 6595
subst 6594 114 8 3297 6596
= 6591 1
+ 6576 6579
* 491 8
* 114 491
* 99 491
+ 6601 6602
= 6603 1
+ 6577 6580
* 844 17
* 844 5
+ 6606 6607
= 6608 1
* 5 491
+ 6582 6610
* 844 18
= 1 6612
= 6612 1
* 491 13
+ 5 17
* 844 6616
= 6617 1
+ 6580 6577
+ 6607 6606
= 6620 1
+ 6582 6577
* 5 844
+ 6623 6606
+ 6623 1
= 6624 6625
* 1 844
= 6592 6627
spec 59 491 3297
spec 6628 5 6629
refl 6622
law 6631
subst 6626 6577 6610 6630 6632
+ 1 6606
= 6620 6634
spec 6628 1 6629
refl 6619
law 6637
subst 6635 6580 6582 6636 6638
subst 6621 6622 6611 6633 6639
* 844 8
+ 6607 6592
= 6641 6642
* 436 8
* 436 5
* 436 1
+ 6645 6646
= 6644 6647
all 6648
spec 67 491 3297
spec 6649 1 6650
spec 6643 5 6651
subst 6618 6619 6611 6640 6652
= 6612 6592
= 25 42
spec 15 5 3297
spec 6655 1 6656
refl 6600
law 6658
subst 6654 8 13 6657 6659
subst 6614 6615 6611 6653 6660
subst 6613 6600 6611 6661 6659
+ 6610 6582
* 17 844
+ 6664 1
+ 1 6664
= 6665 6666
spec 15 6610 3297
spec 6667 6582 6668
+ 6610 6580
+ 6664 6607
= 6671 6665
refl 6670
law 6673
subst 6672 6580 6582 6636 6674
+ 1 6607
= 6608 6676
refl 6605
law 6678
subst 6677 6577 6610 6630 6679
subst 6609 6670 6663 6675 6680
subst 6609 6663 6611 6669 6681
subst 6609 6611 6600 6662 6682
+ 1 6602
= 6684 6608
= 1 6601
refl 6576
law 6687
subst 6686 6576 6577 3297 6688
+ 6606 1
= 6690 6608
= 1 6602
refl 6579
law 6693
subst 6692 6579 6580 3297 6694
subst 6691 6580 6579 6695 6679
subst 6685 6577 6576 6689 6696
subst 6604 6605 6600 6683 6697
+ 6579 6576
= 1 6603
+ 6601 1
+ 1 6601
= 6701 6702
spec 15 6576 3297
spec 6703 6579 6704
refl 6599
law 6706
subst 6700 6599 6699 6705 6707
+ 17 99
* 6709 392
+ 99 114
* 6711 1
+ 3028 2568
= 6712 6713
+ 114 5
* 6715 1
+ 2568 52
= 6716 6717
all 6718
spec 73 17 3297
spec 6719 99 6720
spec 6714 392 6721
= 6591 6582
+ 1 114
= 115 6724
spec 15 99 3297
spec 6725 17 6726
* 6585 392
refl 6728
law 6729
subst 6723 6585 6709 6727 6730
subst 6598 6710 6699 6722 6731
subst 6598 6699 6599 6708 6732
subst 6598 6599 6600 6698 6733
subst 6593 8 114 6597 6734
subst 6584 6585 200 6589 6735
intro 6736
= 147 856
imp 6738 76
all 6739
imp 6740 76
imp 6741 388
all 6742
all 6743
* 1605 5
s 6745
= 435 6746
imp 6747 76
all 6748
imp 6749 76
* 1 6746
+ 6751 433
= 17 6752
imp 6753 76
all 6754
imp 6755 76
imp 6756 76
imp 6750 6757
imp 6758 76
imp 6759 76
imp 6744 6760
imp 6761 76
imp 6762 76
imp 363 6763
imp 6764 76
imp 6765 76
all 6766
imp 6767 76
imp 6768 76
all 6769
imp 6770 76
= 2861 424
imp 6772 76
all 6773
imp 6774 76
imp 6775 496
+ 424 1
= 6777 396
imp 6778 76
all 6779
imp 6780 76
+ 395 99
= 6782 516
= 199 518
imp 6784 76
all 6785
imp 6786 76
+ 523 114
= 17 6788
imp 6789 76
all 6790
imp 6791 76
imp 6792 76
imp 6787 6793
imp 6794 76
imp 6795 76
imp 513 6796
imp 6797 76
imp 6798 76
imp 363 6799
imp 6800 76
imp 6801 76
all 6802
imp 6803 76
imp 6804 76
all 6805
imp 6806 76
imp 6807 620
imp 6808 76
imp 6809 76
imp 2906 6810
imp 6811 76
imp 6812 76
imp 6783 6813
imp 6814 76
imp 6815 76
all 6816
imp 6817 76
imp 6818 76
all 6819
imp 6820 76
imp 6821 76
all 6822
imp 6823 76
imp 6824 76
all 6825
imp 6826 76
imp 6781 6827
imp 6828 76
imp 6776 6829
imp 6830 76
* 425 364
s 6832
= 7 6833
imp 6834 76
all 6835
imp 6836 76
* 1 6833
+ 6838 5
= 515 6839
imp 6840 76
all 6841
imp 6842 76
imp 6843 76
imp 6837 6844
imp 6845 76
= 392 661
imp 6847 76
imp 6846 6848
imp 6849 76
imp 6850 76
imp 6831 6851
imp 6852 76
imp 6853 76
imp 489 6854
imp 6855 76
imp 6856 76
imp 6771 6857
imp 6858 76
imp 6859 76
imp 1247 6860
imp 6861 76
imp 6862 76
all 6863
imp 6864 76
imp 6865 76
all 6866
imp 6867 76
imp 6868 76
all 6869
imp 6870 76
imp 6871 76
all 6872
imp 6873 76
imp 6874 76
all 6875
imp 6876 76
= 394 393
imp 6878 76
all 6879
imp 6880 76
+ 645 1
= 6882 645
imp 6883 76
all 6884
imp 6885 76
= 435 5260
imp 6887 76
all 6888
imp 6889 76
+ 5265 433
= 17 6891
imp 6892 76
all 6893
imp 6894 76
imp 6895 76
imp 6890 6896
imp 6897 76
imp 6898 76
imp 5258 6899
imp 6900 76
imp 6901 76
imp 363 6902
imp 6903 76
imp 6904 76
all 6905
imp 6906 76
imp 6907 76
all 6908
imp 6909 76
imp 5289 496
imp 5321 620
imp 6912 76
imp 6913 76
imp 1823 6914
imp 6915 76
imp 6916 76
imp 5297 6917
imp 6918 76
imp 6919 76
all 6920
imp 6921 76
imp 6922 76
all 6923
imp 6924 76
imp 6925 76
all 6926
imp 6927 76
imp 6928 76
all 6929
imp 6930 76
imp 5295 6931
imp 6932 76
imp 6911 6933
imp 6934 76
* 783 515
s 6936
= 7 6937
imp 6938 76
all 6939
imp 6940 76
* 1 6937
+ 6942 5
= 867 6943
imp 6944 76
all 6945
imp 6946 76
imp 6947 76
imp 6941 6948
imp 6949 76
= 491 661
imp 6951 76
imp 6950 6952
imp 6953 76
imp 6954 76
imp 6935 6955
imp 6956 76
imp 6957 76
imp 489 6958
imp 6959 76
imp 6960 76
imp 6910 6961
imp 6962 76
imp 6963 76
imp 2286 6964
imp 6965 76
imp 6966 76
all 6967
imp 6968 76
imp 6969 76
all 6970
imp 6971 76
imp 6972 76
all 6973
imp 6974 76
imp 6975 76
all 6976
imp 6977 76
imp 6978 76
all 6979
imp 6980 76
= 6602 6592
imp 6015 6982
imp 6981 6983
imp 6886 6984
+ 1501 1
= 6986 1501
imp 6987 76
all 6988
imp 6989 76
= 435 5896
imp 6991 76
all 6992
imp 6993 76
+ 5901 433
= 17 6995
imp 6996 76
all 6997
imp 6998 76
imp 6999 76
imp 6994 7000
imp 7001 76
imp 7002 76
imp 5894 7003
imp 7004 76
imp 7005 76
imp 363 7006
imp 7007 76
imp 7008 76
all 7009
imp 7010 76
imp 7011 76
all 7012
imp 7013 76
imp 5925 496
imp 5957 620
imp 7016 76
imp 7017 76
imp 2486 7018
imp 7019 76
imp 7020 76
imp 5933 7021
imp 7022 76
imp 7023 76
all 7024
imp 7025 76
imp 7026 76
all 7027
imp 7028 76
imp 7029 76
all 7030
imp 7031 76
imp 7032 76
all 7033
imp 7034 76
imp 5931 7035
imp 7036 76
imp 7015 7037
imp 7038 76
* 553 867
s 7040
= 7 7041
imp 7042 76
all 7043
imp 7044 76
* 1 7041
+ 7046 5
= 506 7047
imp 7048 76
all 7049
imp 7050 76
imp 7051 76
imp 7045 7052
imp 7053 76
imp 7054 2197
imp 7055 76
imp 7056 76
imp 7039 7057
imp 7058 76
imp 7059 76
imp 489 7060
imp 7061 76
imp 7062 76
imp 7014 7063
imp 7064 76
imp 7065 76
imp 3088 7066
imp 7067 76
imp 7068 76
all 7069
imp 7070 76
imp 7071 76
all 7072
imp 7073 76
imp 7074 76
all 7075
imp 7076 76
imp 7077 76
all 7078
imp 7079 76
imp 7080 76
all 7081
imp 7082 76
= 147 4144
imp 7084 76
all 7085
imp 7086 76
+ 4149 17
= 364 7088
imp 7089 76
all 7090
imp 7091 76
imp 7092 76
imp 7087 7093
imp 7094 76
= 3488 395
imp 7096 76
all 7097
imp 7098 76
imp 7099 161
+ 395 1
= 7101 516
imp 7102 76
all 7103
imp 7104 76
+ 515 99
= 7106 859
= 199 1268
imp 7108 76
all 7109
imp 7110 76
+ 1273 114
= 17 7112
imp 7113 76
all 7114
imp 7115 76
imp 7116 76
imp 7111 7117
imp 7118 76
imp 7119 76
imp 1266 7120
imp 7121 76
imp 7122 76
imp 363 7123
imp 7124 76
imp 7125 76
all 7126
imp 7127 76
imp 7128 76
all 7129
imp 7130 76
imp 7131 926
imp 7132 76
imp 7133 76
imp 3535 7134
imp 7135 76
imp 7136 76
imp 7107 7137
imp 7138 76
imp 7139 76
all 7140
imp 7141 76
imp 7142 76
all 7143
imp 7144 76
imp 7145 76
all 7146
imp 7147 76
imp 7148 76
all 7149
imp 7150 76
imp 7105 7151
imp 7152 76
imp 7100 7153
imp 7154 76
imp 7155 952
imp 7156 76
imp 7157 76
imp 841 7158
imp 7159 76
imp 7160 76
imp 2025 7161
imp 7162 76
imp 7163 76
imp 6257 7164
imp 7165 76
imp 7166 76
all 7167
imp 7168 76
imp 7169 76
all 7170
imp 7171 76
imp 7172 76
all 7173
imp 7174 76
imp 7175 76
all 7176
imp 7177 76
imp 7178 977
imp 7179 76
imp 7180 76
imp 7095 7181
imp 7182 76
imp 7183 76
all 7184
imp 7185 76
imp 7186 76
all 7187
imp 7188 76
= 6623 6646
imp 7189 7190
imp 7083 7191
imp 6990 7192
all 7193
= 333 437
imp 7195 76
all 7196
imp 7197 76
imp 3174 2197
imp 7199 76
imp 7200 76
imp 3556 7201
imp 7202 76
imp 7203 76
imp 489 7204
imp 7205 76
imp 7206 76
imp 465 7207
imp 7208 76
imp 7209 76
imp 3487 7210
imp 7211 76
imp 7212 76
all 7213
imp 7214 76
imp 7215 76
all 7216
imp 7217 76
imp 7218 76
all 7219
imp 7220 76
imp 7221 76
all 7222
imp 7223 76
imp 7224 76
all 7225
imp 7226 76
* 5 436
* 503 1
= 7228 7229
imp 5515 7230
imp 7227 7231
imp 7198 7232
all 7233
all 7234
spec 7235 433 3297
spec 7194 17 7236
spec 6985 1 7237
spec 79 434 3297
mp 6881 7238 7239
mp 6877 7240 3297
mp 5379 7241 3297
mp 6581 6737 7242
intro 7243
= 435 5052
imp 7245 76
all 7246
imp 7247 76
+ 5057 433
= 17 7249
imp 7250 76
all 7251
imp 7252 76
imp 7253 76
imp 7248 7254
imp 7255 76
imp 5069 4370
all 7257
imp 7258 76
imp 7256 7259
imp 7260 76
imp 7261 76
imp 332 7262
imp 7263 76
imp 7264 76
all 7265
imp 7266 76
imp 7267 76
all 7268
imp 7269 76
= 394 5691
imp 7271 76
all 7272
imp 7273 76
+ 5696 392
= 17 7275
imp 7276 76
all 7277
imp 7278 76
imp 7279 76
imp 7274 7280
imp 7281 76
= 5109 491
imp 7283 76
all 7284
imp 7285 76
imp 7286 496
= 498 859
imp 7288 76
all 7289
imp 7290 76
= 504 1788
imp 5156 623
imp 7293 76
imp 7294 76
imp 7292 7295
imp 7296 76
imp 7297 76
all 7298
imp 7299 76
imp 7300 76
all 7301
imp 7302 76
imp 7303 76
all 7304
imp 7305 76
imp 7306 76
all 7307
imp 7308 76
imp 7291 7309
imp 7310 76
imp 7287 7311
imp 7312 76
imp 7313 4575
imp 7314 76
imp 7315 76
imp 489 7316
imp 7317 76
imp 7318 76
imp 465 7319
imp 7320 76
imp 7321 76
imp 4557 7322
imp 7323 76
imp 7324 76
all 7325
imp 7326 76
imp 7327 76
all 7328
imp 7329 76
imp 7330 76
all 7331
imp 7332 76
imp 7333 76
all 7334
imp 7335 76
imp 7336 76
all 7337
imp 7338 76
imp 7339 711
imp 7340 76
imp 7341 76
imp 296 7342
imp 7343 76
imp 7344 76
all 7345
imp 7346 76
imp 7347 76
all 7348
imp 7349 76
imp 5708 7350
all 7351
imp 7352 76
imp 7282 7353
imp 7354 76
imp 7355 76
imp 332 7356
imp 7357 76
imp 7358 76
all 7359
imp 7360 76
imp 7361 76
all 7362
imp 7363 76
= 333 5691
imp 7365 76
all 7366
imp 7367 76
+ 5696 99
= 17 7369
imp 7370 76
all 7371
imp 7372 76
imp 7373 76
imp 7368 7374
imp 7375 76
imp 7376 5864
imp 7377 76
imp 7378 76
imp 332 7379
imp 7380 76
imp 7381 76
all 7382
imp 7383 76
imp 7384 76
all 7385
imp 7386 76
= 6601 6592
imp 7387 7388
imp 7364 7389
* 791 5
s 7391
= 199 7392
imp 7393 76
all 7394
imp 7395 76
* 1 7392
+ 7397 114
= 17 7398
imp 7399 76
all 7400
imp 7401 76
imp 7402 76
imp 7396 7403
imp 7404 76
= 7 424
imp 7406 76
all 7407
imp 7408 76
= 394 6065
imp 7410 76
all 7411
imp 7412 76
+ 6070 392
= 17 7414
imp 7415 76
all 7416
imp 7417 76
imp 7418 76
imp 7413 7419
imp 7420 76
imp 7421 76
imp 6063 7422
imp 7423 76
imp 7424 76
imp 363 7425
imp 7426 76
imp 7427 76
all 7428
imp 7429 76
imp 7430 76
all 7431
imp 7432 76
= 5748 491
imp 7434 76
all 7435
imp 7436 76
imp 7437 496
= 498 1619
imp 7439 76
all 7440
imp 7441 76
= 504 2450
imp 5795 623
imp 7444 76
imp 7445 76
imp 7443 7446
imp 7447 76
imp 7448 76
all 7449
imp 7450 76
imp 7451 76
all 7452
imp 7453 76
imp 7454 76
all 7455
imp 7456 76
imp 7457 76
all 7458
imp 7459 76
imp 7442 7460
imp 7461 76
imp 7438 7462
imp 7463 76
imp 7464 4753
imp 7465 76
imp 7466 76
imp 489 7467
imp 7468 76
imp 7469 76
imp 465 7470
imp 7471 76
imp 7472 76
imp 7433 7473
imp 7474 76
imp 7475 76
all 7476
imp 7477 76
imp 7478 76
all 7479
imp 7480 76
imp 7481 76
all 7482
imp 7483 76
imp 7484 76
all 7485
imp 7486 76
imp 7487 76
all 7488
imp 7489 76
imp 7490 711
imp 7491 76
imp 7492 76
imp 296 7493
imp 7494 76
imp 7495 76
all 7496
imp 7497 76
imp 7498 76
all 7499
imp 7500 76
imp 7409 7501
all 7502
imp 7503 76
imp 7405 7504
imp 7505 76
imp 7506 76
imp 332 7507
imp 7508 76
imp 7509 76
all 7510
imp 7511 76
imp 7512 76
all 7513
imp 7514 76
= 333 7392
imp 7516 76
all 7517
imp 7518 76
+ 7397 99
= 17 7520
imp 7521 76
all 7522
imp 7523 76
imp 7524 76
imp 7519 7525
imp 7526 76
imp 7409 6204
all 7528
imp 7529 76
imp 7527 7530
imp 7531 76
imp 7532 76
imp 332 7533
imp 7534 76
imp 7535 76
all 7536
imp 7537 76
imp 7538 76
all 7539
imp 7540 76
imp 7541 7190
imp 7515 7542
all 7543
= 333 436
imp 7545 76
all 7546
imp 7547 76
imp 7548 7232
all 7549
all 7550
all 7551
= 199 791
imp 7553 76
all 7554
imp 7555 76
imp 5454 496
imp 3924 1479
imp 7558 76
imp 7559 76
imp 5460 7560
imp 7561 76
imp 7562 76
all 7563
imp 7564 76
imp 7565 76
all 7566
imp 7567 76
imp 7568 76
all 7569
imp 7570 76
imp 7571 76
all 7572
imp 7573 76
imp 5459 7574
imp 7575 76
imp 7557 7576
imp 7577 76
* 1501 858
s 7579
= 7 7580
imp 7581 76
all 7582
imp 7583 76
* 1 7580
+ 7585 5
= 1618 7586
imp 7587 76
all 7588
imp 7589 76
imp 7590 76
imp 7584 7591
imp 7592 76
imp 7593 6848
imp 7594 76
imp 7595 76
imp 7578 7596
imp 7597 76
imp 7598 76
imp 489 7599
imp 7600 76
imp 7601 76
imp 1441 7602
imp 7603 76
imp 7604 76
imp 3876 7605
imp 7606 76
imp 7607 76
all 7608
imp 7609 76
imp 7610 76
all 7611
imp 7612 76
imp 7613 76
all 7614
imp 7615 76
imp 7616 76
all 7617
imp 7618 76
imp 7619 76
all 7620
imp 7621 76
* 434 515
s 7623
= 147 7624
imp 7625 76
all 7626
imp 7627 76
* 1 7624
+ 7629 17
= 867 7630
imp 7631 76
all 7632
imp 7633 76
imp 7634 76
imp 7628 7635
imp 7636 76
= 4247 436
imp 7638 76
all 7639
imp 7640 76
imp 7641 161
= 1984 1627
imp 7643 76
all 7644
imp 7645 76
= 1989 2458
imp 4294 2052
imp 7648 76
imp 7649 76
imp 7647 7650
imp 7651 76
imp 7652 76
all 7653
imp 7654 76
imp 7655 76
all 7656
imp 7657 76
imp 7658 76
all 7659
imp 7660 76
imp 7661 76
all 7662
imp 7663 76
imp 7646 7664
imp 7665 76
imp 7642 7666
imp 7667 76
imp 7668 952
imp 7669 76
imp 7670 76
imp 841 7671
imp 7672 76
imp 7673 76
imp 1977 7674
imp 7675 76
imp 7676 76
imp 5599 7677
imp 7678 76
imp 7679 76
all 7680
imp 7681 76
imp 7682 76
all 7683
imp 7684 76
imp 7685 76
all 7686
imp 7687 76
imp 7688 76
all 7689
imp 7690 76
imp 7691 977
imp 7692 76
imp 7693 76
imp 7637 7694
imp 7695 76
imp 7696 76
all 7697
imp 7698 76
imp 7699 76
all 7700
imp 7701 76
* 17 503
* 424 1
= 7703 7704
imp 7702 7705
imp 7622 7706
imp 7556 7707
= 514 425
imp 7709 76
all 7710
imp 7711 76
imp 7641 496
imp 4294 3644
imp 7714 76
imp 7715 76
imp 7647 7716
imp 7717 76
imp 7718 76
all 7719
imp 7720 76
imp 7721 76
all 7722
imp 7723 76
imp 7724 76
all 7725
imp 7726 76
imp 7727 76
all 7728
imp 7729 76
imp 7646 7730
imp 7731 76
imp 7713 7732
imp 7733 76
* 437 1618
s 7735
= 7 7736
imp 7737 76
all 7738
imp 7739 76
* 1 7736
+ 7741 5
= 1259 7742
imp 7743 76
all 7744
imp 7745 76
imp 7746 76
imp 7740 7747
imp 7748 76
imp 7749 2197
imp 7750 76
imp 7751 76
imp 7734 7752
imp 7753 76
imp 7754 76
imp 489 7755
imp 7756 76
imp 7757 76
imp 3631 7758
imp 7759 76
imp 7760 76
imp 4246 7761
imp 7762 76
imp 7763 76
all 7764
imp 7765 76
imp 7766 76
all 7767
imp 7768 76
imp 7769 76
all 7770
imp 7771 76
imp 7772 76
all 7773
imp 7774 76
imp 7775 76
all 7776
imp 7777 76
* 393 867
s 7779
= 147 7780
imp 7781 76
all 7782
imp 7783 76
* 1 7780
+ 7785 17
= 506 7786
imp 7787 76
all 7788
imp 7789 76
imp 7790 76
imp 7784 7791
imp 7792 76
= 514 4057
imp 7794 76
all 7795
imp 7796 76
+ 4062 200
= 17 7798
imp 7799 76
all 7800
imp 7801 76
imp 7802 76
imp 7797 7803
imp 7804 76
imp 7805 76
imp 4055 7806
imp 7807 76
imp 7808 76
imp 363 7809
imp 7810 76
imp 7811 76
all 7812
imp 7813 76
imp 7814 76
all 7815
imp 7816 76
= 5109 503
imp 7818 76
all 7819
imp 7820 76
imp 7821 161
= 4088 859
imp 7823 76
all 7824
imp 7825 76
= 4093 1788
imp 4118 926
imp 7828 76
imp 7829 76
imp 5156 7830
imp 7831 76
imp 7832 76
imp 7827 7833
imp 7834 76
imp 7835 76
all 7836
imp 7837 76
imp 7838 76
all 7839
imp 7840 76
imp 7841 76
all 7842
imp 7843 76
imp 7844 76
all 7845
imp 7846 76
imp 7826 7847
imp 7848 76
imp 7822 7849
imp 7850 76
imp 7851 952
imp 7852 76
imp 7853 76
imp 841 7854
imp 7855 76
imp 7856 76
imp 7817 7857
imp 7858 76
imp 7859 76
imp 5108 7860
imp 7861 76
imp 7862 76
all 7863
imp 7864 76
imp 7865 76
all 7866
imp 7867 76
imp 7868 76
all 7869
imp 7870 76
imp 7871 76
all 7872
imp 7873 76
imp 7874 977
imp 7875 76
imp 7876 76
imp 7793 7877
imp 7878 76
imp 7879 76
all 7880
imp 7881 76
imp 7882 76
all 7883
imp 7884 76
* 5 424
* 782 1
= 7886 7887
imp 7885 7888
imp 7778 7889
imp 7712 7890
all 7891
= 333 783
imp 7893 76
all 7894
imp 7895 76
imp 4572 2197
imp 7897 76
imp 7898 76
imp 7313 7899
imp 7900 76
imp 7901 76
imp 489 7902
imp 7903 76
imp 7904 76
imp 465 7905
imp 7906 76
imp 7907 76
imp 4557 7908
imp 7909 76
imp 7910 76
all 7911
imp 7912 76
imp 7913 76
all 7914
imp 7915 76
imp 7916 76
all 7917
imp 7918 76
imp 7919 76
all 7920
imp 7921 76
imp 7922 76
all 7923
imp 7924 76
* 5 782
* 552 1
= 7926 7927
imp 5850 7928
imp 7925 7929
imp 7896 7930
all 7931
all 7932
spec 7933 17 3297
spec 7892 5 7934
spec 7708 1 7935
= 1984 437
imp 7937 76
all 7938
imp 7939 76
= 199 503
imp 7941 76
all 7942
imp 7943 76
= 4088 5
imp 7945 76
all 7946
imp 7947 76
= 199 5
imp 7949 76
all 7950
imp 7951 76
imp 7948 7952
imp 7944 7953
= 514 17
imp 7955 76
all 7956
imp 7957 76
= 514 5
imp 7959 76
all 7960
imp 7961 76
imp 95 7962
imp 7958 7963
all 7964
spec 112 146 3297
spec 7965 844 7966
spec 7954 1501 7967
mp 7548 7968 3297
spec 89 844 3297
mp 7940 7969 7970
mp 7198 7936 7971
mp 7227 7972 3297
mp 5515 7973 3297
intro 7974
intro 7975
intro 7976
gen 7977
gen 7978
gen 7979
mp 7552 3297 7980
spec 7544 99 7981
spec 7390 5 7982
mp 7270 7983 3297
mp 5236 7984 3297
mp 6578 7244 7985
intro 7986
mp 5380 3297 3297
intro 7988
intro 7989
mp 5382 3297 7990
intro 7991
dne 7992
mp 5380 7987 7993
intro 7994
mp 5379 3297 3297
intro 7996
intro 7997
mp 5382 3297 7998
intro 7999
dne 8000
mp 5379 7995 8001
intro 8002
mp 5383 3297 3297
intro 8004
intro 8005
mp 5385 3297 8006
intro 8007
dne 8008
mp 5383 8003 8009
intro 8010
mp 5236 3297 3297
intro 8012
intro 8013
mp 5385 3297 8014
intro 8015
dne 8016
mp 5236 8011 8017
intro 8018
mp 5386 8019 3297
mp 6575 3297 8020
intro 8021
gen 8022
mp 5388 3297 8023
intro 8024
dne 8025
mp 6572 3297 8026
intro 8027
gen 8028
mp 5391 6569 8029
intro 8030
dne 8031
intro 8032
mp 3710 3297 3297
intro 8034
intro 8035
mp 3712 3297 8036
intro 8037
dne 8038
mp 3710 8033 8039
intro 8040
mp 3709 3297 3297
intro 8042
intro 8043
mp 3712 3297 8044
intro 8045
dne 8046
mp 3709 8041 8047
intro 8048
mp 3713 3297 3297
intro 8050
intro 8051
mp 3715 3297 8052
intro 8053
dne 8054
mp 3713 8049 8055
intro 8056
mp 3607 3297 3297
intro 8058
intro 8059
mp 3715 3297 8060
intro 8061
dne 8062
mp 3607 8057 8063
intro 8064
mp 3716 8065 3297
mp 5050 3297 8066
intro 8067
gen 8068
mp 3718 3297 8069
intro 8070
dne 8071
mp 5047 3297 8072
intro 8073
gen 8074
mp 3721 5044 8075
intro 8076
dne 8077
intro 8078
intro 8079
gen 8080
gen 8081
intro 8082
intro 8083
gen 8084
mp 2649 3444 8085
gen 8086
gen 8087
gen 8088
gen 8089
gen 8090
gen 8091
intro 8092
imp 2993 2533
imp 8094 76
imp 8095 76
all 8096
imp 8097 76
imp 8098 76
all 8099
imp 8100 76
imp 8101 711
imp 8102 76
imp 8103 76
imp 296 8104
imp 8105 76
imp 8106 76
all 8107
imp 8108 76
imp 8109 76
all 8110
imp 8111 76
imp 3463 8112
all 8113
imp 8114 76
imp 3459 8115
imp 8116 76
imp 8117 76
imp 332 8118
imp 8119 76
imp 8120 76
all 8121
imp 8122 76
imp 8123 76
all 8124
imp 8125 76
* 393 844
s 8127
= 147 8128
imp 8129 76
all 8130
imp 8131 76
* 1 8128
+ 8133 17
= 436 8134
imp 8135 76
all 8136
imp 8137 76
imp 8138 76
imp 8132 8139
imp 8140 76
= 2129 503
imp 8142 76
all 8143
imp 8144 76
imp 8145 161
= 4088 425
imp 8147 76
all 8148
imp 8149 76
= 4093 396
imp 2174 7830
imp 8152 76
imp 8153 76
imp 8151 8154
imp 8155 76
imp 8156 76
all 8157
imp 8158 76
imp 8159 76
all 8160
imp 8161 76
imp 8162 76
all 8163
imp 8164 76
imp 8165 76
all 8166
imp 8167 76
imp 8150 8168
imp 8169 76
imp 8146 8170
imp 8171 76
imp 8172 952
imp 8173 76
imp 8174 76
imp 841 8175
imp 8176 76
imp 8177 76
imp 7817 8178
imp 8179 76
imp 8180 76
imp 2776 8181
imp 8182 76
imp 8183 76
all 8184
imp 8185 76
imp 8186 76
all 8187
imp 8188 76
imp 8189 76
all 8190
imp 8191 76
imp 8192 76
all 8193
imp 8194 76
imp 8195 977
imp 8196 76
imp 8197 76
imp 8141 8198
imp 8199 76
imp 8200 76
all 8201
imp 8202 76
imp 8203 76
all 8204
imp 8205 76
imp 8206 3711
imp 8207 76
imp 8208 76
imp 8126 8209
imp 8210 76
imp 8211 76
all 8212
imp 8213 76
imp 8214 76
all 8215
imp 8216 76
= 3488 844
imp 8218 76
all 8219
imp 8220 76
imp 8221 161
= 850 516
imp 8223 76
all 8224
imp 8225 76
= 855 859
imp 3535 929
imp 8228 76
imp 8229 76
imp 8227 8230
imp 8231 76
imp 8232 76
all 8233
imp 8234 76
imp 8235 76
all 8236
imp 8237 76
imp 8238 76
all 8239
imp 8240 76
imp 8241 76
all 8242
imp 8243 76
imp 8226 8244
imp 8245 76
imp 8222 8246
imp 8247 76
imp 8248 952
imp 8249 76
imp 8250 76
imp 841 8251
imp 8252 76
imp 8253 76
imp 819 8254
imp 8255 76
imp 8256 76
imp 6257 8257
imp 8258 76
imp 8259 76
all 8260
imp 8261 76
imp 8262 76
all 8263
imp 8264 76
imp 8265 76
all 8266
imp 8267 76
imp 8268 76
all 8269
imp 8270 76
imp 8271 977
imp 8272 76
imp 8273 76
imp 2413 8274
imp 8275 76
imp 8276 76
all 8277
imp 8278 76
imp 8279 76
all 8280
imp 8281 76
imp 8282 711
imp 8283 76
imp 8284 76
imp 296 8285
imp 8286 76
imp 8287 76
all 8288
imp 8289 76
imp 8290 76
all 8291
imp 8292 76
imp 3842 8293
all 8294
imp 8295 76
imp 3838 8296
imp 8297 76
imp 8298 76
imp 332 8299
imp 8300 76
imp 8301 76
all 8302
imp 8303 76
imp 8304 76
all 8305
imp 8306 76
* 645 436
s 8308
= 147 8309
imp 8310 76
all 8311
imp 8312 76
* 1 8309
+ 8314 17
= 503 8315
imp 8316 76
all 8317
imp 8318 76
imp 8319 76
imp 8313 8320
imp 8321 76
= 514 6746
imp 8323 76
all 8324
imp 8325 76
+ 6751 200
= 17 8327
imp 8328 76
all 8329
imp 8330 76
imp 8331 76
imp 8326 8332
imp 8333 76
imp 8334 76
imp 6744 8335
imp 8336 76
imp 8337 76
imp 363 8338
imp 8339 76
imp 8340 76
all 8341
imp 8342 76
imp 8343 76
all 8344
imp 8345 76
= 843 424
imp 8347 76
all 8348
imp 8349 76
imp 8350 161
= 6777 783
imp 8352 76
all 8353
imp 8354 76
= 6782 856
imp 6807 926
imp 8357 76
imp 8358 76
imp 896 8359
imp 8360 76
imp 8361 76
imp 8356 8362
imp 8363 76
imp 8364 76
all 8365
imp 8366 76
imp 8367 76
all 8368
imp 8369 76
imp 8370 76
all 8371
imp 8372 76
imp 8373 76
all 8374
imp 8375 76
imp 8355 8376
imp 8377 76
imp 8351 8378
imp 8379 76
imp 8380 952
imp 8381 76
imp 8382 76
imp 841 8383
imp 8384 76
imp 8385 76
imp 8346 8386
imp 8387 76
imp 8388 76
imp 781 8389
imp 8390 76
imp 8391 76
all 8392
imp 8393 76
imp 8394 76
all 8395
imp 8396 76
imp 8397 76
all 8398
imp 8399 76
imp 8400 76
all 8401
imp 8402 76
imp 8403 977
imp 8404 76
imp 8405 76
imp 8322 8406
imp 8407 76
imp 8408 76
all 8409
imp 8410 76
imp 8411 76
all 8412
imp 8413 76
imp 8414 5381
imp 8415 76
imp 8416 76
imp 8307 8417
imp 8418 76
imp 8419 76
all 8420
imp 8421 76
imp 8422 76
all 8423
imp 8424 76
* 434 99
s 8426
= 147 8427
imp 8428 76
all 8429
imp 8430 76
* 1 8427
+ 8432 17
= 114 8433
imp 8434 76
all 8435
imp 8436 76
imp 8437 76
imp 8431 8438
imp 8439 76
* 3722 99
s 8441
= 694 8442
imp 8443 76
all 8444
imp 8445 76
* 1 8442
+ 8447 18
= 114 8448
imp 8449 76
all 8450
imp 8451 76
imp 8452 76
imp 8446 8453
imp 8454 76
imp 8455 76
imp 8414 8456
imp 8457 76
imp 8458 76
imp 8440 8459
imp 8460 76
imp 8461 76
all 8462
imp 8463 76
imp 8464 76
all 8465
= 199 198
imp 8467 76
all 8468
imp 8469 76
spec 1722 99 3297
spec 79 221 3297
mp 8470 8471 8472
imp 3339 5507
imp 8474 76
imp 8475 76
all 8476
imp 8477 76
imp 8478 76
all 8479
imp 8480 76
imp 8481 711
imp 8482 76
imp 8483 76
imp 296 8484
imp 8485 76
imp 8486 76
all 8487
imp 8488 76
imp 8489 76
all 8490
imp 8491 76
imp 5069 8492
all 8493
imp 8494 76
imp 5065 8495
imp 8496 76
imp 8497 76
imp 332 8498
imp 8499 76
imp 8500 76
all 8501
imp 8502 76
imp 8503 76
all 8504
imp 8505 76
* 1501 503
s 8507
= 147 8508
imp 8509 76
all 8510
imp 8511 76
* 1 8508
+ 8513 17
= 424 8514
imp 8515 76
all 8516
imp 8517 76
imp 8518 76
imp 8512 8519
imp 8520 76
= 1606 782
imp 8522 76
all 8523
imp 8524 76
imp 8525 161
= 5291 553
imp 8527 76
all 8528
imp 8529 76
= 5296 1616
imp 1655 5324
imp 8532 76
imp 8533 76
imp 8531 8534
imp 8535 76
imp 8536 76
all 8537
imp 8538 76
imp 8539 76
all 8540
imp 8541 76
imp 8542 76
all 8543
imp 8544 76
imp 8545 76
all 8546
imp 8547 76
imp 8530 8548
imp 8549 76
imp 8526 8550
imp 8551 76
imp 8552 952
imp 8553 76
imp 8554 76
imp 841 8555
imp 8556 76
imp 8557 76
imp 5285 8558
imp 8559 76
imp 8560 76
imp 1604 8561
imp 8562 76
imp 8563 76
all 8564
imp 8565 76
imp 8566 76
all 8567
imp 8568 76
imp 8569 76
all 8570
imp 8571 76
imp 8572 76
all 8573
imp 8574 76
imp 8575 977
imp 8576 76
imp 8577 76
imp 8521 8578
imp 8579 76
imp 8580 76
all 8581
imp 8582 76
imp 8583 76
all 8584
imp 8585 76
= 200 8
imp 8587 76
imp 8586 8588
imp 8589 76
imp 8590 76
imp 8506 8591
imp 8592 76
imp 8593 76
all 8594
imp 8595 76
imp 8596 76
all 8597
imp 8598 76
imp 5426 5656
imp 8600 76
imp 8601 76
all 8602
imp 8603 76
imp 8604 76
all 8605
imp 8606 76
imp 8607 711
imp 8608 76
imp 8609 76
imp 296 8610
imp 8611 76
imp 8612 76
all 8613
imp 8614 76
imp 8615 76
all 8616
imp 8617 76
imp 5708 8618
all 8619
imp 8620 76
imp 5704 8621
imp 8622 76
imp 8623 76
imp 332 8624
imp 8625 76
imp 8626 76
all 8627
imp 8628 76
imp 8629 76
all 8630
imp 8631 76
* 437 424
s 8633
= 147 8634
imp 8635 76
all 8636
imp 8637 76
* 1 8634
+ 8639 17
= 782 8640
imp 8641 76
all 8642
imp 8643 76
imp 8644 76
imp 8638 8645
imp 8646 76
= 435 4023
imp 8648 76
all 8649
imp 8650 76
+ 4028 433
= 17 8652
imp 8653 76
all 8654
imp 8655 76
imp 8656 76
imp 8651 8657
imp 8658 76
imp 8659 76
imp 4021 8660
imp 8661 76
imp 8662 76
imp 363 8663
imp 8664 76
imp 8665 76
all 8666
imp 8667 76
imp 8668 76
all 8669
imp 8670 76
= 2861 552
imp 8672 76
all 8673
imp 8674 76
imp 8675 161
= 5927 396
imp 8677 76
all 8678
imp 8679 76
= 5932 516
imp 2906 5960
imp 8682 76
imp 8683 76
imp 8681 8684
imp 8685 76
imp 8686 76
all 8687
imp 8688 76
imp 8689 76
all 8690
imp 8691 76
imp 8692 76
all 8693
imp 8694 76
imp 8695 76
all 8696
imp 8697 76
imp 8680 8698
imp 8699 76
imp 8676 8700
imp 8701 76
imp 8702 952
imp 8703 76
imp 8704 76
imp 841 8705
imp 8706 76
imp 8707 76
imp 5921 8708
imp 8709 76
imp 8710 76
imp 8671 8711
imp 8712 76
imp 8713 76
all 8714
imp 8715 76
imp 8716 76
all 8717
imp 8718 76
imp 8719 76
all 8720
imp 8721 76
imp 8722 76
all 8723
imp 8724 76
imp 8725 977
imp 8726 76
imp 8727 76
imp 8647 8728
imp 8729 76
imp 8730 76
all 8731
imp 8732 76
imp 8733 76
all 8734
imp 8735 76
= 433 8
imp 8737 76
imp 8736 8738
imp 8739 76
imp 8740 76
imp 8632 8741
imp 8742 76
imp 8743 76
all 8744
imp 8745 76
imp 8746 76
all 8747
imp 8748 76
= 514 5052
imp 8750 76
all 8751
imp 8752 76
+ 5057 200
= 17 8754
imp 8755 76
all 8756
imp 8757 76
imp 8758 76
imp 8753 8759
imp 8760 76
imp 8761 8495
imp 8762 76
imp 8763 76
imp 332 8764
imp 8765 76
imp 8766 76
all 8767
imp 8768 76
imp 8769 76
all 8770
imp 8771 76
= 200 25
imp 8773 76
imp 8586 8774
imp 8775 76
imp 8776 76
imp 8772 8777
imp 8778 76
imp 8779 76
all 8780
imp 8781 76
spec 8747 5 3297
spec 8780 1 3297
= 200 325
imp 8785 76
all 8786
imp 8787 76
imp 8788 76
imp 323 8789
imp 8790 76
= 333 3446
imp 8792 76
all 8793
imp 8794 76
+ 3451 99
= 200 8796
imp 8797 76
all 8798
imp 8799 76
imp 8800 76
imp 8795 8801
imp 8802 76
= 491 289
imp 8804 76
all 8805
imp 8806 76
imp 8807 76
imp 287 8808
imp 8809 76
= 491 703
imp 8811 76
all 8812
imp 8813 76
imp 8814 76
imp 701 8815
imp 8816 76
imp 8817 76
imp 8101 8818
imp 8819 76
imp 8820 76
imp 8810 8821
imp 8822 76
imp 8823 76
all 8824
imp 8825 76
imp 8826 76
all 8827
imp 8828 76
imp 3463 8829
all 8830
imp 8831 76
imp 8803 8832
imp 8833 76
imp 8834 76
imp 8791 8835
imp 8836 76
imp 8837 76
all 8838
imp 8839 76
spec 8305 99 3297
* 316 99
s 8842
= 317 8843
imp 8844 76
all 8845
imp 8846 76
* 1 8843
+ 8848 0
= 114 8849
imp 8850 76
all 8851
imp 8852 76
imp 8853 76
imp 8847 8854
imp 8855 76
* 221 433
s 8857
= 147 8858
imp 8859 76
all 8860
imp 8861 76
* 1 8858
+ 8863 17
= 392 8864
imp 8865 76
all 8866
imp 8867 76
imp 8868 76
imp 8862 8869
imp 8870 76
* 695 433
s 8872
= 694 8873
imp 8874 76
all 8875
imp 8876 76
* 1 8873
+ 8878 18
= 392 8879
imp 8880 76
all 8881
imp 8882 76
imp 8883 76
imp 8877 8884
imp 8885 76
imp 8886 76
imp 1878 8887
imp 8888 76
imp 8889 76
imp 8871 8890
imp 8891 76
imp 8892 76
all 8893
imp 8894 76
imp 8895 76
all 8896
imp 8897 76
imp 1223 8898
all 8899
imp 8900 76
imp 8440 8901
imp 8902 76
imp 8903 76
imp 8856 8904
imp 8905 76
spec 8838 17 3297
mp 8856 3297 3297
mp 8440 3297 3297
* 221 392
s 8910
= 147 8911
imp 8912 76
all 8913
imp 8914 76
* 1 8911
+ 8916 17
= 491 8917
imp 8918 76
all 8919
imp 8920 76
imp 8921 76
imp 8915 8922
imp 8923 76
* 695 392
s 8925
= 694 8926
imp 8927 76
all 8928
imp 8929 76
* 1 8926
+ 8931 18
= 491 8932
imp 8933 76
all 8934
imp 8935 76
imp 8936 76
imp 8930 8937
imp 8938 76
imp 8939 76
imp 8101 8940
imp 8941 76
imp 8942 76
imp 8924 8943
imp 8944 76
imp 8945 76
all 8946
imp 8947 76
imp 8948 76
all 8949
imp 8950 76
imp 5411 8951
spec 8952 1 3297
+ 392 1
= 8954 393
imp 8955 76
all 8956
imp 8957 76
= 498 5
imp 8959 76
all 8960
imp 8961 76
imp 8962 182
imp 584 8963
= 333 17
imp 8965 76
all 8966
imp 8967 76
= 333 5
imp 8969 76
all 8970
imp 8971 76
imp 95 8972
imp 8968 8973
all 8974
spec 112 163 3297
spec 8975 433 8976
spec 8964 434 8977
mp 1223 8978 3297
spec 89 433 3297
mp 8958 8979 8980
mp 3741 8953 8981
intro 8982
gen 8983
mp 8900 8909 8984
intro 8985
mp 8903 8908 8986
intro 8987
mp 8906 8907 8988
intro 8989
mp 8840 8841 8990
intro 8991
mp 8307 3297 8992
mp 8414 3297 3297
= 514 8442
imp 8995 76
all 8996
imp 8997 76
+ 8447 200
= 114 8999
imp 9000 76
all 9001
imp 9002 76
imp 9003 76
imp 8998 9004
imp 9005 76
* 5392 114
s 9007
= 435 9008
imp 9009 76
all 9010
imp 9011 76
* 1 9008
+ 9013 433
= 200 9014
imp 9015 76
all 9016
imp 9017 76
imp 9018 76
imp 9012 9019
imp 9020 76
= 7 9008
imp 9022 76
all 9023
imp 9024 76
+ 9013 5
= 200 9026
imp 9027 76
all 9028
imp 9029 76
imp 9030 76
imp 9025 9031
imp 9032 76
= 200 1
imp 9033 9034
imp 9021 9035
* 5541 200
s 9037
= 147 9038
imp 9039 76
all 9040
imp 9041 76
* 1 9038
+ 9043 17
= 433 9044
imp 9045 76
all 9046
imp 9047 76
imp 9048 76
imp 9042 9049
imp 9050 76
= 7 9038
imp 9052 76
all 9053
imp 9054 76
+ 9043 5
= 433 9056
imp 9057 76
all 9058
imp 9059 76
imp 9060 76
imp 9055 9061
imp 9062 76
imp 9063 91
imp 9051 9064
all 9065
= 7 8858
imp 9067 76
all 9068
imp 9069 76
+ 8863 5
= 392 9071
imp 9072 76
all 9073
imp 9074 76
imp 9075 76
imp 9070 9076
imp 9077 76
imp 9078 91
imp 8871 9079
all 9080
all 9081
= 491 301
imp 9083 76
all 9084
imp 9085 76
imp 9086 76
imp 300 9087
imp 9088 76
imp 9089 91
imp 8810 9090
all 9091
all 9092
all 9093
spec 314 99 3297
spec 9094 17 9095
spec 9082 201 9096
spec 9066 114 9097
spec 9036 8 9098
mp 9006 9099 3297
mp 8455 9100 3297
mp 5380 8994 9101
intro 9102
mp 8416 8993 9103
intro 9104
mp 8419 8784 9105
intro 9106
mp 8782 8783 9107
intro 9108
intro 9109
mp 8455 3297 3297
intro 9111
intro 9112
mp 8457 3297 9113
intro 9114
dne 9115
mp 8455 9110 9116
intro 9117
intro 8994
intro 9119
mp 8457 3297 9120
intro 9121
dne 9122
mp 8414 9118 9123
intro 9124
mp 8458 3297 3297
intro 9126
intro 9127
mp 8460 3297 9128
intro 9129
dne 9130
mp 8458 9125 9131
intro 9132
intro 8909
intro 9134
mp 8460 3297 9135
intro 9136
dne 9137
mp 8440 9133 9138
intro 9139
mp 8461 9140 3297
mp 8749 3297 9141
intro 9142
gen 9143
mp 8463 3297 9144
intro 9145
dne 9146
mp 8599 3297 9147
intro 9148
gen 9149
mp 8466 8473 9150
intro 9151
dne 9152
intro 9153
mp 1723 3297 3297
intro 9155
intro 9156
mp 1725 3297 9157
intro 9158
dne 9159
mp 1723 9154 9160
intro 9161
mp 1034 3297 3297
intro 9163
intro 9164
mp 1725 3297 9165
intro 9166
dne 9167
mp 1034 9162 9168
intro 9169
mp 1726 3297 3297
intro 9171
intro 9172
mp 1728 3297 9173
intro 9174
dne 9175
mp 1726 9170 9176
intro 9177
mp 332 3297 3297
intro 9179
intro 9180
mp 1728 3297 9181
intro 9182
dne 9183
mp 332 9178 9184
intro 9185
mp 1729 9186 3297
mp 8425 3297 9187
intro 9188
gen 9189
mp 1731 3297 9190
intro 9191
dne 9192
mp 8217 3297 9193
intro 9194
gen 9195
mp 1734 3297 9196
intro 9197
dne 9198
intro 9199
gen 9200
gen 9201
gen 9202
gen 9203
gen 9204
mp 2124 8093 9205
intro 9206
+ 856 1
= 9208 491
imp 9209 76
all 9210
imp 9211 76
imp 9212 496
= 498 544
imp 9214 76
all 9215
imp 9216 76
= 504 867
= 514 3851
imp 9219 76
all 9220
imp 9221 76
+ 3856 200
= 17 9223
imp 9224 76
all 9225
imp 9226 76
imp 9227 76
imp 9222 9228
imp 9229 76
imp 9230 76
imp 3849 9231
imp 9232 76
imp 9233 76
imp 363 9234
imp 9235 76
imp 9236 76
all 9237
imp 9238 76
imp 9239 76
all 9240
imp 9241 76
imp 9242 623
imp 9243 76
imp 9244 76
imp 9218 9245
imp 9246 76
imp 9247 76
all 9248
imp 9249 76
imp 9250 76
all 9251
imp 9252 76
imp 9253 76
all 9254
imp 9255 76
imp 9256 76
all 9257
imp 9258 76
imp 9217 9259
imp 9260 76
imp 9213 9261
imp 9262 76
imp 9263 2335
imp 9264 76
imp 9265 76
imp 489 9266
imp 9267 76
imp 9268 76
imp 465 9269
imp 9270 76
imp 9271 76
imp 2286 9272
imp 9273 76
imp 9274 76
all 9275
imp 9276 76
imp 9277 76
all 9278
imp 9279 76
imp 9280 76
all 9281
imp 9282 76
imp 9283 76
all 9284
imp 9285 76
imp 9286 76
all 9287
imp 9288 76
imp 9289 711
imp 9290 76
imp 9291 76
imp 296 9292
imp 9293 76
imp 9294 76
all 9295
imp 9296 76
imp 9297 76
all 9298
imp 9299 76
imp 3463 9300
all 9301
imp 9302 76
imp 3459 9303
imp 9304 76
imp 9305 76
imp 332 9306
imp 9307 76
imp 9308 76
all 9309
imp 9310 76
imp 9311 76
all 9312
imp 9313 76
+ 791 1
= 9315 436
imp 9316 76
all 9317
imp 9318 76
imp 9319 496
= 1984 503
imp 9321 76
all 9322
imp 9323 76
= 1989 552
= 514 4023
imp 9326 76
all 9327
imp 9328 76
+ 4028 200
= 17 9330
imp 9331 76
all 9332
imp 9333 76
imp 9334 76
imp 9329 9335
imp 9336 76
imp 9337 76
imp 4021 9338
imp 9339 76
imp 9340 76
imp 363 9341
imp 9342 76
imp 9343 76
all 9344
imp 9345 76
imp 9346 76
all 9347
imp 9348 76
imp 9349 3644
imp 9350 76
imp 9351 76
imp 9325 9352
imp 9353 76
imp 9354 76
all 9355
imp 9356 76
imp 9357 76
all 9358
imp 9359 76
imp 9360 76
all 9361
imp 9362 76
imp 9363 76
all 9364
imp 9365 76
imp 9324 9366
imp 9367 76
imp 9320 9368
imp 9369 76
* 437 782
s 9371
= 7 9372
imp 9373 76
all 9374
imp 9375 76
* 1 9372
+ 9377 5
= 552 9378
imp 9379 76
all 9380
imp 9381 76
imp 9382 76
imp 9376 9383
imp 9384 76
imp 9385 663
imp 9386 76
imp 9387 76
imp 9370 9388
imp 9389 76
imp 9390 76
imp 489 9391
imp 9392 76
imp 9393 76
imp 3631 9394
imp 9395 76
imp 9396 76
imp 2677 9397
imp 9398 76
imp 9399 76
all 9400
imp 9401 76
imp 9402 76
all 9403
imp 9404 76
imp 9405 76
all 9406
imp 9407 76
imp 9408 76
all 9409
imp 9410 76
imp 9411 76
all 9412
imp 9413 76
imp 9414 3711
imp 9415 76
imp 9416 76
imp 9314 9417
imp 9418 76
imp 9419 76
all 9420
imp 9421 76
imp 9422 76
all 9423
imp 9424 76
+ 1616 1
= 9426 491
imp 9427 76
all 9428
imp 9429 76
imp 9430 496
= 498 364
imp 9432 76
all 9433
imp 9434 76
= 504 506
= 514 4221
imp 9437 76
all 9438
imp 9439 76
+ 4226 200
= 17 9441
imp 9442 76
all 9443
imp 9444 76
imp 9445 76
imp 9440 9446
imp 9447 76
imp 9448 76
imp 4219 9449
imp 9450 76
imp 9451 76
imp 363 9452
imp 9453 76
imp 9454 76
all 9455
imp 9456 76
imp 9457 76
all 9458
imp 9459 76
imp 9460 623
imp 9461 76
imp 9462 76
imp 9436 9463
imp 9464 76
imp 9465 76
all 9466
imp 9467 76
imp 9468 76
all 9469
imp 9470 76
imp 9471 76
all 9472
imp 9473 76
imp 9474 76
all 9475
imp 9476 76
imp 9435 9477
imp 9478 76
imp 9431 9479
imp 9480 76
imp 9481 3106
imp 9482 76
imp 9483 76
imp 489 9484
imp 9485 76
imp 9486 76
imp 465 9487
imp 9488 76
imp 9489 76
imp 3088 9490
imp 9491 76
imp 9492 76
all 9493
imp 9494 76
imp 9495 76
all 9496
imp 9497 76
imp 9498 76
all 9499
imp 9500 76
imp 9501 76
all 9502
imp 9503 76
imp 9504 76
all 9505
imp 9506 76
imp 9507 711
imp 9508 76
imp 9509 76
imp 296 9510
imp 9511 76
imp 9512 76
all 9513
imp 9514 76
imp 9515 76
all 9516
imp 9517 76
imp 3842 9518
all 9519
imp 9520 76
imp 3838 9521
imp 9522 76
imp 9523 76
imp 332 9524
imp 9525 76
imp 9526 76
all 9527
imp 9528 76
imp 9529 76
all 9530
imp 9531 76
= 490 503
imp 9533 76
all 9534
imp 9535 76
imp 9536 496
= 4088 424
imp 9538 76
all 9539
imp 9540 76
= 4093 395
imp 543 4121
imp 9543 76
imp 9544 76
imp 9542 9545
imp 9546 76
imp 9547 76
all 9548
imp 9549 76
imp 9550 76
all 9551
imp 9552 76
imp 9553 76
all 9554
imp 9555 76
imp 9556 76
all 9557
imp 9558 76
imp 9541 9559
imp 9560 76
imp 9537 9561
imp 9562 76
* 791 552
s 9564
= 7 9565
imp 9566 76
all 9567
imp 9568 76
* 1 9565
+ 9570 5
= 395 9571
imp 9572 76
all 9573
imp 9574 76
imp 9575 76
imp 9569 9576
imp 9577 76
imp 9578 663
imp 9579 76
imp 9580 76
imp 9563 9581
imp 9582 76
imp 9583 76
imp 489 9584
imp 9585 76
imp 9586 76
imp 4082 9587
imp 9588 76
imp 9589 76
imp 423 9590
imp 9591 76
imp 9592 76
all 9593
imp 9594 76
imp 9595 76
all 9596
imp 9597 76
imp 9598 76
all 9599
imp 9600 76
imp 9601 76
all 9602
imp 9603 76
imp 9604 76
all 9605
imp 9606 76
imp 9607 5381
imp 9608 76
imp 9609 76
imp 9532 9610
imp 9611 76
imp 9612 76
all 9613
imp 9614 76
imp 9615 76
all 9616
imp 9617 76
imp 9607 8456
imp 9619 76
imp 9620 76
imp 8440 9621
imp 9622 76
imp 9623 76
all 9624
imp 9625 76
imp 9626 76
all 9627
spec 1194 99 3297
mp 8470 9629 8472
+ 516 1
= 9631 491
imp 9632 76
all 9633
imp 9634 76
imp 9635 496
= 498 515
imp 9637 76
all 9638
imp 9639 76
= 504 858
= 514 4532
imp 9642 76
all 9643
imp 9644 76
+ 4537 200
= 17 9646
imp 9647 76
all 9648
imp 9649 76
imp 9650 76
imp 9645 9651
imp 9652 76
imp 9653 76
imp 4530 9654
imp 9655 76
imp 9656 76
imp 363 9657
imp 9658 76
imp 9659 76
all 9660
imp 9661 76
imp 9662 76
all 9663
imp 9664 76
imp 9665 623
imp 9666 76
imp 9667 76
imp 9641 9668
imp 9669 76
imp 9670 76
all 9671
imp 9672 76
imp 9673 76
all 9674
imp 9675 76
imp 9676 76
all 9677
imp 9678 76
imp 9679 76
all 9680
imp 9681 76
imp 9640 9682
imp 9683 76
imp 9636 9684
imp 9685 76
imp 9686 3177
imp 9687 76
imp 9688 76
imp 489 9689
imp 9690 76
imp 9691 76
imp 465 9692
imp 9693 76
imp 9694 76
imp 3487 9695
imp 9696 76
imp 9697 76
all 9698
imp 9699 76
imp 9700 76
all 9701
imp 9702 76
imp 9703 76
all 9704
imp 9705 76
imp 9706 76
all 9707
imp 9708 76
imp 9709 76
all 9710
imp 9711 76
imp 9712 711
imp 9713 76
imp 9714 76
imp 296 9715
imp 9716 76
imp 9717 76
all 9718
imp 9719 76
imp 9720 76
all 9721
imp 9722 76
imp 5069 9723
all 9724
imp 9725 76
imp 5065 9726
imp 9727 76
imp 9728 76
imp 332 9729
imp 9730 76
imp 9731 76
all 9732
imp 9733 76
imp 9734 76
all 9735
imp 9736 76
= 1073 424
imp 9738 76
all 9739
imp 9740 76
imp 9741 496
= 6777 782
imp 9743 76
all 9744
imp 9745 76
= 6782 544
imp 1117 6810
imp 9748 76
imp 9749 76
imp 9747 9750
imp 9751 76
imp 9752 76
all 9753
imp 9754 76
imp 9755 76
all 9756
imp 9757 76
imp 9758 76
all 9759
imp 9760 76
imp 9761 76
all 9762
imp 9763 76
imp 9746 9764
imp 9765 76
imp 9742 9766
imp 9767 76
* 425 395
s 9769
= 7 9770
imp 9771 76
all 9772
imp 9773 76
* 1 9770
+ 9775 5
= 544 9776
imp 9777 76
all 9778
imp 9779 76
imp 9780 76
imp 9774 9781
imp 9782 76
imp 9783 663
imp 9784 76
imp 9785 76
imp 9768 9786
imp 9787 76
imp 9788 76
imp 489 9789
imp 9790 76
imp 9791 76
imp 6771 9792
imp 9793 76
imp 9794 76
imp 1072 9795
imp 9796 76
imp 9797 76
all 9798
imp 9799 76
imp 9800 76
all 9801
imp 9802 76
imp 9803 76
all 9804
imp 9805 76
imp 9806 76
all 9807
imp 9808 76
imp 9809 76
all 9810
imp 9811 76
imp 9812 8588
imp 9813 76
imp 9814 76
imp 9737 9815
imp 9816 76
imp 9817 76
all 9818
imp 9819 76
imp 9820 76
all 9821
imp 9822 76
+ 868 1
= 9824 491
imp 9825 76
all 9826
imp 9827 76
imp 9828 496
= 498 867
imp 9830 76
all 9831
imp 9832 76
= 504 1618
= 514 6065
imp 9835 76
all 9836
imp 9837 76
+ 6070 200
= 17 9839
imp 9840 76
all 9841
imp 9842 76
imp 9843 76
imp 9838 9844
imp 9845 76
imp 9846 76
imp 6063 9847
imp 9848 76
imp 9849 76
imp 363 9850
imp 9851 76
imp 9852 76
all 9853
imp 9854 76
imp 9855 76
all 9856
imp 9857 76
imp 9858 623
imp 9859 76
imp 9860 76
imp 9834 9861
imp 9862 76
imp 9863 76
all 9864
imp 9865 76
imp 9866 76
all 9867
imp 9868 76
imp 9869 76
all 9870
imp 9871 76
imp 9872 76
all 9873
imp 9874 76
imp 9833 9875
imp 9876 76
imp 9829 9877
imp 9878 76
imp 9879 3963
imp 9880 76
imp 9881 76
imp 489 9882
imp 9883 76
imp 9884 76
imp 465 9885
imp 9886 76
imp 9887 76
imp 3876 9888
imp 9889 76
imp 9890 76
all 9891
imp 9892 76
imp 9893 76
all 9894
imp 9895 76
imp 9896 76
all 9897
imp 9898 76
imp 9899 76
all 9900
imp 9901 76
imp 9902 76
all 9903
imp 9904 76
imp 9905 711
imp 9906 76
imp 9907 76
imp 296 9908
imp 9909 76
imp 9910 76
all 9911
imp 9912 76
imp 9913 76
all 9914
imp 9915 76
imp 5708 9916
all 9917
imp 9918 76
imp 5704 9919
imp 9920 76
imp 9921 76
imp 332 9922
imp 9923 76
imp 9924 76
all 9925
imp 9926 76
imp 9927 76
all 9928
imp 9929 76
+ 553 1
= 9931 782
imp 9932 76
all 9933
imp 9934 76
imp 9935 496
= 5291 552
imp 9937 76
all 9938
imp 9939 76
= 5296 364
= 514 3063
imp 9942 76
all 9943
imp 9944 76
+ 3068 200
= 17 9946
imp 9947 76
all 9948
imp 9949 76
imp 9950 76
imp 9945 9951
imp 9952 76
imp 9953 76
imp 3061 9954
imp 9955 76
imp 9956 76
imp 363 9957
imp 9958 76
imp 9959 76
all 9960
imp 9961 76
imp 9962 76
all 9963
imp 9964 76
imp 9965 6914
imp 9966 76
imp 9967 76
imp 9941 9968
imp 9969 76
imp 9970 76
all 9971
imp 9972 76
imp 9973 76
all 9974
imp 9975 76
imp 9976 76
all 9977
imp 9978 76
imp 9979 76
all 9980
imp 9981 76
imp 9940 9982
imp 9983 76
imp 9936 9984
imp 9985 76
* 783 544
s 9987
= 7 9988
imp 9989 76
all 9990
imp 9991 76
* 1 9988
+ 9993 5
= 364 9994
imp 9995 76
all 9996
imp 9997 76
imp 9998 76
imp 9992 9999
imp 10000 76
imp 10001 663
imp 10002 76
imp 10003 76
imp 9986 10004
imp 10005 76
imp 10006 76
imp 489 10007
imp 10008 76
imp 10009 76
imp 6910 10010
imp 10011 76
imp 10012 76
imp 4048 10013
imp 10014 76
imp 10015 76
all 10016
imp 10017 76
imp 10018 76
all 10019
imp 10020 76
imp 10021 76
all 10022
imp 10023 76
imp 10024 76
all 10025
imp 10026 76
imp 10027 76
all 10028
imp 10029 76
imp 10030 8738
imp 10031 76
imp 10032 76
imp 9930 10033
imp 10034 76
imp 10035 76
all 10036
imp 10037 76
imp 10038 76
all 10039
imp 10040 76
imp 8761 9726
imp 10042 76
imp 10043 76
imp 332 10044
imp 10045 76
imp 10046 76
all 10047
imp 10048 76
imp 10049 76
all 10050
imp 10051 76
imp 9812 8774
imp 10053 76
imp 10054 76
imp 10052 10055
imp 10056 76
imp 10057 76
all 10058
imp 10059 76
spec 10039 5 3297
spec 10058 1 3297
imp 9289 8818
imp 10063 76
imp 10064 76
imp 8810 10065
imp 10066 76
imp 10067 76
all 10068
imp 10069 76
imp 10070 76
all 10071
imp 10072 76
imp 3463 10073
all 10074
imp 10075 76
imp 8803 10076
imp 10077 76
imp 10078 76
imp 8791 10079
imp 10080 76
imp 10081 76
all 10082
imp 10083 76
spec 9530 99 3297
imp 1358 8887
imp 10086 76
imp 10087 76
imp 8871 10088
imp 10089 76
imp 10090 76
all 10091
imp 10092 76
imp 10093 76
all 10094
imp 10095 76
imp 1223 10096
all 10097
imp 10098 76
imp 8440 10099
imp 10100 76
imp 10101 76
imp 8856 10102
imp 10103 76
spec 10082 17 3297
imp 9289 8940
imp 10106 76
imp 10107 76
imp 8924 10108
imp 10109 76
imp 10110 76
all 10111
imp 10112 76
imp 10113 76
all 10114
imp 10115 76
imp 5411 10116
spec 10117 1 3297
mp 3741 10118 8981
intro 10119
gen 10120
mp 10098 8909 10121
intro 10122
mp 10101 8908 10123
intro 10124
mp 10104 10105 10125
intro 10126
mp 10084 10085 10127
intro 10128
mp 9532 3297 10129
mp 9607 3297 3297
mp 5380 10131 9101
intro 10132
mp 9609 10130 10133
intro 10134
mp 9612 10062 10135
intro 10136
mp 10060 10061 10137
intro 10138
intro 10139
mp 9619 3297 9113
intro 10141
dne 10142
mp 8455 10140 10143
intro 10144
intro 10131
intro 10146
mp 9619 3297 10147
intro 10148
dne 10149
mp 9607 10145 10150
intro 10151
mp 9620 3297 3297
intro 10153
intro 10154
mp 9622 3297 10155
intro 10156
dne 10157
mp 9620 10152 10158
intro 10159
mp 9622 3297 9135
intro 10161
dne 10162
mp 8440 10160 10163
intro 10164
mp 9623 10165 3297
mp 10041 3297 10166
intro 10167
gen 10168
mp 9625 3297 10169
intro 10170
dne 10171
mp 9823 3297 10172
intro 10173
gen 10174
mp 9628 9630 10175
intro 10176
dne 10177
intro 10178
mp 1195 3297 3297
intro 10180
intro 10181
mp 1197 3297 10182
intro 10183
dne 10184
mp 1195 10179 10185
intro 10186
mp 1197 3297 9165
intro 10188
dne 10189
mp 1034 10187 10190
intro 10191
mp 1198 3297 3297
intro 10193
intro 10194
mp 1200 3297 10195
intro 10196
dne 10197
mp 1198 10192 10198
intro 10199
mp 1200 3297 9181
intro 10201
dne 10202
mp 332 10200 10203
intro 10204
mp 1201 10205 3297
mp 9618 3297 10206
intro 10207
gen 10208
mp 1203 3297 10209
intro 10210
dne 10211
mp 9425 3297 10212
intro 10213
gen 10214
mp 1206 3297 10215
intro 10216
dne 10217
intro 10218
gen 10219
gen 10220
gen 10221
gen 10222
gen 10223
gen 10224
mp 1565 9207 10225
intro 10226
* 316 17
s 10228
= 199 10229
imp 10230 76
all 10231
imp 10232 76
* 1 10229
+ 10234 114
= 99 10235
imp 10236 76
all 10237
imp 10238 76
imp 10239 76
imp 10233 10240
imp 10241 76
= 7 10229
imp 10243 76
all 10244
imp 10245 76
+ 10234 5
= 99 10247
imp 10248 76
all 10249
imp 10250 76
imp 10251 76
imp 10246 10252
imp 10253 76
= 99 1
imp 10254 10255
imp 10242 10256
= 147 8843
imp 10258 76
all 10259
imp 10260 76
+ 8848 17
= 114 10262
imp 10263 76
all 10264
imp 10265 76
imp 10266 76
imp 10261 10267
imp 10268 76
= 7 8843
imp 10270 76
all 10271
imp 10272 76
+ 8848 5
= 114 10274
imp 10275 76
all 10276
imp 10277 76
imp 10278 76
imp 10273 10279
imp 10280 76
imp 10281 91
imp 10269 10282
all 10283
= 433 289
imp 10285 76
all 10286
imp 10287 76
imp 10288 76
imp 287 10289
imp 10290 76
= 433 301
imp 10292 76
all 10293
imp 10294 76
imp 10295 76
imp 300 10296
imp 10297 76
imp 10298 91
imp 10291 10299
all 10300
all 10301
all 10302
spec 314 5 3297
spec 10303 1 10304
spec 312 0 10305
spec 10284 17 10306
spec 10257 0 10307
mp 345 10308 3297
mp 332 10309 3297
intro 10310
mp 1001 3297 3297
intro 10312
intro 10313
mp 1003 3297 10314
intro 10315
dne 10316
mp 1001 10311 10317
intro 10318
mp 345 3297 3297
intro 10320
intro 10321
mp 1003 3297 10322
intro 10323
dne 10324
mp 345 10319 10325
intro 10326
mp 1004 3297 3297
intro 10328
intro 10329
mp 1006 3297 10330
intro 10331
dne 10332
mp 1004 10327 10333
intro 10334
mp 1006 3297 9181
intro 10336
dne 10337
mp 332 10335 10338
intro 10339
mp 1007 10340 3297
mp 467 3297 10341
intro 10342
gen 10343
mp 1009 3297 10344
intro 10345
dne 10346
mp 496 3297 10347
intro 10348
gen 10349
mp 1012 3297 10350
intro 10351
dne 10352
intro 10353
gen 10354
gen 10355
gen 10356
gen 10357
mp 1018 10227 10358
intro 10359
mp 724 3297 3297
intro 10361
intro 10362
mp 726 3297 10363
intro 10364
dne 10365
mp 724 10311 10366
intro 10367
mp 726 3297 10322
intro 10369
dne 10370
mp 345 10368 10371
intro 10372
mp 727 3297 3297
intro 10374
intro 10375
mp 729 3297 10376
intro 10377
dne 10378
mp 727 10373 10379
intro 10380
mp 729 3297 9181
intro 10382
dne 10383
mp 332 10381 10384
intro 10385
mp 730 10386 3297
mp 467 3297 10387
intro 10388
gen 10389
mp 732 3297 10390
intro 10391
dne 10392
mp 496 3297 10393
intro 10394
gen 10395
mp 735 3297 10396
intro 10397
dne 10398
intro 10399
gen 10400
gen 10401
gen 10402
gen 10403
gen 10404
mp 742 10360 10405
intro 10406
* 283 1
+ 10408 5
= 10409 200
imp 10410 76
all 10411
imp 10412 76
imp 10413 76
imp 300 10414
imp 10415 76
+ 10408 17
= 10417 200
imp 10418 76
all 10419
imp 10420 76
imp 10421 76
imp 287 10422
imp 10423 76
* 198 200
s 10425
= 333 10426
imp 10427 76
all 10428
imp 10429 76
* 10426 1
+ 10431 99
= 10432 433
imp 10433 76
all 10434
imp 10435 76
imp 10436 76
imp 10430 10437
imp 10438 76
= 7 10426
imp 10440 76
all 10441
imp 10442 76
+ 10431 5
= 10444 433
imp 10445 76
all 10446
imp 10447 76
imp 10448 76
imp 10443 10449
imp 10450 76
= 17 1
imp 10451 10452
imp 10439 10453
* 201 433
s 10455
= 147 10456
imp 10457 76
all 10458
imp 10459 76
* 10456 1
+ 10461 17
= 10462 392
imp 10463 76
all 10464
imp 10465 76
imp 10466 76
imp 10460 10467
imp 10468 76
= 7 10456
imp 10470 76
all 10471
imp 10472 76
+ 10461 5
= 10474 392
imp 10475 76
all 10476
imp 10477 76
imp 10478 76
imp 10473 10479
imp 10480 76
imp 10481 91
imp 10469 10482
all 10483
= 227 491
imp 10485 76
all 10486
imp 10487 76
imp 10488 76
imp 225 10489
imp 10490 76
= 239 491
imp 10492 76
all 10493
imp 10494 76
imp 10495 76
imp 238 10496
imp 10497 76
imp 10498 91
imp 10491 10499
all 10500
all 10501
spec 251 114 3297
spec 10502 253 10503
spec 10484 5 10504
spec 10454 1 10505
* 1 10426
+ 10507 5
= 433 10508
imp 10509 76
all 10510
imp 10511 76
imp 10512 76
imp 10443 10513
imp 10514 76
imp 10515 10451
* 146 433
s 10517
= 7 10518
imp 10519 76
all 10520
imp 10521 76
* 1 10518
+ 10523 5
= 392 10524
imp 10525 76
all 10526
imp 10527 76
imp 10528 76
imp 10522 10529
imp 10530 76
* 10518 1
+ 10532 5
= 10533 392
imp 10534 76
all 10535
imp 10536 76
imp 10537 76
imp 10522 10538
imp 10539 76
imp 10531 10540
all 10541
= 491 260
imp 10543 76
all 10544
imp 10545 76
imp 10546 76
imp 258 10547
imp 10548 76
= 269 491
imp 10550 76
all 10551
imp 10552 76
imp 10553 76
imp 258 10554
imp 10555 76
imp 10549 10556
all 10557
all 10558
spec 280 114 3297
spec 10559 99 10560
spec 10542 17 10561
spec 10516 5 10562
mp 296 10563 3297
mp 10424 10506 10564
spec 10516 1 10562
mp 308 10566 3297
mp 10416 10565 10567
intro 10568
intro 10569
gen 10570
gen 10571
gen 10572
gen 10573
gen 10574
mp 315 10407 10575
intro 10576
mp 258 3297 3297
intro 10578
intro 10579
mp 266 3297 10580
intro 10581
dne 10582
mp 258 3297 10583
mp 264 3297 3297
intro 10585
intro 10586
mp 266 3297 10587
intro 10588
dne 10589
spec 10419 1 3297
* 283 5
+ 10592 17
= 10593 1
subst 6594 114 260 3297 6596
= 10593 42
= 10408 288
spec 59 254 3297
spec 10597 1 10598
refl 269
law 10600
subst 10596 268 259 10599 10601
subst 10594 260 114 10595 10602
mp 270 10591 10603
intro 10604
mp 10421 3297 10605
intro 10606
gen 10607
mp 263 10590 10608
intro 10609
dne 10610
mp 273 10584 10611
intro 10612
intro 10613
gen 10614
gen 10615
gen 10616
gen 10617
mp 281 10577 10618
intro 10619
imp 211 76
all 10621
= 99 17
+ 206 17
= 207 10624
+ 1 99
= 6724 10626
= 114 99
imp 10627 10628
+ 1 200
= 10630 13
= 200 5
imp 10631 10632
all 10633
spec 46 99 3297
spec 10634 17 10635
spec 10629 206 10636
* 201 17
+ 10638 114
= 10639 1
= 433 1
* 201 1
+ 10642 99
+ 10638 99
= 10643 10644
= 8 99
imp 10646 76
all 10647
imp 10648 76
imp 10649 10452
imp 108 10650
spec 189 5 3297
spec 10651 1 10652
= 333 201
imp 10654 76
all 10655
imp 10656 76
= 199 434
imp 10658 76
all 10659
imp 10660 76
+ 2244 99
= 10662 433
+ 10642 114
= 10664 433
imp 10665 174
imp 10663 10666
imp 10661 10667
= 514 393
imp 10669 76
all 10670
imp 10671 76
+ 588 114
= 10673 392
* 434 1
+ 10675 200
= 10676 392
imp 10677 174
imp 10674 10678
imp 10672 10679
all 10680
= 435 645
imp 10682 76
all 10683
imp 10684 76
+ 3445 200
= 10686 491
* 393 1
+ 10688 17
= 10689 491
imp 10690 174
imp 10687 10691
imp 10685 10692
all 10693
all 10694
= 199 1501
imp 10696 76
all 10697
imp 10698 76
+ 3824 99
= 10700 844
* 645 1
+ 10702 17
= 10703 844
imp 10704 174
imp 10701 10705
imp 10699 10706
all 10707
all 10708
all 10709
= 207 436
= 210 436
imp 10712 174
imp 10711 10713
imp 205 10714
all 10715
all 10716
all 10717
all 10718
spec 219 200 3297
spec 10719 114 10720
spec 10710 17 10721
spec 10695 99 10722
spec 10681 1 10723
spec 10668 5 10724
mp 10657 10725 3297
mp 211 10726 3297
mp 208 10727 3297
mp 95 10653 10728
= 514 434
imp 10730 76
all 10731
imp 10732 76
= 10639 433
= 10643 433
imp 10735 10649
imp 10734 10736
imp 10733 10737
= 435 393
imp 10739 76
all 10740
imp 10741 76
+ 588 200
= 10743 392
+ 10675 114
= 10745 392
imp 10746 174
imp 10744 10747
imp 10742 10748
all 10749
= 394 645
imp 10751 76
all 10752
imp 10753 76
+ 3445 433
= 10755 491
imp 10756 10691
imp 10754 10757
all 10758
all 10759
spec 10710 99 10721
spec 10760 17 10761
spec 10750 5 10762
spec 10738 1 10763
mp 205 10764 3297
mp 208 10765 3297
mp 211 10766 3297
mp 174 10729 10767
subst 3039 5 1 10768 3305
subst 3309 1 5 10769 3424
refl 10624
law 10771
subst 10645 5 1 10770 10772
= 1 10662
refl 210
law 10775
subst 10774 210 200 3297 10776
subst 10641 210 10624 10773 10777
subst 10640 200 10624 10778 3297
mp 10625 10637 10779
mp 10623 3297 10780
intro 10781
gen 10782
mp 10622 3297 10783
intro 10784
dne 10785
mp 37 3297 10786
intro 10787
gen 10788
mp 230 3297 10789
intro 10790
dne 10791
intro 10792
mp 243 3297 3297
intro 10794
intro 10795
mp 245 3297 10796
intro 10797
dne 10798
mp 243 10793 10799
intro 10800
mp 238 3297 3297
intro 10802
intro 10803
mp 245 3297 10804
intro 10805
dne 10806
mp 238 10801 10807
intro 10808
mp 246 10809 3297
intro 10810
mp 231 3297 3297
intro 10812
intro 10813
mp 233 3297 10814
intro 10815
dne 10816
mp 231 10811 10817
intro 10818
mp 225 3297 3297
intro 10820
intro 10821
mp 233 3297 10822
intro 10823
dne 10824
mp 225 10819 10825
intro 10826
mp 234 10827 3297
intro 10828
intro 10829
gen 10830
gen 10831
gen 10832
gen 10833
mp 252 10620 10834
intro 10835
s 10639
+ 10837 1
= 10838 10639
imp 10839 76
all 10840
imp 10841 76
spec 159 207 3297
+ 10662 1
= 10844 10639
imp 10845 76
all 10846
imp 10847 76
= 10838 10662
imp 10849 76
all 10850
imp 10851 76
+ 8426 200
s 10853
+ 10854 1
* 434 17
+ 10856 114
= 10855 10857
imp 10858 76
all 10859
imp 10860 76
+ 10857 1
= 10862 5
imp 10863 76
all 10864
imp 10865 76
= 10855 5
imp 10867 76
all 10868
imp 10869 76
imp 10866 10870
imp 10861 10871
* 393 114
+ 10873 433
s 10874
+ 10875 1
= 10876 17
imp 10877 76
all 10878
imp 10879 76
= 10876 5
imp 10881 76
all 10882
imp 10883 76
imp 95 10884
imp 10880 10885
all 10886
s 207
spec 112 10888 3297
spec 10887 210 10889
spec 10872 207 10890
+ 10638 201
+ 10892 1
= 10893 10662
imp 10894 76
all 10895
imp 10896 76
= 10838 10892
imp 10898 76
all 10899
imp 10900 76
+ 8426 434
= 10855 10902
imp 10903 76
all 10904
imp 10905 76
+ 10902 1
= 10907 5
imp 10908 76
all 10909
imp 10910 76
imp 10911 10870
imp 10906 10912
+ 206 198
spec 10887 10914 10889
spec 10913 210 10915
+ 10638 198
+ 10917 1
= 10918 10892
imp 10919 76
all 10920
imp 10921 76
= 10838 10917
imp 10923 76
all 10924
imp 10925 76
+ 8426 201
= 10855 10927
imp 10928 76
all 10929
imp 10930 76
+ 10927 1
= 10932 5
imp 10933 76
all 10934
imp 10935 76
imp 10936 10870
imp 10931 10937
+ 206 221
spec 10887 10939 10889
spec 10938 10914 10940
= 10888 10939
= 10837 1
imp 10943 10870
spec 97 10888 3297
spec 10944 10939 10945
= 1 10917
addS 206 99
law 10948
refl 10939
law 10950
subst 10947 10939 10888 10949 10951
mp 10942 10946 10952
mp 10926 10941 10953
+ 10638 1
= 10955 10638
imp 10956 76
all 10957
imp 10958 76
+ 8426 1
= 10960 8426
imp 10961 76
all 10962
imp 10963 76
+ 8426 5
= 10932 10965
imp 10966 76
all 10967
imp 10968 76
imp 7962 10969
imp 10964 10970
+ 10873 1
= 10972 10873
imp 10973 76
all 10974
imp 10975 76
+ 10873 17
+ 10977 1
+ 10873 5
= 10978 10979
imp 10980 76
all 10981
imp 10982 76
imp 95 10983
imp 10976 10984
all 10985
* 645 200
+ 10987 1
= 10988 99
imp 10989 76
all 10990
imp 10991 76
+ 10987 17
+ 10993 1
= 10994 122
imp 10995 76
all 10996
imp 10997 76
imp 95 10998
imp 10992 10999
all 11000
all 11001
spec 131 206 3297
spec 11002 206 11003
spec 10986 221 11004
spec 10971 198 11005
spec 79 206 3297
mp 10959 11006 11007
mp 205 11008 3297
mp 10922 10954 11009
mp 10901 10916 11010
+ 2244 1
= 11012 10662
imp 11013 76
all 11014
imp 11015 76
= 10893 2244
imp 11017 76
all 11018
imp 11019 76
= 10907 10856
imp 11021 76
all 11022
imp 11023 76
+ 10856 1
= 11025 5
imp 11026 76
all 11027
imp 11028 76
imp 11029 10911
imp 11024 11030
+ 10873 393
+ 11032 1
= 11033 17
imp 11034 76
all 11035
imp 11036 76
= 11033 5
imp 11038 76
all 11039
imp 11040 76
imp 95 11041
imp 11037 11042
all 11043
spec 112 10914 3297
spec 11044 209 11045
spec 11031 210 11046
* 201 146
+ 11048 1
= 11049 2244
imp 11050 76
all 11051
imp 11052 76
= 10893 11048
imp 11054 76
all 11055
imp 11056 76
* 434 221
= 10907 11058
imp 11059 76
all 11060
imp 11061 76
+ 11058 1
= 11063 5
imp 11064 76
all 11065
imp 11066 76
imp 11067 10911
imp 11062 11068
* 198 6
spec 11044 11070 11045
spec 11069 209 11071
= 10914 11070
= 10892 1
imp 11074 10911
spec 97 10914 3297
spec 11075 11070 11076
= 1 11048
mulS 198 5
law 11079
refl 11070
law 11081
subst 11078 11070 10914 11080 11082
mp 11073 11077 11083
mp 11057 11072 11084
= 514 201
imp 11086 76
all 11087
imp 11088 76
= 435 434
imp 11090 76
all 11091
imp 11092 76
= 11063 588
imp 11094 76
all 11095
imp 11096 76
imp 8972 11097
imp 11093 11098
* 393 17
+ 11100 1
= 11101 3445
imp 11102 76
all 11103
imp 11104 76
imp 95 11105
imp 6881 11106
all 11107
= 6882 99
imp 11109 76
all 11110
imp 11111 76
* 645 17
+ 11113 1
= 11114 135
imp 11115 76
all 11116
imp 11117 76
imp 95 11118
imp 11112 11119
all 11120
all 11121
spec 144 198 3297
spec 11122 198 11123
spec 11108 6 11124
spec 11099 1 11125
spec 79 198 3297
mp 11089 11126 11127
mp 182 11128 3297
mp 11053 11085 11129
mp 11020 11047 11130
= 210 210
spec 11014 17 3297
mp 11132 11133 10776
intro 11134
mp 11016 11131 11135
mp 10897 11011 11136
mp 10852 10891 11137
= 210 207
= 10662 1
imp 11140 10866
spec 97 210 3297
spec 11141 207 11142
= 1 10639
refl 207
law 11145
subst 11144 207 200 3297 11146
subst 11140 200 207 11147 3297
mp 11139 11143 11148
mp 10848 11138 11149
mp 10842 10843 11150
intro 11151
imp 174 76
spec 196 1 3297
spec 195 5 11154
mp 11153 11155 3297
mp 182 11152 11156
intro 11157
dne 11158
intro 11159
intro 11160
intro 11161
gen 11162
gen 11163
gen 11164
gen 11165
gen 11166
gen 11167
mp 220 10836 11168
intro 11169
imp 3309 76
spec 185 1 3297
spec 184 5 11172
imp 108 76
imp 11174 10649
spec 176 5 3297
spec 11175 1 11176
mp 170 11177 3297
mp 174 11173 11178
imp 10452 108
spec 97 5 3297
spec 11180 1 11181
subst 3309 1 5 3297 3424
mp 91 11182 11183
mp 95 3297 11184
intro 11185
mp 11171 11179 11186
intro 11187
gen 11188
gen 11189
mp 197 11170 11190
intro 11191
= 147 17
imp 11193 76
all 11194
imp 11195 76
spec 159 5 3297
= 199 17
imp 11198 76
all 11199
imp 11200 76
imp 95 7952
imp 11201 11202
all 11203
spec 112 6 3297
spec 11204 1 11205
spec 8974 5 11206
imp 10452 76
imp 11208 8972
imp 108 11209
spec 185 5 3297
spec 11210 1 11211
mp 95 11212 3297
mp 178 11213 3297
mp 182 11207 11214
mp 174 11215 3297
mp 11196 11197 11216
intro 11217
dne 11218
intro 11219
intro 11220
gen 11221
gen 11222
mp 190 11192 11223
intro 11224
spec 168 1 3297
mp 162 11226 3297
= 199 99
imp 11228 76
all 11229
imp 11230 76
spec 11229 1 3297
+ 198 5
= 11233 1
= 1 99
= 1 120
refl 122
law 11237
subst 11236 122 17 3297 11238
refl 17
law 11240
subst 11235 17 122 11239 11241
= 11233 115
subst 3039 5 163 3297 3305
+ 316 10626
+ 99 163
+ 114 6
= 1 11247
= 11247 1
+ 99 317
+ 316 5
+ 114 11251
= 11252 1
+ 316 100
+ 316 6715
= 11255 317
spec 6725 1 6726
refl 11254
law 11258
subst 11256 100 10626 11257 11259
+ 114 317
+ 316 115
= 11261 11262
+ 200 8
+ 200 1
+ 5 11265
= 11264 11266
all 11267
spec 34 99 3297
spec 11268 316 11269
spec 11263 1 11270
subst 11253 11254 11245 11260 11271
= 11247 115
= 6 1
+ 1 316
spec 15 1 3297
spec 14 316 11276
+ 5 316
= 1 11278
= 11278 1
+ 1 0
s 11281
+ 5 0
s 11283
= 11284 163
add0 1
law 11286
refl 11282
law 11288
subst 11285 11281 1 11287 11289
addS 1 0
law 11291
subst 11280 11282 163 11290 11292
refl 11275
law 11294
subst 11279 11275 163 11293 11295
subst 11274 11275 317 11277 11296
refl 11246
law 11298
subst 11273 163 317 11297 11299
subst 11249 11250 11245 11272 11300
subst 11248 11246 11245 11301 11299
+ 316 99
+ 11303 1
+ 316 114
+ 11305 5
= 11306 1
+ 11305 1
= 11308 11262
+ 11251 1
+ 316 8
= 11310 11311
all 11312
spec 23 316 3297
spec 11313 99 11314
spec 11309 1 11315
subst 11307 11254 11245 11260 11316
= 11233 13
= 198 1
+ 99 316
spec 6725 316 6726
+ 114 316
= 1 11322
= 11322 1
+ 99 0
s 11325
+ 114 0
s 11327
= 11328 163
add0 99
law 11330
refl 11326
law 11332
subst 11329 11325 99 11331 11333
addS 99 0
law 11335
subst 11324 11326 221 11334 11336
refl 11320
law 11338
subst 11323 11320 221 11337 11339
subst 11319 11320 11303 11321 11340
refl 333
law 11342
subst 11318 221 11303 11341 11343
subst 11234 11304 11245 11317 11344
subst 11234 11245 11246 11302 11345
subst 11243 163 5 11244 11346
subst 11234 122 17 11242 11347
mp 8965 11232 11348
intro 11349
mp 11231 3297 11350
intro 11351
gen 11352
mp 166 11227 11353
intro 11354
dne 11355
mp 8968 3297 11356
intro 11357
= 99 100
subst 3309 1 0 3297 3424
= 1 11325
+ 17 0
add0 17
law 11363
refl 11362
law 11365
subst 11361 11362 17 11364 11366
subst 11359 0 1 11360 11367
subst 10255 25 5 3297 11368
mp 37 3297 11369
intro 11370
dne 11371
mp 8968 3297 11372
intro 11373
mp 162 11358 11374
intro 11375
dne 11376
mp 8968 3297 11377
intro 11378
gen 11379
mp 94 3297 11380
intro 11381
dne 11382
intro 11383
intro 11384
gen 11385
gen 11386
mp 186 11225 11387
intro 11388
imp 182 76
= 8 146
imp 11391 76
all 11392
imp 11393 76
imp 11390 11394
all 11395
imp 176 11396
all 11397
imp 84 76
= 8 0
imp 11400 76
all 11401
imp 11402 76
imp 11399 11403
all 11404
ind 176
spec 84 1 3297
mp 84 3297 11407
intro 11408
dne 11409
intro 11410
gen 11411
mp 11405 11406 11412
= 25 221
imp 11414 76
all 11415
imp 11416 76
= 8 198
imp 11418 76
all 11419
imp 11420 76
spec 153 1 3297
spec 152 17 11422
= 115 5
imp 11424 76
all 11425
imp 11426 76
imp 11427 76
= 8 114
imp 11429 76
all 11430
imp 11431 76
imp 11428 11432
spec 11433 1 3297
= 199 6
imp 11435 76
all 11436
imp 11437 76
imp 11427 11438
spec 153 17 3297
spec 11439 1 11440
mp 108 11441 3297
subst 7952 163 5 11244 11442
mp 8968 3297 11443
intro 11444
mp 11174 11434 11445
mp 10649 11423 11446
subst 11421 163 5 11244 11447
mp 11417 3297 11448
intro 11449
gen 11450
mp 166 11227 11451
intro 11452
dne 11453
mp 11394 3297 11454
intro 11455
= 8 221
imp 11457 76
all 11458
imp 11459 76
spec 84 6 3297
subst 11460 0 1 11360 11461
mp 11394 3297 11462
intro 11463
mp 162 11456 11464
intro 11465
dne 11466
intro 11467
gen 11468
intro 11469
gen 11470
mp 11398 11413 11471
mp 177 11389 11472
intro 11473
= 163 0
imp 11475 76
= 6 163
imp 11477 76
all 11478
imp 11479 76
imp 11476 11480
imp 168 11481
all 11482
= 0 0
imp 11484 76
= 0 163
imp 11486 76
all 11487
imp 11488 76
imp 11485 11489
ind 168
refl 0
law 11492
mp 11484 3297 11493
intro 11494
dne 11495
intro 11496
mp 11490 11491 11497
= 163 163
spec 11478 1 3297
refl 163
law 11501
mp 11499 11500 11502
intro 11503
intro 11504
intro 11505
gen 11506
mp 11483 11498 11507
mp 169 11474 11508
intro 11509
nz 1
law 11511
+ 5 163
= 11513 11283
+ 1 6
= 11515 11281
= 6 0
imp 11516 11517
+ 1 146
= 11519 13
= 146 5
imp 11520 11521
all 11522
spec 46 163 3297
spec 11523 0 11524
spec 11518 5 11525
+ 17 6
= 11527 1
+ 146 5
= 11529 1
= 1 11362
add0 5
law 11532
refl 11283
law 11534
subst 11531 11283 5 11533 11535
subst 11530 5 11283 11536 3297
+ 316 13
= 1 11529
+ 316 17
+ 11540 5
= 11541 1
+ 316 18
= 11543 317
refl 11311
law 11545
subst 11544 8 13 6657 11546
+ 11540 1
+ 316 25
= 11548 11549
spec 11313 5 11314
spec 11550 1 11551
subst 11542 11311 11538 11547 11552
= 11529 13
= 146 1
spec 6655 316 6656
+ 17 316
= 1 11557
= 11557 1
s 11362
= 11560 163
refl 11284
law 11562
subst 11561 11283 5 11533 11563
addS 5 0
law 11565
subst 11559 11284 6 11564 11566
refl 11278
law 11568
subst 11558 11278 6 11567 11569
subst 11555 11278 11251 11556 11570
refl 7
law 11572
subst 11554 6 11251 11571 11573
subst 11530 11310 11538 11553 11574
subst 11539 7 11538 11575 11573
+ 5 317
+ 17 11251
= 11578 1
+ 17 317
= 11580 11549
+ 99 8
+ 5 100
= 11582 11583
all 11584
spec 34 5 3297
spec 11585 316 11586
spec 11581 1 11587
subst 11579 11311 11538 11547 11588
= 11527 25
refl 11513
law 11591
subst 11590 163 317 11297 11592
subst 11528 11577 11538 11589 11593
subst 11528 11538 7 11576 11594
subst 11528 7 11283 11537 11595
mp 11514 11526 11596
mp 11475 11512 11597
mp 76 3297 11598
intro 11599
gen 11600
mp 157 3297 11601
intro 11602
dne 11603
intro 11604
gen 11605
mp 160 11510 11606
intro 11607
= 333 146
imp 11609 76
all 11610
imp 11611 76
spec 11610 1 3297
+ 221 5
= 11614 163
= 1 122
refl 25
law 11617
subst 11616 25 5 3297 11618
subst 3039 5 25 11619 3305
= 11614 1
+ 316 42
s 25
s 122
= 1 11624
= 11624 1
+ 42 316
+ 5 99
+ 11628 316
= 11629 1
+ 1 11540
= 11577 11311
spec 34 1 3297
spec 33 316 11633
spec 11632 17 11634
+ 1 11557
+ 5 11320
= 11637 8
= 100 10626
spec 15 17 3297
spec 11639 316 11640
refl 11636
law 11642
subst 11638 11557 11540 11641 11643
+ 11628 1
= 11645 11583
spec 23 1 3297
spec 22 17 11647
spec 11646 316 11648
subst 11630 11636 11631 11644 11649
subst 11630 11631 11622 11635 11650
s 42
= 1 11629
+ 42 0
s 11654
+ 11628 0
s 11656
= 11657 163
add0 42
law 11659
refl 11655
law 11661
subst 11658 11654 42 11660 11662
addS 42 0
law 11664
subst 11630 11655 11652 11663 11665
refl 11627
law 11667
subst 11653 11627 11652 11666 11668
= 11624 163
spec 11639 1 11640
refl 11623
law 11672
subst 11670 25 42 11671 11673
subst 11626 11652 11627 11669 11674
subst 11626 11627 11622 11651 11675
subst 11625 11623 11622 11676 11673
+ 11303 5
= 11678 1
+ 316 122
= 11680 317
refl 11549
law 11682
subst 11681 25 42 11671 11683
= 11304 11254
spec 11313 17 11314
spec 11685 1 11686
subst 11679 11549 11622 11684 11687
= 11614 13
= 221 1
= 1 11320
= 11320 1
= 11326 163
refl 11560
law 11694
subst 11693 11362 17 11364 11695
addS 17 0
law 11697
subst 11692 11560 146 11696 11698
refl 11557
law 11700
subst 11691 11557 146 11699 11701
subst 11690 11557 11540 11641 11702
refl 147
law 11704
subst 11689 146 11540 11703 11705
subst 11621 11548 11622 11688 11706
subst 11621 11622 11623 11677 11707
subst 11615 25 5 11620 11708
mp 148 11613 11709
intro 11710
mp 11612 3297 11711
intro 11712
gen 11713
mp 94 3297 11714
intro 11715
dne 11716
intro 11717
gen 11718
gen 11719
mp 154 11608 11720
intro 11721
* 200 99
+ 11723 1
= 11724 133
imp 11725 76
all 11726
imp 11727 76
* 433 114
+ 11729 1
= 11730 11723
imp 11731 76
all 11732
imp 11733 76
+ 2567 2568
+ 11723 11735
= 11736 133
spec 11732 11735 3297
+ 5045 57
+ 11729 11739
= 11740 3036
+ 200 5
+ 433 17
= 1 11743
refl 11742
law 11745
subst 11744 11742 114 3297 11746
subst 6594 114 11742 11747 6596
* 11743 5
+ 5045 11749
+ 11729 11750
* 11743 1
= 11751 11752
= 1 6715
refl 100
law 11755
subst 11754 100 17 3297 11756
subst 11235 17 100 11757 11241
= 11751 1
* 1 200
+ 2567 5048
+ 11760 11761
+ 57 11762
* 11742 100
* 11743 6715
= 1 11765
= 11765 1
+ 5 200
* 11768 10626
+ 17 433
+ 5 114
* 11770 11771
= 11772 1
+ 57 2567
+ 11760 5048
+ 11774 11775
+ 3027 5045
* 5 433
+ 11778 6570
+ 11777 11779
= 11780 1
+ 2567 11775
+ 57 11782
+ 5045 11779
+ 3027 11784
+ 3027 1
= 11785 11786
+ 11778 1
+ 5045 11788
+ 5045 1
+ 11778 11790
= 11789 11791
+ 5048 8
+ 5048 1
+ 5 11794
= 11793 11795
all 11796
spec 34 2567 3297
spec 11797 11760 11798
spec 11792 5048 11799
refl 11783
law 11801
subst 11787 11782 11762 11800 11802
+ 11777 1
+ 3027 11790
= 11804 11805
* 17 99
+ 11807 5
+ 11808 1
+ 11807 8
= 11809 11810
all 11811
spec 23 57 3297
spec 11812 2567 11813
spec 11806 11775 11814
subst 11781 11783 11763 11803 11815
* 5 10626
* 200 10626
+ 11817 11818
* 17 11771
* 433 11771
+ 11820 11821
= 11822 1
+ 11774 11818
+ 11777 11821
= 11825 11804
= 11821 1
+ 2236 11723
* 433 5
+ 11829 11729
= 11830 1
+ 11760 11723
+ 11778 11729
= 11833 11788
* 433 1
* 1 433
= 11835 11836
spec 59 200 3297
spec 11837 99 11838
refl 11832
law 11840
subst 11834 11723 5048 11839 11841
+ 1 11729
= 11830 11843
spec 11837 1 11838
refl 11828
law 11846
subst 11844 2236 11760 11845 11847
subst 11831 11832 11775 11842 11848
* 433 8
+ 11829 11835
= 11850 11851
* 392 8
* 392 5
* 392 1
+ 11854 11855
= 11853 11856
all 11857
spec 67 200 3297
spec 11858 1 11859
spec 11852 99 11860
subst 11827 11828 11775 11849 11861
refl 11824
law 11863
subst 11826 11818 11775 11862 11864
+ 1 11821
= 11822 11866
= 11820 1
+ 52 2567
+ 62 5045
+ 1 5045
= 11870 11871
* 1 17
= 63 11873
spec 59 5 3297
spec 11874 1 11875
refl 11869
law 11877
subst 11872 52 57 11876 11878
* 99 8
+ 135 3028
= 11880 11881
all 11882
spec 67 5 3297
spec 11883 1 11884
spec 65 99 11885
subst 11868 11869 11774 11879 11886
refl 11819
law 11888
subst 11867 11817 11774 11887 11889
subst 11823 11824 11776 11865 11890
* 11770 1
+ 63 11835
= 11892 11893
* 122 1
+ 3028 52
= 11895 11896
all 11897
spec 73 5 3297
spec 11898 200 11899
spec 11894 10626 11900
subst 11773 11819 11776 11891 11901
subst 11773 11776 11763 11816 11902
* 11768 100
* 11770 6715
= 11905 11892
refl 11904
law 11907
subst 11906 100 10626 11257 11908
* 1 6715
= 11765 11910
+ 433 1
+ 1 433
= 11912 11913
spec 15 200 3297
spec 11914 5 11915
refl 11764
law 11917
subst 11911 11742 11768 11916 11918
subst 11767 11904 11769 11909 11919
subst 11767 11769 11763 11903 11920
subst 11766 11764 11763 11921 11918
+ 11760 2567
+ 57 11923
+ 5048 11924
+ 11778 5045
+ 3027 11926
+ 6570 11927
= 11928 1
+ 5048 11923
+ 57 11930
+ 6570 11926
+ 3027 11932
= 11933 11786
= 11932 1
+ 5048 2567
+ 11760 11936
+ 6570 5045
+ 11778 11938
= 11939 11788
+ 6570 1
+ 1 6570
= 11941 11942
spec 15 5048 3297
spec 11943 2567 11944
refl 11937
law 11946
subst 11940 11936 11761 11945 11947
+ 6570 11788
+ 11778 11941
= 11949 11950
+ 6573 8
+ 6573 1
+ 5 11953
= 11952 11954
all 11955
spec 34 5048 3297
spec 11956 11760 11957
spec 11951 2567 11958
subst 11935 11937 11762 11948 11959
refl 11931
law 11961
subst 11934 11930 11762 11960 11962
+ 6570 11786
+ 3027 11941
= 11964 11965
spec 11956 57 11957
spec 11966 11923 11967
subst 11929 11931 11763 11963 11968
* 11742 1
+ 2567 11970
+ 5048 11971
+ 6570 11750
= 11973 11941
= 11750 1
+ 57 11760
+ 2567 11976
+ 3027 11778
+ 5045 11978
= 11979 1
+ 2567 11760
+ 57 11981
+ 5045 11778
+ 3027 11983
= 11984 11786
= 11790 11871
spec 15 2567 3297
spec 11986 11760 11987
refl 11982
law 11989
subst 11985 11981 11923 11988 11990
+ 5045 11786
= 11992 11805
spec 11797 57 11798
spec 11993 11760 11994
subst 11980 11982 11924 11991 11995
= 11750 11790
= 11749 1
* 11768 1
* 11770 5
= 12000 1
+ 52 2236
+ 62 11829
= 12003 1
+ 57 2236
+ 3027 11829
= 12006 11786
refl 12005
law 12008
subst 12007 2236 11760 11845 12009
+ 1 11829
= 12003 12011
refl 12002
law 12013
subst 12012 52 57 11876 12014
subst 12004 12005 11976 12010 12015
spec 11894 1 11900
subst 12001 12002 11976 12016 12017
= 11749 57
refl 11970
law 12020
subst 12019 11742 11768 11916 12021
subst 11998 11999 11976 12018 12022
refl 11971
law 12024
subst 11997 11970 11976 12023 12025
subst 11975 11977 11924 11996 12026
refl 11972
law 12028
subst 11974 11971 11924 12027 12029
+ 1 11750
= 11751 12031
+ 11723 11971
refl 12033
law 12034
subst 12032 11723 5048 11839 12035
subst 11759 11972 11925 12030 12036
subst 11759 11925 11763 11969 12037
subst 11759 11763 11764 11922 12038
subst 11753 100 17 11758 12039
subst 11741 11742 114 11748 12040
mp 11737 11738 12041
intro 12042
mp 11734 3297 12043
intro 12044
gen 12045
mp 103 3297 12046
intro 12047
dne 12048
mp 11728 3297 12049
intro 12050
gen 12051
mp 118 3297 12052
intro 12053
dne 12054
intro 12055
intro 12056
gen 12057
gen 12058
gen 12059
gen 12060
mp 145 11722 12061
intro 12062
+ 200 99
+ 12064 1
= 12065 120
imp 12066 76
all 12067
imp 12068 76
+ 433 114
+ 12070 1
= 12071 12064
imp 12072 76
all 12073
imp 12074 76
+ 12064 8
= 12076 120
spec 12073 8 3297
+ 12070 18
= 12079 10626
+ 11743 1
= 12079 12081
= 12079 1
+ 99 200
+ 5 12084
+ 1 12085
+ 11742 100
+ 11743 6715
= 1 12088
= 12088 1
+ 11768 10626
+ 11770 11771
= 12092 1
+ 1 12084
+ 5 12094
spec 11585 1 11586
spec 32 12084 12096
+ 200 10626
+ 5 12098
+ 433 11771
+ 17 12100
= 12101 25
= 12100 1
+ 1 12064
+ 5 12070
= 12105 8
spec 11914 99 11915
refl 12104
law 12108
subst 12106 12064 12084 12107 12109
+ 433 8
+ 5 11912
= 12111 12112
+ 392 8
+ 5 8954
= 12114 12115
all 12116
spec 34 200 3297
spec 12117 1 12118
spec 12113 99 12119
subst 12103 12104 12094 12110 12120
refl 12099
law 12122
subst 12102 12098 12094 12121 12123
+ 11770 1
+ 17 11912
= 12125 12126
+ 122 1
= 12128 11582
all 12129
spec 23 5 3297
spec 12130 200 12131
spec 12127 10626 12132
subst 12093 12099 12095 12124 12133
subst 12093 12095 12086 12097 12134
+ 11768 100
+ 11770 6715
= 12137 12125
refl 12136
law 12139
subst 12138 100 10626 11257 12140
+ 1 6715
= 12088 12142
refl 12087
law 12144
subst 12143 11742 11768 11916 12145
subst 12090 12136 12091 12141 12146
subst 12090 12091 12086 12135 12147
subst 12089 12087 12086 12148 12145
+ 12084 13
+ 114 433
+ 12151 6616
= 12152 1
+ 1 11768
+ 99 12154
+ 5 11770
+ 114 12156
= 12157 1
+ 99 11768
+ 1 12159
+ 114 11770
+ 5 12161
= 12162 8
+ 114 25
+ 17 115
= 12164 12165
spec 11268 5 11269
spec 12166 200 12167
refl 12160
law 12169
subst 12163 12159 12085 12168 12170
+ 114 8
+ 5 115
= 12172 12173
spec 11268 1 11269
spec 12174 11768 12175
subst 12158 12160 12086 12171 12176
+ 200 13
+ 99 12178
+ 433 6616
+ 114 12180
= 12181 115
= 12180 1
+ 1 11742
+ 5 11743
= 12185 8
refl 12184
law 12187
subst 12186 11742 11768 11916 12188
spec 12113 5 12119
subst 12183 12184 12154 12189 12190
refl 12179
law 12192
subst 12182 12178 12154 12191 12193
+ 12151 1
+ 114 11912
= 12195 12196
+ 11742 1
= 12198 11264
all 12199
spec 23 99 3297
spec 12200 200 12201
spec 12197 13 12202
subst 12153 12179 12155 12194 12203
subst 12153 12155 12086 12177 12204
+ 12084 8
+ 12151 18
= 12207 12195
refl 12206
law 12209
subst 12208 8 13 6657 12210
+ 1 18
= 12079 12212
refl 12076
law 12214
subst 12213 12064 12084 12107 12215
subst 12083 12206 12150 12211 12216
subst 12083 12150 12086 12205 12217
subst 12083 12086 12087 12149 12218
subst 12082 100 17 11758 12219
subst 12080 11742 114 11748 12220
mp 12077 12078 12221
intro 12222
mp 12075 3297 12223
intro 12224
gen 12225
mp 103 3297 12226
intro 12227
dne 12228
mp 12069 3297 12229
intro 12230
gen 12231
mp 118 3297 12232
intro 12233
dne 12234
intro 12235
intro 12236
gen 12237
gen 12238
gen 12239
gen 12240
mp 132 12063 12241
intro 12242
= 115 17
imp 12244 76
all 12245
imp 12246 76
= 11265 99
imp 12248 76
all 12249
imp 12250 76
= 12172 17
spec 12249 8 3297
+ 200 18
= 12254 1
= 12254 13
= 1 114
+ 200 17
= 1 12258
refl 6715
law 12260
subst 12259 6715 99 3297 12261
refl 99
law 12263
subst 12257 99 6715 12262 12264
+ 1 11771
+ 6715 1
+ 12258 5
= 1 12268
= 12268 1
+ 11771 1
+ 17 200
+ 12272 5
= 12273 1
+ 5 6724
spec 32 114 12096
+ 17 11742
= 12277 25
= 11265 10630
spec 15 114 3297
spec 12279 1 12280
refl 12173
law 12282
subst 12278 115 6724 12281 12283
+ 12272 1
+ 17 11265
= 12285 12286
spec 12130 114 12131
spec 12287 1 12288
subst 12274 12173 12275 12284 12289
subst 12274 12275 12266 12276 12290
= 12268 13
spec 12279 5 12280
refl 12267
law 12294
subst 12292 6715 11771 12293 12295
subst 12270 12271 12266 12291 12296
subst 12269 12267 12266 12297 12295
+ 114 13
+ 200 6616
= 12300 1
+ 5 12258
= 12302 8
refl 12142
law 12304
subst 12303 6715 11771 12293 12305
all 12113
spec 34 114 3297
spec 12307 1 12308
spec 11267 5 12309
subst 12301 12142 12266 12306 12310
= 12254 11265
refl 12172
law 12313
subst 12312 8 13 6657 12314
subst 12255 12299 12266 12311 12315
subst 12255 12266 12267 12298 12316
subst 12256 6715 99 12265 12317
subst 12255 100 17 11758 12318
mp 12252 12253 12319
intro 12320
mp 12251 3297 12321
intro 12322
gen 12323
mp 103 3297 12324
intro 12325
dne 12326
mp 12247 3297 12327
intro 12328
gen 12329
mp 103 3297 12330
intro 12331
dne 12332
intro 12333
intro 12334
gen 12335
gen 12336
gen 12337
mp 113 12243 12338
intro 12339
= 11283 1
spec 93 0 3297
= 11362 1
subst 12343 5 1 3297 11533
mp 12341 12342 12344
intro 12345
intro 12346
gen 12347
gen 12348
mp 98 12340 12349
intro 12350
= 11275 163
spec 87 316 3297
= 1 6
subst 12354 163 317 11297 11502
subst 11280 317 163 12355 11277
mp 12352 12353 12356
intro 12357
gen 12358
mp 90 12351 12359
intro 12360
spec 82 1 3297
spec 3 1 3297
mp 3 12362 12363
intro 12364
gen 12365
mp 85 12361 12366
intro 12367
= 11281 1
spec 77 0 3297
mp 12369 12370 11287
intro 12371
gen 12372
mp 80 12368 12373
intro 12374
* 6585 5
= 12376 1
* 1 18
* 5 6585
= 12379 1
+ 11873 57
+ 2567 3027
= 12382 1
+ 63 57
+ 135 3027
+ 135 1
= 12385 12386
spec 59 1 3297
spec 58 5 12388
refl 12384
law 12390
subst 12387 57 52 12389 12391
+ 1 3027
= 12382 12393
spec 58 17 12388
refl 12381
law 12396
subst 12394 11873 63 12395 12397
subst 12383 12384 70 12392 12398
* 5 100
+ 2567 52
= 12400 12401
spec 67 1 3297
spec 66 17 12403
spec 12402 5 12404
subst 12380 12381 70 12399 12405
* 6585 1
* 1 6585
= 12407 12408
spec 59 18 3297
spec 12409 1 12410
subst 12377 12378 70 12406 12411
gen 12412
gen 12413
gen 12414
mp 74 12375 12415
intro 12416
* 17 11513
* 17 163
+ 62 12419
= 12418 12420
imp 65 12421
all 12422
* 5 11281
* 5 0
+ 52 12425
= 12424 12426
ind 65
* 17 11283
= 12429 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 12433 12434
* 17 0
= 1 12436
mul0 5
law 12438
refl 12425
law 12440
subst 12437 12425 0 12439 12441
refl 12432
law 12443
subst 12435 0 12425 12442 12444
= 1 12433
add0 52
law 12447
subst 12446 12432 52 12448 12444
subst 12431 12432 12426 12445 12449
= 12429 63
refl 12424
law 12452
subst 12451 11281 1 11287 12453
subst 12430 52 12426 12450 12454
mp 12427 12428 12455
* 99 11527
= 12457 1
* 17 9
* 99 693
= 12460 1
+ 61 17
* 99 18
+ 12463 99
= 12464 1
+ 64 17
+ 829 135
+ 12467 99
= 12468 1
+ 63 17
+ 62 12470
+ 135 99
+ 829 12472
= 12473 830
* 99 6
= 1 12475
mulS 17 1
law 12477
refl 12419
law 12479
subst 12476 12419 12470 12478 12480
refl 12471
law 12482
subst 12474 12470 12419 12481 12483
+ 12467 1
+ 829 12386
= 12485 12486
+ 477 5
+ 12488 1
+ 477 8
= 12489 12490
all 12491
spec 23 62 3297
spec 12492 63 12493
spec 12487 17 12494
subst 12469 12471 12420 12484 12495
= 12464 10626
refl 12462
law 12498
subst 12497 61 64 3297 12499
subst 12465 12466 12420 12496 12500
mulS 17 8
law 12502
subst 12461 12462 12420 12501 12503
= 12457 3028
addS 5 1
law 12506
refl 12418
law 12508
subst 12505 11513 9 12507 12509
subst 12458 12459 12420 12504 12510
intro 12511
gen 12512
mp 12423 12456 12513
gen 12514
gen 12515
mp 68 12417 12516
intro 12517
* 5 163
* 163 5
= 12519 12520
imp 58 12521
all 12522
* 1 0
= 12524 48
ind 58
= 12425 1
* 0 5
= 1 12528
spec 49 1 3297
refl 48
law 12531
subst 12529 48 0 12530 12532
mul0 1
law 12534
subst 12527 0 48 12533 12535
mp 12525 12526 12536
* 17 6
= 12538 1
+ 52 5
+ 62 17
= 12541 1
+ 57 5
* 6 17
= 1 12544
spec 55 1 3297
spec 54 5 12546
refl 12520
law 12548
subst 12545 12520 12543 12547 12549
= 12541 42
refl 12540
law 12552
subst 12551 52 57 3297 12553
subst 12542 12543 12520 12550 12554
mulS 5 1
law 12556
subst 12539 12540 12520 12555 12557
intro 12558
gen 12559
mp 12523 12537 12560
gen 12561
mp 60 12518 12562
intro 12563
* 6 163
+ 12519 163
= 12565 12566
imp 54 12567
all 12568
* 163 0
+ 12524 0
= 12570 12571
ind 54
* 6 0
= 12574 1
= 0 1
+ 12425 0
= 1 12577
add0 12524
law 12579
refl 12571
law 12581
subst 12578 12571 12524 12580 12582
= 1 12425
refl 12524
law 12585
subst 12584 12524 0 12535 12586
subst 12576 12524 12571 12583 12587
mul0 163
law 12589
subst 12575 0 12571 12588 12590
mp 12572 12573 12591
* 146 6
= 12593 1
+ 51 6
+ 369 146
= 12596 1
+ 53 6
+ 62 5
+ 12599 146
= 12600 1
+ 53 5
s 12602
+ 12599 17
s 12604
= 12605 1
+ 12540 1
s 12607
+ 12541 5
s 12609
= 12610 1
+ 12540 163
+ 12541 6
= 12613 11515
= 1 12538
refl 12519
law 12616
subst 12615 12519 12540 12557 12617
refl 12612
law 12619
subst 12614 12540 12519 12618 12620
= 1 12613
addS 12540 1
law 12623
subst 12622 12612 12608 12624 12620
subst 12611 12612 12566 12621 12625
= 12605 163
+ 12599 1
+ 12434 5
= 12628 12629
+ 829 5
+ 12631 1
+ 830 5
= 12632 12633
all 12634
spec 29 52 3297
spec 12635 1 12636
spec 12630 5 12637
refl 12603
law 12639
subst 12627 12602 12607 12638 12640
subst 12606 12608 12566 12626 12641
addS 53 5
law 12643
subst 12601 12603 12566 12642 12644
= 12596 11519
refl 12595
law 12647
subst 12646 51 53 3297 12648
subst 12597 12598 12566 12645 12649
mulS 6 1
law 12651
subst 12594 12595 12566 12650 12652
intro 12653
gen 12654
mp 12569 12592 12655
gen 12656
mp 56 12564 12657
intro 12658
* 0 163
= 12660 0
imp 49 12661
all 12662
* 0 0
= 12664 0
ind 49
mul0 0
law 12667
mp 12665 12666 12668
* 0 6
= 12670 1
+ 48 0
+ 12528 0
= 12673 1
add0 48
law 12675
subst 12674 48 0 3297 12676
mulS 0 1
law 12678
subst 12671 12672 0 12677 12679
intro 12680
gen 12681
mp 12663 12669 12682
mp 50 12659 12683
intro 12684
= 100 25
imp 12686 10623
= 115 8
= 114 5
imp 12688 12689
all 12690
spec 40 17 3297
spec 12691 5 12692
spec 12687 1 12693
= 122 1
= 11628 1
spec 14 5 11276
subst 12696 13 8 12697 3297
subst 12695 42 8 12698 11671
mp 36 12694 12699
intro 12700
gen 12701
gen 12702
gen 12703
mp 47 12685 12704
intro 12705
+ 17 163
= 12707 11513
imp 12708 37
imp 38 12709
all 12710
= 11283 11281
imp 12712 91
ind 38
subst 12343 11281 1 11287 3297
subst 10452 11283 1 12715 11536
intro 12716
mp 12713 12714 12717
= 11623 9
inj 25 8
law 12720
+ 99 6
= 12722 1
subst 12723 11513 9 12507 3297
= 1 12722
addS 17 1
law 12726
refl 12707
law 12728
subst 12725 12707 11623 12727 12729
subst 11626 12707 9 12724 12730
mp 12719 12721 12731
mp 36 3297 12732
intro 12733
intro 12734
gen 12735
mp 12711 12718 12736
gen 12737
gen 12738
mp 41 12706 12739
intro 12740
+ 99 18
= 12742 1
+ 6585 5
= 12744 1
+ 6616 1
+ 6709 1
+ 17 100
= 12747 12748
spec 12130 17 12131
spec 12749 1 12750
= 12744 13
spec 11639 5 11640
refl 19
law 12754
subst 12752 18 6616 12753 12755
subst 12745 12746 31 12751 12756
= 1 12744
+ 6585 1
+ 99 25
= 12759 12760
= 12267 12172
all 12762
spec 23 17 3297
spec 12763 5 12764
spec 12761 1 12765
subst 12758 19 20 12766 12755
subst 12743 19 31 12757 12767
gen 12768
gen 12769
gen 12770
mp 35 12741 12771
intro 12772
+ 17 13
+ 122 17
= 1 12775
spec 12763 1 12764
spec 12129 5 12777
refl 26
law 12779
subst 12776 26 12774 12778 12780
= 12742 100
refl 20
law 12783
subst 12782 8 13 6657 12784
subst 12743 12774 26 12781 12785
subst 12745 20 26 12786 12766
gen 12787
gen 12788
gen 12789
mp 30 12773 12790
intro 12791
+ 18 163
+ 17 11513
= 12793 12794
imp 21 12795
all 12796
+ 8 0
+ 5 11281
= 12798 12799
ind 21
+ 18 0
= 12802 1
= 18 25
= 1 11283
refl 11281
law 12806
subst 12805 11281 1 11287 12807
refl 8
law 12809
subst 12804 1 11281 12808 12810
add0 8
law 12812
subst 12803 8 12799 12811 12813
mp 12800 12801 12814
+ 6585 6
= 12816 1
s 19
s 12744
= 12819 1
s 20
s 12742
= 12822 1
+ 17 9
+ 99 693
= 12825 100
= 1 11527
subst 12827 11513 9 12507 11592
refl 12824
law 12829
subst 12826 9 11513 12828 12830
= 1 12825
addS 17 8
law 12833
subst 12832 12824 12821 12834 12830
subst 12823 12824 12794 12831 12835
= 12819 163
refl 12818
law 12838
subst 12837 19 20 3297 12839
subst 12820 12821 12794 12836 12840
addS 18 1
law 12842
subst 12817 12818 12794 12841 12843
intro 12844
gen 12845
mp 12797 12815 12846
gen 12847
gen 12848
mp 24 12792 12849
intro 12850
+ 163 5
= 11513 12852
imp 14 12853
all 12854
= 11281 2
ind 14
+ 0 5
= 1 12858
refl 2
law 12860
subst 12859 2 1 12363 12861
subst 12341 1 2 12862 11287
mp 12856 12857 12863
= 693 1
s 13
+ 6 17
= 1 12867
spec 11 1 3297
spec 10 5 12869
refl 12852
law 12871
subst 12868 12852 12866 12870 12872
= 693 163
refl 9
law 12875
subst 12874 8 13 3297 12876
subst 12865 12866 12852 12873 12877
subst 11528 9 12852 12878 12507
intro 12879
gen 12880
mp 12855 12864 12881
gen 12882
mp 16 12851 12883
intro 12884
+ 6 163
s 11513
= 12886 12887
imp 10 12888
all 12889
+ 163 0
= 12891 11282
ind 10
+ 6 0
= 12894 1
subst 11477 1 11281 12808 11502
add0 163
law 12897
subst 12895 163 11282 12896 12898
mp 12892 12893 12899
+ 146 6
= 12901 1
s 7
s 11529
= 12904 1
s 9
s 693
= 12907 163
refl 12906
law 12909
subst 12908 9 11513 12828 12910
= 12904 163
refl 12903
law 12913
subst 12912 7 9 3297 12914
subst 12905 12906 12887 12911 12915
addS 6 1
law 12917
subst 12902 12903 12887 12916 12918
intro 12919
gen 12920
mp 12890 12900 12921
gen 12922
mp 12 12885 12923
intro 12924
+ 0 163
= 12926 163
imp 3 12927
all 12928
+ 0 0
= 12930 0
ind 3
add0 0
law 12933
mp 12931 12932 12934
+ 0 6
= 12936 1
s 2
s 12858
= 12939 163
refl 12938
law 12941
subst 12940 2 1 3297 12942
addS 0 1
law 12944
subst 12937 12938 163 12943 12945
intro 12946
gen 12947
mp 12929 12935 12948
mp 4 12925 12949"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n7) + n10) = n6) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n7)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((((n11 * n12) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ n3)) + n15) = n7) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n7 + n15) = (Nat.succ n3)) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n7 + n15) = (Nat.succ n3)) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n3)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n7) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n7) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n7) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n7) * n1))) + n14)) → False)) → False) → False)) → False) → ((n8 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1))) → False)) → False) → (((∀ n12 : Nat, ((n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n3) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n3) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = (Nat.succ n7)) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n13 = 0) → (n14 = 0)) → ((((∀ n16 : Nat, ((((Nat.succ 0) + n16) = n13) → False)) → False) → ((∀ n16 : Nat, (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = n13) → False)) → False) → ((((n13 * n14) + n16) = n12) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ n3)) + n16) = n7) → False)) → False) → (n15 = 0)) → ((((∀ n16 : Nat, (((n7 + n16) = (Nat.succ n3)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((n7 + n16) = (Nat.succ n3)) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ n3)) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n21))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n7) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n7) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n16) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n18 * n19) * n15) = n17) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n14 * n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n9 = (n11 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n8 * n5) = (n4 * n9)))))))) → (∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n2) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n14) + n21) = (Nat.succ ((Nat.succ n2) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = (Nat.succ n11)) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n20))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n15 = 0) → (n16 = 0)) → ((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = n15) → False)) → False) → ((∀ n19 : Nat, (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = n15) → False)) → False) → ((((n15 * n16) + n19) = n14) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ n3)) + n19) = n11) → False)) → False) → (n17 = 0)) → ((((∀ n19 : Nat, (((n11 + n19) = (Nat.succ n3)) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((((n11 + n19) = (Nat.succ n3)) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = (Nat.succ n3)) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n24))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n11) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n19) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n21 * n22) * n17) = n20) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n11) * n1))) + n18)) → False)) → False) → False)) → False) → ((n13 = ((n16 * n17) * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n9 : Nat, (((∀ n10 : Nat, (((((((∀ n11 : Nat, ((((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n11 : Nat, ((((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10))) → False)) → False) → (((∀ n11 : Nat, ((n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)) → False)) → False) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n11) + n12) = n6) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1))) → False)) → False) → (((∀ n16 : Nat, ((n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = n3) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n16) + n22) = (Nat.succ ((Nat.succ n3) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ n3) * n21))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, (∀ n23 : Nat, (((∀ n24 : Nat, ((((Nat.succ n22) + n24) = (Nat.succ n11)) → False)) → False) → (((((∀ n24 : Nat, ((((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, ((((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) → False)) → False) → (((∀ n24 : Nat, ((n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))) → False)) → False) → False)) → False))))) → (((((∀ n22 : Nat, ((((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n21))) → False)) → False) → (((∀ n22 : Nat, ((n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n21))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n17 = 0) → (n18 = 0)) → ((((∀ n20 : Nat, ((((Nat.succ 0) + n20) = n17) → False)) → False) → ((∀ n20 : Nat, (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = n17) → False)) → False) → ((((n17 * n18) + n20) = n16) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ n3)) + n20) = n11) → False)) → False) → (n19 = 0)) → ((((∀ n20 : Nat, (((n11 + n20) = (Nat.succ n3)) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((((n11 + n20) = (Nat.succ n3)) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = (Nat.succ n3)) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n25))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n11) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n11) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n24 : Nat, (((∀ n25 : Nat, (((((((∀ n26 : Nat, ((((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, (∀ n27 : Nat, (((∀ n28 : Nat, ((((Nat.succ n26) + n28) = n20) → False)) → False) → (((((∀ n28 : Nat, ((((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, ((((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) → False)) → False) → (((∀ n28 : Nat, ((n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))) → False)) → False) → False)) → False))))) → (((((∀ n26 : Nat, ((((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25))) → False)) → False) → (((∀ n26 : Nat, ((n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n22 * n23) * n19) = n21) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n15 = (n18 * n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n13 = (n15 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) → False)) → False) → (((∀ n14 : Nat, ((n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((n7 * n5) = (n4 * n8)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n7) + n10) = n6)) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n7))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n16))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) ∧ (((n11 * n12) + n15) = n10))))) ∧ ((((∃ n15 : Nat, (((Nat.succ (Nat.succ n3)) + n15) = n7)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n7 + n15) = (Nat.succ n3))) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n7 + n15) = (Nat.succ n3)) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n3))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n7)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n7) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n7) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n7) * n1))) + n14)))) ∧ (n8 = ((n12 * n13) * n14)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n7) * n1)))) ∧ (∃ n12 : Nat, (n0 = ((n12 * (Nat.succ ((Nat.succ n7) * n1))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n3)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n12) + n18) = (Nat.succ ((Nat.succ n3) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n3) * n17))) + n12)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = (Nat.succ n7))) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n17))) + n13)))))))) ∧ ((((n13 = 0) → (n14 = 0)) ∧ ((∃ n16 : Nat, (((Nat.succ 0) + n16) = n13)) → (∃ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n16) + n17) = n13)) ∧ (((n13 * n14) + n16) = n12))))) ∧ ((((∃ n16 : Nat, (((Nat.succ (Nat.succ n3)) + n16) = n7)) → (n15 = 0)) ∧ ((∃ n16 : Nat, ((n7 + n16) = (Nat.succ n3))) → (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (((n7 + n16) = (Nat.succ n3)) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ n3))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n21))) + n17)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n7)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n18) + n22) = (Nat.succ ((Nat.succ n7) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n7) * n21))) + n18)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n16)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n19) + n22) = (Nat.succ ((Nat.succ n16) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n16) * n21))) + n19)))))))) ∧ (((n18 * n19) * n15) = n17))))))))))) ∧ (n11 = (n14 * n15)))))))))) ∧ (n9 = (n11 * n10)))))) → ((n8 * n5) = (n4 * n9)))))))) → (∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n7) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n7)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n2)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n14) + n21) = (Nat.succ ((Nat.succ n2) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n2) * n20))) + n14)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = (Nat.succ n11))) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n15) + n21) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n20))) + n15)))))))) ∧ ((((n15 = 0) → (n16 = 0)) ∧ ((∃ n19 : Nat, (((Nat.succ 0) + n19) = n15)) → (∃ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = n15)) ∧ (((n15 * n16) + n19) = n14))))) ∧ ((((∃ n19 : Nat, (((Nat.succ (Nat.succ n3)) + n19) = n11)) → (n17 = 0)) ∧ ((∃ n19 : Nat, ((n11 + n19) = (Nat.succ n3))) → (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (((n11 + n19) = (Nat.succ n3)) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = (Nat.succ n3))) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n20) + n25) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n24))) + n20)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n11)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n11) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n11) * n24))) + n21)))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n19)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ ((Nat.succ n25) * n26)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + ((Nat.succ n25) * n26))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n22) + n25) = (Nat.succ ((Nat.succ n19) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n19) * n24))) + n22)))))))) ∧ (((n21 * n22) * n17) = n20))))))))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n11) * n1))) + n18)))) ∧ (n13 = ((n16 * n17) * n18)))))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → ((∃ n9 : Nat, (∃ n10 : Nat, (((∃ n11 : Nat, (((Nat.succ 0) + n11) = (Nat.succ ((Nat.succ 0) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ 0) * n10))) + 0)))) ∧ (((∃ n11 : Nat, (((Nat.succ n8) + n11) = (Nat.succ ((Nat.succ n6) * n10)))) ∧ (∃ n11 : Nat, (n9 = ((n11 * (Nat.succ ((Nat.succ n6) * n10))) + n8)))) ∧ (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n11) + n12) = n6)) → (∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n11) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ n11) * n10))) + n12)))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ n14) + n16) = (Nat.succ ((Nat.succ n11) * n1)))) ∧ (∃ n16 : Nat, (n0 = ((n16 * (Nat.succ ((Nat.succ n11) * n1))) + n14)))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = n3)) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n16) + n22) = (Nat.succ ((Nat.succ n3) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ n3) * n21))) + n16)))))))) ∧ ((∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ (Nat.succ 0)) + n22) = (Nat.succ ((Nat.succ 0) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ 0) * n21))) + (Nat.succ 0))))) ∧ ((∀ n22 : Nat, (∀ n23 : Nat, ((∃ n24 : Nat, (((Nat.succ n22) + n24) = (Nat.succ n11))) → (((∃ n24 : Nat, (((Nat.succ n23) + n24) = (Nat.succ ((Nat.succ n22) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ n22) * n21))) + n23)))) → ((∃ n24 : Nat, (((Nat.succ ((Nat.succ n22) * n23)) + n24) = (Nat.succ ((Nat.succ (Nat.succ n22)) * n21)))) ∧ (∃ n24 : Nat, (n20 = ((n24 * (Nat.succ ((Nat.succ (Nat.succ n22)) * n21))) + ((Nat.succ n22) * n23))))))))) ∧ ((∃ n22 : Nat, (((Nat.succ n17) + n22) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n21)))) ∧ (∃ n22 : Nat, (n20 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n21))) + n17)))))))) ∧ ((((n17 = 0) → (n18 = 0)) ∧ ((∃ n20 : Nat, (((Nat.succ 0) + n20) = n17)) → (∃ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n20) + n21) = n17)) ∧ (((n17 * n18) + n20) = n16))))) ∧ ((((∃ n20 : Nat, (((Nat.succ (Nat.succ n3)) + n20) = n11)) → (n19 = 0)) ∧ ((∃ n20 : Nat, ((n11 + n20) = (Nat.succ n3))) → (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (((n11 + n20) = (Nat.succ n3)) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = (Nat.succ n3))) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n21) + n26) = (Nat.succ ((Nat.succ (Nat.succ n3)) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n3)) * n25))) + n21)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n11)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n22) + n26) = (Nat.succ ((Nat.succ n11) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n11) * n25))) + n22)))))))) ∧ ((∃ n24 : Nat, (∃ n25 : Nat, (((∃ n26 : Nat, (((Nat.succ (Nat.succ 0)) + n26) = (Nat.succ ((Nat.succ 0) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ 0) * n25))) + (Nat.succ 0))))) ∧ ((∀ n26 : Nat, (∀ n27 : Nat, ((∃ n28 : Nat, (((Nat.succ n26) + n28) = n20)) → (((∃ n28 : Nat, (((Nat.succ n27) + n28) = (Nat.succ ((Nat.succ n26) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ n26) * n25))) + n27)))) → ((∃ n28 : Nat, (((Nat.succ ((Nat.succ n26) * n27)) + n28) = (Nat.succ ((Nat.succ (Nat.succ n26)) * n25)))) ∧ (∃ n28 : Nat, (n24 = ((n28 * (Nat.succ ((Nat.succ (Nat.succ n26)) * n25))) + ((Nat.succ n26) * n27))))))))) ∧ ((∃ n26 : Nat, (((Nat.succ n23) + n26) = (Nat.succ ((Nat.succ n20) * n25)))) ∧ (∃ n26 : Nat, (n24 = ((n26 * (Nat.succ ((Nat.succ n20) * n25))) + n23)))))))) ∧ (((n22 * n23) * n19) = n21))))))))))) ∧ (n15 = (n18 * n19)))))))))) ∧ (n13 = (n15 * n14)))))) ∧ ((∃ n14 : Nat, (((Nat.succ (n12 + n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n11)) * n10)))) ∧ (∃ n14 : Nat, (n9 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n11)) * n10))) + (n12 + n13))))))))))))))) → ((n7 * n5) = (n4 * n8)))))))))))))) :=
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
