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
v n9
= 32 33
imp 34 6
all 35
imp 36 6
s 14
+ 38 2
v n3
* 31 40
s 41
= 39 42
imp 43 6
all 44
imp 45 6
* 2 42
+ 47 14
= 0 48
imp 49 6
all 50
imp 51 6
imp 52 6
imp 46 53
imp 54 6
* 31 14
s 56
+ 57 2
s 31
* 59 40
s 60
= 58 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 56
= 0 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
imp 55 74
imp 37 75
all 76
all 77
s 4
+ 79 2
v n7
s 81
* 82 14
s 83
= 80 84
imp 85 6
all 86
imp 87 6
* 2 84
+ 89 4
= 21 90
imp 91 6
all 92
imp 93 6
imp 94 6
imp 88 95
imp 96 6
imp 97 6
imp 78 98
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
v n8
s 110
= 32 111
imp 112 6
all 113
imp 114 6
imp 115 75
all 116
all 117
v n6
s 119
s 120
* 121 14
s 122
= 3 123
imp 124 6
all 125
imp 126 6
* 2 123
+ 128 0
= 21 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 127 134
imp 135 6
imp 136 6
imp 118 137
imp 138 6
imp 139 6
imp 30 140
imp 141 6
imp 142 6
all 143
imp 144 6
imp 145 6
all 146
imp 147 6
= 14 10
= 2 10
imp 149 150
+ 11 2
= 152 21
imp 153 6
all 154
imp 155 6
= 39 40
imp 157 6
all 158
imp 159 6
* 21 14
+ 161 2
= 162 40
imp 163 6
imp 160 164
imp 165 6
imp 166 6
all 167
imp 168 6
imp 156 169
imp 170 6
imp 151 171
imp 172 6
* 14 2
= 174 21
imp 173 175
imp 148 176
imp 109 177
imp 9 178
all 179
all 180
all 181
all 182
all 183
+ 120 2
= 185 110
imp 186 6
all 187
imp 188 6
v n17
= 32 190
imp 191 6
all 192
imp 193 6
imp 194 75
all 195
all 196
+ 82 2
v n15
s 199
* 200 14
s 201
= 198 202
imp 203 6
all 204
imp 205 6
* 2 202
+ 207 81
= 21 208
imp 209 6
all 210
imp 211 6
imp 212 6
imp 206 213
imp 214 6
imp 215 6
imp 197 216
imp 217 6
imp 218 6
imp 30 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 224 6
all 225
imp 226 6
= 32 200
imp 228 6
all 229
imp 230 6
imp 231 75
all 232
all 233
v n13
s 235
s 236
* 237 14
s 238
= 185 239
imp 240 6
all 241
imp 242 6
* 2 239
+ 244 119
= 21 245
imp 246 6
all 247
imp 248 6
imp 249 6
imp 243 250
imp 251 6
imp 252 6
imp 234 253
imp 254 6
imp 255 6
imp 30 256
imp 257 6
imp 258 6
all 259
imp 260 6
imp 261 6
all 262
imp 263 6
= 40 10
= 21 10
imp 265 266
= 152 0
imp 268 6
all 269
imp 270 6
= 39 4
imp 272 6
all 273
imp 274 6
* 0 40
+ 276 2
= 277 4
imp 278 6
imp 275 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 271 284
imp 285 6
imp 267 286
imp 287 6
v n12
s 289
+ 290 2
v n11
= 291 292
imp 293 6
all 294
imp 295 6
imp 296 149
+ 292 2
= 298 289
imp 299 6
all 300
imp 301 6
v n14
+ 303 40
= 304 199
v n20
= 32 306
imp 307 6
all 308
imp 309 6
imp 310 75
all 311
all 312
v n18
s 314
* 315 14
s 316
= 80 317
imp 318 6
all 319
imp 320 6
* 2 317
+ 322 4
= 21 323
imp 324 6
all 325
imp 326 6
imp 327 6
imp 321 328
imp 329 6
imp 330 6
imp 313 331
imp 332 6
imp 333 6
imp 30 334
imp 335 6
imp 336 6
all 337
imp 338 6
imp 339 6
all 340
imp 341 6
v n19
= 32 343
imp 344 6
all 345
imp 346 6
imp 347 75
all 348
all 349
s 190
* 351 14
s 352
= 3 353
imp 354 6
all 355
imp 356 6
* 2 353
+ 358 0
= 21 359
imp 360 6
all 361
imp 362 6
imp 363 6
imp 357 364
imp 365 6
imp 366 6
imp 350 367
imp 368 6
imp 369 6
imp 30 370
imp 371 6
imp 372 6
all 373
imp 374 6
imp 375 6
all 376
imp 377 6
= 32 110
imp 379 6
all 380
imp 381 6
imp 382 75
all 383
all 384
s 40
+ 386 2
* 120 14
s 388
= 387 389
imp 390 6
all 391
imp 392 6
* 2 389
+ 394 40
= 21 395
imp 396 6
all 397
imp 398 6
imp 399 6
imp 393 400
imp 401 6
imp 402 6
imp 385 403
imp 404 6
imp 405 6
imp 30 406
imp 407 6
imp 408 6
all 409
imp 410 6
imp 411 6
all 412
imp 413 6
* 174 4
= 415 21
imp 416 6
imp 414 417
imp 418 6
imp 419 6
imp 378 420
imp 421 6
imp 422 6
imp 342 423
imp 424 6
imp 425 6
imp 305 426
imp 427 6
imp 428 6
all 429
imp 430 6
imp 431 6
all 432
imp 433 6
imp 434 6
all 435
imp 436 6
imp 437 6
all 438
imp 439 6
imp 302 440
imp 441 6
imp 297 442
imp 443 6
s 292
* 445 303
s 446
= 39 447
imp 448 6
all 449
imp 450 6
* 2 447
+ 452 14
= 199 453
imp 454 6
all 455
imp 456 6
imp 457 6
imp 451 458
imp 459 6
* 161 2
= 33 461
imp 462 6
imp 460 463
imp 464 6
imp 465 6
imp 444 466
imp 467 6
imp 468 6
imp 288 469
imp 470 6
imp 471 6
imp 264 472
imp 473 6
imp 474 6
imp 227 475
imp 476 6
imp 477 6
all 478
imp 479 6
imp 480 6
all 481
imp 482 6
imp 483 6
all 484
imp 485 6
imp 486 6
all 487
imp 488 6
imp 489 6
all 490
imp 491 6
= 32 289
imp 493 6
all 494
imp 495 6
imp 496 75
all 497
all 498
v n10
s 500
* 501 14
s 502
= 185 503
imp 504 6
all 505
imp 506 6
* 2 503
+ 508 119
= 21 509
imp 510 6
all 511
imp 512 6
imp 513 6
imp 507 514
imp 515 6
imp 516 6
imp 499 517
imp 518 6
imp 519 6
imp 30 520
imp 521 6
imp 522 6
all 523
imp 524 6
imp 525 6
all 526
imp 527 6
= 32 501
imp 529 6
all 530
imp 531 6
imp 532 75
all 533
all 534
s 111
* 536 14
s 537
= 80 538
imp 539 6
all 540
imp 541 6
* 2 538
+ 543 4
= 21 544
imp 545 6
all 546
imp 547 6
imp 548 6
imp 542 549
imp 550 6
imp 551 6
imp 535 552
imp 553 6
imp 554 6
imp 30 555
imp 556 6
imp 557 6
all 558
imp 559 6
imp 560 6
all 561
imp 562 6
= 198 119
imp 564 6
all 565
imp 566 6
imp 567 149
+ 119 2
= 569 81
imp 570 6
all 571
imp 572 6
+ 33 40
= 574 500
= 32 199
imp 576 6
all 577
imp 578 6
imp 579 75
all 580
all 581
* 236 14
s 583
= 80 584
imp 585 6
all 586
imp 587 6
* 2 584
+ 589 4
= 21 590
imp 591 6
all 592
imp 593 6
imp 594 6
imp 588 595
imp 596 6
imp 597 6
imp 582 598
imp 599 6
imp 600 6
imp 30 601
imp 602 6
imp 603 6
all 604
imp 605 6
imp 606 6
all 607
imp 608 6
= 32 303
imp 610 6
all 611
imp 612 6
imp 613 75
all 614
all 615
* 290 14
s 617
= 3 618
imp 619 6
all 620
imp 621 6
* 2 618
+ 623 0
= 21 624
imp 625 6
all 626
imp 627 6
imp 628 6
imp 622 629
imp 630 6
imp 631 6
imp 616 632
imp 633 6
imp 634 6
imp 30 635
imp 636 6
imp 637 6
all 638
imp 639 6
imp 640 6
all 641
imp 642 6
imp 643 420
imp 644 6
imp 645 6
imp 609 646
imp 647 6
imp 648 6
imp 575 649
imp 650 6
imp 651 6
all 652
imp 653 6
imp 654 6
all 655
imp 656 6
imp 657 6
all 658
imp 659 6
imp 660 6
all 661
imp 662 6
imp 573 663
imp 664 6
imp 568 665
imp 666 6
* 120 33
s 668
= 39 669
imp 670 6
all 671
imp 672 6
* 2 669
+ 674 14
= 500 675
imp 676 6
all 677
imp 678 6
imp 679 6
imp 673 680
imp 681 6
* 0 21
* 40 14
* 684 2
= 683 685
imp 682 686
imp 667 687
imp 563 688
imp 528 689
imp 492 690
imp 189 691
all 692
all 693
all 694
all 695
all 696
all 697
all 698
all 699
all 700
all 701
imp 184 702"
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
= 8 0
imp 216 191
all 217
all 218
* 17 193
* 5 193
= 220 221
imp 222 37
imp 117 223
all 224
all 225
all 226
all 223
all 228
all 229
= 7 17
imp 231 89
all 232
imp 233 89
imp 200 234
all 235
all 236
s 127
+ 238 1
v n5
s 240
= 239 241
imp 242 89
all 243
imp 244 89
* 238 5
+ 246 112
= 247 240
* 238 1
+ 249 17
= 250 240
imp 251 204
imp 248 252
imp 245 253
all 254
all 255
all 256
all 257
all 258
all 259
s 112
= 169 261
imp 262 89
all 263
imp 264 89
* 261 1
+ 266 17
= 267 127
imp 268 89
all 269
imp 270 89
imp 271 89
imp 265 272
imp 273 89
= 7 261
imp 275 89
all 276
imp 277 89
+ 266 5
= 279 127
imp 280 89
all 281
imp 282 89
imp 283 89
imp 278 284
imp 285 89
imp 286 104
imp 274 287
all 288
all 289
all 290
all 291
* 168 112
s 293
= 7 294
imp 295 89
all 296
imp 297 89
* 1 294
+ 299 5
= 127 300
imp 301 89
all 302
imp 303 89
imp 304 89
imp 298 305
imp 306 89
* 294 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 298 314
imp 315 89
imp 307 316
all 317
all 318
all 319
all 320
* 261 127
s 322
= 169 323
imp 324 89
all 325
imp 326 89
* 1 323
+ 328 17
= 240 329
imp 330 89
all 331
imp 332 89
imp 333 89
imp 327 334
imp 335 89
= 7 323
imp 337 89
all 338
imp 339 89
+ 328 5
= 240 341
imp 342 89
all 343
imp 344 89
imp 345 89
imp 340 346
imp 347 89
imp 348 104
imp 336 349
all 350
all 351
all 352
all 353
all 354
s 51
+ 356 1
* 51 5
s 358
= 357 359
imp 360 89
all 361
imp 362 89
* 1 359
+ 364 51
= 17 365
imp 366 89
all 367
imp 368 89
imp 369 89
imp 363 370
imp 371 89
= 169 0
imp 373 89
all 374
imp 375 89
* 168 5
s 377
+ 378 1
s 168
* 380 112
s 381
= 379 382
imp 383 89
all 384
imp 385 89
* 1 382
+ 387 377
= 127 388
imp 389 89
all 390
imp 391 89
imp 392 89
imp 386 393
imp 394 89
imp 307 395
imp 376 396
all 397
all 398
+ 261 1
= 400 359
imp 401 89
all 402
imp 403 89
+ 364 112
= 17 405
imp 406 89
all 407
imp 408 89
imp 409 89
imp 404 410
imp 411 89
imp 412 89
imp 399 413
imp 414 89
imp 415 89
imp 372 416
imp 417 89
imp 418 89
all 419
imp 420 89
imp 421 89
all 422
imp 423 89
= 1 51
imp 424 425
all 426
+ 51 1
= 428 6
imp 429 89
all 430
imp 431 89
all 432
= 279 17
imp 434 89
all 435
imp 436 89
imp 437 89
imp 278 438
imp 439 89
imp 440 89
all 441
imp 442 89
all 443
all 444
imp 316 307
all 446
all 447
all 448
all 449
imp 307 89
all 451
imp 452 89
all 453
all 454
all 455
v n6
s 457
= 169 458
imp 459 89
all 460
imp 461 89
imp 462 396
all 463
all 464
s 238
* 466 5
s 467
= 400 468
imp 469 89
all 470
imp 471 89
* 1 468
+ 473 112
= 17 474
imp 475 89
all 476
imp 477 89
imp 478 89
imp 472 479
imp 480 89
imp 481 89
imp 465 482
imp 483 89
imp 484 89
imp 372 485
imp 486 89
imp 487 89
all 488
imp 489 89
imp 490 89
all 491
imp 492 89
v n7
= 169 494
imp 495 89
all 496
imp 497 89
imp 498 396
all 499
all 500
* 241 5
s 502
= 400 503
imp 504 89
all 505
imp 506 89
* 1 503
+ 508 112
= 17 509
imp 510 89
all 511
imp 512 89
imp 513 89
imp 507 514
imp 515 89
imp 516 89
imp 501 517
imp 518 89
imp 519 89
imp 372 520
imp 521 89
imp 522 89
all 523
imp 524 89
imp 525 89
all 526
imp 527 89
* 168 1
= 5 529
imp 530 89
imp 528 531
imp 532 89
imp 533 89
all 534
imp 535 89
imp 493 536
all 537
all 538
= 239 503
imp 540 89
all 541
imp 542 89
+ 508 127
= 17 544
imp 545 89
all 546
imp 547 89
imp 548 89
imp 543 549
imp 550 89
imp 551 89
imp 501 552
imp 553 89
imp 554 89
imp 372 555
imp 556 89
imp 557 89
all 558
imp 559 89
imp 560 89
all 561
imp 562 89
imp 528 104
imp 563 564
all 565
all 566
all 567
= 239 240
imp 569 89
all 570
imp 571 89
v n9
= 169 573
imp 574 89
all 575
imp 576 89
imp 577 396
all 578
all 579
+ 241 1
s 494
* 582 5
s 583
= 581 584
imp 585 89
all 586
imp 587 89
* 1 584
+ 589 240
= 17 590
imp 591 89
all 592
imp 593 89
imp 594 89
imp 588 595
imp 596 89
imp 597 89
imp 580 598
imp 599 89
imp 600 89
imp 372 601
imp 602 89
imp 603 89
all 604
imp 605 89
imp 606 89
all 607
imp 608 89
v n8
s 610
= 169 611
imp 612 89
all 613
imp 614 89
imp 615 396
all 616
all 617
s 458
* 619 5
s 620
= 239 621
imp 622 89
all 623
imp 624 89
* 1 621
+ 626 127
= 17 627
imp 628 89
all 629
imp 630 89
imp 631 89
imp 625 632
imp 633 89
imp 634 89
imp 618 635
imp 636 89
imp 637 89
imp 372 638
imp 639 89
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
= 5 0
imp 647 191
= 428 17
imp 649 89
all 650
imp 651 89
= 7 112
imp 653 89
all 654
imp 655 89
+ 69 1
= 657 112
imp 658 89
imp 656 659
imp 660 89
imp 661 89
all 662
imp 663 89
imp 652 664
imp 665 89
imp 648 666
imp 667 89
= 59 17
imp 668 669
imp 646 670
imp 609 671
imp 572 672
all 673
all 674
all 675
all 676
all 677
imp 678 678
imp 186 89
imp 680 204
all 681
all 682
imp 372 89
imp 399 684
imp 685 89
imp 686 89
imp 372 687
imp 688 89
imp 689 89
all 690
imp 691 89
imp 692 89
all 693
imp 694 89
= 428 5
imp 696 89
all 697
imp 698 89
= 428 69
imp 700 89
all 701
imp 702 89
imp 699 703
imp 652 704
all 705
all 706
* 112 1
= 708 17
imp 709 89
all 710
imp 711 89
= 708 69
imp 713 89
all 714
imp 715 89
imp 712 716
all 717
all 718
all 719
imp 173 108
all 721
all 722
= 25 69
imp 724 89
all 725
imp 726 89
imp 699 727
all 728
all 729
= 8 112
imp 731 89
all 732
imp 733 89
imp 669 89
all 735
imp 736 89
imp 734 737
imp 699 738
all 739
imp 121 89
imp 740 741
imp 742 89
imp 743 89
imp 699 744
imp 745 89
imp 746 89
all 747
imp 748 89
all 749
all 750
imp 699 197
all 752
* 5 5
* 5 754
s 755
= 58 756
imp 757 89
all 758
imp 759 89
imp 699 760
all 761
* 112 17
* 763 59
* 148 70
= 764 765
all 766
all 767
all 768
all 769
= 428 127
imp 771 89
all 772
imp 773 89
= 8 127
imp 775 89
all 776
imp 777 89
= 59 240
imp 779 89
all 780
imp 781 89
imp 778 782
imp 699 783
all 784
= 25 112
imp 786 89
all 787
imp 788 89
* 168 240
s 790
* 791 5
* 261 240
s 793
* 794 1
s 795
= 792 796
imp 797 89
all 798
imp 799 89
imp 800 89
all 801
imp 802 89
imp 234 803
imp 789 804
imp 785 805
imp 774 806
all 807
all 808
all 809
all 810
s 70
* 5 812
+ 813 1
* 17 814
s 815
s 69
* 817 812
= 816 818
all 819
all 820
all 821
= 59 112
imp 823 89
all 824
imp 825 89
imp 204 826
imp 699 827
all 828
* 6 127
s 830
* 831 1
* 323 17
s 833
= 832 834
imp 835 89
all 836
imp 837 89
imp 656 838
all 839
imp 840 89
all 841
imp 842 89
imp 829 843
imp 652 844
all 845
all 846
s 266
+ 763 5
* 848 849
+ 17 850
* 1 849
+ 852 17
* 853 261
+ 854 5
= 851 855
all 856
all 857
all 858
all 859
* 323 1
= 861 5
imp 862 89
all 863
imp 864 89
+ 240 5
= 866 329
imp 867 89
all 868
imp 869 89
imp 870 89
imp 327 871
imp 872 89
imp 865 873
imp 336 874
all 875
all 876
all 877
all 878
all 879
= 428 112
imp 881 89
all 882
imp 883 89
= 59 127
imp 885 89
all 886
imp 887 89
imp 734 888
imp 699 889
all 890
= 5 329
imp 892 89
all 893
imp 894 89
imp 895 89
imp 327 896
imp 897 89
= 169 240
imp 899 89
all 900
imp 901 89
* 168 457
s 903
= 7 904
imp 905 89
all 906
imp 907 89
* 1 904
+ 909 5
= 494 910
imp 911 89
all 912
imp 913 89
imp 914 89
imp 908 915
imp 916 89
= 112 910
imp 918 89
all 919
imp 920 89
imp 921 89
imp 908 922
imp 923 89
imp 917 924
imp 902 925
all 926
all 927
imp 928 89
imp 898 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 734 934
imp 891 935
imp 884 936
all 937
all 938
all 939
all 940
imp 307 778
all 942
all 943
all 944
all 945
= 128 5
imp 947 89
all 948
imp 949 89
* 168 127
s 951
= 7 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 5
= 112 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
imp 917 965
imp 902 966
all 967
all 968
imp 969 89
all 970
imp 971 89
imp 950 972
imp 740 973
imp 699 974
all 975
all 976
all 977
all 978
s 246
= 400 980
imp 981 89
all 982
imp 983 89
* 1 980
+ 985 112
= 17 986
imp 987 89
all 988
imp 989 89
imp 990 89
imp 984 991
imp 992 89
= 169 457
imp 994 89
all 995
imp 996 89
* 168 494
s 998
= 7 999
imp 1000 89
all 1001
imp 1002 89
* 1 999
+ 1004 5
= 610 1005
imp 1006 89
all 1007
imp 1008 89
imp 1009 89
imp 1003 1010
imp 1011 89
imp 1012 307
imp 997 1013
all 1014
all 1015
imp 1016 89
imp 993 1017
imp 1018 89
imp 1019 89
all 1020
imp 1021 89
imp 1022 89
all 1023
imp 1024 89
all 1025
all 1026
all 1027
all 1028
* 168 610
s 1030
= 7 1031
imp 1032 89
all 1033
imp 1034 89
* 1 1031
+ 1036 5
= 573 1037
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
imp 1035 1042
imp 1043 89
imp 1044 917
imp 902 1045
all 1046
all 1047
= 169 112
imp 1049 89
all 1050
imp 1051 89
= 240 958
imp 1053 89
all 1054
imp 1055 89
imp 1056 89
imp 956 1057
imp 1058 89
imp 1059 917
imp 1052 1060
imp 1048 1061
all 1062
all 1063
all 1064
all 1065
all 1066
all 1067
all 1068
imp 997 396
all 1070
all 1071
imp 993 89
imp 1072 1073
imp 1074 89
imp 1075 89
imp 372 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
imp 1081 89
all 1082
imp 1083 89
* 238 112
s 1085
+ 1086 1
= 1087 468
imp 1088 89
all 1089
imp 1090 89
+ 473 1085
= 17 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1091 1097
imp 1098 89
imp 1099 89
imp 465 1100
imp 1101 89
imp 1102 89
imp 372 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 1084 1111
all 1112
all 1113
imp 1084 89
all 1115
imp 1116 89
all 1117
imp 1084 699
all 1119
all 1120
+ 582 1
= 1122 457
imp 1123 89
all 1124
imp 1125 89
= 127 0
imp 1126 1127
+ 457 1
= 1129 494
imp 1130 89
all 1131
imp 1132 89
+ 573 112
v n10
= 1134 1135
v n15
= 169 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 396
all 1142
all 1143
v n13
s 1145
* 1146 5
s 1147
= 581 1148
imp 1149 89
all 1150
imp 1151 89
* 1 1148
+ 1153 240
= 17 1154
imp 1155 89
all 1156
imp 1157 89
imp 1158 89
imp 1152 1159
imp 1160 89
imp 1161 89
imp 1144 1162
imp 1163 89
imp 1164 89
imp 372 1165
imp 1166 89
imp 1167 89
all 1168
imp 1169 89
imp 1170 89
all 1171
imp 1172 89
v n14
= 169 1174
imp 1175 89
all 1176
imp 1177 89
imp 1178 396
all 1179
all 1180
v n12
s 1182
* 1183 5
s 1184
= 239 1185
imp 1186 89
all 1187
imp 1188 89
* 1 1185
+ 1190 127
= 17 1191
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
imp 1189 1196
imp 1197 89
imp 1198 89
imp 1181 1199
imp 1200 89
imp 1201 89
imp 372 1202
imp 1203 89
imp 1204 89
all 1205
imp 1206 89
imp 1207 89
all 1208
imp 1209 89
= 169 610
imp 1211 89
all 1212
imp 1213 89
imp 1214 396
all 1215
all 1216
* 458 5
s 1218
= 400 1219
imp 1220 89
all 1221
imp 1222 89
* 1 1219
+ 1224 112
= 17 1225
imp 1226 89
all 1227
imp 1228 89
imp 1229 89
imp 1223 1230
imp 1231 89
imp 1232 89
imp 1217 1233
imp 1234 89
imp 1235 89
imp 372 1236
imp 1237 89
imp 1238 89
all 1239
imp 1240 89
imp 1241 89
all 1242
imp 1243 89
* 59 610
= 1245 17
imp 1246 89
imp 1244 1247
imp 1248 89
imp 1249 89
imp 1210 1250
imp 1251 89
imp 1252 89
imp 1173 1253
imp 1254 89
imp 1255 89
imp 1136 1256
imp 1257 89
imp 1258 89
all 1259
imp 1260 89
imp 1261 89
all 1262
imp 1263 89
imp 1264 89
all 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1133 1270
imp 1271 89
imp 1128 1272
imp 1273 89
+ 240 112
= 1275 457
v n11
= 169 1277
imp 1278 89
all 1279
imp 1280 89
imp 1281 396
all 1282
all 1283
s 573
* 1285 5
s 1286
= 581 1287
imp 1288 89
all 1289
imp 1290 89
* 1 1287
+ 1292 240
= 17 1293
imp 1294 89
all 1295
imp 1296 89
imp 1297 89
imp 1291 1298
imp 1299 89
imp 1300 89
imp 1284 1301
imp 1302 89
imp 1303 89
imp 372 1304
imp 1305 89
imp 1306 89
all 1307
imp 1308 89
imp 1309 89
all 1310
imp 1311 89
= 169 1135
imp 1313 89
all 1314
imp 1315 89
imp 1316 396
all 1317
all 1318
* 611 5
s 1320
= 239 1321
imp 1322 89
all 1323
imp 1324 89
* 1 1321
+ 1326 127
= 17 1327
imp 1328 89
all 1329
imp 1330 89
imp 1331 89
imp 1325 1332
imp 1333 89
imp 1334 89
imp 1319 1335
imp 1336 89
imp 1337 89
imp 372 1338
imp 1339 89
imp 1340 89
all 1341
imp 1342 89
imp 1343 89
all 1344
imp 1345 89
* 59 127
= 1347 17
imp 1244 1348
imp 1346 1349
imp 1312 1350
imp 1276 1351
imp 1274 1352
all 1353
all 1354
all 1355
all 1356
all 1357
all 1358
all 1359
= 400 17
imp 1361 89
all 1362
imp 1363 89
imp 1364 191
imp 1348 89
imp 1244 1366
imp 1367 89
imp 1368 89
imp 1346 1369
imp 1370 89
imp 1371 89
imp 1312 1372
imp 1373 89
imp 1374 89
imp 1276 1375
imp 1376 89
imp 1377 89
all 1378
imp 1379 89
imp 1380 89
all 1381
imp 1382 89
imp 1383 89
all 1384
imp 1385 89
imp 1386 89
all 1387
imp 1388 89
imp 789 1389
imp 1390 89
imp 1365 1391
imp 1392 89
imp 1393 191
imp 1364 1394
all 1395
all 1396
all 1397
= 239 112
imp 1399 89
all 1400
imp 1401 89
imp 1402 647
= 113 127
imp 1404 89
all 1405
imp 1406 89
+ 457 112
= 1408 494
= 169 1182
imp 1410 89
all 1411
imp 1412 89
imp 1413 396
all 1414
all 1415
s 1135
* 1417 5
s 1418
= 581 1419
imp 1420 89
all 1421
imp 1422 89
* 1 1419
+ 1424 240
= 17 1425
imp 1426 89
all 1427
imp 1428 89
imp 1429 89
imp 1423 1430
imp 1431 89
imp 1432 89
imp 1416 1433
imp 1434 89
imp 1435 89
imp 372 1436
imp 1437 89
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
all 1442
imp 1443 89
= 239 1287
imp 1445 89
all 1446
imp 1447 89
+ 1292 127
= 17 1449
imp 1450 89
all 1451
imp 1452 89
imp 1453 89
imp 1448 1454
imp 1455 89
imp 1456 89
imp 1284 1457
imp 1458 89
imp 1459 89
imp 372 1460
imp 1461 89
imp 1462 89
all 1463
imp 1464 89
imp 1465 89
all 1466
imp 1467 89
* 59 240
= 1469 17
imp 1470 89
imp 1244 1471
imp 1472 89
imp 1473 89
imp 1468 1474
imp 1475 89
imp 1476 89
imp 1444 1477
imp 1478 89
imp 1479 89
imp 1409 1480
imp 1481 89
imp 1482 89
all 1483
imp 1484 89
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
all 1489
imp 1490 89
imp 1491 89
all 1492
imp 1493 89
imp 1407 1494
imp 1495 89
imp 1403 1496
imp 1497 89
imp 1402 191
imp 1468 1369
imp 1500 89
imp 1501 89
imp 1444 1502
imp 1503 89
imp 1504 89
imp 1409 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1513 89
all 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1407 1519
imp 1520 89
imp 1499 1521
imp 1522 89
imp 1523 104
imp 1498 1524
all 1525
all 1526
all 1527
all 1528
v n17
= 169 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 396
all 1535
all 1536
s 1137
* 1538 5
s 1539
= 1122 1540
imp 1541 89
all 1542
imp 1543 89
* 1 1540
+ 1545 494
= 17 1546
imp 1547 89
all 1548
imp 1549 89
imp 1550 89
imp 1544 1551
imp 1552 89
imp 1553 89
imp 1537 1554
imp 1555 89
imp 1556 89
imp 372 1557
imp 1558 89
imp 1559 89
all 1560
imp 1561 89
imp 1562 89
all 1563
imp 1564 89
= 169 1538
imp 1566 89
all 1567
imp 1568 89
imp 1569 396
all 1570
all 1571
+ 458 1
s 1146
* 1574 5
s 1575
= 1573 1576
imp 1577 89
all 1578
imp 1579 89
* 1 1576
+ 1581 457
= 17 1582
imp 1583 89
all 1584
imp 1585 89
imp 1586 89
imp 1580 1587
imp 1588 89
imp 1589 89
imp 1572 1590
imp 1591 89
imp 1592 89
imp 372 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
= 112 0
= 17 0
imp 1602 1603
= 7 240
imp 1605 89
all 1606
imp 1607 89
* 127 112
+ 1609 1
= 1610 240
imp 1611 89
imp 1608 1612
imp 1613 89
imp 1614 89
all 1615
imp 1616 89
imp 774 1617
imp 1618 89
imp 1604 1619
imp 1620 89
+ 1183 1
= 1622 1277
imp 1623 89
all 1624
imp 1625 89
imp 1626 647
+ 1277 1
= 1628 1182
imp 1629 89
all 1630
imp 1631 89
+ 1174 112
= 1633 1137
v n20
= 169 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 396
all 1640
all 1641
v n18
s 1643
* 1644 5
s 1645
= 581 1646
imp 1647 89
all 1648
imp 1649 89
* 1 1646
+ 1651 240
= 17 1652
imp 1653 89
all 1654
imp 1655 89
imp 1656 89
imp 1650 1657
imp 1658 89
imp 1659 89
imp 1642 1660
imp 1661 89
imp 1662 89
imp 372 1663
imp 1664 89
imp 1665 89
all 1666
imp 1667 89
imp 1668 89
all 1669
imp 1670 89
v n19
= 169 1672
imp 1673 89
all 1674
imp 1675 89
imp 1676 396
all 1677
all 1678
s 1530
* 1680 5
s 1681
= 239 1682
imp 1683 89
all 1684
imp 1685 89
* 1 1682
+ 1687 127
= 17 1688
imp 1689 89
all 1690
imp 1691 89
imp 1692 89
imp 1686 1693
imp 1694 89
imp 1695 89
imp 1679 1696
imp 1697 89
imp 1698 89
imp 372 1699
imp 1700 89
imp 1701 89
all 1702
imp 1703 89
imp 1704 89
all 1705
imp 1706 89
imp 1707 1474
imp 1708 89
imp 1709 89
imp 1671 1710
imp 1711 89
imp 1712 89
imp 1634 1713
imp 1714 89
imp 1715 89
all 1716
imp 1717 89
imp 1718 89
all 1719
imp 1720 89
imp 1721 89
all 1722
imp 1723 89
imp 1724 89
all 1725
imp 1726 89
imp 1632 1727
imp 1728 89
imp 1627 1729
imp 1730 89
s 1277
* 1732 1174
s 1733
= 7 1734
imp 1735 89
all 1736
imp 1737 89
* 1 1734
+ 1739 5
= 1137 1740
imp 1741 89
all 1742
imp 1743 89
imp 1744 89
imp 1738 1745
imp 1746 89
= 573 82
imp 1748 89
imp 1747 1749
imp 1750 89
imp 1751 89
imp 1731 1752
imp 1753 89
imp 1754 89
imp 1621 1755
imp 1756 89
imp 1757 89
imp 1601 1758
imp 1759 89
imp 1760 89
imp 1565 1761
imp 1762 89
imp 1763 89
all 1764
imp 1765 89
imp 1766 89
all 1767
imp 1768 89
imp 1769 89
all 1770
imp 1771 89
imp 1772 89
all 1773
imp 1774 89
imp 1775 89
all 1776
hyp
* 240 112
* 146 5
= 1779 1780
* 457 127
* 1779 17
= 1782 1783
* 494 240
* 1782 112
= 1785 1786
* 610 457
* 1785 127
= 1788 1789
* 573 494
* 1788 240
= 1791 1792
* 1135 610
= 1794 1
* 82 112
* 763 5
* 1797 127
= 1798 1
* 1797 1
* 1609 17
* 1801 5
= 1802 1
* 127 5
* 1804 1
* 1 17
* 1806 5
* 1791 457
= 1807 1808
= 1 240
+ 1732 1
= 1811 1540
imp 1812 89
all 1813
imp 1814 89
+ 1545 1277
= 17 1816
imp 1817 89
all 1818
imp 1819 89
imp 1820 89
imp 1815 1821
imp 1822 89
imp 1823 89
imp 1537 1824
imp 1825 89
imp 1826 89
imp 372 1827
imp 1828 89
imp 1829 89
all 1830
imp 1831 89
imp 1832 89
all 1833
imp 1834 89
= 169 1643
imp 1836 89
all 1837
imp 1838 89
imp 1839 396
all 1840
all 1841
+ 611 1
v n16
s 1844
* 1845 5
s 1846
= 1843 1847
imp 1848 89
all 1849
imp 1850 89
* 1 1847
+ 1852 610
= 17 1853
imp 1854 89
all 1855
imp 1856 89
imp 1857 89
imp 1851 1858
imp 1859 89
imp 1860 89
imp 1842 1861
imp 1862 89
imp 1863 89
imp 372 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
= 400 1847
imp 1873 89
all 1874
imp 1875 89
+ 1852 112
= 17 1877
imp 1878 89
all 1879
imp 1880 89
imp 1881 89
imp 1876 1882
imp 1883 89
imp 1884 89
imp 1842 1885
imp 1886 89
imp 1887 89
imp 372 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
imp 1893 89
all 1894
imp 1895 89
= 240 1
imp 1896 1897
imp 1872 1898
= 400 1682
imp 1900 89
all 1901
imp 1902 89
+ 1687 112
= 17 1904
imp 1905 89
all 1906
imp 1907 89
imp 1908 89
imp 1903 1909
imp 1910 89
imp 1911 89
imp 1679 1912
imp 1913 89
imp 1914 89
imp 372 1915
imp 1916 89
imp 1917 89
all 1918
imp 1919 89
imp 1920 89
all 1921
imp 1922 89
imp 1923 104
imp 1707 1924
all 1925
spec 567 1182 1778
spec 1926 127 1927
spec 1899 610 1928
mp 1565 1929 1778
mp 1835 1930 1778
refl 127
law 1932
subst 1810 127 610 1931 1933
* 573 1
* 1935 5
= 1936 1808
= 1 17
= 457 0
imp 1626 1939
* 59 1135
= 1941 17
imp 1942 89
imp 1244 1943
imp 1944 89
imp 1945 89
imp 1707 1946
imp 1947 89
imp 1948 89
imp 1671 1949
imp 1950 89
imp 1951 89
imp 1634 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 89
all 1961
imp 1962 89
imp 1963 89
all 1964
imp 1965 89
imp 1632 1966
imp 1967 89
imp 1940 1968
imp 1969 89
+ 1146 1
= 1971 1182
imp 1972 89
all 1973
imp 1974 89
imp 1975 1603
+ 1182 1
= 1977 1145
imp 1978 89
all 1979
imp 1980 89
+ 1137 112
= 1982 1844
v n21
= 169 1984
imp 1985 89
all 1986
imp 1987 89
imp 1988 396
all 1989
all 1990
s 1672
* 1992 5
s 1993
= 581 1994
imp 1995 89
all 1996
imp 1997 89
* 1 1994
+ 1999 240
= 17 2000
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 1998 2005
imp 2006 89
imp 2007 89
imp 1991 2008
imp 2009 89
imp 2010 89
imp 372 2011
imp 2012 89
imp 2013 89
all 2014
imp 2015 89
imp 2016 89
all 2017
imp 2018 89
= 239 1646
imp 2020 89
all 2021
imp 2022 89
+ 1651 127
= 17 2024
imp 2025 89
all 2026
imp 2027 89
imp 2028 89
imp 2023 2029
imp 2030 89
imp 2031 89
imp 1642 2032
imp 2033 89
imp 2034 89
imp 372 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 2040 89
all 2041
imp 2042 89
* 59 457
= 2044 17
imp 2045 89
imp 1244 2046
imp 2047 89
imp 2048 89
imp 2043 2049
imp 2050 89
imp 2051 89
imp 2019 2052
imp 2053 89
imp 2054 89
imp 1983 2055
imp 2056 89
imp 2057 89
all 2058
imp 2059 89
imp 2060 89
all 2061
imp 2062 89
imp 2063 89
all 2064
imp 2065 89
imp 2066 89
all 2067
imp 2068 89
imp 1981 2069
imp 2070 89
imp 1976 2071
imp 2072 89
imp 1975 191
imp 2043 1369
imp 2075 89
imp 2076 89
imp 2019 2077
imp 2078 89
imp 2079 89
imp 1983 2080
imp 2081 89
imp 2082 89
all 2083
imp 2084 89
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
all 2089
imp 2090 89
imp 2091 89
all 2092
imp 2093 89
imp 1981 2094
imp 2095 89
imp 2074 2096
imp 2097 89
= 17 1
imp 2098 2099
imp 2073 2100
s 1174
+ 2102 1
= 2103 1145
imp 2104 89
all 2105
imp 2106 89
imp 2107 647
+ 1145 1
= 2109 1174
imp 2110 89
all 2111
imp 2112 89
+ 1844 112
= 2114 1530
v n22
= 169 2116
imp 2117 89
all 2118
imp 2119 89
imp 2120 396
all 2121
all 2122
s 1635
* 2124 5
s 2125
= 581 2126
imp 2127 89
all 2128
imp 2129 89
* 1 2126
+ 2131 240
= 17 2132
imp 2133 89
all 2134
imp 2135 89
imp 2136 89
imp 2130 2137
imp 2138 89
imp 2139 89
imp 2123 2140
imp 2141 89
imp 2142 89
imp 372 2143
imp 2144 89
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
all 2149
imp 2150 89
= 239 1994
imp 2152 89
all 2153
imp 2154 89
+ 1999 127
= 17 2156
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
imp 2155 2161
imp 2162 89
imp 2163 89
imp 1991 2164
imp 2165 89
imp 2166 89
imp 372 2167
imp 2168 89
imp 2169 89
all 2170
imp 2171 89
imp 2172 89
all 2173
imp 2174 89
imp 2175 1474
imp 2176 89
imp 2177 89
imp 2151 2178
imp 2179 89
imp 2180 89
imp 2115 2181
imp 2182 89
imp 2183 89
all 2184
imp 2185 89
imp 2186 89
all 2187
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 89
all 2193
imp 2194 89
imp 2113 2195
imp 2196 89
imp 2108 2197
imp 2198 89
imp 2107 191
imp 2175 1369
imp 2201 89
imp 2202 89
imp 2151 2203
imp 2204 89
imp 2205 89
imp 2115 2206
imp 2207 89
imp 2208 89
all 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 2217 89
all 2218
imp 2219 89
imp 2113 2220
imp 2221 89
imp 2200 2222
imp 2223 89
imp 2224 104
imp 2199 2225
all 2226
+ 1538 1
= 2228 112
imp 2229 89
all 2230
imp 2231 89
imp 2232 647
= 113 1137
imp 2234 89
all 2235
imp 2236 89
= 1408 1643
v n23
= 169 2239
imp 2240 89
all 2241
imp 2242 89
imp 2243 396
all 2244
all 2245
s 1984
* 2247 5
s 2248
= 581 2249
imp 2250 89
all 2251
imp 2252 89
* 1 2249
+ 2254 240
= 17 2255
imp 2256 89
all 2257
imp 2258 89
imp 2259 89
imp 2253 2260
imp 2261 89
imp 2262 89
imp 2246 2263
imp 2264 89
imp 2265 89
imp 372 2266
imp 2267 89
imp 2268 89
all 2269
imp 2270 89
imp 2271 89
all 2272
imp 2273 89
imp 2274 1477
imp 2275 89
imp 2276 89
imp 2238 2277
imp 2278 89
imp 2279 89
all 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 89
all 2289
imp 2290 89
imp 2237 2291
imp 2292 89
imp 2233 2293
imp 2294 89
imp 2232 191
imp 2274 1502
imp 2297 89
imp 2298 89
imp 2238 2299
imp 2300 89
imp 2301 89
all 2302
imp 2303 89
imp 2304 89
all 2305
imp 2306 89
imp 2307 89
all 2308
imp 2309 89
imp 2310 89
all 2311
imp 2312 89
imp 2237 2313
imp 2314 89
imp 2296 2315
imp 2316 89
imp 2317 104
imp 2295 2318
all 2319
all 2320
spec 1528 1277 1778
spec 2321 1135 2322
spec 2227 5 2323
spec 2101 457 2324
mp 1731 2325 1778
mp 1970 2326 1778
refl 5
law 2328
subst 1938 5 457 2327 2329
* 1791 1
= 2331 1808
= 1 5
= 1573 1734
imp 2334 89
all 2335
imp 2336 89
+ 1739 457
= 1137 2338
imp 2339 89
all 2340
imp 2341 89
imp 2342 89
imp 2337 2343
imp 2344 89
* 1183 1137
s 2346
= 169 2347
imp 2348 89
all 2349
imp 2350 89
* 1 2347
+ 2352 17
= 1844 2353
imp 2354 89
all 2355
imp 2356 89
imp 2357 89
imp 2351 2358
imp 2359 89
= 7 2347
imp 2361 89
all 2362
imp 2363 89
+ 2352 5
= 1844 2365
imp 2366 89
all 2367
imp 2368 89
imp 2369 89
imp 2364 2370
imp 2371 89
imp 2372 104
imp 2360 2373
* 1146 1844
s 2375
= 169 2376
imp 2377 89
all 2378
imp 2379 89
* 1 2376
+ 2381 17
= 1530 2382
imp 2383 89
all 2384
imp 2385 89
imp 2386 89
imp 2380 2387
imp 2388 89
= 7 2376
imp 2390 89
all 2391
imp 2392 89
+ 2381 5
= 1530 2394
imp 2395 89
all 2396
imp 2397 89
imp 2398 89
imp 2393 2399
imp 2400 89
imp 2401 104
imp 2389 2402
all 2403
* 261 1530
s 2405
= 169 2406
imp 2407 89
all 2408
imp 2409 89
* 1 2406
+ 2411 17
= 1643 2412
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
imp 2410 2417
imp 2418 89
= 7 2406
imp 2420 89
all 2421
imp 2422 89
+ 2411 5
= 1643 2424
imp 2425 89
all 2426
imp 2427 89
imp 2428 89
imp 2423 2429
imp 2430 89
imp 2431 104
imp 2419 2432
all 2433
all 2434
= 1672 329
imp 2436 89
all 2437
imp 2438 89
imp 2439 89
imp 327 2440
imp 2441 89
= 1672 341
imp 2443 89
all 2444
imp 2445 89
imp 2446 89
imp 340 2447
imp 2448 89
imp 2449 104
imp 2442 2450
all 2451
all 2452
all 2453
spec 354 1174 1778
spec 2454 1145 2455
spec 2435 1135 2456
spec 2404 1 2457
spec 2374 240 2458
mp 1747 2459 1778
mp 2345 2460 1778
refl 1
law 2462
subst 2333 1 240 2461 2463
refl 1792
law 2465
subst 2332 240 1 2464 2466
subst 1937 457 5 2330 2467
subst 1809 610 127 1934 2468
* 240 17
* 2470 5
= 1807 2471
= 1 1609
= 1811 1145
imp 2474 89
all 2475
imp 2476 89
= 1622 1174
imp 2478 89
all 2479
imp 2480 89
= 169 1845
imp 2482 89
all 2483
imp 2484 89
imp 2485 396
all 2486
all 2487
s 2102
* 2489 5
s 2490
= 1122 2491
imp 2492 89
all 2493
imp 2494 89
* 1 2491
+ 2496 494
= 17 2497
imp 2498 89
all 2499
imp 2500 89
imp 2501 89
imp 2495 2502
imp 2503 89
imp 2504 89
imp 2488 2505
imp 2506 89
imp 2507 89
imp 372 2508
imp 2509 89
imp 2510 89
all 2511
imp 2512 89
imp 2513 89
all 2514
imp 2515 89
imp 1127 191
= 428 240
imp 2518 89
all 2519
imp 2520 89
= 7 457
imp 2522 89
all 2523
imp 2524 89
* 240 5
+ 2526 1
= 2527 457
imp 2528 89
imp 2525 2529
imp 2530 89
imp 2531 89
all 2532
imp 2533 89
imp 2521 2534
imp 2535 89
imp 2517 2536
imp 2537 89
* 127 1
= 2539 240
imp 2538 2540
imp 2516 2541
imp 1872 2542
imp 2481 2543
= 1971 1137
imp 2545 89
all 2546
imp 2547 89
+ 1285 1
= 2549 1682
imp 2550 89
all 2551
imp 2552 89
+ 1687 573
= 17 2554
imp 2555 89
all 2556
imp 2557 89
imp 2558 89
imp 2553 2559
imp 2560 89
imp 2561 89
imp 1679 2562
imp 2563 89
imp 2564 89
imp 372 2565
imp 2566 89
imp 2567 89
all 2568
imp 2569 89
imp 2570 89
all 2571
imp 2572 89
= 169 1680
imp 2574 89
all 2575
imp 2576 89
imp 2577 396
all 2578
all 2579
s 1538
* 2581 5
s 2582
= 239 2583
imp 2584 89
all 2585
imp 2586 89
* 1 2583
+ 2588 127
= 17 2589
imp 2590 89
all 2591
imp 2592 89
imp 2593 89
imp 2587 2594
imp 2595 89
imp 2596 89
imp 2580 2597
imp 2598 89
imp 2599 89
imp 372 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 89
all 2606
imp 2607 89
= 657 494
imp 2609 89
imp 656 2610
imp 2611 89
imp 2612 89
all 2613
imp 2614 89
imp 652 2615
imp 2616 89
imp 648 2617
imp 2618 89
= 59 457
imp 2619 2620
imp 2608 2621
imp 2573 2622
imp 2548 2623
all 2624
= 2103 1844
imp 2626 89
all 2627
imp 2628 89
= 169 1644
imp 2630 89
all 2631
imp 2632 89
imp 2633 396
all 2634
all 2635
s 1845
* 2637 5
s 2638
= 239 2639
imp 2640 89
all 2641
imp 2642 89
* 1 2639
+ 2644 127
= 17 2645
imp 2646 89
all 2647
imp 2648 89
imp 2649 89
imp 2643 2650
imp 2651 89
imp 2652 89
imp 2636 2653
imp 2654 89
imp 2655 89
imp 372 2656
imp 2657 89
imp 2658 89
all 2659
imp 2660 89
imp 2661 89
all 2662
imp 2663 89
imp 2664 670
imp 1671 2665
imp 2629 2666
all 2667
all 2668
= 239 1530
imp 2670 89
all 2671
imp 2672 89
imp 2019 671
imp 2673 2674
all 2675
all 2676
all 2677
mp 678 1778 1778
spec 677 1182 2679
spec 2678 1135 2680
spec 2669 127 2681
spec 2625 112 2682
spec 2544 17 2683
mp 2477 2684 1778
mp 1565 2685 1778
mp 1601 2686 1778
mp 1621 2687 1778
refl 763
law 2689
subst 2473 763 127 2688 2690
refl 1805
law 2692
subst 2472 127 763 2691 2693
subst 1803 1805 1792 2469 2694
* 17 112
* 5 2696
* 1 2697
= 1 1802
* 2697 1
* 112 127
* 17 2701
* 2702 5
= 2703 1
* 1 2696
* 5 2705
* 5 2701
* 17 2707
= 2708 1
* 64 2696
* 5 17
* 2711 1
* 5 70
= 2712 2713
spec 86 1 1778
spec 85 5 2715
spec 2714 2696 2716
* 59 2696
* 69 2701
* 1 2701
= 2719 2720
= 70 1806
spec 66 5 1778
spec 2722 1 2723
refl 2718
law 2725
subst 2721 59 64 2724 2726
= 1 2719
* 148 1
* 112 59
= 2729 2730
all 2731
spec 86 5 1778
spec 2732 1 2733
spec 84 2696 2734
subst 2728 2718 2706 2735 2726
subst 2709 2718 2710 2727 2736
subst 2709 2710 2698 2717 2737
* 2696 1
* 5 2739
* 2701 5
* 17 2741
= 2742 70
= 2741 1
* 1 112
* 17 2745
* 5 127
* 112 2747
= 2748 1
* 1806 112
* 5 112
* 2751 1
* 5 708
= 2752 2753
spec 85 17 2715
spec 2754 112 2755
* 70 112
* 148 127
* 1 127
= 2758 2759
= 708 2745
spec 66 17 1778
spec 2761 1 2762
refl 2757
law 2764
subst 2760 70 1806 2763 2765
= 1 2758
* 127 59
= 1805 2768
all 2769
spec 86 17 1778
spec 2770 1 2771
spec 2731 112 2772
subst 2767 2757 2746 2773 2765
subst 2749 2757 2750 2766 2774
subst 2749 2750 2705 2756 2775
* 17 708
* 112 1804
= 2778 708
= 2539 2759
spec 66 112 1778
spec 2780 1 2781
refl 2777
law 2783
subst 2779 708 2745 2782 2784
* 2701 1
* 112 2539
= 2786 2787
spec 2770 112 2771
spec 2788 1 2789
subst 2744 2777 2746 2785 2790
subst 2744 2746 2705 2776 2791
refl 2740
law 2793
subst 2743 2739 2705 2792 2794
* 2702 1
* 17 2786
= 2796 2797
spec 2732 2696 2733
spec 2798 1 2799
subst 2704 2740 2706 2795 2800
subst 2704 2706 2698 2738 2801
= 1802 64
= 1801 1
* 2696 5
* 2701 17
= 2806 1
* 17 2751
* 17 127
* 112 2809
= 2810 1
* 2711 112
= 2739 2777
spec 2732 17 2733
spec 2813 112 2814
* 69 112
* 763 127
= 2817 2759
spec 2761 5 2762
refl 2816
law 2820
subst 2818 69 2711 2819 2821
= 1 2817
* 763 1
* 112 70
= 2824 2825
spec 2770 5 2771
spec 2826 112 2827
subst 2823 2816 2808 2828 2821
subst 2811 2816 2812 2822 2829
subst 2811 2812 2697 2815 2830
* 17 148
* 112 146
= 2833 708
spec 2780 5 2781
refl 2832
law 2836
subst 2834 148 2751 2835 2837
spec 2788 5 2789
subst 2807 2832 2808 2838 2839
subst 2807 2808 2697 2831 2840
= 1801 1806
spec 2780 17 2781
refl 1797
law 2844
subst 2842 763 2696 2843 2845
subst 2804 2805 2697 2841 2846
refl 1800
law 2848
subst 2803 1797 2697 2847 2849
subst 1803 2700 2698 2802 2850
subst 2699 1800 2698 2851 2849
* 1 2711
* 2853 112
* 2697 127
= 2855 1
* 1 2812
* 2696 127
* 5 2858
= 2859 59
refl 2857
law 2861
subst 2860 2812 2697 2815 2862
= 2700 2740
spec 85 2711 2715
spec 2864 112 2865
subst 2856 2857 2698 2863 2866
= 1798 2759
= 1797 1
= 2805 1
* 5 1806
= 2808 1
* 64 17
spec 2714 17 2716
* 59 17
= 2816 2745
refl 2875
law 2877
subst 2876 59 64 2724 2878
= 1 2816
spec 84 17 2734
subst 2880 2875 2871 2881 2878
subst 2872 2875 2873 2879 2882
subst 2872 2873 2853 2874 2883
= 2832 70
refl 2713
law 2886
subst 2885 70 1806 2763 2887
spec 2813 1 2814
subst 2870 2713 2871 2888 2889
subst 2870 2871 2853 2884 2890
= 1797 64
refl 82
law 2893
subst 2892 69 2711 2819 2894
subst 2869 2712 2853 2891 2895
refl 1796
law 2897
subst 2868 82 2853 2896 2898
subst 1799 2854 2698 2867 2899
subst 1799 2698 1800 2852 2900
subst 1799 1800 1792 2695 2901
* 1 610
= 2903 1798
= 1 1135
refl 573
law 2906
subst 2905 573 82 1778 2907
= 1800 1798
= 1 610
= 1 127
+ 1417 1
= 2912 1576
imp 2913 89
all 2914
imp 2915 89
+ 1581 1135
= 17 2917
imp 2918 89
all 2919
imp 2920 89
imp 2921 89
imp 2916 2922
imp 2923 89
imp 2924 89
imp 1572 2925
imp 2926 89
imp 2927 89
imp 372 2928
imp 2929 89
imp 2930 89
all 2931
imp 2932 89
imp 2933 89
all 2934
imp 2935 89
= 400 2491
imp 2937 89
all 2938
imp 2939 89
+ 2496 112
= 17 2941
imp 2942 89
all 2943
imp 2944 89
imp 2945 89
imp 2940 2946
imp 2947 89
imp 2948 89
imp 2488 2949
imp 2950 89
imp 2951 89
imp 372 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 89
all 2958
imp 2959 89
= 127 1
imp 2960 2961
imp 2516 2962
= 400 2583
imp 2964 89
all 2965
imp 2966 89
+ 2588 112
= 17 2968
imp 2969 89
all 2970
imp 2971 89
imp 2972 89
imp 2967 2973
imp 2974 89
imp 2975 89
imp 2580 2976
imp 2977 89
imp 2978 89
imp 372 2979
imp 2980 89
imp 2981 89
all 2982
imp 2983 89
imp 2984 89
all 2985
imp 2986 89
imp 2987 104
imp 2608 2988
all 2989
spec 567 1417 1778
spec 2990 112 2991
spec 2963 494 2992
mp 1601 2993 1778
mp 2936 2994 1778
refl 112
law 2996
subst 2911 112 494 2995 2997
refl 494
law 2999
subst 2910 494 112 2998 3000
subst 2909 112 494 3001 2898
subst 2904 82 573 2908 3002
subst 1795 1796 1792 2902 3003
intro 3004
mp 1748 1778 1778
intro 3006
intro 3007
mp 1750 1778 3008
intro 3009
dne 3010
mp 1748 3005 3011
intro 3012
mp 1747 1778 1778
intro 3014
intro 3015
mp 1750 1778 3016
intro 3017
dne 3018
mp 1747 3013 3019
intro 3020
mp 1751 1778 1778
intro 3022
intro 3023
mp 1753 1778 3024
intro 3025
dne 3026
mp 1751 3021 3027
intro 3028
mp 1731 1778 1778
intro 3030
intro 3031
mp 1753 1778 3032
intro 3033
dne 3034
mp 1731 3029 3035
intro 3036
mp 1754 1778 1778
intro 3038
intro 3039
mp 1756 1778 3040
intro 3041
dne 3042
mp 1754 3037 3043
intro 3044
mp 1621 1778 1778
intro 3046
intro 3047
mp 1756 1778 3048
intro 3049
dne 3050
mp 1621 3045 3051
intro 3052
mp 1757 1778 1778
intro 3054
intro 3055
mp 1759 1778 3056
intro 3057
dne 3058
mp 1757 3053 3059
intro 3060
mp 1601 1778 1778
intro 3062
intro 3063
mp 1759 1778 3064
intro 3065
dne 3066
mp 1601 3061 3067
intro 3068
mp 1760 1778 1778
intro 3070
intro 3071
mp 1762 1778 3072
intro 3073
dne 3074
mp 1760 3069 3075
intro 3076
mp 1565 1778 1778
intro 3078
intro 3079
mp 1762 1778 3080
intro 3081
dne 3082
mp 1565 3077 3083
intro 3084
mp 1763 3085 1778
mp 1793 1778 3086
intro 3087
gen 3088
mp 1765 1778 3089
intro 3090
dne 3091
mp 1790 1778 3092
intro 3093
gen 3094
mp 1768 1778 3095
intro 3096
dne 3097
mp 1787 1778 3098
intro 3099
gen 3100
mp 1771 1778 3101
intro 3102
dne 3103
mp 1784 1778 3104
intro 3105
gen 3106
mp 1774 1778 3107
intro 3108
dne 3109
mp 1781 1778 3110
intro 3111
gen 3112
mp 1777 1778 3113
intro 3114
dne 3115
intro 3116
intro 3117
intro 3118
intro 3119
intro 3120
intro 3121
gen 3122
gen 3123
gen 3124
gen 3125
gen 3126
gen 3127
gen 3128
gen 3129
gen 3130
gen 3131
intro 3132
intro 3133
imp 1402 89
= 581 5
imp 3136 89
all 3137
imp 3138 89
imp 3139 89
= 8 240
imp 3141 89
all 3142
imp 3143 89
imp 3140 3144
spec 682 112 1778
spec 3145 17 3146
mp 3135 3147 1778
= 400 1321
imp 3149 89
all 3150
imp 3151 89
+ 1326 112
= 17 3153
imp 3154 89
all 3155
imp 3156 89
imp 3157 89
imp 3152 3158
imp 3159 89
imp 3160 89
imp 1319 3161
imp 3162 89
imp 3163 89
imp 372 3164
imp 3165 89
imp 3166 89
all 3167
imp 3168 89
imp 3169 89
all 3170
imp 3171 89
imp 3172 89
all 3173
spec 1117 127 1778
= 112 17
= 127 112
imp 1244 89
all 3178
spec 1117 17 1778
= 240 127
= 69 193
imp 3182 89
all 3183
= 59 0
imp 3185 89
spec 198 59 1778
= 0 59
= 0 1
imp 3189 89
imp 699 3190
spec 189 0 1778
spec 3191 59 3192
= 428 148
imp 3194 89
all 3195
imp 3196 89
imp 699 3197
imp 884 3198
spec 706 5 1778
spec 3199 1 3200
= 400 1419
imp 3202 89
all 3203
imp 3204 89
+ 1424 112
= 17 3206
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
imp 3205 3211
imp 3212 89
imp 3213 89
imp 1416 3214
imp 3215 89
imp 3216 89
imp 372 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 699
spec 1120 457 1778
spec 3226 5 3227
mp 1468 3228 1778
mp 652 3201 3229
= 400 584
imp 3231 89
all 3232
imp 3233 89
+ 589 112
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3234 3240
imp 3241 89
imp 3242 89
imp 580 3243
imp 3244 89
imp 3245 89
imp 372 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 699
spec 1120 112 1778
spec 3255 1 3256
mp 1244 3257 1778
mp 699 3230 3258
mp 703 3193 3259
= 1 69
refl 59
law 3262
subst 3261 59 0 1778 3263
mp 3188 3260 3264
intro 3265
mp 3186 3187 3266
= 457 240
* 457 193
* 240 193
= 3269 3270
* 494 193
= 3272 3269
= 494 457
imp 3273 3274
* 610 193
= 3276 221
= 610 5
imp 3277 3278
all 3279
spec 229 457 1778
spec 3280 240 3281
spec 3275 1 3282
* 494 1
* 457 1
= 3284 3285
* 494 763
= 3287 1
* 69 457
* 240 69
* 763 494
= 3291 1
* 69 240
* 763 457
= 3294 1
* 17 240
* 5 3296
* 457 763
= 1 3298
= 3298 1
* 240 2711
* 457 2696
= 3302 1
* 5 2470
* 457 112
* 17 3305
= 3306 70
* 1 457
= 3285 3308
spec 66 240 1778
spec 3309 17 3310
refl 3304
law 3312
subst 3307 2470 3296 3311 3313
* 5 240
* 3315 17
* 17 457
* 3317 1
* 17 3285
= 3318 3319
spec 2732 240 2733
spec 3320 17 3321
* 2526 17
* 457 17
* 3324 112
= 3325 2745
spec 3309 5 3310
refl 3323
law 3328
subst 3326 2526 3315 3327 3329
= 1 3325
* 3324 1
* 457 70
= 3332 3333
* 494 5
* 3335 1
* 494 59
= 3336 3337
all 3338
spec 86 240 1778
spec 3339 5 3340
spec 3334 17 3341
subst 3331 3323 3301 3342 3329
subst 3303 3323 3316 3330 3343
subst 3303 3316 3304 3322 3344
subst 3303 3304 3297 3314 3345
= 3298 3285
refl 3290
law 3348
subst 3347 69 2711 2819 3349
subst 3300 3301 3297 3346 3350
subst 3299 3290 3297 3351 3349
* 2711 240
spec 2813 240 2814
= 3294 3308
refl 3293
law 3356
subst 3355 69 2711 2819 3357
subst 3295 3353 3297 3354 3358
subst 3295 3297 3290 3352 3359
= 1 3294
= 239 584
imp 3362 89
all 3363
imp 3364 89
+ 589 127
= 17 3366
imp 3367 89
all 3368
imp 3369 89
imp 3370 89
imp 3365 3371
imp 3372 89
imp 3373 89
imp 580 3374
imp 3375 89
imp 3376 89
imp 372 3377
imp 3378 89
imp 3379 89
all 3380
imp 3381 89
imp 3382 89
all 3383
imp 3384 89
= 169 1145
imp 3386 89
all 3387
imp 3388 89
imp 3389 396
all 3390
all 3391
* 1732 5
s 3393
= 1573 3394
imp 3395 89
all 3396
imp 3397 89
* 1 3394
+ 3399 457
= 17 3400
imp 3401 89
all 3402
imp 3403 89
imp 3404 89
imp 3398 3405
imp 3406 89
imp 3407 89
imp 3392 3408
imp 3409 89
imp 3410 89
imp 372 3411
imp 3412 89
imp 3413 89
all 3414
imp 3415 89
imp 3416 89
all 3417
imp 3418 89
+ 494 127
= 3420 610
= 2549 610
imp 3422 89
all 3423
imp 3424 89
= 240 0
imp 3425 3426
+ 610 1
= 3428 573
imp 3429 89
all 3430
imp 3431 89
+ 1277 112
= 3433 1182
= 581 1540
imp 3435 89
all 3436
imp 3437 89
+ 1545 240
= 17 3439
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
imp 3438 3444
imp 3445 89
imp 3446 89
imp 1537 3447
imp 3448 89
imp 3449 89
imp 372 3450
imp 3451 89
imp 3452 89
all 3453
imp 3454 89
imp 3455 89
all 3456
imp 3457 89
= 169 1844
imp 3459 89
all 3460
imp 3461 89
imp 3462 396
all 3463
all 3464
* 2102 5
s 3466
= 239 3467
imp 3468 89
all 3469
imp 3470 89
* 1 3467
+ 3472 127
= 17 3473
imp 3474 89
all 3475
imp 3476 89
imp 3477 89
imp 3471 3478
imp 3479 89
imp 3480 89
imp 3465 3481
imp 3482 89
imp 3483 89
imp 372 3484
imp 3485 89
imp 3486 89
all 3487
imp 3488 89
imp 3489 89
all 3490
imp 3491 89
* 59 573
= 3493 17
imp 3494 89
imp 1244 3495
imp 3496 89
imp 3497 89
imp 3492 3498
imp 3499 89
imp 3500 89
imp 3458 3501
imp 3502 89
imp 3503 89
imp 3434 3504
imp 3505 89
imp 3506 89
all 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
imp 3515 89
all 3516
imp 3517 89
imp 3432 3518
imp 3519 89
imp 3427 3520
imp 3521 89
= 2912 573
imp 3523 89
all 3524
imp 3525 89
imp 3526 1939
+ 573 1
= 3528 1135
imp 3529 89
all 3530
imp 3531 89
+ 1182 112
= 3533 1145
= 581 1847
imp 3535 89
all 3536
imp 3537 89
+ 1852 240
= 17 3539
imp 3540 89
all 3541
imp 3542 89
imp 3543 89
imp 3538 3544
imp 3545 89
imp 3546 89
imp 1842 3547
imp 3548 89
imp 3549 89
imp 372 3550
imp 3551 89
imp 3552 89
all 3553
imp 3554 89
imp 3555 89
all 3556
imp 3557 89
= 239 1540
imp 3559 89
all 3560
imp 3561 89
+ 1545 127
= 17 3563
imp 3564 89
all 3565
imp 3566 89
imp 3567 89
imp 3562 3568
imp 3569 89
imp 3570 89
imp 1537 3571
imp 3572 89
imp 3573 89
imp 372 3574
imp 3575 89
imp 3576 89
all 3577
imp 3578 89
imp 3579 89
all 3580
imp 3581 89
imp 3582 1946
imp 3583 89
imp 3584 89
imp 3558 3585
imp 3586 89
imp 3587 89
imp 3534 3588
imp 3589 89
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
all 3594
imp 3595 89
imp 3596 89
all 3597
imp 3598 89
imp 3599 89
all 3600
imp 3601 89
imp 3532 3602
imp 3603 89
imp 3527 3604
imp 3605 89
+ 610 240
= 3607 573
= 1122 1185
imp 3609 89
all 3610
imp 3611 89
+ 1190 494
= 17 3613
imp 3614 89
all 3615
imp 3616 89
imp 3617 89
imp 3612 3618
imp 3619 89
imp 3620 89
imp 1181 3621
imp 3622 89
imp 3623 89
imp 372 3624
imp 3625 89
imp 3626 89
all 3627
imp 3628 89
imp 3629 89
all 3630
imp 3631 89
* 708 457
= 3633 127
imp 3172 3634
imp 3419 3635
imp 3632 3636
imp 3608 3637
imp 3606 3638
= 1811 1135
imp 3640 89
all 3641
imp 3642 89
= 494 0
imp 3643 3644
+ 1135 1
= 3646 1277
imp 3647 89
all 3648
imp 3649 89
+ 1145 112
= 3651 1174
= 581 1682
imp 3653 89
all 3654
imp 3655 89
+ 1687 240
= 17 3657
imp 3658 89
all 3659
imp 3660 89
imp 3661 89
imp 3656 3662
imp 3663 89
imp 3664 89
imp 1679 3665
imp 3666 89
imp 3667 89
imp 372 3668
imp 3669 89
imp 3670 89
all 3671
imp 3672 89
imp 3673 89
all 3674
imp 3675 89
= 239 1847
imp 3677 89
all 3678
imp 3679 89
+ 1852 127
= 17 3681
imp 3682 89
all 3683
imp 3684 89
imp 3685 89
imp 3680 3686
imp 3687 89
imp 3688 89
imp 1842 3689
imp 3690 89
imp 3691 89
imp 372 3692
imp 3693 89
imp 3694 89
all 3695
imp 3696 89
imp 3697 89
all 3698
imp 3699 89
* 59 1277
= 3701 17
imp 3702 89
imp 1244 3703
imp 3704 89
imp 3705 89
imp 3700 3706
imp 3707 89
imp 3708 89
imp 3676 3709
imp 3710 89
imp 3711 89
imp 3652 3712
imp 3713 89
imp 3714 89
all 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
imp 3650 3726
imp 3727 89
imp 3645 3728
imp 3729 89
+ 573 457
= 3731 1135
= 1843 1148
imp 3733 89
all 3734
imp 3735 89
+ 1153 610
= 17 3737
imp 3738 89
all 3739
imp 3740 89
imp 3741 89
imp 3736 3742
imp 3743 89
imp 3744 89
imp 1144 3745
imp 3746 89
imp 3747 89
imp 372 3748
imp 3749 89
imp 3750 89
all 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
= 400 1287
imp 3757 89
all 3758
imp 3759 89
+ 1292 112
= 17 3761
imp 3762 89
all 3763
imp 3764 89
imp 3765 89
imp 3760 3766
imp 3767 89
imp 3768 89
imp 1284 3769
imp 3770 89
imp 3771 89
imp 372 3772
imp 3773 89
imp 3774 89
all 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
* 59 494
= 3781 240
imp 3780 3782
imp 1210 3783
imp 3756 3784
imp 3732 3785
imp 3730 3786
all 3787
= 610 0
imp 1626 3789
* 59 1182
= 3791 17
imp 3792 89
imp 1244 3793
imp 3794 89
imp 3795 89
imp 1707 3796
imp 3797 89
imp 3798 89
imp 1671 3799
imp 3800 89
imp 3801 89
imp 1634 3802
imp 3803 89
imp 3804 89
all 3805
imp 3806 89
imp 3807 89
all 3808
imp 3809 89
imp 3810 89
all 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 1632 3816
imp 3817 89
imp 3790 3818
imp 3819 89
+ 1135 494
= 3821 1277
= 581 3467
imp 3823 89
all 3824
imp 3825 89
+ 3472 240
= 17 3827
imp 3828 89
all 3829
imp 3830 89
imp 3831 89
imp 3826 3832
imp 3833 89
imp 3834 89
imp 3465 3835
imp 3836 89
imp 3837 89
imp 372 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 3843 89
all 3844
imp 3845 89
= 239 1148
imp 3847 89
all 3848
imp 3849 89
+ 1153 127
= 17 3851
imp 3852 89
all 3853
imp 3854 89
imp 3855 89
imp 3850 3856
imp 3857 89
imp 3858 89
imp 1144 3859
imp 3860 89
imp 3861 89
imp 372 3862
imp 3863 89
imp 3864 89
all 3865
imp 3866 89
imp 3867 89
all 3868
imp 3869 89
imp 3225 1246
imp 3870 3871
imp 3846 3872
imp 3822 3873
imp 3820 3874
all 3875
all 3876
= 573 0
imp 1975 3878
* 59 1145
= 3880 17
imp 3881 89
imp 1244 3882
imp 3883 89
imp 3884 89
imp 2043 3885
imp 3886 89
imp 3887 89
imp 2019 3888
imp 3889 89
imp 3890 89
imp 1983 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
imp 3899 89
all 3900
imp 3901 89
imp 3902 89
all 3903
imp 3904 89
imp 1981 3905
imp 3906 89
imp 3879 3907
imp 3908 89
imp 1244 3494
imp 3492 3910
imp 3458 3911
imp 3434 3912
imp 3909 3913
all 3914
all 3915
all 3916
imp 2107 1127
imp 2175 1250
imp 3919 89
imp 3920 89
imp 2151 3921
imp 3922 89
imp 3923 89
imp 2115 3924
imp 3925 89
imp 3926 89
all 3927
imp 3928 89
imp 3929 89
all 3930
imp 3931 89
imp 3932 89
all 3933
imp 3934 89
imp 3935 89
all 3936
imp 3937 89
imp 2113 3938
imp 3939 89
imp 3918 3940
imp 3941 89
imp 3582 1349
imp 3558 3943
imp 3534 3944
imp 3942 3945
all 3946
all 3947
all 3948
all 3949
= 2228 457
imp 3951 89
all 3952
imp 3953 89
imp 3954 1127
= 1129 1137
imp 3956 89
all 3957
imp 3958 89
= 1134 1643
imp 2274 1253
imp 3961 89
imp 3962 89
imp 3960 3963
imp 3964 89
imp 3965 89
all 3966
imp 3967 89
imp 3968 89
all 3969
imp 3970 89
imp 3971 89
all 3972
imp 3973 89
imp 3974 89
all 3975
imp 3976 89
imp 3959 3977
imp 3978 89
imp 3955 3979
imp 3980 89
= 1275 1174
imp 3676 1350
imp 3982 3983
imp 3981 3984
all 3985
all 3986
all 3987
all 3988
all 3989
spec 1359 610 1778
spec 3990 494 3991
spec 3950 240 3992
spec 3917 127 3993
spec 3877 112 3994
spec 3788 17 3995
spec 3639 5 3996
mp 3522 3997 1778
mp 3421 3998 1778
mp 3419 3999 1778
mp 1444 4000 1778
mp 3385 4001 1778
subst 3361 3293 112 4002 3357
subst 2961 3293 3290 3360 4003
imp 3425 1939
imp 3492 1946
imp 4006 89
imp 4007 89
imp 3458 4008
imp 4009 89
imp 4010 89
imp 3434 4011
imp 4012 89
imp 4013 89
all 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
imp 4019 89
all 4020
imp 4021 89
imp 4022 89
all 4023
imp 4024 89
imp 3432 4025
imp 4026 89
imp 4005 4027
imp 4028 89
imp 3526 3644
imp 3582 3706
imp 4031 89
imp 4032 89
imp 3558 4033
imp 4034 89
imp 4035 89
imp 3534 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
all 4045
imp 4046 89
imp 4047 89
all 4048
imp 4049 89
imp 3532 4050
imp 4051 89
imp 4030 4052
imp 4053 89
* 708 494
= 4055 127
imp 3172 4056
imp 3419 4057
imp 3632 4058
imp 3608 4059
imp 4054 4060
imp 3643 3789
imp 3700 3796
imp 4063 89
imp 4064 89
imp 3676 4065
imp 4066 89
imp 4067 89
imp 3652 4068
imp 4069 89
imp 4070 89
all 4071
imp 4072 89
imp 4073 89
all 4074
imp 4075 89
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
all 4080
imp 4081 89
imp 3650 4082
imp 4083 89
imp 4062 4084
imp 4085 89
= 1245 240
imp 3780 4087
imp 1210 4088
imp 3756 4089
imp 3732 4090
imp 4086 4091
all 4092
imp 1626 3878
imp 1707 3885
imp 4095 89
imp 4096 89
imp 1671 4097
imp 4098 89
imp 4099 89
imp 1634 4100
imp 4101 89
imp 4102 89
all 4103
imp 4104 89
imp 4105 89
all 4106
imp 4107 89
imp 4108 89
all 4109
imp 4110 89
imp 4111 89
all 4112
imp 4113 89
imp 1632 4114
imp 4115 89
imp 4094 4116
imp 4117 89
imp 3225 3494
imp 3870 4119
imp 3846 4120
imp 3822 4121
imp 4118 4122
all 4123
all 4124
= 1135 0
imp 1975 4126
* 59 1174
= 4128 17
imp 4129 89
imp 1244 4130
imp 4131 89
imp 4132 89
imp 2043 4133
imp 4134 89
imp 4135 89
imp 2019 4136
imp 4137 89
imp 4138 89
imp 1983 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
imp 4147 89
all 4148
imp 4149 89
imp 4150 89
all 4151
imp 4152 89
imp 1981 4153
imp 4154 89
imp 4127 4155
imp 4156 89
imp 1244 1942
imp 3492 4158
imp 3458 4159
imp 3434 4160
imp 4157 4161
all 4162
all 4163
all 4164
spec 3950 457 3992
spec 4165 127 4166
spec 4125 112 4167
spec 4093 17 4168
spec 4061 5 4169
mp 4029 4170 1778
mp 3421 4171 1778
mp 3419 4172 1778
mp 1444 4173 1778
mp 3385 4174 1778
subst 3292 112 3290 4004 4175
* 5 3317
= 1 3291
* 2711 457
spec 2813 457 2814
* 1 494
= 3291 4181
refl 3289
law 4183
subst 4182 69 2711 2819 4184
subst 3292 4179 4177 4180 4185
subst 4178 3289 4177 4186 4184
* 457 2711
* 494 2696
= 4189 1
* 5 3324
* 494 112
* 17 4192
= 4193 70
= 3284 4181
spec 66 457 1778
spec 4195 17 4196
refl 4191
law 4198
subst 4194 3324 3317 4197 4199
* 5 457
* 4201 17
* 17 494
* 4203 1
* 17 3284
= 4204 4205
spec 2732 457 2733
spec 4206 17 4207
* 457 5
* 4209 17
* 494 17
* 4211 112
= 4212 2745
spec 4195 5 4196
refl 4210
law 4215
subst 4213 4209 4201 4214 4216
= 1 4212
* 4211 1
* 494 70
= 4219 4220
* 610 5
* 4222 1
* 610 59
= 4223 4224
all 4225
spec 86 457 1778
spec 4226 5 4227
spec 4221 17 4228
subst 4218 4210 4188 4229 4216
subst 4190 4210 4202 4217 4230
subst 4190 4202 4191 4208 4231
subst 4190 4191 4177 4200 4232
= 3287 3284
* 457 69
refl 4235
law 4236
subst 4234 69 2711 2819 4237
subst 3288 4188 4177 4233 4238
subst 3288 4177 3289 4187 4239
subst 3288 3289 3290 4176 4240
subst 3286 69 193 1778 4241
mp 3271 3283 4242
mp 3268 1778 4243
intro 4244
gen 4245
mp 3184 3267 4246
intro 4247
dne 4248
mp 3181 1778 4249
intro 4250
gen 4251
mp 3179 3180 4252
intro 4253
dne 4254
mp 3177 1778 4255
intro 4256
gen 4257
mp 3174 3175 4258
intro 4259
dne 4260
mp 3176 1778 4261
intro 4262
gen 4263
mp 3174 3175 4264
intro 4265
dne 4266
mp 37 1778 4267
intro 4268
gen 4269
mp 1406 3148 4270
intro 4271
dne 4272
mp 104 1778 4273
intro 4274
= 581 127
imp 4276 89
all 4277
imp 4278 89
imp 4279 191
= 128 240
imp 4281 89
all 4282
imp 4283 89
+ 494 112
= 4285 610
= 581 3394
imp 4287 89
all 4288
imp 4289 89
+ 3399 240
= 17 4291
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 4290 4296
imp 4297 89
imp 4298 89
imp 3392 4299
imp 4300 89
imp 4301 89
imp 372 4302
imp 4303 89
imp 4304 89
all 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
= 239 1419
imp 4311 89
all 4312
imp 4313 89
+ 1424 127
= 17 4315
imp 4316 89
all 4317
imp 4318 89
imp 4319 89
imp 4314 4320
imp 4321 89
imp 4322 89
imp 1416 4323
imp 4324 89
imp 4325 89
imp 372 4326
imp 4327 89
imp 4328 89
all 4329
imp 4330 89
imp 4331 89
all 4332
imp 4333 89
imp 4334 1369
imp 4335 89
imp 4336 89
imp 4310 4337
imp 4338 89
imp 4339 89
imp 4286 4340
imp 4341 89
imp 4342 89
all 4343
imp 4344 89
imp 4345 89
all 4346
imp 4347 89
imp 4348 89
all 4349
imp 4350 89
imp 4351 89
all 4352
imp 4353 89
imp 4284 4354
imp 4355 89
imp 4280 4356
imp 4357 89
imp 4358 191
imp 4279 4359
= 1573 17
imp 4361 89
all 4362
imp 4363 89
imp 4364 191
= 25 457
imp 4366 89
all 4367
imp 4368 89
= 1275 573
= 581 1185
imp 4371 89
all 4372
imp 4373 89
+ 1190 240
= 17 4375
imp 4376 89
all 4377
imp 4378 89
imp 4379 89
imp 4374 4380
imp 4381 89
imp 4382 89
imp 1181 4383
imp 4384 89
imp 4385 89
imp 372 4386
imp 4387 89
imp 4388 89
all 4389
imp 4390 89
imp 4391 89
all 4392
imp 4393 89
imp 4394 1372
imp 4395 89
imp 4396 89
imp 4370 4397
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
imp 4408 89
all 4409
imp 4410 89
imp 4369 4411
imp 4412 89
imp 4365 4413
imp 4414 89
imp 4415 191
imp 4364 4416
all 4417
spec 1397 112 1778
spec 4418 17 4419
spec 4360 1 4420
mp 1402 4421 1778
mp 1523 4422 1778
subst 2333 1 0 4423 2463
spec 4360 5 4420
mp 1402 4425 1778
mp 1498 4426 1778
subst 2099 0 1 4424 4427
mp 104 1778 4428
intro 4429
mp 3135 4275 4430
intro 4431
dne 4432
intro 4433
intro 4434
gen 4435
gen 4436
gen 4437
gen 4438
mp 1529 3134 4439
intro 4440
mp 1365 1778 1778
intro 4442
intro 4443
mp 1392 1778 4444
intro 4445
dne 4446
mp 1364 4447 1778
intro 4448
intro 4449
gen 4450
gen 4451
gen 4452
mp 1398 4441 4453
intro 4454
mp 1271 1778 1778
intro 4456
intro 4457
mp 1273 1778 4458
intro 4459
dne 4460
spec 1131 112 1778
mp 1276 4462 1778
intro 4463
mp 1133 4461 4464
= 3293 112
= 3294 127
* 1609 494
= 4468 240
* 240 127
* 4470 610
= 4471 457
* 457 240
* 4473 573
= 4474 1
= 1 494
= 2549 1148
imp 4477 89
all 4478
imp 4479 89
+ 1153 573
= 17 4481
imp 4482 89
all 4483
imp 4484 89
imp 4485 89
imp 4480 4486
imp 4487 89
imp 4488 89
imp 1144 4489
imp 4490 89
imp 4491 89
imp 372 4492
imp 4493 89
imp 4494 89
all 4495
imp 4496 89
imp 4497 89
all 4498
imp 4499 89
= 2912 3467
imp 4501 89
all 4502
imp 4503 89
+ 3472 1135
= 17 4505
imp 4506 89
all 4507
imp 4508 89
imp 4509 89
imp 4504 4510
imp 4511 89
imp 4512 89
imp 3465 4513
imp 4514 89
imp 4515 89
imp 372 4516
imp 4517 89
imp 4518 89
all 4519
imp 4520 89
imp 4521 89
all 4522
imp 4523 89
= 400 3467
imp 4525 89
all 4526
imp 4527 89
+ 3472 112
= 17 4529
imp 4530 89
all 4531
imp 4532 89
imp 4533 89
imp 4528 4534
imp 4535 89
imp 4536 89
imp 3465 4537
imp 4538 89
imp 4539 89
imp 372 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
= 494 1
imp 4548 4549
imp 4524 4550
= 400 1540
imp 4552 89
all 4553
imp 4554 89
+ 1545 112
= 17 4556
imp 4557 89
all 4558
imp 4559 89
imp 4560 89
imp 4555 4561
imp 4562 89
imp 4563 89
imp 1537 4564
imp 4565 89
imp 4566 89
imp 372 4567
imp 4568 89
imp 4569 89
all 4570
imp 4571 89
imp 4572 89
all 4573
imp 4574 89
imp 4575 104
imp 3582 4576
all 4577
spec 567 1135 1778
spec 4578 457 4579
spec 4551 17 4580
mp 4500 4581 1778
mp 1173 4582 1778
refl 457
law 4584
subst 4476 457 17 4583 4585
* 1 240
* 4587 573
= 4588 112
= 1 457
= 1843 1185
imp 4591 89
all 4592
imp 4593 89
+ 1190 610
= 17 4595
imp 4596 89
all 4597
imp 4598 89
imp 4599 89
imp 4594 4600
imp 4601 89
imp 4602 89
imp 1181 4603
imp 4604 89
imp 4605 89
imp 372 4606
imp 4607 89
imp 4608 89
all 4609
imp 4610 89
imp 4611 89
all 4612
imp 4613 89
= 400 1148
imp 4615 89
all 4616
imp 4617 89
+ 1153 112
= 17 4619
imp 4620 89
all 4621
imp 4622 89
imp 4623 89
imp 4618 4624
imp 4625 89
imp 4626 89
imp 1144 4627
imp 4628 89
imp 4629 89
imp 372 4630
imp 4631 89
imp 4632 89
all 4633
imp 4634 89
imp 4635 89
all 4636
imp 4637 89
= 457 1
imp 4638 4639
imp 4500 4640
imp 4548 104
imp 3492 4642
all 4643
spec 567 573 1778
spec 4644 240 4645
spec 4641 5 4646
mp 4614 4647 1778
mp 1210 4648 1778
refl 240
law 4650
subst 4590 240 5 4649 4651
* 70 573
= 4653 112
= 1122 1419
imp 4655 89
all 4656
imp 4657 89
+ 1424 494
= 17 4659
imp 4660 89
all 4661
imp 4662 89
imp 4663 89
imp 4658 4664
imp 4665 89
imp 4666 89
imp 1416 4667
imp 4668 89
imp 4669 89
imp 372 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
= 1843 3394
imp 4679 89
all 4680
imp 4681 89
+ 3399 610
= 17 4683
imp 4684 89
all 4685
imp 4686 89
imp 4687 89
imp 4682 4688
imp 4689 89
imp 4690 89
imp 3392 4691
imp 4692 89
imp 4693 89
imp 372 4694
imp 4695 89
imp 4696 89
all 4697
imp 4698 89
imp 4699 89
all 4700
imp 4701 89
= 400 3394
imp 4703 89
all 4704
imp 4705 89
+ 3399 112
= 17 4707
imp 4708 89
all 4709
imp 4710 89
imp 4711 89
imp 4706 4712
imp 4713 89
imp 4714 89
imp 3392 4715
imp 4716 89
imp 4717 89
imp 372 4718
imp 4719 89
imp 4720 89
all 4721
imp 4722 89
imp 4723 89
all 4724
imp 4725 89
imp 4726 1897
imp 4702 4727
= 400 1185
imp 4729 89
all 4730
imp 4731 89
+ 1190 112
= 17 4733
imp 4734 89
all 4735
imp 4736 89
imp 4737 89
imp 4732 4738
imp 4739 89
imp 4740 89
imp 1181 4741
imp 4742 89
imp 4743 89
imp 372 4744
imp 4745 89
imp 4746 89
all 4747
imp 4748 89
imp 4749 89
all 4750
imp 4751 89
imp 4752 104
imp 1210 4753
all 4754
spec 567 494 1778
spec 4755 127 4756
spec 4728 1 4757
mp 4678 4758 1778
imp 902 396
all 4760
all 4761
* 261 5
s 4763
= 239 4764
imp 4765 89
all 4766
imp 4767 89
* 1 4764
+ 4769 127
= 17 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4768 4775
imp 4776 89
imp 4777 89
imp 4762 4778
imp 4779 89
imp 4780 89
imp 372 4781
imp 4782 89
imp 4783 89
all 4784
imp 4785 89
imp 4786 89
all 4787
imp 4788 89
+ 573 494
= 1134 4790
+ 1 127
+ 1 610
= 4792 4793
= 127 610
imp 4794 4795
+ 1 240
= 4797 13
= 240 5
imp 4798 4799
all 4800
spec 46 112 1778
spec 4801 494 4802
spec 4796 573 4803
+ 1135 127
= 4805 1
+ 1135 610
= 1 4807
refl 4790
law 4809
subst 4808 4790 1135 1778 4810
subst 4806 1135 4790 4811 1778
mp 4791 4804 4812
subst 4789 112 494 4813 1778
mp 3225 4759 4814
subst 1810 127 1 4815 1933
subst 4654 1 127 4816 1778
subst 4589 5 240 4652 4817
subst 4475 17 457 4586 4818
intro 4819
mp 1246 1778 1778
intro 4821
intro 4822
mp 1248 1778 4823
intro 4824
dne 4825
mp 1246 4820 4826
intro 4827
mp 1244 1778 1778
intro 4829
intro 4830
mp 1248 1778 4831
intro 4832
dne 4833
mp 1244 4828 4834
intro 4835
mp 1249 1778 1778
intro 4837
intro 4838
mp 1251 1778 4839
intro 4840
dne 4841
mp 1249 4836 4842
intro 4843
mp 1210 1778 1778
intro 4845
intro 4846
mp 1251 1778 4847
intro 4848
dne 4849
mp 1210 4844 4850
intro 4851
mp 1252 1778 1778
intro 4853
intro 4854
mp 1254 1778 4855
intro 4856
dne 4857
mp 1252 4852 4858
intro 4859
mp 1173 1778 1778
intro 4861
intro 4862
mp 1254 1778 4863
intro 4864
dne 4865
mp 1173 4860 4866
intro 4867
mp 1255 1778 1778
intro 4869
intro 4870
mp 1257 1778 4871
intro 4872
dne 4873
mp 1255 4868 4874
intro 4875
mp 1136 1778 1778
intro 4877
intro 4878
mp 1257 1778 4879
intro 4880
dne 4881
mp 1136 4876 4882
intro 4883
mp 1258 4884 1778
mp 4472 1778 4885
intro 4886
gen 4887
mp 1260 1778 4888
intro 4889
dne 4890
mp 4469 1778 4891
intro 4892
gen 4893
mp 1263 1778 4894
intro 4895
dne 4896
mp 4467 1778 4897
intro 4898
gen 4899
mp 1266 1778 4900
intro 4901
dne 4902
mp 4466 1778 4903
intro 4904
gen 4905
mp 1269 4465 4906
intro 4907
dne 4908
intro 4909
intro 4910
intro 4911
intro 4912
intro 4913
gen 4914
gen 4915
gen 4916
gen 4917
gen 4918
gen 4919
gen 4920
mp 1360 4455 4921
intro 4922
imp 493 699
all 4924
imp 1120 4925
all 4926
imp 424 699
all 4928
ind 1120
spec 426 1 1778
mp 424 4931 1778
subst 2333 1 51 4932 2463
spec 432 0 1778
subst 699 51 1 4933 4934
intro 4935
gen 4936
mp 4929 4930 4937
= 169 582
imp 4939 89
all 4940
imp 4941 89
imp 4942 396
all 4943
all 4944
s 241
* 4946 5
s 4947
= 400 4948
imp 4949 89
all 4950
imp 4951 89
* 1 4948
+ 4953 112
= 17 4954
imp 4955 89
all 4956
imp 4957 89
imp 4958 89
imp 4952 4959
imp 4960 89
imp 4961 89
imp 4945 4962
imp 4963 89
imp 4964 89
imp 372 4965
imp 4966 89
imp 4967 89
all 4968
imp 4969 89
imp 4970 89
all 4971
imp 4972 89
= 5 266
imp 4974 89
imp 1244 4975
imp 4976 89
imp 4977 89
all 4978
imp 4979 89
imp 4973 4980
spec 538 5 1778
spec 4981 1 4982
mp 493 4983 1778
subst 1938 5 529 1778 2329
= 428 261
imp 4986 89
all 4987
imp 4988 89
= 428 238
imp 4990 89
all 4991
imp 4992 89
= 428 246
imp 4994 89
all 4995
imp 4996 89
imp 699 4997
imp 4993 4998
spec 706 168 1778
spec 4999 1 5000
spec 432 17 1778
mp 4989 5001 5002
imp 1244 699
spec 5004 1 1778
mp 528 5005 1778
mp 699 5003 5006
subst 699 529 5 4985 5007
intro 5008
mp 530 1778 1778
intro 5010
intro 5011
mp 532 1778 5012
intro 5013
dne 5014
mp 530 5009 5015
intro 5016
mp 528 1778 1778
intro 5018
intro 5019
mp 532 1778 5020
intro 5021
dne 5022
mp 528 5017 5023
intro 5024
mp 533 5025 1778
mp 652 1778 5026
intro 5027
gen 5028
mp 535 4984 5029
intro 5030
dne 5031
intro 5032
gen 5033
intro 5034
gen 5035
mp 4927 4938 5036
mp 1121 4923 5037
intro 5038
imp 493 89
all 5040
imp 5041 89
imp 1117 5042
all 5043
imp 424 89
all 5045
imp 5046 89
ind 1117
spec 5045 51 1778
mp 695 5049 1778
intro 5050
mp 5047 5048 5051
imp 4973 89
all 5053
imp 5054 89
spec 5053 58 1778
* 241 112
s 5057
+ 5058 1
= 5059 4948
imp 5060 89
all 5061
imp 5062 89
+ 4953 5057
= 17 5064
imp 5065 89
all 5066
imp 5067 89
imp 5068 89
imp 5063 5069
imp 5070 89
imp 5071 89
imp 4945 5072
imp 5073 89
imp 5074 89
imp 372 5075
imp 5076 89
imp 5077 89
all 5078
imp 5079 89
imp 5080 89
all 5081
imp 5082 89
imp 528 5083
spec 1113 5 1778
spec 5084 1 5085
mp 1084 5086 1778
mp 1111 5056 5087
intro 5088
mp 5055 1778 5089
intro 5090
gen 5091
mp 1116 1778 5092
intro 5093
dne 5094
intro 5095
gen 5096
mp 5044 5052 5097
mp 1118 5039 5098
intro 5099
* 241 127
s 5101
+ 5102 1
= 5103 4948
imp 5104 89
all 5105
imp 5106 89
+ 4953 5101
= 17 5108
imp 5109 89
all 5110
imp 5111 89
imp 5112 89
imp 5107 5113
imp 5114 89
imp 5115 89
imp 4945 5116
imp 5117 89
imp 5118 89
imp 372 5119
imp 5120 89
imp 5121 89
all 5122
imp 5123 89
imp 5124 89
all 5125
imp 5126 89
* 458 240
s 5128
+ 5129 1
= 5130 621
imp 5131 89
all 5132
imp 5133 89
+ 626 5128
= 17 5135
imp 5136 89
all 5137
imp 5138 89
imp 5139 89
imp 5134 5140
imp 5141 89
imp 5142 89
imp 618 5143
imp 5144 89
imp 5145 89
imp 372 5146
imp 5147 89
imp 5148 89
all 5149
imp 5150 89
imp 5151 89
all 5152
imp 5153 89
= 7 791
imp 5155 89
all 5156
imp 5157 89
* 1 791
+ 5159 5
= 457 5160
imp 5161 89
all 5162
imp 5163 89
imp 5164 89
imp 5158 5165
imp 5166 89
imp 5167 307
imp 615 5168
all 5169
all 5170
imp 5171 89
imp 5142 5172
imp 5173 89
imp 5174 89
all 5175
imp 5176 89
imp 5177 89
all 5178
s 582
* 5180 5
s 5181
= 400 5182
imp 5183 89
all 5184
imp 5185 89
* 1 5182
+ 5187 112
= 17 5188
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
imp 5186 5193
imp 5194 89
= 169 1285
imp 5196 89
all 5197
imp 5198 89
imp 917 307
imp 5199 5200
all 5201
all 5202
imp 5203 89
imp 5195 5204
imp 5205 89
imp 5206 89
all 5207
imp 5208 89
imp 5209 89
all 5210
imp 5211 89
* 261 17
= 573 1005
imp 5214 89
all 5215
imp 5216 89
imp 5217 89
imp 1003 5218
imp 5219 89
imp 5220 307
imp 997 5221
all 5222
all 5223
imp 5224 89
imp 993 5225
imp 5226 89
imp 5227 89
all 5228
imp 5229 89
imp 5230 89
all 5231
imp 5232 89
all 5233
all 5234
spec 1028 5 1778
spec 5235 1 5236
spec 1026 261 5237
spec 5212 5213 5238
imp 5199 396
all 5240
all 5241
* 582 457
s 5243
+ 5244 1
= 5245 5182
imp 5246 89
all 5247
imp 5248 89
+ 5187 5243
= 17 5250
imp 5251 89
all 5252
imp 5253 89
imp 5254 89
imp 5249 5255
imp 5256 89
imp 5257 89
imp 5242 5258
imp 5259 89
imp 5260 89
imp 372 5261
imp 5262 89
imp 5263 89
all 5264
imp 5265 89
imp 5266 89
all 5267
imp 5268 89
= 169 1417
imp 5270 89
all 5271
imp 5272 89
imp 5273 396
all 5274
all 5275
* 611 494
s 5277
+ 5278 1
s 611
* 5280 5
s 5281
= 5279 5282
imp 5283 89
all 5284
imp 5285 89
* 1 5282
+ 5287 5277
= 17 5288
imp 5289 89
all 5290
imp 5291 89
imp 5292 89
imp 5286 5293
imp 5294 89
imp 5295 89
imp 5276 5296
imp 5297 89
imp 5298 89
imp 372 5299
imp 5300 89
imp 5301 89
all 5302
imp 5303 89
imp 5304 89
all 5305
imp 5306 89
= 112 365
imp 5308 89
all 5309
imp 5310 89
imp 5311 89
imp 363 5312
imp 5313 89
= 240 300
imp 5315 89
all 5316
imp 5317 89
imp 5318 89
imp 298 5319
imp 5320 89
= 240 388
imp 5322 89
all 5323
imp 5324 89
imp 5325 89
imp 386 5326
imp 5327 89
imp 5321 5328
imp 5199 5329
all 5330
all 5331
= 112 5250
imp 5333 89
all 5334
imp 5335 89
imp 5336 89
imp 5249 5337
imp 5338 89
imp 5339 89
imp 5332 5340
imp 5341 89
imp 5342 89
imp 5314 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
spec 5305 5 1778
spec 5346 1 1778
* 51 112
s 5351
= 357 5352
imp 5353 89
all 5354
imp 5355 89
* 1 5352
+ 5357 51
= 127 5358
imp 5359 89
all 5360
imp 5361 89
imp 5362 89
imp 5356 5363
imp 5364 89
= 428 458
imp 5366 89
all 5367
imp 5368 89
= 428 582
imp 5370 89
all 5371
imp 5372 89
* 51 127
s 5374
= 7 5375
imp 5376 89
all 5377
imp 5378 89
* 1 5375
+ 5380 5
= 240 5381
imp 5382 89
all 5383
imp 5384 89
imp 5385 89
imp 5379 5386
imp 5387 89
* 51 17
s 5389
= 7 5390
imp 5391 89
all 5392
imp 5393 89
* 1 5390
+ 5395 5
= 112 5396
imp 5397 89
all 5398
imp 5399 89
imp 5400 89
imp 5394 5401
imp 5402 89
imp 5388 5403
imp 5373 5404
spec 5170 0 1778
spec 5405 51 5406
spec 432 240 1778
mp 5369 5407 5408
mp 5365 5409 1778
mp 372 1778 5410
= 5 494
imp 5412 89
* 380 240
s 5414
= 379 5415
imp 5416 89
all 5417
imp 5418 89
* 1 5415
+ 5420 377
= 457 5421
imp 5422 89
all 5423
imp 5424 89
imp 5425 89
imp 5419 5426
imp 5427 89
+ 380 1
= 5429 611
imp 5430 89
all 5431
imp 5432 89
s 261
+ 5434 1
= 5435 1285
imp 5436 89
all 5437
imp 5438 89
* 5434 457
s 5440
= 7 5441
imp 5442 89
all 5443
imp 5444 89
* 1 5441
+ 5446 5
= 494 5447
imp 5448 89
all 5449
imp 5450 89
imp 5451 89
imp 5445 5452
imp 5453 89
* 5434 127
s 5455
= 7 5456
imp 5457 89
all 5458
imp 5459 89
* 1 5456
+ 5461 5
= 240 5462
imp 5463 89
all 5464
imp 5465 89
imp 5466 89
imp 5460 5467
imp 5468 89
imp 5454 5469
imp 5439 5470
imp 1012 5167
imp 5273 5472
all 5473
spec 5474 6 1778
spec 5471 58 5475
= 400 5
imp 5477 89
all 5478
imp 5479 89
= 5435 6
imp 5481 89
all 5482
imp 5483 89
imp 5480 5484
spec 175 6 1778
spec 5485 494 5486
mp 1214 5487 1778
mp 5433 5476 5488
= 400 573
imp 5490 89
all 5491
imp 5492 89
* 261 457
s 5494
= 7 5495
imp 5496 89
all 5497
imp 5498 89
* 1 5495
+ 5500 5
= 494 5501
imp 5502 89
all 5503
imp 5504 89
imp 5505 89
imp 5499 5506
imp 5507 89
+ 4764 1
= 5509 5441
imp 5510 89
all 5511
imp 5512 89
+ 5446 4763
= 494 5514
imp 5515 89
all 5516
imp 5517 89
imp 5518 89
imp 5513 5519
imp 5520 89
imp 5508 5521
imp 5493 5522
* 380 494
s 5524
= 379 5525
imp 5526 89
all 5527
imp 5528 89
* 1 5525
+ 5530 377
= 610 5531
imp 5532 89
all 5533
imp 5534 89
imp 5535 89
imp 5529 5536
imp 5537 89
imp 1012 5538
imp 1316 5539
all 5540
spec 5541 5 1778
spec 5523 1 5542
mp 1214 5543 1778
all 5474
= 169 1732
imp 5546 89
all 5547
imp 5548 89
imp 5549 1045
all 5550
all 5551
= 400 1285
imp 5553 89
all 5554
imp 5555 89
imp 348 5508
imp 5556 5557
imp 5552 5558
= 169 1183
imp 5560 89
all 5561
imp 5562 89
* 168 573
s 5564
= 7 5565
imp 5566 89
all 5567
imp 5568 89
* 1 5565
+ 5570 5
= 1135 5571
imp 5572 89
all 5573
imp 5574 89
imp 5575 89
imp 5569 5576
imp 5577 89
imp 5578 1012
imp 5563 5579
all 5580
all 5581
imp 5167 1012
imp 5273 5583
imp 5582 5584
all 5585
* 168 1135
s 5587
= 7 5588
imp 5589 89
all 5590
imp 5591 89
* 1 5588
+ 5593 5
= 1277 5594
imp 5595 89
all 5596
imp 5597 89
imp 5598 89
imp 5592 5599
imp 5600 89
imp 5601 1044
imp 902 5602
all 5603
all 5604
imp 917 1044
imp 1052 5606
imp 5605 5607
all 5608
all 5609
* 168 1277
s 5611
= 7 5612
imp 5613 89
all 5614
imp 5615 89
* 1 5612
+ 5617 5
= 1182 5618
imp 5619 89
all 5620
imp 5621 89
imp 5622 89
imp 5616 5623
imp 5624 89
= 1135 910
imp 5626 89
all 5627
imp 5628 89
imp 5629 89
imp 908 5630
imp 5631 89
imp 5625 5632
imp 902 5633
all 5634
all 5635
= 610 958
imp 5637 89
all 5638
imp 5639 89
imp 5640 89
imp 956 5641
imp 5642 89
imp 5643 5578
imp 1052 5644
imp 5636 5645
all 5646
all 5647
all 5648
* 168 1182
s 5650
= 7 5651
imp 5652 89
all 5653
imp 5654 89
* 1 5651
+ 5656 5
= 1145 5657
imp 5658 89
all 5659
imp 5660 89
imp 5661 89
imp 5655 5662
imp 5663 89
imp 5664 917
imp 902 5665
all 5666
all 5667
imp 1059 5601
imp 1052 5669
imp 5668 5670
all 5671
all 5672
all 5673
all 5674
= 1174 1037
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 1035 5680
imp 5681 89
imp 5682 917
imp 902 5683
all 5684
all 5685
= 1182 910
imp 5687 89
all 5688
imp 5689 89
imp 5690 89
imp 908 5691
imp 5692 89
imp 1059 5693
imp 1052 5694
imp 5686 5695
all 5696
all 5697
all 5698
all 5699
all 5700
spec 1068 240 1778
spec 5701 127 5702
spec 5675 112 5703
spec 5649 17 5704
spec 5610 582 5705
spec 5586 5 5706
spec 5559 1 5707
mp 5545 5708 1778
mp 615 5709 1778
mp 307 5710 1778
mp 5167 5544 5711
mp 5428 5489 5712
intro 5713
= 25 610
imp 5715 89
all 5716
imp 5717 89
imp 2099 89
imp 5719 5480
imp 121 5720
spec 210 5 1778
spec 5721 494 5722
= 400 6
imp 5724 89
all 5725
imp 5726 89
imp 5727 121
spec 722 5 1778
spec 5728 494 5729
mp 615 5730 1778
mp 5718 5723 5731
mp 5413 5732 1778
mp 1214 5714 5733
mp 395 1778 5734
intro 5735
* 6 17
s 5737
+ 5738 1
s 6
* 5740 127
s 5741
= 5739 5742
imp 5743 89
all 5744
imp 5745 89
* 1 5742
+ 5747 5737
= 240 5748
imp 5749 89
all 5750
imp 5751 89
imp 5752 89
imp 5746 5753
imp 5754 89
subst 1938 5 494 1778 2329
+ 1287 1
s 1285
* 5758 127
s 5759
= 5757 5760
imp 5761 89
all 5762
imp 5763 89
* 1 5760
+ 5765 1286
= 240 5766
imp 5767 89
all 5768
imp 5769 89
imp 5770 89
imp 5764 5771
imp 5772 89
* 611 112
s 5774
= 7 5775
imp 5776 89
all 5777
imp 5778 89
* 1 5775
+ 5780 5
= 127 5781
imp 5782 89
all 5783
imp 5784 89
imp 5785 89
imp 5779 5786
imp 5787 89
= 1122 5775
imp 5789 89
all 5790
imp 5791 89
+ 5780 494
= 127 5793
imp 5794 89
all 5795
imp 5796 89
imp 5797 89
imp 5792 5798
imp 5799 89
* 1285 127
s 5801
= 1843 5802
imp 5803 89
all 5804
imp 5805 89
* 1 5802
+ 5807 610
= 240 5808
imp 5809 89
all 5810
imp 5811 89
imp 5812 89
imp 5806 5813
imp 5814 89
= 7 5802
imp 5816 89
all 5817
imp 5818 89
+ 5807 5
= 240 5820
imp 5821 89
all 5822
imp 5823 89
imp 5824 89
imp 5819 5825
imp 5826 89
imp 5827 4549
imp 5815 5828
* 1417 240
s 5830
= 169 5831
imp 5832 89
all 5833
imp 5834 89
* 1 5831
+ 5836 17
= 457 5837
imp 5838 89
all 5839
imp 5840 89
imp 5841 89
imp 5835 5842
imp 5843 89
= 7 5831
imp 5845 89
all 5846
imp 5847 89
+ 5836 5
= 457 5849
imp 5850 89
all 5851
imp 5852 89
imp 5853 89
imp 5848 5854
imp 5855 89
imp 5856 104
imp 5844 5857
all 5858
= 169 5495
imp 5860 89
all 5861
imp 5862 89
+ 5500 17
= 494 5864
imp 5865 89
all 5866
imp 5867 89
imp 5868 89
imp 5863 5869
imp 5870 89
imp 5508 104
imp 5871 5872
all 5873
all 5874
= 610 329
imp 5876 89
all 5877
imp 5878 89
imp 5879 89
imp 327 5880
imp 5881 89
= 610 341
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 340 5887
imp 5888 89
imp 5889 104
imp 5882 5890
all 5891
all 5892
all 5893
spec 354 112 1778
spec 5894 17 5895
spec 5875 494 5896
spec 5859 457 5897
spec 5829 1 5898
* 611 240
s 5900
= 1122 5901
imp 5902 89
all 5903
imp 5904 89
* 1 5901
+ 5906 494
= 457 5907
imp 5908 89
all 5909
imp 5910 89
imp 5911 89
imp 5905 5912
imp 5913 89
= 1843 611
imp 5915 89
all 5916
imp 5917 89
= 2549 1285
imp 5919 89
all 5920
imp 5921 89
* 1285 457
s 5923
= 7 5924
imp 5925 89
all 5926
imp 5927 89
* 1 5924
+ 5929 5
= 494 5930
imp 5931 89
all 5932
imp 5933 89
imp 5934 89
imp 5928 5935
imp 5936 89
imp 5937 5827
imp 5922 5938
spec 5474 494 1778
spec 5939 457 5940
spec 92 582 1778
mp 5918 5941 5942
mp 5914 5943 1778
mp 5800 5899 5944
= 169 831
imp 5946 89
all 5947
imp 5948 89
* 1 831
+ 5950 17
= 240 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
subst 5958 5 494 1778 1778
mp 5788 5945 5959
subst 5773 457 1 5960 1778
subst 5755 494 5 5756 5961
mp 395 1778 5962
intro 5963
mp 5413 5736 5964
intro 5965
dne 5966
intro 5967
intro 5968
gen 5969
gen 5970
mp 618 1778 5971
mp 5142 5972 1778
intro 5973
mp 5145 5411 5974
intro 5975
mp 5148 5350 5976
intro 5977
mp 5348 5349 5978
intro 5979
intro 5980
mp 5171 1778 1778
intro 5982
intro 5983
mp 5173 1778 5984
intro 5985
dne 5986
mp 5171 5981 5987
intro 5988
mp 5142 1778 1778
intro 5990
intro 5991
mp 5173 1778 5992
intro 5993
dne 5994
mp 5142 5989 5995
intro 5996
mp 5174 5997 1778
mp 5307 1778 5998
intro 5999
gen 6000
mp 5176 1778 6001
intro 6002
dne 6003
mp 5269 1778 6004
intro 6005
gen 6006
mp 5179 5239 6007
intro 6008
dne 6009
intro 6010
mp 993 1778 1778
intro 6012
intro 6013
mp 1074 1778 6014
intro 6015
dne 6016
mp 993 6011 6017
intro 6018
mp 1072 1778 1778
intro 6020
intro 6021
mp 1074 1778 6022
intro 6023
dne 6024
mp 1072 6019 6025
intro 6026
mp 1075 1778 1778
intro 6028
intro 6029
mp 1077 1778 6030
intro 6031
dne 6032
mp 1075 6027 6033
intro 6034
mp 372 1778 1778
intro 6036
intro 6037
mp 1077 1778 6038
intro 6039
dne 6040
mp 372 6035 6041
intro 6042
mp 1078 6043 1778
mp 5154 1778 6044
intro 6045
gen 6046
mp 1080 1778 6047
intro 6048
dne 6049
mp 5127 1778 6050
intro 6051
gen 6052
mp 1083 1778 6053
intro 6054
dne 6055
intro 6056
gen 6057
gen 6058
mp 1114 5100 6059
intro 6060
* 261 494
s 6062
= 7 6063
imp 6064 89
all 6065
imp 6066 89
* 1 6063
+ 6068 5
= 610 6069
imp 6070 89
all 6071
imp 6072 89
imp 6073 89
imp 6067 6074
imp 6075 89
imp 6076 89
all 6077
imp 1044 89
all 6079
imp 6080 89
= 1135 300
imp 6082 89
all 6083
imp 6084 89
imp 6085 89
imp 298 6086
imp 6087 89
imp 6088 89
all 6089
imp 6090 89
all 6091
spec 455 457 1778
spec 6092 240 6093
spec 6081 5 6094
= 169 6063
imp 6096 89
all 6097
imp 6098 89
+ 6068 17
= 610 6100
imp 6101 89
all 6102
imp 6103 89
imp 6104 89
imp 6099 6105
imp 6106 89
* 238 610
s 6108
= 7 6109
imp 6110 89
all 6111
imp 6112 89
* 1 6109
+ 6114 5
= 573 6115
imp 6116 89
all 6117
imp 6118 89
imp 6119 89
imp 6113 6120
imp 6121 89
= 169 794
imp 6123 89
all 6124
imp 6125 89
* 1 794
+ 6127 17
= 457 6128
imp 6129 89
all 6130
imp 6131 89
imp 6132 89
imp 6126 6133
imp 6134 89
= 7 794
imp 6136 89
all 6137
imp 6138 89
+ 6127 5
= 457 6140
imp 6141 89
all 6142
imp 6143 89
imp 6144 89
imp 6139 6145
imp 6146 89
* 238 457
s 6148
= 169 6149
imp 6150 89
all 6151
imp 6152 89
* 1 6149
+ 6154 17
= 494 6155
imp 6156 89
all 6157
imp 6158 89
imp 6159 89
imp 6153 6160
imp 6161 89
= 7 6149
imp 6163 89
all 6164
imp 6165 89
+ 6154 5
= 494 6167
imp 6168 89
all 6169
imp 6170 89
imp 6171 89
imp 6166 6172
imp 6173 89
imp 6174 104
imp 6162 6175
* 241 494
s 6177
= 169 6178
imp 6179 89
all 6180
imp 6181 89
* 1 6178
+ 6183 17
= 610 6184
imp 6185 89
all 6186
imp 6187 89
imp 6188 89
imp 6182 6189
imp 6190 89
= 7 6178
imp 6192 89
all 6193
imp 6194 89
+ 6183 5
= 610 6196
imp 6197 89
all 6198
imp 6199 89
imp 6200 89
imp 6195 6201
imp 6202 89
imp 6203 104
imp 6191 6204
all 6205
* 261 610
s 6207
= 169 6208
imp 6209 89
all 6210
imp 6211 89
* 1 6208
+ 6213 17
= 573 6214
imp 6215 89
all 6216
imp 6217 89
imp 6218 89
imp 6212 6219
imp 6220 89
= 7 6208
imp 6222 89
all 6223
imp 6224 89
+ 6213 5
= 573 6226
imp 6227 89
all 6228
imp 6229 89
imp 6230 89
imp 6225 6231
imp 6232 89
imp 6233 104
imp 6221 6234
all 6235
all 6236
= 1135 329
imp 6238 89
all 6239
imp 6240 89
imp 6241 89
imp 327 6242
imp 6243 89
= 1135 341
imp 6245 89
all 6246
imp 6247 89
imp 6248 89
imp 340 6249
imp 6250 89
imp 6251 104
imp 6244 6252
all 6253
all 6254
all 6255
spec 354 240 1778
spec 6256 127 6257
spec 6237 17 6258
spec 6206 1 6259
spec 6176 5 6260
= 400 127
imp 6262 89
all 6263
imp 6264 89
imp 6122 6174
imp 572 6266
imp 997 5579
all 6268
spec 6269 17 1778
spec 6267 1 6270
mp 6265 6271 1778
mp 6076 6272 1778
mp 6147 6261 6273
mp 6135 6274 1778
subst 6122 1 5 6275 1778
mp 6107 1778 6276
intro 6277
gen 6278
mp 6078 6095 6279
intro 6280
dne 6281
intro 6282
intro 6283
intro 6284
gen 6285
gen 6286
gen 6287
gen 6288
gen 6289
gen 6290
gen 6291
mp 1069 6061 6292
intro 6293
imp 778 737
imp 699 6295
all 6296
+ 240 17
+ 6298 1
= 6299 5
imp 6300 89
all 6301
imp 6302 89
imp 6303 89
imp 6297 6304
imp 6305 89
imp 6306 89
imp 699 6307
imp 6308 89
imp 6309 89
all 6310
+ 1408 1
= 6312 5
imp 6313 89
all 6314
imp 6315 89
imp 6316 89
imp 740 6317
imp 6318 89
imp 6319 89
imp 699 6320
imp 6321 89
imp 6322 89
all 6323
imp 6324 89
spec 750 113 1778
spec 6325 5 6326
imp 1044 307
imp 498 6328
all 6329
all 6330
imp 6331 89
imp 551 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 1012 965
imp 997 6341
all 6342
all 6343
imp 6344 89
all 6345
+ 240 1
= 6347 5
imp 6348 89
all 6349
imp 6350 89
imp 3144 737
imp 699 6352
all 6353
= 1129 5
imp 6355 89
all 6356
imp 6357 89
imp 1044 965
imp 498 6359
all 6360
all 6361
imp 6362 89
all 6363
imp 6364 89
imp 6358 6365
imp 6354 6366
imp 699 6367
+ 494 1
= 6369 5
imp 6370 89
all 6371
imp 6372 89
imp 5578 965
imp 902 6374
all 6375
all 6376
imp 6377 89
all 6378
imp 6379 89
imp 6373 6380
imp 740 6381
imp 699 6382
all 6383
= 3428 5
imp 6385 89
all 6386
imp 6387 89
= 1277 910
imp 6389 89
all 6390
imp 6391 89
imp 6392 89
imp 908 6393
imp 6394 89
imp 6395 965
imp 902 6396
all 6397
all 6398
imp 6399 89
all 6400
imp 6401 89
imp 6388 6402
imp 740 6403
imp 699 6404
all 6405
all 6406
spec 978 127 1778
spec 6407 112 6408
spec 6384 17 6409
spec 6368 1 6410
mp 699 6411 1778
mp 6297 6412 1778
= 6347 6298
imp 6414 89
all 6415
imp 6416 89
= 1129 1408
imp 6418 89
all 6419
imp 6420 89
imp 6316 6358
imp 6421 6422
= 6369 17
imp 6424 89
all 6425
imp 6426 89
imp 108 6373
imp 6427 6428
all 6429
+ 127 5
spec 125 127 1778
spec 6430 6431 6432
spec 6423 1 6433
= 6431 6431
spec 6415 5 1778
refl 6431
law 6437
mp 6435 6436 6438
intro 6439
mp 6417 6434 6440
mp 6303 6441 1778
mp 6351 6413 6442
= 581 1219
imp 6444 89
all 6445
imp 6446 89
+ 1224 240
= 17 6448
imp 6449 89
all 6450
imp 6451 89
imp 6452 89
imp 6447 6453
imp 6454 89
imp 5578 307
imp 1214 6456
all 6457
all 6458
imp 6459 89
imp 6455 6460
imp 6461 89
imp 6462 89
all 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
= 239 5058
imp 6469 89
all 6470
imp 6471 89
* 1 5058
+ 6473 127
= 5 6474
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 6472 6479
imp 6480 89
= 127 5160
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 5158 6486
imp 6487 89
= 112 5160
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 5158 6493
imp 6494 89
imp 6488 6495
imp 498 6496
all 6497
all 6498
imp 6499 89
imp 6481 6500
imp 6501 89
imp 6502 89
all 6503
imp 3144 826
imp 699 6505
all 6506
= 8 457
imp 6508 89
all 6509
imp 6510 89
imp 6511 888
imp 699 6512
all 6513
* 458 127
s 6515
= 169 6516
imp 6517 89
all 6518
imp 6519 89
* 1 6516
+ 6521 17
= 5 6522
imp 6523 89
all 6524
imp 6525 89
imp 6526 89
imp 6520 6527
imp 6528 89
= 240 910
imp 6530 89
all 6531
imp 6532 89
imp 6533 89
imp 908 6534
imp 6535 89
imp 6536 924
imp 1214 6537
all 6538
all 6539
imp 6540 89
imp 6529 6541
imp 6542 89
imp 6543 89
all 6544
imp 6545 89
imp 734 6546
imp 6514 6547
imp 884 6548
imp 734 782
imp 699 6550
all 6551
= 5 6128
imp 6553 89
all 6554
imp 6555 89
imp 6556 89
imp 6126 6557
imp 6558 89
= 457 1005
imp 6560 89
all 6561
imp 6562 89
imp 6563 89
imp 1003 6564
imp 6565 89
= 112 1005
imp 6567 89
all 6568
imp 6569 89
imp 6570 89
imp 1003 6571
imp 6572 89
imp 6566 6573
imp 902 6574
all 6575
all 6576
imp 6577 89
imp 6559 6578
imp 6579 89
imp 6580 89
all 6581
imp 6582 89
imp 778 6583
imp 6552 6584
imp 774 6585
all 6586
spec 940 1 1778
spec 939 5 6588
spec 6587 112 6589
spec 6549 17 6590
mp 652 6591 1778
mp 6507 6592 1778
= 6312 17
imp 6594 89
all 6595
imp 6596 89
= 113 1408
imp 6598 89
all 6599
imp 6600 89
= 128 3420
imp 6602 89
all 6603
imp 6604 89
+ 3420 1
= 6606 5
imp 6607 89
all 6608
imp 6609 89
imp 6610 950
imp 6605 6611
= 6347 17
imp 6613 89
all 6614
imp 6615 89
imp 108 6351
imp 6616 6617
all 6618
spec 125 17 1778
spec 6619 6298 6620
spec 6612 5 6621
+ 17 240
= 6623 6298
spec 6599 240 1778
+ 1 112
= 113 6626
spec 15 17 1778
spec 6627 240 6628
mp 6624 6625 6629
intro 6630
mp 6601 6622 6631
mp 6597 6632 1778
mp 117 6593 6633
= 1573 584
imp 6635 89
all 6636
imp 6637 89
+ 589 457
= 17 6639
imp 6640 89
all 6641
imp 6642 89
imp 6643 89
imp 6638 6644
imp 6645 89
imp 5601 307
imp 577 6647
all 6648
all 6649
imp 6650 89
imp 6646 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 89
all 6657
imp 6658 89
spec 6657 1 1778
imp 1044 6495
imp 498 6661
all 6662
all 6663
imp 6664 89
imp 6481 6665
imp 6666 89
spec 6463 17 1778
mp 6481 1778 1778
= 400 610
imp 6670 89
all 6671
imp 6672 89
= 240 5501
imp 6674 89
all 6675
imp 6676 89
imp 6677 89
imp 5499 6678
imp 6679 89
= 127 5501
imp 6681 89
all 6682
imp 6683 89
imp 6684 89
imp 5499 6685
imp 6686 89
imp 6680 6687
imp 6673 6688
= 240 1005
imp 6690 89
all 6691
imp 6692 89
imp 6693 89
imp 1003 6694
imp 6695 89
imp 6566 6696
imp 577 6697
all 6698
spec 6699 5 1778
spec 6689 1 6700
mp 498 6701 1778
* 261 573
s 6703
= 7 6704
imp 6705 89
all 6706
imp 6707 89
* 1 6704
+ 6709 5
= 1135 6710
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
imp 6708 6715
imp 6716 89
imp 6717 6680
imp 6673 6718
imp 5601 6566
imp 577 6720
all 6721
spec 6722 5 1778
spec 6719 1 6723
mp 498 6724 1778
mp 1044 6725 1778
mp 6488 6702 6726
intro 6727
intro 6728
gen 6729
gen 6730
mp 6664 6669 6731
intro 6732
mp 6667 6668 6733
intro 6734
mp 6465 6660 6735
intro 6736
intro 6737
mp 6499 1778 1778
intro 6739
intro 6740
mp 6501 1778 6741
intro 6742
dne 6743
mp 6499 6738 6744
intro 6745
intro 6669
intro 6747
mp 6501 1778 6748
intro 6749
dne 6750
mp 6481 6746 6751
intro 6752
mp 6502 6753 1778
mp 6659 1778 6754
intro 6755
gen 6756
mp 6504 6634 6757
intro 6758
dne 6759
mp 6468 1778 6760
intro 6761
gen 6762
mp 6346 6443 6763
intro 6764
dne 6765
intro 6766
mp 6303 1778 1778
intro 6768
intro 6769
mp 6305 1778 6770
intro 6771
dne 6772
mp 6303 6767 6773
intro 6774
mp 6297 1778 1778
intro 6776
intro 6777
mp 6305 1778 6778
intro 6779
dne 6780
mp 6297 6775 6781
intro 6782
mp 6306 1778 1778
intro 6784
intro 6785
mp 6308 1778 6786
intro 6787
dne 6788
mp 6306 6783 6789
intro 6790
mp 699 1778 1778
intro 6792
intro 6793
mp 6308 1778 6794
intro 6795
dne 6796
mp 699 6791 6797
intro 6798
mp 6309 6799 1778
mp 6340 1778 6800
intro 6801
gen 6802
mp 6311 6327 6803
intro 6804
dne 6805
gen 6806
gen 6807
gen 6808
gen 6809
mp 1029 6294 6810
intro 6811
= 169 127
imp 6813 89
all 6814
imp 6815 89
imp 1012 6495
imp 6816 6817
all 6818
all 6819
imp 6820 89
all 6821
imp 6822 89
imp 734 6823
all 6824
= 25 17
imp 6826 89
all 6827
imp 6828 89
spec 6824 5 1778
spec 92 5 1778
mp 6829 6830 6831
intro 6832
= 169 238
imp 6834 89
all 6835
imp 6836 89
imp 6837 6817
all 6838
all 6839
imp 6840 89
all 6841
imp 6842 89
imp 656 6843
imp 6824 6844
all 6845
= 2 17
imp 6847 89
all 6848
imp 6849 89
imp 376 966
all 6851
all 6852
imp 6853 89
all 6854
imp 6855 89
imp 6850 6856
ind 6824
= 0 300
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
imp 298 6863
imp 6864 89
imp 5167 6865
imp 376 6866
all 6867
all 6868
spec 6854 0 1778
= 169 17
imp 6871 89
all 6872
imp 6873 89
spec 181 5 1778
= 400 0
imp 6876 89
all 6877
imp 6878 89
imp 97 5480
imp 6879 6880
= 239 17
imp 6882 89
all 6883
imp 6884 89
= 239 5
imp 6886 89
all 6887
imp 6888 89
imp 108 6889
imp 6885 6890
all 6891
spec 125 6 1778
spec 6892 0 6893
spec 6881 5 6894
mp 376 6895 1778
spec 97 5 1778
mp 6850 6896 6897
mp 6874 6875 6898
intro 6899
dne 6900
intro 6901
intro 6902
gen 6903
gen 6904
mp 6869 6870 6905
intro 6906
intro 6907
mp 6857 6858 6908
mp 734 1778 1778
= 169 241
imp 6911 89
all 6912
imp 6913 89
imp 1044 924
imp 6914 6915
all 6916
all 6917
imp 6918 89
all 6919
imp 6920 89
imp 5508 89
all 6922
imp 1012 89
all 6924
imp 6925 89
= 573 300
imp 6927 89
all 6928
imp 6929 89
imp 6930 89
imp 298 6931
imp 6932 89
imp 6933 89
all 6934
imp 6935 89
all 6936
spec 455 240 1778
spec 6937 127 6938
spec 6926 5 6939
imp 5578 6573
imp 462 6941
all 6942
all 6943
imp 6944 89
all 6945
imp 6946 89
* 238 240
s 6948
= 169 6949
imp 6950 89
all 6951
imp 6952 89
* 1 6949
+ 6954 17
= 5 6955
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 6953 6960
imp 6961 89
imp 6696 6573
imp 997 6963
all 6964
all 6965
imp 6966 89
imp 6962 6967
imp 6968 89
imp 6969 89
all 6970
imp 2620 89
all 6972
imp 6973 89
imp 3144 6974
imp 699 6975
all 6976
* 241 457
s 6978
= 169 6979
imp 6980 89
all 6981
imp 6982 89
* 1 6979
+ 6984 17
= 5 6985
imp 6986 89
all 6987
imp 6988 89
imp 6989 89
imp 6983 6990
imp 6991 89
= 457 1037
imp 6993 89
all 6994
imp 6995 89
imp 6996 89
imp 1035 6997
imp 6998 89
= 112 1037
imp 7000 89
all 7001
imp 7002 89
imp 7003 89
imp 1035 7004
imp 7005 89
imp 6999 7006
imp 498 7007
all 7008
all 7009
imp 7010 89
imp 6992 7011
imp 7012 89
imp 7013 89
all 7014
imp 7015 89
imp 3144 7016
imp 6977 7017
imp 2521 7018
= 428 457
imp 7020 89
all 7021
imp 7022 89
= 59 494
imp 7024 89
all 7025
imp 7026 89
imp 734 7027
imp 699 7028
all 7029
= 5 6100
imp 7031 89
all 7032
imp 7033 89
imp 7034 89
imp 6099 7035
imp 7036 89
= 494 5571
imp 7038 89
all 7039
imp 7040 89
imp 7041 89
imp 5569 7042
imp 7043 89
= 112 5571
imp 7045 89
all 7046
imp 7047 89
imp 7048 89
imp 5569 7049
imp 7050 89
imp 7044 7051
imp 902 7052
all 7053
all 7054
imp 7055 89
imp 7037 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 6511 7061
imp 7030 7062
imp 7023 7063
all 7064
= 610 910
imp 7066 89
all 7067
imp 7068 89
imp 7069 89
imp 908 7070
imp 7071 89
imp 7072 924
imp 902 7073
all 7074
all 7075
imp 7076 89
imp 898 7077
imp 7078 89
imp 7079 89
all 7080
imp 7081 89
imp 734 7082
imp 891 7083
imp 884 7084
all 7085
all 7086
spec 940 5 1778
spec 7087 112 7088
spec 7065 17 7089
spec 7019 1 7090
mp 774 7091 1778
= 8 494
imp 7093 89
all 7094
imp 7095 89
imp 7096 6974
imp 699 7097
spec 7098 1 1778
mp 699 7099 1778
= 128 457
imp 7101 89
all 7102
imp 7103 89
= 25 240
imp 7105 89
all 7106
imp 7107 89
imp 6351 108
imp 7108 7109
spec 125 1 1778
spec 124 112 7111
spec 7110 240 7112
mp 778 7113 1778
mp 7104 7114 1778
mp 6511 7100 7115
intro 7116
intro 7117
gen 7118
mp 785 7092 7119
= 6369 127
imp 7121 89
all 7122
imp 7123 89
imp 6388 108
imp 5718 7125
spec 124 457 7111
spec 7126 112 7127
* 238 494
s 7129
= 7 7130
imp 7131 89
all 7132
imp 7133 89
* 1 7130
+ 7135 5
= 610 7136
imp 7137 89
all 7138
imp 7139 89
imp 7140 89
imp 7134 7141
imp 7142 89
= 8 610
imp 7144 89
all 7145
imp 7146 89
imp 7143 7147
= 8 573
imp 7149 89
all 7150
imp 7151 89
imp 1044 7152
all 7153
= 8 1135
imp 7155 89
all 7156
imp 7157 89
imp 6088 7158
all 7159
all 7160
spec 945 457 1778
spec 7161 240 7162
spec 7154 17 7163
spec 7148 1 7164
mp 5508 7165 1778
mp 7096 7128 7166
mp 7124 7167 1778
mp 778 7120 7168
imp 5601 7006
imp 4942 7170
all 7171
all 7172
imp 7173 89
all 7174
imp 7175 89
spec 7174 1 1778
= 5 240
imp 7178 89
= 400 494
imp 7180 89
all 7181
imp 7182 89
= 457 6226
imp 7184 89
all 7185
imp 7186 89
imp 7187 89
imp 6225 7188
imp 7189 89
= 127 6226
imp 7191 89
all 7192
imp 7193 89
imp 7194 89
imp 6225 7195
imp 7196 89
imp 7190 7197
imp 7183 7198
= 240 5571
imp 7200 89
all 7201
imp 7202 89
imp 7203 89
imp 5569 7204
imp 7205 89
imp 7044 7206
imp 1214 7207
all 7208
spec 7209 5 1778
spec 7199 1 7210
mp 997 7211 1778
* 261 1135
s 7213
= 7 7214
imp 7215 89
all 7216
imp 7217 89
* 1 7214
+ 7219 5
= 1277 7220
imp 7221 89
all 7222
imp 7223 89
imp 7224 89
imp 7218 7225
imp 7226 89
imp 7227 7190
imp 7183 7228
imp 5625 7044
imp 1214 7230
all 7231
spec 7232 5 1778
spec 7229 1 7233
mp 997 7234 1778
mp 5578 7235 1778
mp 6696 7212 7236
intro 7237
spec 5721 240 5722
spec 5728 240 5729
mp 462 7240 1778
mp 4369 7239 7241
mp 7179 7242 1778
mp 997 7238 7243
mp 6573 1778 7244
intro 7245
* 6 610
s 7247
= 169 7248
imp 7249 89
all 7250
imp 7251 89
* 1 7248
+ 7253 17
= 127 7254
imp 7255 89
all 7256
imp 7257 89
imp 7258 89
imp 7252 7259
imp 7260 89
subst 1938 5 240 1778 2329
* 458 573
s 7263
= 7 7264
imp 7265 89
all 7266
imp 7267 89
* 1 7264
+ 7269 5
= 1135 7270
imp 7271 89
all 7272
imp 7273 89
imp 7274 89
imp 7268 7275
imp 7276 89
* 582 610
s 7278
= 7 7279
imp 7280 89
all 7281
imp 7282 89
* 1 7279
+ 7284 5
= 127 7285
imp 7286 89
all 7287
imp 7288 89
imp 7289 89
imp 7283 7290
imp 7291 89
= 239 7264
imp 7293 89
all 7294
imp 7295 89
+ 7269 127
= 1135 7297
imp 7298 89
all 7299
imp 7300 89
imp 7301 89
imp 7296 7302
imp 7303 89
* 582 1135
s 7305
= 581 7306
imp 7307 89
all 7308
imp 7309 89
* 1 7306
+ 7311 240
= 1277 7312
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 7310 7317
imp 7318 89
= 7 7306
imp 7320 89
all 7321
imp 7322 89
+ 7311 5
= 1277 7324
imp 7325 89
all 7326
imp 7327 89
imp 7328 89
imp 7323 7329
imp 7330 89
imp 7331 2961
imp 7319 7332
* 611 1277
s 7334
= 169 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 17
= 1182 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
= 7 7335
imp 7349 89
all 7350
imp 7351 89
+ 7340 5
= 1182 7353
imp 7354 89
all 7355
imp 7356 89
imp 7357 89
imp 7352 7358
imp 7359 89
imp 7360 104
imp 7348 7361
all 7362
* 261 1182
s 7364
= 169 7365
imp 7366 89
all 7367
imp 7368 89
* 1 7365
+ 7370 17
= 1145 7371
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
imp 7369 7376
imp 7377 89
= 7 7365
imp 7379 89
all 7380
imp 7381 89
+ 7370 5
= 1145 7383
imp 7384 89
all 7385
imp 7386 89
imp 7387 89
imp 7382 7388
imp 7389 89
imp 7390 104
imp 7378 7391
all 7392
all 7393
= 1174 329
imp 7395 89
all 7396
imp 7397 89
imp 7398 89
imp 327 7399
imp 7400 89
= 1174 341
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 340 7406
imp 7407 89
imp 7408 104
imp 7401 7409
all 7410
all 7411
all 7412
spec 354 573 1778
spec 7413 610 7414
spec 7394 240 7415
spec 7363 112 7416
spec 7333 1 7417
mp 7304 7418 1778
mp 7277 7419 1778
subst 7292 112 1 7420 1778
intro 7421
* 6 1135
s 7423
= 169 7424
imp 7425 89
all 7426
imp 7427 89
* 1 7424
+ 7429 17
= 1277 7430
imp 7431 89
all 7432
imp 7433 89
imp 7434 89
imp 7428 7435
imp 7436 89
subst 4590 240 5 7262 4651
subst 7437 5 240 7438 1778
mp 7277 7422 7439
subst 7261 240 5 7262 7440
mp 6573 1778 7441
intro 7442
mp 7179 7246 7443
intro 7444
dne 7445
intro 7446
intro 7447
gen 7448
gen 7449
mp 6944 7177 7450
intro 7451
intro 7452
mp 6966 1778 1778
intro 7454
intro 7455
mp 6968 1778 7456
intro 7457
dne 7458
mp 6966 7453 7459
intro 7460
mp 6962 1778 1778
intro 7462
intro 7463
mp 6968 1778 7464
intro 7465
dne 7466
mp 6962 7461 7467
intro 7468
mp 6969 7469 1778
mp 7176 1778 7470
intro 7471
gen 7472
mp 6971 7169 7473
intro 7474
dne 7475
mp 6947 1778 7476
intro 7477
gen 7478
mp 6923 6940 7479
intro 7480
dne 7481
mp 6921 1778 7482
intro 7483
gen 7484
mp 6822 6910 7485
intro 7486
dne 7487
intro 7488
= 25 168
imp 7490 89
all 7491
imp 7492 89
imp 186 108
imp 7493 7494
spec 124 193 7111
spec 7495 17 7496
spec 102 1 1778
mp 102 7497 7498
mp 656 7499 1778
mp 734 7489 7500
intro 7501
intro 7502
gen 7503
mp 6846 6909 7504
mp 6825 6833 7505
intro 7506
intro 7507
intro 7508
gen 7509
gen 7510
gen 7511
gen 7512
mp 979 6812 7513
intro 7514
mp 304 1778 1778
intro 7516
intro 7517
mp 306 1778 7518
intro 7519
dne 7520
+ 5 299
= 7522 127
spec 7106 299 1778
* 5 323
+ 17 7525
= 7526 1
subst 1810 127 300 1778 1933
= 25 42
spec 15 5 1778
spec 7529 299 7530
subst 7527 300 127 7528 7531
mp 7523 7524 7532
intro 7533
mp 7108 1778 7534
intro 7535
gen 7536
mp 303 7521 7537
intro 7538
dne 7539
intro 7540
gen 7541
gen 7542
gen 7543
gen 7544
mp 946 7515 7545
intro 7546
= 7 127
imp 7548 89
all 7549
imp 7550 89
* 6 240
s 7552
* 7553 1
* 6949 17
s 7555
= 7554 7556
imp 7557 89
all 7558
imp 7559 89
imp 7551 7560
all 7561
imp 7562 89
all 7563
imp 204 782
imp 699 7565
all 7566
* 6 457
s 7568
* 7569 1
* 5495 17
s 7571
= 7570 7572
imp 7573 89
all 7574
imp 7575 89
imp 656 7576
all 7577
imp 7578 89
all 7579
imp 7580 89
imp 7567 7581
imp 774 7582
spec 846 17 1778
spec 7583 5 7584
mp 884 7585 1778
mp 891 7586 1778
= 400 6949
imp 7588 89
all 7589
imp 7590 89
+ 6954 112
= 5 7592
imp 7593 89
all 7594
imp 7595 89
imp 7596 89
imp 7591 7597
imp 7598 89
imp 1012 6573
imp 997 7600
all 7601
all 7602
imp 7603 89
imp 7599 7604
imp 7605 89
imp 7606 89
all 7607
imp 7608 89
* 323 5
s 7610
* 322 240
+ 7612 17
* 7611 7613
+ 240 7614
= 7615 329
imp 7616 89
all 7617
imp 7618 89
imp 7619 89
imp 327 7620
imp 7621 89
* 6979 112
s 7623
* 6978 494
+ 7625 127
* 7624 7626
+ 494 7627
= 7628 910
imp 7629 89
all 7630
imp 7631 89
imp 7632 89
imp 908 7633
imp 7634 89
imp 917 7635
imp 902 7636
all 7637
all 7638
imp 7639 89
imp 7622 7640
imp 7641 89
s 308
* 293 127
+ 7644 5
* 7643 7645
+ 127 7646
spec 7607 7647 1778
= 25 322
imp 7649 89
all 7650
imp 7651 89
imp 121 5727
spec 175 5 1778
spec 7653 293 7654
= 128 322
imp 7656 89
all 7657
imp 7658 89
= 25 127
imp 7660 89
all 7661
imp 7662 89
= 113 240
imp 7664 89
all 7665
imp 7666 89
imp 6351 121
imp 7667 7668
= 128 17
imp 7670 89
all 7671
imp 7672 89
imp 108 950
imp 7673 7674
all 7675
spec 125 5 1778
spec 7676 112 7677
spec 7669 293 7678
mp 7663 7679 1778
+ 5374 1
= 7681 322
imp 7682 89
all 7683
imp 7684 89
= 128 5374
imp 7686 89
all 7687
imp 7688 89
* 51 240
= 6347 7690
imp 7691 89
all 7692
imp 7693 89
+ 7690 1
= 7695 5
imp 7696 89
all 7697
imp 7698 89
imp 7699 6351
imp 7694 7700
= 1129 17
imp 7702 89
all 7703
imp 7704 89
imp 108 6358
imp 7705 7706
all 7707
spec 125 112 1778
spec 7708 5351 7709
spec 7701 293 7710
= 112 5351
imp 2961 6351
spec 110 112 1778
spec 7713 5351 7714
= 1 5374
spec 56 112 1778
refl 5351
law 7718
subst 7716 5351 112 7717 7719
mp 7712 7715 7720
mp 7689 7711 7721
= 128 127
imp 7723 89
all 7724
imp 7725 89
= 7695 246
imp 7727 89
all 7728
imp 7729 89
imp 6351 7730
imp 4993 7731
= 428 241
imp 7733 89
all 7734
imp 7735 89
+ 5389 1
= 7737 502
imp 7738 89
all 7739
imp 7740 89
imp 108 7741
imp 7736 7742
all 7743
= 7737 148
imp 7745 89
all 7746
imp 7747 89
imp 108 7748
imp 884 7749
all 7750
all 7751
spec 157 51 1778
spec 7752 168 7753
spec 7744 112 7754
spec 7732 112 7755
mp 4989 7756 5002
spec 92 112 1778
mp 7726 7757 7758
mp 7685 7722 7759
mp 7659 7680 7760
mp 7652 7655 7761
mp 327 1778 7762
* 1 7645
+ 7764 127
* 7765 294
+ 7766 5
= 7647 7767
spec 7617 7765 1778
s 861
* 7770 7613
+ 240 7771
* 1 7613
+ 7773 240
* 7774 323
+ 7775 17
= 7772 7776
* 6949 1
s 7778
* 6948 457
+ 7780 5
* 7779 7781
+ 457 7782
* 1 7781
+ 7784 457
* 7785 6949
+ 7786 5
= 7783 7787
all 7788
* 6979 1
s 7790
* 6978 17
+ 7792 5
* 7791 7793
+ 17 7794
* 1 7793
+ 7796 17
* 7797 6979
+ 7798 5
= 7795 7799
all 7800
all 7801
spec 859 293 1778
spec 7802 127 7803
spec 7789 5 7804
spec 7777 1 7805
mp 7768 7769 7806
intro 7807
mp 7619 7763 7808
intro 7809
mp 7622 1778 7810
* 904 1
= 7812 7627
imp 7813 89
all 7814
imp 7815 89
* 6063 1
= 7817 5
imp 7818 89
all 7819
imp 7820 89
+ 610 5
= 7822 6100
imp 7823 89
all 7824
imp 7825 89
imp 7826 89
imp 6099 7827
imp 7828 89
imp 7821 7829
imp 6107 7830
+ 7780 112
* 7556 7832
= 169 6109
imp 7834 89
all 7835
imp 7836 89
+ 6114 17
= 573 7838
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
imp 7837 7843
imp 7844 89
* 6109 1
= 7846 5
imp 7847 89
all 7848
imp 7849 89
+ 573 5
= 7851 7838
imp 7852 89
all 7853
imp 7854 89
imp 7855 89
imp 7837 7856
imp 7857 89
imp 7850 7858
imp 7845 7859
all 7860
= 169 6704
imp 7862 89
all 7863
imp 7864 89
+ 6709 17
= 1135 7866
imp 7867 89
all 7868
imp 7869 89
imp 7870 89
imp 7865 7871
imp 7872 89
* 6704 1
= 7874 5
imp 7875 89
all 7876
imp 7877 89
+ 1135 5
= 7879 7866
imp 7880 89
all 7881
imp 7882 89
imp 7883 89
imp 7865 7884
imp 7885 89
imp 7878 7886
imp 7873 7887
all 7888
all 7889
= 1277 329
imp 7891 89
all 7892
imp 7893 89
imp 7894 89
imp 327 7895
imp 7896 89
+ 1277 5
= 7898 329
imp 7899 89
all 7900
imp 7901 89
imp 7902 89
imp 327 7903
imp 7904 89
imp 865 7905
imp 7897 7906
all 7907
all 7908
all 7909
spec 879 457 1778
spec 7910 240 7911
spec 7890 5 7912
spec 7861 1 7913
spec 7831 7833 7914
mp 917 7915 1778
= 7812 7624
imp 7917 89
all 7918
imp 7919 89
* 458 494
s 7921
* 7922 127
s 7923
= 7817 7924
imp 7925 89
all 7926
imp 7927 89
* 7924 5
= 7817 7929
imp 7930 89
all 7931
imp 7932 89
imp 7928 7933
= 7846 17
imp 7935 89
all 7936
imp 7937 89
= 7846 69
imp 7939 89
all 7940
imp 7941 89
imp 7938 7942
all 7943
spec 719 7553 1778
spec 7944 7556 7945
spec 7934 7832 7946
* 6 494
s 7948
* 7949 1
= 7950 7924
imp 7951 89
all 7952
imp 7953 89
imp 2525 7954
spec 7955 5 1778
mp 902 7956 1778
mp 7920 7947 7957
mp 7816 7916 7958
intro 7959
intro 7960
gen 7961
gen 7962
mp 7639 7811 7963
intro 7964
mp 7642 7648 7965
intro 7966
mp 7609 1778 7967
intro 7968
gen 7969
mp 7564 7587 7970
intro 7971
dne 7972
intro 7973
intro 7974
intro 7975
gen 7976
gen 7977
gen 7978
gen 7979
mp 941 7547 7980
intro 7981
mp 327 1778 1778
intro 7983
intro 7984
mp 335 1778 7985
intro 7986
dne 7987
mp 327 1778 7988
mp 333 1778 1778
intro 7990
intro 7991
mp 335 1778 7992
intro 7993
dne 7994
+ 457 17
= 7996 7592
imp 7997 89
all 7998
imp 7999 89
= 7778 17
imp 8001 89
all 8002
+ 6984 127
= 4285 8004
imp 8005 89
all 8006
imp 8007 89
* 8 6949
+ 8009 112
= 7996 8010
spec 8006 8 1778
* 18 6979
+ 8013 127
= 6626 8014
* 5 6949
+ 8016 112
subst 4476 457 8017 1778 4585
* 17 6979
+ 8019 127
+ 8020 1
= 8021 8014
= 1 112
* 6979 5
= 1 8024
refl 7778
law 8026
subst 8025 7778 17 1778 8027
refl 17
law 8029
subst 8023 17 7778 8028 8030
+ 8020 8024
= 8032 1
* 127 240
* 1 8034
* 5 8034
+ 3315 112
+ 8036 8037
+ 5 8038
+ 4587 8039
+ 8035 8040
+ 1 8041
= 1 8014
= 8014 1
+ 8036 3315
+ 5 8045
+ 4587 8046
+ 8035 8047
+ 1 8048
+ 8049 112
* 240 457
* 5 8051
* 17 8051
+ 8053 3317
+ 17 8054
+ 4201 8055
+ 8052 8056
+ 5 8057
+ 8058 127
= 8059 1
+ 8048 112
+ 1 8061
+ 8057 127
+ 5 8063
= 8064 8
= 8063 1
+ 8047 112
+ 8035 8067
+ 8056 127
+ 8052 8069
+ 8052 1
= 8070 8071
= 8069 1
+ 8046 112
+ 4587 8074
+ 8055 127
+ 4201 8076
+ 4201 1
= 8077 8078
= 8076 1
+ 8045 112
+ 5 8081
+ 8054 127
+ 17 8083
= 8084 25
+ 8054 1
+ 3317 1
+ 8053 8087
= 8086 8088
* 457 494
* 112 8090
+ 8091 5
+ 8092 1
+ 8091 8
= 8093 8094
all 8095
spec 23 8036 1778
spec 8096 3315 8097
spec 8089 112 8098
refl 8082
law 8100
subst 8085 8081 8038 8099 8101
+ 8055 1
+ 17 8086
= 8103 8104
+ 112 8
= 159 8106
all 8107
spec 23 5 1778
spec 8108 8045 8109
spec 8105 112 8110
subst 8080 8082 8039 8102 8111
refl 8075
law 8113
subst 8079 8074 8039 8112 8114
+ 8056 1
+ 4201 8103
= 8116 8117
+ 4203 5
+ 8119 1
+ 4203 8
= 8120 8121
all 8122
spec 23 4587 1778
spec 8123 8046 8124
spec 8118 112 8125
subst 8073 8075 8040 8115 8126
refl 8068
law 8128
subst 8072 8067 8040 8127 8129
+ 8057 1
+ 8052 8116
= 8131 8132
* 17 8090
+ 8134 5
+ 8135 1
+ 8134 8
= 8136 8137
all 8138
spec 23 8035 1778
spec 8139 8047 8140
spec 8133 112 8141
subst 8066 8068 8041 8130 8142
refl 8062
law 8144
subst 8065 8061 8041 8143 8145
+ 8058 1
+ 5 8131
= 8147 8148
spec 23 1 1778
spec 22 8048 8150
spec 8149 112 8151
subst 8060 8062 8042 8146 8152
= 8014 4792
= 8013 1
+ 8034 240
+ 51 8156
* 13 8157
+ 5 17
+ 8051 457
+ 51 8160
* 8159 8161
= 8162 1
+ 8035 4587
+ 1 8164
+ 8165 8046
+ 8052 4201
+ 5 8167
+ 8168 8055
= 8169 1
+ 8164 8046
+ 1 8171
+ 8167 8055
+ 5 8173
= 8174 8
+ 8167 1
+ 8052 8078
= 8176 8177
spec 8139 4587 8140
spec 8178 8046 8179
refl 8172
law 8181
subst 8175 8171 8048 8180 8182
+ 8168 1
+ 5 8176
= 8184 8185
spec 22 8164 8150
spec 8186 8046 8187
subst 8170 8172 8049 8183 8188
* 1 8157
* 5 8157
+ 8190 8191
* 5 8161
* 17 8161
+ 8193 8194
= 8195 1
+ 8165 8191
+ 8168 8194
= 8198 8184
= 8194 1
* 5 51
* 5 8156
+ 8201 8202
* 17 51
* 17 8160
+ 8204 8205
= 8206 1
+ 5 8202
+ 17 8205
= 8209 25
+ 8051 1
* 17 8211
+ 8053 70
= 8212 8213
* 112 8
+ 148 708
= 8215 8216
all 8217
spec 74 5 1778
spec 8218 8034 8219
spec 8214 240 8220
refl 8208
law 8222
subst 8210 8202 8045 8221 8223
+ 1 8205
= 8206 8225
spec 53 5 1778
refl 8203
law 8228
subst 8226 8201 5 8227 8229
subst 8207 8208 8046 8224 8230
* 17 428
+ 8204 70
= 8232 8233
spec 8218 51 8219
spec 8234 8156 8235
subst 8200 8203 8046 8231 8236
refl 8197
law 8238
subst 8199 8191 8046 8237 8239
+ 1 8194
= 8195 8241
= 8193 1
* 1 8156
+ 52 8244
* 5 8160
+ 8201 8246
= 8247 1
+ 1 8244
+ 5 8246
= 8250 8
* 5 8211
+ 8052 59
= 8252 8253
spec 74 1 1778
spec 73 8034 8255
spec 8254 240 8256
refl 8249
law 8258
subst 8251 8244 8164 8257 8259
+ 1 8246
= 8247 8261
spec 53 1 1778
refl 8245
law 8264
subst 8262 52 1 8263 8265
subst 8248 8249 8165 8260 8266
* 5 428
+ 8201 59
= 8268 8269
spec 73 51 8255
spec 8270 8156 8271
subst 8243 8245 8165 8267 8272
refl 8192
law 8274
subst 8242 8190 8165 8273 8275
subst 8196 8197 8166 8240 8276
* 8159 1
+ 59 70
= 8278 8279
spec 80 1 1778
spec 79 5 8281
spec 8280 8157 8282
subst 8163 8192 8166 8277 8283
subst 8163 8166 8049 8189 8284
* 13 6949
* 8159 6979
= 8287 8278
= 6979 1
+ 8156 51
+ 8160 51
= 8291 1
+ 51 240
+ 8034 8293
+ 8051 428
+ 51 8211
= 8295 8296
+ 8090 8
+ 8090 1
+ 5 8299
= 8298 8300
all 8301
spec 34 8034 1778
spec 8302 51 8303
spec 8297 240 8304
+ 240 51
+ 8034 8306
+ 457 51
+ 8051 8308
= 8309 8211
+ 1 457
= 1129 8311
spec 15 240 1778
spec 8312 51 8313
refl 8307
law 8315
subst 8310 8306 8293 8314 8316
+ 8160 1
+ 8051 1129
= 8318 8319
+ 8090 5
+ 8321 1
= 8322 8298
all 8323
spec 23 8034 1778
spec 8324 240 8325
spec 8320 51 8326
subst 8292 8307 8294 8317 8327
subst 8292 8294 8157 8305 8328
s 8156
= 1 8291
+ 8156 0
s 8332
+ 8160 0
s 8334
= 8335 193
add0 8156
law 8337
refl 8333
law 8339
subst 8336 8332 8156 8338 8340
addS 8156 0
law 8342
subst 8292 8333 8330 8341 8343
refl 8290
law 8345
subst 8331 8290 8330 8344 8346
= 6979 193
= 6978 1
+ 51 127
* 8350 240
* 8293 457
= 8352 1
+ 240 8034
spec 8312 8034 8313
+ 7690 8034
* 51 457
+ 8357 8051
+ 1 8051
= 8358 8359
spec 56 240 1778
refl 8356
law 8362
subst 8360 7690 240 8361 8363
* 8293 1
* 240 1
+ 55 8366
= 8365 8367
+ 51 5
* 8369 1
+ 55 59
= 8370 8371
all 8372
spec 80 51 1778
spec 8373 127 8374
spec 8368 240 8375
subst 8353 8356 8354 8364 8376
subst 8353 8354 8156 8355 8377
= 6978 3308
= 241 1
+ 127 51
= 6347 4797
spec 15 127 1778
spec 8382 51 8383
= 1 8306
= 8306 1
+ 127 0
s 8387
+ 240 0
s 8389
= 8390 193
add0 127
law 8392
refl 8388
law 8394
subst 8391 8387 127 8393 8395
addS 127 0
law 8397
subst 8386 8388 238 8396 8398
refl 8381
law 8400
subst 8385 8381 238 8399 8401
subst 8380 8381 8350 8384 8402
refl 6948
law 8404
subst 8379 238 8350 8403 8405
subst 8349 8351 8156 8378 8406
refl 6949
law 8408
subst 8348 6948 8156 8407 8409
subst 8289 8330 8290 8347 8410
subst 8289 8290 8157 8329 8411
refl 8286
law 8413
subst 8288 6949 8157 8412 8414
= 8013 6984
spec 7529 1 7530
refl 8009
law 8418
subst 8416 8 13 8417 8419
subst 8155 8286 8158 8415 8420
subst 8155 8158 8049 8285 8421
refl 8010
law 8423
subst 8154 8009 8049 8422 8424
subst 8044 8050 8042 8153 8425
subst 8043 8010 8042 8426 8424
+ 8039 8165
+ 3317 127
+ 8053 8429
+ 17 8430
+ 8431 8168
= 8432 1
+ 4587 8038
+ 8035 8434
+ 1 8435
+ 5 8436
+ 4201 8430
+ 8052 8438
+ 5 8439
+ 17 8440
= 8441 1
+ 5 8435
+ 1 8443
+ 17 8439
+ 5 8445
= 8446 8
= 8445 1
+ 5 8434
+ 8035 8449
+ 17 8438
+ 8052 8451
= 8452 8071
+ 17 8078
+ 4201 25
= 8454 8455
+ 5 113
= 8106 8457
all 8458
spec 34 5 1778
spec 8459 4587 8460
spec 8456 8038 8461
refl 8450
law 8463
subst 8453 8449 8040 8462 8464
+ 17 8071
+ 8052 25
= 8466 8467
spec 8459 8035 8460
spec 8468 8434 8469
subst 8448 8450 8041 8465 8470
refl 8444
law 8472
subst 8447 8443 8041 8471 8473
spec 8459 1 8460
spec 32 8435 8475
subst 8442 8444 8042 8474 8476
+ 8038 8165
+ 5 8478
+ 8430 8168
+ 17 8480
= 8481 25
= 8480 1
+ 4587 8037
+ 8035 8484
+ 1 8485
+ 8036 8486
+ 4201 8429
+ 8052 8488
+ 5 8489
+ 8053 8490
= 8491 1
+ 8036 8485
+ 1 8493
+ 8053 8489
+ 5 8495
= 8496 8
= 8495 1
+ 8036 8484
+ 8035 8499
+ 8053 8488
+ 8052 8501
= 8502 8071
+ 8053 8078
+ 8053 1
+ 4201 8505
= 8504 8506
+ 8091 1
+ 5 8508
= 8094 8509
all 8510
spec 34 8036 1778
spec 8511 4587 8512
spec 8507 8037 8513
refl 8500
law 8515
subst 8503 8499 8434 8514 8516
+ 8053 8071
+ 8052 8505
= 8518 8519
spec 8511 8035 8512
spec 8520 8484 8521
subst 8498 8500 8435 8517 8522
refl 8494
law 8524
subst 8497 8493 8435 8523 8525
+ 8053 8
+ 5 8505
= 8527 8528
spec 8511 1 8512
spec 8529 8485 8530
subst 8492 8494 8436 8526 8531
+ 8037 8165
+ 8036 8533
+ 8429 8168
+ 8053 8535
= 8536 8505
= 8535 1
+ 4587 112
+ 8035 8539
+ 1 8540
+ 3315 8541
+ 4201 127
+ 8052 8543
+ 5 8544
+ 3317 8545
= 8546 1
+ 3315 8540
+ 1 8548
+ 3317 8544
+ 5 8550
= 8551 8
= 8550 1
+ 3315 8539
+ 8035 8554
+ 3317 8543
+ 8052 8556
= 8557 8071
+ 3317 8078
+ 4201 8087
= 8559 8560
* 112 494
+ 8562 8
+ 8562 1
+ 5 8564
= 8563 8565
all 8566
spec 34 3315 1778
spec 8567 4587 8568
spec 8561 112 8569
refl 8555
law 8571
subst 8558 8554 8484 8570 8572
+ 3317 8071
+ 8052 8087
= 8574 8575
spec 8567 8035 8568
spec 8576 8539 8577
subst 8553 8555 8485 8573 8578
refl 8549
law 8580
subst 8552 8548 8485 8579 8581
+ 3317 8
+ 5 8087
= 8583 8584
spec 8567 1 8568
spec 8585 8540 8586
subst 8547 8549 8486 8582 8587
+ 112 8165
+ 3315 8589
+ 127 8168
+ 3317 8591
= 8592 8087
= 8591 1
+ 112 8164
+ 1 8595
+ 127 8167
+ 5 8597
= 8598 8
= 8597 1
+ 112 4587
+ 8035 8601
+ 127 4201
+ 8052 8603
= 8604 8071
= 128 4792
spec 15 112 1778
spec 8606 4587 8607
refl 8602
law 8609
subst 8605 8601 8539 8608 8610
+ 127 8071
+ 8052 128
= 8612 8613
+ 240 8
+ 5 6347
= 8615 8616
all 8617
spec 34 112 1778
spec 8618 8035 8619
spec 8614 4587 8620
subst 8600 8602 8540 8611 8621
refl 8596
law 8623
subst 8599 8595 8540 8622 8624
+ 127 8
+ 5 128
= 8626 8627
spec 8618 1 8619
spec 8628 8164 8629
subst 8594 8596 8541 8625 8630
refl 8590
law 8632
subst 8593 8589 8541 8631 8633
+ 8429 1
+ 3317 128
= 8635 8636
+ 8562 5
+ 8638 1
= 8639 8563
all 8640
spec 23 3315 1778
spec 8641 112 8642
spec 8637 8165 8643
subst 8538 8590 8542 8634 8644
subst 8538 8542 8486 8588 8645
refl 8534
law 8647
subst 8537 8533 8486 8646 8648
+ 8430 1
+ 8053 8635
= 8650 8651
spec 8096 8037 8097
spec 8652 8165 8653
subst 8483 8534 8487 8649 8654
subst 8483 8487 8436 8532 8655
refl 8479
law 8657
subst 8482 8478 8436 8656 8658
+ 8431 1
+ 17 8650
= 8660 8661
spec 8108 8038 8109
spec 8662 8165 8663
subst 8433 8479 8437 8659 8664
subst 8433 8437 8042 8477 8665
+ 8039 7778
+ 8431 8024
= 8668 8660
= 8024 1
* 8157 1
* 8161 5
= 8672 1
* 8156 1
+ 55 8674
* 8160 5
+ 358 8676
= 8677 1
+ 1 8674
+ 5 8676
= 8680 8
= 8676 1
* 8034 1
+ 8683 8366
* 8051 5
+ 8685 4209
= 8686 1
+ 8035 8366
+ 8052 4209
= 8689 8071
spec 3309 1 3310
refl 8688
law 8692
subst 8690 8366 4587 8691 8693
+ 1 4209
= 8686 8695
= 8685 1
* 127 4587
* 240 4201
= 8699 1
* 2759 240
* 3315 1
* 5 8366
= 8702 8703
spec 85 127 2715
spec 8704 240 8705
* 2539 240
* 2526 457
= 8708 3308
= 8366 4587
spec 66 127 1778
spec 8710 1 8711
refl 8707
law 8713
subst 8709 2539 2759 8712 8714
= 1 8708
* 2526 1
* 240 59
= 8717 8718
* 4209 1
* 457 59
= 8720 8721
all 8722
spec 86 127 1778
spec 8723 1 8724
spec 8719 240 8725
subst 8716 8707 8698 8726 8714
subst 8700 8707 8701 8715 8727
subst 8700 8701 8035 8706 8728
* 127 8366
* 240 4209
= 8731 8366
refl 8730
law 8733
subst 8732 8366 4587 8691 8734
* 8051 1
* 240 3285
= 8736 8737
spec 8723 240 8724
spec 8738 1 8739
subst 8697 8730 8698 8735 8740
subst 8697 8698 8035 8729 8741
refl 8684
law 8743
subst 8696 8683 8035 8742 8744
subst 8687 8688 8164 8694 8745
* 8160 1
+ 8736 3285
= 8747 8748
* 8321 1
* 8090 1
+ 8751 59
= 8750 8752
all 8753
spec 80 8034 1778
spec 8754 240 8755
spec 8749 1 8756
subst 8682 8684 8164 8746 8757
refl 8679
law 8759
subst 8681 8674 8164 8758 8760
+ 1 8676
= 8677 8762
spec 56 1 1778
refl 8675
law 8765
subst 8763 55 1 8764 8766
subst 8678 8679 8165 8761 8767
* 8161 1
+ 55 8747
= 8769 8770
spec 8373 8156 8374
spec 8771 1 8772
subst 8673 8675 8165 8768 8773
= 8024 64
subst 8775 6949 8157 8412 8027
subst 8670 8671 8165 8774 8776
refl 8667
law 8778
subst 8669 7778 8165 8777 8779
+ 1 8024
= 8032 8781
= 8020 1
= 8020 4792
= 8019 1
= 8019 70
refl 8016
law 8787
subst 8786 6949 8157 8412 8788
subst 8785 8191 8046 8237 8789
refl 8017
law 8791
subst 8784 8016 8046 8790 8792
subst 8783 8074 8039 8112 8793
+ 8017 7778
refl 8795
law 8796
subst 8782 8017 8039 8794 8797
subst 8033 8667 8428 8780 8798
subst 8033 8428 8042 8666 8799
subst 8033 8042 8010 8427 8800
subst 8022 7778 17 8031 8801
subst 8015 8017 457 8018 8802
mp 8011 8012 8803
intro 8804
mp 8008 1778 8805
intro 8806
gen 8807
mp 8003 1778 8808
intro 8809
dne 8810
mp 8000 1778 8811
intro 8812
gen 8813
mp 332 7995 8814
intro 8815
dne 8816
mp 870 7989 8817
intro 8818
intro 8819
intro 8820
gen 8821
gen 8822
gen 8823
gen 8824
gen 8825
mp 880 7982 8826
intro 8827
+ 1609 17
* 980 8829
+ 112 8830
= 8831 1
* 1 2751
* 112 112
* 17 8834
* 1 8835
+ 17 2696
+ 5 8837
+ 8836 8838
+ 2705 8839
+ 8833 8840
+ 64 8841
* 5 8829
+ 8843 112
* 8844 238
+ 8845 17
= 1 8846
= 8846 1
+ 8836 8837
+ 2705 8849
+ 8833 8850
+ 64 8851
+ 8852 5
* 5 2809
* 127 127
* 112 8855
* 5 8856
+ 112 2701
+ 8857 8858
+ 2707 8859
+ 8854 8860
+ 2711 8861
+ 8862 17
= 8863 1
+ 8851 5
+ 64 8865
+ 8861 17
+ 2711 8867
+ 2711 1
= 8868 8869
= 8867 1
+ 8850 5
+ 8833 8872
+ 8860 17
+ 8854 8874
+ 8854 1
= 8875 8876
= 8874 1
+ 8849 5
+ 2705 8879
+ 8859 17
+ 2707 8881
+ 2707 1
= 8882 8883
= 8881 1
+ 8837 5
+ 8836 8886
+ 8858 17
+ 8857 8888
+ 8857 1
= 8889 8890
= 8888 1
+ 5 2696
+ 17 8893
+ 112 25
+ 17 113
= 8895 8896
all 8628
spec 34 17 1778
spec 8898 5 8899
spec 8897 2696 8900
+ 2696 5
+ 17 8902
+ 2701 17
+ 112 8904
= 8905 113
+ 2701 1
+ 1 2701
= 8907 8908
spec 15 2696 1778
spec 8909 5 8910
refl 8903
law 8912
subst 8906 8902 8893 8911 8913
+ 8858 1
+ 112 8907
= 8915 8916
+ 6431 1
= 8918 8626
all 8919
spec 23 17 1778
spec 8920 2696 8921
spec 8917 5 8922
subst 8892 8903 8894 8914 8923
subst 8892 8894 8838 8901 8924
refl 8887
law 8926
subst 8891 8886 8838 8925 8927
+ 8859 1
+ 8857 8915
= 8929 8930
* 240 240
* 127 8932
* 17 8933
+ 8934 5
+ 8935 1
+ 8934 8
= 8936 8937
all 8938
spec 23 8836 1778
spec 8939 8837 8940
spec 8931 5 8941
subst 8885 8887 8839 8928 8942
refl 8880
law 8944
subst 8884 8879 8839 8943 8945
+ 8860 1
+ 2707 8929
= 8947 8948
* 17 8034
+ 8950 5
+ 8951 1
+ 8950 8
= 8952 8953
all 8954
spec 23 2705 1778
spec 8955 8849 8956
spec 8949 5 8957
subst 8878 8880 8840 8946 8958
refl 8873
law 8960
subst 8877 8872 8840 8959 8961
+ 8861 1
+ 8854 8947
= 8963 8964
* 112 240
* 17 8966
+ 8967 5
+ 8968 1
+ 8967 8
= 8969 8970
all 8971
spec 23 8833 1778
spec 8972 8850 8973
spec 8965 5 8974
subst 8871 8873 8841 8962 8975
refl 8866
law 8977
subst 8870 8865 8841 8976 8978
+ 8862 1
+ 2711 8963
= 8980 8981
+ 8902 1
+ 2696 8
= 8983 8984
all 8985
spec 23 64 1778
spec 8986 8851 8987
spec 8982 5 8988
subst 8864 8866 8842 8979 8989
= 8846 42
= 8845 1
+ 2705 17
+ 64 8993
+ 51 112
* 8994 8995
+ 2707 112
+ 2711 8997
* 8998 8350
= 8999 1
+ 64 8833
+ 9001 8850
+ 2711 8854
+ 9003 1
+ 2711 8876
= 9004 9005
spec 8986 8833 8987
spec 9006 8850 9007
* 64 8995
* 8993 8995
+ 9009 9010
* 2711 8350
* 8997 8350
+ 9012 9013
= 9014 1
+ 9001 9010
+ 9003 9013
= 9017 9004
= 9013 1
+ 2705 8836
+ 9020 8837
+ 2707 8857
+ 9022 1
+ 2707 8890
= 9023 9024
spec 8955 8836 8956
spec 9025 8837 9026
* 2705 8995
* 17 8995
+ 9028 9029
* 2707 8350
* 112 8350
+ 9031 9032
= 9033 1
+ 9020 9029
+ 9022 9032
= 9036 9023
= 9032 1
+ 8204 2696
* 112 51
+ 9040 2701
= 9041 8908
spec 53 17 1778
refl 9039
law 9044
subst 9042 8204 17 9043 9045
* 112 428
+ 9040 708
= 9047 9048
* 127 8
+ 1804 2539
= 9050 9051
all 9052
spec 74 17 1778
spec 9053 51 9054
spec 9049 112 9055
subst 9038 9039 8837 9046 9056
refl 9035
law 9058
subst 9037 9029 8837 9057 9059
+ 1 9032
= 9033 9061
= 9031 1
* 2705 51
* 2705 112
+ 9064 9065
* 2707 51
* 2707 127
+ 9067 9068
= 9069 1
+ 2705 9065
+ 2707 9068
= 9072 8883
= 9068 1
* 2696 112
* 1 9075
* 2701 127
* 5 9077
= 9078 59
spec 2788 112 2789
refl 9076
law 9081
subst 9079 9075 8835 9080 9082
* 2707 1
* 5 2786
= 9084 9085
spec 85 2696 2715
spec 9086 112 9087
subst 9074 9076 8836 9083 9088
refl 9071
law 9090
subst 9073 9065 8836 9089 9091
+ 1 9068
= 9069 9093
spec 53 2705 1778
refl 9066
law 9096
subst 9094 9064 2705 9095 9097
subst 9070 9071 9020 9092 9098
* 2707 428
+ 9067 9084
= 9100 9101
* 8950 8
* 8950 5
* 8950 1
+ 9104 9105
= 9103 9106
all 9107
spec 74 2705 1778
spec 9108 51 9109
spec 9102 112 9110
subst 9063 9066 9020 9099 9111
refl 9030
law 9113
subst 9062 9028 9020 9112 9114
subst 9034 9035 9021 9060 9115
* 8997 1
+ 9084 708
= 9117 9118
* 8951 1
+ 9105 59
= 9120 9121
all 9122
spec 80 2705 1778
spec 9123 17 9124
spec 9119 8995 9125
subst 9019 9030 9021 9116 9126
subst 9019 9021 8850 9027 9127
refl 9016
law 9129
subst 9018 9010 8850 9128 9130
+ 1 9013
= 9014 9132
= 9012 1
* 64 51
* 64 112
+ 9135 9136
* 2711 51
* 2711 127
+ 9138 9139
= 9140 1
+ 64 9136
+ 2711 9139
= 9143 8869
spec 2714 112 2716
refl 9142
law 9146
subst 9144 9136 8833 9145 9147
+ 1 9139
= 9140 9149
spec 53 64 1778
refl 9137
law 9152
subst 9150 9135 64 9151 9153
subst 9141 9142 9001 9148 9154
* 2711 428
+ 9138 2712
= 9156 9157
* 2696 8
+ 2805 2739
= 9159 9160
all 9161
spec 74 64 1778
spec 9162 51 9163
spec 9158 112 9164
subst 9134 9137 9001 9155 9165
refl 9011
law 9167
subst 9133 9009 9001 9166 9168
subst 9015 9016 9002 9131 9169
* 8998 1
+ 2712 9117
= 9171 9172
* 8902 1
+ 2739 59
= 9174 9175
all 9176
spec 80 64 1778
spec 9177 8993 9178
spec 9173 8995 9179
subst 9000 9011 9002 9170 9180
subst 9000 9002 8852 9008 9181
* 8994 261
* 8998 238
= 9184 9171
= 238 1
+ 112 51
spec 8606 51 8607
= 1 8381
= 8381 1
+ 112 0
s 9191
= 8388 193
add0 112
law 9194
refl 9192
law 9196
subst 9193 9191 112 9195 9197
addS 112 0
law 9199
subst 9190 9192 261 9198 9200
refl 9187
law 9202
subst 9189 9187 261 9201 9203
subst 9186 9187 8995 9188 9204
refl 9183
law 9206
subst 9185 261 8995 9205 9207
* 1 238
= 8845 9209
= 8844 1
+ 64 2705
+ 9212 17
+ 2711 2707
+ 9214 1
+ 2711 8883
= 9215 9216
spec 8986 2705 8987
spec 9217 17 9218
= 8844 6626
= 8843 1
* 1 8893
* 5 25
+ 2711 59
= 9223 9224
spec 73 5 8255
spec 9225 2696 9226
= 8843 59
= 8829 1
= 8829 42
refl 849
law 9231
subst 9230 763 2696 2843 9232
subst 9229 8902 8893 8911 9233
refl 852
law 9235
subst 9228 849 8893 9234 9236
subst 9221 9222 9212 9227 9237
refl 853
law 9239
subst 9220 852 9212 9238 9240
subst 9211 9213 8994 9219 9241
refl 854
law 9243
subst 9210 853 8994 9242 9244
subst 8992 9183 8996 9208 9245
subst 8992 8996 8852 9182 9246
refl 855
law 9248
subst 8991 854 8852 9247 9249
subst 8848 8853 8842 8990 9250
subst 8847 855 8842 9251 9249
+ 8836 8893
+ 2705 9253
+ 8833 9254
+ 64 9255
+ 17 9256
+ 17 2701
+ 8857 9258
+ 2707 9259
+ 8854 9260
+ 2711 9261
+ 112 9262
= 9263 1
+ 17 9255
+ 64 9265
+ 112 9261
+ 2711 9267
= 9268 8869
= 9267 1
+ 17 9254
+ 8833 9271
+ 112 9260
+ 8854 9273
= 9274 8876
= 9273 1
+ 17 9253
+ 2705 9277
+ 112 9259
+ 2707 9279
= 9280 8883
= 9279 1
+ 8836 8894
+ 112 9258
+ 8857 9284
= 9285 8890
refl 9283
law 9287
subst 9286 8894 8838 8901 9288
+ 112 8890
+ 8857 113
= 9290 9291
spec 8898 8836 8899
spec 9292 8893 9293
subst 9282 9283 8839 9289 9294
refl 9278
law 9296
subst 9281 9277 8839 9295 9297
+ 112 8883
+ 2707 113
= 9299 9300
spec 8898 2705 8899
spec 9301 9253 9302
subst 9276 9278 8840 9298 9303
refl 9272
law 9305
subst 9275 9271 8840 9304 9306
+ 112 8876
+ 8854 113
= 9308 9309
spec 8898 8833 8899
spec 9310 9254 9311
subst 9270 9272 8841 9307 9312
refl 9266
law 9314
subst 9269 9265 8841 9313 9315
+ 112 8869
+ 2711 113
= 9317 9318
spec 8898 64 8899
spec 9319 9255 9320
subst 9264 9266 8842 9316 9321
= 8831 113
= 8830 1
+ 1 2745
+ 51 9325
* 9326 8893
+ 5 2747
+ 51 9328
* 9329 9258
= 9330 1
+ 8833 9020
+ 64 9332
+ 8893 9333
+ 8854 9022
+ 2711 9335
+ 9258 9336
= 9337 1
+ 8836 2696
+ 2705 9339
+ 8833 9340
+ 64 9341
+ 5 9342
+ 8857 2701
+ 2707 9344
+ 8854 9345
+ 2711 9346
+ 17 9347
= 9348 1
+ 5 9341
+ 64 9350
+ 17 9346
+ 2711 9352
= 9353 8869
= 9352 1
+ 5 9340
+ 8833 9356
+ 17 9345
+ 8854 9358
= 9359 8876
= 9358 1
+ 5 9339
+ 2705 9362
+ 17 9344
+ 2707 9364
= 9365 8883
+ 17 8890
+ 8857 25
= 9367 9368
spec 8459 8836 8460
spec 9369 2696 9370
refl 9363
law 9372
subst 9366 9362 9253 9371 9373
+ 17 8883
+ 2707 25
= 9375 9376
spec 8459 2705 8460
spec 9377 9339 9378
subst 9361 9363 9254 9374 9379
refl 9357
law 9381
subst 9360 9356 9254 9380 9382
+ 17 8876
+ 8854 25
= 9384 9385
spec 8459 8833 8460
spec 9386 9340 9387
subst 9355 9357 9255 9383 9388
refl 9351
law 9390
subst 9354 9350 9255 9389 9391
+ 17 8869
+ 2711 25
= 9393 9394
spec 8459 64 8460
spec 9395 9341 9396
subst 9349 9351 9256 9392 9397
+ 2696 9333
+ 5 9399
+ 2701 9336
+ 17 9401
= 9402 25
= 9401 1
+ 2696 9332
+ 64 9405
+ 2701 9335
+ 2711 9407
= 9408 8869
= 9407 1
+ 2696 9020
+ 8833 9411
+ 2701 9022
+ 8854 9413
= 9414 8876
= 9413 1
+ 2696 8836
+ 2705 9417
+ 2701 8857
+ 2707 9419
= 9420 8883
spec 8909 8836 8910
refl 9418
law 9423
subst 9421 9417 9339 9422 9424
+ 2701 8883
+ 2707 8907
= 9426 9427
+ 8034 8
+ 8034 1
+ 5 9430
= 9429 9431
all 9432
spec 34 2696 1778
spec 9433 2705 9434
spec 9428 8836 9435
subst 9416 9418 9340 9425 9436
refl 9412
law 9438
subst 9415 9411 9340 9437 9439
+ 2701 8876
+ 8854 8907
= 9441 9442
spec 9433 8833 9434
spec 9443 9020 9444
subst 9410 9412 9341 9440 9445
refl 9406
law 9447
subst 9409 9405 9341 9446 9448
+ 2701 8869
+ 2711 8907
= 9450 9451
spec 9433 64 9434
spec 9452 9332 9453
subst 9404 9406 9342 9449 9454
refl 9400
law 9456
subst 9403 9399 9342 9455 9457
+ 9258 1
+ 17 8907
= 9459 9460
spec 8108 2696 8109
spec 9461 9333 9462
subst 9338 9400 9343 9458 9463
subst 9338 9343 9256 9398 9464
* 51 8893
* 9325 8893
+ 9466 9467
* 51 9258
* 9328 9258
+ 9469 9470
= 9471 1
+ 8893 9467
+ 9258 9470
= 9474 9459
= 9470 1
+ 8833 8836
+ 9212 9477
+ 8854 8857
+ 9214 9479
= 9480 1
+ 2705 9477
+ 64 9482
+ 2707 9479
+ 2711 9484
= 9485 8869
+ 2707 8876
+ 8854 8883
= 9487 9488
+ 8950 1
+ 5 9490
= 8953 9491
all 9492
spec 34 2705 1778
spec 9493 8833 9494
spec 9489 8836 9495
refl 9483
law 9497
subst 9486 9482 9332 9496 9498
spec 9217 9477 9218
subst 9481 9483 9333 9499 9500
* 2745 8893
+ 9222 9502
* 5 9258
* 2747 9258
+ 9504 9505
= 9506 1
+ 9212 9502
+ 9214 9505
= 9509 9215
= 9505 1
* 2745 5
* 2745 2696
+ 9512 9513
* 2747 17
* 2747 2701
+ 9515 9516
= 9517 1
+ 8833 9513
+ 8854 9516
= 9520 8876
= 9516 1
* 112 2696
* 1 9523
* 127 2701
* 5 9525
= 9526 59
= 9525 1
* 763 112
* 1609 127
= 9530 2759
refl 9529
law 9532
subst 9531 763 2696 2843 9533
= 1 9530
* 1609 1
* 127 708
= 9536 9537
all 8719
spec 86 112 1778
spec 9539 17 9540
spec 9538 112 9541
subst 9535 9529 9523 9542 9533
subst 9528 9529 9075 9534 9543
subst 9528 9075 8835 9080 9544
refl 9524
law 9546
subst 9527 9523 8835 9545 9547
* 2747 1
* 5 2539
= 9549 9550
spec 85 112 2715
spec 9551 2696 9552
subst 9522 9524 8836 9548 9553
refl 9519
law 9555
subst 9521 9513 8836 9554 9556
+ 1 9516
= 9517 9558
= 9515 1
* 1 148
* 5 146
= 9562 59
refl 9561
law 9564
subst 9563 148 2751 2835 9565
spec 9551 5 9552
subst 9560 9561 8833 9566 9567
refl 9514
law 9569
subst 9559 9512 8833 9568 9570
subst 9518 9519 9477 9557 9571
* 2747 25
+ 9515 9549
= 9573 9574
* 3296 8
* 3296 5
* 3296 1
+ 9577 9578
= 9576 9579
all 9580
spec 74 2745 1778
spec 9581 5 9582
spec 9575 2696 9583
subst 9511 9514 9477 9572 9584
refl 9508
law 9586
subst 9510 9502 9477 9585 9587
+ 1 9505
= 9506 9589
refl 9503
law 9591
subst 9590 9222 9212 9227 9592
subst 9507 9508 9478 9588 9593
* 9328 1
+ 59 9549
= 9595 9596
spec 79 2745 8281
spec 9597 8893 9598
subst 9476 9503 9478 9594 9599
subst 9476 9478 9333 9501 9600
refl 9473
law 9602
subst 9475 9467 9333 9601 9603
+ 1 9470
= 9471 9605
= 9469 1
* 51 2696
+ 358 9608
* 51 2701
+ 5389 9610
= 9611 1
+ 5 9608
+ 17 9610
= 9614 25
spec 56 2696 1778
refl 9613
law 9617
subst 9615 9608 2696 9616 9618
+ 1 9610
= 9611 9620
spec 56 5 1778
refl 9609
law 9623
subst 9621 358 5 9622 9624
subst 9612 9613 8893 9619 9625
* 51 25
+ 5389 55
= 9627 9628
* 51 8
+ 358 55
= 9630 9631
all 9632
spec 74 51 1778
spec 9633 5 9634
spec 9629 2696 9635
subst 9607 9609 8893 9626 9636
refl 9468
law 9638
subst 9606 9466 8893 9637 9639
subst 9472 9473 9334 9604 9640
* 9329 1
+ 55 9595
= 9642 9643
spec 8373 9325 8374
spec 9644 8893 9645
subst 9331 9468 9334 9641 9646
subst 9331 9334 9256 9465 9647
* 9326 849
* 9329 8829
= 9650 9642
refl 9649
law 9652
subst 9651 849 8893 9234 9653
* 1 8829
= 8830 9655
= 980 1
+ 9325 51
+ 9328 51
= 9659 1
+ 51 2745
+ 1 9661
+ 5 428
+ 51 8
= 9663 9664
spec 34 1 1778
spec 33 51 9666
spec 9665 2745 9667
+ 2745 51
+ 1 9669
+ 2747 51
+ 5 9671
= 9672 8
+ 2747 1
+ 1 2747
= 9674 9675
spec 15 2745 1778
spec 9676 51 9677
refl 9670
law 9679
subst 9673 9669 9661 9678 9680
+ 9328 1
+ 5 9674
= 9682 9683
spec 22 2745 8150
spec 9684 51 9685
subst 9660 9670 9662 9681 9686
subst 9660 9662 9326 9668 9687
s 9325
= 1 9659
+ 9325 0
s 9691
+ 9328 0
s 9693
= 9694 193
add0 9325
law 9696
refl 9692
law 9698
subst 9695 9691 9325 9697 9699
addS 9325 0
law 9701
subst 9660 9692 9689 9700 9702
refl 9658
law 9704
subst 9690 9658 9689 9703 9705
= 980 193
= 246 1
* 8995 1
* 8350 5
= 9710 1
+ 55 708
+ 358 1804
= 9713 1
+ 1 708
+ 5 1804
= 9716 8
refl 9715
law 9718
subst 9717 708 2745 2782 9719
+ 1 1804
= 9713 9721
refl 9712
law 9723
subst 9722 55 1 8764 9724
subst 9714 9715 9325 9720 9725
* 8350 1
+ 55 2539
= 9727 9728
spec 8373 112 8374
spec 9729 1 9730
subst 9711 9712 9325 9726 9731
= 246 64
refl 266
law 9734
subst 9733 261 8995 9205 9735
subst 9708 9709 9325 9732 9736
refl 848
law 9738
subst 9707 266 9325 9737 9739
subst 9657 9689 9658 9706 9740
subst 9657 9658 9326 9688 9741
refl 850
law 9743
subst 9656 848 9326 9742 9744
subst 9324 9649 9327 9654 9745
subst 9324 9327 9256 9648 9746
refl 851
law 9748
subst 9323 850 9256 9747 9749
subst 8832 9257 8842 9322 9750
subst 8832 8842 855 9252 9751
gen 9752
gen 9753
gen 9754
gen 9755
mp 860 8828 9756
intro 9757
imp 656 7560
all 9759
imp 9760 89
all 9761
imp 9762 89
imp 204 9763
all 9764
spec 9764 1 1778
spec 92 1 1778
mp 92 9766 9767
intro 9768
imp 278 7560
all 9770
imp 9771 89
all 9772
imp 9773 89
imp 234 9774
imp 9764 9775
all 9776
= 7 0
imp 9778 89
all 9779
imp 9780 89
imp 9781 838
all 9782
imp 9783 89
all 9784
imp 9785 89
imp 97 9786
ind 9764
* 6 112
s 9789
* 9790 1
* 294 0
s 9792
= 9791 9793
imp 9794 89
all 9795
imp 9796 89
imp 9781 9797
all 9798
spec 9784 0 1778
spec 181 1 1778
imp 97 186
imp 376 9802
imp 108 5480
imp 1364 9804
all 9805
spec 125 193 1778
spec 9806 0 9807
spec 9803 1 9808
mp 9781 9809 1778
spec 97 1 1778
mp 97 9810 9811
mp 180 9801 9812
intro 9813
dne 9814
intro 9815
gen 9816
mp 9799 9800 9817
intro 9818
intro 9819
mp 9787 9788 9820
spec 7495 5 7496
mp 102 9822 7498
mp 234 9823 1778
mp 204 1778 9824
= 7 238
imp 9826 89
all 9827
imp 9828 89
* 6979 17
s 9830
= 7570 9831
imp 9832 89
all 9833
imp 9834 89
imp 9829 9835
all 9836
imp 9837 89
all 9838
imp 9839 89
* 794 5
= 9841 7779
imp 9842 89
all 9843
imp 9844 89
imp 9845 89
all 9846
= 113 112
imp 9848 89
all 9849
imp 9850 89
* 904 5
= 9852 7791
imp 9853 89
all 9854
imp 9855 89
imp 9856 89
all 9857
imp 9858 89
imp 7551 9859
imp 7726 9860
imp 6977 9861
imp 2521 9862
imp 6511 7027
imp 699 9864
all 9865
* 999 5
s 7817
= 9867 9868
imp 9869 89
all 9870
imp 9871 89
imp 9872 89
all 9873
imp 9874 89
imp 234 9875
imp 7108 9876
imp 9866 9877
imp 7023 9878
all 9879
= 428 494
imp 9881 89
all 9882
imp 9883 89
= 59 610
imp 9885 89
all 9886
imp 9887 89
imp 778 9888
imp 699 9889
all 9890
* 1031 5
* 6208 1
s 9893
= 9892 9894
imp 9895 89
all 9896
imp 9897 89
imp 9898 89
all 9899
imp 9900 89
imp 234 9901
imp 789 9902
imp 9891 9903
imp 9884 9904
all 9905
all 9906
spec 810 112 1778
spec 9907 17 9908
spec 9880 17 9909
spec 9863 5 9910
mp 774 9911 1778
mp 785 9912 1778
spec 92 17 1778
mp 9851 9913 9914
mp 1052 9915 1778
= 7 241
imp 9917 89
all 9918
imp 9919 89
* 7922 17
s 9921
= 7950 9922
imp 9923 89
all 9924
imp 9925 89
imp 9920 9926
all 9927
imp 9928 89
all 9929
imp 9930 89
= 7 458
imp 9932 89
all 9933
imp 9934 89
* 7248 1
* 7279 17
s 9937
= 9936 9938
imp 9939 89
all 9940
imp 9941 89
imp 9935 9942
all 9943
imp 9944 89
all 9945
imp 9946 89
* 127 9922
+ 9948 17
* 7922 9949
s 9950
= 7950 9951
imp 9952 89
all 9953
imp 9954 89
imp 9920 9955
all 9956
* 17 7779
+ 9958 1
spec 9945 9959 1778
* 1031 1
= 9961 5
imp 9962 89
all 9963
imp 9964 89
s 8024
* 7624 9966
* 112 9966
+ 9968 5
* 6979 9969
s 9970
= 1 9951
* 7922 1
s 9973
* 127 9974
+ 9975 1
* 7922 9976
s 9977
* 7924 9974
= 9978 9979
* 7279 1
s 9981
* 5 9982
+ 9983 1
* 7279 9984
s 9985
* 7279 5
s 9987
* 9988 9982
= 9986 9989
all 9990
spec 821 6979 1778
spec 9991 112 9992
spec 9980 5 9993
refl 9971
law 9995
subst 9972 9971 9967 9994 9996
imp 2911 89
* 7924 9922
= 7950 9999
imp 10000 89
all 10001
imp 10002 89
* 7279 240
s 10004
= 9961 10005
imp 10006 89
all 10007
imp 10008 89
* 10005 5
= 9961 10010
imp 10011 89
all 10012
imp 10013 89
imp 10009 10014
= 7874 17
imp 10016 89
all 10017
imp 10018 89
= 7874 69
imp 10020 89
all 10021
imp 10022 89
imp 10019 10023
all 10024
* 193 457
s 10026
spec 719 10027 1778
spec 10025 7624 10028
spec 10015 9966 10029
= 9936 10005
imp 10031 89
all 10032
imp 10033 89
imp 2525 10034
spec 10035 1 1778
spec 210 1 1778
spec 209 127 10037
spec 722 1 1778
spec 721 127 10039
mp 9920 10040 1778
mp 3144 10038 10041
mp 9998 10042 1778
mp 1608 10036 10043
mp 7954 10030 10044
mp 10003 1778 10045
intro 10046
* 7279 112
s 10048
* 10005 10049
= 9936 10050
imp 10051 89
all 10052
imp 10053 89
subst 2333 1 127 1778 2463
* 458 610
s 10056
* 10057 1
= 10058 5
imp 10059 89
all 10060
imp 10061 89
* 9966 7624
= 1 9999
* 7924 1
* 1 7924
= 10065 10066
spec 66 7624 1778
spec 10067 9966 10068
refl 9967
law 10070
subst 10064 9967 10063 10069 10071
* 6178 1
= 10073 9922
imp 10074 89
all 10075
imp 10076 89
= 10058 10049
imp 10078 89
all 10079
imp 10080 89
* 10049 5
= 10058 10082
imp 10083 89
all 10084
imp 10085 89
imp 10081 10086
* 582 573
s 10088
* 10089 1
= 10090 17
imp 10091 89
all 10092
imp 10093 89
= 10090 69
imp 10095 89
all 10096
imp 10097 89
imp 10094 10098
all 10099
spec 719 6149 1778
spec 10100 9966 10101
spec 10087 7624 10102
* 6149 17
= 10104 9966
spec 10075 17 1778
mp 10105 10106 1778
intro 10107
mp 10077 10103 10108
subst 10062 10063 9967 10072 10109
subst 10054 127 1 10055 10110
mp 10003 1778 10111
intro 10112
mp 9998 10047 10113
intro 10114
dne 10115
subst 9965 9967 9971 9997 10116
intro 10117
gen 10118
mp 9957 9960 10119
intro 10120
mp 9947 1778 10121
intro 10122
gen 10123
mp 9844 1778 10124
intro 10125
dne 10126
mp 9931 1778 10127
intro 10128
gen 10129
mp 9847 9916 10130
intro 10131
dne 10132
mp 9840 1778 10133
intro 10134
gen 10135
mp 9762 9825 10136
intro 10137
dne 10138
intro 10139
intro 10140
gen 10141
mp 9777 9821 10142
mp 9765 9769 10143
intro 10144
intro 10145
gen 10146
gen 10147
mp 847 9758 10148
intro 10149
s 148
* 17 10151
+ 10152 5
* 112 10153
s 10154
= 10155 1
* 17 17
* 5 10157
* 1 10158
+ 1806 2711
+ 10159 10160
+ 51 10161
s 763
* 10163 10151
= 1 10164
= 10164 1
+ 51 2711
+ 51 1806
* 10167 10168
+ 51 2696
+ 51 2751
* 10170 10171
= 10172 1
+ 10159 2711
+ 10168 10174
* 5 8835
+ 10176 2696
+ 10171 10177
= 10178 1
+ 1806 10174
+ 51 10180
+ 2751 10177
+ 51 10182
= 10183 428
+ 10176 1
+ 2751 10185
+ 2751 1
+ 10176 10187
= 10186 10188
+ 2809 8
+ 2809 1
+ 5 10191
= 10190 10192
all 10193
spec 34 1806 1778
spec 10194 10159 10195
spec 10189 2711 10196
refl 10181
law 10198
subst 10184 10180 10161 10197 10199
+ 10171 1
+ 51 10187
= 10201 10202
+ 8369 1
= 10204 9664
all 10205
spec 23 51 1778
spec 10206 1806 10207
spec 10203 10174 10208
subst 10179 10181 10162 10200 10209
* 51 10168
* 2711 10168
+ 10211 10212
* 51 10171
* 2696 10171
+ 10214 10215
= 10216 1
+ 10168 10212
+ 10171 10215
= 10219 10201
= 10215 1
+ 2711 10159
+ 2696 1
+ 1 2696
= 10223 10224
spec 15 2711 1778
spec 10225 10159 10226
* 2711 1806
+ 9138 10228
* 2696 51
* 2696 2751
+ 10230 10231
= 10232 1
+ 2711 10228
+ 2696 10231
= 10235 10223
= 10231 1
* 1 10157
* 5 10238
* 5 8834
* 17 10240
= 10241 1
* 64 10157
spec 2714 10157 2716
* 59 10157
* 69 8834
* 1 8834
= 10246 10247
refl 10245
law 10249
subst 10248 59 64 2724 10250
= 1 10246
spec 84 10157 2734
subst 10252 10245 10239 10253 10250
subst 10242 10245 10243 10251 10254
subst 10242 10243 10159 10244 10255
* 17 1806
* 5 10257
* 112 2751
* 17 10259
= 10260 70
= 10259 1
* 1806 17
spec 2754 17 2755
* 70 17
* 148 112
= 10266 2745
refl 10265
law 10268
subst 10267 70 1806 2763 10269
= 1 10266
spec 2731 17 2772
subst 10271 10265 10257 10272 10269
subst 10262 10265 10263 10270 10273
subst 10262 10263 10238 10264 10274
refl 10258
law 10276
subst 10261 10257 10238 10275 10277
spec 2813 1806 2814
subst 10237 10258 10239 10278 10279
subst 10237 10239 10159 10256 10280
refl 10234
law 10282
subst 10236 10228 10159 10281 10283
+ 1 10231
= 10232 10285
spec 53 2711 1778
refl 10229
law 10288
subst 10286 9138 2711 10287 10289
subst 10233 10234 10222 10284 10290
* 2696 428
+ 10230 2739
= 10292 10293
* 2701 8
+ 2741 2786
= 10295 10296
all 10297
spec 74 2711 1778
spec 10298 51 10299
spec 10294 1806 10300
subst 10221 10229 10222 10291 10301
subst 10221 10222 10174 10227 10302
refl 10218
law 10304
subst 10220 10212 10174 10303 10305
+ 1 10215
= 10216 10307
= 10214 1
* 51 51
* 51 1806
+ 10310 10311
* 51 2751
+ 10310 10313
= 10314 1
+ 51 10311
+ 51 10313
= 10317 428
spec 56 1806 1778
refl 10316
law 10320
subst 10318 10311 1806 10319 10321
+ 1 10313
= 10314 10323
spec 56 51 1778
refl 10312
law 10326
subst 10324 10310 51 10325 10327
subst 10315 10316 10168 10322 10328
* 51 428
+ 10310 55
= 10330 10331
spec 9633 51 9634
spec 10332 1806 10333
subst 10309 10312 10168 10329 10334
refl 10213
law 10336
subst 10308 10211 10168 10335 10337
subst 10217 10218 10175 10306 10338
* 10170 1
+ 55 2739
= 10340 10341
spec 8373 2711 8374
spec 10342 10168 10343
subst 10173 10213 10175 10339 10344
subst 10173 10175 10162 10210 10345
* 10167 812
* 10170 10151
= 10348 10340
= 10151 1
+ 1806 51
+ 1 2751
= 10187 10352
spec 15 1806 1778
spec 10353 51 10354
s 1806
+ 2751 51
= 1 10357
= 10357 1
+ 1806 0
s 10360
+ 2751 0
s 10362
= 10363 193
add0 1806
law 10365
refl 10361
law 10367
subst 10364 10360 1806 10366 10368
addS 1806 0
law 10370
subst 10359 10361 10356 10369 10371
refl 10351
law 10373
subst 10358 10351 10356 10372 10374
= 10151 193
refl 812
law 10377
subst 10376 70 1806 2763 10378
subst 10350 10356 10351 10375 10379
subst 10350 10351 10168 10355 10380
refl 10347
law 10382
subst 10349 812 10168 10381 10383
* 1 10151
= 10164 10385
= 10163 1
+ 2711 51
spec 10225 51 10226
s 2711
+ 2696 51
= 1 10391
= 10391 1
+ 2711 0
s 10394
+ 2696 0
s 10396
= 10397 193
add0 2711
law 10399
refl 10395
law 10401
subst 10398 10394 2711 10400 10402
addS 2711 0
law 10404
subst 10393 10395 10390 10403 10405
refl 10388
law 10407
subst 10392 10388 10390 10406 10408
= 10163 193
refl 817
law 10411
subst 10410 69 2711 2819 10412
subst 10387 10390 10388 10409 10413
subst 10387 10388 10167 10389 10414
refl 818
law 10416
subst 10386 817 10167 10415 10417
subst 10166 10347 10169 10384 10418
subst 10166 10169 10162 10346 10419
subst 10165 818 10162 10420 10417
+ 10161 51
+ 2751 2696
+ 10176 10423
+ 10424 51
= 10425 1
+ 51 10160
+ 10159 10427
+ 10176 428
+ 51 10185
= 10429 10430
* 17 8856
+ 10432 8
+ 10432 1
+ 5 10434
= 10433 10435
all 10436
spec 34 10159 1778
spec 10437 51 10438
spec 10431 10160 10439
+ 10160 51
+ 10159 10441
+ 10423 51
+ 10176 10443
= 10444 10185
= 10443 1
+ 1806 10167
+ 2751 428
= 10448 10202
spec 10194 51 10195
spec 10449 2711 10450
+ 1806 10388
+ 2751 10391
= 10453 10187
refl 10452
law 10455
subst 10454 10388 10167 10389 10456
+ 10423 1
+ 2751 10223
= 10458 10459
+ 2809 5
+ 10461 1
= 10462 10190
all 10463
spec 23 1806 1778
spec 10464 2711 10465
spec 10460 51 10466
subst 10446 10452 10447 10457 10467
subst 10446 10447 10427 10451 10468
refl 10442
law 10470
subst 10445 10441 10427 10469 10471
+ 10424 1
+ 10176 10458
= 10473 10474
+ 10432 5
+ 10476 1
= 10477 10433
all 10478
spec 23 10159 1778
spec 10479 10160 10480
spec 10475 51 10481
subst 10426 10442 10428 10472 10482
subst 10426 10428 10162 10440 10483
s 10161
= 1 10425
+ 10161 0
s 10487
+ 10424 0
s 10489
= 10490 193
add0 10161
law 10492
refl 10488
law 10494
subst 10491 10487 10161 10493 10495
addS 10161 0
law 10497
subst 10426 10488 10485 10496 10498
refl 10422
law 10500
subst 10486 10422 10485 10499 10501
= 10155 193
= 10154 1
+ 2853 5
+ 1 10505
* 17 10506
+ 2697 17
+ 5 10508
* 112 10509
= 10510 1
* 17 10505
+ 70 10512
* 112 10508
+ 148 10514
= 10515 1
+ 1806 10512
+ 2751 10514
= 10518 10187
= 10514 1
* 17 2853
+ 10521 69
* 112 2697
+ 10523 763
= 10524 1
+ 10159 69
+ 10176 763
= 10527 10185
refl 10526
law 10529
subst 10528 69 2711 2819 10530
+ 1 763
= 10524 10532
= 10523 1
* 17 2711
* 1 10535
* 5 9523
= 10537 59
= 9523 1
* 2711 17
spec 2813 17 2814
* 69 17
= 9529 2745
refl 10542
law 10544
subst 10543 69 2711 2819 10545
= 1 9529
spec 2826 17 2827
subst 10547 10542 10535 10548 10545
subst 10539 10542 10540 10546 10549
subst 10539 10540 10158 10541 10550
refl 10536
law 10552
subst 10538 10535 10158 10551 10553
* 1806 2711
spec 2754 2711 2755
* 70 2711
* 148 2696
= 10558 2705
refl 10557
law 10560
subst 10559 70 1806 2763 10561
= 1 10558
spec 2731 2711 2772
subst 10563 10557 10521 10564 10561
subst 10534 10557 10555 10562 10565
subst 10534 10555 10536 10556 10566
subst 10534 10536 10159 10554 10567
refl 10522
law 10569
subst 10533 10521 10159 10568 10570
subst 10525 10526 10174 10531 10571
+ 2697 1
* 112 10573
+ 10523 708
= 10574 10575
spec 9053 2853 9054
spec 10576 5 10577
subst 10520 10522 10174 10572 10578
refl 10517
law 10580
subst 10519 10512 10174 10579 10581
+ 1 10514
= 10515 10583
refl 10513
law 10585
subst 10584 70 1806 2763 10586
subst 10516 10517 10180 10582 10587
spec 9053 1 9054
spec 8217 10505 10589
subst 10511 10513 10180 10588 10590
subst 10511 10180 10161 10197 10591
= 10154 708
= 10153 1
+ 10505 1
+ 10508 5
= 10596 1
+ 2853 13
+ 2697 8
+ 5 10573
= 10599 10600
+ 2702 8
+ 2702 1
+ 5 10603
= 10602 10604
all 10605
spec 34 2853 1778
spec 10606 1 10607
spec 10601 5 10608
+ 2853 8
+ 2697 18
= 10611 10573
refl 10610
law 10613
subst 10612 8 13 8417 10614
+ 10508 1
+ 2697 25
= 10616 10617
+ 2702 5
+ 10619 1
= 10620 10602
all 10621
spec 23 2853 1778
spec 10622 5 10623
spec 10618 1 10624
subst 10597 10610 10598 10615 10625
subst 10597 10598 10506 10609 10626
= 10153 13
= 10152 1
* 5 10168
* 17 10171
= 10631 1
+ 5 2853
spec 7529 2853 7530
+ 8201 2871
+ 8204 2808
= 10636 1
+ 5 2871
+ 17 2808
= 10639 25
refl 10638
law 10641
subst 10640 2871 2853 2884 10642
+ 1 2808
= 10636 10644
refl 10635
law 10646
subst 10645 8201 5 8227 10647
subst 10637 10638 10633 10643 10648
spec 8234 1806 8235
subst 10632 10635 10633 10649 10650
subst 10632 10633 10505 10634 10651
= 10152 70
refl 813
law 10654
subst 10653 812 10168 10381 10655
subst 10629 10630 10505 10652 10656
refl 814
law 10658
subst 10628 813 10505 10657 10659
subst 10594 10595 10506 10627 10660
refl 815
law 10662
subst 10593 814 10506 10661 10663
subst 10504 10507 10161 10592 10664
refl 816
law 10666
subst 10503 815 10161 10665 10667
subst 10156 10485 10422 10502 10668
subst 10156 10422 10162 10484 10669
subst 10156 10162 818 10421 10670
gen 10671
gen 10672
gen 10673
mp 822 10150 10674
intro 10675
* 5495 5
* 6149 1
s 10678
= 10677 10679
imp 10680 89
all 10681
imp 10682 89
imp 10683 89
all 10684
imp 10685 89
= 58 240
imp 10687 89
all 10688
spec 6976 193 1778
spec 432 1 1778
mp 432 10690 10691
imp 950 186
imp 6816 10693
spec 9806 17 9807
spec 10694 112 10695
+ 193 5
= 10697 17
spec 654 5 1778
+ 6 17
= 10700 1
+ 51 13
+ 168 5
= 1 10703
= 10703 1
+ 51 17
+ 10706 5
= 10707 1
+ 51 18
= 10709 428
refl 9664
law 10711
subst 10710 8 13 8417 10712
+ 10706 1
+ 51 25
= 10714 10715
spec 10206 5 10207
spec 10716 1 10717
subst 10708 9664 10702 10713 10718
= 10703 13
= 168 1
+ 5 51
spec 7529 51 7530
+ 17 51
= 1 10724
= 10724 1
+ 5 0
s 10727
+ 17 0
s 10729
= 10730 193
add0 5
law 10732
refl 10728
law 10734
subst 10731 10727 5 10733 10735
addS 5 0
law 10737
subst 10726 10728 6 10736 10738
refl 10722
law 10740
subst 10725 10722 6 10739 10741
subst 10721 10722 8369 10723 10742
refl 7
law 10744
subst 10720 6 8369 10743 10745
subst 10705 10204 10702 10719 10746
subst 10704 7 10702 10747 10745
+ 428 5
spec 10206 1 10207
spec 10205 5 10750
= 10700 42
= 6 1
+ 1 51
spec 15 1 1778
spec 14 51 10755
= 1 10722
= 10722 1
+ 1 0
s 10759
= 10728 193
add0 1
law 10762
refl 10760
law 10764
subst 10761 10759 1 10763 10765
addS 1 0
law 10767
subst 10758 10760 193 10766 10768
refl 10754
law 10770
subst 10757 10754 193 10769 10771
subst 10753 10754 428 10756 10772
refl 10697
law 10774
subst 10752 193 428 10773 10775
subst 10701 10749 10702 10751 10776
subst 10701 10702 7 10748 10777
subst 10701 7 17 1778 10778
mp 10698 10699 10779
intro 10780
mp 656 10696 10781
mp 1407 10782 1778
mp 7551 10692 10783
* 7130 5
s 10073
= 10785 10786
imp 10787 89
all 10788
imp 10789 89
imp 10790 89
all 10791
imp 10792 89
* 5495 1
* 5494 5494
* 5494 10795
s 10796
= 10794 10797
imp 10798 89
all 10799
= 428 5494
imp 10801 89
all 10802
imp 10803 89
spec 761 790 1778
spec 4999 240 5000
mp 4989 10806 5002
mp 7023 10807 1778
mp 10804 10805 10808
* 241 610
s 10810
* 10811 5
s 10058
= 10812 10813
imp 10814 89
all 10815
imp 10816 89
imp 10817 89
all 10818
imp 10819 89
* 238 17
* 238 7129
* 10821 10822
+ 10823 5
* 7130 10824
= 10825 10786
imp 10826 89
all 10827
imp 10828 89
* 261 5494
* 4763 10830
+ 10831 1
spec 10818 10832 1778
* 5495 10832
* 6149 10831
s 10835
= 10834 10836
spec 10827 10831 1778
= 10825 1
* 5495 10831
+ 10840 10794
* 7130 10823
+ 10842 10785
= 10843 1
+ 10840 10797
* 7129 7129
* 7129 10846
s 10847
+ 10842 10848
= 10849 1
* 903 10831
s 10851
+ 10840 10852
* 6062 10823
s 10854
+ 10842 10855
= 10856 1
+ 5495 903
* 10858 10831
s 10859
+ 7130 6062
* 10861 10823
s 10862
* 1 10823
s 10864
= 10863 10865
= 1 6178
= 6178 1
+ 261 168
* 10869 457
s 10870
+ 238 261
* 10872 494
s 10873
= 10874 1
+ 5494 903
s 10876
= 1 10861
+ 7130 1
+ 7129 1
s 10880
= 10879 10881
spec 11 5494 1778
spec 10882 903 10883
refl 10858
law 10885
subst 10878 10858 10877 10884 10886
= 10874 193
* 10872 1
+ 249 266
= 10889 10890
+ 241 5
* 10892 1
* 241 1
+ 10894 59
= 10893 10895
all 10896
spec 80 261 1778
spec 10897 168 10898
spec 10891 457 10899
refl 10871
law 10901
subst 10888 10870 10876 10900 10902
subst 10875 10877 10858 10887 10903
s 4181
= 6178 10905
+ 261 17
s 10907
= 1 10872
addS 261 17
law 10910
refl 10869
law 10912
subst 10909 10869 10908 10911 10913
= 241 193
+ 238 112
= 1 10916
refl 10907
law 10918
subst 10917 10907 127 1778 10919
refl 238
law 10921
subst 10915 127 10907 10920 10922
subst 8380 10908 10869 10914 10923
refl 6149
law 10925
subst 10906 238 10869 10924 10926
subst 10868 10871 10858 10904 10927
subst 10867 6149 10858 10928 10926
refl 10860
law 10930
subst 10866 10858 6149 10929 10931
+ 10840 10851
s 10933
+ 10842 10854
s 10935
= 10936 193
= 1 10862
* 10861 1
* 7130 1
* 6062 1
+ 10940 10941
= 10939 10942
+ 10811 5
* 10944 1
* 10811 1
+ 10946 59
= 10945 10947
all 10948
spec 80 5495 1778
spec 10949 903 10950
spec 10943 10831 10951
refl 10859
law 10953
subst 10938 10859 10933 10952 10954
refl 10934
law 10956
subst 10937 10933 10859 10955 10957
addS 10840 10851
law 10959
subst 10857 10934 10860 10958 10960
subst 10857 10860 10836 10932 10961
+ 10842 193
= 10849 10963
= 1 10854
= 10854 1
* 168 4763
* 457 10830
* 10967 10968
* 494 10822
* 1 10970
= 10971 10847
* 261 10821
= 1 10973
= 10973 1
* 261 377
* 238 5213
= 10977 249
refl 10976
law 10979
subst 10978 377 457 1778 10980
+ 2697 2751
+ 2711 10982
+ 5 10983
= 1 10977
= 10977 1
+ 5 2711
* 8995 10987
* 8350 8837
= 10989 1
+ 10987 10982
+ 8837 1
+ 17 10223
= 10992 10993
spec 8108 2711 8109
spec 10994 10982 10995
* 51 10987
* 112 10987
+ 10997 10998
* 51 8837
* 127 8837
+ 11000 11001
= 11002 1
+ 10987 10998
+ 8837 11001
= 11005 10992
= 11001 1
+ 2751 2697
+ 1 2809
= 10191 11009
spec 15 2751 1778
spec 11010 2697 11011
* 112 2711
+ 148 11013
* 127 2696
+ 146 11015
= 11016 1
+ 2751 11013
+ 2809 11015
= 11019 10191
= 11015 1
* 5 763
* 17 1609
= 11023 70
refl 11022
law 11025
subst 11024 763 2696 2843 11026
* 2751 17
* 2809 1
* 17 2539
= 11029 11030
spec 2732 112 2733
spec 11031 17 11032
* 148 17
* 146 112
= 11035 2745
refl 11034
law 11037
subst 11036 148 2751 2835 11038
= 1 11035
* 146 1
* 127 70
= 11041 11042
spec 9539 5 9540
spec 11043 17 11044
subst 11040 11034 11013 11045 11038
subst 11021 11034 11028 11039 11046
subst 11021 11028 11022 11033 11047
subst 11021 11022 2697 11027 11048
refl 11018
law 11050
subst 11020 11013 2697 11049 11051
+ 1 11015
= 11016 11053
refl 11014
law 11055
subst 11054 148 2751 2835 11056
subst 11017 11018 11008 11052 11057
* 127 25
+ 146 2539
= 11059 11060
* 240 8
+ 2526 8366
= 11062 11063
all 11064
spec 74 112 1778
spec 11065 5 11066
spec 11061 2711 11067
subst 11007 11014 11008 11058 11068
subst 11007 11008 10982 11012 11069
refl 11004
law 11071
subst 11006 10998 10982 11070 11072
+ 1 11001
= 11002 11074
= 11000 1
* 51 2711
+ 358 11077
+ 5389 9608
= 11079 1
+ 5 11077
+ 17 9608
= 11082 25
spec 56 2711 1778
refl 11081
law 11085
subst 11083 11077 2711 11084 11086
+ 1 9608
= 11079 11088
refl 11078
law 11090
subst 11089 358 5 9622 11091
subst 11080 11081 10987 11087 11092
spec 9629 2711 9635
subst 11076 11078 10987 11093 11094
refl 10999
law 11096
subst 11075 10997 10987 11095 11097
subst 11003 11004 10991 11073 11098
spec 9729 10987 9730
subst 10990 10999 10991 11099 11100
subst 10990 10991 10984 10996 11101
* 8995 377
* 8350 5213
= 11104 9727
= 5213 1
* 10706 5
* 8995 17
= 11108 1
+ 358 69
+ 5389 763
= 11111 1
+ 5 69
+ 17 763
= 11114 25
refl 11113
law 11116
subst 11115 69 2711 2819 11117
= 11111 10532
refl 11110
law 11120
subst 11119 358 5 9622 11121
subst 11112 11113 10987 11118 11122
= 9709 9712
spec 8373 17 8374
spec 11124 5 11125
subst 11109 11110 10987 11123 11126
= 5213 1806
= 261 1
spec 6627 51 6628
= 1 9187
= 9187 1
= 9192 193
add0 17
law 11134
refl 10730
law 11136
subst 11133 10729 17 11135 11137
addS 17 0
law 11139
subst 11132 10730 168 11138 11140
refl 10724
law 11142
subst 11131 10724 168 11141 11143
subst 11129 10724 10706 11130 11144
refl 377
law 11146
subst 11128 168 10706 11145 11147
subst 11106 11107 10987 11127 11148
refl 11103
law 11150
subst 11105 377 10987 11149 11151
* 1 5213
= 10977 11153
subst 11154 261 8995 9205 10980
subst 10986 11103 10988 11152 11155
subst 10986 10988 10984 11102 11156
subst 10985 10976 10984 11157 10980
+ 5 2751
* 10706 11159
+ 17 2809
* 8995 11161
= 11162 1
+ 2711 2697
+ 11159 11164
+ 2696 2702
+ 11161 11166
= 11167 1
+ 2751 11164
+ 5 11169
+ 2809 11166
+ 17 11171
= 11172 25
= 11171 1
+ 2711 11008
+ 2809 2702
+ 2696 11176
= 11177 10223
refl 11175
law 11179
subst 11178 11008 10982 11012 11180
+ 2809 10223
+ 2696 10191
= 11182 11183
+ 8966 8
+ 8966 1
+ 5 11186
= 11185 11187
all 11188
spec 34 2751 1778
spec 11189 2711 11190
spec 11184 2697 11191
subst 11174 11175 10983 11181 11192
refl 11170
law 11194
subst 11173 11169 10983 11193 11195
+ 11161 1
+ 17 10191
= 11197 11198
spec 8108 2751 8109
spec 11199 11164 11200
subst 11168 11170 10984 11196 11201
* 51 11159
* 17 11159
+ 11203 11204
* 51 11161
* 112 11161
+ 11206 11207
= 11208 1
+ 11159 11204
+ 11161 11207
= 11211 11197
= 11207 1
+ 69 2808
+ 763 2810
= 11215 1
+ 2711 2808
+ 2696 2810
= 11218 10223
refl 11217
law 11220
subst 11219 2808 2697 2831 11221
+ 1 2810
= 11215 11223
refl 11214
law 11225
subst 11224 69 2711 2819 11226
subst 11216 11217 11164 11222 11227
* 112 25
+ 763 708
= 11229 11230
spec 9053 5 9054
spec 11231 2751 11232
subst 11213 11214 11164 11228 11233
refl 11210
law 11235
subst 11212 11204 11164 11234 11236
+ 1 11207
= 11208 11238
= 11206 1
+ 358 10313
* 51 2809
+ 5389 11242
= 11243 1
+ 5 10313
+ 17 11242
= 11246 25
spec 56 2751 1778
refl 11245
law 11249
subst 11247 10313 2751 11248 11250
+ 1 11242
= 11243 11252
refl 11241
law 11254
subst 11253 358 5 9622 11255
subst 11244 11245 11159 11251 11256
spec 9629 2751 9635
subst 11240 11241 11159 11257 11258
refl 11205
law 11260
subst 11239 11203 11159 11259 11261
subst 11209 11210 11165 11237 11262
spec 11124 11159 11125
subst 11163 11205 11165 11263 11264
subst 11163 11165 10984 11202 11265
* 10706 4763
* 8995 10821
= 11268 9709
= 10821 1
* 8995 5
* 8350 17
= 11272 1
+ 358 148
+ 5389 146
= 11275 1
+ 5 148
+ 17 146
= 11278 25
refl 11277
law 11280
subst 11279 148 2751 2835 11281
+ 1 146
= 11275 11283
refl 11274
law 11285
subst 11284 358 5 9622 11286
subst 11276 11277 11159 11282 11287
spec 9729 5 9730
subst 11273 11274 11159 11288 11289
= 10821 1806
refl 4763
law 11292
subst 11291 261 8995 9205 11293
subst 11270 11271 11159 11290 11294
refl 11267
law 11296
subst 11269 4763 11159 11295 11297
* 1 10821
= 10973 11299
refl 10967
law 11301
subst 11300 168 10706 11145 11302
subst 10975 11267 11160 11298 11303
subst 10975 11160 10984 11266 11304
subst 10975 10984 10976 11158 11305
subst 10975 10976 5494 10981 11306
subst 10974 10967 5494 11307 11302
* 7129 1
= 11309 10847
= 1 10970
= 10970 1
* 457 261
* 11313 5494
* 494 238
* 11315 7129
* 1 7129
= 11316 11317
spec 4195 261 4196
refl 11314
law 11320
subst 11318 11313 5494 11319 11321
= 1 11316
* 11315 1
* 494 249
= 11324 11325
spec 4226 261 4227
spec 11326 5494 11327
subst 11323 11314 10968 11328 11321
subst 11312 11314 10795 11322 11329
refl 10968
law 11331
subst 11311 10968 10795 11330 11332
refl 10796
law 11334
subst 11310 10795 10968 11333 11335
subst 10972 5494 10967 11308 11336
* 10821 1
* 6062 11338
* 10973 3284
= 11339 11340
* 6108 59
* 610 1
* 246 11343
= 11342 11344
all 11345
* 241 17
* 11347 59
* 502 70
= 11348 11349
all 11350
all 11351
spec 769 168 1778
spec 11352 457 11353
spec 11346 4763 11354
spec 11341 10830 11355
subst 10966 10969 10796 11337 11356
refl 10851
law 11358
subst 10965 10851 10796 11357 11359
refl 10845
law 11361
subst 10964 10796 10851 11360 11362
subst 10850 10853 10836 10962 11363
+ 10842 1
= 10843 11365
refl 10841
law 11367
subst 11366 10794 10797 1778 11368
subst 10844 10845 10836 11364 11369
+ 10823 1
* 7130 11371
+ 10842 10940
= 11372 11373
* 10811 8
+ 10812 10946
= 11375 11376
all 11377
spec 74 5495 1778
spec 11378 10831 11379
spec 11374 1 11380
subst 10839 10841 10836 11370 11381
mp 10837 10838 11382
intro 11383
mp 10829 10833 11384
intro 11385
mp 10820 1778 11386
intro 11387
gen 11388
mp 10800 10809 11389
intro 11390
dne 11391
mp 10793 1778 11392
intro 11393
gen 11394
mp 10689 10784 11395
intro 11396
dne 11397
mp 10686 1778 11398
intro 11399
gen 11400
mp 233 1778 11401
intro 11402
dne 11403
intro 11404
intro 11405
intro 11406
intro 11407
gen 11408
gen 11409
gen 11410
gen 11411
mp 811 10676 11412
intro 11413
* 1609 69
= 11415 1
* 112 83
* 112 69
* 127 11418
= 11419 1
* 112 2713
* 146 148
= 1 11422
spec 11043 70 11044
refl 765
law 11425
subst 11423 765 11421 11424 11426
= 11419 2539
= 11418 1
= 1 2832
= 2832 1
subst 11431 2871 2853 2884 2888
subst 11430 2713 2853 11432 2887
* 17 64
= 11013 1
* 1 69
= 11022 59
refl 11436
law 11438
subst 11437 69 2711 2819 11439
spec 2754 5 2755
* 70 5
= 11034 1806
refl 11442
law 11444
subst 11443 70 1806 2763 11445
= 1 11034
spec 2731 5 2772
subst 11447 11442 11434 11448 11445
subst 11435 11442 1807 11446 11449
subst 11435 1807 11436 11441 11450
subst 11435 11436 2853 11440 11451
= 11418 708
refl 83
law 11454
subst 11453 59 64 2724 11455
subst 11429 11434 2853 11452 11456
subst 11429 2853 2713 11433 11457
refl 11417
law 11459
subst 11428 83 2713 11458 11460
subst 11420 11421 765 11427 11461
spec 9538 59 9541
subst 11416 11417 765 11462 11463
gen 11464
gen 11465
gen 11466
gen 11467
mp 770 11414 11468
intro 11469
spec 752 1 1778
mp 699 11471 1778
* 17 10157
s 11473
= 529 11474
imp 11475 89
all 11476
imp 11477 89
s 59
* 6 11479
= 11480 756
spec 11476 11479 1778
s 64
* 193 11483
* 1 1
* 1 11485
s 11486
= 11484 11487
subst 1938 5 193 1778 2329
* 6 5
s 11490
* 5740 11491
= 11492 1
+ 11485 11486
+ 11485 11494
+ 11485 11495
+ 1 11496
+ 1 11497
+ 1 11498
+ 51 11499
+ 51 11500
* 193 193
* 193 11502
s 11503
* 6 6
* 6 11505
s 11506
= 1 11507
= 11507 1
+ 11500 51
+ 754 755
+ 754 11511
+ 754 11512
+ 5 11513
+ 5 11514
+ 5 11515
+ 51 11516
+ 11517 51
= 11518 1
+ 11499 51
+ 51 11520
+ 11516 51
+ 51 11522
= 11523 428
= 11522 1
+ 51 11498
+ 1 11526
spec 9665 11498 9667
+ 11498 51
+ 1 11529
+ 11515 51
+ 5 11531
= 11532 8
= 11531 1
+ 51 11497
+ 1 11535
spec 9665 11497 9667
+ 11497 51
+ 1 11538
+ 11514 51
+ 5 11540
= 11541 8
= 11540 1
+ 51 11496
+ 1 11544
spec 9665 11496 9667
+ 11496 51
+ 1 11547
+ 11513 51
+ 5 11549
= 11550 8
= 11549 1
+ 51 11495
+ 11485 11553
+ 754 428
+ 754 1
+ 51 11556
= 11555 11557
+ 10157 8
+ 10157 1
+ 5 11560
= 11559 11561
all 11562
spec 34 11485 1778
spec 11563 51 11564
spec 11558 11495 11565
+ 11495 51
+ 11485 11567
+ 11512 51
+ 754 11569
= 11570 11556
= 11569 1
+ 51 11494
+ 11485 11573
spec 11558 11494 11565
+ 11494 51
+ 11485 11576
+ 11511 51
+ 754 11578
= 11579 11556
= 11578 1
+ 51 11486
+ 11485 11582
spec 11558 11486 11565
+ 11486 51
+ 11485 11585
+ 755 51
+ 754 11587
= 11588 11556
+ 755 1
+ 1 755
= 11590 11591
spec 15 11486 1778
spec 11592 51 11593
refl 11586
law 11595
subst 11589 11585 11582 11594 11596
+ 11511 1
+ 754 11590
= 11598 11599
+ 10157 5
+ 11601 1
= 11602 11559
all 11603
spec 23 11485 1778
spec 11604 11486 11605
spec 11600 51 11606
subst 11581 11586 11583 11597 11607
subst 11581 11583 11573 11584 11608
refl 11577
law 11610
subst 11580 11576 11573 11609 11611
+ 11512 1
+ 754 11598
= 11613 11614
spec 11604 11494 11605
spec 11615 51 11616
subst 11572 11577 11574 11612 11617
subst 11572 11574 11553 11575 11618
refl 11568
law 11620
subst 11571 11567 11553 11619 11621
+ 11513 1
+ 754 11613
= 11623 11624
spec 11604 11495 11605
spec 11625 51 11626
subst 11552 11568 11554 11622 11627
subst 11552 11554 11544 11566 11628
refl 11548
law 11630
subst 11551 11547 11544 11629 11631
+ 11514 1
+ 5 11623
= 11633 11634
spec 22 11496 8150
spec 11635 51 11636
subst 11543 11548 11545 11632 11637
subst 11543 11545 11535 11546 11638
refl 11539
law 11640
subst 11542 11538 11535 11639 11641
+ 11515 1
+ 5 11633
= 11643 11644
spec 22 11497 8150
spec 11645 51 11646
subst 11534 11539 11536 11642 11647
subst 11534 11536 11526 11537 11648
refl 11530
law 11650
subst 11533 11529 11526 11649 11651
+ 11516 1
+ 5 11643
= 11653 11654
spec 22 11498 8150
spec 11655 51 11656
subst 11525 11530 11527 11652 11657
subst 11525 11527 11500 11528 11658
refl 11521
law 11660
subst 11524 11520 11500 11659 11661
+ 11517 1
+ 51 11653
= 11663 11664
spec 10206 11499 10207
spec 11665 51 11666
subst 11519 11521 11501 11662 11667
s 11500
= 1 11518
+ 11500 0
s 11671
+ 11517 0
s 11673
= 11674 193
add0 11500
law 11676
refl 11672
law 11678
subst 11675 11671 11500 11677 11679
addS 11500 0
law 11681
subst 11519 11672 11669 11680 11682
refl 11510
law 11684
subst 11670 11510 11669 11683 11685
= 11507 193
= 11506 1
+ 1 11485
+ 1 11689
+ 51 11690
* 428 11691
+ 5 754
+ 5 11693
+ 51 11694
* 8369 11695
= 11696 1
+ 1 11495
+ 11691 11698
+ 5 11512
+ 11695 11700
= 11701 1
+ 11690 11698
+ 51 11703
+ 11694 11700
+ 51 11705
= 11706 428
= 11705 1
+ 11689 11698
+ 1 11709
+ 11693 11700
+ 5 11711
= 11712 8
= 11711 1
+ 11485 11698
+ 1 11715
+ 754 11700
+ 5 11717
= 11718 8
+ 754 8
+ 5 11556
= 11720 11721
spec 11563 1 11564
spec 11722 11495 11723
refl 11716
law 11725
subst 11719 11715 11497 11724 11726
+ 11693 1
= 11728 11721
spec 22 11485 8150
spec 11729 11698 11730
subst 11714 11716 11498 11727 11731
refl 11710
law 11733
subst 11713 11709 11498 11732 11734
+ 11694 1
+ 5 11728
= 11736 11737
spec 22 11689 8150
spec 11738 11698 11739
subst 11708 11710 11499 11735 11740
refl 11704
law 11742
subst 11707 11703 11499 11741 11743
+ 11695 1
+ 51 11736
= 11745 11746
spec 10206 11690 10207
spec 11747 11698 11748
subst 11702 11704 11500 11744 11749
* 51 11691
* 1 11691
+ 11751 11752
* 51 11695
* 5 11695
+ 11754 11755
= 11756 1
+ 11691 11752
+ 11695 11755
= 11759 11745
= 11755 1
* 1 11690
+ 52 11762
* 5 11694
+ 8201 11764
= 11765 1
+ 1 11762
+ 5 11764
= 11768 8
= 11764 1
* 1 11689
+ 11485 11771
* 5 11693
+ 754 11773
= 11774 11556
* 5 8
+ 754 59
= 11776 11777
spec 73 1 8255
spec 11778 11485 11779
refl 11772
law 11781
subst 11775 11771 11494 11780 11782
spec 11778 11689 11779
subst 11770 11772 11495 11783 11784
refl 11767
law 11786
subst 11769 11762 11495 11785 11787
+ 1 11764
= 11765 11789
refl 11763
law 11791
subst 11790 52 1 8263 11792
subst 11766 11767 11698 11788 11793
spec 8270 11690 8271
subst 11761 11763 11698 11794 11795
refl 11758
law 11797
subst 11760 11752 11698 11796 11798
+ 1 11755
= 11756 11800
= 11754 1
* 51 11690
+ 10310 11803
* 51 11694
+ 10310 11805
= 11806 1
+ 51 11803
+ 51 11805
= 11809 428
= 11805 1
* 51 11689
+ 55 11812
* 51 11693
+ 358 11814
= 11815 1
+ 1 11812
+ 5 11814
= 11818 8
= 11814 1
* 51 11485
+ 55 11821
* 51 754
+ 358 11823
= 11824 1
+ 1 11821
+ 5 11823
= 11827 8
spec 56 11485 1778
refl 11826
law 11830
subst 11828 11821 11485 11829 11831
+ 1 11823
= 11824 11833
refl 11822
law 11835
subst 11834 55 1 8764 11836
subst 11825 11826 11689 11832 11837
spec 9633 1 9634
spec 9632 11485 11839
subst 11820 11822 11689 11838 11840
refl 11817
law 11842
subst 11819 11812 11689 11841 11843
+ 1 11814
= 11815 11845
refl 11813
law 11847
subst 11846 55 1 8764 11848
subst 11816 11817 11690 11844 11849
spec 9632 11689 11839
subst 11811 11813 11690 11850 11851
refl 11808
law 11853
subst 11810 11803 11690 11852 11854
+ 1 11805
= 11806 11856
refl 11804
law 11858
subst 11857 10310 51 10325 11859
subst 11807 11808 11691 11855 11860
spec 10332 11690 10333
subst 11802 11804 11691 11861 11862
refl 11753
law 11864
subst 11801 11751 11691 11863 11865
subst 11757 11758 11699 11799 11866
spec 8373 1 8374
spec 8372 11691 11868
subst 11697 11753 11699 11867 11869
subst 11697 11699 11500 11750 11870
* 428 11502
* 8369 11505
= 11873 8370
= 11505 1
* 428 428
* 8369 8369
= 11877 1
+ 428 11689
spec 10205 11689 10750
* 1 428
+ 10330 11881
* 51 8369
* 5 8369
+ 11883 11884
= 11885 1
+ 428 11881
+ 8369 11884
= 11888 10204
= 11884 1
+ 52 11485
+ 8201 754
+ 1 754
= 11892 11893
refl 11891
law 11895
subst 11894 52 1 8263 11896
spec 8270 1 8271
subst 11890 11891 11689 11897 11898
refl 11887
law 11900
subst 11889 11881 11689 11899 11901
+ 1 11884
= 11885 11903
= 11883 1
+ 10310 358
= 11906 1
+ 51 55
+ 51 358
= 11909 428
refl 11908
law 11911
subst 11910 55 1 8764 11912
+ 1 358
= 11906 11914
refl 10331
law 11916
subst 11915 10310 51 10325 11917
subst 11907 11908 428 11913 11918
spec 10332 1 10333
subst 11905 10331 428 11919 11920
refl 11882
law 11922
subst 11904 10330 428 11921 11923
subst 11886 11887 11879 11902 11924
spec 8372 428 11868
subst 11878 11882 11879 11925 11926
subst 11878 11879 11691 11880 11927
* 428 193
* 8369 6
= 11930 8370
refl 11929
law 11932
subst 11931 193 428 10773 11933
* 1 6
= 11505 11935
refl 11502
law 11937
subst 11936 193 428 10773 11938
subst 11875 11929 11876 11934 11939
subst 11875 11876 11691 11928 11940
refl 11872
law 11942
subst 11874 11502 11691 11941 11943
* 1 11505
= 11506 11945
refl 11503
law 11947
subst 11946 193 428 10773 11948
subst 11688 11872 11692 11944 11949
subst 11688 11692 11500 11871 11950
refl 11504
law 11952
subst 11687 11503 11500 11951 11953
subst 11509 11669 11510 11686 11954
subst 11509 11510 11501 11668 11955
subst 11508 11504 11501 11956 11953
+ 51 428
+ 51 11689
* 11958 11959
+ 51 8369
+ 51 11693
* 11961 11962
= 11963 1
+ 1 11698
+ 51 11965
+ 11959 11966
+ 5 11700
+ 51 11968
+ 11962 11969
= 11970 1
+ 11689 11966
+ 51 11972
+ 11693 11969
+ 51 11974
= 11975 428
= 11974 1
+ 11485 11966
+ 1 11978
+ 754 11969
+ 5 11980
= 11981 8
= 11980 1
+ 11485 11965
+ 51 11984
+ 754 11968
+ 51 11986
= 11987 428
= 11986 1
spec 11722 11698 11723
subst 11989 11716 11498 11727 11990
refl 11985
law 11992
subst 11988 11984 11498 11991 11993
spec 11558 11965 11565
subst 11983 11985 11526 11994 11995
refl 11979
law 11997
subst 11982 11978 11526 11996 11998
spec 11729 11966 11730
subst 11977 11979 11527 11999 12000
subst 11977 11527 11500 11528 12001
refl 11973
law 12003
subst 11976 11972 11500 12002 12004
+ 11962 1
+ 51 11728
= 12006 12007
spec 10206 11689 10207
spec 12008 11966 12009
subst 11971 11973 11501 12005 12010
* 51 11959
* 428 11959
+ 12012 12013
* 51 11962
* 8369 11962
+ 12015 12016
= 12017 1
+ 11959 12013
+ 11962 12016
= 12020 12006
= 12016 1
+ 1 11494
+ 11959 12023
+ 5 11511
+ 11962 12025
= 12026 1
+ 11689 12023
+ 51 12028
+ 11693 12025
+ 51 12030
= 12031 428
= 12030 1
+ 11485 12023
+ 1 12034
+ 754 12025
+ 5 12036
= 12037 8
spec 11722 11494 11723
refl 12035
law 12040
subst 12038 12034 11698 12039 12041
spec 11729 12023 11730
subst 12033 12035 11965 12042 12043
refl 12029
law 12045
subst 12032 12028 11965 12044 12046
spec 12008 12023 12009
subst 12027 12029 11966 12047 12048
* 1 11959
+ 12012 12050
* 5 11962
+ 12015 12052
= 12053 1
+ 11959 12050
+ 11962 12052
= 12056 12006
= 12052 1
+ 52 11771
+ 8201 11773
= 12060 1
+ 1 11771
+ 5 11773
= 12063 8
refl 12062
law 12065
subst 12064 11771 11494 11780 12066
+ 1 11773
= 12060 12068
refl 12059
law 12070
subst 12069 52 1 8263 12071
subst 12061 12062 12023 12067 12072
spec 8270 11689 8271
subst 12058 12059 12023 12073 12074
refl 12055
law 12076
subst 12057 12050 12023 12075 12077
+ 1 12052
= 12053 12079
= 12015 1
+ 10310 11812
+ 10310 11814
= 12083 1
+ 51 11812
+ 51 11814
= 12086 428
refl 12085
law 12088
subst 12087 11812 11689 11841 12089
= 12083 11845
refl 12082
law 12092
subst 12091 10310 51 10325 12093
subst 12084 12085 11959 12090 12094
spec 10332 11689 10333
subst 12081 12082 11959 12095 12096
refl 12051
law 12098
subst 12080 12012 11959 12097 12099
subst 12054 12055 12024 12078 12100
spec 8372 11959 11868
subst 12022 12051 12024 12101 12102
subst 12022 12024 11966 12049 12103
refl 12019
law 12105
subst 12021 12013 11966 12104 12106
+ 1 12016
= 12017 12108
refl 12014
law 12110
subst 12109 12012 11959 12097 12111
subst 12018 12019 11967 12107 12112
* 11961 1
+ 55 8370
= 12114 12115
spec 8373 428 8374
spec 12116 11959 12117
subst 11964 12014 11967 12113 12118
subst 11964 11967 11501 12011 12119
* 193 1
s 12121
* 11958 12122
* 11961 11491
= 12124 12114
= 11491 1
+ 11689 51
+ 11693 51
= 12128 1
+ 51 11485
+ 1 12130
spec 9665 11485 9667
+ 11485 51
+ 1 12133
+ 754 51
+ 5 12135
= 12136 8
= 11556 11893
spec 15 11485 1778
spec 12138 51 12139
refl 12134
law 12141
subst 12137 12133 12130 12140 12142
spec 11729 51 11730
subst 12129 12134 12131 12143 12144
subst 12129 12131 11959 12132 12145
s 11689
= 1 12128
+ 11689 0
s 12149
+ 11693 0
s 12151
= 12152 193
add0 11689
law 12154
refl 12150
law 12156
subst 12153 12149 11689 12155 12157
addS 11689 0
law 12159
subst 12129 12150 12147 12158 12160
refl 12127
law 12162
subst 12148 12127 12147 12161 12163
= 11491 193
= 11490 1
* 428 1
* 8369 5
= 12168 1
+ 55 11485
+ 358 754
= 12171 11893
refl 12170
law 12173
subst 12172 55 1 8764 12174
spec 8372 1 11868
subst 12169 12170 11689 12175 12176
= 11490 64
refl 12121
law 12179
subst 12178 193 428 10773 12180
subst 12166 12167 11689 12177 12181
refl 12122
law 12183
subst 12165 12121 11689 12182 12184
subst 12126 12147 12127 12164 12185
subst 12126 12127 11959 12146 12186
refl 12123
law 12188
subst 12125 12122 11959 12187 12189
* 1 11491
= 11492 12191
s 193
= 5740 1
+ 428 51
+ 8369 51
= 12196 1
+ 51 10754
+ 51 10722
= 12199 428
refl 12198
law 12201
subst 12200 10754 428 10756 12202
spec 10205 51 10750
subst 12197 12198 11958 12203 12204
s 428
= 1 12196
+ 428 0
s 12208
+ 8369 0
s 12210
= 12211 193
add0 428
law 12213
refl 12209
law 12215
subst 12212 12208 428 12214 12216
addS 428 0
law 12218
subst 12197 12209 12206 12217 12219
refl 12195
law 12221
subst 12207 12195 12206 12220 12222
= 5740 193
refl 12193
law 12225
subst 12224 193 428 10773 12226
subst 12194 12206 12195 12223 12227
subst 12194 12195 11958 12205 12228
* 12193 12122
refl 12230
law 12231
subst 12192 12193 11958 12229 12232
subst 11493 12123 11960 12190 12233
subst 11493 11960 11501 12120 12234
subst 11493 11501 11504 11957 12235
subst 11488 193 5 11489 12236
mp 11481 11482 12237
intro 12238
mp 11478 1778 12239
intro 12240
gen 12241
mp 196 11472 12242
intro 12243
dne 12244
intro 12245
gen 12246
mp 762 11470 12247
intro 12248
spec 198 1 1778
spec 3191 1 3192
mp 699 12251 1778
subst 2333 1 0 1778 2463
mp 3189 12252 12253
intro 12254
mp 192 12250 12255
intro 12256
gen 12257
mp 753 12249 12258
intro 12259
= 8 261
imp 12261 89
all 12262
imp 12263 89
imp 12264 737
imp 699 12265
all 12266
imp 12267 741
imp 12268 89
imp 12269 89
imp 699 12270
imp 12271 89
imp 12272 89
all 12273
imp 12274 89
imp 749 12275
all 12276
imp 216 89
all 12278
imp 12279 89
imp 12280 737
imp 699 12281
all 12282
imp 12283 200
imp 12284 89
imp 12285 89
imp 699 12286
imp 12287 89
imp 12288 89
all 12289
imp 12290 89
ind 749
= 59 168
imp 12293 89
all 12294
imp 12295 89
imp 12280 12296
imp 699 12297
all 12298
imp 102 89
imp 12299 12300
imp 12301 89
imp 12302 89
imp 432 12303
imp 12304 89
spec 12289 193 1778
mp 432 1778 10691
= 428 0
imp 12308 89
all 12309
imp 12310 89
spec 181 0 1778
imp 108 699
imp 652 12313
all 12314
spec 125 51 1778
spec 12315 1 12316
spec 12314 0 12317
mp 699 12318 1778
mp 12280 12319 1778
mp 12311 12312 12320
intro 12321
dne 12322
intro 12323
intro 12324
gen 12325
mp 12299 1778 12326
mp 102 12327 7498
intro 12328
mp 12302 12307 12329
intro 12330
mp 12305 12306 12331
intro 12332
mp 12291 12292 12333
= 8 238
imp 12335 89
all 12336
imp 12337 89
imp 12338 737
imp 699 12339
all 12340
imp 950 89
imp 12341 12342
imp 12343 89
imp 12344 89
imp 699 12345
imp 12346 89
imp 12347 89
all 12348
imp 12349 89
* 5 168
= 428 12351
imp 12352 89
all 12353
imp 12354 89
* 17 261
= 59 12356
imp 12357 89
all 12358
imp 12359 89
imp 12264 12360
imp 699 12361
all 12362
= 113 12351
imp 12364 89
all 12365
imp 12366 89
imp 12367 89
imp 12363 12368
imp 12369 89
imp 12370 89
imp 12355 12371
imp 12372 89
spec 12348 11935 1778
= 428 168
imp 12375 89
all 12376
imp 12377 89
spec 706 1 1778
spec 705 6 12379
mp 699 12380 1778
spec 432 5 1778
mp 12378 12381 12382
mp 12355 1778 12383
= 1 168
imp 12385 89
= 70 112
imp 12387 89
all 12388
imp 12389 89
= 70 148
imp 12391 89
all 12392
imp 12393 89
imp 12390 12394
spec 719 1 1778
spec 718 5 12396
spec 12395 168 12397
imp 778 826
imp 699 12399
spec 12400 1 1778
mp 699 12401 1778
spec 721 17 10039
spec 209 168 10037
mp 12264 12404 1778
mp 12386 12405 1778
mp 278 12403 12406
mp 734 12402 12407
mp 737 12398 12408
mp 12360 1778 12409
intro 12410
= 64 12351
spec 12358 5 1778
= 1806 12356
subst 2333 1 168 1778 2463
* 1 261
= 266 12416
spec 66 168 1778
spec 12417 5 12418
subst 12414 168 1 12415 12419
mp 12412 12413 12420
intro 12421
mp 12360 1778 12422
intro 12423
mp 12386 12411 12424
intro 12425
dne 12426
intro 12427
intro 12428
gen 12429
mp 12363 1778 12430
= 8 12351
imp 12432 89
all 12433
imp 12434 89
spec 6619 1 6620
spec 7675 11935 12436
mp 121 12437 1778
spec 729 1 1778
spec 728 6 12439
mp 12378 12440 12382
mp 12435 12438 12441
mp 12367 12431 12442
intro 12443
mp 12370 12384 12444
intro 12445
mp 12373 12374 12446
intro 12447
intro 12448
mp 121 1778 1778
intro 12450
intro 12451
mp 742 1778 12452
intro 12453
dne 12454
mp 121 12449 12455
intro 12456
mp 740 1778 1778
intro 12458
intro 12459
mp 742 1778 12460
intro 12461
dne 12462
mp 740 12457 12463
intro 12464
mp 743 1778 1778
intro 12466
intro 12467
mp 745 1778 12468
intro 12469
dne 12470
mp 743 12465 12471
intro 12472
mp 745 1778 6794
intro 12474
dne 12475
mp 699 12473 12476
intro 12477
mp 746 12478 1778
mp 12350 1778 12479
intro 12480
gen 12481
mp 748 1778 12482
intro 12483
dne 12484
intro 12485
gen 12486
mp 12277 12334 12487
gen 12488
mp 751 12260 12489
intro 12490
+ 8204 1
= 12492 69
imp 12493 89
all 12494
imp 12495 89
= 25 8204
imp 12497 89
all 12498
imp 12499 89
= 113 9040
imp 12501 89
all 12502
imp 12503 89
+ 9040 1
= 12505 5
imp 12506 89
all 12507
imp 12508 89
imp 12509 121
imp 12504 12510
spec 7676 8201 7677
spec 12511 59 12512
= 5 8201
imp 2099 121
spec 110 5 1778
spec 12515 8201 12516
= 1 8204
refl 8201
law 12519
subst 12518 8201 5 8227 12520
mp 12514 12517 12521
mp 12500 12513 12522
= 12505 148
imp 12524 89
all 12525
imp 12526 89
imp 699 12527
imp 9851 12528
= 147 1804
imp 12530 89
all 12531
imp 12532 89
imp 108 12533
imp 7726 12534
all 12535
= 6347 112
imp 12537 89
all 12538
imp 12539 89
+ 2470 1
= 12541 148
imp 12542 89
all 12543
imp 12544 89
imp 108 12545
imp 12540 12546
all 12547
all 12548
spec 157 5 1778
spec 12549 5 12550
spec 12536 51 12551
spec 12529 1 12552
mp 6829 12553 6831
mp 699 12554 1778
mp 12496 12523 12555
intro 12556
gen 12557
gen 12558
mp 730 12491 12559
intro 12560
+ 10724 1
= 12562 10722
imp 12563 89
all 12564
imp 12565 89
= 8918 18
imp 12567 89
all 12568
imp 12569 89
imp 12570 7673
all 12571
spec 166 5 1778
spec 12572 1 12573
spec 164 51 12574
= 169 10722
imp 12576 89
all 12577
imp 12578 89
= 12562 168
imp 12580 89
all 12581
imp 12582 89
+ 9187 1
= 12584 261
imp 12585 89
all 12586
imp 12587 89
= 12584 5
imp 12589 89
all 12590
imp 12591 89
imp 5480 12592
imp 12588 12593
+ 8381 1
= 12595 17
imp 12596 89
all 12597
imp 12598 89
= 12595 5
imp 12600 89
all 12601
imp 12602 89
imp 108 12603
imp 12599 12604
all 12605
spec 125 10722 1778
spec 12606 6 12607
spec 12594 10754 12608
= 10722 6
imp 10726 12592
spec 110 10722 1778
spec 12611 6 12612
refl 6
law 12614
subst 12385 6 8369 10743 12615
subst 10726 8369 6 12616 10723
mp 12610 12613 12617
mp 12583 12609 12618
= 7 10722
imp 12620 89
all 12621
imp 12622 89
= 400 168
imp 12624 89
all 12625
imp 12626 89
imp 186 5480
imp 12627 12628
spec 6892 193 6893
spec 12629 10754 12630
mp 173 12631 1778
= 193 10754
imp 10753 186
spec 110 193 1778
spec 12634 10754 12635
subst 10757 10754 428 10756 10771
subst 10753 428 10754 12637 10773
mp 12633 12636 12638
mp 12623 12632 12639
mp 12579 12619 12640
mp 12566 12575 12641
intro 12642
gen 12643
gen 12644
mp 723 12561 12645
intro 12646
= 2539 763
imp 12648 89
all 12649
imp 12650 89
* 112 64
= 12652 69
spec 12649 64 1778
* 127 2711
= 12655 1
* 708 5
* 1804 17
= 12658 1806
refl 12657
law 12660
subst 12659 708 17 1778 12661
= 1 12658
spec 9539 1 9540
spec 2769 5 12664
subst 12663 12657 12652 12665 12661
subst 12656 12657 69 12662 12666
mp 12653 12654 12667
intro 12668
mp 12651 1778 12669
intro 12670
gen 12671
mp 711 1778 12672
intro 12673
dne 12674
intro 12675
gen 12676
gen 12677
gen 12678
mp 720 12647 12679
intro 12680
+ 10310 1
= 12682 69
imp 12683 89
all 12684
imp 12685 89
= 428 10310
imp 12687 89
all 12688
imp 12689 89
= 12682 5
imp 12691 89
all 12692
imp 12693 89
imp 12694 699
imp 12690 12695
spec 12315 10310 12316
spec 12696 59 12697
= 51 10310
= 51 1
imp 12700 699
spec 110 51 1778
spec 12701 10310 12702
= 1 10310
refl 10310
law 12705
subst 12704 10310 51 10325 12706
mp 12699 12703 12707
mp 12690 12698 12708
= 12682 148
imp 12710 89
all 12711
imp 12712 89
imp 699 12713
imp 884 12714
= 7737 1804
imp 12716 89
all 12717
imp 12718 89
imp 108 12719
imp 774 12720
all 12721
spec 7752 5 7753
spec 12722 51 12723
spec 12715 1 12724
mp 652 12725 1778
mp 699 12726 1778
mp 12686 12709 12727
intro 12728
intro 12729
gen 12730
gen 12731
mp 707 12681 12732
intro 12733
= 51 365
imp 12735 89
all 12736
imp 12737 89
imp 12738 89
imp 363 12739
imp 12740 89
= 51 300
imp 12742 89
all 12743
imp 12744 89
imp 12745 89
imp 298 12746
imp 12747 89
= 51 388
imp 12749 89
all 12750
imp 12751 89
imp 12752 89
imp 386 12753
imp 12754 89
imp 12748 12755
imp 376 12756
all 12757
all 12758
imp 12741 89
imp 12759 12760
imp 12761 89
imp 12762 89
imp 12741 12763
imp 12764 89
imp 12765 89
all 12766
imp 12767 89
spec 693 51 1778
s 10310
= 357 12770
imp 12771 89
all 12772
imp 12773 89
* 1 12770
+ 12775 51
= 51 12776
imp 12777 89
all 12778
imp 12779 89
imp 12780 89
imp 12774 12781
imp 12782 89
* 168 51
s 12784
= 7 12785
imp 12786 89
all 12787
imp 12788 89
* 1 12785
+ 12790 5
= 51 12791
imp 12792 89
all 12793
imp 12794 89
imp 12795 89
imp 12789 12796
imp 12797 89
* 380 51
s 12799
= 379 12800
imp 12801 89
all 12802
imp 12803 89
* 1 12800
+ 12805 377
= 51 12806
imp 12807 89
all 12808
imp 12809 89
imp 12810 89
imp 12804 12811
imp 12812 89
imp 12798 12813
imp 376 12814
all 12815
all 12816
imp 12783 89
imp 12817 12818
imp 12819 89
imp 12820 89
imp 12783 12821
imp 12822 89
spec 12766 51 1778
+ 356 0
= 12825 12770
spec 12772 0 1778
= 12825 1
+ 51 51
= 1 12770
= 12770 1
= 1 12829
= 12829 1
+ 51 0
s 12834
= 12835 193
add0 51
law 12837
refl 12835
law 12839
subst 12836 12834 51 12838 12840
addS 51 0
law 12842
subst 12833 12835 356 12841 12843
refl 12829
law 12845
subst 12832 12829 356 12844 12846
= 12770 193
refl 12770
law 12849
subst 12848 10310 51 10325 12850
subst 12831 356 12829 12847 12851
subst 12830 12770 12829 12852 12850
+ 12829 0
add0 12829
law 12855
= 12825 10759
refl 12825
law 12858
subst 12857 356 12829 12847 12859
subst 12828 12854 12829 12856 12860
subst 12828 12829 12770 12853 12861
mp 12826 12827 12862
intro 12863
mp 12774 1778 12864
* 0 12770
+ 12866 51
= 51 12867
spec 12778 0 1778
= 1 12867
= 12867 1
+ 0 51
spec 3 51 1778
= 12867 10754
= 12866 1
* 0 12829
spec 49 12829 1778
= 12866 48
refl 12866
law 12879
subst 12878 12770 12829 12852 12880
subst 12875 12876 0 12877 12881
refl 12867
law 12883
subst 12874 12866 0 12882 12884
subst 12871 12872 51 12873 12885
subst 12870 12867 51 12886 12884
mp 12868 12869 12887
intro 12888
mp 12780 12865 12889
intro 12890
mp 12783 1778 12891
mp 12817 1778 6905
mp 12783 12893 12891
intro 12894
mp 12820 12892 12895
intro 12896
mp 12823 12824 12897
intro 12898
mp 12768 12769 12899
intro 12900
mp 695 12734 12901
intro 12902
imp 204 89
spec 236 1 1778
spec 235 5 12905
mp 12904 12906 1778
mp 186 1778 12907
intro 12908
dne 12909
intro 12910
gen 12911
gen 12912
mp 683 12903 12913
intro 12914
intro 1778
mp 679 12915 12916
intro 12917
= 239 4948
imp 12919 89
all 12920
imp 12921 89
+ 4953 127
= 17 12923
imp 12924 89
all 12925
imp 12926 89
imp 12927 89
imp 12922 12928
imp 12929 89
imp 12930 89
imp 4945 12931
imp 12932 89
imp 12933 89
imp 372 12934
imp 12935 89
imp 12936 89
all 12937
imp 12938 89
imp 12939 89
all 12940
imp 12941 89
imp 4973 104
imp 12942 12943
all 12944
all 12945
imp 567 12946
all 12947
= 239 359
imp 12949 89
all 12950
imp 12951 89
+ 364 127
= 17 12953
imp 12954 89
all 12955
imp 12956 89
imp 12957 89
imp 12952 12958
imp 12959 89
imp 12960 89
imp 399 12961
imp 12962 89
imp 12963 89
imp 372 12964
imp 12965 89
imp 12966 89
all 12967
imp 12968 89
imp 12969 89
all 12970
imp 12971 89
imp 424 104
imp 12972 12973
all 12974
all 12975
ind 567
spec 426 5 1778
mp 12972 12978 1778
subst 2099 51 1 4933 12979
intro 12980
intro 12981
gen 12982
gen 12983
mp 12976 12977 12984
= 17 266
imp 12986 89
imp 1244 12987
imp 12988 89
imp 12989 89
all 12990
= 400 621
imp 12992 89
all 12993
imp 12994 89
+ 626 112
= 17 12996
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 12995 13001
imp 13002 89
imp 13003 89
imp 618 13004
imp 13005 89
imp 13006 89
imp 372 13007
imp 13008 89
imp 13009 89
all 13010
imp 13011 89
imp 13012 89
all 13013
imp 13014 89
= 5 249
imp 13016 89
imp 3254 13017
imp 13018 89
imp 13019 89
all 13020
imp 13021 89
imp 13015 13022
spec 538 17 1778
spec 13023 5 13024
mp 12942 13025 1778
= 17 249
imp 13027 89
imp 3254 13028
imp 13029 89
imp 13030 89
all 13031
imp 5195 89
imp 5242 13033
imp 13034 89
imp 13035 89
imp 372 13036
imp 13037 89
imp 13038 89
all 13039
imp 13040 89
imp 13041 89
all 13042
imp 13043 89
= 5 10894
imp 13045 89
imp 3172 13046
imp 13047 89
imp 13048 89
all 13049
imp 13050 89
imp 13044 13051
spec 538 112 1778
spec 13052 5 13053
mp 646 13054 1778
= 11347 1
mp 13027 1778 1778
intro 13057
intro 13058
mp 13029 1778 13059
intro 13060
dne 13061
subst 8023 17 249 13062 8030
= 11347 10894
= 581 1321
imp 13065 89
all 13066
imp 13067 89
+ 1326 240
= 17 13069
imp 13070 89
all 13071
imp 13072 89
imp 13073 89
imp 13068 13074
imp 13075 89
imp 13076 89
imp 1319 13077
imp 13078 89
imp 13079 89
imp 372 13080
imp 13081 89
imp 13082 89
all 13083
imp 13084 89
imp 13085 89
all 13086
imp 13087 89
imp 3172 2099
imp 13088 13089
imp 3780 104
imp 1468 13091
all 13092
spec 13093 5 1778
spec 13090 1 13094
= 112 246
imp 13096 89
imp 3385 13097
mp 3385 1778 1778
intro 13099
intro 13100
mp 13098 1778 13101
intro 13102
dne 13103
mp 3385 13095 13104
mp 3254 1778 1778
intro 13106
intro 13107
mp 13029 1778 13108
intro 13109
dne 13110
mp 3254 13105 13111
refl 246
law 13113
subst 13064 5 1 13112 13114
subst 13056 249 17 13063 13115
mp 13096 1778 1778
intro 13117
intro 13118
mp 13098 1778 13119
intro 13120
dne 13121
subst 2961 246 17 13116 13122
mp 3176 1778 13123
intro 13124
gen 13125
mp 13032 13055 13126
intro 13127
dne 13128
mp 37 1778 13129
intro 13130
gen 13131
mp 12991 13026 13132
intro 13133
dne 13134
intro 13135
intro 13136
gen 13137
gen 13138
intro 13139
gen 13140
mp 12948 12985 13141
mp 568 12918 13142
intro 13143
imp 12991 89
= 112 249
imp 13146 89
imp 3254 13147
imp 13148 89
imp 13149 89
all 13150
imp 13151 89
s 11347
= 7 13153
imp 13154 89
all 13155
imp 13156 89
* 1 13153
+ 13158 5
= 112 13159
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 13157 13164
imp 13165 89
imp 13166 89
all 13167
imp 5321 89
all 13169
imp 13170 89
all 13171
spec 455 5 1778
spec 13172 1 13173
spec 453 112 13174
= 127 10894
imp 13176 89
imp 3172 13177
imp 13178 89
imp 13179 89
all 13180
imp 13181 89
spec 13180 1 1778
= 127 365
imp 13184 89
all 13185
imp 13186 89
imp 13187 89
imp 363 13188
imp 13189 89
= 457 300
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 298 13195
imp 13196 89
= 457 388
imp 13198 89
all 13199
imp 13200 89
imp 13201 89
imp 386 13202
imp 13203 89
imp 13197 13204
imp 1214 13205
all 13206
all 13207
= 169 1219
imp 13209 89
all 13210
imp 13211 89
+ 1224 17
= 127 13213
imp 13214 89
all 13215
imp 13216 89
imp 13217 89
imp 13212 13218
imp 13219 89
imp 13220 89
imp 13208 13221
imp 13222 89
imp 13223 89
imp 13190 13224
imp 13225 89
imp 13226 89
all 13227
imp 13228 89
spec 3252 17 1778
= 357 5390
imp 13231 89
all 13232
imp 13233 89
+ 5395 51
= 112 13235
imp 13236 89
all 13237
imp 13238 89
imp 13239 89
imp 13234 13240
imp 13241 89
* 380 127
s 13243
= 379 13244
imp 13245 89
all 13246
imp 13247 89
* 1 13244
+ 13249 377
= 240 13250
imp 13251 89
all 13252
imp 13253 89
imp 13254 89
imp 13248 13255
imp 13256 89
imp 1059 13257
imp 498 13258
all 13259
all 13260
imp 13261 13167
imp 13262 89
imp 13263 89
imp 13242 13264
imp 13265 89
spec 13227 5 1778
mp 13242 1778 1778
= 400 611
imp 13269 89
all 13270
imp 13271 89
* 5434 240
s 13273
= 5509 13274
imp 13275 89
all 13276
imp 13277 89
* 1 13274
+ 13279 4763
= 457 13280
imp 13281 89
all 13282
imp 13283 89
imp 13284 89
imp 13278 13285
imp 13286 89
imp 6147 13287
imp 13272 13288
* 380 457
s 13290
= 379 13291
imp 13292 89
all 13293
imp 13294 89
* 1 13291
+ 13296 377
= 494 13297
imp 13298 89
all 13299
imp 13300 89
imp 13301 89
imp 13295 13302
imp 13303 89
imp 917 13304
imp 5199 13305
all 13306
spec 13307 5 1778
spec 13289 1 13308
= 6369 582
imp 13310 89
all 13311
imp 13312 89
imp 6388 5480
imp 6673 13314
spec 6892 457 6893
spec 13315 458 13316
mp 498 13317 1778
spec 102 457 1778
mp 13313 13318 13319
mp 4942 13309 13320
mp 1059 13321 1778
intro 13322
intro 13323
gen 13324
gen 13325
mp 13261 1778 13326
mp 13166 13327 1778
intro 13328
mp 13263 13268 13329
intro 13330
mp 13266 13267 13331
intro 13332
mp 13229 13230 13333
intro 13334
mp 3254 1778 13335
+ 503 1
* 4946 17
s 13338
= 13337 13339
imp 13340 89
all 13341
imp 13342 89
* 1 13339
+ 13344 502
= 112 13345
imp 13346 89
all 13347
imp 13348 89
imp 13349 89
imp 13343 13350
imp 13351 89
= 239 13339
imp 13353 89
all 13354
imp 13355 89
+ 13344 127
= 112 13357
imp 13358 89
all 13359
imp 13360 89
imp 13361 89
imp 13356 13362
imp 13363 89
* 619 112
s 13365
= 581 13366
imp 13367 89
all 13368
imp 13369 89
* 1 13366
+ 13371 240
= 127 13372
imp 13373 89
all 13374
imp 13375 89
imp 13376 89
imp 13370 13377
imp 13378 89
= 7 13366
imp 13380 89
all 13381
imp 13382 89
+ 13371 5
= 127 13384
imp 13385 89
all 13386
imp 13387 89
imp 13388 89
imp 13383 13389
imp 13390 89
imp 13391 2961
imp 13379 13392
* 5180 127
s 13394
= 169 13395
imp 13396 89
all 13397
imp 13398 89
* 1 13395
+ 13400 17
= 240 13401
imp 13402 89
all 13403
imp 13404 89
imp 13405 89
imp 13399 13406
imp 13407 89
= 7 13395
imp 13409 89
all 13410
imp 13411 89
+ 13400 5
= 240 13413
imp 13414 89
all 13415
imp 13416 89
imp 13417 89
imp 13412 13418
imp 13419 89
imp 13420 104
imp 13408 13421
all 13422
imp 6147 104
imp 6135 13424
all 13425
all 13426
= 494 329
imp 13428 89
all 13429
imp 13430 89
imp 13431 89
imp 327 13432
imp 13433 89
= 494 341
imp 13435 89
all 13436
imp 13437 89
imp 13438 89
imp 340 13439
imp 13440 89
imp 13441 104
imp 13434 13442
all 13443
all 13444
all 13445
spec 354 17 1778
spec 13446 5 13447
spec 13427 238 13448
spec 13423 112 13449
spec 13393 249 13450
mp 13364 13451 1778
= 581 241
imp 13453 89
all 13454
imp 13455 89
= 1573 458
imp 13457 89
all 13458
imp 13459 89
* 458 112
s 13461
= 7 13462
imp 13463 89
all 13464
imp 13465 89
* 1 13462
+ 13467 5
= 127 13468
imp 13469 89
all 13470
imp 13471 89
imp 13472 89
imp 13466 13473
imp 13474 89
+ 1219 1
= 13476 13366
imp 13477 89
all 13478
imp 13479 89
+ 13371 1218
= 127 13481
imp 13482 89
all 13483
imp 13484 89
imp 13485 89
imp 13480 13486
imp 13487 89
imp 13475 13488
imp 13460 13489
imp 4942 13258
all 13491
spec 13492 127 1778
spec 13490 1 13493
spec 92 238 1778
mp 13456 13494 13495
mp 13166 13496 1778
mp 13352 13452 13497
mp 13146 13336 13498
intro 13499
mp 13149 13183 13500
intro 13501
mp 13182 1778 13502
intro 13503
gen 13504
mp 13168 13175 13505
intro 13506
dne 13507
intro 13508
mp 481 1778 1778
intro 13510
intro 13511
mp 483 1778 13512
intro 13513
dne 13514
mp 481 13509 13515
intro 13516
mp 465 1778 1778
intro 13518
intro 13519
mp 483 1778 13520
intro 13521
dne 13522
mp 465 13517 13523
intro 13524
mp 484 1778 1778
intro 13526
intro 13527
mp 486 1778 13528
intro 13529
dne 13530
mp 484 13525 13531
intro 13532
mp 486 1778 6038
intro 13534
dne 13535
mp 372 13533 13536
intro 13537
mp 487 13538 1778
mp 13152 1778 13539
intro 13540
gen 13541
mp 489 1778 13542
intro 13543
dne 13544
mp 13145 1778 13545
intro 13546
gen 13547
mp 492 1778 13548
intro 13549
dne 13550
intro 13551
gen 13552
gen 13553
mp 539 13144 13554
intro 13555
imp 316 89
all 13557
+ 861 5
= 13559 17
imp 13560 89
all 13561
imp 13562 89
imp 13563 89
imp 340 13564
imp 13565 89
imp 13566 89
all 13567
imp 13568 89
* 193 5
spec 444 13570 1778
spec 13569 17 13571
imp 348 89
all 13573
imp 13574 89
spec 13573 1 1778
= 13559 240
imp 13577 89
all 13578
imp 13579 89
imp 13580 89
imp 340 13581
imp 13582 89
imp 13583 348
* 791 1
+ 13585 5
= 13586 457
imp 13587 89
all 13588
imp 13589 89
imp 13590 89
imp 5158 13591
imp 13592 89
imp 13593 5167
all 13594
= 309 494
imp 13596 89
all 13597
imp 13598 89
imp 13599 89
imp 298 13600
imp 13601 89
= 494 300
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 298 13607
imp 13608 89
imp 13602 13609
all 13610
all 13611
spec 449 112 1778
spec 13612 17 13613
spec 13595 5 13614
spec 13584 1 13615
mp 316 13616 1778
mp 307 13576 13617
intro 13618
mp 13575 1778 13619
intro 13620
gen 13621
mp 13558 13572 13622
intro 13623
dne 13624
gen 13625
gen 13626
gen 13627
mp 456 13556 13628
intro 13629
mp 298 1778 1778
intro 13631
intro 13632
mp 315 1778 13633
intro 13634
dne 13635
mp 298 1778 13636
mp 313 1778 1778
intro 13638
intro 13639
mp 315 1778 13640
intro 13641
dne 13642
spec 331 1 1778
+ 7610 17
= 13645 42
= 861 328
spec 66 294 1778
spec 13647 1 13648
refl 309
law 13650
subst 13646 308 299 13649 13651
= 1 13645
subst 13653 309 127 1778 13651
subst 1897 309 300 13652 13654
mp 301 13644 13655
intro 13656
mp 333 1778 13657
intro 13658
gen 13659
mp 312 13643 13660
intro 13661
dne 13662
mp 304 13637 13663
intro 13664
intro 13665
gen 13666
gen 13667
gen 13668
gen 13669
mp 450 13630 13670
intro 13671
= 279 168
imp 13673 89
all 13674
imp 13675 89
imp 13676 89
imp 278 13677
imp 13678 89
imp 13679 89
all 13680
imp 13681 89
imp 443 13682
all 13683
= 7 168
imp 13685 89
all 13686
imp 13687 89
+ 529 5
= 13689 0
imp 13690 89
all 13691
imp 13692 89
imp 13693 89
imp 13688 13694
imp 13695 89
imp 13696 89
all 13697
imp 13698 89
ind 443
+ 58 0
= 13701 0
imp 13702 89
all 13703
imp 13704 89
imp 13705 89
imp 432 13706
imp 13707 89
spec 13697 0 1778
* 193 0
+ 13710 0
= 13711 0
spec 13703 0 1778
* 6 0
+ 13714 0
= 13715 1
mul0 193
law 13717
add0 13710
law 13719
subst 13716 13710 0 13718 13720
mp 13712 13713 13721
intro 13722
mp 13705 12307 13723
intro 13724
mp 13708 13709 13725
intro 13726
mp 13699 13700 13727
+ 249 5
= 13729 261
imp 13730 89
all 13731
imp 13732 89
imp 13733 89
imp 9829 13734
imp 13735 89
imp 13736 89
all 13737
imp 13738 89
mp 437 1778 1778
intro 13740
intro 13741
mp 439 1778 13742
intro 13743
dne 13744
+ 10894 5
= 13746 238
imp 13747 89
all 13748
imp 13749 89
imp 13750 89
imp 9920 13751
imp 13752 89
imp 13753 89
all 13754
imp 13755 89
= 6 261
imp 13757 89
= 5429 238
imp 13759 89
all 13760
imp 13761 89
+ 249 168
= 13763 261
imp 13764 89
all 13765
imp 13766 89
imp 13767 89
imp 13762 13768
imp 13769 89
spec 13754 6 1778
imp 10721 89
= 5435 5
imp 13773 89
all 13774
imp 13775 89
imp 13772 13776
imp 5480 13777
spec 210 6 1778
spec 13778 261 13779
mp 6837 13780 1778
mp 13758 13781 1778
mp 13762 1778 13782
+ 266 6
= 13784 168
spec 13765 1 1778
+ 246 168
= 13787 1
s 279
+ 246 17
s 13790
= 13791 193
refl 13789
law 13793
subst 13792 279 17 1778 13794
addS 266 5
law 13796
subst 13788 13789 168 13795 13797
mp 13785 13786 13798
intro 13799
mp 13767 13783 13800
intro 13801
mp 13770 13771 13802
intro 13803
mp 13756 1778 13804
intro 13805
+ 249 0
= 13807 261
imp 13808 89
all 13809
imp 13810 89
imp 13811 89
imp 4993 13812
imp 13813 89
spec 13754 0 1778
spec 432 112 1778
mp 4993 1778 13816
* 261 193
+ 13818 0
= 13819 168
spec 13809 193 1778
* 238 6
+ 13822 0
= 13823 1
+ 266 261
+ 246 238
= 13826 1
+ 64 1
+ 64 168
= 13828 13829
= 1 238
subst 12385 6 261 1778 12615
refl 261
law 13833
subst 13831 261 6 13832 13834
+ 58 6
refl 13836
law 13837
subst 13830 6 261 13835 13838
subst 13827 13784 168 13798 13839
mulS 261 1
law 13841
add0 13818
law 13843
subst 13824 13818 13825 13842 13844
subst 13824 13825 168 13840 13845
mp 13820 13821 13846
intro 13847
mp 13811 13817 13848
intro 13849
mp 13814 13815 13850
intro 13851
mp 13756 1778 13852
intro 13853
mp 13758 13806 13854
intro 13855
dne 13856
mp 13756 1778 13857
intro 13858
gen 13859
mp 436 13745 13860
intro 13861
dne 13862
intro 13863
mp 278 1778 1778
intro 13865
intro 13866
mp 439 1778 13867
intro 13868
dne 13869
mp 278 13864 13870
mp 13739 1778 13871
intro 13872
gen 13873
mp 442 1778 13874
intro 13875
dne 13876
intro 13877
gen 13878
mp 13684 13728 13879
gen 13880
mp 445 13672 13881
intro 13882
imp 97 432
spec 175 0 1778
spec 13884 1 13885
mp 97 13886 9811
gen 13887
mp 433 13883 13888
intro 13889
= 5 51
= 17 51
= 239 5390
imp 13893 89
all 13894
imp 13895 89
+ 5395 127
= 112 13897
imp 13898 89
all 13899
imp 13900 89
imp 13901 89
imp 13896 13902
imp 13903 89
= 112 1
imp 5403 13905
imp 13904 13906
= 169 5352
imp 13908 89
all 13909
imp 13910 89
+ 5357 17
= 127 13912
imp 13913 89
all 13914
imp 13915 89
imp 13916 89
imp 13911 13917
imp 13918 89
= 7 5352
imp 13920 89
all 13921
imp 13922 89
+ 5357 5
= 127 13924
imp 13925 89
all 13926
imp 13927 89
imp 13928 89
imp 13923 13929
imp 13930 89
imp 13931 104
imp 13919 13932
all 13933
= 457 329
imp 13935 89
all 13936
imp 13937 89
imp 13938 89
imp 327 13939
imp 13940 89
= 457 341
imp 13942 89
all 13943
imp 13944 89
imp 13945 89
imp 340 13946
imp 13947 89
imp 13948 104
imp 13941 13949
all 13950
all 13951
all 13952
spec 354 5 1778
spec 13953 1 13954
spec 352 0 13955
spec 13934 17 13956
spec 13907 51 13957
mp 412 13958 1778
mp 372 13959 1778
intro 13960
mp 412 1778 1778
intro 13962
intro 13963
mp 414 1778 13964
intro 13965
dne 13966
mp 412 13961 13967
intro 13968
mp 399 1778 1778
intro 13970
intro 13971
mp 414 1778 13972
intro 13973
dne 13974
mp 399 13969 13975
intro 13976
mp 415 1778 1778
intro 13978
intro 13979
mp 417 1778 13980
intro 13981
dne 13982
mp 415 13977 13983
intro 13984
mp 417 1778 6038
intro 13986
dne 13987
mp 372 13985 13988
intro 13989
mp 418 13990 1778
mp 13892 1778 13991
intro 13992
gen 13993
mp 420 1778 13994
intro 13995
dne 13996
mp 13891 1778 13997
intro 13998
gen 13999
mp 423 1778 14000
intro 14001
dne 14002
intro 14003
gen 14004
mp 427 13890 14005
intro 14006
+ 861 17
= 14008 240
imp 14009 89
all 14010
imp 14011 89
imp 14012 89
imp 327 14013
imp 14014 89
+ 7778 112
= 14016 457
imp 14017 89
all 14018
imp 14019 89
imp 14020 89
imp 7591 14021
imp 14022 89
= 7 6949
imp 14024 89
all 14025
imp 14026 89
+ 7778 5
= 14028 457
imp 14029 89
all 14030
imp 14031 89
imp 14032 89
imp 14027 14033
imp 14034 89
imp 14035 2099
imp 14023 14036
+ 7790 17
= 14038 494
imp 14039 89
all 14040
imp 14041 89
imp 14042 89
imp 6983 14043
imp 14044 89
= 7 6979
imp 14046 89
all 14047
imp 14048 89
+ 7790 5
= 14050 494
imp 14051 89
all 14052
imp 14053 89
imp 14054 89
imp 14049 14055
imp 14056 89
imp 14057 104
imp 14045 14058
all 14059
= 267 610
imp 14061 89
all 14062
imp 14063 89
imp 14064 89
imp 265 14065
imp 14066 89
= 279 610
imp 14068 89
all 14069
imp 14070 89
imp 14071 89
imp 278 14072
imp 14073 89
imp 14074 104
imp 14067 14075
all 14076
all 14077
spec 291 127 1778
spec 14078 293 14079
spec 14060 5 14080
spec 14037 1 14081
+ 6954 5
= 457 14083
imp 14084 89
all 14085
imp 14086 89
imp 14087 89
imp 14027 14088
imp 14089 89
imp 14090 14035
+ 7812 5
= 14092 494
imp 14093 89
all 14094
imp 14095 89
imp 14096 89
imp 908 14097
imp 14098 89
imp 917 14099
all 14100
= 610 300
imp 14102 89
all 14103
imp 14104 89
imp 14105 89
imp 298 14106
imp 14107 89
= 309 610
imp 14109 89
all 14110
imp 14111 89
imp 14112 89
imp 298 14113
imp 14114 89
imp 14108 14115
all 14116
all 14117
spec 320 127 1778
spec 14118 112 14119
spec 14101 17 14120
spec 14091 5 14121
mp 336 14122 1778
mp 14015 14082 14123
spec 14091 1 14121
mp 348 14125 1778
mp 13583 14124 14126
intro 14127
intro 14128
gen 14129
gen 14130
gen 14131
gen 14132
gen 14133
mp 355 14007 14134
intro 14135
mp 306 1778 13633
intro 14137
dne 14138
mp 298 1778 14139
spec 14010 1 1778
= 13645 1
subst 14142 300 127 7528 13652
mp 310 14141 14143
intro 14144
mp 14012 1778 14145
intro 14146
gen 14147
mp 303 7521 14148
intro 14149
dne 14150
mp 313 14140 14151
intro 14152
intro 14153
gen 14154
gen 14155
gen 14156
gen 14157
mp 321 14136 14158
intro 14159
imp 251 89
all 14161
= 247 13790
= 4792 6626
imp 14164 3177
spec 4801 17 4802
spec 14165 246 14166
+ 11347 127
= 14168 1
+ 10894 112
+ 11347 112
= 14170 14171
imp 734 2099
imp 121 14173
spec 214 5 1778
spec 14174 1 14175
= 400 241
imp 14177 89
all 14178
imp 14179 89
= 239 458
imp 14181 89
all 14182
imp 14183 89
+ 502 112
= 14185 457
+ 10894 127
= 14187 457
imp 14188 204
imp 14186 14189
imp 14184 14190
= 581 582
imp 14192 89
all 14193
imp 14194 89
+ 1218 127
= 14196 494
* 458 1
+ 14198 240
= 14199 494
imp 14200 204
imp 14197 14201
imp 14195 14202
all 14203
= 1573 611
imp 14205 89
all 14206
imp 14207 89
+ 583 240
= 14209 610
* 582 1
+ 14211 17
= 14212 610
imp 14213 204
imp 14210 14214
imp 14208 14215
all 14216
all 14217
= 239 1285
imp 14219 89
all 14220
imp 14221 89
+ 1320 112
= 14223 573
* 611 1
+ 14225 17
= 14226 573
imp 14227 204
imp 14224 14228
imp 14222 14229
all 14230
all 14231
all 14232
= 247 1135
= 250 1135
imp 14235 204
imp 14234 14236
imp 245 14237
all 14238
all 14239
all 14240
all 14241
spec 259 240 1778
spec 14242 127 14243
spec 14233 17 14244
spec 14218 112 14245
spec 14204 1 14246
spec 14191 5 14247
mp 14180 14248 1778
mp 251 14249 1778
mp 248 14250 1778
mp 108 14176 14251
= 581 458
imp 14253 89
all 14254
imp 14255 89
= 14168 457
= 14170 457
imp 14258 734
imp 14257 14259
imp 14256 14260
= 1573 582
imp 14262 89
all 14263
imp 14264 89
+ 1218 240
= 14266 494
+ 14198 127
= 14268 494
imp 14269 204
imp 14267 14270
imp 14265 14271
all 14272
= 1122 611
imp 14274 89
all 14275
imp 14276 89
+ 583 457
= 14278 610
imp 14279 14214
imp 14277 14280
all 14281
all 14282
spec 14233 112 14244
spec 14283 17 14284
spec 14273 5 14285
spec 14261 1 14286
mp 245 14287 1778
mp 248 14288 1778
mp 251 14289 1778
mp 204 14252 14290
subst 1938 5 1 14291 2329
subst 2333 1 5 14292 2463
refl 13790
law 14294
subst 14172 5 1 14293 14295
= 1 14185
refl 250
law 14298
subst 14297 250 240 1778 14299
subst 4639 250 13790 14296 14300
subst 14169 240 13790 14301 1778
mp 14163 14167 14302
mp 3176 1778 14303
intro 14304
gen 14305
mp 14162 1778 14306
intro 14307
dne 14308
mp 37 1778 14309
intro 14310
gen 14311
mp 270 1778 14312
intro 14313
dne 14314
intro 14315
mp 283 1778 1778
intro 14317
intro 14318
mp 285 1778 14319
intro 14320
dne 14321
mp 283 14316 14322
intro 14323
mp 285 1778 13867
intro 14325
dne 14326
mp 278 14324 14327
intro 14328
mp 286 14329 1778
intro 14330
mp 271 1778 1778
intro 14332
intro 14333
mp 273 1778 14334
intro 14335
dne 14336
mp 271 14331 14337
intro 14338
mp 265 1778 1778
intro 14340
intro 14341
mp 273 1778 14342
intro 14343
dne 14344
mp 265 14339 14345
intro 14346
mp 274 14347 1778
intro 14348
intro 14349
gen 14350
gen 14351
gen 14352
gen 14353
mp 292 14160 14354
intro 14355
s 14168
+ 14357 1
= 14358 14168
imp 14359 89
all 14360
imp 14361 89
spec 181 247 1778
+ 14185 1
= 14364 14168
imp 14365 89
all 14366
imp 14367 89
= 14358 14185
imp 14369 89
all 14370
imp 14371 89
+ 13461 240
s 14373
+ 14374 1
* 458 17
+ 14376 127
= 14375 14377
imp 14378 89
all 14379
imp 14380 89
+ 14377 1
= 14382 5
imp 14383 89
all 14384
imp 14385 89
= 14375 5
imp 14387 89
all 14388
imp 14389 89
imp 14386 14390
imp 14381 14391
* 582 127
+ 14393 457
s 14394
+ 14395 1
= 14396 17
imp 14397 89
all 14398
imp 14399 89
= 14396 5
imp 14401 89
all 14402
imp 14403 89
imp 108 14404
imp 14400 14405
all 14406
s 247
spec 125 14408 1778
spec 14407 250 14409
spec 14392 247 14410
+ 11347 241
+ 14412 1
= 14413 14185
imp 14414 89
all 14415
imp 14416 89
= 14358 14412
imp 14418 89
all 14419
imp 14420 89
+ 13461 458
= 14375 14422
imp 14423 89
all 14424
imp 14425 89
+ 14422 1
= 14427 5
imp 14428 89
all 14429
imp 14430 89
imp 14431 14390
imp 14426 14432
spec 14407 13826 14409
spec 14433 250 14434
+ 11347 238
+ 14436 1
= 14437 14412
imp 14438 89
all 14439
imp 14440 89
= 14358 14436
imp 14442 89
all 14443
imp 14444 89
+ 13461 241
= 14375 14446
imp 14447 89
all 14448
imp 14449 89
+ 14446 1
= 14451 5
imp 14452 89
all 14453
imp 14454 89
imp 14455 14390
imp 14450 14456
+ 246 261
spec 14407 14458 14409
spec 14457 13826 14459
= 14408 14458
= 14357 1
imp 14462 14390
spec 110 14408 1778
spec 14463 14458 14464
= 1 14436
addS 246 112
law 14467
refl 14458
law 14469
subst 14466 14458 14408 14468 14470
mp 14461 14465 14471
mp 14445 14460 14472
+ 11347 1
= 14474 11347
imp 14475 89
all 14476
imp 14477 89
+ 13461 1
= 14479 13461
imp 14480 89
all 14481
imp 14482 89
+ 13461 5
= 14451 14484
imp 14485 89
all 14486
imp 14487 89
imp 3139 14488
imp 14483 14489
+ 14393 1
= 14491 14393
imp 14492 89
all 14493
imp 14494 89
+ 14393 17
+ 14496 1
+ 14393 5
= 14497 14498
imp 14499 89
all 14500
imp 14501 89
imp 108 14502
imp 14495 14503
all 14504
+ 5900 1
= 14506 112
imp 14507 89
all 14508
imp 14509 89
+ 5900 17
+ 14511 1
= 14512 135
imp 14513 89
all 14514
imp 14515 89
imp 108 14516
imp 14510 14517
all 14518
all 14519
spec 144 246 1778
spec 14520 246 14521
spec 14505 261 14522
spec 14490 238 14523
spec 92 246 1778
mp 14478 14524 14525
mp 245 14526 1778
mp 14441 14473 14527
mp 14421 14435 14528
+ 502 1
= 14530 14185
imp 14531 89
all 14532
imp 14533 89
= 14413 502
imp 14535 89
all 14536
imp 14537 89
= 14427 14376
imp 14539 89
all 14540
imp 14541 89
+ 14376 1
= 14543 5
imp 14544 89
all 14545
imp 14546 89
imp 14547 14431
imp 14542 14548
+ 14393 582
+ 14550 1
= 14551 17
imp 14552 89
all 14553
imp 14554 89
= 14551 5
imp 14556 89
all 14557
imp 14558 89
imp 108 14559
imp 14555 14560
all 14561
spec 125 13826 1778
spec 14562 249 14563
spec 14549 250 14564
* 241 168
+ 14566 1
= 14567 502
imp 14568 89
all 14569
imp 14570 89
= 14413 14566
imp 14572 89
all 14573
imp 14574 89
* 458 261
= 14427 14576
imp 14577 89
all 14578
imp 14579 89
+ 14576 1
= 14581 5
imp 14582 89
all 14583
imp 14584 89
imp 14585 14431
imp 14580 14586
spec 14562 13822 14563
spec 14587 249 14588
= 13826 13822
= 14412 1
imp 14591 14431
spec 110 13826 1778
spec 14592 13822 14593
= 1 14566
mulS 238 5
law 14596
refl 13822
law 14598
subst 14595 13822 13826 14597 14599
mp 14590 14594 14600
mp 14575 14589 14601
= 14581 1218
imp 14603 89
all 14604
imp 14605 89
imp 5480 14606
imp 13460 14607
= 1122 582
imp 14609 89
all 14610
imp 14611 89
* 582 17
+ 14613 1
= 14614 583
imp 14615 89
all 14616
imp 14617 89
imp 108 14618
imp 14612 14619
all 14620
= 1843 112
imp 14622 89
all 14623
imp 14624 89
* 611 17
+ 14626 1
= 14627 148
imp 14628 89
all 14629
imp 14630 89
imp 108 14631
imp 14625 14632
all 14633
all 14634
spec 157 238 1778
spec 14635 238 14636
spec 14621 6 14637
spec 14608 1 14638
mp 13456 14639 13495
mp 186 14640 1778
mp 14571 14602 14641
mp 14538 14565 14642
= 250 250
spec 14532 17 1778
mp 14644 14645 14299
intro 14646
mp 14534 14643 14647
mp 14417 14529 14648
mp 14372 14411 14649
= 250 247
= 14185 1
imp 14652 14386
spec 110 250 1778
spec 14653 247 14654
= 1 14168
refl 247
law 14657
subst 14656 247 240 1778 14658
subst 14652 240 247 14659 1778
mp 14651 14655 14660
mp 14368 14650 14661
mp 14362 14363 14662
intro 14663
mp 186 14664 12907
intro 14665
dne 14666
intro 14667
intro 14668
intro 14669
gen 14670
gen 14671
gen 14672
gen 14673
gen 14674
gen 14675
mp 260 14356 14676
intro 14677
imp 2333 89
spec 209 5 10037
imp 741 734
spec 206 5 1778
spec 14681 1 14682
mp 200 14683 1778
mp 204 14680 14684
spec 12515 1 12516
subst 2333 1 5 1778 2463
mp 104 14686 14687
mp 108 1778 14688
intro 14689
mp 14679 14685 14690
intro 14691
gen 14692
gen 14693
mp 237 14678 14694
intro 14695
imp 117 89
= 221 220
* 112 193
= 220 14699
= 17 112
imp 14700 14701
imp 1407 14702
= 14699 221
= 112 5
imp 14704 14705
imp 7673 14706
all 14707
spec 226 5 1778
spec 14708 17 14709
spec 14703 1 14710
imp 12342 778
spec 206 17 1778
spec 14712 5 14713
mp 14697 14714 1778
mp 789 14711 14715
* 112 6
= 1 14717
refl 220
law 14719
subst 14718 220 221 1778 14720
mp 14698 14716 14721
subst 1938 5 17 14722 2329
mp 37 1778 14723
intro 14724
= 14699 220
imp 14726 3176
imp 132 14727
* 127 193
= 14729 221
= 127 5
imp 14730 14731
imp 6616 14732
all 14733
spec 226 17 1778
spec 14734 5 14735
spec 14728 1 14736
mp 117 14737 1778
mp 222 14738 1778
mp 37 1778 14739
intro 14740
mp 14697 14725 14741
intro 14742
dne 14743
intro 14744
gen 14745
gen 14746
gen 14747
mp 230 14696 14748
intro 14749
= 11935 0
= 127 128
= 1 8387
refl 9191
law 14754
subst 14753 9191 112 9195 14755
subst 14752 0 1 12253 14756
subst 2961 113 17 1778 14757
intro 14758
= 13828 0
= 8869 0
imp 14761 191
spec 218 64 1778
spec 14762 1 14763
+ 2711 5
= 14765 1
= 1 12351
mulS 1 5
law 14768
refl 11935
law 14770
subst 14767 11935 13828 14769 14771
subst 14766 11935 0 1778 14772
mp 14760 14764 14773
mp 191 14759 14774
intro 14775
+ 14717 11935
+ 14717 0
= 14777 14778
+ 1 12351
= 14780 10759
= 12351 0
imp 14781 14782
+ 1 12356
= 14784 13
= 12356 5
imp 14785 14786
all 14787
spec 46 11935 1778
spec 14788 0 14789
spec 14783 14717 14790
* 127 168
+ 14792 12351
= 14793 1
* 113 6
* 6431 168
= 14796 1
* 17 6
* 112 168
= 14799 1
+ 14792 0
= 1 14801
add0 14717
law 14803
refl 14778
law 14805
subst 14802 14778 14717 14804 14806
= 1 14792
refl 14717
law 14809
subst 14808 14717 14798 1778 14810
subst 14800 14717 14778 14807 14811
* 1 168
= 14796 14813
refl 14795
law 14815
subst 14814 113 17 1778 14816
subst 14797 14798 14778 14812 14817
+ 2751 112
+ 64 14819
+ 1 14820
= 1 14796
* 6626 8369
+ 5 127
* 14824 10706
= 14825 1
+ 1 64
+ 14827 14819
+ 10987 1
+ 5 8869
= 14829 14830
spec 22 64 8150
spec 14831 14819 14832
* 1 8369
* 112 8369
+ 14834 14835
* 5 10706
* 127 10706
+ 14837 14838
= 14839 1
+ 14827 14835
+ 10987 14838
= 14842 14829
= 14838 1
+ 112 2751
spec 8606 2751 8607
+ 9040 148
* 127 51
+ 14848 146
= 14849 1
+ 112 148
+ 127 146
= 14852 128
refl 14851
law 14854
subst 14853 148 2751 2835 14855
= 14849 11283
spec 53 112 1778
refl 14847
law 14859
subst 14857 9040 112 14858 14860
subst 14850 14851 14845 14856 14861
* 127 428
+ 14848 2539
= 14863 14864
spec 11065 51 11066
spec 14865 5 14866
subst 14844 14847 14845 14862 14867
subst 14844 14845 14819 14846 14868
refl 14841
law 14870
subst 14843 14835 14819 14869 14871
+ 1 14838
= 14839 14873
= 14837 1
+ 52 64
+ 8201 2711
+ 1 2711
= 14877 14878
refl 14876
law 14880
subst 14879 52 1 8263 14881
spec 8270 5 8271
subst 14875 14876 14827 14882 14883
refl 14836
law 14885
subst 14874 14834 14827 14884 14886
subst 14840 14841 14828 14872 14887
* 14824 1
+ 59 2539
= 14889 14890
spec 79 112 8281
spec 14891 8369 14892
subst 14826 14836 14828 14888 14893
subst 14826 14828 14821 14833 14894
* 6626 6
* 14824 168
= 14897 14889
refl 14896
law 14899
subst 14898 6 8369 10743 14900
spec 8606 1 8607
subst 14814 113 6626 14902 14816
subst 14797 14896 14823 14901 14903
subst 14797 14823 14821 14895 14904
subst 14822 14795 14821 14905 14816
+ 14819 14827
+ 2809 127
+ 14908 10987
= 14909 1
+ 64 112
+ 1 14911
+ 2751 14912
+ 2711 127
+ 5 14914
+ 2809 14915
= 14916 1
+ 2751 14911
+ 1 14918
+ 2809 14914
+ 5 14920
= 14921 8
+ 2809 8869
+ 2711 10191
= 14923 14924
spec 11189 64 11190
spec 14925 112 14926
refl 14919
law 14928
subst 14922 14918 14820 14927 14929
spec 11189 1 11190
spec 10193 14911 14931
subst 14917 14919 14821 14930 14932
+ 112 14827
+ 2751 14934
+ 127 10987
+ 2809 14936
= 14937 10191
= 14936 1
+ 112 64
+ 1 14940
+ 127 2711
+ 5 14942
= 14943 8
spec 8606 64 8607
refl 14941
law 14946
subst 14944 14940 14911 14945 14947
spec 8628 64 8629
subst 14939 14941 14912 14948 14949
refl 14935
law 14951
subst 14938 14934 14912 14950 14952
+ 14908 1
+ 2809 128
= 14954 14955
+ 8966 5
+ 14957 1
= 14958 11185
all 14959
spec 23 2751 1778
spec 14960 112 14961
spec 14956 14827 14962
subst 14910 14935 14913 14953 14963
subst 14910 14913 14821 14933 14964
+ 14819 11935
+ 14908 12351
= 14967 14954
= 12351 1
= 12351 59
subst 14970 6 8369 10743 14771
subst 14969 14834 14827 14884 14971
refl 14966
law 14973
subst 14968 11935 14827 14972 14974
= 14793 14780
= 14792 1
= 14792 2539
subst 14978 6 8369 10743 14810
subst 14977 14835 14819 14869 14979
refl 14777
law 14981
subst 14976 14717 14819 14980 14982
subst 14794 14966 14907 14975 14983
subst 14794 14907 14821 14965 14984
subst 14794 14821 14795 14906 14985
subst 14794 14795 14778 14818 14986
mp 14779 14791 14987
mp 14751 14776 14988
mp 3176 1778 14989
intro 14990
gen 14991
mp 116 1778 14992
intro 14993
dne 14994
intro 14995
intro 14996
gen 14997
gen 14998
gen 14999
mp 227 14750 15000
intro 15001
+ 5 193
= 15003 0
= 193 0
imp 15004 15005
imp 217 15006
all 15007
= 10759 0
= 0 0
imp 15009 15010
ind 217
refl 0
law 15013
intro 15014
mp 15011 15012 15015
= 9 0
nz 8
law 15018
s 18
= 15020 1
+ 17 6
= 1 15022
addS 5 1
law 15024
refl 15003
law 15026
subst 15023 15003 9 15025 15027
subst 15021 15003 0 1778 15028
mp 15017 15019 15029
intro 15030
dne 15031
intro 15032
intro 15033
gen 15034
mp 15008 15016 15035
gen 15036
mp 219 15002 15037
intro 15038
spec 6892 1 6893
spec 9805 5 15040
spec 5721 1 5722
mp 108 15042 1778
mp 187 15043 1778
mp 186 15041 15044
mp 204 15045 1778
mp 6874 6875 15046
intro 15047
dne 15048
intro 15049
intro 15050
gen 15051
gen 15052
mp 215 15039 15053
intro 15054
mp 192 12250 1778
spec 1400 1 1778
+ 238 5
= 15058 1
= 1 133
refl 135
law 15061
subst 15060 135 17 1778 15062
subst 8023 17 135 15063 8030
= 15058 128
+ 51 6626
+ 112 193
+ 127 6
= 1 15068
= 15068 1
+ 112 428
+ 127 8369
= 15072 1
+ 51 113
+ 51 6431
= 15075 428
refl 15074
law 15077
subst 15076 113 6626 14902 15078
+ 127 428
+ 51 128
= 15080 15081
spec 8618 51 8619
spec 15082 1 15083
subst 15073 15074 15066 15079 15084
= 15068 128
refl 15067
law 15087
subst 15086 193 428 10773 15088
subst 15070 15071 15066 15085 15089
subst 15069 15067 15066 15090 15088
+ 8995 1
+ 8350 5
= 15093 1
+ 8350 1
= 15095 15081
spec 10206 112 10207
spec 15096 1 15097
subst 15094 15074 15066 15079 15098
= 15058 13
refl 400
law 15101
subst 15100 261 8995 9205 15102
subst 15059 15092 15066 15099 15103
subst 15059 15066 15067 15091 15104
subst 15065 193 5 11489 15105
subst 15059 135 17 15064 15106
mp 1361 15057 15107
intro 15108
mp 1402 1778 15109
intro 15110
gen 15111
mp 196 15056 15112
intro 15113
dne 15114
mp 1364 1778 15115
intro 15116
= 112 113
= 1 9191
refl 10729
law 15120
subst 15119 10729 17 11135 15121
subst 15118 0 1 12253 15122
subst 13905 25 5 1778 15123
mp 37 1778 15124
intro 15125
dne 15126
mp 1364 1778 15127
intro 15128
mp 192 15117 15129
intro 15130
dne 15131
mp 1364 1778 15132
intro 15133
gen 15134
mp 107 1778 15135
intro 15136
dne 15137
intro 15138
intro 15139
gen 15140
gen 15141
mp 211 15055 15142
intro 15143
= 8 168
imp 15145 89
all 15146
imp 15147 89
imp 680 15148
all 15149
imp 206 15150
all 15151
imp 97 89
imp 15153 12280
all 15154
ind 206
mp 97 1778 9811
intro 15157
dne 15158
intro 15159
gen 15160
mp 15155 15156 15161
= 25 261
imp 15163 89
all 15164
imp 15165 89
spec 175 1 1778
spec 174 17 15167
spec 14712 1 1778
= 239 6
imp 15170 89
all 15171
imp 15172 89
imp 950 15173
spec 175 17 1778
spec 15174 1 15175
mp 121 15176 1778
subst 6889 193 5 11489 15177
mp 1364 1778 15178
intro 15179
mp 741 15169 15180
mp 734 15168 15181
subst 12338 193 5 11489 15182
mp 15166 1778 15183
intro 15184
gen 15185
mp 196 15056 15186
intro 15187
dne 15188
mp 15148 1778 15189
intro 15190
spec 97 6 1778
subst 12264 0 1 12253 15192
mp 15148 1778 15193
intro 15194
mp 192 15191 15195
intro 15196
dne 15197
intro 15198
gen 15199
intro 15200
gen 15201
mp 15152 15162 15202
mp 207 15144 15203
intro 15204
imp 15005 89
= 6 193
imp 15207 89
all 15208
imp 15209 89
imp 15206 15210
imp 198 15211
all 15212
imp 15010 89
= 0 193
imp 15215 89
all 15216
imp 15217 89
imp 15214 15218
ind 198
mp 15010 1778 15014
intro 15221
dne 15222
intro 15223
mp 15219 15220 15224
= 193 193
spec 15208 1 1778
refl 193
law 15228
mp 15226 15227 15229
intro 15230
intro 15231
intro 15232
gen 15233
mp 15213 15225 15234
mp 199 15205 15235
intro 15236
mp 186 15041 1778
spec 110 1 1778
spec 109 5 15239
subst 1938 5 1 1778 2329
mp 2333 15240 15241
mp 204 15238 15242
mp 6874 6875 15243
intro 15244
intro 15245
gen 15246
gen 15247
mp 190 15237 15248
intro 15249
nz 1
law 15251
= 15003 10727
+ 1 6
= 15254 10759
= 6 0
imp 15255 15256
+ 1 168
= 15258 13
= 168 5
imp 15259 15260
all 15261
spec 46 193 1778
spec 15262 0 15263
spec 15257 5 15264
= 15022 1
= 1 10729
refl 10727
law 15268
subst 15267 10727 5 10733 15269
subst 10705 5 10727 15270 1778
+ 17 8369
= 15272 1
+ 17 428
= 15274 10715
spec 8459 51 8460
spec 15275 1 15276
subst 15273 9664 10702 10713 15277
= 15022 25
subst 15279 193 428 10773 15027
subst 15266 9663 10702 15278 15280
subst 15266 10702 7 10748 15281
subst 15266 7 10727 15271 15282
mp 15253 15265 15283
mp 15005 15252 15284
mp 89 1778 15285
intro 15286
gen 15287
mp 179 1778 15288
intro 15289
dne 15290
intro 15291
gen 15292
mp 182 15250 15293
intro 15294
spec 12625 1 1778
+ 261 5
= 15297 193
= 1 135
refl 25
law 15300
subst 15299 25 5 1778 15301
subst 1938 5 25 15302 2329
= 15297 1
+ 51 42
s 25
s 135
= 1 15307
= 15307 1
+ 42 51
+ 5 112
+ 15311 51
= 15312 1
+ 1 10706
spec 9665 17 9667
+ 1 10724
+ 5 9187
= 15317 8
refl 15316
law 15319
subst 15318 10724 10706 11130 15320
+ 15311 1
= 15322 8457
spec 22 17 8150
spec 15323 51 15324
subst 15313 15316 15314 15321 15325
subst 15313 15314 15305 15315 15326
s 42
= 1 15312
+ 42 0
s 15330
+ 15311 0
s 15332
= 15333 193
add0 42
law 15335
refl 15331
law 15337
subst 15334 15330 42 15336 15338
addS 42 0
law 15340
subst 15313 15331 15328 15339 15341
refl 15310
law 15343
subst 15329 15310 15328 15342 15344
= 15307 193
spec 6627 1 6628
refl 15306
law 15348
subst 15346 25 42 15347 15349
subst 15309 15328 15310 15345 15350
subst 15309 15310 15305 15327 15351
subst 15308 15306 15305 15352 15349
+ 8995 5
= 15354 1
+ 51 135
= 15356 428
refl 10715
law 15358
subst 15357 25 42 15347 15359
= 15092 15074
spec 10206 17 10207
spec 15361 1 15362
subst 15355 10715 15305 15360 15363
= 15297 13
refl 169
law 15366
subst 15365 168 10706 11145 15367
subst 15304 10714 15305 15364 15368
subst 15304 15305 15306 15353 15369
subst 15298 25 5 15303 15370
mp 170 15296 15371
intro 15372
mp 12627 1778 15373
intro 15374
gen 15375
mp 107 1778 15376
intro 15377
dne 15378
intro 15379
gen 15380
gen 15381
mp 176 15295 15382
intro 15383
spec 130 1 1778
+ 113 5
= 15386 18
= 8918 113
= 6431 112
imp 15388 15389
= 6299 8
= 6298 5
imp 15391 15392
all 15393
spec 40 113 1778
spec 15394 17 15395
spec 15390 5 15396
+ 6431 17
= 15398 1
+ 1 15311
+ 133 5
= 1 15401
= 15401 1
+ 17 127
+ 15404 5
= 15405 1
+ 5 6626
spec 32 112 8475
+ 17 6431
= 15409 25
refl 8457
law 15411
subst 15410 113 6626 14902 15412
+ 15404 1
+ 17 128
= 15414 15415
spec 8108 112 8109
spec 15416 1 15417
subst 15406 8457 15407 15413 15418
subst 15406 15407 15400 15408 15419
= 15401 13
spec 8606 5 8607
refl 159
law 15423
subst 15421 135 15311 15422 15424
subst 15403 15322 15400 15420 15425
subst 15402 159 15400 15426 15424
+ 6626 5
+ 14824 17
= 15429 1
+ 1 135
+ 5 133
= 15432 8
refl 15431
law 15434
subst 15433 135 15311 15422 15435
+ 14824 1
= 15437 8627
spec 22 112 8150
spec 15438 5 15439
subst 15430 15431 15400 15436 15440
= 15398 42
refl 15386
law 15443
subst 15442 113 6626 14902 15444
subst 15399 15428 15400 15441 15445
subst 15399 15400 159 15427 15446
subst 15399 159 18 1778 15447
mp 15387 15397 15448
mp 114 15385 15449
intro 15450
mp 132 1778 15451
intro 15452
gen 15453
mp 162 1778 15454
intro 15455
dne 15456
intro 15457
gen 15458
gen 15459
gen 15460
mp 167 15384 15461
intro 15462
+ 1779 1
= 15464 146
imp 15465 89
all 15466
imp 15467 89
+ 1782 1
= 15469 1779
imp 15470 89
all 15471
imp 15472 89
+ 2751 2539
+ 1779 15474
= 15475 146
spec 15471 15474 1778
+ 2809 64
+ 1782 15478
= 15479 2745
= 1 7996
refl 866
law 15482
subst 15481 866 127 1778 15483
subst 1810 127 866 15484 1933
* 7996 5
+ 2809 15486
+ 1782 15487
* 7996 1
= 15488 15489
= 1 6431
refl 113
law 15492
subst 15491 113 17 1778 15493
subst 8023 17 113 15494 8030
= 15488 1
+ 2751 8966
+ 4587 15497
+ 64 15498
* 866 113
* 7996 6431
= 1 15501
= 15501 1
+ 5 240
* 15504 6626
+ 17 457
* 15506 14824
= 15507 1
+ 64 2751
+ 4587 8966
+ 15509 15510
+ 2711 2809
* 127 457
+ 4201 15513
+ 15512 15514
= 15515 1
+ 2751 15510
+ 64 15517
+ 2809 15514
+ 2711 15519
= 15520 8869
+ 2809 8078
+ 4201 10191
= 15522 15523
spec 11189 4587 11190
spec 15524 8966 15525
refl 15518
law 15527
subst 15521 15517 15498 15526 15528
+ 15512 1
= 15530 14924
spec 8986 2751 8987
spec 15531 15510 15532
subst 15516 15518 15499 15529 15533
* 5 6626
* 240 6626
+ 15535 15536
* 17 14824
* 457 14824
+ 15538 15539
= 15540 1
+ 15509 15536
+ 15512 15539
= 15543 15530
= 15539 1
+ 8366 1779
+ 4209 1782
= 15547 1
+ 4587 1779
+ 4201 1782
= 15550 8078
spec 3309 112 3310
refl 15549
law 15553
subst 15551 1779 8966 15552 15554
+ 1 1782
= 15547 15556
refl 15546
law 15558
subst 15557 8366 4587 8691 15559
subst 15548 15549 15510 15555 15560
* 457 8
+ 4209 3285
= 15562 15563
* 494 8
+ 3335 3284
= 15565 15566
all 15567
spec 74 240 1778
spec 15568 1 15569
spec 15564 112 15570
subst 15545 15546 15510 15561 15571
refl 15542
law 15573
subst 15544 15536 15510 15572 15574
+ 1 15539
= 15540 15576
= 15538 1
+ 59 2751
+ 69 2809
= 15580 11009
refl 15579
law 15582
subst 15581 59 64 2724 15583
spec 8218 1 8219
spec 72 112 15585
subst 15578 15579 15509 15584 15586
refl 15537
law 15588
subst 15577 15535 15509 15587 15589
subst 15541 15542 15511 15575 15590
* 15506 1
+ 70 3285
= 15592 15593
* 135 1
+ 708 59
= 15595 15596
all 15597
spec 80 5 1778
spec 15598 240 15599
spec 15594 6626 15600
subst 15508 15537 15511 15591 15601
subst 15508 15511 15499 15534 15602
* 15504 113
* 15506 6431
= 15605 15592
refl 15604
law 15607
subst 15606 113 6626 14902 15608
* 1 6431
= 15501 15610
spec 8312 5 8313
refl 15500
law 15613
subst 15611 866 15504 15612 15614
subst 15503 15604 15505 15609 15615
subst 15503 15505 15499 15603 15616
subst 15502 15500 15499 15617 15614
+ 4587 2751
+ 64 15619
+ 8966 15620
+ 4201 2809
+ 2711 15622
+ 15513 15623
= 15624 1
+ 8966 15619
+ 64 15626
+ 15513 15622
+ 2711 15628
= 15629 8869
= 15628 1
+ 8966 2751
+ 4587 15632
+ 15513 2809
+ 4201 15634
= 15635 8078
+ 15513 1
+ 1 15513
= 15637 15638
spec 15 8966 1778
spec 15639 2751 15640
refl 15633
law 15642
subst 15636 15632 15497 15641 15643
+ 15513 8078
+ 4201 15637
= 15645 15646
* 240 494
+ 15648 8
+ 15648 1
+ 5 15650
= 15649 15651
all 15652
spec 34 8966 1778
spec 15653 4587 15654
spec 15647 2751 15655
subst 15631 15633 15498 15644 15656
refl 15627
law 15658
subst 15630 15626 15498 15657 15659
+ 15513 8869
+ 2711 15637
= 15661 15662
spec 15653 64 15654
spec 15663 15619 15664
subst 15625 15627 15499 15660 15665
* 866 1
+ 2751 15667
+ 8966 15668
+ 15513 15487
= 15670 15637
= 15487 1
+ 64 4587
+ 2751 15673
+ 2711 4201
+ 2809 15675
= 15676 1
+ 2751 4587
+ 64 15678
+ 2809 4201
+ 2711 15680
= 15681 8869
spec 11010 4587 11011
refl 15679
law 15684
subst 15682 15678 15619 15683 15685
spec 14925 4587 14926
subst 15677 15679 15620 15686 15687
= 15487 10191
= 15486 1
* 15504 1
* 15506 5
= 15692 1
+ 59 8366
+ 69 4209
= 15695 1
+ 64 8366
+ 2711 4209
= 15698 8869
refl 15697
law 15700
subst 15699 8366 4587 8691 15701
= 15695 8695
refl 15694
law 15704
subst 15703 59 64 2724 15705
subst 15696 15697 15673 15702 15706
spec 15594 1 15600
subst 15693 15694 15673 15707 15708
= 15486 64
refl 15667
law 15711
subst 15710 866 15504 15612 15712
subst 15690 15691 15673 15709 15713
refl 15668
law 15715
subst 15689 15667 15673 15714 15716
subst 15672 15674 15620 15688 15717
refl 15669
law 15719
subst 15671 15668 15620 15718 15720
+ 1 15487
= 15488 15722
+ 1779 15668
refl 15724
law 15725
subst 15723 1779 8966 15552 15726
subst 15496 15669 15621 15721 15727
subst 15496 15621 15499 15666 15728
subst 15496 15499 15500 15618 15729
subst 15490 113 17 15495 15730
subst 15480 866 127 15485 15731
mp 15476 15477 15732
intro 15733
mp 15473 1778 15734
intro 15735
gen 15736
mp 116 1778 15737
intro 15738
dne 15739
mp 15468 1778 15740
intro 15741
gen 15742
mp 131 1778 15743
intro 15744
dne 15745
intro 15746
intro 15747
gen 15748
gen 15749
gen 15750
gen 15751
mp 158 15463 15752
intro 15753
+ 1275 1
= 15755 133
imp 15756 89
all 15757
imp 15758 89
+ 457 127
+ 15760 1
= 15761 1275
imp 15762 89
all 15763
imp 15764 89
+ 1275 8
= 15766 133
spec 15763 8 1778
+ 15760 18
= 15769 6626
+ 7996 1
= 15769 15771
= 15769 1
+ 112 240
+ 5 15774
+ 1 15775
+ 866 113
+ 7996 6431
= 1 15778
= 15778 1
+ 15504 6626
+ 15506 14824
= 15782 1
+ 1 15774
+ 5 15784
spec 32 15774 8475
+ 240 6626
+ 5 15787
+ 457 14824
+ 17 15789
= 15790 25
= 15789 1
+ 1 1275
+ 5 15760
= 15794 8
spec 8312 112 8313
refl 15793
law 15797
subst 15795 1275 15774 15796 15798
+ 457 8
+ 5 1129
= 15800 15801
+ 494 8
+ 5 6369
= 15803 15804
all 15805
spec 34 240 1778
spec 15806 1 15807
spec 15802 112 15808
subst 15792 15793 15784 15799 15809
refl 15788
law 15811
subst 15791 15787 15784 15810 15812
+ 15506 1
+ 17 1129
= 15814 15815
spec 8108 240 8109
spec 15816 6626 15817
subst 15783 15788 15785 15813 15818
subst 15783 15785 15776 15786 15819
+ 15504 113
+ 15506 6431
= 15822 15814
refl 15821
law 15824
subst 15823 113 6626 14902 15825
+ 1 6431
= 15778 15827
refl 15777
law 15829
subst 15828 866 15504 15612 15830
subst 15780 15821 15781 15826 15831
subst 15780 15781 15776 15820 15832
subst 15779 15777 15776 15833 15830
+ 15774 13
+ 127 457
+ 15836 8159
= 15837 1
+ 1 15504
+ 112 15839
+ 5 15506
+ 127 15841
= 15842 1
+ 112 15504
+ 1 15844
+ 127 15506
+ 5 15846
= 15847 8
+ 127 25
= 15849 15415
spec 8618 5 8619
spec 15850 240 15851
refl 15845
law 15853
subst 15848 15844 15775 15852 15854
spec 8628 15504 8629
subst 15843 15845 15776 15855 15856
+ 240 13
+ 112 15858
+ 457 8159
+ 127 15860
= 15861 128
= 15860 1
+ 1 866
+ 5 7996
= 15865 8
refl 15864
law 15867
subst 15866 866 15504 15612 15868
spec 15802 5 15808
subst 15863 15864 15839 15869 15870
refl 15859
law 15872
subst 15862 15858 15839 15871 15873
+ 15836 1
+ 127 1129
= 15875 15876
+ 866 1
= 15878 8615
all 15879
spec 23 112 1778
spec 15880 240 15881
spec 15877 13 15882
subst 15838 15859 15840 15874 15883
subst 15838 15840 15776 15857 15884
+ 15774 8
+ 15836 18
= 15887 15875
refl 15886
law 15889
subst 15888 8 13 8417 15890
+ 1 18
= 15769 15892
refl 15766
law 15894
subst 15893 1275 15774 15796 15895
subst 15773 15886 15835 15891 15896
subst 15773 15835 15776 15885 15897
subst 15773 15776 15777 15834 15898
subst 15772 113 17 15495 15899
subst 15770 866 127 15485 15900
mp 15767 15768 15901
intro 15902
mp 15765 1778 15903
intro 15904
gen 15905
mp 116 1778 15906
intro 15907
dne 15908
mp 15759 1778 15909
intro 15910
gen 15911
mp 131 1778 15912
intro 15913
dne 15914
intro 15915
intro 15916
gen 15917
gen 15918
gen 15919
gen 15920
mp 145 15754 15921
intro 15922
= 8626 17
spec 12538 8 1778
+ 240 18
= 15926 1
= 15926 13
= 1 6298
subst 15929 6431 112 1778 6438
subst 2911 112 6431 15930 2997
+ 1 14824
+ 6298 5
= 1 15933
= 15933 1
+ 6623 5
= 15936 1
+ 5 4792
spec 32 127 8475
+ 17 866
= 15940 25
spec 8382 1 8383
refl 8627
law 15943
subst 15941 128 4792 15942 15944
+ 6623 1
+ 17 6347
= 15946 15947
spec 8108 127 8109
spec 15948 1 15949
subst 15937 8627 15938 15945 15950
subst 15937 15938 15932 15939 15951
= 15933 13
spec 8382 5 8383
refl 8918
law 15955
subst 15953 6431 14824 15954 15956
subst 15935 15437 15932 15952 15957
subst 15934 8918 15932 15958 15956
+ 127 13
+ 240 8159
= 15961 1
+ 5 6298
= 15963 8
refl 15827
law 15965
subst 15964 6431 14824 15954 15966
all 15802
spec 34 127 1778
spec 15968 1 15969
spec 8617 5 15970
subst 15962 15827 15932 15967 15971
= 15926 6347
refl 8626
law 15974
subst 15973 8 13 8417 15975
subst 15927 15960 15932 15972 15976
subst 15927 15932 8918 15959 15977
subst 15928 6431 112 15931 15978
subst 15927 113 17 15495 15979
mp 15924 15925 15980
intro 15981
mp 12540 1778 15982
intro 15983
gen 15984
mp 116 1778 15985
intro 15986
dne 15987
mp 7673 1778 15988
intro 15989
gen 15990
mp 116 1778 15991
intro 15992
dne 15993
intro 15994
intro 15995
gen 15996
gen 15997
gen 15998
mp 126 15923 15999
intro 16000
= 10727 1
spec 106 0 1778
= 10729 1
subst 16004 5 1 1778 10733
mp 16002 16003 16005
intro 16006
intro 16007
gen 16008
gen 16009
mp 111 16001 16010
intro 16011
= 10754 193
spec 100 51 1778
= 1 6
subst 16015 193 428 10773 15229
subst 10758 428 193 16016 10756
mp 16013 16014 16017
intro 16018
gen 16019
mp 103 16012 16020
intro 16021
spec 95 1 1778
spec 3 1 1778
mp 3 16023 16024
intro 16025
gen 16026
mp 98 16022 16027
intro 16028
= 10759 1
spec 90 0 1778
mp 16030 16031 10763
intro 16032
gen 16033
mp 93 16029 16034
intro 16035
* 69 193
* 17 221
= 16037 16038
imp 84 16039
all 16040
* 59 0
* 1 0
* 5 16043
= 16042 16044
ind 84
* 69 0
= 16047 1
* 5 0
* 17 0
= 16050 70
= 1 16049
mul0 1
law 16053
refl 16043
law 16055
subst 16052 16043 0 16054 16056
refl 16049
law 16058
subst 16051 0 16043 16057 16059
= 1 16050
mul0 5
law 16062
subst 16061 16049 0 16063 16059
subst 3189 16049 16044 16060 16064
mul0 59
law 16066
subst 16048 0 16044 16065 16067
mp 16045 16046 16068
* 763 6
= 16070 1
+ 82 69
+ 1797 763
= 16073 1
+ 83 69
+ 11418 763
= 16076 1
+ 59 5
* 17 16078
+ 69 17
* 112 16080
= 16081 708
= 1 14798
mulS 5 1
law 16084
refl 221
law 16086
subst 16083 221 16078 16085 16087
refl 16079
law 16089
subst 16082 16078 221 16088 16090
= 1 16081
* 112 657
+ 11418 708
= 16093 16094
spec 9053 59 9054
spec 16095 5 16096
subst 16092 16079 16075 16097 16090
subst 16077 16079 16038 16091 16098
= 16073 10532
refl 16072
law 16101
subst 16100 82 83 1778 16102
subst 16074 16075 16038 16099 16103
mulS 69 1
law 16105
subst 16071 16072 16038 16104 16106
intro 16107
gen 16108
mp 16041 16069 16109
gen 16110
gen 16111
mp 87 16036 16112
intro 16113
+ 112 17
* 16115 5
= 16116 1
* 1 18
* 5 16115
= 16119 1
+ 1806 64
+ 2751 2711
= 16122 1
+ 70 64
+ 148 2711
+ 148 1
= 16125 16126
spec 66 1 1778
spec 65 5 16128
refl 16124
law 16130
subst 16127 64 59 16129 16131
= 16122 14878
spec 65 17 16128
refl 16121
law 16135
subst 16133 1806 70 16134 16136
subst 16123 16124 77 16132 16137
* 5 113
+ 2751 59
= 16139 16140
spec 73 17 8255
spec 16141 5 16142
subst 16120 16121 77 16138 16143
* 16115 1
* 1 16115
= 16145 16146
spec 66 18 1778
spec 16147 1 16148
subst 16117 16118 77 16144 16149
gen 16150
gen 16151
gen 16152
mp 81 16114 16153
intro 16154
* 17 15003
+ 69 220
= 16156 16157
imp 72 16158
all 16159
* 5 10759
+ 59 16049
= 16161 16162
ind 72
* 17 10727
= 16165 1
= 69 1
+ 59 0
+ 69 0
= 16169 657
refl 16168
law 16171
subst 16170 0 16049 16064 16172
= 1 16169
add0 59
law 16175
subst 16174 16168 59 16176 16172
subst 16167 16168 16162 16173 16177
= 16165 70
refl 16161
law 16180
subst 16179 10759 1 10763 16181
subst 16166 59 16162 16178 16182
mp 16163 16164 16183
* 112 15022
= 16185 1
* 17 9
* 112 15020
= 16188 1
+ 68 17
* 112 18
+ 16191 112
= 16192 1
+ 71 17
+ 763 148
+ 16195 112
= 16196 1
+ 70 17
+ 69 16198
+ 148 112
+ 763 16200
+ 763 1
= 16201 16202
mulS 17 1
law 16204
subst 14718 220 16198 16205 14720
refl 16199
law 16207
subst 16203 16198 220 16206 16208
+ 16195 1
+ 763 16126
= 16210 16211
+ 1609 5
+ 16213 1
+ 1609 8
= 16214 16215
all 16216
spec 23 69 1778
spec 16217 70 16218
spec 16212 17 16219
subst 16197 16199 16157 16209 16220
= 16192 6626
refl 16190
law 16223
subst 16222 68 71 1778 16224
subst 16193 16194 16157 16221 16225
mulS 17 8
law 16227
subst 16189 16190 16157 16226 16228
= 16185 708
refl 16156
law 16231
subst 16230 15003 9 15025 16232
subst 16186 16187 16157 16229 16233
intro 16234
gen 16235
mp 16160 16184 16236
gen 16237
gen 16238
mp 75 16155 16239
intro 16240
= 221 13570
imp 65 16242
all 16243
= 16043 48
ind 65
= 16049 1
* 0 5
= 1 16248
spec 49 1 1778
refl 48
law 16251
subst 16249 48 0 16250 16252
subst 16247 0 48 16253 16054
mp 16245 16246 16254
= 14798 1
= 16080 1
+ 64 5
= 1 5737
spec 62 1 1778
spec 61 5 16260
refl 13570
law 16262
subst 16259 13570 16258 16261 16263
= 16080 42
refl 16078
law 16266
subst 16265 59 64 1778 16267
subst 16257 16258 13570 16264 16268
subst 16256 16078 13570 16269 16085
intro 16270
gen 16271
mp 16244 16255 16272
gen 16273
mp 67 16241 16274
intro 16275
* 6 193
+ 221 193
= 16277 16278
imp 61 16279
all 16280
+ 16043 0
= 13710 16282
ind 61
= 13714 1
+ 16049 0
= 1 16286
add0 16043
law 16288
refl 16282
law 16290
subst 16287 16282 16043 16289 16291
subst 3189 16043 16282 16292 16057
subst 16285 0 16282 16293 13718
mp 16283 16284 16294
* 168 6
= 16296 1
+ 377 168
= 16298 1
+ 60 6
+ 69 5
+ 16301 168
= 16302 1
+ 60 5
s 16304
+ 16301 17
s 16306
= 16307 1
+ 16078 1
s 16309
+ 16080 5
s 16311
= 16312 1
+ 16078 193
+ 16080 6
= 16315 15254
refl 16314
law 16317
subst 16316 16078 221 16088 16318
= 1 16315
addS 16078 1
law 16321
subst 16320 16314 16310 16322 16318
subst 16313 16314 16278 16319 16323
= 16307 193
+ 16301 1
+ 657 5
= 16326 16327
+ 849 1
+ 16202 5
= 16329 16330
all 16331
spec 29 59 1778
spec 16332 1 16333
spec 16328 5 16334
refl 16305
law 16336
subst 16325 16304 16309 16335 16337
subst 16308 16310 16278 16324 16338
addS 60 5
law 16340
subst 16303 16305 16278 16339 16341
= 16298 15258
subst 16343 58 60 1778 13838
subst 16299 16300 16278 16342 16344
mulS 6 1
law 16346
subst 16297 13836 16278 16345 16347
intro 16348
gen 16349
mp 16281 16295 16350
gen 16351
mp 63 16276 16352
intro 16353
* 51 193
= 16355 193
imp 56 16356
all 16357
* 51 0
= 16359 0
ind 56
mul0 51
law 16362
mp 16360 16361 16363
* 51 6
= 16365 1
+ 55 51
+ 358 51
= 16368 1
+ 55 0
s 16370
+ 358 0
s 16372
= 16373 1
s 55
= 359 193
refl 16375
law 16377
subst 16376 55 1 1778 16378
= 16373 193
add0 55
law 16381
refl 16371
law 16383
subst 16380 16370 55 16382 16384
subst 16374 16375 193 16379 16385
addS 55 0
law 16387
subst 16369 16371 193 16386 16388
mulS 51 1
law 16390
subst 16366 16367 193 16389 16391
intro 16392
gen 16393
mp 16358 16364 16394
mp 57 16354 16395
intro 16396
= 8201 1
+ 16043 1
+ 16049 5
= 16400 1
= 16400 13
refl 16399
law 16403
subst 16402 16043 0 16054 16404
subst 16401 2 1 16024 16405
mulS 1 0
law 16407
subst 16398 16399 1 16406 16408
gen 16409
mp 54 16397 16410
intro 16411
* 0 193
= 16413 0
imp 49 16414
all 16415
* 0 0
= 16417 0
ind 49
mul0 0
law 16420
mp 16418 16419 16421
* 0 6
= 16423 1
+ 48 0
+ 16248 0
= 16426 1
add0 48
law 16428
subst 16427 48 0 1778 16429
mulS 0 1
law 16431
subst 16424 16425 0 16430 16432
intro 16433
gen 16434
mp 16416 16422 16435
mp 50 16412 16436
intro 16437
= 113 25
imp 16439 3176
= 128 8
imp 16441 14731
all 16442
spec 40 17 1778
spec 16443 5 16444
spec 16440 1 16445
= 135 1
= 15311 1
spec 14 5 10755
subst 16448 13 8 16449 1778
subst 16447 42 8 16450 15347
mp 36 16446 16451
intro 16452
gen 16453
gen 16454
gen 16455
mp 47 16438 16456
intro 16457
+ 17 193
= 16459 15003
imp 16460 37
imp 38 16461
all 16462
= 10727 10759
imp 16464 104
ind 38
subst 16004 10759 1 10763 1778
subst 2099 10727 1 16467 15270
intro 16468
mp 16465 16466 16469
= 15306 9
inj 25 8
law 16472
+ 112 6
= 16474 1
subst 16475 15003 9 15025 1778
= 1 16474
addS 17 1
law 16478
refl 16459
law 16480
subst 16477 16459 15306 16479 16481
subst 15309 16459 9 16476 16482
mp 16471 16473 16483
mp 36 1778 16484
intro 16485
intro 16486
gen 16487
mp 16463 16470 16488
gen 16489
gen 16490
mp 41 16458 16491
intro 16492
+ 112 18
= 16494 1
+ 16115 5
= 16496 1
+ 8159 1
+ 17 112
+ 16499 1
= 16500 8896
spec 8108 17 8109
spec 16501 1 16502
= 16496 13
spec 6627 5 6628
refl 19
law 16506
subst 16504 18 8159 16505 16507
subst 16497 16498 31 16503 16508
= 1 16496
+ 16115 1
= 16511 8895
spec 8920 5 8921
spec 16512 1 16513
subst 16510 19 20 16514 16507
subst 16495 19 31 16509 16515
gen 16516
gen 16517
gen 16518
mp 35 16493 16519
intro 16520
+ 17 13
+ 135 17
= 1 16523
spec 8920 1 8921
spec 8107 5 16525
refl 26
law 16527
subst 16524 26 16522 16526 16528
= 16494 113
refl 20
law 16531
subst 16530 8 13 8417 16532
subst 16495 16522 26 16529 16533
subst 16497 20 26 16534 16514
gen 16535
gen 16536
gen 16537
mp 30 16521 16538
intro 16539
+ 18 193
+ 17 15003
= 16541 16542
imp 21 16543
all 16544
+ 8 0
+ 5 10759
= 16546 16547
ind 21
+ 18 0
= 16550 1
= 18 25
= 1 10727
refl 10759
law 16554
subst 16553 10759 1 10763 16555
refl 8
law 16557
subst 16552 1 10759 16556 16558
add0 8
law 16560
subst 16551 8 16547 16559 16561
mp 16548 16549 16562
+ 16115 6
= 16564 1
s 19
s 16496
= 16567 1
s 20
s 16494
= 16570 1
+ 17 9
+ 112 15020
= 16573 113
refl 16572
law 16575
subst 16574 9 15003 15028 16576
= 1 16573
addS 17 8
law 16579
subst 16578 16572 16569 16580 16576
subst 16571 16572 16542 16577 16581
= 16567 193
refl 16566
law 16584
subst 16583 19 20 1778 16585
subst 16568 16569 16542 16582 16586
addS 18 1
law 16588
subst 16565 16566 16542 16587 16589
intro 16590
gen 16591
mp 16545 16563 16592
gen 16593
gen 16594
mp 24 16540 16595
intro 16596
= 15003 10697
imp 14 16598
all 16599
= 10759 2
ind 14
+ 0 5
= 1 16603
refl 2
law 16605
subst 16604 2 1 16024 16606
subst 16002 1 2 16607 10763
mp 16601 16602 16608
s 13
= 1 10700
spec 11 1 1778
spec 10 5 16612
subst 16611 10697 16610 16613 10775
= 15020 193
refl 9
law 16616
subst 16615 8 13 1778 16617
subst 15021 16610 10697 16614 16618
subst 15266 9 10697 16619 15025
intro 16620
gen 16621
mp 16600 16609 16622
gen 16623
mp 16 16597 16624
intro 16625
+ 6 193
s 15003
= 16627 16628
imp 10 16629
all 16630
+ 193 0
= 16632 10760
ind 10
+ 6 0
= 16635 1
subst 15207 1 10759 16556 15229
add0 193
law 16638
subst 16636 193 10760 16637 16639
mp 16633 16634 16640
+ 168 6
= 16642 1
s 7
s 10703
= 16645 1
s 9
s 15020
= 16648 193
refl 16647
law 16650
subst 16649 9 15003 15028 16651
= 16645 193
refl 16644
law 16654
subst 16653 7 9 1778 16655
subst 16646 16647 16628 16652 16656
addS 6 1
law 16658
subst 16643 16644 16628 16657 16659
intro 16660
gen 16661
mp 16631 16641 16662
gen 16663
mp 12 16626 16664
intro 16665
+ 0 193
= 16667 193
imp 3 16668
all 16669
+ 0 0
= 16671 0
ind 3
add0 0
law 16674
mp 16672 16673 16675
+ 0 6
= 16677 1
s 2
s 16603
= 16680 193
refl 16679
law 16682
subst 16681 2 1 1778 16683
addS 0 1
law 16685
subst 16678 16679 193 16684 16686
intro 16687
gen 16688
mp 16670 16676 16689
mp 4 16666 16690"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((Nat.succ n1) + n5) = n0) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = n0) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n7 : Nat, (∀ n8 : Nat, (((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ n1)) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → ((((∀ n9 : Nat, ((((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n9 : Nat, ((n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))) → False)) → False) → False)) → False))))) → (((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n3 = 0) → (n4 = 0)) → ((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = n3) → False)) → False) → ((∀ n5 : Nat, (((((∀ n6 : Nat, ((((Nat.succ n5) + n6) = n3) → False)) → False) → ((((n3 * n4) + n5) = n2) → False)) → False) → False)) → False)) → False)) → False) → ((n3 * n4) = n2)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n4) + n10) = n2) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n2) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n4)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((n11 = 0) → (n12 = 0)) → ((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = n11) → False)) → False) → ((∀ n15 : Nat, (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = n11) → False)) → False) → ((((n11 * n12) + n15) = n10) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n15 : Nat, ((((Nat.succ n3) + n15) = n4) → False)) → False) → (n13 = 0)) → ((((∀ n15 : Nat, (((n4 + n15) = n3) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((∀ n18 : Nat, (((((n4 + n15) = n3) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n3) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n4) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((((∀ n21 : Nat, ((((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, (∀ n22 : Nat, (((∀ n23 : Nat, ((((Nat.succ n21) + n23) = n15) → False)) → False) → (((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, ((((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) → False)) → False) → (((∀ n23 : Nat, ((n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))) → False)) → False) → False)) → False))))) → (((((∀ n21 : Nat, ((((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20))) → False)) → False) → (((∀ n21 : Nat, ((n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n17 * n18) * n13) = n16) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n5 = ((n12 * n13) * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n2) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n4)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((((∀ n10 : Nat, ((((Nat.succ n3) + n10) = n4) → False)) → False) → (n8 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n3) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n3) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n8) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)) → False)) → False) → False)) → False) → ((n5 * n7) = ((n6 * n8) * n9))))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (((Nat.succ n1) + n5) = n0)) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = n0)) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ n0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n0) * n6))) + n2)))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ (Nat.succ 0)) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + (Nat.succ 0))))) ∧ ((∀ n7 : Nat, (∀ n8 : Nat, ((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ n1))) → (((∃ n9 : Nat, (((Nat.succ n8) + n9) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) → ((∃ n9 : Nat, (((Nat.succ ((Nat.succ n7) * n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n9 : Nat, (n5 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + ((Nat.succ n7) * n8))))))))) ∧ ((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)))))))) → ((((n3 = 0) → (n4 = 0)) ∧ ((∃ n5 : Nat, (((Nat.succ 0) + n5) = n3)) → (∃ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = n3)) ∧ (((n3 * n4) + n5) = n2))))) → ((n3 * n4) = n2)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n4) + n10) = n2)) → ((∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n2)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n10) + n17) = (Nat.succ ((Nat.succ n2) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n2) * n16))) + n10)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n4))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n11) + n17) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n16))) + n11)))))))) ∧ ((((n11 = 0) → (n12 = 0)) ∧ ((∃ n15 : Nat, (((Nat.succ 0) + n15) = n11)) → (∃ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = n11)) ∧ (((n11 * n12) + n15) = n10))))) ∧ ((((∃ n15 : Nat, (((Nat.succ n3) + n15) = n4)) → (n13 = 0)) ∧ ((∃ n15 : Nat, ((n4 + n15) = n3)) → (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (∃ n18 : Nat, (((n4 + n15) = n3) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n3)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n16) + n21) = (Nat.succ ((Nat.succ n3) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n3) * n20))) + n16)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n4)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n17) + n21) = (Nat.succ ((Nat.succ n4) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n4) * n20))) + n17)))))))) ∧ ((∃ n19 : Nat, (∃ n20 : Nat, (((∃ n21 : Nat, (((Nat.succ (Nat.succ 0)) + n21) = (Nat.succ ((Nat.succ 0) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ 0) * n20))) + (Nat.succ 0))))) ∧ ((∀ n21 : Nat, (∀ n22 : Nat, ((∃ n23 : Nat, (((Nat.succ n21) + n23) = n15)) → (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n21) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ n21) * n20))) + n22)))) → ((∃ n23 : Nat, (((Nat.succ ((Nat.succ n21) * n22)) + n23) = (Nat.succ ((Nat.succ (Nat.succ n21)) * n20)))) ∧ (∃ n23 : Nat, (n19 = ((n23 * (Nat.succ ((Nat.succ (Nat.succ n21)) * n20))) + ((Nat.succ n21) * n22))))))))) ∧ ((∃ n21 : Nat, (((Nat.succ n18) + n21) = (Nat.succ ((Nat.succ n15) * n20)))) ∧ (∃ n21 : Nat, (n19 = ((n21 * (Nat.succ ((Nat.succ n15) * n20))) + n18)))))))) ∧ (((n17 * n18) * n13) = n16))))))))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n5 = ((n12 * n13) * n14)))))))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n2)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n6) + n12) = (Nat.succ ((Nat.succ n2) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n2) * n11))) + n6)))))))) → ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n4))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n11))) + n7)))))))) → ((((∃ n10 : Nat, (((Nat.succ n3) + n10) = n4)) → (n8 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n3) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n3)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n3) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n3) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n8) = n11))))))))))) → (((∃ n10 : Nat, (((Nat.succ n9) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n9)))) → ((n5 * n7) = ((n6 * n8) * n9))))))))))))))))))) :=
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
