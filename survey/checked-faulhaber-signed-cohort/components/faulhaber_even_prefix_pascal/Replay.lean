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
  peanis_table% "v n6
s 0
s 1
v n0
+ 2 3
v n5
s 5
= 4 6
bot
imp 7 8
all 9
imp 10 8
z
= 3 12
imp 11 13
+ 6 3
= 15 1
imp 16 8
all 17
imp 18 8
v n8
s 20
v n3
+ 21 22
v n9
s 24
= 23 25
s 12
s 27
+ 28 3
v n1
* 27 30
s 31
= 29 32
imp 33 8
all 34
imp 35 8
v n2
* 3 32
+ 38 27
= 37 39
imp 40 8
all 41
imp 42 8
imp 43 8
imp 36 44
imp 45 8
s 37
+ 47 3
v n14
s 49
= 48 50
imp 51 8
all 52
imp 53 8
s 30
+ 55 3
* 47 22
s 57
= 56 58
imp 59 8
all 60
imp 61 8
v n4
* 3 58
+ 64 30
= 63 65
imp 66 8
all 67
imp 68 8
imp 69 8
imp 62 70
imp 71 8
* 47 30
s 73
+ 74 3
s 47
* 76 22
s 77
= 75 78
imp 79 8
all 80
imp 81 8
* 3 78
+ 83 73
= 63 84
imp 85 8
all 86
imp 87 8
imp 88 8
imp 82 89
imp 90 8
imp 72 91
imp 54 92
all 93
all 94
v n12
s 96
s 97
* 98 30
s 99
= 15 100
imp 101 8
all 102
imp 103 8
* 3 100
+ 105 5
= 37 106
imp 107 8
all 108
imp 109 8
imp 110 8
imp 104 111
imp 112 8
imp 113 8
imp 95 114
imp 115 8
imp 116 8
imp 46 117
imp 118 8
imp 119 8
all 120
imp 121 8
imp 122 8
all 123
imp 124 8
v n13
s 126
= 48 127
imp 128 8
all 129
imp 130 8
imp 131 92
all 132
all 133
s 63
+ 135 3
v n11
s 137
s 138
* 139 30
s 140
= 136 141
imp 142 8
all 143
imp 144 8
* 3 141
+ 146 63
= 37 147
imp 148 8
all 149
imp 150 8
imp 151 8
imp 145 152
imp 153 8
imp 154 8
imp 134 155
imp 156 8
imp 157 8
imp 46 158
imp 159 8
imp 160 8
all 161
imp 162 8
imp 163 8
all 164
imp 165 8
= 48 20
imp 167 8
all 168
imp 169 8
imp 170 92
all 171
all 172
s 22
+ 174 3
* 1 30
s 176
= 175 177
imp 178 8
all 179
imp 180 8
* 3 177
+ 182 22
= 37 183
imp 184 8
all 185
imp 186 8
imp 187 8
imp 181 188
imp 189 8
imp 190 8
imp 173 191
imp 192 8
imp 193 8
imp 46 194
imp 195 8
imp 196 8
all 197
imp 198 8
imp 199 8
all 200
imp 201 8
* 30 3
* 203 63
= 204 37
imp 205 8
imp 202 206
imp 207 8
imp 208 8
imp 166 209
imp 210 8
imp 211 8
imp 125 212
imp 213 8
imp 214 8
imp 26 215
imp 216 8
imp 217 8
all 218
imp 219 8
imp 220 8
all 221
imp 222 8
imp 223 8
all 224
imp 225 8
imp 226 8
all 227
imp 228 8
imp 19 229
imp 230 8
imp 14 231
imp 232 8
+ 3 3
= 6 234
imp 235 8
all 236
imp 237 8
= 22 3
imp 238 239
imp 238 8
= 22 12
imp 241 242
imp 243 8
imp 240 244
imp 245 8
imp 246 8
imp 233 247
imp 248 8
imp 249 8
all 250
imp 251 8
+ 1 3
= 253 6
imp 254 8
all 255
imp 256 8
imp 257 13
= 15 0
imp 259 8
all 260
imp 261 8
= 23 24
= 48 49
imp 264 8
all 265
imp 266 8
imp 267 92
all 268
all 269
* 97 30
s 271
= 15 272
imp 273 8
all 274
imp 275 8
* 3 272
+ 277 5
= 37 278
imp 279 8
all 280
imp 281 8
imp 282 8
imp 276 283
imp 284 8
imp 285 8
imp 270 286
imp 287 8
imp 288 8
imp 46 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 294 8
all 295
imp 296 8
imp 297 212
imp 298 8
imp 299 8
imp 263 300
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
imp 311 8
all 312
imp 313 8
imp 262 314
imp 315 8
imp 258 316
imp 317 8
= 37 3
imp 238 319
= 37 12
imp 241 321
imp 322 8
imp 320 323
imp 324 8
imp 325 8
imp 318 326
imp 327 8
imp 328 8
all 329
imp 330 8
= 253 5
imp 332 8
all 333
imp 334 8
imp 335 13
+ 5 3
= 337 0
imp 338 8
all 339
imp 340 8
+ 20 22
= 342 24
= 48 126
imp 344 8
all 345
imp 346 8
imp 347 92
all 348
all 349
* 138 30
s 351
= 136 352
imp 353 8
all 354
imp 355 8
* 3 352
+ 357 63
= 37 358
imp 359 8
all 360
imp 361 8
imp 362 8
imp 356 363
imp 364 8
imp 365 8
imp 350 366
imp 367 8
imp 368 8
imp 46 369
imp 370 8
imp 371 8
all 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 377 209
imp 378 8
imp 379 8
imp 297 380
imp 381 8
imp 382 8
imp 343 383
imp 384 8
imp 385 8
all 386
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
all 392
imp 393 8
imp 394 8
all 395
imp 396 8
imp 341 397
imp 398 8
imp 336 399
imp 400 8
= 5 234
imp 402 8
all 403
imp 404 8
imp 405 8
= 30 3
imp 406 407
= 30 12
imp 405 409
imp 410 8
imp 408 411
imp 412 8
imp 413 8
imp 401 414
imp 415 8
imp 416 8
all 417
imp 418 8
+ 30 3
= 37 420
imp 419 421
imp 331 422
imp 252 423
all 424
all 425
all 426
all 427
all 428
+ 27 3
= 430 32
imp 431 8
all 432
imp 433 8
+ 38 12
= 37 435
imp 436 8
all 437
imp 438 8
imp 439 8
imp 434 440
imp 441 8
* 2 30
s 443
= 15 444
imp 445 8
all 446
imp 447 8
* 3 444
+ 449 5
= 37 450
imp 451 8
all 452
imp 453 8
imp 454 8
imp 448 455
imp 456 8
v n7
s 458
= 56 459
imp 460 8
all 461
imp 462 8
* 174 63
s 464
= 48 465
imp 466 8
all 467
imp 468 8
* 3 465
+ 470 37
= 5 471
imp 472 8
all 473
imp 474 8
imp 475 8
imp 469 476
imp 477 8
+ 139 3
= 479 63
imp 480 8
all 481
imp 482 8
imp 483 13
+ 63 3
= 485 138
imp 486 8
all 487
imp 488 8
+ 458 22
= 490 50
v n19
s 492
= 48 493
imp 494 8
all 495
imp 496 8
imp 497 92
all 498
all 499
v n17
s 501
s 502
* 503 30
s 504
= 15 505
imp 506 8
all 507
imp 508 8
* 3 505
+ 510 5
= 37 511
imp 512 8
all 513
imp 514 8
imp 515 8
imp 509 516
imp 517 8
imp 518 8
imp 500 519
imp 520 8
imp 521 8
imp 46 522
imp 523 8
imp 524 8
all 525
imp 526 8
imp 527 8
all 528
imp 529 8
= 48 96
imp 531 8
all 532
imp 533 8
imp 534 92
all 535
all 536
v n10
s 538
* 539 30
s 540
= 136 541
imp 542 8
all 543
imp 544 8
* 3 541
+ 546 63
= 37 547
imp 548 8
all 549
imp 550 8
imp 551 8
imp 545 552
imp 553 8
imp 554 8
imp 537 555
imp 556 8
imp 557 8
imp 46 558
imp 559 8
imp 560 8
all 561
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 209
imp 567 8
imp 568 8
imp 530 569
imp 570 8
imp 571 8
imp 491 572
imp 573 8
imp 574 8
all 575
imp 576 8
imp 577 8
all 578
imp 579 8
imp 580 8
all 581
imp 582 8
imp 583 8
all 584
imp 585 8
imp 489 586
imp 587 8
imp 484 588
imp 589 8
= 63 234
imp 591 8
all 592
imp 593 8
imp 594 407
imp 594 8
imp 596 409
imp 597 8
imp 595 598
imp 599 8
imp 600 8
imp 590 601
imp 602 8
imp 603 8
all 604
imp 605 8
+ 37 30
s 607
+ 608 3
s 174
* 610 63
s 611
= 609 612
imp 613 8
all 614
imp 615 8
* 3 612
+ 617 607
= 5 618
imp 619 8
all 620
imp 621 8
imp 622 8
imp 616 623
imp 624 8
imp 625 8
imp 606 626
imp 627 8
imp 628 8
imp 478 629
imp 630 8
imp 631 8
all 632
imp 633 8
imp 634 8
all 635
imp 636 8
imp 463 637
all 638
imp 639 8
imp 457 640
imp 641 8
imp 642 8
imp 442 643
imp 644 8
imp 645 8
all 646
imp 647 8
imp 648 8
all 649
imp 650 8
= 136 444
imp 652 8
all 653
imp 654 8
+ 449 63
= 37 656
imp 657 8
all 658
imp 659 8
imp 660 8
imp 655 661
imp 662 8
+ 138 3
= 664 63
imp 665 8
all 666
imp 667 8
imp 668 13
= 485 137
imp 670 8
all 671
imp 672 8
= 490 49
= 48 492
imp 675 8
all 676
imp 677 8
imp 678 92
all 679
all 680
* 502 30
s 682
= 15 683
imp 684 8
all 685
imp 686 8
* 3 683
+ 688 5
= 37 689
imp 690 8
all 691
imp 692 8
imp 693 8
imp 687 694
imp 695 8
imp 696 8
imp 681 697
imp 698 8
imp 699 8
imp 46 700
imp 701 8
imp 702 8
all 703
imp 704 8
imp 705 8
all 706
imp 707 8
imp 708 569
imp 709 8
imp 710 8
imp 674 711
imp 712 8
imp 713 8
all 714
imp 715 8
imp 716 8
all 717
imp 718 8
imp 719 8
all 720
imp 721 8
imp 722 8
all 723
imp 724 8
imp 673 725
imp 726 8
imp 669 727
imp 728 8
imp 729 601
imp 730 8
imp 731 8
all 732
imp 733 8
imp 734 626
imp 735 8
imp 736 8
imp 478 737
imp 738 8
imp 739 8
all 740
imp 741 8
imp 742 8
all 743
imp 744 8
imp 463 745
all 746
imp 747 8
imp 663 748
imp 749 8
imp 750 8
imp 442 751
imp 752 8
imp 753 8
all 754
imp 755 8
imp 756 8
all 757
imp 758 8
= 56 458
imp 760 8
all 761
imp 762 8
imp 596 407
imp 594 409
imp 765 8
imp 764 766
imp 767 8
imp 768 8
imp 729 769
imp 770 8
imp 771 8
all 772
imp 773 8
imp 774 626
imp 775 8
imp 776 8
imp 478 777
imp 778 8
imp 779 8
all 780
imp 781 8
imp 782 8
all 783
imp 784 8
imp 763 785
all 786
imp 787 8
imp 190 788
imp 789 8
imp 790 8
imp 442 791
imp 792 8
imp 793 8
all 794
imp 795 8
imp 796 8
all 797
imp 798 8
imp 799 421
imp 759 800
imp 651 801
all 802
all 803
all 804
all 805
all 806
imp 429 807"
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
+ 51 1
* 51 5
s 357
= 356 358
imp 359 89
all 360
imp 361 89
* 1 358
+ 363 0
= 17 364
imp 365 89
all 366
imp 367 89
imp 368 89
imp 362 369
imp 370 89
+ 261 1
s 238
* 373 5
s 374
= 372 375
imp 376 89
all 377
imp 378 89
* 1 375
+ 380 112
= 17 381
imp 382 89
all 383
imp 384 89
imp 385 89
imp 379 386
imp 387 89
= 7 241
imp 389 89
all 390
imp 391 89
v n9
s 393
+ 394 1
= 395 127
imp 396 89
all 397
imp 398 89
imp 399 191
= 128 393
imp 401 89
all 402
imp 403 89
v n7
+ 405 112
v n12
= 406 407
s 51
+ 409 1
= 410 358
imp 411 89
all 412
imp 413 89
+ 363 51
= 17 415
imp 416 89
all 417
imp 418 89
imp 419 89
imp 414 420
imp 421 89
v n17
= 169 423
imp 424 89
all 425
imp 426 89
* 168 5
s 428
+ 429 1
s 168
* 431 112
s 432
= 430 433
imp 434 89
all 435
imp 436 89
* 1 433
+ 438 428
= 127 439
imp 440 89
all 441
imp 442 89
imp 443 89
imp 437 444
imp 445 89
imp 307 446
imp 427 447
all 448
all 449
+ 241 1
v n15
s 452
* 453 5
s 454
= 451 455
imp 456 89
all 457
imp 458 89
* 1 455
+ 460 240
= 17 461
imp 462 89
all 463
imp 464 89
imp 465 89
imp 459 466
imp 467 89
imp 468 89
imp 450 469
imp 470 89
imp 471 89
imp 422 472
imp 473 89
imp 474 89
all 475
imp 476 89
imp 477 89
all 478
imp 479 89
= 169 407
imp 481 89
all 482
imp 483 89
imp 484 447
all 485
all 486
v n10
s 488
* 489 5
s 490
= 239 491
imp 492 89
all 493
imp 494 89
* 1 491
+ 496 127
= 17 497
imp 498 89
all 499
imp 500 89
imp 501 89
imp 495 502
imp 503 89
imp 504 89
imp 487 505
imp 506 89
imp 507 89
imp 422 508
imp 509 89
imp 510 89
all 511
imp 512 89
imp 513 89
all 514
imp 515 89
v n8
= 169 517
imp 518 89
all 519
imp 520 89
imp 521 447
all 522
all 523
v n6
s 525
* 526 5
s 527
= 372 528
imp 529 89
all 530
imp 531 89
* 1 528
+ 533 112
= 17 534
imp 535 89
all 536
imp 537 89
imp 538 89
imp 532 539
imp 540 89
imp 541 89
imp 524 542
imp 543 89
imp 544 89
imp 422 545
imp 546 89
imp 547 89
all 548
imp 549 89
imp 550 89
all 551
imp 552 89
* 59 127
= 554 17
imp 555 89
imp 553 556
imp 557 89
imp 558 89
imp 516 559
imp 560 89
imp 561 89
imp 480 562
imp 563 89
imp 564 89
imp 408 565
imp 566 89
imp 567 89
all 568
imp 569 89
imp 570 89
all 571
imp 572 89
imp 573 89
all 574
imp 575 89
imp 576 89
all 577
imp 578 89
imp 404 579
imp 580 89
imp 400 581
imp 582 89
+ 1 1
= 127 584
imp 585 89
all 586
imp 587 89
imp 588 104
imp 588 89
= 5 0
imp 590 591
imp 592 89
imp 589 593
imp 594 89
imp 595 89
imp 583 596
imp 597 89
imp 598 89
all 599
imp 600 89
s 18
+ 602 1
s 261
* 604 127
s 605
= 603 606
imp 607 89
all 608
imp 609 89
* 1 606
+ 611 18
= 240 612
imp 613 89
all 614
imp 615 89
imp 616 89
imp 610 617
imp 618 89
imp 619 89
imp 601 620
imp 621 89
imp 622 89
imp 336 623
imp 624 89
imp 625 89
all 626
imp 627 89
imp 628 89
all 629
imp 630 89
imp 392 631
all 632
imp 633 89
imp 388 634
imp 635 89
imp 636 89
imp 371 637
imp 638 89
imp 639 89
all 640
imp 641 89
imp 642 89
all 643
imp 644 89
= 239 528
imp 646 89
all 647
imp 648 89
+ 533 127
= 17 650
imp 651 89
all 652
imp 653 89
imp 654 89
imp 649 655
imp 656 89
= 7 405
imp 658 89
all 659
imp 660 89
v n11
s 662
+ 663 1
= 664 127
imp 665 89
all 666
imp 667 89
imp 668 191
= 128 662
imp 670 89
all 671
imp 672 89
v n14
= 406 674
v n19
= 169 676
imp 677 89
all 678
imp 679 89
imp 680 447
all 681
all 682
s 423
* 684 5
s 685
= 451 686
imp 687 89
all 688
imp 689 89
* 1 686
+ 691 240
= 17 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 690 697
imp 698 89
imp 699 89
imp 683 700
imp 701 89
imp 702 89
imp 422 703
imp 704 89
imp 705 89
all 706
imp 707 89
imp 708 89
all 709
imp 710 89
imp 711 562
imp 712 89
imp 713 89
imp 675 714
imp 715 89
imp 716 89
all 717
imp 718 89
imp 719 89
all 720
imp 721 89
imp 722 89
all 723
imp 724 89
imp 725 89
all 726
imp 727 89
imp 673 728
imp 729 89
imp 669 730
imp 731 89
imp 732 596
imp 733 89
imp 734 89
all 735
imp 736 89
imp 737 620
imp 738 89
imp 739 89
imp 336 740
imp 741 89
imp 742 89
all 743
imp 744 89
imp 745 89
all 746
imp 747 89
imp 661 748
all 749
imp 750 89
imp 657 751
imp 752 89
imp 753 89
imp 371 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 89
all 760
imp 761 89
+ 526 1
= 763 240
imp 764 89
all 765
imp 766 89
imp 767 191
+ 240 1
= 769 525
imp 770 89
all 771
imp 772 89
+ 517 112
= 774 393
= 169 674
imp 776 89
all 777
imp 778 89
imp 779 447
all 780
all 781
s 407
* 783 5
s 784
= 451 785
imp 786 89
all 787
imp 788 89
* 1 785
+ 790 240
= 17 791
imp 792 89
all 793
imp 794 89
imp 795 89
imp 789 796
imp 797 89
imp 798 89
imp 782 799
imp 800 89
imp 801 89
imp 422 802
imp 803 89
imp 804 89
all 805
imp 806 89
imp 807 89
all 808
imp 809 89
v n13
= 169 811
imp 812 89
all 813
imp 814 89
imp 815 447
all 816
all 817
* 663 5
s 819
= 239 820
imp 821 89
all 822
imp 823 89
* 1 820
+ 825 127
= 17 826
imp 827 89
all 828
imp 829 89
imp 830 89
imp 824 831
imp 832 89
imp 833 89
imp 818 834
imp 835 89
imp 836 89
imp 422 837
imp 838 89
imp 839 89
all 840
imp 841 89
imp 842 89
all 843
imp 844 89
imp 845 559
imp 846 89
imp 847 89
imp 810 848
imp 849 89
imp 850 89
imp 775 851
imp 852 89
imp 853 89
all 854
imp 855 89
imp 856 89
all 857
imp 858 89
imp 859 89
all 860
imp 861 89
imp 862 89
all 863
imp 864 89
imp 773 865
imp 866 89
imp 768 867
imp 868 89
= 240 584
imp 870 89
all 871
imp 872 89
imp 873 104
imp 873 89
imp 875 591
imp 876 89
imp 874 877
imp 878 89
imp 879 89
imp 869 880
imp 881 89
imp 882 89
all 883
imp 884 89
= 17 8
imp 886 89
imp 885 887
imp 888 89
imp 889 89
imp 762 890
imp 891 89
imp 892 89
all 893
imp 894 89
imp 895 89
all 896
imp 897 89
imp 645 898
all 899
all 900
all 901
= 372 358
imp 903 89
all 904
imp 905 89
+ 363 112
= 17 907
imp 908 89
all 909
imp 910 89
imp 911 89
imp 906 912
imp 913 89
= 7 0
imp 915 89
all 916
imp 917 89
s 517
+ 919 1
= 920 127
imp 921 89
all 922
imp 923 89
imp 924 191
= 128 517
imp 926 89
all 927
imp 928 89
= 406 662
v n16
= 169 931
imp 932 89
all 933
imp 934 89
imp 935 447
all 936
all 937
s 674
* 939 5
s 940
= 451 941
imp 942 89
all 943
imp 944 89
* 1 941
+ 946 240
= 17 947
imp 948 89
all 949
imp 950 89
imp 951 89
imp 945 952
imp 953 89
imp 954 89
imp 938 955
imp 956 89
imp 957 89
imp 422 958
imp 959 89
imp 960 89
all 961
imp 962 89
imp 963 89
all 964
imp 965 89
imp 966 562
imp 967 89
imp 968 89
imp 930 969
imp 970 89
imp 971 89
all 972
imp 973 89
imp 974 89
all 975
imp 976 89
imp 977 89
all 978
imp 979 89
imp 980 89
all 981
imp 982 89
imp 929 983
imp 984 89
imp 925 985
imp 986 89
imp 987 596
imp 988 89
imp 989 89
all 990
imp 991 89
imp 992 620
imp 993 89
imp 994 89
imp 336 995
imp 996 89
imp 997 89
all 998
imp 999 89
imp 1000 89
all 1001
imp 1002 89
imp 918 1003
all 1004
imp 1005 89
imp 914 1006
imp 1007 89
imp 1008 89
imp 371 1009
imp 1010 89
imp 1011 89
all 1012
imp 1013 89
imp 1014 89
all 1015
imp 1016 89
imp 1017 191
all 1018
all 1019
imp 186 89
imp 1021 204
all 1022
all 1023
= 169 0
imp 1025 89
all 1026
imp 1027 89
imp 1028 447
all 1029
all 1030
imp 422 89
imp 1031 1032
imp 1033 89
imp 1034 89
imp 422 1035
imp 1036 89
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
all 1041
imp 1042 89
= 356 6
imp 1044 89
all 1045
imp 1046 89
all 1047
= 356 17
imp 1049 89
all 1050
imp 1051 89
= 356 5
imp 1053 89
all 1054
imp 1055 89
= 356 69
imp 1057 89
all 1058
imp 1059 89
imp 1056 1060
imp 1052 1061
all 1062
all 1063
* 112 1
= 1065 17
imp 1066 89
all 1067
imp 1068 89
= 1065 69
imp 1070 89
all 1071
imp 1072 89
imp 1069 1073
all 1074
all 1075
all 1076
imp 173 108
all 1078
all 1079
= 25 69
imp 1081 89
all 1082
imp 1083 89
imp 1056 1084
all 1085
all 1086
= 8 112
imp 1088 89
all 1089
imp 1090 89
= 59 17
imp 1092 89
all 1093
imp 1094 89
imp 1091 1095
imp 1056 1096
all 1097
imp 121 89
imp 1098 1099
imp 1100 89
imp 1101 89
imp 1056 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
all 1107
all 1108
= 279 17
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
imp 278 1114
imp 1115 89
imp 1116 89
all 1117
imp 1118 89
all 1119
all 1120
imp 316 307
all 1122
all 1123
all 1124
all 1125
imp 307 89
all 1127
imp 1128 89
all 1129
all 1130
all 1131
imp 1056 197
all 1133
* 5 5
* 5 1135
s 1136
= 58 1137
imp 1138 89
all 1139
imp 1140 89
imp 1056 1141
all 1142
* 112 17
* 1144 59
* 148 70
= 1145 1146
all 1147
all 1148
all 1149
all 1150
= 356 127
imp 1152 89
all 1153
imp 1154 89
= 8 127
imp 1156 89
all 1157
imp 1158 89
= 59 240
imp 1160 89
all 1161
imp 1162 89
imp 1159 1163
imp 1056 1164
all 1165
= 25 112
imp 1167 89
all 1168
imp 1169 89
* 168 240
s 1171
* 1172 5
* 261 240
s 1174
* 1175 1
s 1176
= 1173 1177
imp 1178 89
all 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
imp 234 1184
imp 1170 1185
imp 1166 1186
imp 1155 1187
all 1188
all 1189
all 1190
all 1191
s 70
* 5 1193
+ 1194 1
* 17 1195
s 1196
s 69
* 1198 1193
= 1197 1199
all 1200
all 1201
all 1202
= 59 112
imp 1204 89
all 1205
imp 1206 89
imp 204 1207
imp 1056 1208
all 1209
= 7 112
imp 1211 89
all 1212
imp 1213 89
* 6 127
s 1215
* 1216 1
* 323 17
s 1218
= 1217 1219
imp 1220 89
all 1221
imp 1222 89
imp 1214 1223
all 1224
imp 1225 89
all 1226
imp 1227 89
imp 1210 1228
imp 1052 1229
all 1230
all 1231
s 266
+ 1144 5
* 1233 1234
+ 17 1235
* 1 1234
+ 1237 17
* 1238 261
+ 1239 5
= 1236 1240
all 1241
all 1242
all 1243
all 1244
* 323 1
= 1246 5
imp 1247 89
all 1248
imp 1249 89
+ 240 5
= 1251 329
imp 1252 89
all 1253
imp 1254 89
imp 1255 89
imp 327 1256
imp 1257 89
imp 1250 1258
imp 336 1259
all 1260
all 1261
all 1262
all 1263
all 1264
= 356 112
imp 1266 89
all 1267
imp 1268 89
= 59 127
imp 1270 89
all 1271
imp 1272 89
imp 1091 1273
imp 1056 1274
all 1275
= 5 329
imp 1277 89
all 1278
imp 1279 89
imp 1280 89
imp 327 1281
imp 1282 89
= 169 240
imp 1284 89
all 1285
imp 1286 89
* 168 525
s 1288
= 7 1289
imp 1290 89
all 1291
imp 1292 89
* 1 1289
+ 1294 5
= 405 1295
imp 1296 89
all 1297
imp 1298 89
imp 1299 89
imp 1293 1300
imp 1301 89
= 112 1295
imp 1303 89
all 1304
imp 1305 89
imp 1306 89
imp 1293 1307
imp 1308 89
imp 1302 1309
imp 1287 1310
all 1311
all 1312
imp 1313 89
imp 1283 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1091 1319
imp 1276 1320
imp 1269 1321
all 1322
all 1323
all 1324
all 1325
imp 307 1159
all 1327
all 1328
all 1329
all 1330
= 128 5
imp 1332 89
all 1333
imp 1334 89
* 168 127
s 1336
= 7 1337
imp 1338 89
all 1339
imp 1340 89
* 1 1337
+ 1342 5
= 112 1343
imp 1344 89
all 1345
imp 1346 89
imp 1347 89
imp 1341 1348
imp 1349 89
imp 1302 1350
imp 1287 1351
all 1352
all 1353
imp 1354 89
all 1355
imp 1356 89
imp 1335 1357
imp 1098 1358
imp 1056 1359
all 1360
all 1361
all 1362
all 1363
s 246
= 372 1365
imp 1366 89
all 1367
imp 1368 89
* 1 1365
+ 1370 112
= 17 1371
imp 1372 89
all 1373
imp 1374 89
imp 1375 89
imp 1369 1376
imp 1377 89
= 169 525
imp 1379 89
all 1380
imp 1381 89
* 168 405
s 1383
= 7 1384
imp 1385 89
all 1386
imp 1387 89
* 1 1384
+ 1389 5
= 517 1390
imp 1391 89
all 1392
imp 1393 89
imp 1394 89
imp 1388 1395
imp 1396 89
imp 1397 307
imp 1382 1398
all 1399
all 1400
imp 1401 89
imp 1378 1402
imp 1403 89
imp 1404 89
all 1405
imp 1406 89
imp 1407 89
all 1408
imp 1409 89
all 1410
all 1411
all 1412
all 1413
* 168 517
s 1415
= 7 1416
imp 1417 89
all 1418
imp 1419 89
* 1 1416
+ 1421 5
= 393 1422
imp 1423 89
all 1424
imp 1425 89
imp 1426 89
imp 1420 1427
imp 1428 89
imp 1429 1302
imp 1287 1430
all 1431
all 1432
= 169 112
imp 1434 89
all 1435
imp 1436 89
= 240 1343
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1341 1442
imp 1443 89
imp 1444 1302
imp 1437 1445
imp 1433 1446
all 1447
all 1448
all 1449
all 1450
all 1451
all 1452
all 1453
imp 1382 447
all 1455
all 1456
imp 1378 89
imp 1457 1458
imp 1459 89
imp 1460 89
imp 422 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
= 169 526
imp 1470 89
all 1471
imp 1472 89
imp 1473 447
all 1474
all 1475
* 238 112
s 1477
+ 1478 1
= 1479 375
imp 1480 89
all 1481
imp 1482 89
+ 380 1477
= 17 1484
imp 1485 89
all 1486
imp 1487 89
imp 1488 89
imp 1483 1489
imp 1490 89
imp 1491 89
imp 1476 1492
imp 1493 89
imp 1494 89
imp 422 1495
imp 1496 89
imp 1497 89
all 1498
imp 1499 89
imp 1500 89
all 1501
imp 1502 89
imp 1469 1503
all 1504
all 1505
imp 1469 89
all 1507
imp 1508 89
all 1509
imp 914 89
imp 1031 1511
imp 1512 89
imp 1513 89
imp 422 1514
imp 1515 89
imp 1516 89
all 1517
imp 1518 89
imp 1519 89
all 1520
imp 1521 89
= 1 51
imp 1522 1523
all 1524
imp 388 89
imp 1476 1526
imp 1527 89
imp 1528 89
imp 422 1529
imp 1530 89
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
all 1535
imp 1536 89
= 169 405
imp 1538 89
all 1539
imp 1540 89
imp 1541 447
all 1542
all 1543
* 241 5
s 1545
= 372 1546
imp 1547 89
all 1548
imp 1549 89
* 1 1546
+ 1551 112
= 17 1552
imp 1553 89
all 1554
imp 1555 89
imp 1556 89
imp 1550 1557
imp 1558 89
imp 1559 89
imp 1544 1560
imp 1561 89
imp 1562 89
imp 422 1563
imp 1564 89
imp 1565 89
all 1566
imp 1567 89
imp 1568 89
all 1569
imp 1570 89
* 168 1
= 5 1572
imp 1573 89
imp 1571 1574
imp 1575 89
imp 1576 89
all 1577
imp 1578 89
imp 1537 1579
all 1580
all 1581
imp 1469 1056
all 1583
all 1584
= 239 1546
imp 1586 89
all 1587
imp 1588 89
+ 1551 127
= 17 1590
imp 1591 89
all 1592
imp 1593 89
imp 1594 89
imp 1589 1595
imp 1596 89
imp 1597 89
imp 1544 1598
imp 1599 89
imp 1600 89
imp 422 1601
imp 1602 89
imp 1603 89
all 1604
imp 1605 89
imp 1606 89
all 1607
imp 1608 89
imp 1571 104
imp 1609 1610
all 1611
all 1612
all 1613
s 405
+ 1615 1
= 1616 525
imp 1617 89
all 1618
imp 1619 89
= 127 0
imp 1620 1621
+ 525 1
= 1623 405
imp 1624 89
all 1625
imp 1626 89
+ 393 112
= 1628 488
= 169 452
imp 1630 89
all 1631
imp 1632 89
imp 1633 447
all 1634
all 1635
s 811
* 1637 5
s 1638
= 451 1639
imp 1640 89
all 1641
imp 1642 89
* 1 1639
+ 1644 240
= 17 1645
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
imp 1643 1650
imp 1651 89
imp 1652 89
imp 1636 1653
imp 1654 89
imp 1655 89
imp 422 1656
imp 1657 89
imp 1658 89
all 1659
imp 1660 89
imp 1661 89
all 1662
imp 1663 89
= 239 785
imp 1665 89
all 1666
imp 1667 89
+ 790 127
= 17 1669
imp 1670 89
all 1671
imp 1672 89
imp 1673 89
imp 1668 1674
imp 1675 89
imp 1676 89
imp 782 1677
imp 1678 89
imp 1679 89
imp 422 1680
imp 1681 89
imp 1682 89
all 1683
imp 1684 89
imp 1685 89
all 1686
imp 1687 89
* 59 517
= 1689 17
imp 1690 89
imp 553 1691
imp 1692 89
imp 1693 89
imp 1688 1694
imp 1695 89
imp 1696 89
imp 1664 1697
imp 1698 89
imp 1699 89
imp 1629 1700
imp 1701 89
imp 1702 89
all 1703
imp 1704 89
imp 1705 89
all 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
imp 1627 1714
imp 1715 89
imp 1622 1716
imp 1717 89
+ 240 112
= 1719 525
= 169 662
imp 1721 89
all 1722
imp 1723 89
imp 1724 447
all 1725
all 1726
* 394 5
s 1728
= 451 1729
imp 1730 89
all 1731
imp 1732 89
* 1 1729
+ 1734 240
= 17 1735
imp 1736 89
all 1737
imp 1738 89
imp 1739 89
imp 1733 1740
imp 1741 89
imp 1742 89
imp 1727 1743
imp 1744 89
imp 1745 89
imp 422 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
= 169 488
imp 1755 89
all 1756
imp 1757 89
imp 1758 447
all 1759
all 1760
* 919 5
s 1762
= 239 1763
imp 1764 89
all 1765
imp 1766 89
* 1 1763
+ 1768 127
= 17 1769
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
imp 1767 1774
imp 1775 89
imp 1776 89
imp 1761 1777
imp 1778 89
imp 1779 89
imp 422 1780
imp 1781 89
imp 1782 89
all 1783
imp 1784 89
imp 1785 89
all 1786
imp 1787 89
imp 553 555
imp 1788 1789
imp 1754 1790
imp 1720 1791
imp 1718 1792
all 1793
all 1794
all 1795
all 1796
all 1797
all 1798
all 1799
= 372 17
imp 1801 89
all 1802
imp 1803 89
imp 1804 191
imp 1788 559
imp 1806 89
imp 1807 89
imp 1754 1808
imp 1809 89
imp 1810 89
imp 1720 1811
imp 1812 89
imp 1813 89
all 1814
imp 1815 89
imp 1816 89
all 1817
imp 1818 89
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
all 1823
imp 1824 89
imp 1170 1825
imp 1826 89
imp 1805 1827
imp 1828 89
imp 1829 191
imp 1804 1830
all 1831
all 1832
all 1833
= 239 112
imp 1835 89
all 1836
imp 1837 89
imp 1838 591
= 113 127
imp 1840 89
all 1841
imp 1842 89
+ 525 112
= 1844 405
= 451 491
imp 1846 89
all 1847
imp 1848 89
+ 496 240
= 17 1850
imp 1851 89
all 1852
imp 1853 89
imp 1854 89
imp 1849 1855
imp 1856 89
imp 1857 89
imp 487 1858
imp 1859 89
imp 1860 89
imp 422 1861
imp 1862 89
imp 1863 89
all 1864
imp 1865 89
imp 1866 89
all 1867
imp 1868 89
= 239 1729
imp 1870 89
all 1871
imp 1872 89
+ 1734 127
= 17 1874
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
imp 1873 1879
imp 1880 89
imp 1881 89
imp 1727 1882
imp 1883 89
imp 1884 89
imp 422 1885
imp 1886 89
imp 1887 89
all 1888
imp 1889 89
imp 1890 89
all 1891
imp 1892 89
* 59 240
= 1894 17
imp 1895 89
imp 553 1896
imp 1897 89
imp 1898 89
imp 1893 1899
imp 1900 89
imp 1901 89
imp 1869 1902
imp 1903 89
imp 1904 89
imp 1845 1905
imp 1906 89
imp 1907 89
all 1908
imp 1909 89
imp 1910 89
all 1911
imp 1912 89
imp 1913 89
all 1914
imp 1915 89
imp 1916 89
all 1917
imp 1918 89
imp 1843 1919
imp 1920 89
imp 1839 1921
imp 1922 89
imp 1838 191
imp 1893 559
imp 1925 89
imp 1926 89
imp 1869 1927
imp 1928 89
imp 1929 89
imp 1845 1930
imp 1931 89
imp 1932 89
all 1933
imp 1934 89
imp 1935 89
all 1936
imp 1937 89
imp 1938 89
all 1939
imp 1940 89
imp 1941 89
all 1942
imp 1943 89
imp 1843 1944
imp 1945 89
imp 1924 1946
imp 1947 89
imp 1948 104
imp 1923 1949
all 1950
all 1951
all 1952
all 1953
imp 555 1718
imp 553 1955
imp 1788 1956
imp 1754 1957
imp 1720 1958
all 1959
all 1960
all 1961
all 1962
all 1963
all 1964
all 1965
= 51 0
imp 918 1967
+ 0 112
= 1969 127
= 169 393
imp 1971 89
all 1972
imp 1973 89
imp 1974 447
all 1975
all 1976
* 1615 5
s 1978
= 451 1979
imp 1980 89
all 1981
imp 1982 89
* 1 1979
+ 1984 240
= 17 1985
imp 1986 89
all 1987
imp 1988 89
imp 1989 89
imp 1983 1990
imp 1991 89
imp 1992 89
imp 1977 1993
imp 1994 89
imp 1995 89
imp 422 1996
imp 1997 89
imp 1998 89
all 1999
imp 2000 89
imp 2001 89
all 2002
imp 2003 89
= 239 358
imp 2005 89
all 2006
imp 2007 89
+ 363 127
= 17 2009
imp 2010 89
all 2011
imp 2012 89
imp 2013 89
imp 2008 2014
imp 2015 89
imp 2016 89
imp 1031 2017
imp 2018 89
imp 2019 89
imp 422 2020
imp 2021 89
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
all 2026
imp 2027 89
* 59 51
= 2029 17
imp 2030 89
imp 553 2031
imp 2032 89
imp 2033 89
imp 2028 2034
imp 2035 89
imp 2036 89
imp 2004 2037
imp 2038 89
imp 2039 89
imp 1970 2040
imp 2041 89
imp 2042 89
all 2043
imp 2044 89
imp 2045 89
all 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
imp 2051 89
all 2052
imp 2053 89
imp 97 2054
imp 2055 89
imp 1968 2056
imp 2057 89
all 2058
= 372 0
imp 2060 89
all 2061
imp 2062 89
imp 2063 191
= 2 112
imp 2065 89
all 2066
imp 2067 89
= 1969 525
imp 2028 559
imp 2070 89
imp 2071 89
imp 1754 2072
imp 2073 89
imp 2074 89
imp 2069 2075
imp 2076 89
imp 2077 89
all 2078
imp 2079 89
imp 2080 89
all 2081
imp 2082 89
imp 2083 89
all 2084
imp 2085 89
imp 2086 89
all 2087
imp 2088 89
imp 2068 2089
imp 2090 89
imp 2064 2091
imp 2092 89
= 0 584
imp 2094 89
all 2095
imp 2096 89
imp 2097 104
imp 2097 89
imp 2099 591
imp 2100 89
imp 2098 2101
imp 2102 89
imp 2103 89
imp 2093 2104
imp 2105 89
imp 2106 89
all 2107
imp 2108 89
imp 2109 1523
all 2110
all 2111
* 409 5
s 2113
= 372 2114
imp 2115 89
all 2116
imp 2117 89
* 1 2114
+ 2119 112
= 17 2120
imp 2121 89
all 2122
imp 2123 89
imp 2124 89
imp 2118 2125
imp 2126 89
= 7 51
imp 2128 89
all 2129
imp 2130 89
imp 2131 1003
all 2132
imp 2133 89
imp 2127 2134
imp 2135 89
imp 2136 89
imp 371 2137
imp 2138 89
imp 2139 89
all 2140
imp 2141 89
imp 2142 89
all 2143
imp 2144 89
imp 2145 1523
all 2146
all 2147
imp 590 104
imp 588 591
imp 2150 89
imp 2149 2151
imp 2152 89
imp 2153 89
imp 987 2154
imp 2155 89
imp 2156 89
all 2157
imp 2158 89
imp 2159 620
imp 2160 89
imp 2161 89
imp 336 2162
imp 2163 89
imp 2164 89
all 2165
imp 2166 89
imp 2167 89
all 2168
imp 2169 89
imp 918 2170
all 2171
imp 2172 89
imp 914 2173
imp 2174 89
imp 2175 89
imp 371 2176
imp 2177 89
imp 2178 89
all 2179
imp 2180 89
imp 2181 89
all 2182
imp 2183 89
imp 2184 191
all 2185
all 2186
imp 583 2154
imp 2188 89
imp 2189 89
all 2190
imp 2191 89
imp 2192 620
imp 2193 89
imp 2194 89
imp 336 2195
imp 2196 89
imp 2197 89
all 2198
imp 2199 89
imp 2200 89
all 2201
imp 2202 89
imp 392 2203
all 2204
imp 2205 89
imp 388 2206
imp 2207 89
imp 2208 89
imp 371 2209
imp 2210 89
imp 2211 89
all 2212
imp 2213 89
imp 2214 89
all 2215
imp 2216 89
imp 732 2154
imp 2218 89
imp 2219 89
all 2220
imp 2221 89
imp 2222 620
imp 2223 89
imp 2224 89
imp 336 2225
imp 2226 89
imp 2227 89
all 2228
imp 2229 89
imp 2230 89
all 2231
imp 2232 89
imp 661 2233
all 2234
imp 2235 89
imp 657 2236
imp 2237 89
imp 2238 89
imp 371 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 89
all 2245
imp 2246 89
imp 875 104
imp 873 591
imp 2249 89
imp 2248 2250
imp 2251 89
imp 2252 89
imp 869 2253
imp 2254 89
imp 2255 89
all 2256
imp 2257 89
imp 2258 887
imp 2259 89
imp 2260 89
imp 2247 2261
imp 2262 89
imp 2263 89
all 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2217 2269
all 2270
all 2271
all 2272
s 526
+ 2274 1
= 2275 241
imp 2276 89
all 2277
imp 2278 89
imp 2279 191
= 451 526
imp 2281 89
all 2282
imp 2283 89
+ 919 112
= 2285 394
= 169 939
imp 2287 89
all 2288
imp 2289 89
imp 2290 447
all 2291
all 2292
s 783
* 2294 5
s 2295
= 451 2296
imp 2297 89
all 2298
imp 2299 89
* 1 2296
+ 2301 240
= 17 2302
imp 2303 89
all 2304
imp 2305 89
imp 2306 89
imp 2300 2307
imp 2308 89
imp 2309 89
imp 2293 2310
imp 2311 89
imp 2312 89
imp 422 2313
imp 2314 89
imp 2315 89
all 2316
imp 2317 89
imp 2318 89
all 2319
imp 2320 89
= 169 1637
imp 2322 89
all 2323
imp 2324 89
imp 2325 447
all 2326
all 2327
s 663
* 2329 5
s 2330
= 239 2331
imp 2332 89
all 2333
imp 2334 89
* 1 2331
+ 2336 127
= 17 2337
imp 2338 89
all 2339
imp 2340 89
imp 2341 89
imp 2335 2342
imp 2343 89
imp 2344 89
imp 2328 2345
imp 2346 89
imp 2347 89
imp 422 2348
imp 2349 89
imp 2350 89
all 2351
imp 2352 89
imp 2353 89
all 2354
imp 2355 89
imp 2356 559
imp 2357 89
imp 2358 89
imp 2321 2359
imp 2360 89
imp 2361 89
imp 2286 2362
imp 2363 89
imp 2364 89
all 2365
imp 2366 89
imp 2367 89
all 2368
imp 2369 89
imp 2370 89
all 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2284 2376
imp 2377 89
imp 2280 2378
imp 2379 89
= 241 584
imp 2381 89
all 2382
imp 2383 89
= 112 1
imp 2384 2385
imp 2384 89
= 112 0
imp 2387 2388
imp 2389 89
imp 2386 2390
imp 2391 89
imp 2392 89
imp 2380 2393
imp 2394 89
imp 2395 89
all 2396
imp 2397 89
= 763 241
imp 2399 89
all 2400
imp 2401 89
imp 2402 191
= 451 525
imp 2404 89
all 2405
imp 2406 89
= 2285 393
imp 810 2359
imp 2409 89
imp 2410 89
imp 2408 2411
imp 2412 89
imp 2413 89
all 2414
imp 2415 89
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
all 2420
imp 2421 89
imp 2422 89
all 2423
imp 2424 89
imp 2407 2425
imp 2426 89
imp 2403 2427
imp 2428 89
= 17 1
imp 2384 2430
= 17 0
imp 2387 2432
imp 2433 89
imp 2431 2434
imp 2435 89
imp 2436 89
imp 2429 2437
imp 2438 89
imp 2439 89
all 2440
imp 2441 89
imp 2258 886
imp 2442 2443
imp 2398 2444
all 2445
all 2446
all 2447
all 2448
all 2449
imp 2450 2450
* 2274 5
s 2452
= 451 2453
imp 2454 89
all 2455
imp 2456 89
* 1 2453
+ 2458 240
= 17 2459
imp 2460 89
all 2461
imp 2462 89
imp 2463 89
imp 2457 2464
imp 2465 89
= 7 1615
imp 2467 89
all 2468
imp 2469 89
+ 2329 1
= 2471 127
imp 2472 89
all 2473
imp 2474 89
imp 2475 191
= 128 663
imp 2477 89
all 2478
imp 2479 89
= 406 939
s 676
= 169 2482
imp 2483 89
all 2484
imp 2485 89
imp 2486 447
all 2487
all 2488
s 684
* 2490 5
s 2491
= 451 2492
imp 2493 89
all 2494
imp 2495 89
* 1 2492
+ 2497 240
= 17 2498
imp 2499 89
all 2500
imp 2501 89
imp 2502 89
imp 2496 2503
imp 2504 89
imp 2505 89
imp 2489 2506
imp 2507 89
imp 2508 89
imp 422 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2514 89
all 2515
imp 2516 89
imp 2517 562
imp 2518 89
imp 2519 89
imp 2481 2520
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
imp 2480 2534
imp 2535 89
imp 2476 2536
imp 2537 89
imp 2538 596
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 620
imp 2544 89
imp 2545 89
imp 336 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2470 2554
all 2555
imp 2556 89
imp 2466 2557
imp 2558 89
imp 2559 89
imp 371 2560
imp 2561 89
imp 2562 89
all 2563
imp 2564 89
imp 2565 89
all 2566
imp 2567 89
= 239 2453
imp 2569 89
all 2570
imp 2571 89
+ 2458 127
= 17 2573
imp 2574 89
all 2575
imp 2576 89
imp 2577 89
imp 2572 2578
imp 2579 89
imp 2470 748
all 2581
imp 2582 89
imp 2580 2583
imp 2584 89
imp 2585 89
imp 371 2586
imp 2587 89
imp 2588 89
all 2589
imp 2590 89
imp 2591 89
all 2592
imp 2593 89
imp 541 2236
imp 2595 89
imp 2596 89
imp 371 2597
imp 2598 89
imp 2599 89
all 2600
imp 2601 89
imp 2602 89
all 2603
imp 2604 89
imp 2605 886
imp 2594 2606
imp 2568 2607
all 2608
all 2609
all 2610
s 2274
* 2612 5
s 2613
= 451 2614
imp 2615 89
all 2616
imp 2617 89
* 1 2614
+ 2619 240
= 17 2620
imp 2621 89
all 2622
imp 2623 89
imp 2624 89
imp 2618 2625
imp 2626 89
s 1615
= 7 2628
imp 2629 89
all 2630
imp 2631 89
imp 2632 2554
all 2633
imp 2634 89
imp 2627 2635
imp 2636 89
imp 2637 89
imp 371 2638
imp 2639 89
imp 2640 89
all 2641
imp 2642 89
imp 2643 89
all 2644
imp 2645 89
= 239 2614
imp 2647 89
all 2648
imp 2649 89
+ 2619 127
= 17 2651
imp 2652 89
all 2653
imp 2654 89
imp 2655 89
imp 2650 2656
imp 2657 89
imp 2632 748
all 2659
imp 2660 89
imp 2658 2661
imp 2662 89
imp 2663 89
imp 371 2664
imp 2665 89
imp 2666 89
all 2667
imp 2668 89
imp 2669 89
all 2670
imp 2671 89
= 372 2453
imp 2673 89
all 2674
imp 2675 89
+ 2458 112
= 17 2677
imp 2678 89
all 2679
imp 2680 89
imp 2681 89
imp 2676 2682
imp 2683 89
imp 2470 2233
all 2685
imp 2686 89
imp 2684 2687
imp 2688 89
imp 2689 89
imp 371 2690
imp 2691 89
imp 2692 89
all 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 886
imp 2672 2699
imp 2646 2700
all 2701
all 2702
all 2703
imp 2611 2704
all 2705
= 451 2114
imp 2707 89
all 2708
imp 2709 89
+ 2119 240
= 17 2711
imp 2712 89
all 2713
imp 2714 89
imp 2715 89
imp 2710 2716
imp 2717 89
s 489
+ 2719 1
= 2720 127
imp 2721 89
all 2722
imp 2723 89
imp 2724 191
= 128 489
imp 2726 89
all 2727
imp 2728 89
= 406 1637
v n18
s 2731
= 169 2732
imp 2733 89
all 2734
imp 2735 89
imp 2736 447
all 2737
all 2738
s 931
s 2740
* 2741 5
s 2742
= 451 2743
imp 2744 89
all 2745
imp 2746 89
* 1 2743
+ 2748 240
= 17 2749
imp 2750 89
all 2751
imp 2752 89
imp 2753 89
imp 2747 2754
imp 2755 89
imp 2756 89
imp 2739 2757
imp 2758 89
imp 2759 89
imp 422 2760
imp 2761 89
imp 2762 89
all 2763
imp 2764 89
imp 2765 89
all 2766
imp 2767 89
imp 2768 562
imp 2769 89
imp 2770 89
imp 2730 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
imp 2776 89
all 2777
imp 2778 89
imp 2779 89
all 2780
imp 2781 89
imp 2782 89
all 2783
imp 2784 89
imp 2729 2785
imp 2786 89
imp 2725 2787
imp 2788 89
imp 2789 596
imp 2790 89
imp 2791 89
all 2792
imp 2793 89
imp 2794 620
imp 2795 89
imp 2796 89
imp 336 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2802 89
all 2803
imp 2804 89
imp 2131 2805
all 2806
imp 2807 89
imp 2718 2808
imp 2809 89
imp 2810 89
imp 371 2811
imp 2812 89
imp 2813 89
all 2814
imp 2815 89
imp 2816 89
all 2817
imp 2818 89
= 239 2114
imp 2820 89
all 2821
imp 2822 89
+ 2119 127
= 17 2824
imp 2825 89
all 2826
imp 2827 89
imp 2828 89
imp 2823 2829
imp 2830 89
+ 489 1
= 2832 127
imp 2833 89
all 2834
imp 2835 89
imp 2836 191
= 128 488
imp 2838 89
all 2839
imp 2840 89
= 406 811
= 169 2731
imp 2843 89
all 2844
imp 2845 89
imp 2846 447
all 2847
all 2848
* 2740 5
s 2850
= 451 2851
imp 2852 89
all 2853
imp 2854 89
* 1 2851
+ 2856 240
= 17 2857
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
imp 2855 2862
imp 2863 89
imp 2864 89
imp 2849 2865
imp 2866 89
imp 2867 89
imp 422 2868
imp 2869 89
imp 2870 89
all 2871
imp 2872 89
imp 2873 89
all 2874
imp 2875 89
imp 2876 562
imp 2877 89
imp 2878 89
imp 2842 2879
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
imp 2890 89
all 2891
imp 2892 89
imp 2841 2893
imp 2894 89
imp 2837 2895
imp 2896 89
imp 2897 596
imp 2898 89
imp 2899 89
all 2900
imp 2901 89
imp 2902 620
imp 2903 89
imp 2904 89
imp 336 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2131 2913
all 2914
imp 2915 89
imp 2831 2916
imp 2917 89
imp 2918 89
imp 371 2919
imp 2920 89
imp 2921 89
all 2922
imp 2923 89
imp 2924 89
all 2925
imp 2926 89
imp 2897 2154
imp 2928 89
imp 2929 89
all 2930
imp 2931 89
imp 2932 620
imp 2933 89
imp 2934 89
imp 336 2935
imp 2936 89
imp 2937 89
all 2938
imp 2939 89
imp 2940 89
all 2941
imp 2942 89
imp 918 2943
all 2944
imp 2945 89
imp 914 2946
imp 2947 89
imp 2948 89
imp 371 2949
imp 2950 89
imp 2951 89
all 2952
imp 2953 89
imp 2954 89
all 2955
imp 2956 89
imp 2957 886
imp 2927 2958
imp 2819 2959
all 2960
all 2961
all 2962
ind 2611
= 51 13
= 1 17
imp 2131 748
all 2967
imp 2968 89
imp 2127 2969
imp 2970 89
imp 2971 89
imp 371 2972
imp 2973 89
imp 2974 89
all 2975
imp 2976 89
imp 2977 89
all 2978
imp 2979 89
imp 2980 1523
hyp
spec 2147 112 2982
spec 2981 5 2983
mp 2927 2984 2982
refl 5
law 2986
subst 2966 5 51 2985 2987
= 51 356
= 1 5
imp 918 2233
all 2991
imp 2992 89
imp 914 2993
imp 2994 89
imp 2995 89
imp 371 2996
imp 2997 89
imp 2998 89
all 2999
imp 3000 89
imp 3001 89
all 3002
imp 3003 89
imp 3004 191
spec 2186 112 2982
spec 3005 1 3006
mp 2957 3007 2982
refl 1
law 3009
subst 2990 1 0 3008 3010
+ 51 0
= 1 3012
add0 51
law 3014
refl 3012
law 3016
subst 3013 3012 51 3015 3017
subst 2989 0 1 3011 3018
subst 2965 51 5 2988 3019
imp 2131 2554
all 3021
imp 3022 89
imp 2127 3023
imp 3024 89
imp 3025 89
imp 371 3026
imp 3027 89
imp 3028 89
all 3029
imp 3030 89
imp 3031 89
all 3032
imp 3033 89
imp 3034 1523
spec 2147 261 2982
spec 3035 17 3036
mp 2819 3037 2982
subst 2385 51 8 3020 3038
intro 3039
intro 3040
intro 3041
gen 3042
gen 3043
gen 3044
mp 2963 2964 3045
s 919
* 3047 5
s 3048
= 239 3049
imp 3050 89
all 3051
imp 3052 89
* 1 3049
+ 3054 127
= 17 3055
imp 3056 89
all 3057
imp 3058 89
imp 3059 89
imp 3053 3060
imp 3061 89
= 7 394
imp 3063 89
all 3064
imp 3065 89
s 1637
+ 3067 1
= 3068 127
imp 3069 89
all 3070
imp 3071 89
imp 3072 191
= 128 1637
imp 3074 89
all 3075
imp 3076 89
= 406 2740
v n21
s 3079
= 169 3080
imp 3081 89
all 3082
imp 3083 89
imp 3084 447
all 3085
all 3086
s 2482
* 3088 5
s 3089
= 451 3090
imp 3091 89
all 3092
imp 3093 89
* 1 3090
+ 3095 240
= 17 3096
imp 3097 89
all 3098
imp 3099 89
imp 3100 89
imp 3094 3101
imp 3102 89
imp 3103 89
imp 3087 3104
imp 3105 89
imp 3106 89
imp 422 3107
imp 3108 89
imp 3109 89
all 3110
imp 3111 89
imp 3112 89
all 3113
imp 3114 89
imp 3115 562
imp 3116 89
imp 3117 89
imp 3078 3118
imp 3119 89
imp 3120 89
all 3121
imp 3122 89
imp 3123 89
all 3124
imp 3125 89
imp 3126 89
all 3127
imp 3128 89
imp 3129 89
all 3130
imp 3131 89
imp 3077 3132
imp 3133 89
imp 3073 3134
imp 3135 89
imp 3136 596
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 620
imp 3142 89
imp 3143 89
imp 336 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3066 3152
all 3153
imp 3154 89
imp 3062 3155
imp 3156 89
imp 3157 89
imp 371 3158
imp 3159 89
imp 3160 89
all 3161
imp 3162 89
imp 3163 89
all 3164
imp 3165 89
+ 3047 1
= 3167 1615
imp 3168 89
all 3169
imp 3170 89
imp 3171 191
= 1616 919
imp 3173 89
all 3174
imp 3175 89
+ 489 112
= 3177 663
= 169 2740
imp 3179 89
all 3180
imp 3181 89
imp 3182 447
all 3183
all 3184
s 939
* 3186 5
s 3187
= 451 3188
imp 3189 89
all 3190
imp 3191 89
* 1 3188
+ 3193 240
= 17 3194
imp 3195 89
all 3196
imp 3197 89
imp 3198 89
imp 3192 3199
imp 3200 89
imp 3201 89
imp 3185 3202
imp 3203 89
imp 3204 89
imp 422 3205
imp 3206 89
imp 3207 89
all 3208
imp 3209 89
imp 3210 89
all 3211
imp 3212 89
= 169 453
imp 3214 89
all 3215
imp 3216 89
imp 3217 447
all 3218
all 3219
* 3067 5
s 3221
= 239 3222
imp 3223 89
all 3224
imp 3225 89
* 1 3222
+ 3227 127
= 17 3228
imp 3229 89
all 3230
imp 3231 89
imp 3232 89
imp 3226 3233
imp 3234 89
imp 3235 89
imp 3220 3236
imp 3237 89
imp 3238 89
imp 422 3239
imp 3240 89
imp 3241 89
all 3242
imp 3243 89
imp 3244 89
all 3245
imp 3246 89
imp 3247 559
imp 3248 89
imp 3249 89
imp 3213 3250
imp 3251 89
imp 3252 89
imp 3178 3253
imp 3254 89
imp 3255 89
all 3256
imp 3257 89
imp 3258 89
all 3259
imp 3260 89
imp 3261 89
all 3262
imp 3263 89
imp 3264 89
all 3265
imp 3266 89
imp 3176 3267
imp 3268 89
imp 3172 3269
imp 3270 89
= 1615 584
imp 3272 89
all 3273
imp 3274 89
imp 3275 104
imp 3275 89
imp 3277 591
imp 3278 89
imp 3276 3279
imp 3280 89
imp 3281 89
imp 3271 3282
imp 3283 89
imp 3284 89
all 3285
imp 3286 89
= 127 8
imp 3288 89
imp 3287 3289
imp 3290 89
imp 3291 89
imp 3166 3292
imp 3293 89
imp 3294 89
all 3295
imp 3296 89
imp 3297 89
all 3298
s 2628
* 3300 5
s 3301
= 372 3302
imp 3303 89
all 3304
imp 3305 89
* 1 3302
+ 3307 112
= 17 3308
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
imp 3306 3313
imp 3314 89
= 7 3047
imp 3316 89
all 3317
imp 3318 89
+ 2294 1
= 3320 127
imp 3321 89
all 3322
imp 3323 89
imp 3324 191
= 128 783
imp 3326 89
all 3327
imp 3328 89
= 406 453
v n20
s 3331
= 169 3332
imp 3333 89
all 3334
imp 3335 89
imp 3336 447
all 3337
all 3338
s 2732
* 3340 5
s 3341
= 451 3342
imp 3343 89
all 3344
imp 3345 89
* 1 3342
+ 3347 240
= 17 3348
imp 3349 89
all 3350
imp 3351 89
imp 3352 89
imp 3346 3353
imp 3354 89
imp 3355 89
imp 3339 3356
imp 3357 89
imp 3358 89
imp 422 3359
imp 3360 89
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
all 3365
imp 3366 89
imp 3367 562
imp 3368 89
imp 3369 89
imp 3330 3370
imp 3371 89
imp 3372 89
all 3373
imp 3374 89
imp 3375 89
all 3376
imp 3377 89
imp 3378 89
all 3379
imp 3380 89
imp 3381 89
all 3382
imp 3383 89
imp 3329 3384
imp 3385 89
imp 3325 3386
imp 3387 89
imp 3388 596
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 620
imp 3394 89
imp 3395 89
imp 336 3396
imp 3397 89
imp 3398 89
all 3399
imp 3400 89
imp 3401 89
all 3402
imp 3403 89
imp 3319 3404
all 3405
imp 3406 89
imp 3315 3407
imp 3408 89
imp 3409 89
imp 371 3410
imp 3411 89
imp 3412 89
all 3413
imp 3414 89
imp 3415 89
all 3416
imp 3417 89
s 394
* 3419 5
s 3420
= 239 3421
imp 3422 89
all 3423
imp 3424 89
* 1 3421
+ 3426 127
= 17 3427
imp 3428 89
all 3429
imp 3430 89
imp 3431 89
imp 3425 3432
imp 3433 89
= 7 489
imp 3435 89
all 3436
imp 3437 89
+ 3186 1
= 3439 127
imp 3440 89
all 3441
imp 3442 89
imp 3443 191
= 128 939
imp 3445 89
all 3446
imp 3447 89
= 406 684
v n22
s 3450
= 169 3451
imp 3452 89
all 3453
imp 3454 89
imp 3455 447
all 3456
all 3457
s 3332
* 3459 5
s 3460
= 451 3461
imp 3462 89
all 3463
imp 3464 89
* 1 3461
+ 3466 240
= 17 3467
imp 3468 89
all 3469
imp 3470 89
imp 3471 89
imp 3465 3472
imp 3473 89
imp 3474 89
imp 3458 3475
imp 3476 89
imp 3477 89
imp 422 3478
imp 3479 89
imp 3480 89
all 3481
imp 3482 89
imp 3483 89
all 3484
imp 3485 89
imp 3486 562
imp 3487 89
imp 3488 89
imp 3449 3489
imp 3490 89
imp 3491 89
all 3492
imp 3493 89
imp 3494 89
all 3495
imp 3496 89
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
all 3501
imp 3502 89
imp 3448 3503
imp 3504 89
imp 3444 3505
imp 3506 89
imp 3507 596
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 620
imp 3513 89
imp 3514 89
imp 336 3515
imp 3516 89
imp 3517 89
all 3518
imp 3519 89
imp 3520 89
all 3521
imp 3522 89
imp 3438 3523
all 3524
imp 3525 89
imp 3434 3526
imp 3527 89
imp 3528 89
imp 371 3529
imp 3530 89
imp 3531 89
all 3532
imp 3533 89
imp 3534 89
all 3535
imp 3536 89
+ 3419 1
= 3538 919
imp 3539 89
all 3540
imp 3541 89
imp 3542 191
= 920 394
imp 3544 89
all 3545
imp 3546 89
+ 663 112
= 3548 783
= 169 684
imp 3550 89
all 3551
imp 3552 89
imp 3553 447
all 3554
all 3555
s 453
* 3557 5
s 3558
= 451 3559
imp 3560 89
all 3561
imp 3562 89
* 1 3559
+ 3564 240
= 17 3565
imp 3566 89
all 3567
imp 3568 89
imp 3569 89
imp 3563 3570
imp 3571 89
imp 3572 89
imp 3556 3573
imp 3574 89
imp 3575 89
imp 422 3576
imp 3577 89
imp 3578 89
all 3579
imp 3580 89
imp 3581 89
all 3582
imp 3583 89
= 239 3188
imp 3585 89
all 3586
imp 3587 89
+ 3193 127
= 17 3589
imp 3590 89
all 3591
imp 3592 89
imp 3593 89
imp 3588 3594
imp 3595 89
imp 3596 89
imp 3185 3597
imp 3598 89
imp 3599 89
imp 422 3600
imp 3601 89
imp 3602 89
all 3603
imp 3604 89
imp 3605 89
all 3606
imp 3607 89
imp 3608 559
imp 3609 89
imp 3610 89
imp 3584 3611
imp 3612 89
imp 3613 89
imp 3549 3614
imp 3615 89
imp 3616 89
all 3617
imp 3618 89
imp 3619 89
all 3620
imp 3621 89
imp 3622 89
all 3623
imp 3624 89
imp 3625 89
all 3626
imp 3627 89
imp 3547 3628
imp 3629 89
imp 3543 3630
imp 3631 89
= 919 584
imp 3633 89
all 3634
imp 3635 89
imp 3636 104
imp 3636 89
imp 3638 591
imp 3639 89
imp 3637 3640
imp 3641 89
imp 3642 89
imp 3632 3643
imp 3644 89
imp 3645 89
all 3646
imp 3647 89
imp 3648 887
imp 3649 89
imp 3650 89
imp 3537 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3656 89
all 3657
imp 3658 89
imp 3418 3659
imp 392 3152
all 3661
imp 3662 89
imp 388 3663
imp 3664 89
imp 3665 89
imp 371 3666
imp 3667 89
imp 3668 89
all 3669
imp 3670 89
imp 3671 89
all 3672
imp 3673 89
+ 3557 1
= 3675 127
imp 3676 89
all 3677
imp 3678 89
imp 3679 191
= 128 453
imp 3681 89
all 3682
imp 3683 89
= 406 2732
v n23
s 3686
= 169 3687
imp 3688 89
all 3689
imp 3690 89
imp 3691 447
all 3692
all 3693
s 3080
* 3695 5
s 3696
= 451 3697
imp 3698 89
all 3699
imp 3700 89
* 1 3697
+ 3702 240
= 17 3703
imp 3704 89
all 3705
imp 3706 89
imp 3707 89
imp 3701 3708
imp 3709 89
imp 3710 89
imp 3694 3711
imp 3712 89
imp 3713 89
imp 422 3714
imp 3715 89
imp 3716 89
all 3717
imp 3718 89
imp 3719 89
all 3720
imp 3721 89
imp 3722 562
imp 3723 89
imp 3724 89
imp 3685 3725
imp 3726 89
imp 3727 89
all 3728
imp 3729 89
imp 3730 89
all 3731
imp 3732 89
imp 3733 89
all 3734
imp 3735 89
imp 3736 89
all 3737
imp 3738 89
imp 3684 3739
imp 3740 89
imp 3680 3741
imp 3742 89
imp 3743 596
imp 3744 89
imp 3745 89
all 3746
imp 3747 89
imp 3748 620
imp 3749 89
imp 3750 89
imp 336 3751
imp 3752 89
imp 3753 89
all 3754
imp 3755 89
imp 3756 89
all 3757
imp 3758 89
imp 661 3759
all 3760
imp 3761 89
imp 657 3762
imp 3763 89
imp 3764 89
imp 371 3765
imp 3766 89
imp 3767 89
all 3768
imp 3769 89
imp 3770 89
all 3771
imp 3772 89
= 2720 240
imp 3774 89
all 3775
imp 3776 89
imp 3777 191
= 769 489
imp 3779 89
all 3780
imp 3781 89
= 774 1637
imp 2768 848
imp 3784 89
imp 3785 89
imp 3783 3786
imp 3787 89
imp 3788 89
all 3789
imp 3790 89
imp 3791 89
all 3792
imp 3793 89
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
all 3798
imp 3799 89
imp 3782 3800
imp 3801 89
imp 3778 3802
imp 3803 89
imp 3804 880
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 887
imp 3810 89
imp 3811 89
imp 3773 3812
imp 3813 89
imp 3814 89
all 3815
imp 3816 89
imp 3817 89
all 3818
imp 3819 89
imp 3674 3820
all 3821
spec 901 238 2982
spec 3822 261 3823
spec 3660 17 3824
mp 2646 3825 2982
= 112 18
+ 112 17
= 127 3828
* 2719 5
s 3830
= 239 3831
imp 3832 89
all 3833
imp 3834 89
* 1 3831
+ 3836 127
= 17 3837
imp 3838 89
all 3839
imp 3840 89
imp 3841 89
imp 3835 3842
imp 3843 89
= 7 663
imp 3845 89
all 3846
imp 3847 89
+ 453 1
= 3849 127
imp 3850 89
all 3851
imp 3852 89
imp 3853 191
= 128 452
imp 3855 89
all 3856
imp 3857 89
= 406 2731
= 169 3686
imp 3860 89
all 3861
imp 3862 89
imp 3863 447
all 3864
all 3865
* 3080 5
s 3867
= 451 3868
imp 3869 89
all 3870
imp 3871 89
* 1 3868
+ 3873 240
= 17 3874
imp 3875 89
all 3876
imp 3877 89
imp 3878 89
imp 3872 3879
imp 3880 89
imp 3881 89
imp 3866 3882
imp 3883 89
imp 3884 89
imp 422 3885
imp 3886 89
imp 3887 89
all 3888
imp 3889 89
imp 3890 89
all 3891
imp 3892 89
imp 3893 562
imp 3894 89
imp 3895 89
imp 3859 3896
imp 3897 89
imp 3898 89
all 3899
imp 3900 89
imp 3901 89
all 3902
imp 3903 89
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
all 3908
imp 3909 89
imp 3858 3910
imp 3911 89
imp 3854 3912
imp 3913 89
imp 3914 596
imp 3915 89
imp 3916 89
all 3917
imp 3918 89
imp 3919 620
imp 3920 89
imp 3921 89
imp 336 3922
imp 3923 89
imp 3924 89
all 3925
imp 3926 89
imp 3927 89
all 3928
imp 3929 89
imp 3848 3930
all 3931
imp 3932 89
imp 3844 3933
imp 3934 89
imp 3935 89
imp 371 3936
imp 3937 89
imp 3938 89
all 3939
imp 3940 89
imp 3941 89
all 3942
imp 3943 89
= 2832 394
imp 3945 89
all 3946
imp 3947 89
imp 3948 191
= 395 488
imp 3950 89
all 3951
imp 3952 89
+ 783 112
= 3954 811
= 239 3559
imp 3956 89
all 3957
imp 3958 89
+ 3564 127
= 17 3960
imp 3961 89
all 3962
imp 3963 89
imp 3964 89
imp 3959 3965
imp 3966 89
imp 3967 89
imp 3556 3968
imp 3969 89
imp 3970 89
imp 422 3971
imp 3972 89
imp 3973 89
all 3974
imp 3975 89
imp 3976 89
all 3977
imp 3978 89
imp 3979 559
imp 3980 89
imp 3981 89
imp 2876 3982
imp 3983 89
imp 3984 89
imp 3955 3985
imp 3986 89
imp 3987 89
all 3988
imp 3989 89
imp 3990 89
all 3991
imp 3992 89
imp 3993 89
all 3994
imp 3995 89
imp 3996 89
all 3997
imp 3998 89
imp 3953 3999
imp 4000 89
imp 3949 4001
imp 4002 89
= 394 584
imp 4004 89
all 4005
imp 4006 89
imp 4007 104
imp 4007 89
imp 4009 591
imp 4010 89
imp 4008 4011
imp 4012 89
imp 4013 89
imp 4003 4014
imp 4015 89
imp 4016 89
all 4017
imp 4018 89
= 240 8
imp 4020 89
imp 4019 4021
imp 4022 89
imp 4023 89
imp 3944 4024
imp 4025 89
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
all 4030
s 3047
* 4032 5
s 4033
= 763 4034
imp 4035 89
all 4036
imp 4037 89
* 1 4034
+ 4039 525
= 17 4040
imp 4041 89
all 4042
imp 4043 89
imp 4044 89
imp 4038 4045
imp 4046 89
= 7 3419
imp 4048 89
all 4049
imp 4050 89
+ 1637 1
= 4052 127
imp 4053 89
all 4054
imp 4055 89
imp 4056 191
= 128 811
imp 4058 89
all 4059
imp 4060 89
= 406 931
= 169 3079
imp 4063 89
all 4064
imp 4065 89
imp 4066 447
all 4067
all 4068
* 2482 5
s 4070
= 451 4071
imp 4072 89
all 4073
imp 4074 89
* 1 4071
+ 4076 240
= 17 4077
imp 4078 89
all 4079
imp 4080 89
imp 4081 89
imp 4075 4082
imp 4083 89
imp 4084 89
imp 4069 4085
imp 4086 89
imp 4087 89
imp 422 4088
imp 4089 89
imp 4090 89
all 4091
imp 4092 89
imp 4093 89
all 4094
imp 4095 89
imp 4096 562
imp 4097 89
imp 4098 89
imp 4062 4099
imp 4100 89
imp 4101 89
all 4102
imp 4103 89
imp 4104 89
all 4105
imp 4106 89
imp 4107 89
all 4108
imp 4109 89
imp 4110 89
all 4111
imp 4112 89
imp 4061 4113
imp 4114 89
imp 4057 4115
imp 4116 89
imp 4117 596
imp 4118 89
imp 4119 89
all 4120
imp 4121 89
imp 4122 620
imp 4123 89
imp 4124 89
imp 336 4125
imp 4126 89
imp 4127 89
all 4128
imp 4129 89
imp 4130 89
all 4131
imp 4132 89
imp 4051 4133
all 4134
imp 4135 89
imp 4047 4136
imp 4137 89
imp 4138 89
imp 371 4139
imp 4140 89
imp 4141 89
all 4142
imp 4143 89
imp 4144 89
all 4145
imp 4146 89
s 3419
* 4148 5
s 4149
= 372 4150
imp 4151 89
all 4152
imp 4153 89
* 1 4150
+ 4155 112
= 17 4156
imp 4157 89
all 4158
imp 4159 89
imp 4160 89
imp 4154 4161
imp 4162 89
= 7 2719
imp 4164 89
all 4165
imp 4166 89
+ 939 1
= 4168 127
imp 4169 89
all 4170
imp 4171 89
imp 4172 191
= 128 674
imp 4174 89
all 4175
imp 4176 89
= 406 423
= 169 3450
imp 4179 89
all 4180
imp 4181 89
imp 4182 447
all 4183
all 4184
* 3332 5
s 4186
= 451 4187
imp 4188 89
all 4189
imp 4190 89
* 1 4187
+ 4192 240
= 17 4193
imp 4194 89
all 4195
imp 4196 89
imp 4197 89
imp 4191 4198
imp 4199 89
imp 4200 89
imp 4185 4201
imp 4202 89
imp 4203 89
imp 422 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 562
imp 4213 89
imp 4214 89
imp 4178 4215
imp 4216 89
imp 4217 89
all 4218
imp 4219 89
imp 4220 89
all 4221
imp 4222 89
imp 4223 89
all 4224
imp 4225 89
imp 4226 89
all 4227
imp 4228 89
imp 4177 4229
imp 4230 89
imp 4173 4231
imp 4232 89
imp 4233 596
imp 4234 89
imp 4235 89
all 4236
imp 4237 89
imp 4238 620
imp 4239 89
imp 4240 89
imp 336 4241
imp 4242 89
imp 4243 89
all 4244
imp 4245 89
imp 4246 89
all 4247
imp 4248 89
imp 4167 4249
all 4250
imp 4251 89
imp 4163 4252
imp 4253 89
imp 4254 89
imp 371 4255
imp 4256 89
imp 4257 89
all 4258
imp 4259 89
imp 4260 89
all 4261
imp 4262 89
= 7 783
imp 4264 89
all 4265
imp 4266 89
+ 2740 1
= 4268 127
imp 4269 89
all 4270
imp 4271 89
imp 4272 191
= 128 931
imp 4274 89
all 4275
imp 4276 89
= 406 676
v n24
= 169 4279
imp 4280 89
all 4281
imp 4282 89
imp 4283 447
all 4284
all 4285
* 3451 5
s 4287
= 451 4288
imp 4289 89
all 4290
imp 4291 89
* 1 4288
+ 4293 240
= 17 4294
imp 4295 89
all 4296
imp 4297 89
imp 4298 89
imp 4292 4299
imp 4300 89
imp 4301 89
imp 4286 4302
imp 4303 89
imp 4304 89
imp 422 4305
imp 4306 89
imp 4307 89
all 4308
imp 4309 89
imp 4310 89
all 4311
imp 4312 89
imp 4313 562
imp 4314 89
imp 4315 89
imp 4278 4316
imp 4317 89
imp 4318 89
all 4319
imp 4320 89
imp 4321 89
all 4322
imp 4323 89
imp 4324 89
all 4325
imp 4326 89
imp 4327 89
all 4328
imp 4329 89
imp 4277 4330
imp 4331 89
imp 4273 4332
imp 4333 89
imp 4334 596
imp 4335 89
imp 4336 89
all 4337
imp 4338 89
imp 4339 620
imp 4340 89
imp 4341 89
imp 336 4342
imp 4343 89
imp 4344 89
all 4345
imp 4346 89
imp 4347 89
all 4348
imp 4349 89
imp 4267 4350
all 4351
imp 4352 89
imp 2344 4353
imp 4354 89
imp 4355 89
imp 371 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
all 4362
imp 4363 89
= 664 489
imp 4365 89
all 4366
imp 4367 89
imp 4368 191
= 2832 662
imp 4370 89
all 4371
imp 4372 89
+ 1637 112
= 4374 674
= 239 2743
imp 4376 89
all 4377
imp 4378 89
+ 2748 127
= 17 4380
imp 4381 89
all 4382
imp 4383 89
imp 4384 89
imp 4379 4385
imp 4386 89
imp 4387 89
imp 2739 4388
imp 4389 89
imp 4390 89
imp 422 4391
imp 4392 89
imp 4393 89
all 4394
imp 4395 89
imp 4396 89
all 4397
imp 4398 89
imp 4399 559
imp 4400 89
imp 4401 89
imp 711 4402
imp 4403 89
imp 4404 89
imp 4375 4405
imp 4406 89
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
all 4411
imp 4412 89
imp 4413 89
all 4414
imp 4415 89
imp 4416 89
all 4417
imp 4418 89
imp 4373 4419
imp 4420 89
imp 4369 4421
imp 4422 89
= 489 584
imp 4424 89
all 4425
imp 4426 89
imp 4427 104
imp 4427 89
imp 4429 591
imp 4430 89
imp 4428 4431
imp 4432 89
imp 4433 89
imp 4423 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 887
imp 4440 89
imp 4441 89
imp 4364 4442
imp 4443 89
imp 4444 89
all 4445
imp 4446 89
imp 4447 89
all 4448
imp 4449 89
imp 4263 4450
imp 392 3930
all 4452
imp 4453 89
imp 388 4454
imp 4455 89
imp 4456 89
imp 371 4457
imp 4458 89
imp 4459 89
all 4460
imp 4461 89
imp 4462 89
all 4463
imp 4464 89
+ 684 1
= 4466 127
imp 4467 89
all 4468
imp 4469 89
imp 4470 191
= 128 423
imp 4472 89
all 4473
imp 4474 89
= 406 3331
v n25
= 169 4477
imp 4478 89
all 4479
imp 4480 89
imp 4481 447
all 4482
all 4483
* 3687 5
s 4485
= 451 4486
imp 4487 89
all 4488
imp 4489 89
* 1 4486
+ 4491 240
= 17 4492
imp 4493 89
all 4494
imp 4495 89
imp 4496 89
imp 4490 4497
imp 4498 89
imp 4499 89
imp 4484 4500
imp 4501 89
imp 4502 89
imp 422 4503
imp 4504 89
imp 4505 89
all 4506
imp 4507 89
imp 4508 89
all 4509
imp 4510 89
imp 4511 562
imp 4512 89
imp 4513 89
imp 4476 4514
imp 4515 89
imp 4516 89
all 4517
imp 4518 89
imp 4519 89
all 4520
imp 4521 89
imp 4522 89
all 4523
imp 4524 89
imp 4525 89
all 4526
imp 4527 89
imp 4475 4528
imp 4529 89
imp 4471 4530
imp 4531 89
imp 4532 596
imp 4533 89
imp 4534 89
all 4535
imp 4536 89
imp 4537 620
imp 4538 89
imp 4539 89
imp 336 4540
imp 4541 89
imp 4542 89
all 4543
imp 4544 89
imp 4545 89
all 4546
imp 4547 89
imp 661 4548
all 4549
imp 4550 89
imp 657 4551
imp 4552 89
imp 4553 89
imp 371 4554
imp 4555 89
imp 4556 89
all 4557
imp 4558 89
imp 4559 89
all 4560
imp 4561 89
+ 783 1
= 4563 240
imp 4564 89
all 4565
imp 4566 89
imp 4567 191
= 769 407
imp 4569 89
all 4570
imp 4571 89
= 774 452
= 169 3331
imp 4574 89
all 4575
imp 4576 89
imp 4577 447
all 4578
all 4579
* 2732 5
s 4581
= 451 4582
imp 4583 89
all 4584
imp 4585 89
* 1 4582
+ 4587 240
= 17 4588
imp 4589 89
all 4590
imp 4591 89
imp 4592 89
imp 4586 4593
imp 4594 89
imp 4595 89
imp 4580 4596
imp 4597 89
imp 4598 89
imp 422 4599
imp 4600 89
imp 4601 89
all 4602
imp 4603 89
imp 4604 89
all 4605
imp 4606 89
imp 4607 848
imp 4608 89
imp 4609 89
imp 4573 4610
imp 4611 89
imp 4612 89
all 4613
imp 4614 89
imp 4615 89
all 4616
imp 4617 89
imp 4618 89
all 4619
imp 4620 89
imp 4621 89
all 4622
imp 4623 89
imp 4572 4624
imp 4625 89
imp 4568 4626
imp 4627 89
imp 4628 880
imp 4629 89
imp 4630 89
all 4631
imp 4632 89
imp 4633 887
imp 4634 89
imp 4635 89
imp 4562 4636
imp 4637 89
imp 4638 89
all 4639
imp 4640 89
imp 4641 89
all 4642
imp 4643 89
imp 4465 4644
all 4645
spec 901 525 2982
spec 4646 241 4647
spec 4451 112 4648
mp 4147 4649 2982
+ 127 112
= 240 4651
+ 240 127
= 525 4653
= 7 811
imp 4655 89
all 4656
imp 4657 89
imp 4532 2154
imp 4659 89
imp 4660 89
all 4661
imp 4662 89
imp 4663 620
imp 4664 89
imp 4665 89
imp 336 4666
imp 4667 89
imp 4668 89
all 4669
imp 4670 89
imp 4671 89
all 4672
imp 4673 89
imp 4658 4674
all 4675
imp 4676 89
imp 1676 4677
imp 4678 89
imp 4679 89
imp 371 4680
imp 4681 89
imp 4682 89
all 4683
imp 4684 89
imp 4685 89
all 4686
imp 4687 89
= 4563 662
imp 4689 89
all 4690
imp 4691 89
imp 4692 191
+ 662 1
= 4694 407
imp 4695 89
all 4696
imp 4697 89
+ 674 112
= 4699 452
= 239 686
imp 4701 89
all 4702
imp 4703 89
+ 691 127
= 17 4705
imp 4706 89
all 4707
imp 4708 89
imp 4709 89
imp 4704 4710
imp 4711 89
imp 4712 89
imp 683 4713
imp 4714 89
imp 4715 89
imp 422 4716
imp 4717 89
imp 4718 89
all 4719
imp 4720 89
imp 4721 89
all 4722
imp 4723 89
imp 4724 559
imp 4725 89
imp 4726 89
imp 4607 4727
imp 4728 89
imp 4729 89
imp 4700 4730
imp 4731 89
imp 4732 89
all 4733
imp 4734 89
imp 4735 89
all 4736
imp 4737 89
imp 4738 89
all 4739
imp 4740 89
imp 4741 89
all 4742
imp 4743 89
imp 4698 4744
imp 4745 89
imp 4693 4746
imp 4747 89
= 662 584
imp 4749 89
all 4750
imp 4751 89
imp 4752 89
imp 4753 104
imp 4752 591
imp 4755 89
imp 4754 4756
imp 4757 89
imp 4758 89
imp 4748 4759
imp 4760 89
imp 4761 89
all 4762
imp 4763 89
= 525 8
imp 4765 89
imp 4764 4766
imp 4767 89
imp 4768 89
imp 4688 4769
imp 4770 89
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
all 4775
= 1616 3831
imp 4777 89
all 4778
imp 4779 89
+ 3836 405
= 17 4781
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 4780 4786
imp 4787 89
imp 3914 2154
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 620
imp 4794 89
imp 4795 89
imp 336 4796
imp 4797 89
imp 4798 89
all 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 3848 4804
all 4805
imp 4806 89
imp 4788 4807
imp 4808 89
imp 4809 89
imp 371 4810
imp 4811 89
imp 4812 89
all 4813
imp 4814 89
imp 4815 89
all 4816
imp 4817 89
= 372 2331
imp 4819 89
all 4820
imp 4821 89
+ 2336 112
= 17 4823
imp 4824 89
all 4825
imp 4826 89
imp 4827 89
imp 4822 4828
imp 4829 89
imp 4334 2154
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 620
imp 4836 89
imp 4837 89
imp 336 4838
imp 4839 89
imp 4840 89
all 4841
imp 4842 89
imp 4843 89
all 4844
imp 4845 89
imp 4267 4846
all 4847
imp 4848 89
imp 4830 4849
imp 4850 89
imp 4851 89
imp 371 4852
imp 4853 89
imp 4854 89
all 4855
imp 4856 89
imp 4857 89
all 4858
imp 4859 89
= 239 1639
imp 4861 89
all 4862
imp 4863 89
+ 1644 127
= 17 4865
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 4864 4870
imp 4871 89
= 7 674
imp 4873 89
all 4874
imp 4875 89
+ 2732 1
= 4877 127
imp 4878 89
all 4879
imp 4880 89
imp 4881 191
= 128 2731
imp 4883 89
all 4884
imp 4885 89
= 406 3079
v n26
= 169 4888
imp 4889 89
all 4890
imp 4891 89
imp 4892 447
all 4893
all 4894
s 4279
* 4896 5
s 4897
= 451 4898
imp 4899 89
all 4900
imp 4901 89
* 1 4898
+ 4903 240
= 17 4904
imp 4905 89
all 4906
imp 4907 89
imp 4908 89
imp 4902 4909
imp 4910 89
imp 4911 89
imp 4895 4912
imp 4913 89
imp 4914 89
imp 422 4915
imp 4916 89
imp 4917 89
all 4918
imp 4919 89
imp 4920 89
all 4921
imp 4922 89
imp 4923 562
imp 4924 89
imp 4925 89
imp 4887 4926
imp 4927 89
imp 4928 89
all 4929
imp 4930 89
imp 4931 89
all 4932
imp 4933 89
imp 4934 89
all 4935
imp 4936 89
imp 4937 89
all 4938
imp 4939 89
imp 4886 4940
imp 4941 89
imp 4882 4942
imp 4943 89
imp 4944 2154
imp 4945 89
imp 4946 89
all 4947
imp 4948 89
imp 4949 620
imp 4950 89
imp 4951 89
imp 336 4952
imp 4953 89
imp 4954 89
all 4955
imp 4956 89
imp 4957 89
all 4958
imp 4959 89
imp 4876 4960
all 4961
imp 4962 89
imp 4872 4963
imp 4964 89
imp 4965 89
imp 371 4966
imp 4967 89
imp 4968 89
all 4969
imp 4970 89
imp 4971 89
all 4972
imp 4973 89
= 4052 407
imp 4975 89
all 4976
imp 4977 89
imp 4978 191
+ 407 1
= 4980 811
imp 4981 89
all 4982
imp 4983 89
+ 452 112
= 4985 931
= 239 4582
imp 4987 89
all 4988
imp 4989 89
+ 4587 127
= 17 4991
imp 4992 89
all 4993
imp 4994 89
imp 4995 89
imp 4990 4996
imp 4997 89
imp 4998 89
imp 4580 4999
imp 5000 89
imp 5001 89
imp 422 5002
imp 5003 89
imp 5004 89
all 5005
imp 5006 89
imp 5007 89
all 5008
imp 5009 89
imp 5010 559
imp 5011 89
imp 5012 89
imp 4096 5013
imp 5014 89
imp 5015 89
imp 4986 5016
imp 5017 89
imp 5018 89
all 5019
imp 5020 89
imp 5021 89
all 5022
imp 5023 89
imp 5024 89
all 5025
imp 5026 89
imp 5027 89
all 5028
imp 5029 89
imp 4984 5030
imp 5031 89
imp 4979 5032
imp 5033 89
= 407 584
imp 5035 89
all 5036
imp 5037 89
imp 5038 89
imp 5039 104
imp 5038 591
imp 5041 89
imp 5040 5042
imp 5043 89
imp 5044 89
imp 5034 5045
imp 5046 89
imp 5047 89
all 5048
imp 5049 89
imp 5050 887
imp 5051 89
imp 5052 89
imp 4974 5053
imp 5054 89
imp 5055 89
all 5056
imp 5057 89
imp 5058 89
all 5059
imp 5060 89
imp 4860 5061
imp 392 4674
all 5063
imp 5064 89
imp 388 5065
imp 5066 89
imp 5067 89
imp 371 5068
imp 5069 89
imp 5070 89
all 5071
imp 5072 89
imp 5073 89
all 5074
imp 5075 89
+ 2482 1
= 5077 127
imp 5078 89
all 5079
imp 5080 89
imp 5081 191
= 128 676
imp 5083 89
all 5084
imp 5085 89
= 406 3450
v n27
= 169 5088
imp 5089 89
all 5090
imp 5091 89
imp 5092 447
all 5093
all 5094
s 4477
* 5096 5
s 5097
= 451 5098
imp 5099 89
all 5100
imp 5101 89
* 1 5098
+ 5103 240
= 17 5104
imp 5105 89
all 5106
imp 5107 89
imp 5108 89
imp 5102 5109
imp 5110 89
imp 5111 89
imp 5095 5112
imp 5113 89
imp 5114 89
imp 422 5115
imp 5116 89
imp 5117 89
all 5118
imp 5119 89
imp 5120 89
all 5121
imp 5122 89
imp 5123 562
imp 5124 89
imp 5125 89
imp 5087 5126
imp 5127 89
imp 5128 89
all 5129
imp 5130 89
imp 5131 89
all 5132
imp 5133 89
imp 5134 89
all 5135
imp 5136 89
imp 5137 89
all 5138
imp 5139 89
imp 5086 5140
imp 5141 89
imp 5082 5142
imp 5143 89
imp 5144 2154
imp 5145 89
imp 5146 89
all 5147
imp 5148 89
imp 5149 620
imp 5150 89
imp 5151 89
imp 336 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
imp 661 5160
all 5161
imp 5162 89
imp 657 5163
imp 5164 89
imp 5165 89
imp 371 5166
imp 5167 89
imp 5168 89
all 5169
imp 5170 89
imp 5171 89
all 5172
imp 5173 89
= 4168 240
imp 5175 89
all 5176
imp 5177 89
imp 5178 191
= 769 674
imp 5180 89
all 5181
imp 5182 89
= 774 423
imp 4212 848
imp 5185 89
imp 5186 89
imp 5184 5187
imp 5188 89
imp 5189 89
all 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
imp 5198 89
all 5199
imp 5200 89
imp 5183 5201
imp 5202 89
imp 5179 5203
imp 5204 89
imp 5205 2253
imp 5206 89
imp 5207 89
all 5208
imp 5209 89
imp 5210 887
imp 5211 89
imp 5212 89
imp 5174 5213
imp 5214 89
imp 5215 89
all 5216
imp 5217 89
imp 5218 89
all 5219
imp 5220 89
imp 5076 5221
all 5222
spec 2272 517 2982
spec 5223 405 5224
spec 5062 127 5225
mp 4818 5226 2982
+ 525 240
= 405 5228
+ 405 525
= 517 5230
= 393 1
= 5228 1
+ 135 25
+ 133 135
= 5235 1
+ 3828 8
+ 1 18
+ 517 405
= 5238 5239
= 1 4651
= 1 517
refl 405
law 5243
subst 5242 405 3828 2982 5244
refl 3828
law 5246
subst 5241 3828 405 5245 5247
+ 517 1
= 5249 5239
= 1 18
= 1 405
refl 525
law 5253
subst 5252 525 8 2982 5254
refl 8
law 5256
subst 5251 8 525 5255 5257
refl 5230
law 5259
subst 5250 525 8 5258 5260
subst 5240 405 3828 5248 5261
+ 17 112
+ 5 5263
+ 1 5264
+ 4651 18
= 1 5266
= 5266 1
+ 5263 13
+ 112 127
+ 5 17
+ 5270 5271
= 5272 1
+ 5 112
+ 1 5274
+ 17 5275
+ 17 127
+ 5 5277
+ 112 5278
= 5279 1
+ 17 5274
+ 1 5281
+ 112 5277
+ 5 5283
= 5284 8
+ 112 25
+ 17 113
= 5286 5287
+ 127 8
+ 5 128
= 5289 5290
all 5291
spec 34 17 2982
spec 5292 5 5293
spec 5288 112 5294
refl 5282
law 5296
subst 5285 5281 5264 5295 5297
+ 112 8
+ 5 113
= 5299 5300
spec 5292 1 5293
spec 5301 5274 5302
subst 5280 5282 5265 5298 5303
+ 112 13
+ 17 5305
+ 127 5271
+ 112 5307
= 5308 113
= 5307 1
+ 1 135
+ 5 133
= 5312 8
+ 1 127
= 128 5314
spec 15 112 2982
spec 5315 5 5316
refl 5311
law 5318
subst 5313 135 5274 5317 5319
+ 240 8
+ 5 769
= 5321 5322
all 5323
spec 34 112 2982
spec 5324 1 5325
spec 5291 5 5326
subst 5310 5311 5275 5320 5327
refl 5306
law 5329
subst 5309 5305 5275 5328 5330
+ 5270 1
+ 112 128
= 5332 5333
+ 127 5
+ 5335 1
= 5336 5289
all 5337
spec 23 17 2982
spec 5338 112 5339
spec 5334 13 5340
subst 5273 5306 5276 5331 5341
subst 5273 5276 5265 5304 5342
+ 5263 8
+ 5270 18
= 5345 5332
= 25 42
spec 15 5 2982
spec 5347 1 5348
refl 5344
law 5350
subst 5346 8 13 5349 5351
= 5266 5238
spec 5315 17 5316
refl 5237
law 5355
subst 5353 3828 5263 5354 5356
subst 5268 5344 5269 5352 5357
subst 5268 5269 5265 5343 5358
subst 5267 5237 5265 5359 5356
+ 5274 42
+ 5277 5274
= 5362 1
+ 1 5263
+ 5 5364
all 5301
spec 34 5 2982
spec 5366 1 5367
spec 32 5263 5368
+ 112 42
+ 5 5370
+ 127 5274
+ 17 5372
= 5373 25
= 5372 1
+ 1 3828
+ 5 4651
= 5377 8
refl 5376
law 5379
subst 5378 3828 5263 5354 5380
spec 5291 17 5326
subst 5375 5376 5364 5381 5382
refl 5371
law 5384
subst 5374 5370 5364 5383 5385
+ 5277 1
+ 17 128
= 5387 5388
= 159 5299
all 5390
spec 23 5 2982
spec 5391 112 5392
spec 5389 42 5393
subst 5363 5371 5365 5386 5394
subst 5363 5365 5265 5369 5395
+ 5274 25
+ 5277 135
= 5398 5387
+ 1 112
= 113 5400
spec 15 17 2982
spec 5401 1 5402
refl 5397
law 5404
subst 5399 25 42 5403 5405
= 5235 5311
refl 5234
law 5408
subst 5407 135 5274 5317 5409
subst 5236 5397 5361 5406 5410
subst 5236 5361 5265 5396 5411
subst 5236 5265 5237 5360 5412
subst 5236 5237 5230 5262 5413
+ 1 240
= 5415 5235
= 1 525
= 763 2296
imp 5418 89
all 5419
imp 5420 89
+ 2301 525
= 17 5422
imp 5423 89
all 5424
imp 5425 89
imp 5426 89
imp 5421 5427
imp 5428 89
= 7 1637
imp 5430 89
all 5431
imp 5432 89
imp 5433 4548
all 5434
imp 5435 89
imp 5429 5436
imp 5437 89
imp 5438 89
imp 371 5439
imp 5440 89
imp 5441 89
all 5442
imp 5443 89
imp 5444 89
all 5445
imp 5446 89
= 920 2296
imp 5448 89
all 5449
imp 5450 89
+ 2301 517
= 17 5452
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
imp 5451 5457
imp 5458 89
+ 2490 1
= 5460 127
imp 5461 89
all 5462
imp 5463 89
imp 5464 191
= 128 684
imp 5466 89
all 5467
imp 5468 89
= 406 3332
= 169 5096
imp 5471 89
all 5472
imp 5473 89
imp 5474 447
all 5475
all 5476
s 3687
* 5478 5
s 5479
= 451 5480
imp 5481 89
all 5482
imp 5483 89
* 1 5480
+ 5485 240
= 17 5486
imp 5487 89
all 5488
imp 5489 89
imp 5490 89
imp 5484 5491
imp 5492 89
imp 5493 89
imp 5477 5494
imp 5495 89
imp 5496 89
imp 422 5497
imp 5498 89
imp 5499 89
all 5500
imp 5501 89
imp 5502 89
all 5503
imp 5504 89
imp 5505 562
imp 5506 89
imp 5507 89
imp 5470 5508
imp 5509 89
imp 5510 89
all 5511
imp 5512 89
imp 5513 89
all 5514
imp 5515 89
imp 5516 89
all 5517
imp 5518 89
imp 5519 89
all 5520
imp 5521 89
imp 5469 5522
imp 5523 89
imp 5465 5524
imp 5525 89
imp 5526 596
imp 5527 89
imp 5528 89
all 5529
imp 5530 89
imp 5531 620
imp 5532 89
imp 5533 89
imp 336 5534
imp 5535 89
imp 5536 89
all 5537
imp 5538 89
imp 5539 89
all 5540
imp 5541 89
imp 5433 5542
all 5543
imp 5544 89
imp 5459 5545
imp 5546 89
imp 5547 89
imp 371 5548
imp 5549 89
imp 5550 89
all 5551
imp 5552 89
imp 5553 89
all 5554
imp 5555 89
= 395 3222
imp 5557 89
all 5558
imp 5559 89
+ 3227 393
= 17 5561
imp 5562 89
all 5563
imp 5564 89
imp 5565 89
imp 5560 5566
imp 5567 89
= 7 939
imp 5569 89
all 5570
imp 5571 89
+ 3340 1
= 5573 127
imp 5574 89
all 5575
imp 5576 89
imp 5577 191
= 128 2732
imp 5579 89
all 5580
imp 5581 89
= 406 3080
s 4888
= 169 5584
imp 5585 89
all 5586
imp 5587 89
imp 5588 447
all 5589
all 5590
s 4896
* 5592 5
s 5593
= 451 5594
imp 5595 89
all 5596
imp 5597 89
* 1 5594
+ 5599 240
= 17 5600
imp 5601 89
all 5602
imp 5603 89
imp 5604 89
imp 5598 5605
imp 5606 89
imp 5607 89
imp 5591 5608
imp 5609 89
imp 5610 89
imp 422 5611
imp 5612 89
imp 5613 89
all 5614
imp 5615 89
imp 5616 89
all 5617
imp 5618 89
imp 5619 562
imp 5620 89
imp 5621 89
imp 5583 5622
imp 5623 89
imp 5624 89
all 5625
imp 5626 89
imp 5627 89
all 5628
imp 5629 89
imp 5630 89
all 5631
imp 5632 89
imp 5633 89
all 5634
imp 5635 89
imp 5582 5636
imp 5637 89
imp 5578 5638
imp 5639 89
imp 5640 596
imp 5641 89
imp 5642 89
all 5643
imp 5644 89
imp 5645 620
imp 5646 89
imp 5647 89
imp 336 5648
imp 5649 89
imp 5650 89
all 5651
imp 5652 89
imp 5653 89
all 5654
imp 5655 89
imp 5572 5656
all 5657
imp 5658 89
imp 5568 5659
imp 5660 89
imp 5661 89
imp 371 5662
imp 5663 89
imp 5664 89
all 5665
imp 5666 89
imp 5667 89
all 5668
imp 5669 89
= 1616 3222
imp 5671 89
all 5672
imp 5673 89
+ 3227 405
= 17 5675
imp 5676 89
all 5677
imp 5678 89
imp 5679 89
imp 5674 5680
imp 5681 89
imp 4944 596
imp 5683 89
imp 5684 89
all 5685
imp 5686 89
imp 5687 620
imp 5688 89
imp 5689 89
imp 336 5690
imp 5691 89
imp 5692 89
all 5693
imp 5694 89
imp 5695 89
all 5696
imp 5697 89
imp 5572 5698
all 5699
imp 5700 89
imp 5682 5701
imp 5702 89
imp 5703 89
imp 371 5704
imp 5705 89
imp 5706 89
all 5707
imp 5708 89
imp 5709 89
all 5710
imp 5711 89
= 372 1639
imp 5713 89
all 5714
imp 5715 89
+ 1644 112
= 17 5717
imp 5718 89
all 5719
imp 5720 89
imp 5721 89
imp 5716 5722
imp 5723 89
imp 5724 4963
imp 5725 89
imp 5726 89
imp 371 5727
imp 5728 89
imp 5729 89
all 5730
imp 5731 89
imp 5732 89
all 5733
imp 5734 89
= 525 128
imp 5735 5736
imp 5712 5737
imp 5670 5738
= 2832 3188
imp 5740 89
all 5741
imp 5742 89
+ 3193 488
= 17 5744
imp 5745 89
all 5746
imp 5747 89
imp 5748 89
imp 5743 5749
imp 5750 89
= 7 453
imp 5752 89
all 5753
imp 5754 89
+ 3088 1
= 5756 127
imp 5757 89
all 5758
imp 5759 89
imp 5760 191
= 128 2482
imp 5762 89
all 5763
imp 5764 89
= 406 3451
s 5088
= 169 5767
imp 5768 89
all 5769
imp 5770 89
imp 5771 447
all 5772
all 5773
s 5096
* 5775 5
s 5776
= 451 5777
imp 5778 89
all 5779
imp 5780 89
* 1 5777
+ 5782 240
= 17 5783
imp 5784 89
all 5785
imp 5786 89
imp 5787 89
imp 5781 5788
imp 5789 89
imp 5790 89
imp 5774 5791
imp 5792 89
imp 5793 89
imp 422 5794
imp 5795 89
imp 5796 89
all 5797
imp 5798 89
imp 5799 89
all 5800
imp 5801 89
imp 5802 562
imp 5803 89
imp 5804 89
imp 5766 5805
imp 5806 89
imp 5807 89
all 5808
imp 5809 89
imp 5810 89
all 5811
imp 5812 89
imp 5813 89
all 5814
imp 5815 89
imp 5816 89
all 5817
imp 5818 89
imp 5765 5819
imp 5820 89
imp 5761 5821
imp 5822 89
imp 5823 596
imp 5824 89
imp 5825 89
all 5826
imp 5827 89
imp 5828 620
imp 5829 89
imp 5830 89
imp 336 5831
imp 5832 89
imp 5833 89
all 5834
imp 5835 89
imp 5836 89
all 5837
imp 5838 89
imp 5755 5839
all 5840
imp 5841 89
imp 5751 5842
imp 5843 89
imp 5844 89
imp 371 5845
imp 5846 89
imp 5847 89
all 5848
imp 5849 89
imp 5850 89
all 5851
imp 5852 89
imp 5144 596
imp 5854 89
imp 5855 89
all 5856
imp 5857 89
imp 5858 620
imp 5859 89
imp 5860 89
imp 336 5861
imp 5862 89
imp 5863 89
all 5864
imp 5865 89
imp 5866 89
all 5867
imp 5868 89
imp 5755 5869
all 5870
imp 5871 89
imp 3596 5872
imp 5873 89
imp 5874 89
imp 371 5875
imp 5876 89
imp 5877 89
all 5878
imp 5879 89
imp 5880 89
all 5881
imp 5882 89
= 372 941
imp 5884 89
all 5885
imp 5886 89
+ 946 112
= 17 5888
imp 5889 89
all 5890
imp 5891 89
imp 5892 89
imp 5887 5893
imp 5894 89
= 7 452
imp 5896 89
all 5897
imp 5898 89
imp 5899 5160
all 5900
imp 5901 89
imp 5895 5902
imp 5903 89
imp 5904 89
imp 371 5905
imp 5906 89
imp 5907 89
all 5908
imp 5909 89
imp 5910 89
all 5911
imp 5912 89
= 405 8
imp 5913 5914
imp 5883 5915
imp 5853 5916
all 5917
= 7 2740
imp 5919 89
all 5920
imp 5921 89
+ 3459 1
= 5923 127
imp 5924 89
all 5925
imp 5926 89
imp 5927 191
= 128 3332
imp 5929 89
all 5930
imp 5931 89
= 406 3687
v n28
s 5934
= 169 5935
imp 5936 89
all 5937
imp 5938 89
imp 5939 447
all 5940
all 5941
s 5584
* 5943 5
s 5944
= 451 5945
imp 5946 89
all 5947
imp 5948 89
* 1 5945
+ 5950 240
= 17 5951
imp 5952 89
all 5953
imp 5954 89
imp 5955 89
imp 5949 5956
imp 5957 89
imp 5958 89
imp 5942 5959
imp 5960 89
imp 5961 89
imp 422 5962
imp 5963 89
imp 5964 89
all 5965
imp 5966 89
imp 5967 89
all 5968
imp 5969 89
imp 5970 562
imp 5971 89
imp 5972 89
imp 5933 5973
imp 5974 89
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
all 5979
imp 5980 89
imp 5981 89
all 5982
imp 5983 89
imp 5984 89
all 5985
imp 5986 89
imp 5932 5987
imp 5988 89
imp 5928 5989
imp 5990 89
imp 5991 596
imp 5992 89
imp 5993 89
all 5994
imp 5995 89
imp 5996 620
imp 5997 89
imp 5998 89
imp 336 5999
imp 6000 89
imp 6001 89
all 6002
imp 6003 89
imp 6004 89
all 6005
imp 6006 89
imp 5922 6007
all 6008
imp 6009 89
imp 3572 6010
imp 6011 89
imp 6012 89
imp 371 6013
imp 6014 89
imp 6015 89
all 6016
imp 6017 89
imp 6018 89
all 6019
imp 6020 89
+ 3332 1
= 6022 127
imp 6023 89
all 6024
imp 6025 89
imp 6026 191
= 128 3331
imp 6028 89
all 6029
imp 6030 89
= 406 3686
= 169 5934
imp 6033 89
all 6034
imp 6035 89
imp 6036 447
all 6037
all 6038
* 5584 5
s 6040
= 451 6041
imp 6042 89
all 6043
imp 6044 89
* 1 6041
+ 6046 240
= 17 6047
imp 6048 89
all 6049
imp 6050 89
imp 6051 89
imp 6045 6052
imp 6053 89
imp 6054 89
imp 6039 6055
imp 6056 89
imp 6057 89
imp 422 6058
imp 6059 89
imp 6060 89
all 6061
imp 6062 89
imp 6063 89
all 6064
imp 6065 89
imp 6066 562
imp 6067 89
imp 6068 89
imp 6032 6069
imp 6070 89
imp 6071 89
all 6072
imp 6073 89
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
all 6078
imp 6079 89
imp 6080 89
all 6081
imp 6082 89
imp 6031 6083
imp 6084 89
imp 6027 6085
imp 6086 89
imp 6087 596
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
imp 6092 620
imp 6093 89
imp 6094 89
imp 336 6095
imp 6096 89
imp 6097 89
all 6098
imp 6099 89
imp 6100 89
all 6101
imp 6102 89
imp 5922 6103
all 6104
imp 6105 89
imp 3967 6106
imp 6107 89
imp 6108 89
imp 371 6109
imp 6110 89
imp 6111 89
all 6112
imp 6113 89
imp 6114 89
all 6115
imp 6116 89
= 372 455
imp 6118 89
all 6119
imp 6120 89
+ 460 112
= 17 6122
imp 6123 89
all 6124
imp 6125 89
imp 6126 89
imp 6121 6127
imp 6128 89
= 7 931
imp 6130 89
all 6131
imp 6132 89
imp 6087 2154
imp 6134 89
imp 6135 89
all 6136
imp 6137 89
imp 6138 620
imp 6139 89
imp 6140 89
imp 336 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6133 6149
all 6150
imp 6151 89
imp 6129 6152
imp 6153 89
imp 6154 89
imp 371 6155
imp 6156 89
imp 6157 89
all 6158
imp 6159 89
imp 6160 89
all 6161
imp 6162 89
imp 6163 886
imp 6117 6164
imp 6021 6165
all 6166
all 6167
spec 6168 240 2982
spec 5918 112 6169
spec 5739 5 6170
mp 5556 6171 2982
mp 5447 6172 2982
mp 4688 6173 2982
refl 240
law 6175
subst 5417 240 135 6174 6176
= 134 5235
= 1 240
= 4563 663
imp 6180 89
all 6181
imp 6182 89
imp 6183 191
= 664 407
imp 6185 89
all 6186
imp 6187 89
+ 939 112
= 6189 452
= 239 2492
imp 6191 89
all 6192
imp 6193 89
+ 2497 127
= 17 6195
imp 6196 89
all 6197
imp 6198 89
imp 6199 89
imp 6194 6200
imp 6201 89
imp 6202 89
imp 2489 6203
imp 6204 89
imp 6205 89
imp 422 6206
imp 6207 89
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
all 6212
imp 6213 89
imp 6214 559
imp 6215 89
imp 6216 89
imp 4607 6217
imp 6218 89
imp 6219 89
imp 6190 6220
imp 6221 89
imp 6222 89
all 6223
imp 6224 89
imp 6225 89
all 6226
imp 6227 89
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
all 6232
imp 6233 89
imp 6188 6234
imp 6235 89
imp 6184 6236
imp 6237 89
= 663 584
imp 6239 89
all 6240
imp 6241 89
imp 6242 2385
imp 6242 89
imp 6244 2388
imp 6245 89
imp 6243 6246
imp 6247 89
imp 6248 89
imp 6238 6249
imp 6250 89
imp 6251 89
all 6252
imp 6253 89
= 3320 663
imp 6255 89
all 6256
imp 6257 89
imp 6258 191
= 664 783
imp 6260 89
all 6261
imp 6262 89
= 6189 453
imp 3367 6217
imp 6265 89
imp 6266 89
imp 6264 6267
imp 6268 89
imp 6269 89
all 6270
imp 6271 89
imp 6272 89
all 6273
imp 6274 89
imp 6275 89
all 6276
imp 6277 89
imp 6278 89
all 6279
imp 6280 89
imp 6263 6281
imp 6282 89
imp 6259 6283
imp 6284 89
= 240 1
imp 6242 6286
= 240 0
imp 6244 6288
imp 6289 89
imp 6287 6290
imp 6291 89
imp 6292 89
imp 6285 6293
imp 6294 89
imp 6295 89
all 6296
imp 6297 89
= 3068 783
imp 6299 89
all 6300
imp 6301 89
imp 6302 191
= 4563 1637
imp 6304 89
all 6305
imp 6306 89
+ 453 112
= 6308 2740
= 239 3342
imp 6310 89
all 6311
imp 6312 89
+ 3347 127
= 17 6314
imp 6315 89
all 6316
imp 6317 89
imp 6318 89
imp 6313 6319
imp 6320 89
imp 6321 89
imp 3339 6322
imp 6323 89
imp 6324 89
imp 422 6325
imp 6326 89
imp 6327 89
all 6328
imp 6329 89
imp 6330 89
all 6331
imp 6332 89
imp 6333 559
imp 6334 89
imp 6335 89
imp 3115 6336
imp 6337 89
imp 6338 89
imp 6309 6339
imp 6340 89
imp 6341 89
all 6342
imp 6343 89
imp 6344 89
all 6345
imp 6346 89
imp 6347 89
all 6348
imp 6349 89
imp 6350 89
all 6351
imp 6352 89
imp 6307 6353
imp 6354 89
imp 6303 6355
imp 6356 89
= 783 584
imp 6358 89
all 6359
imp 6360 89
= 525 1
imp 6361 6362
imp 6361 89
= 525 0
imp 6364 6365
imp 6366 89
imp 6363 6367
imp 6368 89
imp 6369 89
imp 6357 6370
imp 6371 89
imp 6372 89
all 6373
imp 6374 89
= 4052 783
imp 6376 89
all 6377
imp 6378 89
imp 6379 191
= 4563 811
imp 6381 89
all 6382
imp 6383 89
= 6308 931
imp 4096 6336
imp 6386 89
imp 6387 89
imp 6385 6388
imp 6389 89
imp 6390 89
all 6391
imp 6392 89
imp 6393 89
all 6394
imp 6395 89
imp 6396 89
all 6397
imp 6398 89
imp 6399 89
all 6400
imp 6401 89
imp 6384 6402
imp 6403 89
imp 6380 6404
imp 6405 89
= 127 1
imp 6361 6407
imp 6364 1621
imp 6409 89
imp 6408 6410
imp 6411 89
imp 6412 89
imp 6406 6413
imp 6414 89
imp 6415 89
all 6416
imp 6417 89
= 240 113
imp 5050 6419
imp 6418 6420
imp 6375 6421
= 3439 1637
imp 6423 89
all 6424
imp 6425 89
imp 6426 191
= 4052 939
imp 6428 89
all 6429
imp 6430 89
+ 2740 112
= 6432 684
= 239 3090
imp 6434 89
all 6435
imp 6436 89
+ 3095 127
= 17 6438
imp 6439 89
all 6440
imp 6441 89
imp 6442 89
imp 6437 6443
imp 6444 89
imp 6445 89
imp 3087 6446
imp 6447 89
imp 6448 89
imp 422 6449
imp 6450 89
imp 6451 89
all 6452
imp 6453 89
imp 6454 89
all 6455
imp 6456 89
imp 6457 559
imp 6458 89
imp 6459 89
imp 3486 6460
imp 6461 89
imp 6462 89
imp 6433 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 6468 89
all 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
imp 6431 6477
imp 6478 89
imp 6427 6479
imp 6480 89
= 1637 584
imp 6482 89
all 6483
imp 6484 89
= 405 1
imp 6485 6486
imp 6485 89
= 405 0
imp 6488 6489
imp 6490 89
imp 6487 6491
imp 6492 89
imp 6493 89
imp 6481 6494
imp 6495 89
imp 6496 89
all 6497
imp 6498 89
= 4168 1637
imp 6500 89
all 6501
imp 6502 89
imp 6503 191
= 4052 674
imp 6505 89
all 6506
imp 6507 89
= 6432 423
imp 4212 6460
imp 6510 89
imp 6511 89
imp 6509 6512
imp 6513 89
imp 6514 89
all 6515
imp 6516 89
imp 6517 89
all 6518
imp 6519 89
imp 6520 89
all 6521
imp 6522 89
imp 6523 89
all 6524
imp 6525 89
imp 6508 6526
imp 6527 89
imp 6504 6528
imp 6529 89
imp 6485 2430
imp 6488 2432
imp 6532 89
imp 6531 6533
imp 6534 89
imp 6535 89
imp 6530 6536
imp 6537 89
imp 6538 89
all 6539
imp 6540 89
= 4168 811
imp 6542 89
all 6543
imp 6544 89
imp 6545 191
+ 811 1
= 6547 674
imp 6548 89
all 6549
imp 6550 89
+ 931 112
= 6552 423
= 239 4071
imp 6554 89
all 6555
imp 6556 89
+ 4076 127
= 17 6558
imp 6559 89
all 6560
imp 6561 89
imp 6562 89
imp 6557 6563
imp 6564 89
imp 6565 89
imp 4069 6566
imp 6567 89
imp 6568 89
imp 422 6569
imp 6570 89
imp 6571 89
all 6572
imp 6573 89
imp 6574 89
all 6575
imp 6576 89
imp 6577 559
imp 6578 89
imp 6579 89
imp 4212 6580
imp 6581 89
imp 6582 89
imp 6553 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
imp 6591 89
all 6592
imp 6593 89
imp 6594 89
all 6595
imp 6596 89
imp 6551 6597
imp 6598 89
imp 6546 6599
imp 6600 89
= 811 584
imp 6602 89
all 6603
imp 6604 89
imp 6605 89
imp 6606 104
imp 6605 591
imp 6608 89
imp 6607 6609
imp 6610 89
imp 6611 89
imp 6601 6612
imp 6613 89
imp 6614 89
all 6615
imp 6616 89
imp 6617 4765
imp 6541 6618
imp 6499 6619
all 6620
= 3675 939
imp 6622 89
all 6623
imp 6624 89
imp 6625 191
= 4168 453
imp 6627 89
all 6628
imp 6629 89
+ 684 112
= 6631 2732
= 239 3461
imp 6633 89
all 6634
imp 6635 89
+ 3466 127
= 17 6637
imp 6638 89
all 6639
imp 6640 89
imp 6641 89
imp 6636 6642
imp 6643 89
imp 6644 89
imp 3458 6645
imp 6646 89
imp 6647 89
imp 422 6648
imp 6649 89
imp 6650 89
all 6651
imp 6652 89
imp 6653 89
all 6654
imp 6655 89
imp 6656 559
imp 6657 89
imp 6658 89
imp 3722 6659
imp 6660 89
imp 6661 89
imp 6632 6662
imp 6663 89
imp 6664 89
all 6665
imp 6666 89
imp 6667 89
all 6668
imp 6669 89
imp 6670 89
all 6671
imp 6672 89
imp 6673 89
all 6674
imp 6675 89
imp 6630 6676
imp 6677 89
imp 6626 6678
imp 6679 89
= 939 584
imp 6681 89
all 6682
imp 6683 89
imp 6684 2385
imp 6684 89
imp 6686 2388
imp 6687 89
imp 6685 6688
imp 6689 89
imp 6690 89
imp 6680 6691
imp 6692 89
imp 6693 89
all 6694
imp 6695 89
= 3849 939
imp 6697 89
all 6698
imp 6699 89
imp 6700 191
= 4168 452
imp 6702 89
all 6703
imp 6704 89
= 6631 2731
imp 3893 6659
imp 6707 89
imp 6708 89
imp 6706 6709
imp 6710 89
imp 6711 89
all 6712
imp 6713 89
imp 6714 89
all 6715
imp 6716 89
imp 6717 89
all 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6705 6723
imp 6724 89
imp 6701 6725
imp 6726 89
imp 6684 2430
imp 6686 2432
imp 6729 89
imp 6728 6730
imp 6731 89
imp 6732 89
imp 6727 6733
imp 6734 89
imp 6735 89
all 6736
imp 6737 89
= 3849 674
imp 6739 89
all 6740
imp 6741 89
imp 6742 191
+ 674 1
= 6744 452
imp 6745 89
all 6746
imp 6747 89
+ 423 112
= 6749 2731
= 239 4187
imp 6751 89
all 6752
imp 6753 89
+ 4192 127
= 17 6755
imp 6756 89
all 6757
imp 6758 89
imp 6759 89
imp 6754 6760
imp 6761 89
imp 6762 89
imp 4185 6763
imp 6764 89
imp 6765 89
imp 422 6766
imp 6767 89
imp 6768 89
all 6769
imp 6770 89
imp 6771 89
all 6772
imp 6773 89
imp 6774 559
imp 6775 89
imp 6776 89
imp 3893 6777
imp 6778 89
imp 6779 89
imp 6750 6780
imp 6781 89
imp 6782 89
all 6783
imp 6784 89
imp 6785 89
all 6786
imp 6787 89
imp 6788 89
all 6789
imp 6790 89
imp 6791 89
all 6792
imp 6793 89
imp 6748 6794
imp 6795 89
imp 6743 6796
imp 6797 89
= 674 584
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
imp 6803 104
imp 6802 591
imp 6805 89
imp 6804 6806
imp 6807 89
imp 6808 89
imp 6798 6809
imp 6810 89
imp 6811 89
all 6812
imp 6813 89
imp 6814 886
imp 6738 6815
imp 6696 6816
all 6817
all 6818
+ 2741 1
= 6820 241
imp 6821 89
all 6822
imp 6823 89
imp 6824 191
= 451 2740
imp 6826 89
all 6827
imp 6828 89
= 2285 2482
= 169 4896
imp 6831 89
all 6832
imp 6833 89
imp 6834 447
all 6835
all 6836
s 3451
* 6838 5
s 6839
= 451 6840
imp 6841 89
all 6842
imp 6843 89
* 1 6840
+ 6845 240
= 17 6846
imp 6847 89
all 6848
imp 6849 89
imp 6850 89
imp 6844 6851
imp 6852 89
imp 6853 89
imp 6837 6854
imp 6855 89
imp 6856 89
imp 422 6857
imp 6858 89
imp 6859 89
all 6860
imp 6861 89
imp 6862 89
all 6863
imp 6864 89
imp 6865 2359
imp 6866 89
imp 6867 89
imp 6830 6868
imp 6869 89
imp 6870 89
all 6871
imp 6872 89
imp 6873 89
all 6874
imp 6875 89
imp 6876 89
all 6877
imp 6878 89
imp 6879 89
all 6880
imp 6881 89
imp 6829 6882
imp 6883 89
imp 6825 6884
imp 6885 89
imp 6886 2393
imp 6887 89
imp 6888 89
all 6889
imp 6890 89
= 4268 241
imp 6892 89
all 6893
imp 6894 89
imp 6895 191
= 451 931
imp 6897 89
all 6898
imp 6899 89
= 2285 676
imp 4313 2359
imp 6902 89
imp 6903 89
imp 6901 6904
imp 6905 89
imp 6906 89
all 6907
imp 6908 89
imp 6909 89
all 6910
imp 6911 89
imp 6912 89
all 6913
imp 6914 89
imp 6915 89
all 6916
imp 6917 89
imp 6900 6918
imp 6919 89
imp 6896 6920
imp 6921 89
imp 6922 2437
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
= 4268 240
imp 6928 89
all 6929
imp 6930 89
imp 6931 191
= 769 931
imp 6933 89
all 6934
imp 6935 89
= 774 676
imp 4313 848
imp 6938 89
imp 6939 89
imp 6937 6940
imp 6941 89
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
all 6946
imp 6947 89
imp 6948 89
all 6949
imp 6950 89
imp 6951 89
all 6952
imp 6953 89
imp 6936 6954
imp 6955 89
imp 6932 6956
imp 6957 89
imp 6958 2253
imp 6959 89
imp 6960 89
all 6961
imp 6962 89
imp 6963 886
imp 6927 6964
imp 6891 6965
all 6966
all 6967
all 6968
mp 2450 2982 2982
spec 2449 488 6970
spec 6969 393 6971
spec 6819 127 6972
spec 6621 17 6973
spec 6422 1 6974
mp 6298 6975 2982
mp 6254 6976 2982
mp 4764 6977 2982
refl 127
law 6979
subst 6179 127 25 6978 6980
subst 6178 25 127 6981 5409
subst 5416 135 240 6177 6982
subst 5233 5234 5230 5414 6983
subst 5232 4653 5230 6984 2982
intro 6985
mp 4765 2982 2982
intro 6987
intro 6988
mp 4767 2982 6989
intro 6990
dne 6991
mp 4765 6986 6992
intro 6993
mp 4764 2982 2982
intro 6995
intro 6996
mp 4767 2982 6997
intro 6998
dne 6999
mp 4764 6994 7000
intro 7001
mp 4768 2982 2982
intro 7003
intro 7004
mp 4770 2982 7005
intro 7006
dne 7007
mp 4768 7002 7008
intro 7009
mp 4688 2982 2982
intro 7011
intro 7012
mp 4770 2982 7013
intro 7014
dne 7015
mp 4688 7010 7016
intro 7017
mp 4771 7018 2982
mp 5231 2982 7019
intro 7020
gen 7021
mp 4773 2982 7022
intro 7023
dne 7024
mp 5229 2982 7025
intro 7026
gen 7027
mp 4776 5227 7028
intro 7029
dne 7030
intro 7031
mp 4020 2982 2982
intro 7033
intro 7034
mp 4022 2982 7035
intro 7036
dne 7037
mp 4020 7032 7038
intro 7039
mp 4019 2982 2982
intro 7041
intro 7042
mp 4022 2982 7043
intro 7044
dne 7045
mp 4019 7040 7046
intro 7047
mp 4023 2982 2982
intro 7049
intro 7050
mp 4025 2982 7051
intro 7052
dne 7053
mp 4023 7048 7054
intro 7055
mp 3944 2982 2982
intro 7057
intro 7058
mp 4025 2982 7059
intro 7060
dne 7061
mp 3944 7056 7062
intro 7063
mp 4026 7064 2982
mp 4654 2982 7065
intro 7066
gen 7067
mp 4028 2982 7068
intro 7069
dne 7070
mp 4652 2982 7071
intro 7072
gen 7073
mp 4031 4650 7074
intro 7075
dne 7076
intro 7077
mp 3288 2982 2982
intro 7079
intro 7080
mp 3290 2982 7081
intro 7082
dne 7083
mp 3288 7078 7084
intro 7085
mp 3287 2982 2982
intro 7087
intro 7088
mp 3290 2982 7089
intro 7090
dne 7091
mp 3287 7086 7092
intro 7093
mp 3291 2982 2982
intro 7095
intro 7096
mp 3293 2982 7097
intro 7098
dne 7099
mp 3291 7094 7100
intro 7101
mp 3166 2982 2982
intro 7103
intro 7104
mp 3293 2982 7105
intro 7106
dne 7107
mp 3166 7102 7108
intro 7109
mp 3294 7110 2982
mp 3829 2982 7111
intro 7112
gen 7113
mp 3296 2982 7114
intro 7115
dne 7116
mp 3827 2982 7117
intro 7118
gen 7119
mp 3299 3826 7120
intro 7121
dne 7122
intro 7123
intro 7124
intro 7125
gen 7126
gen 7127
gen 7128
intro 7129
gen 7130
mp 2706 3046 7131
gen 7132
intro 7133
intro 7134
intro 2982
mp 2451 7135 7136
intro 7137
= 239 1979
imp 7139 89
all 7140
imp 7141 89
+ 1984 127
= 17 7143
imp 7144 89
all 7145
imp 7146 89
imp 7147 89
imp 7142 7148
imp 7149 89
= 7 517
imp 7151 89
all 7152
imp 7153 89
= 4563 127
imp 7155 89
all 7156
imp 7157 89
imp 7158 191
= 128 407
imp 7160 89
all 7161
imp 7162 89
= 406 452
imp 4607 562
imp 7165 89
imp 7166 89
imp 7164 7167
imp 7168 89
imp 7169 89
all 7170
imp 7171 89
imp 7172 89
all 7173
imp 7174 89
imp 7175 89
all 7176
imp 7177 89
imp 7178 89
all 7179
imp 7180 89
imp 7163 7181
imp 7182 89
imp 7159 7183
imp 7184 89
imp 7185 2154
imp 7186 89
imp 7187 89
all 7188
imp 7189 89
imp 7190 620
imp 7191 89
imp 7192 89
imp 336 7193
imp 7194 89
imp 7195 89
all 7196
imp 7197 89
imp 7198 89
all 7199
imp 7200 89
imp 7154 7201
all 7202
imp 7203 89
imp 7150 7204
imp 7205 89
imp 7206 89
imp 371 7207
imp 7208 89
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
all 7213
imp 7214 89
imp 1620 191
imp 1688 559
imp 7217 89
imp 7218 89
imp 1664 7219
imp 7220 89
imp 7221 89
imp 1629 7222
imp 7223 89
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
all 7228
imp 7229 89
imp 7230 89
all 7231
imp 7232 89
imp 7233 89
all 7234
imp 7235 89
imp 1627 7236
imp 7237 89
imp 7216 7238
imp 7239 89
= 525 584
imp 7241 89
all 7242
imp 7243 89
imp 7244 89
imp 7245 104
imp 7244 591
imp 7247 89
imp 7246 7248
imp 7249 89
imp 7250 89
imp 7240 7251
imp 7252 89
imp 7253 89
all 7254
imp 7255 89
= 112 8
imp 7257 89
imp 7256 7258
imp 7259 89
imp 7260 89
imp 7215 7261
imp 7262 89
imp 7263 89
all 7264
imp 7265 89
imp 7266 89
all 7267
imp 7268 89
= 7 393
imp 7270 89
all 7271
imp 7272 89
imp 4117 2154
imp 7274 89
imp 7275 89
all 7276
imp 7277 89
imp 7278 620
imp 7279 89
imp 7280 89
imp 336 7281
imp 7282 89
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
all 7287
imp 7288 89
imp 7273 7289
all 7290
imp 7291 89
imp 1776 7292
imp 7293 89
imp 7294 89
imp 371 7295
imp 7296 89
imp 7297 89
all 7298
imp 7299 89
imp 7300 89
all 7301
imp 7302 89
= 920 405
imp 7304 89
all 7305
imp 7306 89
imp 7307 191
+ 405 1
= 7309 517
imp 7310 89
all 7311
imp 7312 89
+ 488 112
= 7314 662
imp 4872 89
imp 1636 7316
imp 7317 89
imp 7318 89
imp 422 7319
imp 7320 89
imp 7321 89
all 7322
imp 7323 89
imp 7324 89
all 7325
imp 7326 89
imp 7327 559
imp 7328 89
imp 7329 89
imp 966 7330
imp 7331 89
imp 7332 89
imp 7315 7333
imp 7334 89
imp 7335 89
all 7336
imp 7337 89
imp 7338 89
all 7339
imp 7340 89
imp 7341 89
all 7342
imp 7343 89
imp 7344 89
all 7345
imp 7346 89
imp 7313 7347
imp 7348 89
imp 7308 7349
imp 7350 89
= 405 584
imp 7352 89
all 7353
imp 7354 89
imp 7355 89
imp 7356 104
imp 7355 591
imp 7358 89
imp 7357 7359
imp 7360 89
imp 7361 89
imp 7351 7362
imp 7363 89
imp 7364 89
all 7365
imp 7366 89
imp 7367 3289
imp 7368 89
imp 7369 89
imp 7303 7370
imp 7371 89
imp 7372 89
all 7373
imp 7374 89
imp 7375 89
all 7376
imp 7377 89
* 526 112
s 7379
= 169 7380
imp 7381 89
all 7382
imp 7383 89
* 1 7380
+ 7385 17
= 127 7386
imp 7387 89
all 7388
imp 7389 89
imp 7390 89
imp 7384 7391
imp 7392 89
* 2274 112
s 7394
= 603 7395
imp 7396 89
all 7397
imp 7398 89
* 1 7395
+ 7400 18
= 127 7401
imp 7402 89
all 7403
imp 7404 89
imp 7405 89
imp 7399 7406
imp 7407 89
imp 7408 89
imp 7367 7409
imp 7410 89
imp 7411 89
imp 7393 7412
imp 7413 89
imp 7414 89
all 7415
imp 7416 89
imp 7417 89
all 7418
= 239 238
imp 7420 89
all 7421
imp 7422 89
spec 2204 112 2982
spec 92 261 2982
mp 7423 7424 7425
= 7 488
imp 7427 89
all 7428
imp 7429 89
imp 4233 2154
imp 7431 89
imp 7432 89
all 7433
imp 7434 89
imp 7435 620
imp 7436 89
imp 7437 89
imp 336 7438
imp 7439 89
imp 7440 89
all 7441
imp 7442 89
imp 7443 89
all 7444
imp 7445 89
imp 7430 7446
all 7447
imp 7448 89
imp 1881 7449
imp 7450 89
imp 7451 89
imp 371 7452
imp 7453 89
imp 7454 89
all 7455
imp 7456 89
imp 7457 89
all 7458
imp 7459 89
= 395 517
imp 7461 89
all 7462
imp 7463 89
imp 7464 191
= 5249 393
imp 7466 89
all 7467
imp 7468 89
+ 662 112
= 7470 407
= 239 941
imp 7472 89
all 7473
imp 7474 89
+ 946 127
= 17 7476
imp 7477 89
all 7478
imp 7479 89
imp 7480 89
imp 7475 7481
imp 7482 89
imp 7483 89
imp 938 7484
imp 7485 89
imp 7486 89
imp 422 7487
imp 7488 89
imp 7489 89
all 7490
imp 7491 89
imp 7492 89
all 7493
imp 7494 89
imp 7495 559
imp 7496 89
imp 7497 89
imp 480 7498
imp 7499 89
imp 7500 89
imp 7471 7501
imp 7502 89
imp 7503 89
all 7504
imp 7505 89
imp 7506 89
all 7507
imp 7508 89
imp 7509 89
all 7510
imp 7511 89
imp 7512 89
all 7513
imp 7514 89
imp 7469 7515
imp 7516 89
imp 7465 7517
imp 7518 89
= 517 584
imp 7520 89
all 7521
imp 7522 89
imp 7523 89
imp 7524 104
imp 7523 591
imp 7526 89
imp 7525 7527
imp 7528 89
imp 7529 89
imp 7519 7530
imp 7531 89
imp 7532 89
all 7533
imp 7534 89
imp 7535 4021
imp 7536 89
imp 7537 89
imp 7460 7538
imp 7539 89
imp 7540 89
all 7541
imp 7542 89
imp 7543 89
all 7544
imp 7545 89
= 7 662
imp 7547 89
all 7548
imp 7549 89
imp 7550 4804
all 7551
imp 7552 89
imp 504 7553
imp 7554 89
imp 7555 89
imp 371 7556
imp 7557 89
imp 7558 89
all 7559
imp 7560 89
imp 7561 89
all 7562
imp 7563 89
= 2832 393
imp 7565 89
all 7566
imp 7567 89
imp 7568 191
+ 393 1
= 7570 488
imp 7571 89
all 7572
imp 7573 89
+ 407 112
= 7575 811
= 239 455
imp 7577 89
all 7578
imp 7579 89
+ 460 127
= 17 7581
imp 7582 89
all 7583
imp 7584 89
imp 7585 89
imp 7580 7586
imp 7587 89
imp 7588 89
imp 450 7589
imp 7590 89
imp 7591 89
imp 422 7592
imp 7593 89
imp 7594 89
all 7595
imp 7596 89
imp 7597 89
all 7598
imp 7599 89
imp 7600 559
imp 7601 89
imp 7602 89
imp 2876 7603
imp 7604 89
imp 7605 89
imp 7576 7606
imp 7607 89
imp 7608 89
all 7609
imp 7610 89
imp 7611 89
all 7612
imp 7613 89
imp 7614 89
all 7615
imp 7616 89
imp 7617 89
all 7618
imp 7619 89
imp 7574 7620
imp 7621 89
imp 7569 7622
imp 7623 89
= 393 584
imp 7625 89
all 7626
imp 7627 89
imp 7628 89
imp 7629 104
imp 7628 591
imp 7631 89
imp 7630 7632
imp 7633 89
imp 7634 89
imp 7624 7635
imp 7636 89
imp 7637 89
all 7638
imp 7639 89
imp 7640 4766
imp 7641 89
imp 7642 89
imp 7564 7643
imp 7644 89
imp 7645 89
all 7646
imp 7647 89
imp 7648 89
all 7649
imp 7650 89
imp 1742 7449
imp 7652 89
imp 7653 89
imp 371 7654
imp 7655 89
imp 7656 89
all 7657
imp 7658 89
imp 7659 89
all 7660
imp 7661 89
= 240 25
imp 7663 89
imp 7535 7664
imp 7665 89
imp 7666 89
imp 7662 7667
imp 7668 89
imp 7669 89
all 7670
imp 7671 89
spec 7649 5 2982
spec 7670 1 2982
= 240 364
imp 7675 89
all 7676
imp 7677 89
imp 7678 89
imp 362 7679
imp 7680 89
= 372 1979
imp 7682 89
all 7683
imp 7684 89
+ 1984 112
= 240 7686
imp 7687 89
all 7688
imp 7689 89
imp 7690 89
imp 7685 7691
imp 7692 89
= 517 329
imp 7694 89
all 7695
imp 7696 89
imp 7697 89
imp 327 7698
imp 7699 89
= 517 612
imp 7701 89
all 7702
imp 7703 89
imp 7704 89
imp 610 7705
imp 7706 89
imp 7707 89
imp 7190 7708
imp 7709 89
imp 7710 89
imp 7700 7711
imp 7712 89
imp 7713 89
all 7714
imp 7715 89
imp 7716 89
all 7717
imp 7718 89
imp 7154 7719
all 7720
imp 7721 89
imp 7693 7722
imp 7723 89
imp 7724 89
imp 7681 7725
imp 7726 89
imp 7727 89
all 7728
imp 7729 89
spec 7301 112 2982
* 51 112
s 7732
= 356 7733
imp 7734 89
all 7735
imp 7736 89
* 1 7733
+ 7738 0
= 127 7739
imp 7740 89
all 7741
imp 7742 89
imp 7743 89
imp 7737 7744
imp 7745 89
* 261 525
s 7747
= 169 7748
imp 7749 89
all 7750
imp 7751 89
* 1 7748
+ 7753 17
= 405 7754
imp 7755 89
all 7756
imp 7757 89
imp 7758 89
imp 7752 7759
imp 7760 89
* 604 525
s 7762
= 603 7763
imp 7764 89
all 7765
imp 7766 89
* 1 7763
+ 7768 18
= 405 7769
imp 7770 89
all 7771
imp 7772 89
imp 7773 89
imp 7767 7774
imp 7775 89
imp 7776 89
imp 2222 7777
imp 7778 89
imp 7779 89
imp 7761 7780
imp 7781 89
imp 7782 89
all 7783
imp 7784 89
imp 7785 89
all 7786
imp 7787 89
imp 661 7788
all 7789
imp 7790 89
imp 7393 7791
imp 7792 89
imp 7793 89
imp 7746 7794
imp 7795 89
spec 7728 17 2982
mp 7746 2982 2982
mp 7393 2982 2982
= 7 919
imp 7800 89
all 7801
imp 7802 89
* 261 405
s 7804
= 169 7805
imp 7806 89
all 7807
imp 7808 89
* 1 7805
+ 7810 17
= 517 7811
imp 7812 89
all 7813
imp 7814 89
imp 7815 89
imp 7809 7816
imp 7817 89
* 604 405
s 7819
= 603 7820
imp 7821 89
all 7822
imp 7823 89
* 1 7820
+ 7825 18
= 517 7826
imp 7827 89
all 7828
imp 7829 89
imp 7830 89
imp 7824 7831
imp 7832 89
imp 7833 89
imp 7190 7834
imp 7835 89
imp 7836 89
imp 7818 7837
imp 7838 89
imp 7839 89
all 7840
imp 7841 89
imp 7842 89
all 7843
imp 7844 89
imp 7803 7845
spec 7846 1 2982
= 7309 1615
imp 7848 89
all 7849
imp 7850 89
= 5249 5
imp 7852 89
all 7853
imp 7854 89
imp 7855 186
imp 521 7856
= 372 5
imp 7858 89
all 7859
imp 7860 89
imp 108 7861
imp 1804 7862
all 7863
spec 125 193 2982
spec 7864 525 7865
spec 7857 526 7866
mp 661 7867 2982
spec 102 525 2982
mp 7851 7868 7869
mp 2470 7847 7870
intro 7871
gen 7872
mp 7790 7799 7873
intro 7874
mp 7793 7798 7875
intro 7876
mp 7796 7797 7877
intro 7878
mp 7730 7731 7879
intro 7880
mp 7303 2982 7881
mp 7367 2982 2982
= 451 7395
imp 7884 89
all 7885
imp 7886 89
+ 7400 240
= 127 7888
imp 7889 89
all 7890
imp 7891 89
imp 7892 89
imp 7887 7893
imp 7894 89
* 2628 127
s 7896
= 763 7897
imp 7898 89
all 7899
imp 7900 89
* 1 7897
+ 7902 525
= 240 7903
imp 7904 89
all 7905
imp 7906 89
imp 7907 89
imp 7901 7908
imp 7909 89
= 7 7897
imp 7911 89
all 7912
imp 7913 89
+ 7902 5
= 240 7915
imp 7916 89
all 7917
imp 7918 89
imp 7919 89
imp 7914 7920
imp 7921 89
imp 7922 6286
imp 7910 7923
* 3047 240
s 7925
= 169 7926
imp 7927 89
all 7928
imp 7929 89
* 1 7926
+ 7931 17
= 525 7932
imp 7933 89
all 7934
imp 7935 89
imp 7936 89
imp 7930 7937
imp 7938 89
= 7 7926
imp 7940 89
all 7941
imp 7942 89
+ 7931 5
= 525 7944
imp 7945 89
all 7946
imp 7947 89
imp 7948 89
imp 7943 7949
imp 7950 89
imp 7951 104
imp 7939 7952
all 7953
= 7 7748
imp 7955 89
all 7956
imp 7957 89
+ 7753 5
= 405 7959
imp 7960 89
all 7961
imp 7962 89
imp 7963 89
imp 7958 7964
imp 7965 89
imp 7966 104
imp 7761 7967
all 7968
all 7969
= 517 341
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
imp 340 7975
imp 7976 89
imp 7977 104
imp 7700 7978
all 7979
all 7980
all 7981
spec 354 112 2982
spec 7982 17 7983
spec 7970 241 7984
spec 7954 127 7985
spec 7924 8 7986
mp 7895 7987 2982
mp 7408 7988 2982
mp 3288 7883 7989
intro 7990
mp 7369 7882 7991
intro 7992
mp 7372 7674 7993
intro 7994
mp 7672 7673 7995
intro 7996
intro 7997
mp 7408 2982 2982
intro 7999
intro 8000
mp 7410 2982 8001
intro 8002
dne 8003
mp 7408 7998 8004
intro 8005
intro 7883
intro 8007
mp 7410 2982 8008
intro 8009
dne 8010
mp 7367 8006 8011
intro 8012
mp 7411 2982 2982
intro 8014
intro 8015
mp 7413 2982 8016
intro 8017
dne 8018
mp 7411 8013 8019
intro 8020
intro 7799
intro 8022
mp 7413 2982 8023
intro 8024
dne 8025
mp 7393 8021 8026
intro 8027
mp 7414 8028 2982
mp 7651 2982 8029
intro 8030
gen 8031
mp 7416 2982 8032
intro 8033
dne 8034
mp 7546 2982 8035
intro 8036
gen 8037
mp 7419 7426 8038
intro 8039
dne 8040
intro 8041
mp 2205 2982 2982
intro 8043
intro 8044
mp 2207 2982 8045
intro 8046
dne 8047
mp 2205 8042 8048
intro 8049
mp 388 2982 2982
intro 8051
intro 8052
mp 2207 2982 8053
intro 8054
dne 8055
mp 388 8050 8056
intro 8057
mp 2208 2982 2982
intro 8059
intro 8060
mp 2210 2982 8061
intro 8062
dne 8063
mp 2208 8058 8064
intro 8065
mp 371 2982 2982
intro 8067
intro 8068
mp 2210 2982 8069
intro 8070
dne 8071
mp 371 8066 8072
intro 8073
mp 2211 8074 2982
mp 7378 2982 8075
intro 8076
gen 8077
mp 2213 2982 8078
intro 8079
dne 8080
mp 7269 2982 8081
intro 8082
gen 8083
mp 2216 2982 8084
intro 8085
dne 8086
intro 8087
gen 8088
gen 8089
gen 8090
mp 2273 7138 8091
intro 8092
* 51 17
s 8094
= 239 8095
imp 8096 89
all 8097
imp 8098 89
* 1 8095
+ 8100 127
= 112 8101
imp 8102 89
all 8103
imp 8104 89
imp 8105 89
imp 8099 8106
imp 8107 89
= 7 8095
imp 8109 89
all 8110
imp 8111 89
+ 8100 5
= 112 8113
imp 8114 89
all 8115
imp 8116 89
imp 8117 89
imp 8112 8118
imp 8119 89
imp 8120 2385
imp 8108 8121
= 169 7733
imp 8123 89
all 8124
imp 8125 89
+ 7738 17
= 127 8127
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
imp 8126 8132
imp 8133 89
= 7 7733
imp 8135 89
all 8136
imp 8137 89
+ 7738 5
= 127 8139
imp 8140 89
all 8141
imp 8142 89
imp 8143 89
imp 8138 8144
imp 8145 89
imp 8146 104
imp 8134 8147
all 8148
= 525 329
imp 8150 89
all 8151
imp 8152 89
imp 8153 89
imp 327 8154
imp 8155 89
= 525 341
imp 8157 89
all 8158
imp 8159 89
imp 8160 89
imp 340 8161
imp 8162 89
imp 8163 104
imp 8156 8164
all 8165
all 8166
all 8167
spec 354 5 2982
spec 8168 1 8169
spec 352 0 8170
spec 8149 17 8171
spec 8122 0 8172
mp 914 8173 2982
mp 371 8174 2982
intro 8175
mp 2172 2982 2982
intro 8177
intro 8178
mp 2174 2982 8179
intro 8180
dne 8181
mp 2172 8176 8182
intro 8183
mp 914 2982 2982
intro 8185
intro 8186
mp 2174 2982 8187
intro 8188
dne 8189
mp 914 8184 8190
intro 8191
mp 2175 2982 2982
intro 8193
intro 8194
mp 2177 2982 8195
intro 8196
dne 8197
mp 2175 8192 8198
intro 8199
mp 2177 2982 8069
intro 8201
dne 8202
mp 371 8200 8203
intro 8204
mp 2178 8205 2982
mp 2432 2982 8206
intro 8207
gen 8208
mp 2180 2982 8209
intro 8210
dne 8211
mp 591 2982 8212
intro 8213
gen 8214
mp 2183 2982 8215
intro 8216
dne 8217
intro 8218
gen 8219
gen 8220
mp 2187 8093 8221
intro 8222
imp 918 2913
all 8224
imp 8225 89
imp 2016 8226
imp 8227 89
imp 8228 89
imp 371 8229
imp 8230 89
imp 8231 89
all 8232
imp 8233 89
imp 8234 89
all 8235
imp 8236 89
= 451 0
imp 8238 89
all 8239
imp 8240 89
imp 8241 191
= 2 240
imp 8243 89
all 8244
imp 8245 89
= 1969 517
= 451 820
imp 8248 89
all 8249
imp 8250 89
+ 825 240
= 17 8252
imp 8253 89
all 8254
imp 8255 89
imp 8256 89
imp 8251 8257
imp 8258 89
imp 8259 89
imp 818 8260
imp 8261 89
imp 8262 89
imp 422 8263
imp 8264 89
imp 8265 89
all 8266
imp 8267 89
imp 8268 89
all 8269
imp 8270 89
imp 8271 2072
imp 8272 89
imp 8273 89
imp 8247 8274
imp 8275 89
imp 8276 89
all 8277
imp 8278 89
imp 8279 89
all 8280
imp 8281 89
imp 8282 89
all 8283
imp 8284 89
imp 8285 89
all 8286
imp 8287 89
imp 8246 8288
imp 8289 89
imp 8242 8290
imp 8291 89
imp 8292 2104
imp 8293 89
imp 8294 89
all 8295
imp 8296 89
imp 8297 887
imp 8298 89
imp 8299 89
imp 8237 8300
imp 8301 89
imp 8302 89
all 8303
imp 8304 89
imp 8305 89
all 8306
imp 2131 631
all 8308
imp 8309 89
imp 2127 8310
imp 8311 89
imp 8312 89
imp 371 8313
imp 8314 89
imp 8315 89
all 8316
imp 8317 89
imp 8318 89
all 8319
imp 8320 89
imp 918 748
all 8322
imp 8323 89
imp 2016 8324
imp 8325 89
imp 8326 89
imp 371 8327
imp 8328 89
imp 8329 89
all 8330
imp 8331 89
imp 8332 89
all 8333
imp 8334 89
= 763 0
imp 8336 89
all 8337
imp 8338 89
imp 8339 191
= 2 525
imp 8341 89
all 8342
imp 8343 89
= 1969 393
imp 810 2072
imp 8346 89
imp 8347 89
imp 8345 8348
imp 8349 89
imp 8350 89
all 8351
imp 8352 89
imp 8353 89
all 8354
imp 8355 89
imp 8356 89
all 8357
imp 8358 89
imp 8359 89
all 8360
imp 8361 89
imp 8344 8362
imp 8363 89
imp 8340 8364
imp 8365 89
imp 8366 2104
imp 8367 89
imp 8368 89
all 8369
imp 8370 89
imp 8371 887
imp 8372 89
imp 8373 89
imp 8335 8374
imp 8375 89
imp 8376 89
all 8377
imp 8378 89
imp 8379 89
all 8380
imp 8381 89
imp 8321 8382
imp 392 2913
all 8384
imp 8385 89
imp 388 8386
imp 8387 89
imp 8388 89
imp 371 8389
imp 8390 89
imp 8391 89
all 8392
imp 8393 89
imp 8394 89
all 8395
imp 8396 89
imp 7185 596
imp 8398 89
imp 8399 89
all 8400
imp 8401 89
imp 8402 620
imp 8403 89
imp 8404 89
imp 336 8405
imp 8406 89
imp 8407 89
all 8408
imp 8409 89
imp 8410 89
all 8411
imp 8412 89
imp 661 8413
all 8414
imp 8415 89
imp 657 8416
imp 8417 89
imp 8418 89
imp 371 8419
imp 8420 89
imp 8421 89
all 8422
imp 8423 89
imp 8424 89
all 8425
imp 8426 89
= 1616 240
imp 8428 89
all 8429
imp 8430 89
imp 8431 191
= 769 405
imp 8433 89
all 8434
imp 8435 89
= 774 488
imp 1664 848
imp 8438 89
imp 8439 89
imp 8437 8440
imp 8441 89
imp 8442 89
all 8443
imp 8444 89
imp 8445 89
all 8446
imp 8447 89
imp 8448 89
all 8449
imp 8450 89
imp 8451 89
all 8452
imp 8453 89
imp 8436 8454
imp 8455 89
imp 8432 8456
imp 8457 89
imp 8458 880
imp 8459 89
imp 8460 89
all 8461
imp 8462 89
imp 8463 887
imp 8464 89
imp 8465 89
imp 8427 8466
imp 8467 89
imp 8468 89
all 8469
imp 8470 89
imp 8471 89
all 8472
imp 8473 89
imp 8397 8474
all 8475
spec 901 5 2982
spec 8476 0 8477
spec 8383 1 8478
mp 2145 8479 2982
= 5 51
= 17 51
= 13 51
imp 914 8324
imp 8484 89
imp 8485 89
imp 371 8486
imp 8487 89
imp 8488 89
all 8489
imp 8490 89
imp 8491 89
all 8492
imp 8493 89
imp 8494 191
spec 1019 112 2982
spec 8495 5 8496
mp 8237 8497 2982
subst 2966 5 0 8498 2987
= 2 51
imp 8371 1523
spec 2111 112 2982
spec 8501 1 8502
mp 8297 8503 2982
subst 2990 1 51 8504 3010
spec 3 51 2982
subst 8500 51 1 8505 8506
subst 8483 0 5 8499 8507
subst 2385 8 51 8508 2982
intro 8509
mp 886 2982 2982
intro 8511
intro 8512
mp 8298 2982 8513
intro 8514
dne 8515
mp 886 8510 8516
intro 8517
mp 8297 2982 2982
intro 8519
intro 8520
mp 8298 2982 8521
intro 8522
dne 8523
mp 8297 8518 8524
intro 8525
mp 8299 2982 2982
intro 8527
intro 8528
mp 8301 2982 8529
intro 8530
dne 8531
mp 8299 8526 8532
intro 8533
mp 8237 2982 2982
intro 8535
intro 8536
mp 8301 2982 8537
intro 8538
dne 8539
mp 8237 8534 8540
intro 8541
mp 8302 8542 2982
mp 8482 2982 8543
intro 8544
gen 8545
mp 8304 2982 8546
intro 8547
dne 8548
mp 8481 2982 8549
intro 8550
gen 8551
mp 8307 8480 8552
intro 8553
dne 8554
intro 8555
gen 8556
gen 8557
mp 2148 8223 8558
intro 8559
imp 2063 1967
imp 1754 2037
imp 8562 89
imp 8563 89
imp 2069 8564
imp 8565 89
imp 8566 89
all 8567
imp 8568 89
imp 8569 89
all 8570
imp 8571 89
imp 8572 89
all 8573
imp 8574 89
imp 8575 89
all 8576
imp 8577 89
imp 2068 8578
imp 8579 89
imp 8561 8580
imp 8581 89
= 239 0
imp 8583 89
all 8584
imp 8585 89
imp 8586 591
= 2 127
imp 8588 89
all 8589
imp 8590 89
= 1969 405
imp 2028 1899
imp 8593 89
imp 8594 89
imp 1869 8595
imp 8596 89
imp 8597 89
imp 8592 8598
imp 8599 89
imp 8600 89
all 8601
imp 8602 89
imp 8603 89
all 8604
imp 8605 89
imp 8606 89
all 8607
imp 8608 89
imp 8609 89
all 8610
imp 8611 89
imp 8591 8612
imp 8613 89
imp 8587 8614
imp 8615 89
imp 8586 191
imp 1869 2072
imp 8618 89
imp 8619 89
imp 8592 8620
imp 8621 89
imp 8622 89
all 8623
imp 8624 89
imp 8625 89
all 8626
imp 8627 89
imp 8628 89
all 8629
imp 8630 89
imp 8631 89
all 8632
imp 8633 89
imp 8591 8634
imp 8635 89
imp 8617 8636
imp 8637 89
imp 8638 104
imp 8616 8639
imp 8241 591
imp 8271 8595
imp 8642 89
imp 8643 89
imp 8247 8644
imp 8645 89
imp 8646 89
all 8647
imp 8648 89
imp 8649 89
all 8650
imp 8651 89
imp 8652 89
all 8653
imp 8654 89
imp 8655 89
all 8656
imp 8657 89
imp 8246 8658
imp 8659 89
imp 8641 8660
imp 8661 89
imp 8292 104
imp 8662 8663
all 8664
= 763 112
imp 8666 89
all 8667
imp 8668 89
imp 8669 591
= 113 525
imp 8671 89
all 8672
imp 8673 89
= 1844 393
imp 810 1902
imp 8676 89
imp 8677 89
imp 8675 8678
imp 8679 89
imp 8680 89
all 8681
imp 8682 89
imp 8683 89
all 8684
imp 8685 89
imp 8686 89
all 8687
imp 8688 89
imp 8689 89
all 8690
imp 8691 89
imp 8674 8692
imp 8693 89
imp 8670 8694
imp 8695 89
imp 8669 191
imp 810 1927
imp 8698 89
imp 8699 89
imp 8675 8700
imp 8701 89
imp 8702 89
all 8703
imp 8704 89
imp 8705 89
all 8706
imp 8707 89
imp 8708 89
all 8709
imp 8710 89
imp 8711 89
all 8712
imp 8713 89
imp 8674 8714
imp 8715 89
imp 8697 8716
imp 8717 89
imp 8718 104
imp 8696 8719
all 8720
all 8721
spec 1953 17 2982
spec 8722 0 8723
spec 8665 1 8724
spec 8640 51 8725
mp 2093 8726 2982
spec 2058 17 2982
mp 8582 8727 8728
+ 0 0
= 0 8730
spec 2095 0 2982
= 1 8730
add0 0
law 8734
refl 8730
law 8736
subst 8733 8730 0 8735 8737
mp 8731 8732 8738
intro 8739
mp 2097 2982 8740
subst 2430 1 51 8729 8741
intro 8742
mp 2100 2982 2982
intro 8744
intro 8745
mp 2102 2982 8746
intro 8747
dne 8748
mp 2100 8743 8749
intro 8750
mp 2098 2982 2982
intro 8752
intro 8753
mp 2102 2982 8754
intro 8755
dne 8756
mp 2098 8751 8757
intro 8758
mp 2103 2982 2982
intro 8760
intro 8761
mp 2105 2982 8762
intro 8763
dne 8764
mp 2103 8759 8765
intro 8766
mp 2093 2982 2982
intro 8768
intro 8769
mp 2105 2982 8770
intro 8771
dne 8772
mp 2093 8767 8773
intro 8774
mp 2106 8775 2982
mp 8481 2982 8776
intro 8777
gen 8778
mp 2108 2982 8779
intro 8780
dne 8781
intro 8782
gen 8783
gen 8784
mp 2112 8560 8785
intro 8786
spec 1509 1 2982
imp 1028 1967
= 2 17
imp 8790 89
all 8791
imp 8792 89
= 1969 240
= 451 1763
imp 8795 89
all 8796
imp 8797 89
+ 1768 240
= 17 8799
imp 8800 89
all 8801
imp 8802 89
imp 8803 89
imp 8798 8804
imp 8805 89
imp 8806 89
imp 1761 8807
imp 8808 89
imp 8809 89
imp 422 8810
imp 8811 89
imp 8812 89
all 8813
imp 8814 89
imp 8815 89
all 8816
imp 8817 89
imp 8818 2037
imp 8819 89
imp 8820 89
imp 8794 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
imp 8829 89
all 8830
imp 8831 89
imp 8832 89
all 8833
imp 8834 89
imp 8793 8835
imp 8836 89
imp 8789 8837
imp 8838 89
* 55 51
= 8840 1
+ 0 5
= 8842 5
+ 0 17
= 8844 17
= 8840 5
imp 8846 8582
imp 1571 8847
imp 1043 8848
imp 1609 8849
imp 8845 8850
= 1969 112
= 451 528
imp 8853 89
all 8854
imp 8855 89
+ 533 240
= 17 8857
imp 8858 89
all 8859
imp 8860 89
imp 8861 89
imp 8856 8862
imp 8863 89
imp 8864 89
imp 524 8865
imp 8866 89
imp 8867 89
imp 422 8868
imp 8869 89
imp 8870 89
all 8871
imp 8872 89
imp 8873 89
all 8874
imp 8875 89
imp 8586 1967
imp 1869 2037
imp 8878 89
imp 8879 89
imp 8592 8880
imp 8881 89
imp 8882 89
all 8883
imp 8884 89
imp 8885 89
all 8886
imp 8887 89
imp 8888 89
all 8889
imp 8890 89
imp 8891 89
all 8892
imp 8893 89
imp 8591 8894
imp 8895 89
imp 8877 8896
imp 8897 89
imp 2030 8898
imp 553 8899
imp 2028 8900
imp 8876 8901
imp 8852 8902
all 8903
+ 0 127
= 8905 127
= 17 7686
imp 8907 89
all 8908
imp 8909 89
imp 8910 89
imp 7685 8911
imp 8912 89
imp 8913 89
imp 1977 8914
imp 8915 89
imp 8916 89
imp 422 8917
imp 8918 89
imp 8919 89
all 8920
imp 8921 89
imp 8922 89
all 8923
imp 8924 89
imp 8241 1967
imp 8271 2037
imp 8927 89
imp 8928 89
imp 8247 8929
imp 8930 89
imp 8931 89
all 8932
imp 8933 89
imp 8934 89
all 8935
imp 8936 89
imp 8937 89
all 8938
imp 8939 89
imp 8940 89
all 8941
imp 8942 89
imp 8246 8943
imp 8944 89
imp 8926 8945
imp 8946 89
imp 2030 8947
imp 8925 8948
imp 2028 8949
imp 2004 8950
imp 8906 8951
all 8952
all 8953
imp 8339 1967
imp 810 2037
imp 8956 89
imp 8957 89
imp 8345 8958
imp 8959 89
imp 8960 89
all 8961
imp 8962 89
imp 8963 89
all 8964
imp 8965 89
imp 8966 89
all 8967
imp 8968 89
imp 8969 89
all 8970
imp 8971 89
imp 8344 8972
imp 8973 89
imp 8955 8974
imp 8975 89
imp 2030 8976
imp 553 8977
imp 2028 8978
imp 8818 8979
imp 8794 8980
all 8981
all 8982
all 8983
= 1616 0
imp 8985 89
all 8986
imp 8987 89
imp 8988 1621
= 2 405
imp 8990 89
all 8991
imp 8992 89
= 1969 488
imp 2028 1694
imp 8995 89
imp 8996 89
imp 1664 8997
imp 8998 89
imp 8999 89
imp 8994 9000
imp 9001 89
imp 9002 89
all 9003
imp 9004 89
imp 9005 89
all 9006
imp 9007 89
imp 9008 89
all 9009
imp 9010 89
imp 9011 89
all 9012
imp 9013 89
imp 8993 9014
imp 9015 89
imp 8989 9016
imp 9017 89
imp 555 9018
imp 553 9019
imp 2028 9020
imp 1754 9021
imp 2069 9022
all 9023
all 9024
all 9025
all 9026
= 1719 405
= 920 525
imp 9029 89
all 9030
imp 9031 89
imp 9032 1621
= 1623 517
imp 9034 89
all 9035
imp 9036 89
= 1628 662
imp 966 1697
imp 9039 89
imp 9040 89
imp 9038 9041
imp 9042 89
imp 9043 89
all 9044
imp 9045 89
imp 9046 89
all 9047
imp 9048 89
imp 9049 89
all 9050
imp 9051 89
imp 9052 89
all 9053
imp 9054 89
imp 9037 9055
imp 9056 89
imp 9033 9057
imp 9058 89
imp 555 9059
imp 553 9060
imp 1788 9061
imp 1869 9062
imp 9028 9063
all 9064
all 9065
all 9066
all 9067
all 9068
spec 1965 5 2982
spec 9069 0 9070
spec 9027 51 9071
spec 8984 5 9072
spec 8954 1 9073
spec 8904 51 9074
spec 8851 1 9075
spec 3 5 2982
mp 8843 9076 9077
mp 1469 9078 2982
mp 1043 9079 2982
mp 1469 9080 2982
* 357 51
= 9082 1
spec 53 1 2982
= 9082 52
spec 56 1 2982
refl 8840
law 9087
subst 9085 55 1 9086 9088
subst 9083 52 1 9084 9089
mp 8841 9081 9090
mp 8839 2982 9091
intro 9092
gen 9093
mp 1508 8788 9094
intro 9095
dne 9096
gen 9097
mp 2059 8787 9098
intro 9099
= 1616 405
imp 9101 89
all 9102
imp 9103 89
spec 181 525 2982
= 7309 5
imp 9106 89
all 9107
imp 9108 89
= 920 5
imp 9110 89
all 9111
imp 9112 89
imp 9109 9113
imp 7307 9114
= 395 17
imp 9116 89
all 9117
imp 9118 89
= 395 5
imp 9120 89
all 9121
imp 9122 89
imp 108 9123
imp 9119 9124
all 9125
spec 125 526 2982
spec 9126 240 9127
spec 9115 525 9128
mp 1620 9129 2982
spec 1625 112 2982
mp 1720 9131 2982
intro 9132
mp 1627 9130 9133
mp 9104 9105 9134
intro 9135
dne 9136
intro 9137
mp 1622 2982 9138
+ 517 525
= 9140 393
= 372 1729
imp 9142 89
all 9143
imp 9144 89
+ 1734 112
= 17 9146
imp 9147 89
all 9148
imp 9149 89
imp 9150 89
imp 9145 9151
imp 9152 89
imp 9153 89
imp 1727 9154
imp 9155 89
imp 9156 89
imp 422 9157
imp 9158 89
imp 9159 89
all 9160
imp 9161 89
imp 9162 89
all 9163
imp 9164 89
* 59 405
= 9166 17
imp 9167 89
imp 9165 9168
imp 9169 89
imp 9170 89
imp 845 9171
imp 9172 89
imp 9173 89
imp 810 9174
imp 9175 89
imp 9176 89
imp 9141 9177
imp 9178 89
imp 9179 89
all 9180
imp 9181 89
imp 9182 89
all 9183
imp 9184 89
imp 9185 89
all 9186
imp 9187 89
spec 1712 112 2982
+ 405 240
= 9190 517
= 1616 820
imp 9192 89
all 9193
imp 9194 89
+ 825 405
= 17 9196
imp 9197 89
all 9198
imp 9199 89
imp 9200 89
imp 9195 9201
imp 9202 89
imp 9203 89
imp 818 9204
imp 9205 89
imp 9206 89
imp 422 9207
imp 9208 89
imp 9209 89
all 9210
imp 9211 89
imp 9212 89
all 9213
imp 9214 89
= 372 1763
imp 9216 89
all 9217
imp 9218 89
+ 1768 112
= 17 9220
imp 9221 89
all 9222
imp 9223 89
imp 9224 89
imp 9219 9225
imp 9226 89
imp 9227 89
imp 1761 9228
imp 9229 89
imp 9230 89
imp 422 9231
imp 9232 89
imp 9233 89
all 9234
imp 9235 89
imp 9236 89
all 9237
imp 9238 89
* 59 525
= 9240 127
imp 9241 89
imp 9239 9242
imp 9243 89
imp 9244 89
imp 516 9245
imp 9246 89
imp 9247 89
imp 9215 9248
imp 9249 89
imp 9250 89
imp 9191 9251
imp 9252 89
imp 9253 89
all 9254
imp 9255 89
imp 9256 89
all 9257
imp 9258 89
spec 9186 17 2982
+ 525 127
= 9261 405
= 763 491
imp 9263 89
all 9264
imp 9265 89
+ 496 525
= 17 9267
imp 9268 89
all 9269
imp 9270 89
imp 9271 89
imp 9266 9272
imp 9273 89
imp 9274 89
imp 487 9275
imp 9276 89
imp 9277 89
imp 422 9278
imp 9279 89
imp 9280 89
all 9281
imp 9282 89
imp 9283 89
all 9284
imp 9285 89
* 70 240
= 9287 112
imp 9288 89
imp 8925 9289
imp 9290 89
imp 9291 89
imp 1754 9292
imp 9293 89
imp 9294 89
imp 9286 9295
imp 9296 89
imp 9297 89
imp 9262 9298
imp 9299 89
imp 9300 89
all 9301
imp 9302 89
spec 9257 5 2982
spec 9301 1 2982
mp 1720 2982 2982
mp 1754 2982 2982
mp 1788 2982 2982
mp 553 2982 2982
mp 555 9309 2982
intro 9310
mp 558 9308 9311
intro 9312
mp 1807 9307 9313
intro 9314
mp 1810 9306 9315
intro 9316
mp 1813 9305 9317
intro 9318
mp 9303 9304 9319
intro 9320
mp 9259 9260 9321
intro 9322
mp 9188 9189 9323
intro 9324
intro 9325
mp 1715 9139 9326
intro 9327
intro 9328
intro 9329
intro 9330
intro 9331
intro 9332
gen 9333
gen 9334
gen 9335
gen 9336
gen 9337
gen 9338
gen 9339
mp 1966 9100 9340
intro 9341
imp 1838 89
= 451 5
imp 9344 89
all 9345
imp 9346 89
imp 9347 89
= 8 240
imp 9349 89
all 9350
imp 9351 89
imp 9348 9352
spec 1023 112 2982
spec 9353 17 9354
mp 9343 9355 2982
imp 9239 89
all 9357
spec 1509 127 2982
= 112 17
= 127 112
imp 553 89
all 9362
spec 1509 17 2982
= 240 127
= 69 193
imp 9366 89
all 9367
= 59 0
imp 9369 89
spec 198 59 2982
= 0 59
= 0 1
imp 9373 89
imp 1056 9374
spec 189 0 2982
spec 9375 59 9376
= 356 148
imp 9378 89
all 9379
imp 9380 89
imp 1056 9381
imp 1269 9382
spec 1063 5 2982
spec 9383 1 9384
= 372 491
imp 9386 89
all 9387
imp 9388 89
+ 496 112
= 17 9390
imp 9391 89
all 9392
imp 9393 89
imp 9394 89
imp 9389 9395
imp 9396 89
imp 9397 89
imp 487 9398
imp 9399 89
imp 9400 89
imp 422 9401
imp 9402 89
imp 9403 89
all 9404
imp 9405 89
imp 9406 89
all 9407
imp 9408 89
imp 9409 1056
spec 1584 525 2982
spec 9410 5 9411
mp 1893 9412 2982
mp 1052 9385 9413
imp 8925 1056
spec 1584 112 2982
spec 9415 1 9416
mp 553 9417 2982
mp 1056 9414 9418
mp 1060 9377 9419
= 1 69
refl 59
law 9422
subst 9421 59 0 2982 9423
mp 9372 9420 9424
intro 9425
mp 9370 9371 9426
= 525 240
* 525 193
* 240 193
= 9429 9430
* 405 193
= 9432 9429
= 405 525
imp 9433 9434
* 517 193
= 9436 221
= 517 5
imp 9437 9438
all 9439
spec 229 525 2982
spec 9440 240 9441
spec 9435 1 9442
* 405 1
* 525 1
= 9444 9445
* 405 1144
= 9447 1
* 69 525
* 240 69
* 1144 405
= 9451 1
* 69 240
* 1144 525
= 9454 1
* 17 240
* 5 9456
* 525 1144
= 1 9458
= 9458 1
* 5 17
* 240 9461
* 17 112
* 525 9463
= 9464 1
* 240 17
* 5 9466
* 525 112
* 17 9468
= 9469 70
* 1 525
= 9445 9471
spec 66 240 2982
spec 9472 17 9473
refl 9467
law 9475
subst 9470 9466 9456 9474 9476
* 5 240
* 9478 17
* 17 525
* 9480 1
* 17 9445
= 9481 9482
* 148 1
* 112 59
= 9484 9485
all 9486
spec 86 5 2982
spec 9487 240 9488
spec 9483 17 9489
* 240 5
* 9491 17
* 525 17
* 9493 112
* 1 112
= 9494 9495
spec 9472 5 9473
refl 9492
law 9498
subst 9496 9491 9478 9497 9499
= 1 9494
* 9493 1
* 525 70
= 9502 9503
* 405 5
* 9505 1
* 405 59
= 9506 9507
all 9508
spec 86 240 2982
spec 9509 5 9510
spec 9504 17 9511
subst 9501 9492 9462 9512 9499
subst 9465 9492 9479 9500 9513
subst 9465 9479 9467 9490 9514
subst 9465 9467 9457 9477 9515
= 9458 9445
= 1065 9495
spec 66 17 2982
spec 9518 5 9519
refl 9450
law 9521
subst 9517 69 9461 9520 9522
subst 9460 9462 9457 9516 9523
subst 9459 9450 9457 9524 9522
* 9461 240
* 9463 1
* 17 1065
= 9527 9528
spec 9487 17 9488
spec 9529 240 9530
= 9454 9471
refl 9453
law 9533
subst 9532 69 9461 9520 9534
subst 9455 9526 9457 9531 9535
subst 9455 9457 9450 9525 9536
= 1 9454
imp 7150 89
imp 1977 9539
imp 9540 89
imp 9541 89
imp 422 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
imp 9547 89
all 9548
imp 9549 89
= 763 820
imp 9551 89
all 9552
imp 9553 89
+ 825 525
= 17 9555
imp 9556 89
all 9557
imp 9558 89
imp 9559 89
imp 9554 9560
imp 9561 89
imp 9562 89
imp 818 9563
imp 9564 89
imp 9565 89
imp 422 9566
imp 9567 89
imp 9568 89
all 9569
imp 9570 89
imp 9571 89
all 9572
imp 9573 89
+ 405 127
= 9575 517
imp 7464 6288
* 59 393
= 9578 17
imp 9579 89
imp 553 9580
imp 9581 89
imp 9582 89
imp 7495 9583
imp 9584 89
imp 9585 89
imp 480 9586
imp 9587 89
imp 9588 89
imp 7471 9589
imp 9590 89
imp 9591 89
all 9592
imp 9593 89
imp 9594 89
all 9595
imp 9596 89
imp 9597 89
all 9598
imp 9599 89
imp 9600 89
all 9601
imp 9602 89
imp 7469 9603
imp 9604 89
imp 9577 9605
imp 9606 89
imp 7568 6365
* 59 488
= 9609 17
imp 9610 89
imp 553 9611
imp 9612 89
imp 9613 89
imp 7600 9614
imp 9615 89
imp 9616 89
imp 2876 9617
imp 9618 89
imp 9619 89
imp 7576 9620
imp 9621 89
imp 9622 89
all 9623
imp 9624 89
imp 9625 89
all 9626
imp 9627 89
imp 9628 89
all 9629
imp 9630 89
imp 9631 89
all 9632
imp 9633 89
imp 7574 9634
imp 9635 89
imp 9608 9636
imp 9637 89
+ 517 240
= 9639 393
= 1616 785
imp 9641 89
all 9642
imp 9643 89
+ 790 405
= 17 9645
imp 9646 89
all 9647
imp 9648 89
imp 9649 89
imp 9644 9650
imp 9651 89
imp 9652 89
imp 782 9653
imp 9654 89
imp 9655 89
imp 422 9656
imp 9657 89
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
all 9662
imp 9663 89
* 1065 525
= 9665 127
imp 9239 9666
imp 9574 9667
imp 9664 9668
imp 9640 9669
imp 9638 9670
= 664 488
imp 9672 89
all 9673
imp 9674 89
imp 9675 6489
+ 488 1
= 9677 662
imp 9678 89
all 9679
imp 9680 89
+ 811 112
= 9682 674
= 239 2851
imp 9684 89
all 9685
imp 9686 89
+ 2856 127
= 17 9688
imp 9689 89
all 9690
imp 9691 89
imp 9692 89
imp 9687 9693
imp 9694 89
imp 9695 89
imp 2849 9696
imp 9697 89
imp 9698 89
imp 422 9699
imp 9700 89
imp 9701 89
all 9702
imp 9703 89
imp 9704 89
all 9705
imp 9706 89
* 59 662
= 9708 17
imp 9709 89
imp 553 9710
imp 9711 89
imp 9712 89
imp 9707 9713
imp 9714 89
imp 9715 89
imp 711 9716
imp 9717 89
imp 9718 89
imp 9683 9719
imp 9720 89
imp 9721 89
all 9722
imp 9723 89
imp 9724 89
all 9725
imp 9726 89
imp 9727 89
all 9728
imp 9729 89
imp 9730 89
all 9731
imp 9732 89
imp 9681 9733
imp 9734 89
imp 9676 9735
imp 9736 89
+ 393 525
= 9738 488
= 920 1639
imp 9740 89
all 9741
imp 9742 89
+ 1644 517
= 17 9744
imp 9745 89
all 9746
imp 9747 89
imp 9748 89
imp 9743 9749
imp 9750 89
imp 9751 89
imp 1636 9752
imp 9753 89
imp 9754 89
imp 422 9755
imp 9756 89
imp 9757 89
all 9758
imp 9759 89
imp 9760 89
all 9761
imp 9762 89
= 9166 240
imp 9165 9764
imp 1688 9765
imp 9763 9766
imp 9739 9767
imp 9737 9768
all 9769
= 517 0
imp 4692 9771
* 59 407
= 9773 17
imp 9774 89
imp 553 9775
imp 9776 89
imp 9777 89
imp 4724 9778
imp 9779 89
imp 9780 89
imp 4607 9781
imp 9782 89
imp 9783 89
imp 4700 9784
imp 9785 89
imp 9786 89
all 9787
imp 9788 89
imp 9789 89
all 9790
imp 9791 89
imp 9792 89
all 9793
imp 9794 89
imp 9795 89
all 9796
imp 9797 89
imp 4698 9798
imp 9799 89
imp 9772 9800
imp 9801 89
+ 488 405
= 9803 662
imp 9409 1690
imp 7327 9805
imp 966 9806
imp 9804 9807
imp 9802 9808
all 9809
all 9810
= 393 0
imp 4978 9812
* 59 811
= 9814 17
imp 9815 89
imp 553 9816
imp 9817 89
imp 9818 89
imp 5010 9819
imp 9820 89
imp 9821 89
imp 4096 9822
imp 9823 89
imp 9824 89
imp 4986 9825
imp 9826 89
imp 9827 89
all 9828
imp 9829 89
imp 9830 89
all 9831
imp 9832 89
imp 9833 89
all 9834
imp 9835 89
imp 9836 89
all 9837
imp 9838 89
imp 4984 9839
imp 9840 89
imp 9813 9841
imp 9842 89
imp 553 9579
imp 7495 9844
imp 480 9845
imp 7471 9846
imp 9843 9847
all 9848
all 9849
all 9850
imp 6545 1621
imp 6577 1694
imp 9853 89
imp 9854 89
imp 4212 9855
imp 9856 89
imp 9857 89
imp 6553 9858
imp 9859 89
imp 9860 89
all 9861
imp 9862 89
imp 9863 89
all 9864
imp 9865 89
imp 9866 89
all 9867
imp 9868 89
imp 9869 89
all 9870
imp 9871 89
imp 6551 9872
imp 9873 89
imp 9852 9874
imp 9875 89
imp 7600 1789
imp 2876 9877
imp 7576 9878
imp 9876 9879
all 9880
all 9881
all 9882
all 9883
= 3849 525
imp 9885 89
all 9886
imp 9887 89
imp 9888 1621
= 1623 452
imp 9890 89
all 9891
imp 9892 89
= 1628 2731
imp 3893 1697
imp 9895 89
imp 9896 89
imp 9894 9897
imp 9898 89
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
all 9903
imp 9904 89
imp 9905 89
all 9906
imp 9907 89
imp 9908 89
all 9909
imp 9910 89
imp 9893 9911
imp 9912 89
imp 9889 9913
imp 9914 89
= 1719 674
imp 711 1790
imp 9916 9917
imp 9915 9918
all 9919
all 9920
all 9921
all 9922
all 9923
spec 1799 517 2982
spec 9924 405 9925
spec 9884 240 9926
spec 9851 127 9927
spec 9811 112 9928
spec 9770 17 9929
spec 9671 5 9930
mp 9607 9931 2982
mp 9576 9932 2982
mp 9574 9933 2982
mp 1869 9934 2982
mp 9550 9935 2982
subst 9538 9453 112 9936 9534
subst 6407 9453 9450 9537 9937
imp 7464 6365
imp 7495 9614
imp 9940 89
imp 9941 89
imp 480 9942
imp 9943 89
imp 9944 89
imp 7471 9945
imp 9946 89
imp 9947 89
all 9948
imp 9949 89
imp 9950 89
all 9951
imp 9952 89
imp 9953 89
all 9954
imp 9955 89
imp 9956 89
all 9957
imp 9958 89
imp 7469 9959
imp 9960 89
imp 9939 9961
imp 9962 89
imp 7568 6489
imp 7600 9713
imp 9965 89
imp 9966 89
imp 2876 9967
imp 9968 89
imp 9969 89
imp 7576 9970
imp 9971 89
imp 9972 89
all 9973
imp 9974 89
imp 9975 89
all 9976
imp 9977 89
imp 9978 89
all 9979
imp 9980 89
imp 9981 89
all 9982
imp 9983 89
imp 7574 9984
imp 9985 89
imp 9964 9986
imp 9987 89
* 1065 405
= 9989 127
imp 9239 9990
imp 9574 9991
imp 9664 9992
imp 9640 9993
imp 9988 9994
imp 9675 9771
imp 9707 9778
imp 9997 89
imp 9998 89
imp 711 9999
imp 10000 89
imp 10001 89
imp 9683 10002
imp 10003 89
imp 10004 89
all 10005
imp 10006 89
imp 10007 89
all 10008
imp 10009 89
imp 10010 89
all 10011
imp 10012 89
imp 10013 89
all 10014
imp 10015 89
imp 9681 10016
imp 10017 89
imp 9996 10018
imp 10019 89
= 1689 240
imp 9165 10021
imp 1688 10022
imp 9763 10023
imp 9739 10024
imp 10020 10025
all 10026
imp 4692 9812
imp 4724 9819
imp 10029 89
imp 10030 89
imp 4607 10031
imp 10032 89
imp 10033 89
imp 4700 10034
imp 10035 89
imp 10036 89
all 10037
imp 10038 89
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
all 10043
imp 10044 89
imp 10045 89
all 10046
imp 10047 89
imp 4698 10048
imp 10049 89
imp 10028 10050
imp 10051 89
imp 9409 9579
imp 7327 10053
imp 966 10054
imp 9804 10055
imp 10052 10056
all 10057
all 10058
= 488 0
imp 4978 10060
* 59 674
= 10062 17
imp 10063 89
imp 553 10064
imp 10065 89
imp 10066 89
imp 5010 10067
imp 10068 89
imp 10069 89
imp 4096 10070
imp 10071 89
imp 10072 89
imp 4986 10073
imp 10074 89
imp 10075 89
all 10076
imp 10077 89
imp 10078 89
all 10079
imp 10080 89
imp 10081 89
all 10082
imp 10083 89
imp 10084 89
all 10085
imp 10086 89
imp 4984 10087
imp 10088 89
imp 10061 10089
imp 10090 89
imp 553 9610
imp 7495 10092
imp 480 10093
imp 7471 10094
imp 10091 10095
all 10096
all 10097
all 10098
spec 9884 525 9926
spec 10099 127 10100
spec 10059 112 10101
spec 10027 17 10102
spec 9995 5 10103
mp 9963 10104 2982
mp 9576 10105 2982
mp 9574 10106 2982
mp 1869 10107 2982
mp 9550 10108 2982
subst 9452 112 9450 9938 10109
* 5 9480
= 1 9451
* 9461 525
spec 9529 525 9530
* 1 405
= 9451 10115
refl 9449
law 10117
subst 10116 69 9461 9520 10118
subst 9452 10113 10111 10114 10119
subst 10112 9449 10111 10120 10118
* 525 9461
* 405 9463
= 10123 1
* 5 9493
* 405 112
* 17 10126
= 10127 70
= 9444 10115
spec 66 525 2982
spec 10129 17 10130
refl 10125
law 10132
subst 10128 9493 9480 10131 10133
* 5 525
* 10135 17
* 17 405
* 10137 1
* 17 9444
= 10138 10139
spec 9487 525 9488
spec 10140 17 10141
* 525 5
* 10143 17
* 405 17
* 10145 112
= 10146 9495
spec 10129 5 10130
refl 10144
law 10149
subst 10147 10143 10135 10148 10150
= 1 10146
* 10145 1
* 405 70
= 10153 10154
* 517 5
* 10156 1
* 517 59
= 10157 10158
all 10159
spec 86 525 2982
spec 10160 5 10161
spec 10155 17 10162
subst 10152 10144 10122 10163 10150
subst 10124 10144 10136 10151 10164
subst 10124 10136 10125 10142 10165
subst 10124 10125 10111 10134 10166
= 9447 9444
* 525 69
refl 10169
law 10170
subst 10168 69 9461 9520 10171
subst 9448 10122 10111 10167 10172
subst 9448 10111 9449 10121 10173
subst 9448 9449 9450 10110 10174
subst 9446 69 193 2982 10175
mp 9431 9443 10176
mp 9428 2982 10177
intro 10178
gen 10179
mp 9368 9427 10180
intro 10181
dne 10182
mp 9365 2982 10183
intro 10184
gen 10185
mp 9363 9364 10186
intro 10187
dne 10188
mp 9361 2982 10189
intro 10190
gen 10191
mp 9358 9359 10192
intro 10193
dne 10194
mp 9360 2982 10195
intro 10196
gen 10197
mp 9358 9359 10198
intro 10199
dne 10200
mp 37 2982 10201
intro 10202
gen 10203
mp 1842 9356 10204
intro 10205
dne 10206
mp 104 2982 10207
intro 10208
= 451 127
imp 10210 89
all 10211
imp 10212 89
imp 10213 191
= 128 240
imp 10215 89
all 10216
imp 10217 89
= 406 517
imp 8271 562
imp 10220 89
imp 10221 89
imp 10219 10222
imp 10223 89
imp 10224 89
all 10225
imp 10226 89
imp 10227 89
all 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
imp 10218 10236
imp 10237 89
imp 10214 10238
imp 10239 89
imp 10240 191
imp 10213 10241
= 763 17
imp 10243 89
all 10244
imp 10245 89
imp 10246 191
= 25 525
imp 10248 89
all 10249
imp 10250 89
= 1719 393
imp 810 1808
imp 10253 89
imp 10254 89
imp 10252 10255
imp 10256 89
imp 10257 89
all 10258
imp 10259 89
imp 10260 89
all 10261
imp 10262 89
imp 10263 89
all 10264
imp 10265 89
imp 10266 89
all 10267
imp 10268 89
imp 10251 10269
imp 10270 89
imp 10247 10271
imp 10272 89
imp 10273 191
imp 10246 10274
all 10275
spec 1833 112 2982
spec 10276 17 10277
spec 10242 1 10278
mp 1838 10279 2982
mp 1948 10280 2982
subst 2990 1 0 10281 3010
spec 10242 5 10278
mp 1838 10283 2982
mp 1923 10284 2982
subst 2430 0 1 10282 10285
mp 104 2982 10286
intro 10287
mp 9343 10209 10288
intro 10289
dne 10290
intro 10291
intro 10292
gen 10293
gen 10294
gen 10295
gen 10296
mp 1954 9342 10297
intro 10298
mp 1805 2982 2982
intro 10300
intro 10301
mp 1828 2982 10302
intro 10303
dne 10304
mp 1804 10305 2982
intro 10306
intro 10307
gen 10308
gen 10309
gen 10310
mp 1834 10299 10311
intro 10312
mp 1715 2982 2982
intro 10314
intro 10315
mp 1717 2982 10316
intro 10317
dne 10318
mp 1627 10319 9133
= 9453 112
= 9454 127
* 127 112
* 10323 405
= 10324 240
* 240 127
* 10326 517
= 10327 525
* 525 240
* 10329 393
= 10330 1
= 395 1639
imp 10332 89
all 10333
imp 10334 89
+ 1644 393
= 17 10336
imp 10337 89
all 10338
imp 10339 89
imp 10340 89
imp 10335 10341
imp 10342 89
imp 10343 89
imp 1636 10344
imp 10345 89
imp 10346 89
imp 422 10347
imp 10348 89
imp 10349 89
all 10350
imp 10351 89
imp 10352 89
all 10353
imp 10354 89
= 2832 941
imp 10356 89
all 10357
imp 10358 89
+ 946 488
= 17 10360
imp 10361 89
all 10362
imp 10363 89
imp 10364 89
imp 10359 10365
imp 10366 89
imp 10367 89
imp 938 10368
imp 10369 89
imp 10370 89
imp 422 10371
imp 10372 89
imp 10373 89
all 10374
imp 10375 89
imp 10376 89
all 10377
imp 10378 89
imp 5895 89
imp 938 10380
imp 10381 89
imp 10382 89
imp 422 10383
imp 10384 89
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
all 10389
imp 10390 89
imp 10391 6486
imp 10379 10392
imp 6129 89
imp 450 10394
imp 10395 89
imp 10396 89
imp 422 10397
imp 10398 89
imp 10399 89
all 10400
imp 10401 89
imp 10402 89
all 10403
imp 10404 89
imp 10405 104
imp 7600 10406
all 10407
spec 1613 488 2982
spec 10408 525 10409
spec 10393 17 10410
mp 10355 10411 2982
mp 1664 10412 2982
subst 5252 525 17 10413 5254
* 1 240
* 10415 393
= 10416 112
= 920 785
imp 10418 89
all 10419
imp 10420 89
+ 790 517
= 17 10422
imp 10423 89
all 10424
imp 10425 89
imp 10426 89
imp 10421 10427
imp 10428 89
imp 10429 89
imp 782 10430
imp 10431 89
imp 10432 89
imp 422 10433
imp 10434 89
imp 10435 89
all 10436
imp 10437 89
imp 10438 89
all 10439
imp 10440 89
imp 5724 89
imp 1636 10442
imp 10443 89
imp 10444 89
imp 422 10445
imp 10446 89
imp 10447 89
all 10448
imp 10449 89
imp 10450 89
all 10451
imp 10452 89
imp 10453 6362
imp 10355 10454
imp 10391 104
imp 7495 10456
all 10457
spec 1613 393 2982
spec 10458 240 10459
spec 10455 5 10460
mp 10441 10461 2982
mp 1688 10462 2982
subst 5417 240 5 10463 6176
* 70 393
= 10465 112
= 1616 491
imp 10467 89
all 10468
imp 10469 89
+ 496 405
= 17 10471
imp 10472 89
all 10473
imp 10474 89
imp 10475 89
imp 10470 10476
imp 10477 89
imp 10478 89
imp 487 10479
imp 10480 89
imp 10481 89
imp 422 10482
imp 10483 89
imp 10484 89
all 10485
imp 10486 89
imp 10487 89
all 10488
imp 10489 89
= 920 820
imp 10491 89
all 10492
imp 10493 89
+ 825 517
= 17 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10494 10500
imp 10501 89
imp 10502 89
imp 818 10503
imp 10504 89
imp 10505 89
imp 422 10506
imp 10507 89
imp 10508 89
all 10509
imp 10510 89
imp 10511 89
all 10512
imp 10513 89
= 372 820
imp 10515 89
all 10516
imp 10517 89
+ 825 112
= 17 10519
imp 10520 89
all 10521
imp 10522 89
imp 10523 89
imp 10518 10524
imp 10525 89
imp 10526 89
imp 818 10527
imp 10528 89
imp 10529 89
imp 422 10530
imp 10531 89
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
all 10536
imp 10537 89
imp 10538 6286
imp 10514 10539
= 372 785
imp 10541 89
all 10542
imp 10543 89
+ 790 112
= 17 10545
imp 10546 89
all 10547
imp 10548 89
imp 10549 89
imp 10544 10550
imp 10551 89
imp 10552 89
imp 782 10553
imp 10554 89
imp 10555 89
imp 422 10556
imp 10557 89
imp 10558 89
all 10559
imp 10560 89
imp 10561 89
all 10562
imp 10563 89
imp 10564 104
imp 1688 10565
all 10566
spec 1613 405 2982
spec 10567 127 10568
spec 10540 1 10569
mp 10490 10570 2982
imp 1287 447
all 10572
all 10573
* 261 5
s 10575
= 239 10576
imp 10577 89
all 10578
imp 10579 89
* 1 10576
+ 10581 127
= 17 10582
imp 10583 89
all 10584
imp 10585 89
imp 10586 89
imp 10580 10587
imp 10588 89
imp 10589 89
imp 10574 10590
imp 10591 89
imp 10592 89
imp 422 10593
imp 10594 89
imp 10595 89
all 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
+ 393 405
= 1628 10602
+ 1 517
= 5314 10604
= 127 517
imp 10605 10606
= 5415 13
= 240 5
imp 10608 10609
all 10610
spec 46 112 2982
spec 10611 405 10612
spec 10607 393 10613
+ 488 127
= 10615 1
+ 488 517
= 1 10617
refl 10602
law 10619
subst 10618 10602 488 2982 10620
subst 10616 488 10602 10621 2982
mp 10603 10614 10622
subst 10601 112 405 10623 2982
mp 9409 10571 10624
subst 6179 127 1 10625 6980
subst 10466 1 127 10626 2982
subst 10417 5 240 10464 10627
subst 10331 17 525 10414 10628
intro 10629
mp 1690 2982 2982
intro 10631
intro 10632
mp 1692 2982 10633
intro 10634
dne 10635
mp 1690 10630 10636
intro 10637
intro 9309
intro 10639
mp 1692 2982 10640
intro 10641
dne 10642
mp 553 10638 10643
intro 10644
mp 1693 2982 2982
intro 10646
intro 10647
mp 1695 2982 10648
intro 10649
dne 10650
mp 1693 10645 10651
intro 10652
mp 1688 2982 2982
intro 10654
intro 10655
mp 1695 2982 10656
intro 10657
dne 10658
mp 1688 10653 10659
intro 10660
mp 1696 2982 2982
intro 10662
intro 10663
mp 1698 2982 10664
intro 10665
dne 10666
mp 1696 10661 10667
intro 10668
mp 1664 2982 2982
intro 10670
intro 10671
mp 1698 2982 10672
intro 10673
dne 10674
mp 1664 10669 10675
intro 10676
mp 1699 2982 2982
intro 10678
intro 10679
mp 1701 2982 10680
intro 10681
dne 10682
mp 1699 10677 10683
intro 10684
mp 1629 2982 2982
intro 10686
intro 10687
mp 1701 2982 10688
intro 10689
dne 10690
mp 1629 10685 10691
intro 10692
mp 1702 10693 2982
mp 10328 2982 10694
intro 10695
gen 10696
mp 1704 2982 10697
intro 10698
dne 10699
mp 10325 2982 10700
intro 10701
gen 10702
mp 1707 2982 10703
intro 10704
dne 10705
mp 10322 2982 10706
intro 10707
gen 10708
mp 1710 2982 10709
intro 10710
dne 10711
mp 10321 2982 10712
intro 10713
gen 10714
mp 1713 10320 10715
intro 10716
dne 10717
intro 10718
intro 10719
intro 10720
intro 10721
intro 10722
gen 10723
gen 10724
gen 10725
gen 10726
gen 10727
gen 10728
gen 10729
mp 1800 10313 10730
intro 10731
= 169 1615
imp 10733 89
all 10734
imp 10735 89
imp 10736 447
all 10737
all 10738
s 241
* 10740 5
s 10741
= 239 10742
imp 10743 89
all 10744
imp 10745 89
* 1 10742
+ 10747 127
= 17 10748
imp 10749 89
all 10750
imp 10751 89
imp 10752 89
imp 10746 10753
imp 10754 89
imp 10755 89
imp 10739 10756
imp 10757 89
imp 10758 89
imp 422 10759
imp 10760 89
imp 10761 89
all 10762
imp 10763 89
imp 10764 89
all 10765
imp 10766 89
= 372 10742
imp 10768 89
all 10769
imp 10770 89
+ 10747 112
= 17 10772
imp 10773 89
all 10774
imp 10775 89
imp 10776 89
imp 10771 10777
imp 10778 89
imp 10779 89
imp 10739 10780
imp 10781 89
imp 10782 89
imp 422 10783
imp 10784 89
imp 10785 89
all 10786
imp 10787 89
imp 10788 89
all 10789
imp 10790 89
imp 10791 104
imp 10767 10792
all 10793
all 10794
imp 1613 10795
all 10796
imp 1522 104
imp 2028 10798
all 10799
all 10800
ind 1613
spec 1524 1 2982
mp 1522 10803 2982
subst 2990 1 51 10804 3010
spec 1524 5 2982
mp 2028 10806 2982
subst 2430 51 1 10805 10807
intro 10808
intro 10809
gen 10810
gen 10811
mp 10801 10802 10812
= 17 266
imp 10814 89
imp 553 10815
imp 10816 89
imp 10817 89
all 10818
= 169 919
imp 10820 89
all 10821
imp 10822 89
imp 10823 447
all 10824
all 10825
imp 2684 89
imp 10826 10827
imp 10828 89
imp 10829 89
imp 422 10830
imp 10831 89
imp 10832 89
all 10833
imp 10834 89
imp 10835 89
all 10836
imp 10837 89
= 5 249
imp 10839 89
imp 8925 10840
imp 10841 89
imp 10842 89
all 10843
imp 10844 89
imp 10838 10845
spec 1581 17 2982
spec 10846 5 10847
mp 10767 10848 2982
= 17 249
imp 10850 89
imp 8925 10851
imp 10852 89
imp 10853 89
all 10854
imp 2580 89
imp 10826 10856
imp 10857 89
imp 10858 89
imp 422 10859
imp 10860 89
imp 10861 89
all 10862
imp 10863 89
imp 10864 89
all 10865
imp 10866 89
= 169 394
imp 10868 89
all 10869
imp 10870 89
imp 10871 447
all 10872
all 10873
* 2628 5
s 10875
= 372 10876
imp 10877 89
all 10878
imp 10879 89
* 1 10876
+ 10881 112
= 17 10882
imp 10883 89
all 10884
imp 10885 89
imp 10886 89
imp 10880 10887
imp 10888 89
imp 10889 89
imp 10874 10890
imp 10891 89
imp 10892 89
imp 422 10893
imp 10894 89
imp 10895 89
all 10896
imp 10897 89
imp 10898 89
all 10899
imp 10900 89
* 241 1
= 5 10902
imp 10903 89
imp 9239 10904
imp 10905 89
imp 10906 89
all 10907
imp 10908 89
imp 10901 10909
spec 1581 112 2982
spec 10910 5 10911
mp 10867 10912 2982
* 241 17
= 10914 1
= 1 112
mp 10850 2982 2982
intro 10917
intro 10918
mp 10852 2982 10919
intro 10920
dne 10921
refl 17
law 10923
subst 10916 17 249 10922 10924
= 10914 10902
imp 9239 2430
imp 8818 10927
imp 9165 104
imp 1893 10929
all 10930
spec 10931 5 2982
spec 10928 1 10932
= 112 246
imp 10934 89
imp 9550 10935
mp 9550 2982 2982
intro 10937
intro 10938
mp 10936 2982 10939
intro 10940
dne 10941
mp 9550 10933 10942
mp 8925 2982 2982
intro 10944
intro 10945
mp 10852 2982 10946
intro 10947
dne 10948
mp 8925 10943 10949
refl 246
law 10951
subst 10926 5 1 10950 10952
subst 10915 249 17 10925 10953
mp 10934 2982 2982
intro 10955
intro 10956
mp 10936 2982 10957
intro 10958
dne 10959
subst 6407 246 17 10954 10960
mp 9360 2982 10961
intro 10962
gen 10963
mp 10855 10913 10964
intro 10965
dne 10966
mp 37 2982 10967
intro 10968
gen 10969
mp 10819 10849 10970
intro 10971
dne 10972
intro 10973
intro 10974
gen 10975
gen 10976
intro 10977
gen 10978
mp 10797 10813 10979
mp 1614 10732 10980
intro 10981
imp 1537 1056
all 10983
imp 1584 10984
all 10985
imp 1522 1056
all 10987
ind 1584
spec 1047 0 2982
subst 1056 51 1 10805 10990
intro 10991
gen 10992
mp 10988 10989 10993
= 5 266
imp 10995 89
imp 553 10996
imp 10997 89
imp 10998 89
all 10999
imp 11000 89
imp 10791 11001
spec 1581 5 2982
spec 11002 1 11003
mp 1537 11004 2982
subst 2966 5 1572 2982 2987
= 356 261
imp 11007 89
all 11008
imp 11009 89
= 356 238
imp 11011 89
all 11012
imp 11013 89
= 356 246
imp 11015 89
all 11016
imp 11017 89
imp 1056 11018
imp 11014 11019
spec 1063 168 2982
spec 11020 1 11021
spec 1047 17 2982
mp 11010 11022 11023
imp 553 1056
spec 11025 1 2982
mp 1571 11026 2982
mp 1056 11024 11027
subst 1056 1572 5 11006 11028
intro 11029
mp 1573 2982 2982
intro 11031
intro 11032
mp 1575 2982 11033
intro 11034
dne 11035
mp 1573 11030 11036
intro 11037
mp 1571 2982 2982
intro 11039
intro 11040
mp 1575 2982 11041
intro 11042
dne 11043
mp 1571 11038 11044
intro 11045
mp 1576 11046 2982
mp 1052 2982 11047
intro 11048
gen 11049
mp 1578 11005 11050
intro 11051
dne 11052
intro 11053
gen 11054
intro 11055
gen 11056
mp 10986 10994 11057
mp 1585 10982 11058
intro 11059
imp 10819 89
= 112 249
imp 11062 89
imp 8925 11063
imp 11064 89
imp 11065 89
all 11066
imp 11067 89
s 10914
= 7 11069
imp 11070 89
all 11071
imp 11072 89
* 1 11069
+ 11074 5
= 112 11075
imp 11076 89
all 11077
imp 11078 89
imp 11079 89
imp 11073 11080
imp 11081 89
imp 11082 89
all 11083
= 240 300
imp 11085 89
all 11086
imp 11087 89
imp 11088 89
imp 298 11089
imp 11090 89
imp 11091 89
all 11092
imp 11093 89
all 11094
spec 1131 5 2982
spec 11095 1 11096
spec 1129 112 11097
= 127 10902
imp 11099 89
imp 9239 11100
imp 11101 89
imp 11102 89
all 11103
imp 11104 89
spec 11103 1 2982
= 127 415
imp 11107 89
all 11108
imp 11109 89
imp 11110 89
imp 414 11111
imp 11112 89
= 525 300
imp 11114 89
all 11115
imp 11116 89
imp 11117 89
imp 298 11118
imp 11119 89
= 525 439
imp 11121 89
all 11122
imp 11123 89
imp 11124 89
imp 437 11125
imp 11126 89
imp 11120 11127
imp 521 11128
all 11129
all 11130
= 169 528
imp 11132 89
all 11133
imp 11134 89
+ 533 17
= 127 11136
imp 11137 89
all 11138
imp 11139 89
imp 11140 89
imp 11135 11141
imp 11142 89
imp 11143 89
imp 11131 11144
imp 11145 89
imp 11146 89
imp 11113 11147
imp 11148 89
imp 11149 89
all 11150
imp 11151 89
spec 8923 17 2982
= 410 8095
imp 11154 89
all 11155
imp 11156 89
+ 8100 51
= 112 11158
imp 11159 89
all 11160
imp 11161 89
imp 11162 89
imp 11157 11163
imp 11164 89
* 431 127
s 11166
= 430 11167
imp 11168 89
all 11169
imp 11170 89
* 1 11167
+ 11172 428
= 240 11173
imp 11174 89
all 11175
imp 11176 89
imp 11177 89
imp 11171 11178
imp 11179 89
imp 1444 11180
imp 1541 11181
all 11182
all 11183
imp 11184 11083
imp 11185 89
imp 11186 89
imp 11165 11187
imp 11188 89
spec 11150 5 2982
mp 11165 2982 2982
= 372 919
imp 11192 89
all 11193
imp 11194 89
= 7 1175
imp 11196 89
all 11197
imp 11198 89
* 1 1175
+ 11200 5
= 525 11201
imp 11202 89
all 11203
imp 11204 89
imp 11205 89
imp 11199 11206
imp 11207 89
+ 10576 1
* 604 240
s 11210
= 11209 11211
imp 11212 89
all 11213
imp 11214 89
* 1 11211
+ 11216 10575
= 525 11217
imp 11218 89
all 11219
imp 11220 89
imp 11221 89
imp 11215 11222
imp 11223 89
imp 11208 11224
imp 11195 11225
* 431 525
s 11227
= 430 11228
imp 11229 89
all 11230
imp 11231 89
* 1 11228
+ 11233 428
= 405 11234
imp 11235 89
all 11236
imp 11237 89
imp 11238 89
imp 11232 11239
imp 11240 89
imp 1302 11241
imp 10871 11242
all 11243
spec 11244 5 2982
spec 11226 1 11245
= 372 517
imp 11247 89
all 11248
imp 11249 89
imp 7855 7861
imp 11250 11251
= 239 17
imp 11253 89
all 11254
imp 11255 89
= 239 5
imp 11257 89
all 11258
imp 11259 89
imp 108 11260
imp 11256 11261
all 11262
spec 125 6 2982
spec 11263 525 11264
spec 11252 526 11265
mp 1541 11266 2982
mp 7851 11267 7869
mp 10736 11246 11268
mp 1444 11269 2982
intro 11270
intro 11271
gen 11272
gen 11273
mp 11184 2982 11274
mp 11082 11275 2982
intro 11276
mp 11186 11191 11277
intro 11278
mp 11189 11190 11279
intro 11280
mp 11152 11153 11281
intro 11282
mp 8925 2982 11283
+ 1546 1
* 10740 17
s 11286
= 11285 11287
imp 11288 89
all 11289
imp 11290 89
* 1 11287
+ 11292 1545
= 112 11293
imp 11294 89
all 11295
imp 11296 89
imp 11297 89
imp 11291 11298
imp 11299 89
= 239 11287
imp 11301 89
all 11302
imp 11303 89
+ 11292 127
= 112 11305
imp 11306 89
all 11307
imp 11308 89
imp 11309 89
imp 11304 11310
imp 11311 89
= 7 7395
imp 11313 89
all 11314
imp 11315 89
+ 7400 5
= 127 11317
imp 11318 89
all 11319
imp 11320 89
imp 11321 89
imp 11316 11322
imp 11323 89
imp 11324 6407
imp 7895 11325
= 169 7897
imp 11327 89
all 11328
imp 11329 89
+ 7902 17
= 240 11331
imp 11332 89
all 11333
imp 11334 89
imp 11335 89
imp 11330 11336
imp 11337 89
imp 7922 104
imp 11338 11339
all 11340
= 169 1175
imp 11342 89
all 11343
imp 11344 89
+ 11200 17
= 525 11346
imp 11347 89
all 11348
imp 11349 89
imp 11350 89
imp 11345 11351
imp 11352 89
imp 11208 104
imp 11353 11354
all 11355
all 11356
= 405 329
imp 11358 89
all 11359
imp 11360 89
imp 11361 89
imp 327 11362
imp 11363 89
= 405 341
imp 11365 89
all 11366
imp 11367 89
imp 11368 89
imp 340 11369
imp 11370 89
imp 11371 104
imp 11364 11372
all 11373
all 11374
all 11375
spec 354 17 2982
spec 11376 5 11377
spec 11357 238 11378
spec 11341 112 11379
spec 11326 249 11380
mp 11312 11381 2982
= 451 241
imp 11383 89
all 11384
imp 11385 89
= 763 526
imp 11387 89
all 11388
imp 11389 89
= 7 7380
imp 11391 89
all 11392
imp 11393 89
+ 7385 5
= 127 11395
imp 11396 89
all 11397
imp 11398 89
imp 11399 89
imp 11394 11400
imp 11401 89
+ 528 1
= 11403 7395
imp 11404 89
all 11405
imp 11406 89
+ 7400 527
= 127 11408
imp 11409 89
all 11410
imp 11411 89
imp 11412 89
imp 11407 11413
imp 11414 89
imp 11402 11415
imp 11390 11416
imp 10736 11181
all 11418
spec 11419 127 2982
spec 11417 1 11420
spec 92 238 2982
mp 11386 11421 11422
mp 11082 11423 2982
mp 11300 11382 11424
mp 11062 11284 11425
intro 11426
mp 11065 11106 11427
intro 11428
mp 11105 2982 11429
intro 11430
gen 11431
mp 11084 11098 11432
intro 11433
dne 11434
intro 11435
mp 1527 2982 8053
intro 11437
dne 11438
mp 388 11436 11439
intro 11440
mp 1476 2982 2982
intro 11442
intro 11443
mp 1527 2982 11444
intro 11445
dne 11446
mp 1476 11441 11447
intro 11448
mp 1528 2982 2982
intro 11450
intro 11451
mp 1530 2982 11452
intro 11453
dne 11454
mp 1528 11449 11455
intro 11456
mp 422 2982 2982
intro 11458
intro 11459
mp 1530 2982 11460
intro 11461
dne 11462
mp 422 11457 11463
intro 11464
mp 1531 11465 2982
mp 11068 2982 11466
intro 11467
gen 11468
mp 1533 2982 11469
intro 11470
dne 11471
mp 11061 2982 11472
intro 11473
gen 11474
mp 1536 2982 11475
intro 11476
dne 11477
intro 11478
gen 11479
gen 11480
mp 1582 11060 11481
intro 11482
spec 8122 51 8172
mp 914 11484 2982
mp 422 11485 2982
intro 11486
mp 1512 2982 8187
intro 11488
dne 11489
mp 914 11487 11490
intro 11491
mp 1031 2982 2982
intro 11493
intro 11494
mp 1512 2982 11495
intro 11496
dne 11497
mp 1031 11492 11498
intro 11499
mp 1513 2982 2982
intro 11501
intro 11502
mp 1515 2982 11503
intro 11504
dne 11505
mp 1513 11500 11506
intro 11507
mp 1515 2982 11460
intro 11509
dne 11510
mp 422 11508 11511
intro 11512
mp 1516 11513 2982
mp 8482 2982 11514
intro 11515
gen 11516
mp 1518 2982 11517
intro 11518
dne 11519
mp 8481 2982 11520
intro 11521
gen 11522
mp 1521 2982 11523
intro 11524
dne 11525
intro 11526
gen 11527
mp 1525 11483 11528
intro 11529
imp 1537 89
all 11531
imp 11532 89
imp 1509 11533
all 11534
imp 1522 89
all 11536
imp 11537 89
ind 1509
spec 11536 51 2982
mp 1043 11540 2982
intro 11541
mp 11538 11539 11542
imp 10791 89
all 11544
imp 11545 89
spec 11544 58 2982
* 241 112
s 11548
+ 11549 1
= 11550 10742
imp 11551 89
all 11552
imp 11553 89
+ 10747 11548
= 17 11555
imp 11556 89
all 11557
imp 11558 89
imp 11559 89
imp 11554 11560
imp 11561 89
imp 11562 89
imp 10739 11563
imp 11564 89
imp 11565 89
imp 422 11566
imp 11567 89
imp 11568 89
all 11569
imp 11570 89
imp 11571 89
all 11572
imp 11573 89
imp 1571 11574
spec 1505 5 2982
spec 11575 1 11576
mp 1469 11577 2982
mp 1503 11547 11578
intro 11579
mp 11546 2982 11580
intro 11581
gen 11582
mp 1508 2982 11583
intro 11584
dne 11585
intro 11586
gen 11587
mp 11535 11543 11588
mp 1510 11530 11589
intro 11590
* 241 127
s 11592
+ 11593 1
= 11594 10742
imp 11595 89
all 11596
imp 11597 89
+ 10747 11592
= 17 11599
imp 11600 89
all 11601
imp 11602 89
imp 11603 89
imp 11598 11604
imp 11605 89
imp 11606 89
imp 10739 11607
imp 11608 89
imp 11609 89
imp 422 11610
imp 11611 89
imp 11612 89
all 11613
imp 11614 89
imp 11615 89
all 11616
imp 11617 89
* 526 240
s 11619
+ 11620 1
= 11621 2453
imp 11622 89
all 11623
imp 11624 89
+ 2458 11619
= 17 11626
imp 11627 89
all 11628
imp 11629 89
imp 11630 89
imp 11625 11631
imp 11632 89
imp 11633 89
imp 10826 11634
imp 11635 89
imp 11636 89
imp 422 11637
imp 11638 89
imp 11639 89
all 11640
imp 11641 89
imp 11642 89
all 11643
imp 11644 89
= 7 1172
imp 11646 89
all 11647
imp 11648 89
* 1 1172
+ 11650 5
= 525 11651
imp 11652 89
all 11653
imp 11654 89
imp 11655 89
imp 11649 11656
imp 11657 89
imp 11658 307
imp 10823 11659
all 11660
all 11661
imp 11662 89
imp 11633 11663
imp 11664 89
imp 11665 89
all 11666
imp 11667 89
imp 11668 89
all 11669
imp 1302 307
imp 10871 11671
all 11672
all 11673
imp 11674 89
imp 10889 11675
imp 11676 89
imp 11677 89
all 11678
imp 11679 89
imp 11680 89
all 11681
imp 11682 89
* 261 17
= 393 1390
imp 11685 89
all 11686
imp 11687 89
imp 11688 89
imp 1388 11689
imp 11690 89
imp 11691 307
imp 1382 11692
all 11693
all 11694
imp 11695 89
imp 1378 11696
imp 11697 89
imp 11698 89
all 11699
imp 11700 89
imp 11701 89
all 11702
imp 11703 89
all 11704
all 11705
spec 1413 5 2982
spec 11706 1 11707
spec 1411 261 11708
spec 11683 11684 11709
* 1615 525
s 11711
+ 11712 1
= 11713 10876
imp 11714 89
all 11715
imp 11716 89
+ 10881 11711
= 17 11718
imp 11719 89
all 11720
imp 11721 89
imp 11722 89
imp 11717 11723
imp 11724 89
imp 11725 89
imp 10874 11726
imp 11727 89
imp 11728 89
imp 422 11729
imp 11730 89
imp 11731 89
all 11732
imp 11733 89
imp 11734 89
all 11735
imp 11736 89
= 169 489
imp 11738 89
all 11739
imp 11740 89
imp 11741 447
all 11742
all 11743
* 919 405
s 11745
+ 11746 1
= 11747 3049
imp 11748 89
all 11749
imp 11750 89
+ 3054 11745
= 17 11752
imp 11753 89
all 11754
imp 11755 89
imp 11756 89
imp 11751 11757
imp 11758 89
imp 11759 89
imp 11744 11760
imp 11761 89
imp 11762 89
imp 422 11763
imp 11764 89
imp 11765 89
all 11766
imp 11767 89
imp 11768 89
all 11769
imp 11770 89
= 112 415
imp 11772 89
all 11773
imp 11774 89
imp 11775 89
imp 414 11776
imp 11777 89
= 240 439
imp 11779 89
all 11780
imp 11781 89
imp 11782 89
imp 437 11783
imp 11784 89
imp 11091 11785
imp 10871 11786
all 11787
all 11788
= 112 11718
imp 11790 89
all 11791
imp 11792 89
imp 11793 89
imp 11717 11794
imp 11795 89
imp 11796 89
imp 11789 11797
imp 11798 89
imp 11799 89
imp 11778 11800
imp 11801 89
imp 11802 89
all 11803
imp 11804 89
spec 11769 5 2982
spec 11803 1 2982
= 410 7733
imp 11808 89
all 11809
imp 11810 89
+ 7738 51
= 127 11812
imp 11813 89
all 11814
imp 11815 89
imp 11816 89
imp 11811 11817
imp 11818 89
= 356 526
imp 11820 89
all 11821
imp 11822 89
= 356 1615
imp 11824 89
all 11825
imp 11826 89
* 51 127
s 11828
= 7 11829
imp 11830 89
all 11831
imp 11832 89
* 1 11829
+ 11834 5
= 240 11835
imp 11836 89
all 11837
imp 11838 89
imp 11839 89
imp 11833 11840
imp 11841 89
imp 11842 8120
imp 11827 11843
spec 11661 0 2982
spec 11844 51 11845
spec 1047 240 2982
mp 11823 11846 11847
mp 11819 11848 2982
mp 422 2982 11849
= 5 405
imp 11851 89
* 431 240
s 11853
= 430 11854
imp 11855 89
all 11856
imp 11857 89
* 1 11854
+ 11859 428
= 525 11860
imp 11861 89
all 11862
imp 11863 89
imp 11864 89
imp 11858 11865
imp 11866 89
+ 431 1
= 11868 919
imp 11869 89
all 11870
imp 11871 89
+ 604 1
= 11873 394
imp 11874 89
all 11875
imp 11876 89
= 7 7763
imp 11878 89
all 11879
imp 11880 89
+ 7768 5
= 405 11882
imp 11883 89
all 11884
imp 11885 89
imp 11886 89
imp 11881 11887
imp 11888 89
= 7 606
imp 11890 89
all 11891
imp 11892 89
+ 611 5
= 240 11894
imp 11895 89
all 11896
imp 11897 89
imp 11898 89
imp 11893 11899
imp 11900 89
imp 11889 11901
imp 11877 11902
imp 1397 11658
imp 11741 11904
all 11905
spec 11906 6 2982
spec 11903 58 11907
= 11873 6
imp 11909 89
all 11910
imp 11911 89
imp 7861 11912
spec 175 6 2982
spec 11913 405 11914
mp 521 11915 2982
mp 11872 11908 11916
= 372 393
imp 11918 89
all 11919
imp 11920 89
= 11209 7763
imp 11922 89
all 11923
imp 11924 89
+ 7768 10575
= 405 11926
imp 11927 89
all 11928
imp 11929 89
imp 11930 89
imp 11925 11931
imp 11932 89
imp 7966 11933
imp 11921 11934
* 431 405
s 11936
= 430 11937
imp 11938 89
all 11939
imp 11940 89
* 1 11937
+ 11942 428
= 517 11943
imp 11944 89
all 11945
imp 11946 89
imp 11947 89
imp 11941 11948
imp 11949 89
imp 1397 11950
imp 1758 11951
all 11952
spec 11953 5 2982
spec 11935 1 11954
mp 521 11955 2982
all 11906
= 169 663
imp 11958 89
all 11959
imp 11960 89
imp 11961 1430
all 11962
all 11963
= 372 394
imp 11965 89
all 11966
imp 11967 89
imp 348 7966
imp 11968 11969
imp 11964 11970
= 169 783
imp 11972 89
all 11973
imp 11974 89
* 168 393
s 11976
= 7 11977
imp 11978 89
all 11979
imp 11980 89
* 1 11977
+ 11982 5
= 488 11983
imp 11984 89
all 11985
imp 11986 89
imp 11987 89
imp 11981 11988
imp 11989 89
imp 11990 1397
imp 11975 11991
all 11992
all 11993
imp 11658 1397
imp 11741 11995
imp 11994 11996
all 11997
* 168 488
s 11999
= 7 12000
imp 12001 89
all 12002
imp 12003 89
* 1 12000
+ 12005 5
= 662 12006
imp 12007 89
all 12008
imp 12009 89
imp 12010 89
imp 12004 12011
imp 12012 89
imp 12013 1429
imp 1287 12014
all 12015
all 12016
imp 1302 1429
imp 1437 12018
imp 12017 12019
all 12020
all 12021
* 168 662
s 12023
= 7 12024
imp 12025 89
all 12026
imp 12027 89
* 1 12024
+ 12029 5
= 407 12030
imp 12031 89
all 12032
imp 12033 89
imp 12034 89
imp 12028 12035
imp 12036 89
= 488 1295
imp 12038 89
all 12039
imp 12040 89
imp 12041 89
imp 1293 12042
imp 12043 89
imp 12037 12044
imp 1287 12045
all 12046
all 12047
= 517 1343
imp 12049 89
all 12050
imp 12051 89
imp 12052 89
imp 1341 12053
imp 12054 89
imp 12055 11990
imp 1437 12056
imp 12048 12057
all 12058
all 12059
all 12060
* 168 407
s 12062
= 7 12063
imp 12064 89
all 12065
imp 12066 89
* 1 12063
+ 12068 5
= 811 12069
imp 12070 89
all 12071
imp 12072 89
imp 12073 89
imp 12067 12074
imp 12075 89
imp 12076 1302
imp 1287 12077
all 12078
all 12079
imp 1444 12013
imp 1437 12081
imp 12080 12082
all 12083
all 12084
all 12085
all 12086
= 674 1422
imp 12088 89
all 12089
imp 12090 89
imp 12091 89
imp 1420 12092
imp 12093 89
imp 12094 1302
imp 1287 12095
all 12096
all 12097
= 407 1295
imp 12099 89
all 12100
imp 12101 89
imp 12102 89
imp 1293 12103
imp 12104 89
imp 1444 12105
imp 1437 12106
imp 12098 12107
all 12108
all 12109
all 12110
all 12111
all 12112
spec 1453 240 2982
spec 12113 127 12114
spec 12087 112 12115
spec 12061 17 12116
spec 12022 1615 12117
spec 11998 5 12118
spec 11971 1 12119
mp 11957 12120 2982
mp 10823 12121 2982
mp 307 12122 2982
mp 11658 11956 12123
mp 11867 11917 12124
intro 12125
= 25 517
imp 12127 89
all 12128
imp 12129 89
imp 2430 89
imp 12131 7861
imp 121 12132
spec 210 5 2982
spec 12133 405 12134
= 372 6
imp 12136 89
all 12137
imp 12138 89
imp 12139 121
spec 1079 5 2982
spec 12140 405 12141
mp 10823 12142 2982
mp 12130 12135 12143
mp 11852 12144 2982
mp 521 12126 12145
mp 446 2982 12146
intro 12147
* 6 17
s 12149
+ 12150 1
s 6
* 12152 127
s 12153
= 12151 12154
imp 12155 89
all 12156
imp 12157 89
* 1 12154
+ 12159 12149
= 240 12160
imp 12161 89
all 12162
imp 12163 89
imp 12164 89
imp 12158 12165
imp 12166 89
subst 2966 5 405 2982 2987
+ 1729 1
* 3419 127
s 12170
= 12169 12171
imp 12172 89
all 12173
imp 12174 89
* 1 12171
+ 12176 1728
= 240 12177
imp 12178 89
all 12179
imp 12180 89
imp 12181 89
imp 12175 12182
imp 12183 89
* 919 112
s 12185
= 7 12186
imp 12187 89
all 12188
imp 12189 89
* 1 12186
+ 12191 5
= 127 12192
imp 12193 89
all 12194
imp 12195 89
imp 12196 89
imp 12190 12197
imp 12198 89
= 1616 12186
imp 12200 89
all 12201
imp 12202 89
+ 12191 405
= 127 12204
imp 12205 89
all 12206
imp 12207 89
imp 12208 89
imp 12203 12209
imp 12210 89
* 394 127
s 12212
= 920 12213
imp 12214 89
all 12215
imp 12216 89
* 1 12213
+ 12218 517
= 240 12219
imp 12220 89
all 12221
imp 12222 89
imp 12223 89
imp 12217 12224
imp 12225 89
= 7 12213
imp 12227 89
all 12228
imp 12229 89
+ 12218 5
= 240 12231
imp 12232 89
all 12233
imp 12234 89
imp 12235 89
imp 12230 12236
imp 12237 89
imp 12238 6486
imp 12226 12239
* 489 240
s 12241
= 169 12242
imp 12243 89
all 12244
imp 12245 89
* 1 12242
+ 12247 17
= 525 12248
imp 12249 89
all 12250
imp 12251 89
imp 12252 89
imp 12246 12253
imp 12254 89
= 7 12242
imp 12256 89
all 12257
imp 12258 89
+ 12247 5
= 525 12260
imp 12261 89
all 12262
imp 12263 89
imp 12264 89
imp 12259 12265
imp 12266 89
imp 12267 104
imp 12255 12268
all 12269
spec 7970 405 7984
spec 12270 525 12271
spec 12240 1 12272
* 919 240
s 12274
= 1616 12275
imp 12276 89
all 12277
imp 12278 89
* 1 12275
+ 12280 405
= 525 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12279 12286
imp 12287 89
= 920 919
imp 12289 89
all 12290
imp 12291 89
= 395 394
imp 12293 89
all 12294
imp 12295 89
* 394 525
s 12297
= 7 12298
imp 12299 89
all 12300
imp 12301 89
* 1 12298
+ 12303 5
= 405 12304
imp 12305 89
all 12306
imp 12307 89
imp 12308 89
imp 12302 12309
imp 12310 89
imp 12311 12238
imp 12296 12312
spec 11906 405 2982
spec 12313 525 12314
spec 92 1615 2982
mp 12292 12315 12316
mp 12288 12317 2982
mp 12211 12273 12318
= 169 1216
imp 12320 89
all 12321
imp 12322 89
* 1 1216
+ 12324 17
= 240 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12323 12330
imp 12331 89
subst 12332 5 405 2982 2982
mp 12199 12319 12333
subst 12184 525 1 12334 2982
subst 12167 405 5 12168 12335
mp 446 2982 12336
intro 12337
mp 11852 12148 12338
intro 12339
dne 12340
intro 12341
intro 12342
gen 12343
gen 12344
mp 10826 2982 12345
mp 11633 12346 2982
intro 12347
mp 11636 11850 12348
intro 12349
mp 11639 11807 12350
intro 12351
mp 11805 11806 12352
intro 12353
intro 12354
mp 11662 2982 2982
intro 12356
intro 12357
mp 11664 2982 12358
intro 12359
dne 12360
mp 11662 12355 12361
intro 12362
mp 11633 2982 2982
intro 12364
intro 12365
mp 11664 2982 12366
intro 12367
dne 12368
mp 11633 12363 12369
intro 12370
mp 11665 12371 2982
mp 11771 2982 12372
intro 12373
gen 12374
mp 11667 2982 12375
intro 12376
dne 12377
mp 11737 2982 12378
intro 12379
gen 12380
mp 11670 11710 12381
intro 12382
dne 12383
intro 12384
mp 1378 2982 2982
intro 12386
intro 12387
mp 1459 2982 12388
intro 12389
dne 12390
mp 1378 12385 12391
intro 12392
mp 1457 2982 2982
intro 12394
intro 12395
mp 1459 2982 12396
intro 12397
dne 12398
mp 1457 12393 12399
intro 12400
mp 1460 2982 2982
intro 12402
intro 12403
mp 1462 2982 12404
intro 12405
dne 12406
mp 1460 12401 12407
intro 12408
mp 1462 2982 11460
intro 12410
dne 12411
mp 422 12409 12412
intro 12413
mp 1463 12414 2982
mp 11645 2982 12415
intro 12416
gen 12417
mp 1465 2982 12418
intro 12419
dne 12420
mp 11618 2982 12421
intro 12422
gen 12423
mp 1468 2982 12424
intro 12425
dne 12426
intro 12427
gen 12428
gen 12429
mp 1506 11591 12430
intro 12431
= 7 7805
imp 12433 89
all 12434
imp 12435 89
+ 7810 5
= 517 12437
imp 12438 89
all 12439
imp 12440 89
imp 12441 89
imp 12436 12442
imp 12443 89
imp 12444 89
all 12445
imp 1429 89
all 12447
imp 12448 89
= 488 300
imp 12450 89
all 12451
imp 12452 89
imp 12453 89
imp 298 12454
imp 12455 89
imp 12456 89
all 12457
imp 12458 89
all 12459
spec 1131 525 2982
spec 12460 240 12461
spec 12449 5 12462
* 238 517
s 12464
= 7 12465
imp 12466 89
all 12467
imp 12468 89
* 1 12465
+ 12470 5
= 393 12471
imp 12472 89
all 12473
imp 12474 89
imp 12475 89
imp 12469 12476
imp 12477 89
* 238 525
s 12479
= 169 12480
imp 12481 89
all 12482
imp 12483 89
* 1 12480
+ 12485 17
= 405 12486
imp 12487 89
all 12488
imp 12489 89
imp 12490 89
imp 12484 12491
imp 12492 89
= 7 12480
imp 12494 89
all 12495
imp 12496 89
+ 12485 5
= 405 12498
imp 12499 89
all 12500
imp 12501 89
imp 12502 89
imp 12497 12503
imp 12504 89
imp 12505 104
imp 12493 12506
* 241 405
s 12508
= 169 12509
imp 12510 89
all 12511
imp 12512 89
* 1 12509
+ 12514 17
= 517 12515
imp 12516 89
all 12517
imp 12518 89
imp 12519 89
imp 12513 12520
imp 12521 89
= 7 12509
imp 12523 89
all 12524
imp 12525 89
+ 12514 5
= 517 12527
imp 12528 89
all 12529
imp 12530 89
imp 12531 89
imp 12526 12532
imp 12533 89
imp 12534 104
imp 12522 12535
all 12536
* 261 517
s 12538
= 169 12539
imp 12540 89
all 12541
imp 12542 89
* 1 12539
+ 12544 17
= 393 12545
imp 12546 89
all 12547
imp 12548 89
imp 12549 89
imp 12543 12550
imp 12551 89
= 7 12539
imp 12553 89
all 12554
imp 12555 89
+ 12544 5
= 393 12557
imp 12558 89
all 12559
imp 12560 89
imp 12561 89
imp 12556 12562
imp 12563 89
imp 12564 104
imp 12552 12565
all 12566
all 12567
= 488 329
imp 12569 89
all 12570
imp 12571 89
imp 12572 89
imp 327 12573
imp 12574 89
= 488 341
imp 12576 89
all 12577
imp 12578 89
imp 12579 89
imp 340 12580
imp 12581 89
imp 12582 104
imp 12575 12583
all 12584
all 12585
all 12586
spec 354 240 2982
spec 12587 127 12588
spec 12568 17 12589
spec 12537 1 12590
spec 12507 5 12591
= 372 127
imp 12593 89
all 12594
imp 12595 89
= 239 240
imp 12597 89
all 12598
imp 12599 89
imp 12478 12505
imp 12600 12601
imp 1382 11991
all 12603
spec 12604 17 2982
spec 12602 1 12605
mp 12596 12606 2982
mp 12444 12607 2982
mp 11208 12592 12608
mp 11353 12609 2982
subst 12478 1 5 12610 2982
mp 7818 2982 12611
intro 12612
gen 12613
mp 12446 12463 12614
intro 12615
dne 12616
intro 12617
intro 12618
intro 12619
gen 12620
gen 12621
gen 12622
gen 12623
gen 12624
gen 12625
gen 12626
mp 1454 12432 12627
intro 12628
imp 1159 1095
imp 1056 12630
all 12631
+ 240 17
+ 12633 1
= 12634 5
imp 12635 89
all 12636
imp 12637 89
imp 12638 89
imp 12632 12639
imp 12640 89
imp 12641 89
imp 1056 12642
imp 12643 89
imp 12644 89
all 12645
+ 1844 1
= 12647 5
imp 12648 89
all 12649
imp 12650 89
imp 12651 89
imp 1098 12652
imp 12653 89
imp 12654 89
imp 1056 12655
imp 12656 89
imp 12657 89
all 12658
imp 12659 89
spec 1108 113 2982
spec 12660 5 12661
imp 1429 307
imp 1541 12663
all 12664
all 12665
imp 12666 89
imp 1597 12667
imp 12668 89
imp 12669 89
all 12670
imp 12671 89
imp 12672 89
all 12673
imp 12674 89
imp 1397 1350
imp 1382 12676
all 12677
all 12678
imp 12679 89
all 12680
= 769 5
imp 12682 89
all 12683
imp 12684 89
imp 9352 1095
imp 1056 12686
all 12687
= 1623 5
imp 12689 89
all 12690
imp 12691 89
imp 1429 1350
imp 1541 12693
all 12694
all 12695
imp 12696 89
all 12697
imp 12698 89
imp 12692 12699
imp 12688 12700
imp 1056 12701
imp 11990 1350
imp 1287 12703
all 12704
all 12705
imp 12706 89
all 12707
imp 12708 89
imp 9109 12709
imp 1098 12710
imp 1056 12711
all 12712
= 662 1295
imp 12714 89
all 12715
imp 12716 89
imp 12717 89
imp 1293 12718
imp 12719 89
imp 12720 1350
imp 1287 12721
all 12722
all 12723
imp 12724 89
all 12725
imp 12726 89
imp 7855 12727
imp 1098 12728
imp 1056 12729
all 12730
all 12731
spec 1363 127 2982
spec 12732 112 12733
spec 12713 17 12734
spec 12702 1 12735
mp 1056 12736 2982
mp 12632 12737 2982
= 769 12633
imp 12739 89
all 12740
imp 12741 89
= 1623 1844
imp 12743 89
all 12744
imp 12745 89
imp 12651 12692
imp 12746 12747
= 7309 17
imp 12749 89
all 12750
imp 12751 89
imp 108 9109
imp 12752 12753
all 12754
spec 125 127 2982
spec 12755 5335 12756
spec 12748 1 12757
= 5335 5335
spec 12740 5 2982
refl 5335
law 12761
mp 12759 12760 12762
intro 12763
mp 12742 12758 12764
mp 12638 12765 2982
mp 12685 12738 12766
imp 11990 307
imp 521 12768
all 12769
all 12770
imp 12771 89
imp 8864 12772
imp 12773 89
imp 12774 89
all 12775
imp 12776 89
imp 12777 89
all 12778
imp 12779 89
= 239 11549
imp 12781 89
all 12782
imp 12783 89
* 1 11549
+ 12785 127
= 5 12786
imp 12787 89
all 12788
imp 12789 89
imp 12790 89
imp 12784 12791
imp 12792 89
= 127 11651
imp 12794 89
all 12795
imp 12796 89
imp 12797 89
imp 11649 12798
imp 12799 89
= 112 11651
imp 12801 89
all 12802
imp 12803 89
imp 12804 89
imp 11649 12805
imp 12806 89
imp 12800 12807
imp 1541 12808
all 12809
all 12810
imp 12811 89
imp 12793 12812
imp 12813 89
imp 12814 89
all 12815
imp 9352 1207
imp 1056 12817
all 12818
= 8 525
imp 12820 89
all 12821
imp 12822 89
imp 12823 1273
imp 1056 12824
all 12825
* 526 127
s 12827
= 169 12828
imp 12829 89
all 12830
imp 12831 89
* 1 12828
+ 12833 17
= 5 12834
imp 12835 89
all 12836
imp 12837 89
imp 12838 89
imp 12832 12839
imp 12840 89
= 240 1295
imp 12842 89
all 12843
imp 12844 89
imp 12845 89
imp 1293 12846
imp 12847 89
imp 12848 1309
imp 521 12849
all 12850
all 12851
imp 12852 89
imp 12841 12853
imp 12854 89
imp 12855 89
all 12856
imp 12857 89
imp 1091 12858
imp 12826 12859
imp 1269 12860
imp 1091 1163
imp 1056 12862
all 12863
= 5 11346
imp 12865 89
all 12866
imp 12867 89
imp 12868 89
imp 11345 12869
imp 12870 89
= 525 1390
imp 12872 89
all 12873
imp 12874 89
imp 12875 89
imp 1388 12876
imp 12877 89
= 112 1390
imp 12879 89
all 12880
imp 12881 89
imp 12882 89
imp 1388 12883
imp 12884 89
imp 12878 12885
imp 1287 12886
all 12887
all 12888
imp 12889 89
imp 12871 12890
imp 12891 89
imp 12892 89
all 12893
imp 12894 89
imp 1159 12895
imp 12864 12896
imp 1155 12897
all 12898
spec 1325 1 2982
spec 1324 5 12900
spec 12899 112 12901
spec 12861 17 12902
mp 1052 12903 2982
mp 12819 12904 2982
= 12647 17
imp 12906 89
all 12907
imp 12908 89
= 113 1844
imp 12910 89
all 12911
imp 12912 89
= 128 9575
imp 12914 89
all 12915
imp 12916 89
+ 9575 1
= 12918 5
imp 12919 89
all 12920
imp 12921 89
imp 12922 1335
imp 12917 12923
= 769 17
imp 12925 89
all 12926
imp 12927 89
imp 108 12685
imp 12928 12929
all 12930
spec 125 17 2982
spec 12931 12633 12932
spec 12924 5 12933
+ 17 240
= 12935 12633
spec 12911 240 2982
spec 5401 240 5402
mp 12936 12937 12938
intro 12939
mp 12913 12934 12940
mp 12909 12941 2982
mp 117 12905 12942
= 763 1979
imp 12944 89
all 12945
imp 12946 89
+ 1984 525
= 17 12948
imp 12949 89
all 12950
imp 12951 89
imp 12952 89
imp 12947 12953
imp 12954 89
imp 12013 307
imp 1974 12956
all 12957
all 12958
imp 12959 89
imp 12955 12960
imp 12961 89
imp 12962 89
all 12963
imp 12964 89
imp 12965 89
all 12966
imp 12967 89
spec 12966 1 2982
imp 1429 12807
imp 1541 12970
all 12971
all 12972
imp 12973 89
imp 12793 12974
imp 12975 89
spec 12775 17 2982
mp 12793 2982 2982
= 240 7959
imp 12979 89
all 12980
imp 12981 89
imp 12982 89
imp 7958 12983
imp 12984 89
= 127 7959
imp 12986 89
all 12987
imp 12988 89
imp 12989 89
imp 7958 12990
imp 12991 89
imp 12985 12992
imp 11250 12993
= 240 1390
imp 12995 89
all 12996
imp 12997 89
imp 12998 89
imp 1388 12999
imp 13000 89
imp 12878 13001
imp 1974 13002
all 13003
spec 13004 5 2982
spec 12994 1 13005
mp 1541 13006 2982
* 261 393
s 13008
= 7 13009
imp 13010 89
all 13011
imp 13012 89
* 1 13009
+ 13014 5
= 488 13015
imp 13016 89
all 13017
imp 13018 89
imp 13019 89
imp 13013 13020
imp 13021 89
imp 13022 12985
imp 11250 13023
imp 12013 12878
imp 1974 13025
all 13026
spec 13027 5 2982
spec 13024 1 13028
mp 1541 13029 2982
mp 1429 13030 2982
mp 12800 13007 13031
intro 13032
intro 13033
gen 13034
gen 13035
mp 12973 12978 13036
intro 13037
mp 12976 12977 13038
intro 13039
mp 12777 12969 13040
intro 13041
intro 13042
mp 12811 2982 2982
intro 13044
intro 13045
mp 12813 2982 13046
intro 13047
dne 13048
mp 12811 13043 13049
intro 13050
intro 12978
intro 13052
mp 12813 2982 13053
intro 13054
dne 13055
mp 12793 13051 13056
intro 13057
mp 12814 13058 2982
mp 12968 2982 13059
intro 13060
gen 13061
mp 12816 12943 13062
intro 13063
dne 13064
mp 12780 2982 13065
intro 13066
gen 13067
mp 12681 12767 13068
intro 13069
dne 13070
intro 13071
mp 12638 2982 2982
intro 13073
intro 13074
mp 12640 2982 13075
intro 13076
dne 13077
mp 12638 13072 13078
intro 13079
mp 12632 2982 2982
intro 13081
intro 13082
mp 12640 2982 13083
intro 13084
dne 13085
mp 12632 13080 13086
intro 13087
mp 12641 2982 2982
intro 13089
intro 13090
mp 12643 2982 13091
intro 13092
dne 13093
mp 12641 13088 13094
intro 13095
mp 1056 2982 2982
intro 13097
intro 13098
mp 12643 2982 13099
intro 13100
dne 13101
mp 1056 13096 13102
intro 13103
mp 12644 13104 2982
mp 12675 2982 13105
intro 13106
gen 13107
mp 12646 12662 13108
intro 13109
dne 13110
gen 13111
gen 13112
gen 13113
gen 13114
mp 1414 12629 13115
intro 13116
= 169 127
imp 13118 89
all 13119
imp 13120 89
imp 1397 12807
imp 13121 13122
all 13123
all 13124
imp 13125 89
all 13126
imp 13127 89
imp 1091 13128
all 13129
= 25 17
imp 13131 89
all 13132
imp 13133 89
spec 13129 5 2982
spec 92 5 2982
mp 13134 13135 13136
intro 13137
= 169 238
imp 13139 89
all 13140
imp 13141 89
imp 13142 13122
all 13143
all 13144
imp 13145 89
all 13146
imp 13147 89
imp 1214 13148
imp 13129 13149
all 13150
imp 1028 1351
all 13152
all 13153
imp 13154 89
all 13155
imp 13156 89
imp 8793 13157
ind 13129
= 0 300
imp 13160 89
all 13161
imp 13162 89
imp 13163 89
imp 298 13164
imp 13165 89
imp 11658 13166
imp 1028 13167
all 13168
all 13169
spec 13155 0 2982
= 169 17
imp 13172 89
all 13173
imp 13174 89
spec 181 5 2982
imp 97 7861
imp 2063 13177
spec 11263 0 11264
spec 13178 5 13179
mp 1028 13180 2982
spec 97 5 2982
mp 8793 13181 13182
mp 13175 13176 13183
intro 13184
dne 13185
intro 13186
intro 13187
gen 13188
gen 13189
mp 13170 13171 13190
intro 13191
intro 13192
mp 13158 13159 13193
mp 1091 2982 2982
= 169 241
imp 13196 89
all 13197
imp 13198 89
imp 1429 1309
imp 13199 13200
all 13201
all 13202
imp 13203 89
all 13204
imp 13205 89
imp 7966 89
all 13207
imp 1397 89
all 13209
imp 13210 89
= 393 300
imp 13212 89
all 13213
imp 13214 89
imp 13215 89
imp 298 13216
imp 13217 89
imp 13218 89
all 13219
imp 13220 89
all 13221
spec 1131 240 2982
spec 13222 127 13223
spec 13211 5 13224
imp 11990 12885
imp 1473 13226
all 13227
all 13228
imp 13229 89
all 13230
imp 13231 89
* 238 240
s 13233
= 169 13234
imp 13235 89
all 13236
imp 13237 89
* 1 13234
+ 13239 17
= 5 13240
imp 13241 89
all 13242
imp 13243 89
imp 13244 89
imp 13238 13245
imp 13246 89
imp 13001 12885
imp 1382 13248
all 13249
all 13250
imp 13251 89
imp 13247 13252
imp 13253 89
imp 13254 89
all 13255
= 356 240
imp 13257 89
all 13258
imp 13259 89
= 59 525
imp 13261 89
all 13262
imp 13263 89
imp 9352 13264
imp 1056 13265
all 13266
* 241 525
s 13268
= 169 13269
imp 13270 89
all 13271
imp 13272 89
* 1 13269
+ 13274 17
= 5 13275
imp 13276 89
all 13277
imp 13278 89
imp 13279 89
imp 13273 13280
imp 13281 89
= 525 1422
imp 13283 89
all 13284
imp 13285 89
imp 13286 89
imp 1420 13287
imp 13288 89
= 112 1422
imp 13290 89
all 13291
imp 13292 89
imp 13293 89
imp 1420 13294
imp 13295 89
imp 13289 13296
imp 1541 13297
all 13298
all 13299
imp 13300 89
imp 13282 13301
imp 13302 89
imp 13303 89
all 13304
imp 13305 89
imp 9352 13306
imp 13267 13307
imp 13260 13308
= 356 525
imp 13310 89
all 13311
imp 13312 89
= 59 405
imp 13314 89
all 13315
imp 13316 89
imp 1091 13317
imp 1056 13318
all 13319
= 5 7811
imp 13321 89
all 13322
imp 13323 89
imp 13324 89
imp 7809 13325
imp 13326 89
= 405 11983
imp 13328 89
all 13329
imp 13330 89
imp 13331 89
imp 11981 13332
imp 13333 89
= 112 11983
imp 13335 89
all 13336
imp 13337 89
imp 13338 89
imp 11981 13339
imp 13340 89
imp 13334 13341
imp 1287 13342
all 13343
all 13344
imp 13345 89
imp 13327 13346
imp 13347 89
imp 13348 89
all 13349
imp 13350 89
imp 12823 13351
imp 13320 13352
imp 13313 13353
all 13354
= 517 1295
imp 13356 89
all 13357
imp 13358 89
imp 13359 89
imp 1293 13360
imp 13361 89
imp 13362 1309
imp 1287 13363
all 13364
all 13365
imp 13366 89
imp 1283 13367
imp 13368 89
imp 13369 89
all 13370
imp 13371 89
imp 1091 13372
imp 1276 13373
imp 1269 13374
all 13375
all 13376
spec 1325 5 2982
spec 13377 112 13378
spec 13355 17 13379
spec 13309 1 13380
mp 1155 13381 2982
= 8 405
imp 13383 89
all 13384
imp 13385 89
imp 13386 13264
imp 1056 13387
spec 13388 1 2982
mp 1056 13389 2982
= 128 525
imp 13391 89
all 13392
imp 13393 89
= 25 240
imp 13395 89
all 13396
imp 13397 89
imp 12685 108
imp 13398 13399
spec 125 1 2982
spec 124 112 13401
spec 13400 240 13402
mp 1159 13403 2982
mp 13394 13404 2982
mp 12823 13390 13405
intro 13406
intro 13407
gen 13408
mp 1166 13382 13409
= 7309 127
imp 13411 89
all 13412
imp 13413 89
imp 7855 108
imp 12130 13415
spec 124 525 13401
spec 13416 112 13417
* 238 405
s 13419
= 7 13420
imp 13421 89
all 13422
imp 13423 89
* 1 13420
+ 13425 5
= 517 13426
imp 13427 89
all 13428
imp 13429 89
imp 13430 89
imp 13424 13431
imp 13432 89
= 8 517
imp 13434 89
all 13435
imp 13436 89
imp 13433 13437
= 8 393
imp 13439 89
all 13440
imp 13441 89
imp 1429 13442
all 13443
= 8 488
imp 13445 89
all 13446
imp 13447 89
imp 12456 13448
all 13449
all 13450
spec 1330 525 2982
spec 13451 240 13452
spec 13444 17 13453
spec 13438 1 13454
mp 7966 13455 2982
mp 13386 13418 13456
mp 13414 13457 2982
mp 1159 13410 13458
imp 12013 13296
imp 10736 13460
all 13461
all 13462
imp 13463 89
all 13464
imp 13465 89
spec 13464 1 2982
= 5 240
imp 13468 89
= 372 405
imp 13470 89
all 13471
imp 13472 89
= 525 12557
imp 13474 89
all 13475
imp 13476 89
imp 13477 89
imp 12556 13478
imp 13479 89
= 127 12557
imp 13481 89
all 13482
imp 13483 89
imp 13484 89
imp 12556 13485
imp 13486 89
imp 13480 13487
imp 13473 13488
= 240 11983
imp 13490 89
all 13491
imp 13492 89
imp 13493 89
imp 11981 13494
imp 13495 89
imp 13334 13496
imp 521 13497
all 13498
spec 13499 5 2982
spec 13489 1 13500
mp 1382 13501 2982
* 261 488
s 13503
= 7 13504
imp 13505 89
all 13506
imp 13507 89
* 1 13504
+ 13509 5
= 662 13510
imp 13511 89
all 13512
imp 13513 89
imp 13514 89
imp 13508 13515
imp 13516 89
imp 13517 13480
imp 13473 13518
imp 12037 13334
imp 521 13520
all 13521
spec 13522 5 2982
spec 13519 1 13523
mp 1382 13524 2982
mp 11990 13525 2982
mp 13001 13502 13526
intro 13527
spec 12133 240 12134
spec 12140 240 12141
mp 1473 13530 2982
mp 10251 13529 13531
mp 13469 13532 2982
mp 1382 13528 13533
mp 12885 2982 13534
intro 13535
* 6 517
s 13537
= 169 13538
imp 13539 89
all 13540
imp 13541 89
* 1 13538
+ 13543 17
= 127 13544
imp 13545 89
all 13546
imp 13547 89
imp 13548 89
imp 13542 13549
imp 13550 89
subst 2966 5 240 2982 2987
* 526 393
s 13553
= 7 13554
imp 13555 89
all 13556
imp 13557 89
* 1 13554
+ 13559 5
= 488 13560
imp 13561 89
all 13562
imp 13563 89
imp 13564 89
imp 13558 13565
imp 13566 89
* 1615 517
s 13568
= 7 13569
imp 13570 89
all 13571
imp 13572 89
* 1 13569
+ 13574 5
= 127 13575
imp 13576 89
all 13577
imp 13578 89
imp 13579 89
imp 13573 13580
imp 13581 89
= 239 13554
imp 13583 89
all 13584
imp 13585 89
+ 13559 127
= 488 13587
imp 13588 89
all 13589
imp 13590 89
imp 13591 89
imp 13586 13592
imp 13593 89
* 1615 488
s 13595
= 451 13596
imp 13597 89
all 13598
imp 13599 89
* 1 13596
+ 13601 240
= 662 13602
imp 13603 89
all 13604
imp 13605 89
imp 13606 89
imp 13600 13607
imp 13608 89
= 7 13596
imp 13610 89
all 13611
imp 13612 89
+ 13601 5
= 662 13614
imp 13615 89
all 13616
imp 13617 89
imp 13618 89
imp 13613 13619
imp 13620 89
imp 13621 6407
imp 13609 13622
* 919 662
s 13624
= 169 13625
imp 13626 89
all 13627
imp 13628 89
* 1 13625
+ 13630 17
= 407 13631
imp 13632 89
all 13633
imp 13634 89
imp 13635 89
imp 13629 13636
imp 13637 89
= 7 13625
imp 13639 89
all 13640
imp 13641 89
+ 13630 5
= 407 13643
imp 13644 89
all 13645
imp 13646 89
imp 13647 89
imp 13642 13648
imp 13649 89
imp 13650 104
imp 13638 13651
all 13652
* 261 407
s 13654
= 169 13655
imp 13656 89
all 13657
imp 13658 89
* 1 13655
+ 13660 17
= 811 13661
imp 13662 89
all 13663
imp 13664 89
imp 13665 89
imp 13659 13666
imp 13667 89
= 7 13655
imp 13669 89
all 13670
imp 13671 89
+ 13660 5
= 811 13673
imp 13674 89
all 13675
imp 13676 89
imp 13677 89
imp 13672 13678
imp 13679 89
imp 13680 104
imp 13668 13681
all 13682
all 13683
= 674 329
imp 13685 89
all 13686
imp 13687 89
imp 13688 89
imp 327 13689
imp 13690 89
= 674 341
imp 13692 89
all 13693
imp 13694 89
imp 13695 89
imp 340 13696
imp 13697 89
imp 13698 104
imp 13691 13699
all 13700
all 13701
all 13702
spec 354 393 2982
spec 13703 517 13704
spec 13684 240 13705
spec 13653 112 13706
spec 13623 1 13707
mp 13594 13708 2982
mp 13567 13709 2982
subst 13582 112 1 13710 2982
intro 13711
* 6 488
s 13713
= 169 13714
imp 13715 89
all 13716
imp 13717 89
* 1 13714
+ 13719 17
= 662 13720
imp 13721 89
all 13722
imp 13723 89
imp 13724 89
imp 13718 13725
imp 13726 89
subst 5417 240 5 13552 6176
subst 13727 5 240 13728 2982
mp 13567 13712 13729
subst 13551 240 5 13552 13730
mp 12885 2982 13731
intro 13732
mp 13469 13536 13733
intro 13734
dne 13735
intro 13736
intro 13737
gen 13738
gen 13739
mp 13229 13467 13740
intro 13741
intro 13742
mp 13251 2982 2982
intro 13744
intro 13745
mp 13253 2982 13746
intro 13747
dne 13748
mp 13251 13743 13749
intro 13750
mp 13247 2982 2982
intro 13752
intro 13753
mp 13253 2982 13754
intro 13755
dne 13756
mp 13247 13751 13757
intro 13758
mp 13254 13759 2982
mp 13466 2982 13760
intro 13761
gen 13762
mp 13256 13459 13763
intro 13764
dne 13765
mp 13232 2982 13766
intro 13767
gen 13768
mp 13208 13225 13769
intro 13770
dne 13771
mp 13206 2982 13772
intro 13773
gen 13774
mp 13127 13195 13775
intro 13776
dne 13777
intro 13778
= 25 168
imp 13780 89
all 13781
imp 13782 89
imp 186 108
imp 13783 13784
spec 124 193 13401
spec 13785 17 13786
spec 102 1 2982
mp 102 13787 13788
mp 1214 13789 2982
mp 1091 13779 13790
intro 13791
intro 13792
gen 13793
mp 13151 13194 13794
mp 13130 13138 13795
intro 13796
intro 13797
intro 13798
gen 13799
gen 13800
gen 13801
gen 13802
mp 1364 13117 13803
intro 13804
mp 304 2982 2982
intro 13806
intro 13807
mp 306 2982 13808
intro 13809
dne 13810
+ 5 299
= 13812 127
spec 13396 299 2982
* 5 323
+ 17 13815
= 13816 1
subst 6179 127 300 2982 6980
spec 5347 299 5348
subst 13817 300 127 13818 13819
mp 13813 13814 13820
intro 13821
mp 13398 2982 13822
intro 13823
gen 13824
mp 303 13811 13825
intro 13826
dne 13827
intro 13828
gen 13829
gen 13830
gen 13831
gen 13832
mp 1331 13805 13833
intro 13834
= 7 127
imp 13836 89
all 13837
imp 13838 89
* 6 240
s 13840
* 13841 1
* 13234 17
s 13843
= 13842 13844
imp 13845 89
all 13846
imp 13847 89
imp 13839 13848
all 13849
imp 13850 89
all 13851
imp 204 1163
imp 1056 13853
all 13854
* 6 525
s 13856
* 13857 1
* 7748 17
s 13859
= 13858 13860
imp 13861 89
all 13862
imp 13863 89
imp 1214 13864
all 13865
imp 13866 89
all 13867
imp 13868 89
imp 13855 13869
imp 1155 13870
spec 1231 17 2982
spec 13871 5 13872
mp 1269 13873 2982
mp 1276 13874 2982
= 372 13234
imp 13876 89
all 13877
imp 13878 89
+ 13239 112
= 5 13880
imp 13881 89
all 13882
imp 13883 89
imp 13884 89
imp 13879 13885
imp 13886 89
imp 1397 12885
imp 1382 13888
all 13889
all 13890
imp 13891 89
imp 13887 13892
imp 13893 89
imp 13894 89
all 13895
imp 13896 89
* 323 5
s 13898
* 322 240
+ 13900 17
* 13899 13901
+ 240 13902
= 13903 329
imp 13904 89
all 13905
imp 13906 89
imp 13907 89
imp 327 13908
imp 13909 89
* 13269 112
s 13911
* 13268 405
+ 13913 127
* 13912 13914
+ 405 13915
= 13916 1295
imp 13917 89
all 13918
imp 13919 89
imp 13920 89
imp 1293 13921
imp 13922 89
imp 1302 13923
imp 1287 13924
all 13925
all 13926
imp 13927 89
imp 13910 13928
imp 13929 89
s 308
* 293 127
+ 13932 5
* 13931 13933
+ 127 13934
spec 13895 13935 2982
= 25 322
imp 13937 89
all 13938
imp 13939 89
imp 121 12139
spec 175 5 2982
spec 13941 293 13942
= 128 322
imp 13944 89
all 13945
imp 13946 89
= 25 127
imp 13948 89
all 13949
imp 13950 89
= 113 240
imp 13952 89
all 13953
imp 13954 89
imp 12685 121
imp 13955 13956
= 128 17
imp 13958 89
all 13959
imp 13960 89
imp 108 1335
imp 13961 13962
all 13963
spec 125 5 2982
spec 13964 112 13965
spec 13957 293 13966
mp 13951 13967 2982
+ 11828 1
= 13969 322
imp 13970 89
all 13971
imp 13972 89
= 128 11828
imp 13974 89
all 13975
imp 13976 89
* 51 240
= 769 13978
imp 13979 89
all 13980
imp 13981 89
+ 13978 1
= 13983 5
imp 13984 89
all 13985
imp 13986 89
imp 13987 12685
imp 13982 13988
= 1623 17
imp 13990 89
all 13991
imp 13992 89
imp 108 12692
imp 13993 13994
all 13995
spec 125 112 2982
spec 13996 7732 13997
spec 13989 293 13998
= 112 7732
imp 6407 12685
spec 110 112 2982
spec 14001 7732 14002
= 1 11828
spec 56 112 2982
refl 7732
law 14006
subst 14004 7732 112 14005 14007
mp 14000 14003 14008
mp 13977 13999 14009
= 128 127
imp 14011 89
all 14012
imp 14013 89
= 13983 246
imp 14015 89
all 14016
imp 14017 89
imp 12685 14018
imp 11014 14019
= 356 241
imp 14021 89
all 14022
imp 14023 89
+ 8094 1
= 14025 1545
imp 14026 89
all 14027
imp 14028 89
imp 108 14029
imp 14024 14030
all 14031
= 14025 148
imp 14033 89
all 14034
imp 14035 89
imp 108 14036
imp 1269 14037
all 14038
all 14039
spec 157 51 2982
spec 14040 168 14041
spec 14032 112 14042
spec 14020 112 14043
mp 11010 14044 11023
spec 92 112 2982
mp 14014 14045 14046
mp 13973 14010 14047
mp 13947 13968 14048
mp 13940 13943 14049
mp 327 2982 14050
* 1 13933
+ 14052 127
* 14053 294
+ 14054 5
= 13935 14055
spec 13905 14053 2982
s 1246
* 14058 13901
+ 240 14059
* 1 13901
+ 14061 240
* 14062 323
+ 14063 17
= 14060 14064
* 13234 1
s 14066
* 13233 525
+ 14068 5
* 14067 14069
+ 525 14070
* 1 14069
+ 14072 525
* 14073 13234
+ 14074 5
= 14071 14075
all 14076
* 13269 1
s 14078
* 13268 17
+ 14080 5
* 14079 14081
+ 17 14082
* 1 14081
+ 14084 17
* 14085 13269
+ 14086 5
= 14083 14087
all 14088
all 14089
spec 1244 293 2982
spec 14090 127 14091
spec 14077 5 14092
spec 14065 1 14093
mp 14056 14057 14094
intro 14095
mp 13907 14051 14096
intro 14097
mp 13910 2982 14098
* 1289 1
= 14100 13915
imp 14101 89
all 14102
imp 14103 89
* 7805 1
= 14105 5
imp 14106 89
all 14107
imp 14108 89
+ 517 5
= 14110 7811
imp 14111 89
all 14112
imp 14113 89
imp 14114 89
imp 7809 14115
imp 14116 89
imp 14109 14117
imp 7818 14118
+ 14068 112
* 13844 14120
= 169 12465
imp 14122 89
all 14123
imp 14124 89
+ 12470 17
= 393 14126
imp 14127 89
all 14128
imp 14129 89
imp 14130 89
imp 14125 14131
imp 14132 89
* 12465 1
= 14134 5
imp 14135 89
all 14136
imp 14137 89
+ 393 5
= 14139 14126
imp 14140 89
all 14141
imp 14142 89
imp 14143 89
imp 14125 14144
imp 14145 89
imp 14138 14146
imp 14133 14147
all 14148
= 169 13009
imp 14150 89
all 14151
imp 14152 89
+ 13014 17
= 488 14154
imp 14155 89
all 14156
imp 14157 89
imp 14158 89
imp 14153 14159
imp 14160 89
* 13009 1
= 14162 5
imp 14163 89
all 14164
imp 14165 89
+ 488 5
= 14167 14154
imp 14168 89
all 14169
imp 14170 89
imp 14171 89
imp 14153 14172
imp 14173 89
imp 14166 14174
imp 14161 14175
all 14176
all 14177
= 662 329
imp 14179 89
all 14180
imp 14181 89
imp 14182 89
imp 327 14183
imp 14184 89
+ 662 5
= 14186 329
imp 14187 89
all 14188
imp 14189 89
imp 14190 89
imp 327 14191
imp 14192 89
imp 1250 14193
imp 14185 14194
all 14195
all 14196
all 14197
spec 1264 525 2982
spec 14198 240 14199
spec 14178 5 14200
spec 14149 1 14201
spec 14119 14121 14202
mp 1302 14203 2982
= 14100 13912
imp 14205 89
all 14206
imp 14207 89
* 526 405
s 14209
* 14210 127
s 14211
= 14105 14212
imp 14213 89
all 14214
imp 14215 89
* 14212 5
= 14105 14217
imp 14218 89
all 14219
imp 14220 89
imp 14216 14221
= 14134 17
imp 14223 89
all 14224
imp 14225 89
= 14134 69
imp 14227 89
all 14228
imp 14229 89
imp 14226 14230
all 14231
spec 1076 13841 2982
spec 14232 13844 14233
spec 14222 14120 14234
= 7 525
imp 14236 89
all 14237
imp 14238 89
* 6 405
s 14240
* 14241 1
= 14242 14212
imp 14243 89
all 14244
imp 14245 89
imp 14239 14246
spec 14247 5 2982
mp 1287 14248 2982
mp 14208 14235 14249
mp 14104 14204 14250
intro 14251
intro 14252
gen 14253
gen 14254
mp 13927 14099 14255
intro 14256
mp 13930 13936 14257
intro 14258
mp 13897 2982 14259
intro 14260
gen 14261
mp 13852 13875 14262
intro 14263
dne 14264
intro 14265
intro 14266
intro 14267
gen 14268
gen 14269
gen 14270
gen 14271
mp 1326 13835 14272
intro 14273
mp 327 2982 2982
intro 14275
intro 14276
mp 335 2982 14277
intro 14278
dne 14279
mp 327 2982 14280
mp 333 2982 2982
intro 14282
intro 14283
mp 335 2982 14284
intro 14285
dne 14286
+ 525 17
= 14288 13880
imp 14289 89
all 14290
imp 14291 89
= 14066 17
imp 14293 89
all 14294
+ 13274 127
= 406 14296
imp 14297 89
all 14298
imp 14299 89
* 8 13234
+ 14301 112
= 14288 14302
spec 14298 8 2982
* 18 13269
+ 14305 127
= 5400 14306
* 5 13234
+ 14308 112
subst 5252 525 14309 2982 5254
* 17 13269
+ 14311 127
+ 14312 1
= 14313 14306
* 13269 5
= 1 14315
refl 14066
law 14317
subst 14316 14066 17 2982 14318
subst 10916 17 14066 14319 10924
+ 14312 14315
= 14321 1
* 127 240
* 1 14323
* 5 14323
+ 9478 112
+ 14325 14326
+ 5 14327
+ 10415 14328
+ 14324 14329
+ 1 14330
= 1 14306
= 14306 1
+ 14325 9478
+ 5 14334
+ 10415 14335
+ 14324 14336
+ 1 14337
+ 14338 112
* 240 525
* 5 14340
* 17 14340
+ 14342 9480
+ 17 14343
+ 10135 14344
+ 14341 14345
+ 5 14346
+ 14347 127
= 14348 1
+ 14337 112
+ 1 14350
+ 14346 127
+ 5 14352
= 14353 8
= 14352 1
+ 14336 112
+ 14324 14356
+ 14345 127
+ 14341 14358
+ 14341 1
= 14359 14360
= 14358 1
+ 14335 112
+ 10415 14363
+ 14344 127
+ 10135 14365
+ 10135 1
= 14366 14367
= 14365 1
+ 14334 112
+ 5 14370
+ 14343 127
+ 17 14372
= 14373 25
+ 14343 1
+ 9480 1
+ 14342 14376
= 14375 14377
* 525 405
* 112 14379
+ 14380 5
+ 14381 1
+ 14380 8
= 14382 14383
all 14384
spec 23 14325 2982
spec 14385 9478 14386
spec 14378 112 14387
refl 14371
law 14389
subst 14374 14370 14327 14388 14390
+ 14344 1
+ 17 14375
= 14392 14393
spec 5391 14334 5392
spec 14394 112 14395
subst 14369 14371 14328 14391 14396
refl 14364
law 14398
subst 14368 14363 14328 14397 14399
+ 14345 1
+ 10135 14392
= 14401 14402
+ 10137 5
+ 14404 1
+ 10137 8
= 14405 14406
all 14407
spec 23 10415 2982
spec 14408 14335 14409
spec 14403 112 14410
subst 14362 14364 14329 14400 14411
refl 14357
law 14413
subst 14361 14356 14329 14412 14414
+ 14346 1
+ 14341 14401
= 14416 14417
* 17 14379
+ 14419 5
+ 14420 1
+ 14419 8
= 14421 14422
all 14423
spec 23 14324 2982
spec 14424 14336 14425
spec 14418 112 14426
subst 14355 14357 14330 14415 14427
refl 14351
law 14429
subst 14354 14350 14330 14428 14430
+ 14347 1
+ 5 14416
= 14432 14433
spec 23 1 2982
spec 22 14337 14435
spec 14434 112 14436
subst 14349 14351 14331 14431 14437
= 14306 5314
= 14305 1
+ 14323 240
+ 51 14441
* 13 14442
+ 14340 525
+ 51 14444
* 5271 14445
= 14446 1
+ 14324 10415
+ 1 14448
+ 14449 14335
+ 14341 10135
+ 5 14451
+ 14452 14344
= 14453 1
+ 14448 14335
+ 1 14455
+ 14451 14344
+ 5 14457
= 14458 8
+ 14451 1
+ 14341 14367
= 14460 14461
spec 14424 10415 14425
spec 14462 14335 14463
refl 14456
law 14465
subst 14459 14455 14337 14464 14466
+ 14452 1
+ 5 14460
= 14468 14469
spec 22 14448 14435
spec 14470 14335 14471
subst 14454 14456 14338 14467 14472
* 1 14442
* 5 14442
+ 14474 14475
* 5 14445
* 17 14445
+ 14477 14478
= 14479 1
+ 14449 14475
+ 14452 14478
= 14482 14468
= 14478 1
* 5 51
* 5 14441
+ 14485 14486
* 17 51
* 17 14444
+ 14488 14489
= 14490 1
+ 5 14486
+ 17 14489
= 14493 25
+ 14340 1
* 17 14495
+ 14342 70
= 14496 14497
* 112 8
+ 148 1065
= 14499 14500
all 14501
spec 74 5 2982
spec 14502 14323 14503
spec 14498 240 14504
refl 14492
law 14506
subst 14494 14486 14334 14505 14507
+ 1 14489
= 14490 14509
spec 53 5 2982
refl 14487
law 14512
subst 14510 14485 5 14511 14513
subst 14491 14492 14335 14508 14514
* 17 356
+ 14488 70
= 14516 14517
spec 14502 51 14503
spec 14518 14441 14519
subst 14484 14487 14335 14515 14520
refl 14481
law 14522
subst 14483 14475 14335 14521 14523
+ 1 14478
= 14479 14525
= 14477 1
* 1 14441
+ 52 14528
* 5 14444
+ 14485 14530
= 14531 1
+ 1 14528
+ 5 14530
= 14534 8
* 5 14495
+ 14341 59
= 14536 14537
spec 74 1 2982
spec 73 14323 14539
spec 14538 240 14540
refl 14533
law 14542
subst 14535 14528 14448 14541 14543
+ 1 14530
= 14531 14545
refl 14529
law 14547
subst 14546 52 1 9084 14548
subst 14532 14533 14449 14544 14549
* 5 356
+ 14485 59
= 14551 14552
spec 73 51 14539
spec 14553 14441 14554
subst 14527 14529 14449 14550 14555
refl 14476
law 14557
subst 14526 14474 14449 14556 14558
subst 14480 14481 14450 14524 14559
* 5271 1
+ 59 70
= 14561 14562
spec 80 1 2982
spec 79 5 14564
spec 14563 14442 14565
subst 14447 14476 14450 14560 14566
subst 14447 14450 14338 14473 14567
* 13 13234
* 5271 13269
= 14570 14561
= 13269 1
+ 14441 51
+ 14444 51
= 14574 1
+ 51 240
+ 14323 14576
+ 14340 356
+ 51 14495
= 14578 14579
+ 14379 8
+ 14379 1
+ 5 14582
= 14581 14583
all 14584
spec 34 14323 2982
spec 14585 51 14586
spec 14580 240 14587
+ 240 51
+ 14323 14589
+ 525 51
+ 14340 14591
= 14592 14495
+ 1 525
= 1623 14594
spec 15 240 2982
spec 14595 51 14596
refl 14590
law 14598
subst 14593 14589 14576 14597 14599
+ 14444 1
+ 14340 1623
= 14601 14602
+ 14379 5
+ 14604 1
= 14605 14581
all 14606
spec 23 14323 2982
spec 14607 240 14608
spec 14603 51 14609
subst 14575 14590 14577 14600 14610
subst 14575 14577 14442 14588 14611
s 14441
= 1 14574
+ 14441 0
s 14615
+ 14444 0
s 14617
= 14618 193
add0 14441
law 14620
refl 14616
law 14622
subst 14619 14615 14441 14621 14623
addS 14441 0
law 14625
subst 14575 14616 14613 14624 14626
refl 14573
law 14628
subst 14614 14573 14613 14627 14629
= 13269 193
= 13268 1
+ 51 127
* 14633 240
* 14576 525
= 14635 1
+ 240 14323
spec 14595 14323 14596
+ 13978 14323
* 51 525
+ 14640 14340
+ 1 14340
= 14641 14642
spec 56 240 2982
refl 14639
law 14645
subst 14643 13978 240 14644 14646
* 14576 1
* 240 1
+ 55 14649
= 14648 14650
+ 51 5
* 14652 1
+ 55 59
= 14653 14654
all 14655
spec 80 51 2982
spec 14656 127 14657
spec 14651 240 14658
subst 14636 14639 14637 14647 14659
subst 14636 14637 14441 14638 14660
= 13268 9471
= 241 1
+ 127 51
= 769 5415
spec 15 127 2982
spec 14665 51 14666
= 1 14589
= 14589 1
+ 127 0
s 14670
+ 240 0
s 14672
= 14673 193
add0 127
law 14675
refl 14671
law 14677
subst 14674 14670 127 14676 14678
addS 127 0
law 14680
subst 14669 14671 238 14679 14681
refl 14664
law 14683
subst 14668 14664 238 14682 14684
subst 14663 14664 14633 14667 14685
refl 13233
law 14687
subst 14662 238 14633 14686 14688
subst 14632 14634 14441 14661 14689
refl 13234
law 14691
subst 14631 13233 14441 14690 14692
subst 14572 14613 14573 14630 14693
subst 14572 14573 14442 14612 14694
refl 14569
law 14696
subst 14571 13234 14442 14695 14697
= 14305 13274
refl 14301
law 14700
subst 14699 8 13 5349 14701
subst 14440 14569 14443 14698 14702
subst 14440 14443 14338 14568 14703
refl 14302
law 14705
subst 14439 14301 14338 14704 14706
subst 14333 14339 14331 14438 14707
subst 14332 14302 14331 14708 14706
+ 14328 14449
+ 9480 127
+ 14342 14711
+ 17 14712
+ 14713 14452
= 14714 1
+ 10415 14327
+ 14324 14716
+ 1 14717
+ 5 14718
+ 10135 14712
+ 14341 14720
+ 5 14721
+ 17 14722
= 14723 1
+ 5 14717
+ 1 14725
+ 17 14721
+ 5 14727
= 14728 8
= 14727 1
+ 5 14716
+ 14324 14731
+ 17 14720
+ 14341 14733
= 14734 14360
+ 17 14367
+ 10135 25
= 14736 14737
spec 5366 10415 5367
spec 14738 14327 14739
refl 14732
law 14741
subst 14735 14731 14329 14740 14742
+ 17 14360
+ 14341 25
= 14744 14745
spec 5366 14324 5367
spec 14746 14716 14747
subst 14730 14732 14330 14743 14748
refl 14726
law 14750
subst 14729 14725 14330 14749 14751
spec 32 14717 5368
subst 14724 14726 14331 14752 14753
+ 14327 14449
+ 5 14755
+ 14712 14452
+ 17 14757
= 14758 25
= 14757 1
+ 10415 14326
+ 14324 14761
+ 1 14762
+ 14325 14763
+ 10135 14711
+ 14341 14765
+ 5 14766
+ 14342 14767
= 14768 1
+ 14325 14762
+ 1 14770
+ 14342 14766
+ 5 14772
= 14773 8
= 14772 1
+ 14325 14761
+ 14324 14776
+ 14342 14765
+ 14341 14778
= 14779 14360
+ 14342 14367
+ 14342 1
+ 10135 14782
= 14781 14783
+ 14380 1
+ 5 14785
= 14383 14786
all 14787
spec 34 14325 2982
spec 14788 10415 14789
spec 14784 14326 14790
refl 14777
law 14792
subst 14780 14776 14716 14791 14793
+ 14342 14360
+ 14341 14782
= 14795 14796
spec 14788 14324 14789
spec 14797 14761 14798
subst 14775 14777 14717 14794 14799
refl 14771
law 14801
subst 14774 14770 14717 14800 14802
+ 14342 8
+ 5 14782
= 14804 14805
spec 14788 1 14789
spec 14806 14762 14807
subst 14769 14771 14718 14803 14808
+ 14326 14449
+ 14325 14810
+ 14711 14452
+ 14342 14812
= 14813 14782
= 14812 1
+ 10415 112
+ 14324 14816
+ 1 14817
+ 9478 14818
+ 10135 127
+ 14341 14820
+ 5 14821
+ 9480 14822
= 14823 1
+ 9478 14817
+ 1 14825
+ 9480 14821
+ 5 14827
= 14828 8
= 14827 1
+ 9478 14816
+ 14324 14831
+ 9480 14820
+ 14341 14833
= 14834 14360
+ 9480 14367
+ 10135 14376
= 14836 14837
* 112 405
+ 14839 8
+ 14839 1
+ 5 14841
= 14840 14842
all 14843
spec 34 9478 2982
spec 14844 10415 14845
spec 14838 112 14846
refl 14832
law 14848
subst 14835 14831 14761 14847 14849
+ 9480 14360
+ 14341 14376
= 14851 14852
spec 14844 14324 14845
spec 14853 14816 14854
subst 14830 14832 14762 14850 14855
refl 14826
law 14857
subst 14829 14825 14762 14856 14858
+ 9480 8
+ 5 14376
= 14860 14861
spec 14844 1 14845
spec 14862 14817 14863
subst 14824 14826 14763 14859 14864
+ 112 14449
+ 9478 14866
+ 127 14452
+ 9480 14868
= 14869 14376
= 14868 1
+ 112 14448
+ 1 14872
+ 127 14451
+ 5 14874
= 14875 8
= 14874 1
+ 112 10415
+ 14324 14878
+ 127 10135
+ 14341 14880
= 14881 14360
spec 5315 10415 5316
refl 14879
law 14884
subst 14882 14878 14816 14883 14885
+ 127 14360
+ 14341 128
= 14887 14888
spec 5324 14324 5325
spec 14889 10415 14890
subst 14877 14879 14817 14886 14891
refl 14873
law 14893
subst 14876 14872 14817 14892 14894
spec 5291 14448 5326
subst 14871 14873 14818 14895 14896
refl 14867
law 14898
subst 14870 14866 14818 14897 14899
+ 14711 1
+ 9480 128
= 14901 14902
+ 14839 5
+ 14904 1
= 14905 14840
all 14906
spec 23 9478 2982
spec 14907 112 14908
spec 14903 14449 14909
subst 14815 14867 14819 14900 14910
subst 14815 14819 14763 14865 14911
refl 14811
law 14913
subst 14814 14810 14763 14912 14914
+ 14712 1
+ 14342 14901
= 14916 14917
spec 14385 14326 14386
spec 14918 14449 14919
subst 14760 14811 14764 14915 14920
subst 14760 14764 14718 14809 14921
refl 14756
law 14923
subst 14759 14755 14718 14922 14924
+ 14713 1
+ 17 14916
= 14926 14927
spec 5391 14327 5392
spec 14928 14449 14929
subst 14715 14756 14719 14925 14930
subst 14715 14719 14331 14754 14931
+ 14328 14066
+ 14713 14315
= 14934 14926
= 14315 1
* 14442 1
* 14445 5
= 14938 1
* 14441 1
+ 55 14940
* 14444 5
+ 357 14942
= 14943 1
+ 1 14940
+ 5 14942
= 14946 8
= 14942 1
* 14323 1
+ 14949 14649
* 14340 5
+ 14951 10143
= 14952 1
+ 14324 14649
+ 14341 10143
= 14955 14360
spec 9472 1 9473
refl 14954
law 14958
subst 14956 14649 10415 14957 14959
+ 1 10143
= 14952 14961
= 14951 1
* 127 10415
* 240 10135
= 14965 1
* 1 127
* 14967 240
* 9478 1
* 5 14649
= 14969 14970
spec 86 1 2982
spec 85 127 14972
spec 14971 240 14973
* 127 1
* 14975 240
* 9491 525
= 14977 9471
= 14649 10415
spec 66 127 2982
spec 14979 1 14980
refl 14976
law 14982
subst 14978 14975 14967 14981 14983
= 1 14977
* 9491 1
* 240 59
= 14986 14987
* 10143 1
* 525 59
= 14989 14990
all 14991
spec 86 127 2982
spec 14992 1 14993
spec 14988 240 14994
subst 14985 14976 14964 14995 14983
subst 14966 14976 14968 14984 14996
subst 14966 14968 14324 14974 14997
* 127 14649
* 240 10143
= 15000 14649
refl 14999
law 15002
subst 15001 14649 10415 14957 15003
* 14340 1
* 240 9445
= 15005 15006
spec 14992 240 14993
spec 15007 1 15008
subst 14963 14999 14964 15004 15009
subst 14963 14964 14324 14998 15010
refl 14950
law 15012
subst 14962 14949 14324 15011 15013
subst 14953 14954 14448 14960 15014
* 14444 1
+ 15005 9445
= 15016 15017
* 14604 1
* 14379 1
+ 15020 59
= 15019 15021
all 15022
spec 80 14323 2982
spec 15023 240 15024
spec 15018 1 15025
subst 14948 14950 14448 15015 15026
refl 14945
law 15028
subst 14947 14940 14448 15027 15029
+ 1 14942
= 14943 15031
refl 14941
law 15033
subst 15032 55 1 9086 15034
subst 14944 14945 14449 15030 15035
* 14445 1
+ 55 15016
= 15037 15038
spec 14656 14441 14657
spec 15039 1 15040
subst 14939 14941 14449 15036 15041
= 14315 64
subst 15043 13234 14442 14695 14318
subst 14936 14937 14449 15042 15044
refl 14933
law 15046
subst 14935 14066 14449 15045 15047
+ 1 14315
= 14321 15049
= 14312 1
= 14312 5314
= 14311 1
= 14311 70
refl 14308
law 15055
subst 15054 13234 14442 14695 15056
subst 15053 14475 14335 14521 15057
refl 14309
law 15059
subst 15052 14308 14335 15058 15060
subst 15051 14363 14328 14397 15061
+ 14309 14066
refl 15063
law 15064
subst 15050 14309 14328 15062 15065
subst 14322 14933 14710 15048 15066
subst 14322 14710 14331 14932 15067
subst 14322 14331 14302 14709 15068
subst 14314 14066 17 14320 15069
subst 14307 14309 525 14310 15070
mp 14303 14304 15071
intro 15072
mp 14300 2982 15073
intro 15074
gen 15075
mp 14295 2982 15076
intro 15077
dne 15078
mp 14292 2982 15079
intro 15080
gen 15081
mp 332 14287 15082
intro 15083
dne 15084
mp 1255 14281 15085
intro 15086
intro 15087
intro 15088
gen 15089
gen 15090
gen 15091
gen 15092
gen 15093
mp 1265 14274 15094
intro 15095
+ 10323 17
* 1365 15097
+ 112 15098
= 15099 1
* 5 112
* 1 15101
* 1 9463
* 112 112
* 17 15104
* 1 15105
+ 17 9463
+ 5 15107
+ 15106 15108
+ 15103 15109
+ 15102 15110
+ 64 15111
* 5 15097
+ 15113 112
* 15114 238
+ 15115 17
= 1 15116
= 15116 1
+ 15106 15107
+ 15103 15119
+ 15102 15120
+ 64 15121
+ 15122 5
* 17 127
* 5 15124
* 112 127
* 5 15126
* 127 127
* 112 15128
* 5 15129
+ 112 15126
+ 15130 15131
+ 15127 15132
+ 15125 15133
+ 9461 15134
+ 15135 17
= 15136 1
+ 15121 5
+ 64 15138
+ 15134 17
+ 9461 15140
+ 9461 1
= 15141 15142
= 15140 1
+ 15120 5
+ 15102 15145
+ 15133 17
+ 15125 15147
+ 15125 1
= 15148 15149
= 15147 1
+ 15119 5
+ 15103 15152
+ 15132 17
+ 15127 15154
+ 15127 1
= 15155 15156
= 15154 1
+ 15107 5
+ 15106 15159
+ 15131 17
+ 15130 15161
+ 15130 1
= 15162 15163
= 15161 1
+ 5 9463
+ 17 15166
spec 5288 9463 5294
+ 9463 5
+ 17 15169
+ 15126 17
+ 112 15171
= 15172 113
+ 15126 1
+ 1 15126
= 15174 15175
spec 15 9463 2982
spec 15176 5 15177
refl 15170
law 15179
subst 15173 15169 15166 15178 15180
+ 15131 1
+ 112 15174
= 15182 15183
spec 5338 9463 5339
spec 15184 5 15185
subst 15165 15170 15167 15181 15186
subst 15165 15167 15108 15168 15187
refl 15160
law 15189
subst 15164 15159 15108 15188 15190
+ 15132 1
+ 15130 15182
= 15192 15193
* 240 240
* 127 15195
* 17 15196
+ 15197 5
+ 15198 1
+ 15197 8
= 15199 15200
all 15201
spec 23 15106 2982
spec 15202 15107 15203
spec 15194 5 15204
subst 15158 15160 15109 15191 15205
refl 15153
law 15207
subst 15157 15152 15109 15206 15208
+ 15133 1
+ 15127 15192
= 15210 15211
* 17 14323
+ 15213 5
+ 15214 1
+ 15213 8
= 15215 15216
all 15217
spec 23 15103 2982
spec 15218 15119 15219
spec 15212 5 15220
subst 15151 15153 15110 15209 15221
refl 15146
law 15223
subst 15150 15145 15110 15222 15224
+ 15134 1
+ 15125 15210
= 15226 15227
* 112 240
* 17 15229
+ 15230 5
+ 15231 1
+ 15230 8
= 15232 15233
all 15234
spec 23 15102 2982
spec 15235 15120 15236
spec 15228 5 15237
subst 15144 15146 15111 15225 15238
refl 15139
law 15240
subst 15143 15138 15111 15239 15241
+ 15135 1
+ 9461 15226
= 15243 15244
+ 15169 1
+ 9463 8
= 15246 15247
all 15248
spec 23 64 2982
spec 15249 15121 15250
spec 15245 5 15251
subst 15137 15139 15112 15242 15252
= 15116 42
= 15115 1
+ 15103 17
+ 64 15256
+ 51 112
* 15257 15258
+ 15127 112
+ 9461 15260
* 15261 14633
= 15262 1
+ 64 15102
+ 15264 15120
+ 9461 15125
+ 15266 1
+ 9461 15149
= 15267 15268
spec 15249 15102 15250
spec 15269 15120 15270
* 64 15258
* 15256 15258
+ 15272 15273
* 9461 14633
* 15260 14633
+ 15275 15276
= 15277 1
+ 15264 15273
+ 15266 15276
= 15280 15267
= 15276 1
+ 15103 15106
+ 15283 15107
+ 15127 15130
+ 15285 1
+ 15127 15163
= 15286 15287
spec 15218 15106 15219
spec 15288 15107 15289
* 15103 15258
* 17 15258
+ 15291 15292
* 15127 14633
* 112 14633
+ 15294 15295
= 15296 1
+ 15283 15292
+ 15285 15295
= 15299 15286
= 15295 1
+ 14488 9463
* 112 51
+ 15303 15126
= 15304 15175
spec 53 17 2982
refl 15302
law 15307
subst 15305 14488 17 15306 15308
* 112 356
+ 15303 1065
= 15310 15311
* 127 8
* 127 5
+ 15314 14975
= 15313 15315
all 15316
spec 74 17 2982
spec 15317 51 15318
spec 15312 112 15319
subst 15301 15302 15107 15309 15320
refl 15298
law 15322
subst 15300 15292 15107 15321 15323
+ 1 15295
= 15296 15325
= 15294 1
* 15103 51
* 15103 112
+ 15328 15329
* 15127 51
* 15127 127
+ 15331 15332
= 15333 1
+ 15103 15329
+ 15127 15332
= 15336 15156
= 15332 1
* 9463 112
* 1 15339
* 15126 127
* 5 15341
= 15342 59
* 15126 1
* 112 14975
= 15344 15345
* 15314 1
* 127 59
= 15347 15348
all 15349
spec 86 17 2982
spec 15350 112 15351
spec 15346 112 15352
refl 15340
law 15354
subst 15343 15339 15105 15353 15355
* 15127 1
* 5 15344
= 15357 15358
spec 85 9463 14972
spec 15359 112 15360
subst 15338 15340 15106 15356 15361
refl 15335
law 15363
subst 15337 15329 15106 15362 15364
+ 1 15332
= 15333 15366
spec 53 15103 2982
refl 15330
law 15369
subst 15367 15328 15103 15368 15370
subst 15334 15335 15283 15365 15371
* 15127 356
+ 15331 15357
= 15373 15374
* 15213 8
* 15213 5
* 15213 1
+ 15377 15378
= 15376 15379
all 15380
spec 74 15103 2982
spec 15381 51 15382
spec 15375 112 15383
subst 15327 15330 15283 15372 15384
refl 15293
law 15386
subst 15326 15291 15283 15385 15387
subst 15297 15298 15284 15324 15388
* 15260 1
+ 15357 1065
= 15390 15391
* 15214 1
+ 15378 59
= 15393 15394
all 15395
spec 80 15103 2982
spec 15396 17 15397
spec 15392 15258 15398
subst 15282 15293 15284 15389 15399
subst 15282 15284 15120 15290 15400
refl 15279
law 15402
subst 15281 15273 15120 15401 15403
+ 1 15276
= 15277 15405
= 15275 1
* 64 51
* 64 112
+ 15408 15409
* 9461 51
* 9461 127
+ 15411 15412
= 15413 1
+ 64 15409
+ 9461 15412
= 15416 15142
* 9461 1
* 5 70
= 15418 15419
spec 85 5 14972
spec 15420 112 15421
refl 15415
law 15423
subst 15417 15409 15102 15422 15424
+ 1 15412
= 15413 15426
spec 53 64 2982
refl 15410
law 15429
subst 15427 15408 64 15428 15430
subst 15414 15415 15264 15425 15431
* 9461 356
+ 15411 15418
= 15433 15434
* 9463 8
* 9463 5
+ 15437 9527
= 15436 15438
all 15439
spec 74 64 2982
spec 15440 51 15441
spec 15435 112 15442
subst 15407 15410 15264 15432 15443
refl 15274
law 15445
subst 15406 15272 15264 15444 15446
subst 15278 15279 15265 15404 15447
* 15261 1
+ 15418 15390
= 15449 15450
* 15169 1
+ 9527 59
= 15452 15453
all 15454
spec 80 64 2982
spec 15455 15256 15456
spec 15451 15258 15457
subst 15263 15274 15265 15448 15458
subst 15263 15265 15122 15271 15459
* 15257 261
* 15261 238
= 15462 15449
= 238 1
+ 112 51
spec 5315 51 5316
= 1 14664
= 14664 1
+ 112 0
s 15469
= 14671 193
add0 112
law 15472
refl 15470
law 15474
subst 15471 15469 112 15473 15475
addS 112 0
law 15477
subst 15468 15470 261 15476 15478
refl 15465
law 15480
subst 15467 15465 261 15479 15481
subst 15464 15465 15258 15466 15482
refl 15461
law 15484
subst 15463 261 15258 15483 15485
* 1 238
= 15115 15487
= 15114 1
+ 64 15103
+ 15490 17
+ 9461 15127
+ 15492 1
+ 9461 15156
= 15493 15494
spec 15249 15103 15250
spec 15495 17 15496
= 15114 5400
= 15113 1
* 1 15166
* 5 25
+ 9461 59
= 15501 15502
spec 73 5 14539
spec 15503 9463 15504
= 15113 59
= 15097 1
= 15097 42
= 14975 14967
spec 66 112 2982
spec 15509 17 15510
refl 1234
law 15512
subst 15508 1144 9463 15511 15513
subst 15507 15169 15166 15178 15514
refl 1237
law 15516
subst 15506 1234 15166 15515 15517
subst 15499 15500 15490 15505 15518
refl 1238
law 15520
subst 15498 1237 15490 15519 15521
subst 15489 15491 15257 15497 15522
refl 1239
law 15524
subst 15488 1238 15257 15523 15525
subst 15255 15461 15259 15486 15526
subst 15255 15259 15122 15460 15527
refl 1240
law 15529
subst 15254 1239 15122 15528 15530
subst 15118 15123 15112 15253 15531
subst 15117 1240 15112 15532 15530
+ 15106 15166
+ 15103 15534
+ 15102 15535
+ 64 15536
+ 17 15537
+ 17 15126
+ 15130 15539
+ 15127 15540
+ 15125 15541
+ 9461 15542
+ 112 15543
= 15544 1
+ 17 15536
+ 64 15546
+ 112 15542
+ 9461 15548
= 15549 15142
= 15548 1
+ 17 15535
+ 15102 15552
+ 112 15541
+ 15125 15554
= 15555 15149
= 15554 1
+ 17 15534
+ 15103 15558
+ 112 15540
+ 15127 15560
= 15561 15156
= 15560 1
+ 15106 15167
+ 112 15539
+ 15130 15565
= 15566 15163
refl 15564
law 15568
subst 15567 15167 15108 15168 15569
+ 112 15163
+ 15130 113
= 15571 15572
spec 5292 15106 5293
spec 15573 15166 15574
subst 15563 15564 15109 15570 15575
refl 15559
law 15577
subst 15562 15558 15109 15576 15578
+ 112 15156
+ 15127 113
= 15580 15581
spec 5292 15103 5293
spec 15582 15534 15583
subst 15557 15559 15110 15579 15584
refl 15553
law 15586
subst 15556 15552 15110 15585 15587
+ 112 15149
+ 15125 113
= 15589 15590
spec 5292 15102 5293
spec 15591 15535 15592
subst 15551 15553 15111 15588 15593
refl 15547
law 15595
subst 15550 15546 15111 15594 15596
+ 112 15142
+ 9461 113
= 15598 15599
spec 5292 64 5293
spec 15600 15536 15601
subst 15545 15547 15112 15597 15602
= 15099 113
= 15098 1
+ 1 9495
+ 51 15606
* 15607 15166
* 5 127
+ 5 15609
+ 51 15610
* 15611 15539
= 15612 1
+ 15102 15283
+ 64 15614
+ 15166 15615
+ 15125 15285
+ 9461 15617
+ 15539 15618
= 15619 1
+ 15106 9463
+ 15103 15621
+ 15102 15622
+ 64 15623
+ 5 15624
+ 15130 15126
+ 15127 15626
+ 15125 15627
+ 9461 15628
+ 17 15629
= 15630 1
+ 5 15623
+ 64 15632
+ 17 15628
+ 9461 15634
= 15635 15142
= 15634 1
+ 5 15622
+ 15102 15638
+ 17 15627
+ 15125 15640
= 15641 15149
= 15640 1
+ 5 15621
+ 15103 15644
+ 17 15626
+ 15127 15646
= 15647 15156
+ 17 15163
+ 15130 25
= 15649 15650
spec 5366 15106 5367
spec 15651 9463 15652
refl 15645
law 15654
subst 15648 15644 15534 15653 15655
+ 17 15156
+ 15127 25
= 15657 15658
spec 5366 15103 5367
spec 15659 15621 15660
subst 15643 15645 15535 15656 15661
refl 15639
law 15663
subst 15642 15638 15535 15662 15664
+ 17 15149
+ 15125 25
= 15666 15667
spec 5366 15102 5367
spec 15668 15622 15669
subst 15637 15639 15536 15665 15670
refl 15633
law 15672
subst 15636 15632 15536 15671 15673
+ 17 15142
+ 9461 25
= 15675 15676
spec 5366 64 5367
spec 15677 15623 15678
subst 15631 15633 15537 15674 15679
+ 9463 15615
+ 5 15681
+ 15126 15618
+ 17 15683
= 15684 25
= 15683 1
+ 9463 15614
+ 64 15687
+ 15126 15617
+ 9461 15689
= 15690 15142
= 15689 1
+ 9463 15283
+ 15102 15693
+ 15126 15285
+ 15125 15695
= 15696 15149
= 15695 1
+ 9463 15106
+ 15103 15699
+ 15126 15130
+ 15127 15701
= 15702 15156
spec 15176 15106 15177
refl 15700
law 15705
subst 15703 15699 15621 15704 15706
+ 15126 15156
+ 15127 15174
= 15708 15709
+ 14323 8
+ 14323 1
+ 5 15712
= 15711 15713
all 15714
spec 34 9463 2982
spec 15715 15103 15716
spec 15710 15106 15717
subst 15698 15700 15622 15707 15718
refl 15694
law 15720
subst 15697 15693 15622 15719 15721
+ 15126 15149
+ 15125 15174
= 15723 15724
spec 15715 15102 15716
spec 15725 15283 15726
subst 15692 15694 15623 15722 15727
refl 15688
law 15729
subst 15691 15687 15623 15728 15730
+ 15126 15142
+ 9461 15174
= 15732 15733
spec 15715 64 15716
spec 15734 15614 15735
subst 15686 15688 15624 15731 15736
refl 15682
law 15738
subst 15685 15681 15624 15737 15739
+ 15539 1
+ 17 15174
= 15741 15742
spec 5391 9463 5392
spec 15743 15615 15744
subst 15620 15682 15625 15740 15745
subst 15620 15625 15537 15680 15746
* 51 15166
* 15606 15166
+ 15748 15749
* 51 15539
* 15610 15539
+ 15751 15752
= 15753 1
+ 15166 15749
+ 15539 15752
= 15756 15741
= 15752 1
+ 15102 15106
+ 15490 15759
+ 15125 15130
+ 15492 15761
= 15762 1
+ 15103 15759
+ 64 15764
+ 15127 15761
+ 9461 15766
= 15767 15142
+ 15127 15149
+ 15125 15156
= 15769 15770
+ 15213 1
+ 5 15772
= 15216 15773
all 15774
spec 34 15103 2982
spec 15775 15102 15776
spec 15771 15106 15777
refl 15765
law 15779
subst 15768 15764 15614 15778 15780
spec 15495 15759 15496
subst 15763 15765 15615 15781 15782
* 9495 15166
+ 15500 15784
* 5 15539
* 15609 15539
+ 15786 15787
= 15788 1
+ 15490 15784
+ 15492 15787
= 15791 15493
= 15787 1
* 9495 5
* 9495 9463
+ 15794 15795
* 15609 17
* 15609 15126
+ 15797 15798
= 15799 1
+ 15102 15795
+ 15125 15798
= 15802 15149
= 15798 1
* 112 9463
* 1 15805
* 127 15126
* 5 15807
= 15808 59
= 15807 1
* 1144 112
* 10323 127
= 15812 14967
refl 15811
law 15814
subst 15813 1144 9463 15511 15815
= 1 15812
* 10323 1
* 127 1065
= 15818 15819
all 14988
spec 86 112 2982
spec 15821 17 15822
spec 15820 112 15823
subst 15817 15811 15805 15824 15815
subst 15810 15811 15339 15816 15825
subst 15810 15339 15105 15353 15826
refl 15806
law 15828
subst 15809 15805 15105 15827 15829
* 15609 1
* 5 14975
= 15831 15832
spec 85 112 14972
spec 15833 9463 15834
subst 15804 15806 15106 15830 15835
refl 15801
law 15837
subst 15803 15795 15106 15836 15838
+ 1 15798
= 15799 15840
= 15797 1
* 1 148
* 5 146
= 15844 59
spec 15509 5 15510
refl 15843
law 15847
subst 15845 148 15101 15846 15848
spec 15833 5 15834
subst 15842 15843 15102 15849 15850
refl 15796
law 15852
subst 15841 15794 15102 15851 15853
subst 15800 15801 15759 15839 15854
* 15609 25
+ 15797 15831
= 15856 15857
* 9456 8
* 9456 5
* 9456 1
+ 15860 15861
= 15859 15862
all 15863
spec 74 9495 2982
spec 15864 5 15865
spec 15858 9463 15866
subst 15793 15796 15759 15855 15867
refl 15790
law 15869
subst 15792 15784 15759 15868 15870
+ 1 15787
= 15788 15872
refl 15785
law 15874
subst 15873 15500 15490 15505 15875
subst 15789 15790 15760 15871 15876
* 15610 1
+ 59 15831
= 15878 15879
spec 79 9495 14564
spec 15880 15166 15881
subst 15758 15785 15760 15877 15882
subst 15758 15760 15615 15783 15883
refl 15755
law 15885
subst 15757 15749 15615 15884 15886
+ 1 15752
= 15753 15888
= 15751 1
* 51 9463
+ 357 15891
* 51 15126
+ 8094 15893
= 15894 1
+ 5 15891
+ 17 15893
= 15897 25
spec 56 9463 2982
refl 15896
law 15900
subst 15898 15891 9463 15899 15901
+ 1 15893
= 15894 15903
spec 56 5 2982
refl 15892
law 15906
subst 15904 357 5 15905 15907
subst 15895 15896 15166 15902 15908
* 51 25
+ 8094 55
= 15910 15911
* 51 8
+ 357 55
= 15913 15914
all 15915
spec 74 51 2982
spec 15916 5 15917
spec 15912 9463 15918
subst 15890 15892 15166 15909 15919
refl 15750
law 15921
subst 15889 15748 15166 15920 15922
subst 15754 15755 15616 15887 15923
* 15611 1
+ 55 15878
= 15925 15926
spec 14656 15606 14657
spec 15927 15166 15928
subst 15613 15750 15616 15924 15929
subst 15613 15616 15537 15747 15930
* 15607 1234
* 15611 15097
= 15933 15925
refl 15932
law 15935
subst 15934 1234 15166 15515 15936
* 1 15097
= 15098 15938
= 1365 1
+ 15606 51
+ 15610 51
= 15942 1
+ 51 9495
+ 1 15944
+ 5 356
+ 51 8
= 15946 15947
spec 34 1 2982
spec 33 51 15949
spec 15948 9495 15950
+ 9495 51
+ 1 15952
+ 15609 51
+ 5 15954
= 15955 8
+ 15609 1
+ 1 15609
= 15957 15958
spec 15 9495 2982
spec 15959 51 15960
refl 15953
law 15962
subst 15956 15952 15944 15961 15963
+ 15610 1
+ 5 15957
= 15965 15966
spec 22 9495 14435
spec 15967 51 15968
subst 15943 15953 15945 15964 15969
subst 15943 15945 15607 15951 15970
s 15606
= 1 15942
+ 15606 0
s 15974
+ 15610 0
s 15976
= 15977 193
add0 15606
law 15979
refl 15975
law 15981
subst 15978 15974 15606 15980 15982
addS 15606 0
law 15984
subst 15943 15975 15972 15983 15985
refl 15941
law 15987
subst 15973 15941 15972 15986 15988
= 1365 193
= 246 1
* 15258 1
* 14633 5
= 15993 1
+ 55 1065
+ 357 15314
= 15996 1
+ 1 1065
+ 5 15314
= 15999 8
spec 15509 1 15510
refl 15998
law 16002
subst 16000 1065 9495 16001 16003
+ 1 15314
= 15996 16005
refl 15995
law 16007
subst 16006 55 1 9086 16008
subst 15997 15998 15606 16004 16009
* 14633 1
+ 55 14975
= 16011 16012
spec 14656 112 14657
spec 16013 1 16014
subst 15994 15995 15606 16010 16015
= 246 64
refl 266
law 16018
subst 16017 261 15258 15483 16019
subst 15991 15992 15606 16016 16020
refl 1233
law 16022
subst 15990 266 15606 16021 16023
subst 15940 15972 15941 15989 16024
subst 15940 15941 15607 15971 16025
refl 1235
law 16027
subst 15939 1233 15607 16026 16028
subst 15605 15932 15608 15937 16029
subst 15605 15608 15537 15931 16030
refl 1236
law 16032
subst 15604 1235 15537 16031 16033
subst 15100 15538 15112 15603 16034
subst 15100 15112 1240 15533 16035
gen 16036
gen 16037
gen 16038
gen 16039
mp 1245 15096 16040
intro 16041
imp 1214 13848
all 16043
imp 16044 89
all 16045
imp 16046 89
imp 204 16047
all 16048
spec 16048 1 2982
spec 92 1 2982
mp 92 16050 16051
intro 16052
imp 278 13848
all 16054
imp 16055 89
all 16056
imp 16057 89
imp 234 16058
imp 16048 16059
all 16060
imp 918 1223
all 16062
imp 16063 89
all 16064
imp 16065 89
imp 97 16066
ind 16048
* 6 112
s 16069
* 16070 1
* 294 0
s 16072
= 16071 16073
imp 16074 89
all 16075
imp 16076 89
imp 918 16077
all 16078
spec 16064 0 2982
spec 181 1 2982
imp 97 186
imp 1028 16082
spec 7864 0 7865
spec 16083 1 16084
mp 918 16085 2982
spec 97 1 2982
mp 97 16086 16087
mp 180 16081 16088
intro 16089
dne 16090
intro 16091
gen 16092
mp 16079 16080 16093
intro 16094
intro 16095
mp 16067 16068 16096
spec 13785 5 13786
mp 102 16098 13788
mp 234 16099 2982
mp 204 2982 16100
= 7 238
imp 16102 89
all 16103
imp 16104 89
* 13269 17
s 16106
= 13858 16107
imp 16108 89
all 16109
imp 16110 89
imp 16105 16111
all 16112
imp 16113 89
all 16114
imp 16115 89
* 1175 5
= 16117 14067
imp 16118 89
all 16119
imp 16120 89
imp 16121 89
all 16122
= 113 112
imp 16124 89
all 16125
imp 16126 89
* 1289 5
= 16128 14079
imp 16129 89
all 16130
imp 16131 89
imp 16132 89
all 16133
imp 16134 89
imp 13839 16135
imp 14014 16136
imp 13267 16137
imp 13260 16138
imp 12823 13317
imp 1056 16140
all 16141
* 1384 5
s 14105
= 16143 16144
imp 16145 89
all 16146
imp 16147 89
imp 16148 89
all 16149
imp 16150 89
imp 234 16151
imp 13398 16152
imp 16142 16153
imp 13313 16154
all 16155
= 356 405
imp 16157 89
all 16158
imp 16159 89
= 59 517
imp 16161 89
all 16162
imp 16163 89
imp 1159 16164
imp 1056 16165
all 16166
* 1416 5
* 12539 1
s 16169
= 16168 16170
imp 16171 89
all 16172
imp 16173 89
imp 16174 89
all 16175
imp 16176 89
imp 234 16177
imp 1170 16178
imp 16167 16179
imp 16160 16180
all 16181
all 16182
spec 1191 112 2982
spec 16183 17 16184
spec 16156 17 16185
spec 16139 5 16186
mp 1155 16187 2982
mp 1166 16188 2982
spec 92 17 2982
mp 16127 16189 16190
mp 1437 16191 2982
* 14210 17
s 16193
= 14242 16194
imp 16195 89
all 16196
imp 16197 89
imp 392 16198
all 16199
imp 16200 89
all 16201
imp 16202 89
= 7 526
imp 16204 89
all 16205
imp 16206 89
* 13538 1
* 13569 17
s 16209
= 16208 16210
imp 16211 89
all 16212
imp 16213 89
imp 16207 16214
all 16215
imp 16216 89
all 16217
imp 16218 89
* 127 16194
+ 16220 17
* 14210 16221
s 16222
= 14242 16223
imp 16224 89
all 16225
imp 16226 89
imp 392 16227
all 16228
* 17 14067
+ 16230 1
spec 16217 16231 2982
* 1416 1
= 16233 5
imp 16234 89
all 16235
imp 16236 89
s 14315
* 13912 16238
* 112 16238
+ 16240 5
* 13269 16241
s 16242
= 1 16223
* 14210 1
s 16245
* 127 16246
+ 16247 1
* 14210 16248
s 16249
* 14212 16246
= 16250 16251
* 13569 1
s 16253
* 5 16254
+ 16255 1
* 13569 16256
s 16257
* 13569 5
s 16259
* 16260 16254
= 16258 16261
all 16262
spec 1202 13269 2982
spec 16263 112 16264
spec 16252 5 16265
refl 16243
law 16267
subst 16244 16243 16239 16266 16268
= 1 127
imp 16270 89
* 14212 16194
= 14242 16272
imp 16273 89
all 16274
imp 16275 89
* 13569 240
s 16277
= 16233 16278
imp 16279 89
all 16280
imp 16281 89
* 16278 5
= 16233 16283
imp 16284 89
all 16285
imp 16286 89
imp 16282 16287
= 14162 17
imp 16289 89
all 16290
imp 16291 89
= 14162 69
imp 16293 89
all 16294
imp 16295 89
imp 16292 16296
all 16297
* 193 525
s 16299
spec 1076 16300 2982
spec 16298 13912 16301
spec 16288 16238 16302
= 7 240
imp 16304 89
all 16305
imp 16306 89
= 16208 16278
imp 16308 89
all 16309
imp 16310 89
imp 14239 16311
spec 16312 1 2982
spec 210 1 2982
spec 209 127 16314
spec 1079 1 2982
spec 1078 127 16316
mp 392 16317 2982
mp 9352 16315 16318
mp 16271 16319 2982
mp 16307 16313 16320
mp 14246 16303 16321
mp 16276 2982 16322
intro 16323
* 13569 112
s 16325
* 16278 16326
= 16208 16327
imp 16328 89
all 16329
imp 16330 89
subst 2990 1 127 2982 3010
* 526 517
s 16333
* 16334 1
= 16335 5
imp 16336 89
all 16337
imp 16338 89
* 16238 13912
= 1 16272
* 14212 1
* 1 14212
= 16342 16343
spec 66 13912 2982
spec 16344 16238 16345
refl 16239
law 16347
subst 16341 16239 16340 16346 16348
* 12509 1
= 16350 16194
imp 16351 89
all 16352
imp 16353 89
= 16335 16326
imp 16355 89
all 16356
imp 16357 89
* 16326 5
= 16335 16359
imp 16360 89
all 16361
imp 16362 89
imp 16358 16363
* 1615 393
s 16365
* 16366 1
= 16367 17
imp 16368 89
all 16369
imp 16370 89
= 16367 69
imp 16372 89
all 16373
imp 16374 89
imp 16371 16375
all 16376
spec 1076 12480 2982
spec 16377 16238 16378
spec 16364 13912 16379
* 12480 17
= 16381 16238
spec 16352 17 2982
mp 16382 16383 2982
intro 16384
mp 16354 16380 16385
subst 16339 16340 16239 16349 16386
subst 16331 127 1 16332 16387
mp 16276 2982 16388
intro 16389
mp 16271 16324 16390
intro 16391
dne 16392
subst 16237 16239 16243 16269 16393
intro 16394
gen 16395
mp 16229 16232 16396
intro 16397
mp 16219 2982 16398
intro 16399
gen 16400
mp 16120 2982 16401
intro 16402
dne 16403
mp 16203 2982 16404
intro 16405
gen 16406
mp 16123 16192 16407
intro 16408
dne 16409
mp 16116 2982 16410
intro 16411
gen 16412
mp 16046 16101 16413
intro 16414
dne 16415
intro 16416
intro 16417
gen 16418
mp 16061 16097 16419
mp 16049 16053 16420
intro 16421
intro 16422
gen 16423
gen 16424
mp 1232 16042 16425
intro 16426
s 148
* 17 16428
+ 16429 5
* 112 16430
s 16431
= 16432 1
* 17 17
* 5 16434
* 1 16435
* 1 17
+ 16437 9461
+ 16436 16438
+ 51 16439
s 1144
* 16441 16428
= 1 16442
= 16442 1
+ 51 9461
+ 51 16437
* 16445 16446
+ 51 9463
+ 51 15101
* 16448 16449
= 16450 1
+ 16436 9461
+ 16446 16452
* 5 15105
+ 16454 9463
+ 16449 16455
= 16456 1
+ 16437 16452
+ 51 16458
+ 15101 16455
+ 51 16460
= 16461 356
+ 16454 1
+ 15101 16463
+ 15101 1
+ 16454 16465
= 16464 16466
+ 15124 8
+ 15124 1
+ 5 16469
= 16468 16470
all 16471
spec 34 16437 2982
spec 16472 16436 16473
spec 16467 9461 16474
refl 16459
law 16476
subst 16462 16458 16439 16475 16477
+ 16449 1
+ 51 16465
= 16479 16480
+ 14652 1
= 16482 15947
all 16483
spec 23 51 2982
spec 16484 16437 16485
spec 16481 16452 16486
subst 16457 16459 16440 16478 16487
* 51 16446
* 9461 16446
+ 16489 16490
* 51 16449
* 9463 16449
+ 16492 16493
= 16494 1
+ 16446 16490
+ 16449 16493
= 16497 16479
= 16493 1
+ 9461 16436
+ 9463 1
+ 1 9463
= 16501 16502
spec 15 9461 2982
spec 16503 16436 16504
* 9461 16437
+ 15411 16506
* 9463 51
* 9463 15101
+ 16508 16509
= 16510 1
+ 9461 16506
+ 9463 16509
= 16513 16501
= 16509 1
* 1 16434
* 5 16516
* 5 15104
* 17 16518
= 16519 1
* 64 16434
spec 15420 16434 15421
* 59 16434
* 69 15104
* 1 15104
= 16524 16525
= 70 16437
spec 66 5 2982
spec 16527 1 16528
refl 16523
law 16530
subst 16526 59 64 16529 16531
= 1 16524
spec 9487 1 9488
spec 84 16434 16534
subst 16533 16523 16517 16535 16531
subst 16520 16523 16521 16532 16536
subst 16520 16521 16436 16522 16537
* 17 16437
* 5 16539
* 112 15101
* 17 16541
= 16542 70
= 16541 1
* 16437 17
* 15101 1
* 5 1065
= 16546 16547
spec 85 17 14972
spec 16548 17 16549
* 70 17
* 148 112
= 16552 9495
spec 9518 1 9519
refl 16551
law 16555
subst 16553 70 16437 16554 16556
= 1 16552
spec 15350 1 15351
spec 9486 17 16559
subst 16558 16551 16539 16560 16556
subst 16544 16551 16545 16557 16561
subst 16544 16545 16516 16550 16562
refl 16540
law 16564
subst 16543 16539 16516 16563 16565
spec 9529 16437 9530
subst 16515 16540 16517 16566 16567
subst 16515 16517 16436 16538 16568
refl 16512
law 16570
subst 16514 16506 16436 16569 16571
+ 1 16509
= 16510 16573
spec 53 9461 2982
refl 16507
law 16576
subst 16574 15411 9461 16575 16577
subst 16511 16512 16500 16572 16578
* 9463 356
+ 16508 9527
= 16580 16581
* 15126 8
* 15126 5
+ 16584 15344
= 16583 16585
all 16586
spec 74 9461 2982
spec 16587 51 16588
spec 16582 16437 16589
subst 16499 16507 16500 16579 16590
subst 16499 16500 16452 16505 16591
refl 16496
law 16593
subst 16498 16490 16452 16592 16594
+ 1 16493
= 16494 16596
= 16492 1
* 51 51
* 51 16437
+ 16599 16600
* 51 15101
+ 16599 16602
= 16603 1
+ 51 16600
+ 51 16602
= 16606 356
spec 56 16437 2982
refl 16605
law 16609
subst 16607 16600 16437 16608 16610
+ 1 16602
= 16603 16612
spec 56 51 2982
refl 16601
law 16615
subst 16613 16599 51 16614 16616
subst 16604 16605 16446 16611 16617
* 51 356
+ 16599 55
= 16619 16620
spec 15916 51 15917
spec 16621 16437 16622
subst 16598 16601 16446 16618 16623
refl 16491
law 16625
subst 16597 16489 16446 16624 16626
subst 16495 16496 16453 16595 16627
* 16448 1
+ 55 9527
= 16629 16630
spec 14656 9461 14657
spec 16631 16446 16632
subst 16451 16491 16453 16628 16633
subst 16451 16453 16440 16488 16634
* 16445 1193
* 16448 16428
= 16637 16629
= 16428 1
+ 16437 51
+ 1 15101
= 16465 16641
spec 15 16437 2982
spec 16642 51 16643
s 16437
+ 15101 51
= 1 16646
= 16646 1
+ 16437 0
s 16649
+ 15101 0
s 16651
= 16652 193
add0 16437
law 16654
refl 16650
law 16656
subst 16653 16649 16437 16655 16657
addS 16437 0
law 16659
subst 16648 16650 16645 16658 16660
refl 16640
law 16662
subst 16647 16640 16645 16661 16663
= 16428 193
refl 1193
law 16666
subst 16665 70 16437 16554 16667
subst 16639 16645 16640 16664 16668
subst 16639 16640 16446 16644 16669
refl 16636
law 16671
subst 16638 1193 16446 16670 16672
* 1 16428
= 16442 16674
= 16441 1
+ 9461 51
spec 16503 51 16504
s 9461
+ 9463 51
= 1 16680
= 16680 1
+ 9461 0
s 16683
+ 9463 0
s 16685
= 16686 193
add0 9461
law 16688
refl 16684
law 16690
subst 16687 16683 9461 16689 16691
addS 9461 0
law 16693
subst 16682 16684 16679 16692 16694
refl 16677
law 16696
subst 16681 16677 16679 16695 16697
= 16441 193
refl 1198
law 16700
subst 16699 69 9461 9520 16701
subst 16676 16679 16677 16698 16702
subst 16676 16677 16445 16678 16703
refl 1199
law 16705
subst 16675 1198 16445 16704 16706
subst 16444 16636 16447 16673 16707
subst 16444 16447 16440 16635 16708
subst 16443 1199 16440 16709 16706
+ 16439 51
+ 15101 9463
+ 16454 16712
+ 16713 51
= 16714 1
+ 51 16438
+ 16436 16716
+ 16454 356
+ 51 16463
= 16718 16719
* 17 15129
+ 16721 8
+ 16721 1
+ 5 16723
= 16722 16724
all 16725
spec 34 16436 2982
spec 16726 51 16727
spec 16720 16438 16728
+ 16438 51
+ 16436 16730
+ 16712 51
+ 16454 16732
= 16733 16463
= 16732 1
+ 16437 16445
+ 15101 356
= 16737 16480
spec 16472 51 16473
spec 16738 9461 16739
+ 16437 16677
+ 15101 16680
= 16742 16465
refl 16741
law 16744
subst 16743 16677 16445 16678 16745
+ 16712 1
+ 15101 16501
= 16747 16748
+ 15124 5
+ 16750 1
= 16751 16468
all 16752
spec 23 16437 2982
spec 16753 9461 16754
spec 16749 51 16755
subst 16735 16741 16736 16746 16756
subst 16735 16736 16716 16740 16757
refl 16731
law 16759
subst 16734 16730 16716 16758 16760
+ 16713 1
+ 16454 16747
= 16762 16763
+ 16721 5
+ 16765 1
= 16766 16722
all 16767
spec 23 16436 2982
spec 16768 16438 16769
spec 16764 51 16770
subst 16715 16731 16717 16761 16771
subst 16715 16717 16440 16729 16772
s 16439
= 1 16714
+ 16439 0
s 16776
+ 16713 0
s 16778
= 16779 193
add0 16439
law 16781
refl 16777
law 16783
subst 16780 16776 16439 16782 16784
addS 16439 0
law 16786
subst 16715 16777 16774 16785 16787
refl 16711
law 16789
subst 16775 16711 16774 16788 16790
= 16432 193
= 16431 1
* 1 9461
+ 16794 5
+ 1 16795
* 17 16796
* 5 9463
+ 16798 17
+ 5 16799
* 112 16800
= 16801 1
* 17 16795
+ 70 16803
* 112 16799
+ 148 16805
= 16806 1
+ 16437 16803
+ 15101 16805
= 16809 16465
= 16805 1
* 17 16794
+ 16812 69
* 112 16798
+ 16814 1144
= 16815 1
+ 16436 69
+ 16454 1144
= 16818 16463
refl 16817
law 16820
subst 16819 69 9461 9520 16821
+ 1 1144
= 16815 16823
= 16814 1
* 17 9461
* 1 16826
* 5 15805
= 16828 59
= 15805 1
* 9461 17
spec 9529 17 9530
* 69 17
= 15811 9495
refl 16833
law 16835
subst 16834 69 9461 9520 16836
= 1 15811
* 1144 1
* 112 70
= 16839 16840
spec 15350 5 15351
spec 16841 17 16842
subst 16838 16833 16826 16843 16836
subst 16830 16833 16831 16837 16844
subst 16830 16831 16435 16832 16845
refl 16827
law 16847
subst 16829 16826 16435 16846 16848
* 16437 9461
spec 16548 9461 16549
* 70 9461
* 148 9463
= 16853 15103
refl 16852
law 16855
subst 16854 70 16437 16554 16856
= 1 16853
spec 9486 9461 16559
subst 16858 16852 16812 16859 16856
subst 16825 16852 16850 16857 16860
subst 16825 16850 16827 16851 16861
subst 16825 16827 16436 16849 16862
refl 16813
law 16864
subst 16824 16812 16436 16863 16865
subst 16816 16817 16452 16822 16866
+ 16798 1
* 112 16868
+ 16814 1065
= 16869 16870
spec 15317 16794 15318
spec 16871 5 16872
subst 16811 16813 16452 16867 16873
refl 16808
law 16875
subst 16810 16803 16452 16874 16876
+ 1 16805
= 16806 16878
refl 16804
law 16880
subst 16879 70 16437 16554 16881
subst 16807 16808 16458 16877 16882
spec 15317 1 15318
spec 14501 16795 16884
subst 16802 16804 16458 16883 16885
subst 16802 16458 16439 16475 16886
= 16431 1065
= 16430 1
+ 16795 1
+ 16799 5
= 16891 1
+ 16794 13
+ 16798 8
+ 5 16868
= 16894 16895
* 17 15126
+ 16897 8
+ 16897 1
+ 5 16899
= 16898 16900
all 16901
spec 34 16794 2982
spec 16902 1 16903
spec 16896 5 16904
+ 16794 8
+ 16798 18
= 16907 16868
refl 16906
law 16909
subst 16908 8 13 5349 16910
+ 16799 1
+ 16798 25
= 16912 16913
+ 16897 5
+ 16915 1
= 16916 16898
all 16917
spec 23 16794 2982
spec 16918 5 16919
spec 16914 1 16920
subst 16892 16906 16893 16911 16921
subst 16892 16893 16796 16905 16922
= 16430 13
= 16429 1
* 5 16446
* 17 16449
= 16927 1
+ 5 16794
spec 5347 16794 5348
* 5 16437
+ 14485 16931
* 17 15101
+ 14488 16933
= 16934 1
+ 5 16931
+ 17 16933
= 16937 25
= 16933 1
* 64 17
spec 15420 17 15421
* 59 17
* 69 112
= 16943 9495
refl 16942
law 16945
subst 16944 59 64 16529 16946
= 1 16943
spec 84 17 16534
subst 16948 16942 16931 16949 16946
subst 16939 16942 16940 16947 16950
subst 16939 16940 16794 16941 16951
refl 16936
law 16953
subst 16938 16931 16794 16952 16954
+ 1 16933
= 16934 16956
refl 16932
law 16958
subst 16957 14485 5 14511 16959
subst 16935 16936 16929 16955 16960
spec 14518 16437 14519
subst 16928 16932 16929 16961 16962
subst 16928 16929 16795 16930 16963
= 16429 70
refl 1194
law 16966
subst 16965 1193 16446 16670 16967
subst 16925 16926 16795 16964 16968
refl 1195
law 16970
subst 16924 1194 16795 16969 16971
subst 16889 16890 16796 16923 16972
refl 1196
law 16974
subst 16888 1195 16796 16973 16975
subst 16793 16797 16439 16887 16976
refl 1197
law 16978
subst 16792 1196 16439 16977 16979
subst 16433 16774 16711 16791 16980
subst 16433 16711 16440 16773 16981
subst 16433 16440 1199 16710 16982
gen 16983
gen 16984
gen 16985
mp 1203 16427 16986
intro 16987
* 7748 5
* 12480 1
s 16990
= 16989 16991
imp 16992 89
all 16993
imp 16994 89
imp 16995 89
all 16996
imp 16997 89
= 58 240
imp 16999 89
all 17000
spec 13266 193 2982
spec 1047 1 2982
mp 1047 17002 17003
imp 1335 186
imp 13121 17005
spec 7864 17 7865
spec 17006 112 17007
+ 193 5
= 17009 17
spec 1212 5 2982
+ 6 17
= 17012 1
+ 51 13
+ 168 5
= 1 17015
= 17015 1
+ 51 17
+ 17018 5
= 17019 1
+ 51 18
= 17021 356
refl 15947
law 17023
subst 17022 8 13 5349 17024
+ 17018 1
+ 51 25
= 17026 17027
spec 16484 5 16485
spec 17028 1 17029
subst 17020 15947 17014 17025 17030
= 17015 13
= 168 1
+ 5 51
spec 5347 51 5348
+ 17 51
= 1 17036
= 17036 1
+ 5 0
s 17039
+ 17 0
s 17041
= 17042 193
add0 5
law 17044
refl 17040
law 17046
subst 17043 17039 5 17045 17047
addS 5 0
law 17049
subst 17038 17040 6 17048 17050
refl 17034
law 17052
subst 17037 17034 6 17051 17053
subst 17033 17034 14652 17035 17054
refl 7
law 17056
subst 17032 6 14652 17055 17057
subst 17017 16482 17014 17031 17058
subst 17016 7 17014 17059 17057
+ 356 5
spec 16484 1 16485
spec 16483 5 17062
= 17012 42
= 6 1
+ 1 51
spec 15 1 2982
spec 14 51 17067
= 1 17034
= 17034 1
+ 1 0
s 17071
= 17040 193
add0 1
law 17074
refl 17072
law 17076
subst 17073 17071 1 17075 17077
addS 1 0
law 17079
subst 17070 17072 193 17078 17080
refl 17066
law 17082
subst 17069 17066 193 17081 17083
subst 17065 17066 356 17068 17084
refl 17009
law 17086
subst 17064 193 356 17085 17087
subst 17013 17061 17014 17063 17088
subst 17013 17014 7 17060 17089
subst 17013 7 17 2982 17090
mp 17010 17011 17091
intro 17092
mp 1214 17008 17093
mp 1843 17094 2982
mp 13839 17004 17095
* 13420 5
s 16350
= 17097 17098
imp 17099 89
all 17100
imp 17101 89
imp 17102 89
all 17103
imp 17104 89
* 7748 1
* 7747 7747
* 7747 17107
s 17108
= 17106 17109
imp 17110 89
all 17111
= 356 7747
imp 17113 89
all 17114
imp 17115 89
spec 1142 1171 2982
spec 11020 240 11021
mp 11010 17118 11023
mp 13313 17119 2982
mp 17116 17117 17120
* 241 517
s 17122
* 17123 5
s 16335
= 17124 17125
imp 17126 89
all 17127
imp 17128 89
imp 17129 89
all 17130
imp 17131 89
* 238 17
* 238 13419
* 17133 17134
+ 17135 5
* 13420 17136
= 17137 17098
imp 17138 89
all 17139
imp 17140 89
* 261 7747
* 10575 17142
+ 17143 1
spec 17130 17144 2982
* 7748 17144
* 12480 17143
s 17147
= 17146 17148
spec 17139 17143 2982
= 17137 1
* 7748 17143
+ 17152 17106
* 13420 17135
+ 17154 17097
= 17155 1
+ 17152 17109
* 13419 13419
* 13419 17158
s 17159
+ 17154 17160
= 17161 1
* 1288 17143
s 17163
+ 17152 17164
* 7804 17135
s 17166
+ 17154 17167
= 17168 1
+ 7748 1288
* 17170 17143
s 17171
+ 13420 7804
* 17173 17135
s 17174
* 1 17135
s 17176
= 17175 17177
= 1 12509
= 12509 1
+ 261 168
* 17181 525
s 17182
+ 238 261
* 17184 405
s 17185
= 17186 1
+ 7747 1288
s 17188
= 1 17173
+ 13420 1
+ 13419 1
s 17192
= 17191 17193
spec 11 7747 2982
spec 17194 1288 17195
refl 17170
law 17197
subst 17190 17170 17189 17196 17198
= 17186 193
* 17184 1
+ 249 266
= 17201 17202
+ 241 5
* 17204 1
+ 10902 59
= 17205 17206
all 17207
spec 80 261 2982
spec 17208 168 17209
spec 17203 525 17210
refl 17183
law 17212
subst 17200 17182 17188 17211 17213
subst 17187 17189 17170 17199 17214
s 10115
= 12509 17216
+ 261 17
s 17218
= 1 17184
addS 261 17
law 17221
refl 17181
law 17223
subst 17220 17181 17219 17222 17224
= 241 193
+ 238 112
= 1 17227
refl 17218
law 17229
subst 17228 17218 127 2982 17230
refl 238
law 17232
subst 17226 127 17218 17231 17233
subst 14663 17219 17181 17225 17234
refl 12480
law 17236
subst 17217 238 17181 17235 17237
subst 17180 17183 17170 17215 17238
subst 17179 12480 17170 17239 17237
refl 17172
law 17241
subst 17178 17170 12480 17240 17242
+ 17152 17163
s 17244
+ 17154 17166
s 17246
= 17247 193
= 1 17174
* 17173 1
* 13420 1
* 7804 1
+ 17251 17252
= 17250 17253
+ 17123 5
* 17255 1
* 17123 1
+ 17257 59
= 17256 17258
all 17259
spec 80 7748 2982
spec 17260 1288 17261
spec 17254 17143 17262
refl 17171
law 17264
subst 17249 17171 17244 17263 17265
refl 17245
law 17267
subst 17248 17244 17171 17266 17268
addS 17152 17163
law 17270
subst 17169 17245 17172 17269 17271
subst 17169 17172 17148 17243 17272
+ 17154 193
= 17161 17274
= 1 17166
= 17166 1
* 168 10575
* 525 17142
* 17278 17279
* 405 17134
* 1 17281
= 17282 17159
* 261 17133
= 1 17284
= 17284 1
* 261 428
* 238 11684
= 17288 249
refl 17287
law 17290
subst 17289 428 525 2982 17291
+ 16798 15101
+ 9461 17293
+ 5 17294
= 1 17288
= 17288 1
+ 5 9461
* 15258 17298
* 14633 15107
= 17300 1
+ 17298 17293
+ 15107 1
+ 17 16501
= 17303 17304
spec 5391 9461 5392
spec 17305 17293 17306
* 51 17298
* 112 17298
+ 17308 17309
* 51 15107
* 127 15107
+ 17311 17312
= 17313 1
+ 17298 17309
+ 15107 17312
= 17316 17303
= 17312 1
+ 15101 16798
+ 1 15124
= 16469 17320
spec 15 15101 2982
spec 17321 16798 17322
* 112 9461
+ 148 17324
* 127 9463
+ 146 17326
= 17327 1
+ 15101 17324
+ 15124 17326
= 17330 16469
= 17326 1
* 5 1144
* 17 10323
= 17334 70
refl 17333
law 17336
subst 17335 1144 9463 15511 17337
* 15101 17
* 15124 1
* 17 14975
= 17340 17341
spec 9487 112 9488
spec 17342 17 17343
* 148 17
* 146 112
= 17346 9495
refl 17345
law 17348
subst 17347 148 15101 15846 17349
= 1 17346
* 146 1
* 127 70
= 17352 17353
spec 15821 5 15822
spec 17354 17 17355
subst 17351 17345 17324 17356 17349
subst 17332 17345 17339 17350 17357
subst 17332 17339 17333 17344 17358
subst 17332 17333 16798 17338 17359
refl 17329
law 17361
subst 17331 17324 16798 17360 17362
+ 1 17326
= 17327 17364
refl 17325
law 17366
subst 17365 148 15101 15846 17367
subst 17328 17329 17319 17363 17368
* 127 25
+ 146 14975
= 17370 17371
* 240 8
+ 9491 14649
= 17373 17374
all 17375
spec 74 112 2982
spec 17376 5 17377
spec 17372 9461 17378
subst 17318 17325 17319 17369 17379
subst 17318 17319 17293 17323 17380
refl 17315
law 17382
subst 17317 17309 17293 17381 17383
+ 1 17312
= 17313 17385
= 17311 1
* 51 9461
+ 357 17388
+ 8094 15891
= 17390 1
+ 5 17388
+ 17 15891
= 17393 25
spec 56 9461 2982
refl 17392
law 17396
subst 17394 17388 9461 17395 17397
+ 1 15891
= 17390 17399
refl 17389
law 17401
subst 17400 357 5 15905 17402
subst 17391 17392 17298 17398 17403
spec 15912 9461 15918
subst 17387 17389 17298 17404 17405
refl 17310
law 17407
subst 17386 17308 17298 17406 17408
subst 17314 17315 17302 17384 17409
spec 16013 17298 16014
subst 17301 17310 17302 17410 17411
subst 17301 17302 17295 17307 17412
* 15258 428
* 14633 11684
= 17415 16011
= 11684 1
* 17018 5
* 15258 17
= 17419 1
+ 357 69
+ 8094 1144
= 17422 1
+ 5 69
+ 17 1144
= 17425 25
refl 17424
law 17427
subst 17426 69 9461 9520 17428
= 17422 16823
refl 17421
law 17431
subst 17430 357 5 15905 17432
subst 17423 17424 17298 17429 17433
= 15992 15995
spec 14656 17 14657
spec 17435 5 17436
subst 17420 17421 17298 17434 17437
= 11684 16437
= 261 1
spec 5401 51 5402
= 1 15465
= 15465 1
= 15470 193
add0 17
law 17445
refl 17042
law 17447
subst 17444 17041 17 17446 17448
addS 17 0
law 17450
subst 17443 17042 168 17449 17451
refl 17036
law 17453
subst 17442 17036 168 17452 17454
subst 17440 17036 17018 17441 17455
refl 428
law 17457
subst 17439 168 17018 17456 17458
subst 17417 17418 17298 17438 17459
refl 17414
law 17461
subst 17416 428 17298 17460 17462
* 1 11684
= 17288 17464
subst 17465 261 15258 15483 17291
subst 17297 17414 17299 17463 17466
subst 17297 17299 17295 17413 17467
subst 17296 17287 17295 17468 17291
+ 5 15101
* 17018 17470
+ 17 15124
* 15258 17472
= 17473 1
+ 9461 16798
+ 17470 17475
+ 9463 16897
+ 17472 17477
= 17478 1
+ 15101 17475
+ 5 17480
+ 15124 17477
+ 17 17482
= 17483 25
= 17482 1
+ 9461 17319
+ 15124 16897
+ 9463 17487
= 17488 16501
refl 17486
law 17490
subst 17489 17319 17293 17323 17491
+ 15124 16501
+ 9463 16469
= 17493 17494
+ 15229 8
+ 15229 1
+ 5 17497
= 17496 17498
all 17499
spec 34 15101 2982
spec 17500 9461 17501
spec 17495 16798 17502
subst 17485 17486 17294 17492 17503
refl 17481
law 17505
subst 17484 17480 17294 17504 17506
+ 17472 1
+ 17 16469
= 17508 17509
spec 5391 15101 5392
spec 17510 17475 17511
subst 17479 17481 17295 17507 17512
* 51 17470
* 17 17470
+ 17514 17515
* 51 17472
* 112 17472
+ 17517 17518
= 17519 1
+ 17470 17515
+ 17472 17518
= 17522 17508
= 17518 1
+ 69 16933
* 112 15124
+ 1144 17526
= 17527 1
+ 9461 16933
+ 9463 17526
= 17530 16501
= 17526 1
* 9461 112
spec 9529 112 9530
* 1144 127
= 17535 14967
refl 16943
law 17537
subst 17536 69 9461 9520 17538
= 1 17535
spec 16841 112 16842
subst 17540 16943 16933 17541 17538
subst 17532 16943 17533 17539 17542
subst 17532 17533 16798 17534 17543
refl 17529
law 17545
subst 17531 16933 16798 17544 17546
+ 1 17526
= 17527 17548
refl 17525
law 17550
subst 17549 69 9461 9520 17551
subst 17528 17529 17475 17547 17552
* 112 25
+ 1144 1065
= 17554 17555
spec 15317 5 15318
spec 17556 15101 17557
subst 17524 17525 17475 17553 17558
refl 17521
law 17560
subst 17523 17515 17475 17559 17561
+ 1 17518
= 17519 17563
= 17517 1
+ 357 16602
* 51 15124
+ 8094 17567
= 17568 1
+ 5 16602
+ 17 17567
= 17571 25
spec 56 15101 2982
refl 17570
law 17574
subst 17572 16602 15101 17573 17575
+ 1 17567
= 17568 17577
refl 17566
law 17579
subst 17578 357 5 15905 17580
subst 17569 17570 17470 17576 17581
spec 15912 15101 15918
subst 17565 17566 17470 17582 17583
refl 17516
law 17585
subst 17564 17514 17470 17584 17586
subst 17520 17521 17476 17562 17587
spec 17435 17470 17436
subst 17474 17516 17476 17588 17589
subst 17474 17476 17295 17513 17590
* 17018 10575
* 15258 17133
= 17593 15992
= 17133 1
* 15258 5
* 14633 17
= 17597 1
+ 357 148
+ 8094 146
= 17600 1
+ 5 148
+ 17 146
= 17603 25
refl 17602
law 17605
subst 17604 148 15101 15846 17606
+ 1 146
= 17600 17608
refl 17599
law 17610
subst 17609 357 5 15905 17611
subst 17601 17602 17470 17607 17612
spec 16013 5 16014
subst 17598 17599 17470 17613 17614
= 17133 16437
refl 10575
law 17617
subst 17616 261 15258 15483 17618
subst 17595 17596 17470 17615 17619
refl 17592
law 17621
subst 17594 10575 17470 17620 17622
* 1 17133
= 17284 17624
refl 17278
law 17626
subst 17625 168 17018 17456 17627
subst 17286 17592 17471 17623 17628
subst 17286 17471 17295 17591 17629
subst 17286 17295 17287 17469 17630
subst 17286 17287 7747 17292 17631
subst 17285 17278 7747 17632 17627
* 13419 1
= 17634 17159
= 1 17281
= 17281 1
* 525 261
* 17638 7747
* 405 238
* 17640 13419
* 1 13419
= 17641 17642
spec 10129 261 10130
refl 17639
law 17645
subst 17643 17638 7747 17644 17646
= 1 17641
* 17640 1
* 405 249
= 17649 17650
spec 10160 261 10161
spec 17651 7747 17652
subst 17648 17639 17279 17653 17646
subst 17637 17639 17107 17647 17654
refl 17279
law 17656
subst 17636 17279 17107 17655 17657
refl 17108
law 17659
subst 17635 17107 17279 17658 17660
subst 17283 7747 17278 17633 17661
* 17133 1
* 7804 17663
* 17284 9444
= 17664 17665
* 12464 59
* 517 1
* 246 17668
= 17667 17669
all 17670
* 10914 59
* 1545 70
= 17672 17673
all 17674
all 17675
spec 1150 168 2982
spec 17676 525 17677
spec 17671 10575 17678
spec 17666 17142 17679
subst 17277 17280 17108 17662 17680
refl 17163
law 17682
subst 17276 17163 17108 17681 17683
refl 17157
law 17685
subst 17275 17108 17163 17684 17686
subst 17162 17165 17148 17273 17687
+ 17154 1
= 17155 17689
refl 17153
law 17691
subst 17690 17106 17109 2982 17692
subst 17156 17157 17148 17688 17693
+ 17135 1
* 13420 17695
+ 17154 17251
= 17696 17697
* 17123 8
+ 17124 17257
= 17699 17700
all 17701
spec 74 7748 2982
spec 17702 17143 17703
spec 17698 1 17704
subst 17151 17153 17148 17694 17705
mp 17149 17150 17706
intro 17707
mp 17141 17145 17708
intro 17709
mp 17132 2982 17710
intro 17711
gen 17712
mp 17112 17121 17713
intro 17714
dne 17715
mp 17105 2982 17716
intro 17717
gen 17718
mp 17001 17096 17719
intro 17720
dne 17721
mp 16998 2982 17722
intro 17723
gen 17724
mp 233 2982 17725
intro 17726
dne 17727
intro 17728
intro 17729
intro 17730
intro 17731
gen 17732
gen 17733
gen 17734
gen 17735
mp 1192 16988 17736
intro 17737
* 10323 69
= 17739 1
* 112 83
* 112 69
* 127 17742
= 17743 1
* 112 15419
* 146 148
= 1 17746
spec 17354 70 17355
refl 1146
law 17749
subst 17747 1146 17745 17748 17750
= 17743 14975
= 17742 1
* 17 148
= 1 17754
= 17754 1
= 17754 70
refl 15419
law 17758
subst 17757 70 16437 16554 17759
subst 17756 16931 16794 16952 17760
subst 17755 15419 16794 17761 17759
* 17 64
= 17324 1
* 1 69
= 17333 59
refl 17765
law 17767
subst 17766 69 9461 9520 17768
* 16437 5
spec 16548 5 16549
* 70 5
= 17345 16437
refl 17772
law 17774
subst 17773 70 16437 16554 17775
= 1 17345
spec 9486 5 16559
subst 17777 17772 17763 17778 17775
subst 17764 17772 17770 17776 17779
subst 17764 17770 17765 17771 17780
subst 17764 17765 16794 17769 17781
= 17742 1065
refl 83
law 17784
subst 17783 59 64 16529 17785
subst 17753 17763 16794 17782 17786
subst 17753 16794 15419 17762 17787
refl 17741
law 17789
subst 17752 83 15419 17788 17790
subst 17744 17745 1146 17751 17791
spec 15820 59 15823
subst 17740 17741 1146 17792 17793
gen 17794
gen 17795
gen 17796
gen 17797
mp 1151 17738 17798
intro 17799
spec 1133 1 2982
mp 1056 17801 2982
* 17 16434
s 17803
= 1572 17804
imp 17805 89
all 17806
imp 17807 89
s 59
* 6 17809
= 17810 1137
spec 17806 17809 2982
s 64
* 193 17813
* 1 1
* 1 17815
s 17816
= 17814 17817
subst 2966 5 193 2982 2987
* 6 5
s 17820
* 12152 17821
= 17822 1
+ 17815 17816
+ 17815 17824
+ 17815 17825
+ 1 17826
+ 1 17827
+ 1 17828
+ 51 17829
+ 51 17830
* 193 193
* 193 17832
s 17833
* 6 6
* 6 17835
s 17836
= 1 17837
= 17837 1
+ 17830 51
+ 1135 1136
+ 1135 17841
+ 1135 17842
+ 5 17843
+ 5 17844
+ 5 17845
+ 51 17846
+ 17847 51
= 17848 1
+ 17829 51
+ 51 17850
+ 17846 51
+ 51 17852
= 17853 356
= 17852 1
+ 51 17828
+ 1 17856
spec 15948 17828 15950
+ 17828 51
+ 1 17859
+ 17845 51
+ 5 17861
= 17862 8
= 17861 1
+ 51 17827
+ 1 17865
spec 15948 17827 15950
+ 17827 51
+ 1 17868
+ 17844 51
+ 5 17870
= 17871 8
= 17870 1
+ 51 17826
+ 1 17874
spec 15948 17826 15950
+ 17826 51
+ 1 17877
+ 17843 51
+ 5 17879
= 17880 8
= 17879 1
+ 51 17825
+ 17815 17883
+ 1135 356
+ 1135 1
+ 51 17886
= 17885 17887
+ 16434 8
+ 16434 1
+ 5 17890
= 17889 17891
all 17892
spec 34 17815 2982
spec 17893 51 17894
spec 17888 17825 17895
+ 17825 51
+ 17815 17897
+ 17842 51
+ 1135 17899
= 17900 17886
= 17899 1
+ 51 17824
+ 17815 17903
spec 17888 17824 17895
+ 17824 51
+ 17815 17906
+ 17841 51
+ 1135 17908
= 17909 17886
= 17908 1
+ 51 17816
+ 17815 17912
spec 17888 17816 17895
+ 17816 51
+ 17815 17915
+ 1136 51
+ 1135 17917
= 17918 17886
+ 1136 1
+ 1 1136
= 17920 17921
spec 15 17816 2982
spec 17922 51 17923
refl 17916
law 17925
subst 17919 17915 17912 17924 17926
+ 17841 1
+ 1135 17920
= 17928 17929
+ 16434 5
+ 17931 1
= 17932 17889
all 17933
spec 23 17815 2982
spec 17934 17816 17935
spec 17930 51 17936
subst 17911 17916 17913 17927 17937
subst 17911 17913 17903 17914 17938
refl 17907
law 17940
subst 17910 17906 17903 17939 17941
+ 17842 1
+ 1135 17928
= 17943 17944
spec 17934 17824 17935
spec 17945 51 17946
subst 17902 17907 17904 17942 17947
subst 17902 17904 17883 17905 17948
refl 17898
law 17950
subst 17901 17897 17883 17949 17951
+ 17843 1
+ 1135 17943
= 17953 17954
spec 17934 17825 17935
spec 17955 51 17956
subst 17882 17898 17884 17952 17957
subst 17882 17884 17874 17896 17958
refl 17878
law 17960
subst 17881 17877 17874 17959 17961
+ 17844 1
+ 5 17953
= 17963 17964
spec 22 17826 14435
spec 17965 51 17966
subst 17873 17878 17875 17962 17967
subst 17873 17875 17865 17876 17968
refl 17869
law 17970
subst 17872 17868 17865 17969 17971
+ 17845 1
+ 5 17963
= 17973 17974
spec 22 17827 14435
spec 17975 51 17976
subst 17864 17869 17866 17972 17977
subst 17864 17866 17856 17867 17978
refl 17860
law 17980
subst 17863 17859 17856 17979 17981
+ 17846 1
+ 5 17973
= 17983 17984
spec 22 17828 14435
spec 17985 51 17986
subst 17855 17860 17857 17982 17987
subst 17855 17857 17830 17858 17988
refl 17851
law 17990
subst 17854 17850 17830 17989 17991
+ 17847 1
+ 51 17983
= 17993 17994
spec 16484 17829 16485
spec 17995 51 17996
subst 17849 17851 17831 17992 17997
s 17830
= 1 17848
+ 17830 0
s 18001
+ 17847 0
s 18003
= 18004 193
add0 17830
law 18006
refl 18002
law 18008
subst 18005 18001 17830 18007 18009
addS 17830 0
law 18011
subst 17849 18002 17999 18010 18012
refl 17840
law 18014
subst 18000 17840 17999 18013 18015
= 17837 193
= 17836 1
+ 1 17815
+ 1 18019
+ 51 18020
* 356 18021
+ 5 1135
+ 5 18023
+ 51 18024
* 14652 18025
= 18026 1
+ 1 17825
+ 18021 18028
+ 5 17842
+ 18025 18030
= 18031 1
+ 18020 18028
+ 51 18033
+ 18024 18030
+ 51 18035
= 18036 356
= 18035 1
+ 18019 18028
+ 1 18039
+ 18023 18030
+ 5 18041
= 18042 8
= 18041 1
+ 17815 18028
+ 1 18045
+ 1135 18030
+ 5 18047
= 18048 8
+ 1135 8
+ 5 17886
= 18050 18051
spec 17893 1 17894
spec 18052 17825 18053
refl 18046
law 18055
subst 18049 18045 17827 18054 18056
+ 18023 1
= 18058 18051
spec 22 17815 14435
spec 18059 18028 18060
subst 18044 18046 17828 18057 18061
refl 18040
law 18063
subst 18043 18039 17828 18062 18064
+ 18024 1
+ 5 18058
= 18066 18067
spec 22 18019 14435
spec 18068 18028 18069
subst 18038 18040 17829 18065 18070
refl 18034
law 18072
subst 18037 18033 17829 18071 18073
+ 18025 1
+ 51 18066
= 18075 18076
spec 16484 18020 16485
spec 18077 18028 18078
subst 18032 18034 17830 18074 18079
* 51 18021
* 1 18021
+ 18081 18082
* 51 18025
* 5 18025
+ 18084 18085
= 18086 1
+ 18021 18082
+ 18025 18085
= 18089 18075
= 18085 1
* 1 18020
+ 52 18092
* 5 18024
+ 14485 18094
= 18095 1
+ 1 18092
+ 5 18094
= 18098 8
= 18094 1
* 1 18019
+ 17815 18101
* 5 18023
+ 1135 18103
= 18104 17886
* 5 8
+ 1135 59
= 18106 18107
spec 73 1 14539
spec 18108 17815 18109
refl 18102
law 18111
subst 18105 18101 17824 18110 18112
spec 18108 18019 18109
subst 18100 18102 17825 18113 18114
refl 18097
law 18116
subst 18099 18092 17825 18115 18117
+ 1 18094
= 18095 18119
refl 18093
law 18121
subst 18120 52 1 9084 18122
subst 18096 18097 18028 18118 18123
spec 14553 18020 14554
subst 18091 18093 18028 18124 18125
refl 18088
law 18127
subst 18090 18082 18028 18126 18128
+ 1 18085
= 18086 18130
= 18084 1
* 51 18020
+ 16599 18133
* 51 18024
+ 16599 18135
= 18136 1
+ 51 18133
+ 51 18135
= 18139 356
= 18135 1
* 51 18019
+ 55 18142
* 51 18023
+ 357 18144
= 18145 1
+ 1 18142
+ 5 18144
= 18148 8
= 18144 1
* 51 17815
+ 55 18151
* 51 1135
+ 357 18153
= 18154 1
+ 1 18151
+ 5 18153
= 18157 8
spec 56 17815 2982
refl 18156
law 18160
subst 18158 18151 17815 18159 18161
+ 1 18153
= 18154 18163
refl 18152
law 18165
subst 18164 55 1 9086 18166
subst 18155 18156 18019 18162 18167
spec 15916 1 15917
spec 15915 17815 18169
subst 18150 18152 18019 18168 18170
refl 18147
law 18172
subst 18149 18142 18019 18171 18173
+ 1 18144
= 18145 18175
refl 18143
law 18177
subst 18176 55 1 9086 18178
subst 18146 18147 18020 18174 18179
spec 15915 18019 18169
subst 18141 18143 18020 18180 18181
refl 18138
law 18183
subst 18140 18133 18020 18182 18184
+ 1 18135
= 18136 18186
refl 18134
law 18188
subst 18187 16599 51 16614 18189
subst 18137 18138 18021 18185 18190
spec 16621 18020 16622
subst 18132 18134 18021 18191 18192
refl 18083
law 18194
subst 18131 18081 18021 18193 18195
subst 18087 18088 18029 18129 18196
spec 14656 1 14657
spec 14655 18021 18198
subst 18027 18083 18029 18197 18199
subst 18027 18029 17830 18080 18200
* 356 17832
* 14652 17835
= 18203 14653
= 17835 1
* 356 356
* 14652 14652
= 18207 1
+ 356 18019
spec 16483 18019 17062
* 1 356
+ 16619 18211
* 51 14652
* 5 14652
+ 18213 18214
= 18215 1
+ 356 18211
+ 14652 18214
= 18218 16482
= 18214 1
+ 52 17815
+ 14485 1135
+ 1 1135
= 18222 18223
refl 18221
law 18225
subst 18224 52 1 9084 18226
spec 14553 1 14554
subst 18220 18221 18019 18227 18228
refl 18217
law 18230
subst 18219 18211 18019 18229 18231
+ 1 18214
= 18215 18233
= 18213 1
+ 16599 357
= 18236 1
+ 51 55
+ 51 357
= 18239 356
refl 18238
law 18241
subst 18240 55 1 9086 18242
+ 1 357
= 18236 18244
refl 16620
law 18246
subst 18245 16599 51 16614 18247
subst 18237 18238 356 18243 18248
spec 16621 1 16622
subst 18235 16620 356 18249 18250
refl 18212
law 18252
subst 18234 16619 356 18251 18253
subst 18216 18217 18209 18232 18254
spec 14655 356 18198
subst 18208 18212 18209 18255 18256
subst 18208 18209 18021 18210 18257
* 356 193
* 14652 6
= 18260 14653
refl 18259
law 18262
subst 18261 193 356 17085 18263
* 1 6
= 17835 18265
refl 17832
law 18267
subst 18266 193 356 17085 18268
subst 18205 18259 18206 18264 18269
subst 18205 18206 18021 18258 18270
refl 18202
law 18272
subst 18204 17832 18021 18271 18273
* 1 17835
= 17836 18275
refl 17833
law 18277
subst 18276 193 356 17085 18278
subst 18018 18202 18022 18274 18279
subst 18018 18022 17830 18201 18280
refl 17834
law 18282
subst 18017 17833 17830 18281 18283
subst 17839 17999 17840 18016 18284
subst 17839 17840 17831 17998 18285
subst 17838 17834 17831 18286 18283
+ 51 356
+ 51 18019
* 18288 18289
+ 51 14652
+ 51 18023
* 18291 18292
= 18293 1
+ 1 18028
+ 51 18295
+ 18289 18296
+ 5 18030
+ 51 18298
+ 18292 18299
= 18300 1
+ 18019 18296
+ 51 18302
+ 18023 18299
+ 51 18304
= 18305 356
= 18304 1
+ 17815 18296
+ 1 18308
+ 1135 18299
+ 5 18310
= 18311 8
= 18310 1
+ 17815 18295
+ 51 18314
+ 1135 18298
+ 51 18316
= 18317 356
= 18316 1
spec 18052 18028 18053
subst 18319 18046 17828 18057 18320
refl 18315
law 18322
subst 18318 18314 17828 18321 18323
spec 17888 18295 17895
subst 18313 18315 17856 18324 18325
refl 18309
law 18327
subst 18312 18308 17856 18326 18328
spec 18059 18296 18060
subst 18307 18309 17857 18329 18330
subst 18307 17857 17830 17858 18331
refl 18303
law 18333
subst 18306 18302 17830 18332 18334
+ 18292 1
+ 51 18058
= 18336 18337
spec 16484 18019 16485
spec 18338 18296 18339
subst 18301 18303 17831 18335 18340
* 51 18289
* 356 18289
+ 18342 18343
* 51 18292
* 14652 18292
+ 18345 18346
= 18347 1
+ 18289 18343
+ 18292 18346
= 18350 18336
= 18346 1
+ 1 17824
+ 18289 18353
+ 5 17841
+ 18292 18355
= 18356 1
+ 18019 18353
+ 51 18358
+ 18023 18355
+ 51 18360
= 18361 356
= 18360 1
+ 17815 18353
+ 1 18364
+ 1135 18355
+ 5 18366
= 18367 8
spec 18052 17824 18053
refl 18365
law 18370
subst 18368 18364 18028 18369 18371
spec 18059 18353 18060
subst 18363 18365 18295 18372 18373
refl 18359
law 18375
subst 18362 18358 18295 18374 18376
spec 18338 18353 18339
subst 18357 18359 18296 18377 18378
* 1 18289
+ 18342 18380
* 5 18292
+ 18345 18382
= 18383 1
+ 18289 18380
+ 18292 18382
= 18386 18336
= 18382 1
+ 52 18101
+ 14485 18103
= 18390 1
+ 1 18101
+ 5 18103
= 18393 8
refl 18392
law 18395
subst 18394 18101 17824 18110 18396
+ 1 18103
= 18390 18398
refl 18389
law 18400
subst 18399 52 1 9084 18401
subst 18391 18392 18353 18397 18402
spec 14553 18019 14554
subst 18388 18389 18353 18403 18404
refl 18385
law 18406
subst 18387 18380 18353 18405 18407
+ 1 18382
= 18383 18409
= 18345 1
+ 16599 18142
+ 16599 18144
= 18413 1
+ 51 18142
+ 51 18144
= 18416 356
refl 18415
law 18418
subst 18417 18142 18019 18171 18419
= 18413 18175
refl 18412
law 18422
subst 18421 16599 51 16614 18423
subst 18414 18415 18289 18420 18424
spec 16621 18019 16622
subst 18411 18412 18289 18425 18426
refl 18381
law 18428
subst 18410 18342 18289 18427 18429
subst 18384 18385 18354 18408 18430
spec 14655 18289 18198
subst 18352 18381 18354 18431 18432
subst 18352 18354 18296 18379 18433
refl 18349
law 18435
subst 18351 18343 18296 18434 18436
+ 1 18346
= 18347 18438
refl 18344
law 18440
subst 18439 18342 18289 18427 18441
subst 18348 18349 18297 18437 18442
* 18291 1
+ 55 14653
= 18444 18445
spec 14656 356 14657
spec 18446 18289 18447
subst 18294 18344 18297 18443 18448
subst 18294 18297 17831 18341 18449
* 193 1
s 18451
* 18288 18452
* 18291 17821
= 18454 18444
= 17821 1
+ 18019 51
+ 18023 51
= 18458 1
+ 51 17815
+ 1 18460
spec 15948 17815 15950
+ 17815 51
+ 1 18463
+ 1135 51
+ 5 18465
= 18466 8
= 17886 18223
spec 15 17815 2982
spec 18468 51 18469
refl 18464
law 18471
subst 18467 18463 18460 18470 18472
spec 18059 51 18060
subst 18459 18464 18461 18473 18474
subst 18459 18461 18289 18462 18475
s 18019
= 1 18458
+ 18019 0
s 18479
+ 18023 0
s 18481
= 18482 193
add0 18019
law 18484
refl 18480
law 18486
subst 18483 18479 18019 18485 18487
addS 18019 0
law 18489
subst 18459 18480 18477 18488 18490
refl 18457
law 18492
subst 18478 18457 18477 18491 18493
= 17821 193
= 17820 1
* 356 1
* 14652 5
= 18498 1
+ 55 17815
+ 357 1135
= 18501 18223
refl 18500
law 18503
subst 18502 55 1 9086 18504
spec 14655 1 18198
subst 18499 18500 18019 18505 18506
= 17820 64
refl 18451
law 18509
subst 18508 193 356 17085 18510
subst 18496 18497 18019 18507 18511
refl 18452
law 18513
subst 18495 18451 18019 18512 18514
subst 18456 18477 18457 18494 18515
subst 18456 18457 18289 18476 18516
refl 18453
law 18518
subst 18455 18452 18289 18517 18519
* 1 17821
= 17822 18521
s 193
= 12152 1
+ 356 51
+ 14652 51
= 18526 1
+ 51 17066
+ 51 17034
= 18529 356
refl 18528
law 18531
subst 18530 17066 356 17068 18532
spec 16483 51 17062
subst 18527 18528 18288 18533 18534
s 356
= 1 18526
+ 356 0
s 18538
+ 14652 0
s 18540
= 18541 193
add0 356
law 18543
refl 18539
law 18545
subst 18542 18538 356 18544 18546
addS 356 0
law 18548
subst 18527 18539 18536 18547 18549
refl 18525
law 18551
subst 18537 18525 18536 18550 18552
= 12152 193
refl 18523
law 18555
subst 18554 193 356 17085 18556
subst 18524 18536 18525 18553 18557
subst 18524 18525 18288 18535 18558
* 18523 18452
refl 18560
law 18561
subst 18522 18523 18288 18559 18562
subst 17823 18453 18290 18520 18563
subst 17823 18290 17831 18450 18564
subst 17823 17831 17834 18287 18565
subst 17818 193 5 17819 18566
mp 17811 17812 18567
intro 18568
mp 17808 2982 18569
intro 18570
gen 18571
mp 196 17802 18572
intro 18573
dne 18574
intro 18575
gen 18576
mp 1143 17800 18577
intro 18578
spec 198 1 2982
spec 9375 1 9376
mp 1056 18581 2982
subst 2990 1 0 2982 3010
mp 9373 18582 18583
intro 18584
mp 192 18580 18585
intro 18586
gen 18587
mp 1134 18579 18588
intro 18589
imp 316 89
all 18591
+ 1246 5
= 18593 17
imp 18594 89
all 18595
imp 18596 89
imp 18597 89
imp 340 18598
imp 18599 89
imp 18600 89
all 18601
imp 18602 89
* 193 5
spec 1120 18604 2982
spec 18603 17 18605
imp 348 89
all 18607
imp 18608 89
spec 18607 1 2982
= 18593 240
imp 18611 89
all 18612
imp 18613 89
imp 18614 89
imp 340 18615
imp 18616 89
imp 18617 348
* 1172 1
+ 18619 5
= 18620 525
imp 18621 89
all 18622
imp 18623 89
imp 18624 89
imp 11649 18625
imp 18626 89
imp 18627 11658
all 18628
= 309 405
imp 18630 89
all 18631
imp 18632 89
imp 18633 89
imp 298 18634
imp 18635 89
= 405 300
imp 18637 89
all 18638
imp 18639 89
imp 18640 89
imp 298 18641
imp 18642 89
imp 18636 18643
all 18644
all 18645
spec 1125 112 2982
spec 18646 17 18647
spec 18629 5 18648
spec 18618 1 18649
mp 316 18650 2982
mp 307 18610 18651
intro 18652
mp 18609 2982 18653
intro 18654
gen 18655
mp 18592 18606 18656
intro 18657
dne 18658
gen 18659
gen 18660
gen 18661
mp 1132 18590 18662
intro 18663
mp 298 2982 2982
intro 18665
intro 18666
mp 315 2982 18667
intro 18668
dne 18669
mp 298 2982 18670
mp 313 2982 2982
intro 18672
intro 18673
mp 315 2982 18674
intro 18675
dne 18676
spec 331 1 2982
+ 13898 17
= 18679 42
= 1246 328
spec 66 294 2982
spec 18681 1 18682
refl 309
law 18684
subst 18680 308 299 18683 18685
= 1 18679
subst 18687 309 127 2982 18685
subst 6286 309 300 18686 18688
mp 301 18678 18689
intro 18690
mp 333 2982 18691
intro 18692
gen 18693
mp 312 18677 18694
intro 18695
dne 18696
mp 304 18671 18697
intro 18698
intro 18699
gen 18700
gen 18701
gen 18702
gen 18703
mp 1126 18664 18704
intro 18705
= 279 168
imp 18707 89
all 18708
imp 18709 89
imp 18710 89
imp 278 18711
imp 18712 89
imp 18713 89
all 18714
imp 18715 89
imp 1119 18716
all 18717
= 7 168
imp 18719 89
all 18720
imp 18721 89
+ 1572 5
= 18723 0
imp 18724 89
all 18725
imp 18726 89
imp 18727 89
imp 18722 18728
imp 18729 89
imp 18730 89
all 18731
imp 18732 89
ind 1119
+ 58 0
= 18735 0
imp 18736 89
all 18737
imp 18738 89
imp 18739 89
imp 1047 18740
imp 18741 89
spec 18731 0 2982
mp 1047 2982 17003
* 193 0
+ 18745 0
= 18746 0
spec 18737 0 2982
* 6 0
+ 18749 0
= 18750 1
mul0 193
law 18752
add0 18745
law 18754
subst 18751 18745 0 18753 18755
mp 18747 18748 18756
intro 18757
mp 18739 18744 18758
intro 18759
mp 18742 18743 18760
intro 18761
mp 18733 18734 18762
+ 249 5
= 18764 261
imp 18765 89
all 18766
imp 18767 89
imp 18768 89
imp 16105 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
mp 1113 2982 2982
intro 18775
intro 18776
mp 1115 2982 18777
intro 18778
dne 18779
+ 10902 5
= 18781 238
imp 18782 89
all 18783
imp 18784 89
imp 18785 89
imp 392 18786
imp 18787 89
imp 18788 89
all 18789
imp 18790 89
= 6 261
imp 18792 89
= 11868 238
imp 18794 89
all 18795
imp 18796 89
+ 249 168
= 18798 261
imp 18799 89
all 18800
imp 18801 89
imp 18802 89
imp 18797 18803
imp 18804 89
spec 18789 6 2982
imp 17033 89
= 11873 5
imp 18808 89
all 18809
imp 18810 89
imp 18807 18811
imp 7861 18812
spec 210 6 2982
spec 18813 261 18814
mp 13142 18815 2982
mp 18793 18816 2982
mp 18797 2982 18817
+ 266 6
= 18819 168
spec 18800 1 2982
+ 246 168
= 18822 1
s 279
+ 246 17
s 18825
= 18826 193
refl 18824
law 18828
subst 18827 279 17 2982 18829
addS 266 5
law 18831
subst 18823 18824 168 18830 18832
mp 18820 18821 18833
intro 18834
mp 18802 18818 18835
intro 18836
mp 18805 18806 18837
intro 18838
mp 18791 2982 18839
intro 18840
+ 249 0
= 18842 261
imp 18843 89
all 18844
imp 18845 89
imp 18846 89
imp 11014 18847
imp 18848 89
spec 18789 0 2982
spec 1047 112 2982
mp 11014 2982 18851
* 261 193
+ 18853 0
= 18854 168
spec 18844 193 2982
* 238 6
+ 18857 0
= 18858 1
+ 266 261
+ 246 238
= 18861 1
+ 64 1
+ 64 168
= 18863 18864
= 1 238
= 1 168
refl 6
law 18868
subst 18867 6 261 2982 18869
refl 261
law 18871
subst 18866 261 6 18870 18872
+ 58 6
refl 18874
law 18875
subst 18865 6 261 18873 18876
subst 18862 18819 168 18833 18877
mulS 261 1
law 18879
add0 18853
law 18881
subst 18859 18853 18860 18880 18882
subst 18859 18860 168 18878 18883
mp 18855 18856 18884
intro 18885
mp 18846 18852 18886
intro 18887
mp 18849 18850 18888
intro 18889
mp 18791 2982 18890
intro 18891
mp 18793 18841 18892
intro 18893
dne 18894
mp 18791 2982 18895
intro 18896
gen 18897
mp 1112 18780 18898
intro 18899
dne 18900
intro 18901
mp 278 2982 2982
intro 18903
intro 18904
mp 1115 2982 18905
intro 18906
dne 18907
mp 278 18902 18908
mp 18774 2982 18909
intro 18910
gen 18911
mp 1118 2982 18912
intro 18913
dne 18914
intro 18915
gen 18916
mp 18718 18763 18917
gen 18918
mp 1121 18706 18919
intro 18920
= 8 261
imp 18922 89
all 18923
imp 18924 89
imp 18925 1095
imp 1056 18926
all 18927
imp 18928 1099
imp 18929 89
imp 18930 89
imp 1056 18931
imp 18932 89
imp 18933 89
all 18934
imp 18935 89
imp 1107 18936
all 18937
imp 216 89
all 18939
imp 18940 89
imp 18941 1095
imp 1056 18942
all 18943
imp 18944 200
imp 18945 89
imp 18946 89
imp 1056 18947
imp 18948 89
imp 18949 89
all 18950
imp 18951 89
ind 1107
= 59 168
imp 18954 89
all 18955
imp 18956 89
imp 18941 18957
imp 1056 18958
all 18959
imp 102 89
imp 18960 18961
imp 18962 89
imp 18963 89
imp 1047 18964
imp 18965 89
spec 18950 193 2982
= 356 0
imp 18968 89
all 18969
imp 18970 89
spec 181 0 2982
imp 108 1056
imp 1052 18973
all 18974
spec 125 51 2982
spec 18975 1 18976
spec 18974 0 18977
mp 1056 18978 2982
mp 18941 18979 2982
mp 18971 18972 18980
intro 18981
dne 18982
intro 18983
intro 18984
gen 18985
mp 18960 2982 18986
mp 102 18987 13788
intro 18988
mp 18963 18744 18989
intro 18990
mp 18966 18967 18991
intro 18992
mp 18952 18953 18993
= 8 238
imp 18995 89
all 18996
imp 18997 89
imp 18998 1095
imp 1056 18999
all 19000
imp 1335 89
imp 19001 19002
imp 19003 89
imp 19004 89
imp 1056 19005
imp 19006 89
imp 19007 89
all 19008
imp 19009 89
* 5 168
= 356 19011
imp 19012 89
all 19013
imp 19014 89
* 17 261
= 59 19016
imp 19017 89
all 19018
imp 19019 89
imp 18925 19020
imp 1056 19021
all 19022
= 113 19011
imp 19024 89
all 19025
imp 19026 89
imp 19027 89
imp 19023 19028
imp 19029 89
imp 19030 89
imp 19015 19031
imp 19032 89
spec 19008 18265 2982
= 356 168
imp 19035 89
all 19036
imp 19037 89
spec 1063 1 2982
spec 1062 6 19039
mp 1056 19040 2982
spec 1047 5 2982
mp 19038 19041 19042
mp 19015 2982 19043
imp 18867 89
= 70 112
imp 19046 89
all 19047
imp 19048 89
= 70 148
imp 19050 89
all 19051
imp 19052 89
imp 19049 19053
spec 1076 1 2982
spec 1075 5 19055
spec 19054 168 19056
imp 1159 1207
imp 1056 19058
spec 19059 1 2982
mp 1056 19060 2982
spec 1078 17 16316
spec 209 168 16314
mp 18925 19063 2982
mp 19045 19064 2982
mp 278 19062 19065
mp 1091 19061 19066
mp 1095 19057 19067
mp 19020 2982 19068
intro 19069
= 64 19011
spec 19018 5 2982
= 16437 19016
subst 2990 1 168 2982 3010
* 1 261
= 266 19075
spec 66 168 2982
spec 19076 5 19077
subst 19073 168 1 19074 19078
mp 19071 19072 19079
intro 19080
mp 19020 2982 19081
intro 19082
mp 19045 19070 19083
intro 19084
dne 19085
intro 19086
intro 19087
gen 19088
mp 19023 2982 19089
= 8 19011
imp 19091 89
all 19092
imp 19093 89
spec 12931 1 12932
spec 13963 18265 19095
mp 121 19096 2982
spec 1086 1 2982
spec 1085 6 19098
mp 19038 19099 19042
mp 19094 19097 19100
mp 19027 19090 19101
intro 19102
mp 19030 19044 19103
intro 19104
mp 19033 19034 19105
intro 19106
intro 19107
mp 121 2982 2982
intro 19109
intro 19110
mp 1100 2982 19111
intro 19112
dne 19113
mp 121 19108 19114
intro 19115
mp 1098 2982 2982
intro 19117
intro 19118
mp 1100 2982 19119
intro 19120
dne 19121
mp 1098 19116 19122
intro 19123
mp 1101 2982 2982
intro 19125
intro 19126
mp 1103 2982 19127
intro 19128
dne 19129
mp 1101 19124 19130
intro 19131
mp 1103 2982 13099
intro 19133
dne 19134
mp 1056 19132 19135
intro 19136
mp 1104 19137 2982
mp 19010 2982 19138
intro 19139
gen 19140
mp 1106 2982 19141
intro 19142
dne 19143
intro 19144
gen 19145
mp 18938 18994 19146
gen 19147
mp 1109 18921 19148
intro 19149
+ 14488 1
= 19151 69
imp 19152 89
all 19153
imp 19154 89
= 25 14488
imp 19156 89
all 19157
imp 19158 89
= 113 15303
imp 19160 89
all 19161
imp 19162 89
+ 15303 1
= 19164 5
imp 19165 89
all 19166
imp 19167 89
imp 19168 121
imp 19163 19169
spec 13964 14485 13965
spec 19170 59 19171
= 5 14485
imp 2430 121
spec 110 5 2982
spec 19174 14485 19175
= 1 14488
refl 14485
law 19178
subst 19177 14485 5 14511 19179
mp 19173 19176 19180
mp 19159 19172 19181
= 19164 148
imp 19183 89
all 19184
imp 19185 89
imp 1056 19186
imp 16127 19187
= 147 15314
imp 19189 89
all 19190
imp 19191 89
imp 108 19192
imp 14014 19193
all 19194
= 769 112
imp 19196 89
all 19197
imp 19198 89
+ 9466 1
= 19200 148
imp 19201 89
all 19202
imp 19203 89
imp 108 19204
imp 19199 19205
all 19206
all 19207
spec 157 5 2982
spec 19208 5 19209
spec 19195 51 19210
spec 19188 1 19211
mp 13134 19212 13136
mp 1056 19213 2982
mp 19155 19182 19214
intro 19215
gen 19216
gen 19217
mp 1087 19150 19218
intro 19219
+ 17036 1
= 19221 17034
imp 19222 89
all 19223
imp 19224 89
= 5336 18
imp 19226 89
all 19227
imp 19228 89
imp 19229 13961
all 19230
spec 166 5 2982
spec 19231 1 19232
spec 164 51 19233
= 169 17034
imp 19235 89
all 19236
imp 19237 89
= 19221 168
imp 19239 89
all 19240
imp 19241 89
+ 15465 1
= 19243 261
imp 19244 89
all 19245
imp 19246 89
= 19243 5
imp 19248 89
all 19249
imp 19250 89
imp 7861 19251
imp 19247 19252
+ 14664 1
= 19254 17
imp 19255 89
all 19256
imp 19257 89
= 19254 5
imp 19259 89
all 19260
imp 19261 89
imp 108 19262
imp 19258 19263
all 19264
spec 125 17034 2982
spec 19265 6 19266
spec 19253 17066 19267
= 17034 6
imp 17038 19251
spec 110 17034 2982
spec 19270 6 19271
subst 18867 6 14652 17055 18869
subst 17038 14652 6 19273 17035
mp 19269 19272 19274
mp 19242 19268 19275
= 7 17034
imp 19277 89
all 19278
imp 19279 89
= 372 168
imp 19281 89
all 19282
imp 19283 89
imp 186 7861
imp 19284 19285
spec 11263 193 11264
spec 19286 17066 19287
mp 173 19288 2982
= 193 17066
imp 17065 186
spec 110 193 2982
spec 19291 17066 19292
subst 17069 17066 356 17068 17083
subst 17065 356 17066 19294 17085
mp 19290 19293 19295
mp 19280 19289 19296
mp 19238 19276 19297
mp 19225 19234 19298
intro 19299
gen 19300
gen 19301
mp 1080 19220 19302
intro 19303
= 14975 1144
imp 19305 89
all 19306
imp 19307 89
* 112 64
= 19309 69
spec 19306 64 2982
* 127 9461
= 19312 1
* 1065 5
* 15314 17
= 19315 16437
refl 19314
law 19317
subst 19316 1065 17 2982 19318
= 1 19315
spec 15821 1 15822
spec 15349 5 19321
subst 19320 19314 19309 19322 19318
subst 19313 19314 69 19319 19323
mp 19310 19311 19324
intro 19325
mp 19308 2982 19326
intro 19327
gen 19328
mp 1068 2982 19329
intro 19330
dne 19331
intro 19332
gen 19333
gen 19334
gen 19335
mp 1077 19304 19336
intro 19337
+ 16599 1
= 19339 69
imp 19340 89
all 19341
imp 19342 89
= 356 16599
imp 19344 89
all 19345
imp 19346 89
= 19339 5
imp 19348 89
all 19349
imp 19350 89
imp 19351 1056
imp 19347 19352
spec 18975 16599 18976
spec 19353 59 19354
= 51 16599
= 51 1
imp 19357 1056
spec 110 51 2982
spec 19358 16599 19359
= 1 16599
refl 16599
law 19362
subst 19361 16599 51 16614 19363
mp 19356 19360 19364
mp 19347 19355 19365
= 19339 148
imp 19367 89
all 19368
imp 19369 89
imp 1056 19370
imp 1269 19371
= 14025 15314
imp 19373 89
all 19374
imp 19375 89
imp 108 19376
imp 1155 19377
all 19378
spec 14040 5 14041
spec 19379 51 19380
spec 19372 1 19381
mp 1052 19382 2982
mp 1056 19383 2982
mp 19343 19366 19384
intro 19385
intro 19386
gen 19387
gen 19388
mp 1064 19338 19389
intro 19390
imp 97 1047
spec 175 0 2982
spec 19392 1 19393
mp 97 19394 16087
gen 19395
mp 1048 19391 19396
intro 19397
= 51 415
imp 19399 89
all 19400
imp 19401 89
imp 19402 89
imp 414 19403
imp 19404 89
= 51 300
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
imp 298 19410
imp 19411 89
= 51 439
imp 19413 89
all 19414
imp 19415 89
imp 19416 89
imp 437 19417
imp 19418 89
imp 19412 19419
imp 1028 19420
all 19421
all 19422
imp 19405 89
imp 19423 19424
imp 19425 89
imp 19426 89
imp 19405 19427
imp 19428 89
imp 19429 89
all 19430
imp 19431 89
spec 1041 51 2982
s 16599
= 410 19434
imp 19435 89
all 19436
imp 19437 89
* 1 19434
+ 19439 51
= 51 19440
imp 19441 89
all 19442
imp 19443 89
imp 19444 89
imp 19438 19445
imp 19446 89
* 168 51
s 19448
= 7 19449
imp 19450 89
all 19451
imp 19452 89
* 1 19449
+ 19454 5
= 51 19455
imp 19456 89
all 19457
imp 19458 89
imp 19459 89
imp 19453 19460
imp 19461 89
* 431 51
s 19463
= 430 19464
imp 19465 89
all 19466
imp 19467 89
* 1 19464
+ 19469 428
= 51 19470
imp 19471 89
all 19472
imp 19473 89
imp 19474 89
imp 19468 19475
imp 19476 89
imp 19462 19477
imp 1028 19478
all 19479
all 19480
imp 19447 89
imp 19481 19482
imp 19483 89
imp 19484 89
imp 19447 19485
imp 19486 89
spec 19430 51 2982
+ 409 0
= 19489 19434
spec 19436 0 2982
= 19489 1
+ 51 51
= 1 19434
= 19434 1
= 1 19493
= 19493 1
s 3012
= 19498 193
refl 19498
law 19500
subst 19499 3012 51 3015 19501
addS 51 0
law 19503
subst 19497 19498 409 19502 19504
refl 19493
law 19506
subst 19496 19493 409 19505 19507
= 19434 193
refl 19434
law 19510
subst 19509 16599 51 16614 19511
subst 19495 409 19493 19508 19512
subst 19494 19434 19493 19513 19511
+ 19493 0
add0 19493
law 19516
= 19489 17071
refl 19489
law 19519
subst 19518 409 19493 19508 19520
subst 19492 19515 19493 19517 19521
subst 19492 19493 19434 19514 19522
mp 19490 19491 19523
intro 19524
mp 19438 2982 19525
* 0 19434
+ 19527 51
= 51 19528
spec 19442 0 2982
= 1 19528
= 19528 1
+ 0 51
= 19528 17066
= 19527 1
* 0 19493
spec 49 19493 2982
= 19527 48
refl 19527
law 19539
subst 19538 19434 19493 19513 19540
subst 19535 19536 0 19537 19541
refl 19528
law 19543
subst 19534 19527 0 19542 19544
subst 19532 19533 51 8506 19545
subst 19531 19528 51 19546 19544
mp 19529 19530 19547
intro 19548
mp 19444 19526 19549
intro 19550
mp 19447 2982 19551
mp 19481 2982 13190
mp 19447 19553 19551
intro 19554
mp 19484 19552 19555
intro 19556
mp 19487 19488 19557
intro 19558
mp 19432 19433 19559
intro 19560
mp 1043 19398 19561
intro 19562
imp 204 89
spec 236 1 2982
spec 235 5 19565
mp 19564 19566 2982
mp 186 2982 19567
intro 19568
dne 19569
intro 19570
gen 19571
gen 19572
mp 1024 19563 19573
intro 19574
mp 1005 2982 2982
intro 19576
intro 19577
mp 1007 2982 19578
intro 19579
dne 19580
mp 1005 8176 19581
intro 19582
mp 1007 2982 8187
intro 19584
dne 19585
mp 914 19583 19586
intro 19587
mp 1008 2982 2982
intro 19589
intro 19590
mp 1010 2982 19591
intro 19592
dne 19593
mp 1008 19588 19594
intro 19595
mp 1010 2982 8069
intro 19597
dne 19598
mp 371 19596 19599
intro 19600
mp 1011 19601 2982
mp 2432 2982 19602
intro 19603
gen 19604
mp 1013 2982 19605
intro 19606
dne 19607
mp 591 2982 19608
intro 19609
gen 19610
mp 1016 2982 19611
intro 19612
dne 19613
intro 19614
gen 19615
gen 19616
mp 1020 19575 19617
intro 19618
imp 7154 8413
all 19620
imp 19621 89
imp 7150 19622
imp 19623 89
imp 19624 89
imp 371 19625
imp 19626 89
imp 19627 89
all 19628
imp 19629 89
imp 19630 89
all 19631
imp 19632 89
imp 7244 104
imp 7245 591
imp 19635 89
imp 19634 19636
imp 19637 89
imp 19638 89
imp 7240 19639
imp 19640 89
imp 19641 89
all 19642
imp 19643 89
imp 19644 7258
imp 19645 89
imp 19646 89
imp 19633 19647
imp 19648 89
imp 19649 89
all 19650
imp 19651 89
imp 19652 89
all 19653
imp 19654 89
imp 7273 4133
all 19656
imp 19657 89
imp 1776 19658
imp 19659 89
imp 19660 89
imp 371 19661
imp 19662 89
imp 19663 89
all 19664
imp 19665 89
imp 19666 89
all 19667
imp 19668 89
imp 7355 104
imp 7356 591
imp 19671 89
imp 19670 19672
imp 19673 89
imp 19674 89
imp 7351 19675
imp 19676 89
imp 19677 89
all 19678
imp 19679 89
imp 19680 3289
imp 19681 89
imp 19682 89
imp 19669 19683
imp 19684 89
imp 19685 89
all 19686
imp 19687 89
imp 19688 89
all 19689
imp 19690 89
imp 19680 7409
imp 19692 89
imp 19693 89
imp 7393 19694
imp 19695 89
imp 19696 89
all 19697
imp 19698 89
imp 19699 89
all 19700
spec 632 112 2982
mp 7423 19702 7425
imp 7430 4249
all 19704
imp 19705 89
imp 1881 19706
imp 19707 89
imp 19708 89
imp 371 19709
imp 19710 89
imp 19711 89
all 19712
imp 19713 89
imp 19714 89
all 19715
imp 19716 89
imp 7523 104
imp 7524 591
imp 19719 89
imp 19718 19720
imp 19721 89
imp 19722 89
imp 7519 19723
imp 19724 89
imp 19725 89
all 19726
imp 19727 89
imp 19728 4021
imp 19729 89
imp 19730 89
imp 19717 19731
imp 19732 89
imp 19733 89
all 19734
imp 19735 89
imp 19736 89
all 19737
imp 19738 89
imp 7550 3930
all 19740
imp 19741 89
imp 504 19742
imp 19743 89
imp 19744 89
imp 371 19745
imp 19746 89
imp 19747 89
all 19748
imp 19749 89
imp 19750 89
all 19751
imp 19752 89
imp 7628 104
imp 7629 591
imp 19755 89
imp 19754 19756
imp 19757 89
imp 19758 89
imp 7624 19759
imp 19760 89
imp 19761 89
all 19762
imp 19763 89
imp 19764 4766
imp 19765 89
imp 19766 89
imp 19753 19767
imp 19768 89
imp 19769 89
all 19770
imp 19771 89
imp 19772 89
all 19773
imp 19774 89
imp 1742 19706
imp 19776 89
imp 19777 89
imp 371 19778
imp 19779 89
imp 19780 89
all 19781
imp 19782 89
imp 19783 89
all 19784
imp 19785 89
imp 19728 7664
imp 19787 89
imp 19788 89
imp 19786 19789
imp 19790 89
imp 19791 89
all 19792
imp 19793 89
spec 19773 5 2982
spec 19792 1 2982
imp 8402 7708
imp 19797 89
imp 19798 89
imp 7700 19799
imp 19800 89
imp 19801 89
all 19802
imp 19803 89
imp 19804 89
all 19805
imp 19806 89
imp 7154 19807
all 19808
imp 19809 89
imp 7693 19810
imp 19811 89
imp 19812 89
imp 7681 19813
imp 19814 89
imp 19815 89
all 19816
imp 19817 89
spec 19667 112 2982
imp 737 7777
imp 19820 89
imp 19821 89
imp 7761 19822
imp 19823 89
imp 19824 89
all 19825
imp 19826 89
imp 19827 89
all 19828
imp 19829 89
imp 661 19830
all 19831
imp 19832 89
imp 7393 19833
imp 19834 89
imp 19835 89
imp 7746 19836
imp 19837 89
spec 19816 17 2982
imp 8402 7834
imp 19840 89
imp 19841 89
imp 7818 19842
imp 19843 89
imp 19844 89
all 19845
imp 19846 89
imp 19847 89
all 19848
imp 19849 89
imp 7803 19850
spec 19851 1 2982
mp 2470 19852 7870
intro 19853
gen 19854
mp 19832 7799 19855
intro 19856
mp 19835 7798 19857
intro 19858
mp 19838 19839 19859
intro 19860
mp 19818 19819 19861
intro 19862
mp 19669 2982 19863
mp 19680 2982 2982
mp 3288 19865 7989
intro 19866
mp 19682 19864 19867
intro 19868
mp 19685 19796 19869
intro 19870
mp 19794 19795 19871
intro 19872
intro 19873
mp 19692 2982 8001
intro 19875
dne 19876
mp 7408 19874 19877
intro 19878
intro 19865
intro 19880
mp 19692 2982 19881
intro 19882
dne 19883
mp 19680 19879 19884
intro 19885
mp 19693 2982 2982
intro 19887
intro 19888
mp 19695 2982 19889
intro 19890
dne 19891
mp 19693 19886 19892
intro 19893
mp 19695 2982 8023
intro 19895
dne 19896
mp 7393 19894 19897
intro 19898
mp 19696 19899 2982
mp 19775 2982 19900
intro 19901
gen 19902
mp 19698 2982 19903
intro 19904
dne 19905
mp 19739 2982 19906
intro 19907
gen 19908
mp 19701 19703 19909
intro 19910
dne 19911
intro 19912
mp 633 2982 2982
intro 19914
intro 19915
mp 635 2982 19916
intro 19917
dne 19918
mp 633 19913 19919
intro 19920
mp 635 2982 8053
intro 19922
dne 19923
mp 388 19921 19924
intro 19925
mp 636 2982 2982
intro 19927
intro 19928
mp 638 2982 19929
intro 19930
dne 19931
mp 636 19926 19932
intro 19933
mp 638 2982 8069
intro 19935
dne 19936
mp 371 19934 19937
intro 19938
mp 639 19939 2982
mp 19691 2982 19940
intro 19941
gen 19942
mp 641 2982 19943
intro 19944
dne 19945
mp 19655 2982 19946
intro 19947
gen 19948
mp 644 2982 19949
intro 19950
dne 19951
intro 19952
gen 19953
gen 19954
gen 19955
mp 902 19619 19956
intro 19957
+ 1246 17
= 19959 240
imp 19960 89
all 19961
imp 19962 89
imp 19963 89
imp 327 19964
imp 19965 89
+ 14066 112
= 19967 525
imp 19968 89
all 19969
imp 19970 89
imp 19971 89
imp 13879 19972
imp 19973 89
= 7 13234
imp 19975 89
all 19976
imp 19977 89
+ 14066 5
= 19979 525
imp 19980 89
all 19981
imp 19982 89
imp 19983 89
imp 19978 19984
imp 19985 89
imp 19986 2430
imp 19974 19987
+ 14078 17
= 19989 405
imp 19990 89
all 19991
imp 19992 89
imp 19993 89
imp 13273 19994
imp 19995 89
= 7 13269
imp 19997 89
all 19998
imp 19999 89
+ 14078 5
= 20001 405
imp 20002 89
all 20003
imp 20004 89
imp 20005 89
imp 20000 20006
imp 20007 89
imp 20008 104
imp 19996 20009
all 20010
= 267 517
imp 20012 89
all 20013
imp 20014 89
imp 20015 89
imp 265 20016
imp 20017 89
= 279 517
imp 20019 89
all 20020
imp 20021 89
imp 20022 89
imp 278 20023
imp 20024 89
imp 20025 104
imp 20018 20026
all 20027
all 20028
spec 291 127 2982
spec 20029 293 20030
spec 20011 5 20031
spec 19988 1 20032
+ 13239 5
= 525 20034
imp 20035 89
all 20036
imp 20037 89
imp 20038 89
imp 19978 20039
imp 20040 89
imp 20041 19986
+ 14100 5
= 20043 405
imp 20044 89
all 20045
imp 20046 89
imp 20047 89
imp 1293 20048
imp 20049 89
imp 1302 20050
all 20051
= 517 300
imp 20053 89
all 20054
imp 20055 89
imp 20056 89
imp 298 20057
imp 20058 89
= 309 517
imp 20060 89
all 20061
imp 20062 89
imp 20063 89
imp 298 20064
imp 20065 89
imp 20059 20066
all 20067
all 20068
spec 320 127 2982
spec 20069 112 20070
spec 20052 17 20071
spec 20042 5 20072
mp 336 20073 2982
mp 19966 20033 20074
spec 20042 1 20072
mp 348 20076 2982
mp 18617 20075 20077
intro 20078
intro 20079
gen 20080
gen 20081
gen 20082
gen 20083
gen 20084
mp 355 19958 20085
intro 20086
mp 306 2982 18667
intro 20088
dne 20089
mp 298 2982 20090
spec 19961 1 2982
= 18679 1
subst 20093 300 127 13818 18686
mp 310 20092 20094
intro 20095
mp 19963 2982 20096
intro 20097
gen 20098
mp 303 13811 20099
intro 20100
dne 20101
mp 313 20091 20102
intro 20103
intro 20104
gen 20105
gen 20106
gen 20107
gen 20108
mp 321 20087 20109
intro 20110
imp 251 89
all 20112
= 247 18825
= 5314 5400
imp 20115 9361
spec 10611 17 10612
spec 20116 246 20117
+ 10914 127
= 20119 1
+ 10902 112
+ 10914 112
= 20121 20122
imp 1091 2430
imp 121 20124
spec 214 5 2982
spec 20125 1 20126
= 372 241
imp 20128 89
all 20129
imp 20130 89
= 239 526
imp 20132 89
all 20133
imp 20134 89
+ 1545 112
= 20136 525
+ 10902 127
= 20138 525
imp 20139 204
imp 20137 20140
imp 20135 20141
= 451 1615
imp 20143 89
all 20144
imp 20145 89
+ 527 127
= 20147 405
* 526 1
+ 20149 240
= 20150 405
imp 20151 204
imp 20148 20152
imp 20146 20153
all 20154
= 763 919
imp 20156 89
all 20157
imp 20158 89
+ 1978 240
= 20160 517
* 1615 1
+ 20162 17
= 20163 517
imp 20164 204
imp 20161 20165
imp 20159 20166
all 20167
all 20168
= 239 394
imp 20170 89
all 20171
imp 20172 89
+ 1762 112
= 20174 393
* 919 1
+ 20176 17
= 20177 393
imp 20178 204
imp 20175 20179
imp 20173 20180
all 20181
all 20182
all 20183
= 247 488
= 250 488
imp 20186 204
imp 20185 20187
imp 245 20188
all 20189
all 20190
all 20191
all 20192
spec 259 240 2982
spec 20193 127 20194
spec 20184 17 20195
spec 20169 112 20196
spec 20155 1 20197
spec 20142 5 20198
mp 20131 20199 2982
mp 251 20200 2982
mp 248 20201 2982
mp 108 20127 20202
= 20119 525
= 20121 525
imp 20205 1091
imp 20204 20206
imp 2284 20207
= 763 1615
imp 20209 89
all 20210
imp 20211 89
+ 527 240
= 20213 405
+ 20149 127
= 20215 405
imp 20216 204
imp 20214 20217
imp 20212 20218
all 20219
+ 1978 525
= 20221 517
imp 20222 20165
imp 3176 20223
all 20224
all 20225
spec 20184 112 20195
spec 20226 17 20227
spec 20220 5 20228
spec 20208 1 20229
mp 245 20230 2982
mp 248 20231 2982
mp 251 20232 2982
mp 204 20203 20233
subst 2966 5 1 20234 2987
subst 2990 1 5 20235 3010
refl 18825
law 20237
subst 20123 5 1 20236 20238
= 1 20136
refl 250
law 20241
subst 20240 250 240 2982 20242
subst 6362 250 18825 20239 20243
subst 20120 240 18825 20244 2982
mp 20114 20118 20245
mp 9360 2982 20246
intro 20247
gen 20248
mp 20113 2982 20249
intro 20250
dne 20251
mp 37 2982 20252
intro 20253
gen 20254
mp 270 2982 20255
intro 20256
dne 20257
intro 20258
mp 283 2982 2982
intro 20260
intro 20261
mp 285 2982 20262
intro 20263
dne 20264
mp 283 20259 20265
intro 20266
mp 285 2982 18905
intro 20268
dne 20269
mp 278 20267 20270
intro 20271
mp 286 20272 2982
intro 20273
mp 271 2982 2982
intro 20275
intro 20276
mp 273 2982 20277
intro 20278
dne 20279
mp 271 20274 20280
intro 20281
mp 265 2982 2982
intro 20283
intro 20284
mp 273 2982 20285
intro 20286
dne 20287
mp 265 20282 20288
intro 20289
mp 274 20290 2982
intro 20291
intro 20292
gen 20293
gen 20294
gen 20295
gen 20296
mp 292 20111 20297
intro 20298
s 20119
+ 20300 1
= 20301 20119
imp 20302 89
all 20303
imp 20304 89
spec 181 247 2982
+ 20136 1
= 20307 20119
imp 20308 89
all 20309
imp 20310 89
= 20301 20136
imp 20312 89
all 20313
imp 20314 89
+ 7379 240
s 20316
+ 20317 1
* 526 17
+ 20319 127
= 20318 20320
imp 20321 89
all 20322
imp 20323 89
+ 20320 1
= 20325 5
imp 20326 89
all 20327
imp 20328 89
= 20318 5
imp 20330 89
all 20331
imp 20332 89
imp 20329 20333
imp 20324 20334
* 1615 127
+ 20336 525
s 20337
+ 20338 1
= 20339 17
imp 20340 89
all 20341
imp 20342 89
= 20339 5
imp 20344 89
all 20345
imp 20346 89
imp 108 20347
imp 20343 20348
all 20349
s 247
spec 125 20351 2982
spec 20350 250 20352
spec 20335 247 20353
+ 10914 241
+ 20355 1
= 20356 20136
imp 20357 89
all 20358
imp 20359 89
= 20301 20355
imp 20361 89
all 20362
imp 20363 89
+ 7379 526
= 20318 20365
imp 20366 89
all 20367
imp 20368 89
+ 20365 1
= 20370 5
imp 20371 89
all 20372
imp 20373 89
imp 20374 20333
imp 20369 20375
spec 20350 18861 20352
spec 20376 250 20377
+ 10914 238
+ 20379 1
= 20380 20355
imp 20381 89
all 20382
imp 20383 89
= 20301 20379
imp 20385 89
all 20386
imp 20387 89
+ 7379 241
= 20318 20389
imp 20390 89
all 20391
imp 20392 89
+ 20389 1
= 20394 5
imp 20395 89
all 20396
imp 20397 89
imp 20398 20333
imp 20393 20399
+ 246 261
spec 20350 20401 20352
spec 20400 18861 20402
= 20351 20401
= 20300 1
imp 20405 20333
spec 110 20351 2982
spec 20406 20401 20407
= 1 20379
addS 246 112
law 20410
refl 20401
law 20412
subst 20409 20401 20351 20411 20413
mp 20404 20408 20414
mp 20388 20403 20415
+ 10914 1
= 20417 10914
imp 20418 89
all 20419
imp 20420 89
+ 7379 1
= 20422 7379
imp 20423 89
all 20424
imp 20425 89
+ 7379 5
= 20394 20427
imp 20428 89
all 20429
imp 20430 89
imp 9347 20431
imp 20426 20432
+ 20336 1
= 20434 20336
imp 20435 89
all 20436
imp 20437 89
+ 20336 17
+ 20439 1
+ 20336 5
= 20440 20441
imp 20442 89
all 20443
imp 20444 89
imp 108 20445
imp 20438 20446
all 20447
+ 12274 1
= 20449 112
imp 20450 89
all 20451
imp 20452 89
+ 12274 17
+ 20454 1
= 20455 135
imp 20456 89
all 20457
imp 20458 89
imp 108 20459
imp 20453 20460
all 20461
all 20462
spec 144 246 2982
spec 20463 246 20464
spec 20448 261 20465
spec 20433 238 20466
spec 92 246 2982
mp 20421 20467 20468
mp 245 20469 2982
mp 20384 20416 20470
mp 20364 20378 20471
+ 1545 1
= 20473 20136
imp 20474 89
all 20475
imp 20476 89
= 20356 1545
imp 20478 89
all 20479
imp 20480 89
= 20370 20319
imp 20482 89
all 20483
imp 20484 89
+ 20319 1
= 20486 5
imp 20487 89
all 20488
imp 20489 89
imp 20490 20374
imp 20485 20491
+ 20336 1615
+ 20493 1
= 20494 17
imp 20495 89
all 20496
imp 20497 89
= 20494 5
imp 20499 89
all 20500
imp 20501 89
imp 108 20502
imp 20498 20503
all 20504
spec 125 18861 2982
spec 20505 249 20506
spec 20492 250 20507
* 241 168
+ 20509 1
= 20510 1545
imp 20511 89
all 20512
imp 20513 89
= 20356 20509
imp 20515 89
all 20516
imp 20517 89
* 526 261
= 20370 20519
imp 20520 89
all 20521
imp 20522 89
+ 20519 1
= 20524 5
imp 20525 89
all 20526
imp 20527 89
imp 20528 20374
imp 20523 20529
spec 20505 18857 20506
spec 20530 249 20531
= 18861 18857
= 20355 1
imp 20534 20374
spec 110 18861 2982
spec 20535 18857 20536
= 1 20509
mulS 238 5
law 20539
refl 18857
law 20541
subst 20538 18857 18861 20540 20542
mp 20533 20537 20543
mp 20518 20532 20544
= 20524 527
imp 20546 89
all 20547
imp 20548 89
imp 7861 20549
imp 11390 20550
= 1616 1615
imp 20552 89
all 20553
imp 20554 89
* 1615 17
+ 20556 1
= 20557 1978
imp 20558 89
all 20559
imp 20560 89
imp 108 20561
imp 20555 20562
all 20563
= 920 112
imp 20565 89
all 20566
imp 20567 89
* 919 17
+ 20569 1
= 20570 148
imp 20571 89
all 20572
imp 20573 89
imp 108 20574
imp 20568 20575
all 20576
all 20577
spec 157 238 2982
spec 20578 238 20579
spec 20564 6 20580
spec 20551 1 20581
mp 11386 20582 11422
mp 186 20583 2982
mp 20514 20545 20584
mp 20481 20508 20585
= 250 250
spec 20475 17 2982
mp 20587 20588 20242
intro 20589
mp 20477 20586 20590
mp 20360 20472 20591
mp 20315 20354 20592
= 250 247
= 20136 1
imp 20595 20329
spec 110 250 2982
spec 20596 247 20597
= 1 20119
refl 247
law 20600
subst 20599 247 240 2982 20601
subst 20595 240 247 20602 2982
mp 20594 20598 20603
mp 20311 20593 20604
mp 20305 20306 20605
intro 20606
mp 186 20607 19567
intro 20608
dne 20609
intro 20610
intro 20611
intro 20612
gen 20613
gen 20614
gen 20615
gen 20616
gen 20617
gen 20618
mp 260 20299 20619
intro 20620
imp 2990 89
spec 209 5 16314
imp 1099 1091
spec 206 5 2982
spec 20624 1 20625
mp 200 20626 2982
mp 204 20623 20627
spec 19174 1 19175
subst 2990 1 5 2982 3010
mp 104 20629 20630
mp 108 2982 20631
intro 20632
mp 20622 20628 20633
intro 20634
gen 20635
gen 20636
mp 237 20621 20637
intro 20638
imp 117 89
= 221 220
* 112 193
= 220 20642
= 17 112
imp 20643 20644
imp 1843 20645
= 20642 221
= 112 5
imp 20647 20648
imp 13961 20649
all 20650
spec 226 5 2982
spec 20651 17 20652
spec 20646 1 20653
imp 19002 1159
spec 206 17 2982
spec 20655 5 20656
mp 20640 20657 2982
mp 1170 20654 20658
* 112 6
= 1 20660
refl 220
law 20662
subst 20661 220 221 2982 20663
mp 20641 20659 20664
subst 2966 5 17 20665 2987
mp 37 2982 20666
intro 20667
= 20642 220
imp 20669 9360
imp 132 20670
* 127 193
= 20672 221
= 127 5
imp 20673 20674
imp 12928 20675
all 20676
spec 226 17 2982
spec 20677 5 20678
spec 20671 1 20679
mp 117 20680 2982
mp 222 20681 2982
mp 37 2982 20682
intro 20683
mp 20640 20668 20684
intro 20685
dne 20686
intro 20687
gen 20688
gen 20689
gen 20690
mp 230 20639 20691
intro 20692
= 18265 0
= 127 128
= 1 14670
refl 15469
law 20697
subst 20696 15469 112 15473 20698
subst 20695 0 1 18583 20699
subst 6407 113 17 2982 20700
intro 20701
= 18863 0
= 15142 0
imp 20704 191
spec 218 64 2982
spec 20705 1 20706
+ 9461 5
= 20708 1
= 1 19011
mulS 1 5
law 20711
refl 18265
law 20713
subst 20710 18265 18863 20712 20714
subst 20709 18265 0 2982 20715
mp 20703 20707 20716
mp 191 20702 20717
intro 20718
+ 20660 18265
+ 20660 0
= 20720 20721
+ 1 19011
= 20723 17071
= 19011 0
imp 20724 20725
+ 1 19016
= 20727 13
= 19016 5
imp 20728 20729
all 20730
spec 46 18265 2982
spec 20731 0 20732
spec 20726 20660 20733
* 127 168
+ 20735 19011
= 20736 1
* 113 6
* 5335 168
= 20739 1
* 17 6
* 112 168
= 20742 1
+ 20735 0
= 1 20744
add0 20660
law 20746
refl 20721
law 20748
subst 20745 20721 20660 20747 20749
= 1 20735
refl 20660
law 20752
subst 20751 20660 20741 2982 20753
subst 20743 20660 20721 20750 20754
* 1 168
= 20739 20756
refl 20738
law 20758
subst 20757 113 17 2982 20759
subst 20740 20741 20721 20755 20760
+ 15101 112
+ 64 20762
+ 1 20763
= 1 20739
* 5400 14652
+ 5 127
* 20767 17018
= 20768 1
+ 1 64
+ 20770 20762
+ 17298 1
+ 5 15142
= 20772 20773
spec 22 64 14435
spec 20774 20762 20775
* 1 14652
* 112 14652
+ 20777 20778
* 5 17018
* 127 17018
+ 20780 20781
= 20782 1
+ 20770 20778
+ 17298 20781
= 20785 20772
= 20781 1
+ 112 15101
spec 5315 15101 5316
+ 15303 148
* 127 51
+ 20791 146
= 20792 1
+ 112 148
+ 127 146
= 20795 128
refl 20794
law 20797
subst 20796 148 15101 15846 20798
= 20792 17608
spec 53 112 2982
refl 20790
law 20802
subst 20800 15303 112 20801 20803
subst 20793 20794 20788 20799 20804
* 127 356
+ 20791 14975
= 20806 20807
spec 17376 51 17377
spec 20808 5 20809
subst 20787 20790 20788 20805 20810
subst 20787 20788 20762 20789 20811
refl 20784
law 20813
subst 20786 20778 20762 20812 20814
+ 1 20781
= 20782 20816
= 20780 1
+ 52 64
+ 14485 9461
+ 1 9461
= 20820 20821
refl 20819
law 20823
subst 20822 52 1 9084 20824
spec 14553 5 14554
subst 20818 20819 20770 20825 20826
refl 20779
law 20828
subst 20817 20777 20770 20827 20829
subst 20783 20784 20771 20815 20830
* 20767 1
+ 59 14975
= 20832 20833
spec 79 112 14564
spec 20834 14652 20835
subst 20769 20779 20771 20831 20836
subst 20769 20771 20764 20776 20837
* 5400 6
* 20767 168
= 20840 20832
refl 20839
law 20842
subst 20841 6 14652 17055 20843
spec 5315 1 5316
subst 20757 113 5400 20845 20759
subst 20740 20839 20766 20844 20846
subst 20740 20766 20764 20838 20847
subst 20765 20738 20764 20848 20759
+ 20762 20770
+ 15124 127
+ 20851 17298
= 20852 1
+ 64 112
+ 1 20854
+ 15101 20855
+ 9461 127
+ 5 20857
+ 15124 20858
= 20859 1
+ 15101 20854
+ 1 20861
+ 15124 20857
+ 5 20863
= 20864 8
+ 15124 15142
+ 9461 16469
= 20866 20867
spec 17500 64 17501
spec 20868 112 20869
refl 20862
law 20871
subst 20865 20861 20763 20870 20872
spec 17500 1 17501
spec 16471 20854 20874
subst 20860 20862 20764 20873 20875
+ 112 20770
+ 15101 20877
+ 127 17298
+ 15124 20879
= 20880 16469
= 20879 1
+ 112 64
+ 1 20883
+ 127 9461
+ 5 20885
= 20886 8
spec 5315 64 5316
refl 20884
law 20889
subst 20887 20883 20854 20888 20890
spec 5291 64 5326
subst 20882 20884 20855 20891 20892
refl 20878
law 20894
subst 20881 20877 20855 20893 20895
+ 20851 1
+ 15124 128
= 20897 20898
+ 15229 5
+ 20900 1
= 20901 17496
all 20902
spec 23 15101 2982
spec 20903 112 20904
spec 20899 20770 20905
subst 20853 20878 20856 20896 20906
subst 20853 20856 20764 20876 20907
+ 20762 18265
+ 20851 19011
= 20910 20897
= 19011 1
= 19011 59
subst 20913 6 14652 17055 20714
subst 20912 20777 20770 20827 20914
refl 20909
law 20916
subst 20911 18265 20770 20915 20917
= 20736 20723
= 20735 1
= 20735 14975
subst 20921 6 14652 17055 20753
subst 20920 20778 20762 20812 20922
refl 20720
law 20924
subst 20919 20660 20762 20923 20925
subst 20737 20909 20850 20918 20926
subst 20737 20850 20764 20908 20927
subst 20737 20764 20738 20849 20928
subst 20737 20738 20721 20761 20929
mp 20722 20734 20930
mp 20694 20719 20931
mp 9360 2982 20932
intro 20933
gen 20934
mp 116 2982 20935
intro 20936
dne 20937
intro 20938
intro 20939
gen 20940
gen 20941
gen 20942
mp 227 20693 20943
intro 20944
+ 5 193
= 20946 0
= 193 0
imp 20947 20948
imp 217 20949
all 20950
= 17071 0
= 0 0
imp 20952 20953
ind 217
refl 0
law 20956
intro 20957
mp 20954 20955 20958
= 9 0
nz 8
law 20961
= 602 1
+ 17 6
= 1 20964
addS 5 1
law 20966
refl 20946
law 20968
subst 20965 20946 9 20967 20969
subst 20963 20946 0 2982 20970
mp 20960 20962 20971
intro 20972
dne 20973
intro 20974
intro 20975
gen 20976
mp 20951 20959 20977
gen 20978
mp 219 20945 20979
intro 20980
spec 11263 1 11264
spec 7863 5 20982
spec 12133 1 12134
mp 108 20984 2982
mp 187 20985 2982
mp 186 20983 20986
mp 204 20987 2982
mp 13175 13176 20988
intro 20989
dne 20990
intro 20991
intro 20992
gen 20993
gen 20994
mp 215 20981 20995
intro 20996
mp 192 18580 2982
spec 1836 1 2982
+ 238 5
= 21000 1
= 1 133
refl 135
law 21003
subst 21002 135 17 2982 21004
subst 10916 17 135 21005 10924
= 21000 128
+ 51 5400
+ 112 193
+ 127 6
= 1 21010
= 21010 1
+ 112 356
+ 127 14652
= 21014 1
+ 51 113
+ 51 5335
= 21017 356
refl 21016
law 21019
subst 21018 113 5400 20845 21020
+ 127 356
+ 51 128
= 21022 21023
spec 5324 51 5325
spec 21024 1 21025
subst 21015 21016 21008 21021 21026
= 21010 128
refl 21009
law 21029
subst 21028 193 356 17085 21030
subst 21012 21013 21008 21027 21031
subst 21011 21009 21008 21032 21030
+ 15258 1
+ 14633 5
= 21035 1
+ 14633 1
= 21037 21023
spec 16484 112 16485
spec 21038 1 21039
subst 21036 21016 21008 21021 21040
= 21000 13
refl 372
law 21043
subst 21042 261 15258 15483 21044
subst 21001 21034 21008 21041 21045
subst 21001 21008 21009 21033 21046
subst 21007 193 5 17819 21047
subst 21001 135 17 21006 21048
mp 1801 20999 21049
intro 21050
mp 1838 2982 21051
intro 21052
gen 21053
mp 196 20998 21054
intro 21055
dne 21056
mp 1804 2982 21057
intro 21058
= 112 113
= 1 15469
refl 17041
law 21062
subst 21061 17041 17 17446 21063
subst 21060 0 1 18583 21064
subst 2385 25 5 2982 21065
mp 37 2982 21066
intro 21067
dne 21068
mp 1804 2982 21069
intro 21070
mp 192 21059 21071
intro 21072
dne 21073
mp 1804 2982 21074
intro 21075
gen 21076
mp 107 2982 21077
intro 21078
dne 21079
intro 21080
intro 21081
gen 21082
gen 21083
mp 211 20997 21084
intro 21085
= 8 168
imp 21087 89
all 21088
imp 21089 89
imp 1021 21090
all 21091
imp 206 21092
all 21093
imp 97 89
imp 21095 18941
all 21096
ind 206
mp 97 2982 16087
intro 21099
dne 21100
intro 21101
gen 21102
mp 21097 21098 21103
= 25 261
imp 21105 89
all 21106
imp 21107 89
spec 175 1 2982
spec 174 17 21109
spec 20655 1 2982
= 239 6
imp 21112 89
all 21113
imp 21114 89
imp 1335 21115
spec 175 17 2982
spec 21116 1 21117
mp 121 21118 2982
subst 11260 193 5 17819 21119
mp 1804 2982 21120
intro 21121
mp 1099 21111 21122
mp 1091 21110 21123
subst 18998 193 5 17819 21124
mp 21108 2982 21125
intro 21126
gen 21127
mp 196 20998 21128
intro 21129
dne 21130
mp 21090 2982 21131
intro 21132
spec 97 6 2982
subst 18925 0 1 18583 21134
mp 21090 2982 21135
intro 21136
mp 192 21133 21137
intro 21138
dne 21139
intro 21140
gen 21141
intro 21142
gen 21143
mp 21094 21104 21144
mp 207 21086 21145
intro 21146
imp 20948 89
= 6 193
imp 21149 89
all 21150
imp 21151 89
imp 21148 21152
imp 198 21153
all 21154
imp 20953 89
= 0 193
imp 21157 89
all 21158
imp 21159 89
imp 21156 21160
ind 198
mp 20953 2982 20957
intro 21163
dne 21164
intro 21165
mp 21161 21162 21166
= 193 193
spec 21150 1 2982
refl 193
law 21170
mp 21168 21169 21171
intro 21172
intro 21173
intro 21174
gen 21175
mp 21155 21167 21176
mp 199 21147 21177
intro 21178
mp 186 20983 2982
spec 110 1 2982
spec 109 5 21181
subst 2966 5 1 2982 2987
mp 2990 21182 21183
mp 204 21180 21184
mp 13175 13176 21185
intro 21186
intro 21187
gen 21188
gen 21189
mp 190 21179 21190
intro 21191
nz 1
law 21193
= 20946 17039
+ 1 6
= 21196 17071
= 6 0
imp 21197 21198
+ 1 168
= 21200 13
= 168 5
imp 21201 21202
all 21203
spec 46 193 2982
spec 21204 0 21205
spec 21199 5 21206
= 20964 1
= 1 17041
refl 17039
law 21210
subst 21209 17039 5 17045 21211
subst 17017 5 17039 21212 2982
+ 17 14652
= 21214 1
+ 17 356
= 21216 17027
spec 5366 51 5367
spec 21217 1 21218
subst 21215 15947 17014 17025 21219
= 20964 25
subst 21221 193 356 17085 20969
subst 21208 15946 17014 21220 21222
subst 21208 17014 7 17060 21223
subst 21208 7 17039 21213 21224
mp 21195 21207 21225
mp 20948 21194 21226
mp 89 2982 21227
intro 21228
gen 21229
mp 179 2982 21230
intro 21231
dne 21232
intro 21233
gen 21234
mp 182 21192 21235
intro 21236
spec 19282 1 2982
+ 261 5
= 21239 193
= 1 135
refl 25
law 21242
subst 21241 25 5 2982 21243
subst 2966 5 25 21244 2987
= 21239 1
+ 51 42
s 25
s 135
= 1 21249
= 21249 1
+ 42 51
+ 5274 51
= 21253 1
+ 1 17018
spec 15948 17 15950
+ 1 17036
+ 5 15465
= 21258 8
refl 21257
law 21260
subst 21259 17036 17018 17441 21261
+ 5274 1
= 21263 5300
spec 22 17 14435
spec 21264 51 21265
subst 21254 21257 21255 21262 21266
subst 21254 21255 21247 21256 21267
s 42
= 1 21253
+ 42 0
s 21271
+ 5274 0
s 21273
= 21274 193
add0 42
law 21276
refl 21272
law 21278
subst 21275 21271 42 21277 21279
addS 42 0
law 21281
subst 21254 21272 21269 21280 21282
refl 21252
law 21284
subst 21270 21252 21269 21283 21285
= 21249 193
refl 21248
law 21288
subst 21287 25 42 5403 21289
subst 21251 21269 21252 21286 21290
subst 21251 21252 21247 21268 21291
subst 21250 21248 21247 21292 21289
+ 15258 5
= 21294 1
+ 51 135
= 21296 356
refl 17027
law 21298
subst 21297 25 42 5403 21299
= 21034 21016
spec 16484 17 16485
spec 21301 1 21302
subst 21295 17027 21247 21300 21303
= 21239 13
refl 169
law 21306
subst 21305 168 17018 17456 21307
subst 21246 17026 21247 21304 21308
subst 21246 21247 21248 21293 21309
subst 21240 25 5 21245 21310
mp 170 21238 21311
intro 21312
mp 19284 2982 21313
intro 21314
gen 21315
mp 107 2982 21316
intro 21317
dne 21318
intro 21319
gen 21320
gen 21321
mp 176 21237 21322
intro 21323
spec 130 1 2982
+ 113 5
= 21326 18
= 5336 113
= 5335 112
imp 21328 21329
= 12634 8
= 12633 5
imp 21331 21332
all 21333
spec 40 113 2982
spec 21334 17 21335
spec 21330 5 21336
+ 5335 17
= 21338 1
+ 133 5
= 1 21340
= 21340 1
+ 5277 5
= 21343 1
+ 5 5400
spec 32 112 5368
+ 17 5335
= 21347 25
refl 5300
law 21349
subst 21348 113 5400 20845 21350
spec 5389 1 5393
subst 21344 5300 21345 21351 21352
subst 21344 21345 5275 21346 21353
= 21340 13
refl 159
law 21356
subst 21355 135 5274 5317 21357
subst 21342 21263 5275 21354 21358
subst 21341 159 5275 21359 21357
+ 5400 5
+ 20767 17
= 21362 1
+ 20767 1
= 21364 5290
spec 22 112 14435
spec 21365 5 21366
subst 21363 5311 5275 5320 21367
= 21338 42
refl 21326
law 21370
subst 21369 113 5400 20845 21371
subst 21339 21361 5275 21368 21372
subst 21339 5275 159 21360 21373
subst 21339 159 18 2982 21374
mp 21327 21337 21375
mp 114 21325 21376
intro 21377
mp 132 2982 21378
intro 21379
gen 21380
mp 162 2982 21381
intro 21382
dne 21383
intro 21384
gen 21385
gen 21386
gen 21387
mp 167 21324 21388
intro 21389
* 240 112
+ 21391 1
= 21392 146
imp 21393 89
all 21394
imp 21395 89
* 525 127
+ 21397 1
= 21398 21391
imp 21399 89
all 21400
imp 21401 89
+ 15101 14975
+ 21391 21403
= 21404 146
spec 21400 21403 2982
+ 15124 64
+ 21397 21407
= 21408 9495
= 1 14288
refl 1251
law 21411
subst 21410 1251 127 2982 21412
subst 6179 127 1251 21413 6980
* 14288 5
+ 15124 21415
+ 21397 21416
* 14288 1
= 21417 21418
= 1 5335
refl 113
law 21421
subst 21420 113 17 2982 21422
subst 10916 17 113 21423 10924
= 21417 1
+ 15101 15229
+ 10415 21426
+ 64 21427
* 1251 113
* 14288 5335
= 1 21430
= 21430 1
+ 5 240
* 21433 5400
+ 17 525
* 21435 20767
= 21436 1
+ 64 15101
+ 10415 15229
+ 21438 21439
+ 9461 15124
* 127 525
+ 10135 21442
+ 21441 21443
= 21444 1
+ 15101 21439
+ 64 21446
+ 15124 21443
+ 9461 21448
= 21449 15142
+ 15124 14367
+ 10135 16469
= 21451 21452
spec 17500 10415 17501
spec 21453 15229 21454
refl 21447
law 21456
subst 21450 21446 21427 21455 21457
+ 21441 1
= 21459 20867
spec 15249 15101 15250
spec 21460 21439 21461
subst 21445 21447 21428 21458 21462
* 5 5400
* 240 5400
+ 21464 21465
* 17 20767
* 525 20767
+ 21467 21468
= 21469 1
+ 21438 21465
+ 21441 21468
= 21472 21459
= 21468 1
+ 14649 21391
+ 10143 21397
= 21476 1
+ 10415 21391
+ 10135 21397
= 21479 14367
spec 9472 112 9473
refl 21478
law 21482
subst 21480 21391 15229 21481 21483
+ 1 21397
= 21476 21485
refl 21475
law 21487
subst 21486 14649 10415 14957 21488
subst 21477 21478 21439 21484 21489
* 525 8
+ 10143 9445
= 21491 21492
* 405 8
+ 9505 9444
= 21494 21495
all 21496
spec 74 240 2982
spec 21497 1 21498
spec 21493 112 21499
subst 21474 21475 21439 21490 21500
refl 21471
law 21502
subst 21473 21465 21439 21501 21503
+ 1 21468
= 21469 21505
= 21467 1
+ 59 15101
+ 69 15124
= 21509 17320
refl 21508
law 21511
subst 21510 59 64 16529 21512
spec 14502 1 14503
spec 72 112 21514
subst 21507 21508 21438 21513 21515
refl 21466
law 21517
subst 21506 21464 21438 21516 21518
subst 21470 21471 21440 21504 21519
* 21435 1
+ 70 9445
= 21521 21522
* 135 1
+ 1065 59
= 21524 21525
all 21526
spec 80 5 2982
spec 21527 240 21528
spec 21523 5400 21529
subst 21437 21466 21440 21520 21530
subst 21437 21440 21428 21463 21531
* 21433 113
* 21435 5335
= 21534 21521
refl 21533
law 21536
subst 21535 113 5400 20845 21537
* 1 5335
= 21430 21539
spec 14595 5 14596
refl 21429
law 21542
subst 21540 1251 21433 21541 21543
subst 21432 21533 21434 21538 21544
subst 21432 21434 21428 21532 21545
subst 21431 21429 21428 21546 21543
+ 10415 15101
+ 64 21548
+ 15229 21549
+ 10135 15124
+ 9461 21551
+ 21442 21552
= 21553 1
+ 15229 21548
+ 64 21555
+ 21442 21551
+ 9461 21557
= 21558 15142
= 21557 1
+ 15229 15101
+ 10415 21561
+ 21442 15124
+ 10135 21563
= 21564 14367
+ 21442 1
+ 1 21442
= 21566 21567
spec 15 15229 2982
spec 21568 15101 21569
refl 21562
law 21571
subst 21565 21561 21426 21570 21572
+ 21442 14367
+ 10135 21566
= 21574 21575
* 240 405
+ 21577 8
+ 21577 1
+ 5 21579
= 21578 21580
all 21581
spec 34 15229 2982
spec 21582 10415 21583
spec 21576 15101 21584
subst 21560 21562 21427 21573 21585
refl 21556
law 21587
subst 21559 21555 21427 21586 21588
+ 21442 15142
+ 9461 21566
= 21590 21591
spec 21582 64 21583
spec 21592 21548 21593
subst 21554 21556 21428 21589 21594
* 1251 1
+ 15101 21596
+ 15229 21597
+ 21442 21416
= 21599 21566
= 21416 1
+ 64 10415
+ 15101 21602
+ 9461 10135
+ 15124 21604
= 21605 1
+ 15101 10415
+ 64 21607
+ 15124 10135
+ 9461 21609
= 21610 15142
spec 17321 10415 17322
refl 21608
law 21613
subst 21611 21607 21548 21612 21614
spec 20868 10415 20869
subst 21606 21608 21549 21615 21616
= 21416 16469
= 21415 1
* 21433 1
* 21435 5
= 21621 1
+ 59 14649
+ 69 10143
= 21624 1
+ 64 14649
+ 9461 10143
= 21627 15142
refl 21626
law 21629
subst 21628 14649 10415 14957 21630
= 21624 14961
refl 21623
law 21633
subst 21632 59 64 16529 21634
subst 21625 21626 21602 21631 21635
spec 21523 1 21529
subst 21622 21623 21602 21636 21637
= 21415 64
refl 21596
law 21640
subst 21639 1251 21433 21541 21641
subst 21619 21620 21602 21638 21642
refl 21597
law 21644
subst 21618 21596 21602 21643 21645
subst 21601 21603 21549 21617 21646
refl 21598
law 21648
subst 21600 21597 21549 21647 21649
+ 1 21416
= 21417 21651
+ 21391 21597
refl 21653
law 21654
subst 21652 21391 15229 21481 21655
subst 21425 21598 21550 21650 21656
subst 21425 21550 21428 21595 21657
subst 21425 21428 21429 21547 21658
subst 21419 113 17 21424 21659
subst 21409 1251 127 21414 21660
mp 21405 21406 21661
intro 21662
mp 21402 2982 21663
intro 21664
gen 21665
mp 116 2982 21666
intro 21667
dne 21668
mp 21396 2982 21669
intro 21670
gen 21671
mp 131 2982 21672
intro 21673
dne 21674
intro 21675
intro 21676
gen 21677
gen 21678
gen 21679
gen 21680
mp 158 21390 21681
intro 21682
+ 1719 1
= 21684 133
imp 21685 89
all 21686
imp 21687 89
+ 9261 1
= 21689 1719
imp 21690 89
all 21691
imp 21692 89
+ 1719 8
= 21694 133
spec 21691 8 2982
+ 9261 18
= 21697 5400
+ 14288 1
= 21697 21699
= 21697 1
+ 112 240
+ 5 21702
+ 1 21703
+ 1251 113
+ 14288 5335
= 1 21706
= 21706 1
+ 21433 5400
+ 21435 20767
= 21710 1
+ 1 21702
+ 5 21712
spec 32 21702 5368
+ 240 5400
+ 5 21715
+ 525 20767
+ 17 21717
= 21718 25
= 21717 1
+ 1 1719
+ 5 9261
= 21722 8
spec 14595 112 14596
refl 21721
law 21725
subst 21723 1719 21702 21724 21726
+ 525 8
+ 5 1623
= 21728 21729
+ 405 8
+ 5 7309
= 21731 21732
all 21733
spec 34 240 2982
spec 21734 1 21735
spec 21730 112 21736
subst 21720 21721 21712 21727 21737
refl 21716
law 21739
subst 21719 21715 21712 21738 21740
+ 21435 1
+ 17 1623
= 21742 21743
spec 5391 240 5392
spec 21744 5400 21745
subst 21711 21716 21713 21741 21746
subst 21711 21713 21704 21714 21747
+ 21433 113
+ 21435 5335
= 21750 21742
refl 21749
law 21752
subst 21751 113 5400 20845 21753
+ 1 5335
= 21706 21755
refl 21705
law 21757
subst 21756 1251 21433 21541 21758
subst 21708 21749 21709 21754 21759
subst 21708 21709 21704 21748 21760
subst 21707 21705 21704 21761 21758
+ 21702 13
+ 127 525
+ 21764 5271
= 21765 1
+ 1 21433
+ 112 21767
+ 5 21435
+ 127 21769
= 21770 1
+ 112 21433
+ 1 21772
+ 127 21435
+ 5 21774
= 21775 8
+ 127 25
= 21777 5388
spec 5324 5 5325
spec 21778 240 21779
refl 21773
law 21781
subst 21776 21772 21703 21780 21782
spec 5291 21433 5326
subst 21771 21773 21704 21783 21784
+ 240 13
+ 112 21786
+ 525 5271
+ 127 21788
= 21789 128
= 21788 1
+ 1 1251
+ 5 14288
= 21793 8
refl 21792
law 21795
subst 21794 1251 21433 21541 21796
spec 21730 5 21736
subst 21791 21792 21767 21797 21798
refl 21787
law 21800
subst 21790 21786 21767 21799 21801
+ 21764 1
+ 127 1623
= 21803 21804
+ 1251 1
= 21806 5321
all 21807
spec 23 112 2982
spec 21808 240 21809
spec 21805 13 21810
subst 21766 21787 21768 21802 21811
subst 21766 21768 21704 21785 21812
+ 21702 8
+ 21764 18
= 21815 21803
refl 21814
law 21817
subst 21816 8 13 5349 21818
= 21697 5238
refl 21694
law 21821
subst 21820 1719 21702 21724 21822
subst 21701 21814 21763 21819 21823
subst 21701 21763 21704 21813 21824
subst 21701 21704 21705 21762 21825
subst 21700 113 17 21424 21826
subst 21698 1251 127 21414 21827
mp 21695 21696 21828
intro 21829
mp 21693 2982 21830
intro 21831
gen 21832
mp 116 2982 21833
intro 21834
dne 21835
mp 21688 2982 21836
intro 21837
gen 21838
mp 131 2982 21839
intro 21840
dne 21841
intro 21842
intro 21843
gen 21844
gen 21845
gen 21846
gen 21847
mp 145 21683 21848
intro 21849
= 5289 17
spec 19197 8 2982
+ 240 18
= 21853 1
= 21853 13
= 1 12633
subst 21856 5335 112 2982 12762
refl 112
law 21858
subst 16270 112 5335 21857 21859
+ 1 20767
+ 12633 5
= 1 21862
= 21862 1
+ 12935 5
= 21865 1
+ 5 5314
spec 32 127 5368
+ 17 1251
= 21869 25
spec 14665 1 14666
refl 5290
law 21872
subst 21870 128 5314 21871 21873
+ 12935 1
+ 17 769
= 21875 21876
spec 5391 127 5392
spec 21877 1 21878
subst 21866 5290 21867 21874 21879
subst 21866 21867 21861 21868 21880
= 21862 13
spec 14665 5 14666
refl 5336
law 21884
subst 21882 5335 20767 21883 21885
subst 21864 21364 21861 21881 21886
subst 21863 5336 21861 21887 21885
+ 127 13
+ 240 5271
= 21890 1
+ 5 12633
= 21892 8
refl 21755
law 21894
subst 21893 5335 20767 21883 21895
all 21730
spec 34 127 2982
spec 21897 1 21898
spec 5323 5 21899
subst 21891 21755 21861 21896 21900
= 21853 769
refl 5289
law 21903
subst 21902 8 13 5349 21904
subst 21854 21889 21861 21901 21905
subst 21854 21861 5336 21888 21906
subst 21855 5335 112 21860 21907
subst 21854 113 17 21424 21908
mp 21851 21852 21909
intro 21910
mp 19199 2982 21911
intro 21912
gen 21913
mp 116 2982 21914
intro 21915
dne 21916
mp 13961 2982 21917
intro 21918
gen 21919
mp 116 2982 21920
intro 21921
dne 21922
intro 21923
intro 21924
gen 21925
gen 21926
gen 21927
mp 126 21850 21928
intro 21929
= 17039 1
spec 106 0 2982
= 17041 1
subst 21933 5 1 2982 17045
mp 21931 21932 21934
intro 21935
intro 21936
gen 21937
gen 21938
mp 111 21930 21939
intro 21940
= 17066 193
spec 100 51 2982
= 1 6
subst 21944 193 356 17085 21171
subst 17070 356 193 21945 17068
mp 21942 21943 21946
intro 21947
gen 21948
mp 103 21941 21949
intro 21950
spec 95 1 2982
spec 3 1 2982
mp 3 21952 21953
intro 21954
gen 21955
mp 98 21951 21956
intro 21957
= 17071 1
spec 90 0 2982
mp 21959 21960 17075
intro 21961
gen 21962
mp 93 21958 21963
intro 21964
* 69 193
* 17 221
= 21966 21967
imp 84 21968
all 21969
* 59 0
* 1 0
* 5 21972
= 21971 21973
ind 84
* 69 0
= 21976 1
* 5 0
* 17 0
= 21979 70
= 1 21978
mul0 1
law 21982
refl 21972
law 21984
subst 21981 21972 0 21983 21985
refl 21978
law 21987
subst 21980 0 21972 21986 21988
= 1 21979
mul0 5
law 21991
subst 21990 21978 0 21992 21988
subst 9373 21978 21973 21989 21993
mul0 59
law 21995
subst 21977 0 21973 21994 21996
mp 21974 21975 21997
* 1144 6
= 21999 1
+ 82 69
* 1144 5
+ 22002 1144
= 22003 1
+ 83 69
+ 17742 1144
= 22006 1
+ 59 5
* 17 22008
+ 69 17
* 112 22010
= 22011 1065
= 1 20741
mulS 5 1
law 22014
refl 221
law 22016
subst 22013 221 22008 22015 22017
refl 22009
law 22019
subst 22012 22008 221 22018 22020
= 1 22011
+ 69 1
* 112 22023
+ 17742 1065
= 22024 22025
spec 15317 59 15318
spec 22026 5 22027
subst 22022 22009 22005 22028 22020
subst 22007 22009 21967 22021 22029
= 22003 16823
refl 22001
law 22032
subst 22031 82 83 2982 22033
subst 22004 22005 21967 22030 22034
mulS 69 1
law 22036
subst 22000 22001 21967 22035 22037
intro 22038
gen 22039
mp 21970 21998 22040
gen 22041
gen 22042
mp 87 21965 22043
intro 22044
* 3828 5
= 22046 1
* 1 18
* 5 3828
= 22049 1
+ 16437 64
+ 15101 9461
= 22052 1
+ 70 64
+ 148 9461
+ 148 1
= 22055 22056
spec 66 1 2982
spec 65 5 22058
refl 22054
law 22060
subst 22057 64 59 22059 22061
= 22052 20821
spec 65 17 22058
refl 22051
law 22065
subst 22063 16437 70 22064 22066
subst 22053 22054 77 22062 22067
* 5 113
+ 15101 59
= 22069 22070
spec 73 17 14539
spec 22071 5 22072
subst 22050 22051 77 22068 22073
* 3828 1
* 1 3828
= 22075 22076
spec 66 18 2982
spec 22077 1 22078
subst 22047 22048 77 22074 22079
gen 22080
gen 22081
gen 22082
mp 81 22045 22083
intro 22084
* 17 20946
+ 69 220
= 22086 22087
imp 72 22088
all 22089
* 5 17071
+ 59 21978
= 22091 22092
ind 72
* 17 17039
= 22095 1
= 69 1
+ 59 0
+ 69 0
= 22099 22023
refl 22098
law 22101
subst 22100 0 21978 21993 22102
= 1 22099
add0 59
law 22105
subst 22104 22098 59 22106 22102
subst 22097 22098 22092 22103 22107
= 22095 70
refl 22091
law 22110
subst 22109 17071 1 17075 22111
subst 22096 59 22092 22108 22112
mp 22093 22094 22113
* 112 20964
= 22115 1
* 17 9
* 112 602
= 22118 1
+ 68 17
* 112 18
+ 22121 112
= 22122 1
+ 71 17
+ 1144 148
+ 22125 112
= 22126 1
+ 70 17
+ 69 22128
+ 148 112
+ 1144 22130
+ 1144 1
= 22131 22132
mulS 17 1
law 22134
subst 20661 220 22128 22135 20663
refl 22129
law 22137
subst 22133 22128 220 22136 22138
+ 22125 1
+ 1144 22056
= 22140 22141
+ 10323 5
+ 22143 1
+ 10323 8
= 22144 22145
all 22146
spec 23 69 2982
spec 22147 70 22148
spec 22142 17 22149
subst 22127 22129 22087 22139 22150
= 22122 5400
refl 22120
law 22153
subst 22152 68 71 2982 22154
subst 22123 22124 22087 22151 22155
mulS 17 8
law 22157
subst 22119 22120 22087 22156 22158
= 22115 1065
refl 22086
law 22161
subst 22160 20946 9 20967 22162
subst 22116 22117 22087 22159 22163
intro 22164
gen 22165
mp 22090 22114 22166
gen 22167
gen 22168
mp 75 22085 22169
intro 22170
= 221 18604
imp 65 22172
all 22173
= 21972 48
ind 65
= 21978 1
* 0 5
= 1 22178
spec 49 1 2982
refl 48
law 22181
subst 22179 48 0 22180 22182
subst 22177 0 48 22183 21983
mp 22175 22176 22184
= 20741 1
= 22010 1
+ 64 5
= 1 12149
spec 62 1 2982
spec 61 5 22190
refl 18604
law 22192
subst 22189 18604 22188 22191 22193
= 22010 42
refl 22008
law 22196
subst 22195 59 64 2982 22197
subst 22187 22188 18604 22194 22198
subst 22186 22008 18604 22199 22015
intro 22200
gen 22201
mp 22174 22185 22202
gen 22203
mp 67 22171 22204
intro 22205
* 6 193
+ 221 193
= 22207 22208
imp 61 22209
all 22210
+ 21972 0
= 18745 22212
ind 61
= 18749 1
+ 21978 0
= 1 22216
add0 21972
law 22218
refl 22212
law 22220
subst 22217 22212 21972 22219 22221
subst 9373 21972 22212 22222 21986
subst 22215 0 22212 22223 18753
mp 22213 22214 22224
* 168 6
= 22226 1
+ 428 168
= 22228 1
+ 60 6
+ 69 5
+ 22231 168
= 22232 1
+ 60 5
s 22234
+ 22231 17
s 22236
= 22237 1
+ 22008 1
s 22239
+ 22010 5
s 22241
= 22242 1
+ 22008 193
+ 22010 6
= 22245 21196
refl 22244
law 22247
subst 22246 22008 221 22018 22248
= 1 22245
addS 22008 1
law 22251
subst 22250 22244 22240 22252 22248
subst 22243 22244 22208 22249 22253
= 22237 193
+ 22231 1
+ 22023 5
= 22256 22257
+ 1234 1
+ 22132 5
= 22259 22260
all 22261
spec 29 59 2982
spec 22262 1 22263
spec 22258 5 22264
refl 22235
law 22266
subst 22255 22234 22239 22265 22267
subst 22238 22240 22208 22254 22268
addS 60 5
law 22270
subst 22233 22235 22208 22269 22271
= 22228 21200
subst 22273 58 60 2982 18876
subst 22229 22230 22208 22272 22274
mulS 6 1
law 22276
subst 22227 18874 22208 22275 22277
intro 22278
gen 22279
mp 22211 22225 22280
gen 22281
mp 63 22206 22282
intro 22283
* 51 193
= 22285 193
imp 56 22286
all 22287
* 51 0
= 22289 0
ind 56
mul0 51
law 22292
mp 22290 22291 22293
* 51 6
= 22295 1
+ 55 51
+ 357 51
= 22298 1
+ 55 0
s 22300
+ 357 0
s 22302
= 22303 1
s 55
= 358 193
refl 22305
law 22307
subst 22306 55 1 2982 22308
= 22303 193
add0 55
law 22311
refl 22301
law 22313
subst 22310 22300 55 22312 22314
subst 22304 22305 193 22309 22315
addS 55 0
law 22317
subst 22299 22301 193 22316 22318
mulS 51 1
law 22320
subst 22296 22297 193 22319 22321
intro 22322
gen 22323
mp 22288 22294 22324
mp 57 22284 22325
intro 22326
= 14485 1
+ 21972 1
+ 21978 5
= 22330 1
= 22330 13
refl 22329
law 22333
subst 22332 21972 0 21983 22334
subst 22331 2 1 21953 22335
mulS 1 0
law 22337
subst 22328 22329 1 22336 22338
gen 22339
mp 54 22327 22340
intro 22341
* 0 193
= 22343 0
imp 49 22344
all 22345
* 0 0
= 22347 0
ind 49
mul0 0
law 22350
mp 22348 22349 22351
* 0 6
= 22353 1
+ 48 0
+ 22178 0
= 22356 1
add0 48
law 22358
subst 22357 48 0 2982 22359
mulS 0 1
law 22361
subst 22354 22355 0 22360 22362
intro 22363
gen 22364
mp 22346 22352 22365
mp 50 22342 22366
intro 22367
= 113 25
imp 22369 9360
= 128 8
imp 22371 20674
all 22372
spec 40 17 2982
spec 22373 5 22374
spec 22370 1 22375
= 135 1
= 5274 1
spec 14 5 17067
subst 22378 13 8 22379 2982
subst 22377 42 8 22380 5403
mp 36 22376 22381
intro 22382
gen 22383
gen 22384
gen 22385
mp 47 22368 22386
intro 22387
+ 17 193
= 22389 20946
imp 22390 37
imp 38 22391
all 22392
= 17039 17071
imp 22394 104
ind 38
subst 21933 17071 1 17075 2982
subst 2430 17039 1 22397 21212
intro 22398
mp 22395 22396 22399
= 21248 9
inj 25 8
law 22402
+ 112 6
= 22404 1
subst 22405 20946 9 20967 2982
= 1 22404
addS 17 1
law 22408
refl 22389
law 22410
subst 22407 22389 21248 22409 22411
subst 21251 22389 9 22406 22412
mp 22401 22403 22413
mp 36 2982 22414
intro 22415
intro 22416
gen 22417
mp 22393 22400 22418
gen 22419
gen 22420
mp 41 22388 22421
intro 22422
+ 112 18
= 22424 1
+ 3828 5
= 22426 1
+ 5271 1
+ 5263 1
= 22429 5287
spec 5391 17 5392
spec 22430 1 22431
= 22426 13
spec 5401 5 5402
refl 19
law 22435
subst 22433 18 5271 22434 22436
subst 22427 22428 31 22432 22437
= 1 22426
+ 3828 1
= 22440 5286
spec 5338 5 5339
spec 22441 1 22442
subst 22439 19 20 22443 22436
subst 22425 19 31 22438 22444
gen 22445
gen 22446
gen 22447
mp 35 22423 22448
intro 22449
+ 17 13
+ 135 17
= 1 22452
spec 5338 1 5339
spec 5390 5 22454
refl 26
law 22456
subst 22453 26 22451 22455 22457
= 22424 113
refl 20
law 22460
subst 22459 8 13 5349 22461
subst 22425 22451 26 22458 22462
subst 22427 20 26 22463 22443
gen 22464
gen 22465
gen 22466
mp 30 22450 22467
intro 22468
+ 18 193
+ 17 20946
= 22470 22471
imp 21 22472
all 22473
+ 8 0
+ 5 17071
= 22475 22476
ind 21
+ 18 0
= 22479 1
= 18 25
= 1 17039
refl 17071
law 22483
subst 22482 17071 1 17075 22484
subst 22481 1 17071 22485 5257
add0 8
law 22487
subst 22480 8 22476 22486 22488
mp 22477 22478 22489
+ 3828 6
= 22491 1
s 19
s 22426
= 22494 1
s 20
s 22424
= 22497 1
+ 17 9
+ 112 602
= 22500 113
refl 22499
law 22502
subst 22501 9 20946 20970 22503
= 1 22500
addS 17 8
law 22506
subst 22505 22499 22496 22507 22503
subst 22498 22499 22471 22504 22508
= 22494 193
refl 22493
law 22511
subst 22510 19 20 2982 22512
subst 22495 22496 22471 22509 22513
addS 18 1
law 22515
subst 22492 22493 22471 22514 22516
intro 22517
gen 22518
mp 22474 22490 22519
gen 22520
gen 22521
mp 24 22469 22522
intro 22523
= 20946 17009
imp 14 22525
all 22526
= 17071 2
ind 14
= 1 8842
refl 2
law 22531
subst 22530 2 1 21953 22532
subst 21931 1 2 22533 17075
mp 22528 22529 22534
s 13
= 1 17012
spec 11 1 2982
spec 10 5 22538
subst 22537 17009 22536 22539 17087
= 602 193
refl 9
law 22542
subst 22541 8 13 2982 22543
subst 20963 22536 17009 22540 22544
subst 21208 9 17009 22545 20967
intro 22546
gen 22547
mp 22527 22535 22548
gen 22549
mp 16 22524 22550
intro 22551
+ 6 193
s 20946
= 22553 22554
imp 10 22555
all 22556
+ 193 0
= 22558 17072
ind 10
+ 6 0
= 22561 1
subst 21149 1 17071 22485 21171
add0 193
law 22564
subst 22562 193 17072 22563 22565
mp 22559 22560 22566
+ 168 6
= 22568 1
s 7
s 17015
= 22571 1
s 9
s 602
= 22574 193
refl 22573
law 22576
subst 22575 9 20946 20970 22577
= 22571 193
refl 22570
law 22580
subst 22579 7 9 2982 22581
subst 22572 22573 22554 22578 22582
addS 6 1
law 22584
subst 22569 22570 22554 22583 22585
intro 22586
gen 22587
mp 22557 22567 22588
gen 22589
mp 12 22552 22590
intro 22591
+ 0 193
= 22593 193
imp 3 22594
all 22595
= 8730 0
ind 3
mp 22597 22598 8735
+ 0 6
= 22600 1
s 2
s 8842
= 22603 193
refl 22602
law 22605
subst 22604 2 1 2982 22606
addS 0 1
law 22608
subst 22601 22602 193 22607 22609
intro 22610
gen 22611
mp 22596 22599 22612
mp 4 22592 22613"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n0)) + n6) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((Nat.succ n1) + n6) = (Nat.succ n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → (n2 = n5)) → (((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → False) → (n2 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((Nat.succ n1) + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → (n3 = n5)) → (((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → False) → (n3 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, ((n1 = (n6 + n6)) → False)) → False) → False) → (n4 = n5)) → ((((∀ n6 : Nat, ((n1 = (n6 + n6)) → False)) → False) → (n4 = 0)) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n0)) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = (Nat.succ n0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = (Nat.succ n0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = n10)) → (((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = n10)) → (((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = n10)) → ((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (Nat.succ n0)) + n6) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → (n2 = n5)) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → False) → (n2 = 0))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((Nat.succ n1) + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → (n3 = n5)) ∧ (((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → False) → (n3 = 0))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ ((((∃ n6 : Nat, (n1 = (n6 + n6))) → False) → (n4 = n5)) ∧ ((∃ n6 : Nat, (n1 = (n6 + n6))) → (n4 = 0))))) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ n0)) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = (Nat.succ n0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = (Nat.succ n0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = n10)) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = n10)) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ ((((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = n10)) ∧ ((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n2 = (n3 + n4))))))))))) :=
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
