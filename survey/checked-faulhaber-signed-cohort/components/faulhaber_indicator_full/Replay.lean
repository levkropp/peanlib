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
v n5
s 25
s 26
* 27 4
s 28
= 24 29
imp 30 8
all 31
imp 32 8
* 2 29
+ 34 22
= 12 35
imp 36 8
all 37
imp 38 8
imp 39 8
imp 33 40
imp 41 8
s 4
+ 43 2
v n6
s 45
= 44 46
imp 47 8
all 48
imp 49 8
s 12
+ 51 2
v n4
* 23 53
s 54
= 52 55
imp 56 8
all 57
imp 58 8
* 2 55
+ 60 12
= 25 61
imp 62 8
all 63
imp 64 8
imp 65 8
imp 59 66
imp 67 8
v n7
= 12 69
= 2 45
imp 70 71
imp 70 8
= 2 0
imp 73 74
imp 75 8
imp 72 76
imp 77 8
+ 12 4
s 79
+ 80 2
s 23
* 82 53
s 83
= 81 84
imp 85 8
all 86
imp 87 8
* 2 84
+ 89 79
= 25 90
imp 91 8
all 92
imp 93 8
imp 94 8
imp 88 95
imp 96 8
imp 97 8
imp 78 98
imp 99 8
imp 100 8
imp 68 101
imp 102 8
imp 103 8
all 104
imp 105 8
imp 106 8
all 107
imp 108 8
imp 50 109
all 110
imp 111 8
imp 42 112
imp 113 8
imp 114 8
imp 21 115
imp 116 8
imp 117 8
all 118
imp 119 8
imp 120 8
all 121
imp 122 8
= 2 4
imp 123 124
all 125
all 126
all 127"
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
= 147 5
imp 161 76
all 162
imp 163 76
imp 91 76
imp 164 165
all 166
all 167
= 1 0
imp 169 76
s 1
= 5 171
imp 172 76
all 173
imp 174 76
imp 170 175
all 176
imp 95 76
= 8 17
imp 179 76
all 180
imp 181 76
imp 178 182
all 183
all 184
imp 165 164
imp 95 186
all 187
all 188
imp 182 91
imp 95 190
all 191
all 192
= 7 17
imp 194 76
all 195
imp 196 76
imp 178 197
all 198
all 199
s 114
+ 201 1
v n5
s 203
= 202 204
imp 205 76
all 206
imp 207 76
* 201 5
+ 209 99
= 210 203
* 201 1
+ 212 17
= 213 203
imp 214 182
imp 211 215
imp 208 216
all 217
all 218
all 219
all 220
all 221
all 222
s 99
= 147 224
imp 225 76
all 226
imp 227 76
* 224 1
+ 229 17
= 230 114
imp 231 76
all 232
imp 233 76
imp 234 76
imp 228 235
imp 236 76
= 7 224
imp 238 76
all 239
imp 240 76
+ 229 5
= 242 114
imp 243 76
all 244
imp 245 76
imp 246 76
imp 241 247
imp 248 76
imp 249 91
imp 237 250
all 251
all 252
all 253
all 254
* 146 99
s 256
= 7 257
imp 258 76
all 259
imp 260 76
* 1 257
+ 262 5
= 114 263
imp 264 76
all 265
imp 266 76
imp 267 76
imp 261 268
imp 269 76
* 257 1
+ 271 5
= 272 114
imp 273 76
all 274
imp 275 76
imp 276 76
imp 261 277
imp 278 76
imp 270 279
all 280
all 281
all 282
all 283
* 224 114
s 285
= 147 286
imp 287 76
all 288
imp 289 76
* 1 286
+ 291 17
= 203 292
imp 293 76
all 294
imp 295 76
imp 296 76
imp 290 297
imp 298 76
= 7 286
imp 300 76
all 301
imp 302 76
+ 291 5
= 203 304
imp 305 76
all 306
imp 307 76
imp 308 76
imp 303 309
imp 310 76
imp 311 91
imp 299 312
all 313
all 314
all 315
all 316
all 317
s 0
+ 319 1
* 319 5
s 321
= 320 322
imp 323 76
all 324
imp 325 76
* 1 322
+ 327 0
= 17 328
imp 329 76
all 330
imp 331 76
imp 332 76
imp 326 333
imp 334 76
+ 224 1
s 201
* 337 5
s 338
= 336 339
imp 340 76
all 341
imp 342 76
* 1 339
+ 344 99
= 17 345
imp 346 76
all 347
imp 348 76
imp 349 76
imp 343 350
imp 351 76
= 7 204
imp 353 76
all 354
imp 355 76
v n8
= 17 357
v n7
= 1 359
imp 358 360
imp 358 76
imp 362 169
imp 363 76
imp 361 364
imp 365 76
s 18
+ 367 1
s 224
* 369 114
s 370
= 368 371
imp 372 76
all 373
imp 374 76
* 1 371
+ 376 18
= 203 377
imp 378 76
all 379
imp 380 76
imp 381 76
imp 375 382
imp 383 76
imp 384 76
imp 366 385
imp 386 76
imp 387 76
imp 299 388
imp 389 76
imp 390 76
all 391
imp 392 76
imp 393 76
all 394
imp 395 76
imp 356 396
all 397
imp 398 76
imp 352 399
imp 400 76
imp 401 76
imp 335 402
imp 403 76
imp 404 76
all 405
imp 406 76
imp 407 76
all 408
imp 409 76
v n6
s 411
* 412 5
s 413
= 202 414
imp 415 76
all 416
imp 417 76
* 1 414
+ 419 114
= 17 420
imp 421 76
all 422
imp 423 76
imp 424 76
imp 418 425
imp 426 76
= 7 359
imp 428 76
all 429
imp 430 76
v n10
= 17 432
v n9
= 1 434
imp 433 435
imp 433 76
imp 437 169
imp 438 76
imp 436 439
imp 440 76
imp 441 385
imp 442 76
imp 443 76
imp 299 444
imp 445 76
imp 446 76
all 447
imp 448 76
imp 449 76
all 450
imp 451 76
imp 431 452
all 453
imp 454 76
imp 427 455
imp 456 76
imp 457 76
imp 335 458
imp 459 76
imp 460 76
all 461
imp 462 76
imp 463 76
all 464
imp 465 76
= 99 203
= 1 114
imp 467 468
imp 467 76
imp 470 169
imp 471 76
imp 469 472
imp 473 76
= 17 8
imp 475 76
imp 474 476
imp 477 76
imp 478 76
imp 466 479
imp 480 76
imp 481 76
all 482
imp 483 76
imp 484 76
all 485
imp 486 76
imp 410 487
all 488
all 489
all 490
all 491
= 336 322
imp 493 76
all 494
imp 495 76
+ 327 99
= 17 497
imp 498 76
all 499
imp 500 76
imp 501 76
imp 496 502
imp 503 76
= 7 0
imp 505 76
all 506
imp 507 76
= 17 359
= 1 411
imp 509 510
imp 509 76
imp 512 169
imp 513 76
imp 511 514
imp 515 76
imp 516 385
imp 517 76
imp 518 76
imp 299 519
imp 520 76
imp 521 76
all 522
imp 523 76
imp 524 76
all 525
imp 526 76
imp 508 527
all 528
imp 529 76
imp 504 530
imp 531 76
imp 532 76
imp 335 533
imp 534 76
imp 535 76
all 536
imp 537 76
imp 538 76
all 539
imp 540 76
imp 541 169
all 542
all 543
all 544
= 8 99
imp 546 76
all 547
imp 548 76
s 209
= 336 550
imp 551 76
all 552
imp 553 76
* 1 550
+ 555 99
= 17 556
imp 557 76
all 558
imp 559 76
imp 560 76
imp 554 561
imp 562 76
= 7 203
imp 564 76
all 565
imp 566 76
imp 567 396
all 568
imp 569 76
imp 563 570
imp 571 76
imp 572 76
imp 335 573
imp 574 76
imp 575 76
all 576
imp 577 76
imp 578 76
all 579
imp 580 76
imp 581 169
all 582
imp 549 583
all 584
all 585
all 586
s 359
* 588 5
s 589
= 202 590
imp 591 76
all 592
imp 593 76
* 1 590
+ 595 114
= 17 596
imp 597 76
all 598
imp 599 76
imp 600 76
imp 594 601
imp 602 76
= 7 357
imp 604 76
all 605
imp 606 76
= 17 434
= 1 357
imp 608 609
imp 608 76
imp 611 169
imp 612 76
imp 610 613
imp 614 76
imp 615 385
imp 616 76
imp 617 76
imp 299 618
imp 619 76
imp 620 76
all 621
imp 622 76
imp 623 76
all 624
imp 625 76
imp 607 626
all 627
imp 628 76
imp 603 629
imp 630 76
imp 631 76
imp 335 632
imp 633 76
imp 634 76
all 635
imp 636 76
imp 637 76
all 638
imp 639 76
= 114 114
= 1 99
imp 641 642
imp 641 76
imp 644 169
imp 645 76
imp 643 646
imp 647 76
imp 648 476
imp 649 76
imp 650 76
imp 640 651
imp 652 76
imp 653 76
all 654
imp 655 76
imp 656 76
all 657
s 204
* 659 5
s 660
= 336 661
imp 662 76
all 663
imp 664 76
* 1 661
+ 666 99
= 17 667
imp 668 76
all 669
imp 670 76
imp 671 76
imp 665 672
imp 673 76
= 7 412
imp 675 76
all 676
imp 677 76
imp 678 527
all 679
imp 680 76
imp 674 681
imp 682 76
imp 683 76
imp 335 684
imp 685 76
imp 686 76
all 687
imp 688 76
imp 689 76
all 690
imp 691 76
s 412
* 693 5
s 694
= 336 695
imp 696 76
all 697
imp 698 76
* 1 695
+ 700 99
= 17 701
imp 702 76
all 703
imp 704 76
imp 705 76
imp 699 706
imp 707 76
= 7 588
imp 709 76
all 710
imp 711 76
imp 712 396
all 713
imp 714 76
imp 708 715
imp 716 76
imp 717 76
imp 335 718
imp 719 76
imp 720 76
all 721
imp 722 76
imp 723 76
all 724
imp 725 76
s 357
* 727 5
s 728
= 202 729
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
= 7 434
imp 743 76
all 744
imp 745 76
imp 746 452
all 747
imp 748 76
imp 742 749
imp 750 76
imp 751 76
imp 335 752
imp 753 76
imp 754 76
all 755
imp 756 76
imp 757 76
all 758
imp 759 76
= 203 203
imp 761 468
imp 761 76
imp 763 169
imp 764 76
imp 762 765
imp 766 76
imp 767 476
imp 768 76
imp 769 76
imp 760 770
imp 771 76
imp 772 76
all 773
imp 774 76
imp 775 76
all 776
imp 777 76
imp 726 778
imp 356 626
all 780
imp 781 76
imp 352 782
imp 783 76
imp 784 76
imp 335 785
imp 786 76
imp 787 76
all 788
imp 789 76
imp 790 76
all 791
imp 792 76
v n11
= 17 794
= 1 432
imp 795 796
imp 795 76
imp 798 169
imp 799 76
imp 797 800
imp 801 76
imp 802 385
imp 803 76
imp 804 76
imp 299 805
imp 806 76
imp 807 76
all 808
imp 809 76
imp 810 76
all 811
imp 812 76
imp 431 813
all 814
imp 815 76
imp 427 816
imp 817 76
imp 818 76
imp 335 819
imp 820 76
imp 821 76
all 822
imp 823 76
imp 824 76
all 825
imp 826 76
= 99 411
= 1 203
imp 828 829
imp 828 76
imp 831 169
imp 832 76
imp 830 833
imp 834 76
imp 835 476
imp 836 76
imp 837 76
imp 827 838
imp 839 76
imp 840 76
all 841
imp 842 76
imp 843 76
all 844
imp 845 76
imp 793 846
all 847
imp 433 360
imp 849 439
imp 850 76
imp 851 385
imp 852 76
imp 853 76
imp 299 854
imp 855 76
imp 856 76
all 857
imp 858 76
imp 859 76
all 860
imp 861 76
imp 356 862
all 863
imp 864 76
imp 352 865
imp 866 76
imp 867 76
imp 335 868
imp 869 76
imp 870 76
all 871
imp 872 76
imp 873 76
all 874
imp 875 76
v n12
= 17 877
imp 878 435
imp 878 76
imp 880 169
imp 881 76
imp 879 882
imp 883 76
imp 884 385
imp 885 76
imp 886 76
imp 299 887
imp 888 76
imp 889 76
all 890
imp 891 76
imp 892 76
all 893
imp 894 76
imp 431 895
all 896
imp 897 76
imp 427 898
imp 899 76
imp 900 76
imp 335 901
imp 902 76
imp 903 76
all 904
imp 905 76
imp 906 76
all 907
imp 908 76
= 99 359
imp 910 468
imp 910 76
imp 912 169
imp 913 76
imp 911 914
imp 915 76
imp 916 476
imp 917 76
imp 918 76
imp 909 919
imp 920 76
imp 921 76
all 922
imp 923 76
imp 924 76
all 925
imp 926 76
imp 876 927
all 928
all 929
hyp
spec 491 17 931
spec 930 5 932
spec 848 17 933
spec 779 1 934
mp 692 935 931
= 5 17
= 17 99
= 99 1
= 13 114
= 1 17
= 336 729
imp 942 76
all 943
imp 944 76
+ 734 99
= 17 946
imp 947 76
all 948
imp 949 76
imp 950 76
imp 945 951
imp 952 76
imp 953 749
imp 954 76
imp 955 76
imp 335 956
imp 957 76
imp 958 76
all 959
imp 960 76
imp 961 76
all 962
imp 963 76
imp 964 169
+ 203 1
= 966 203
imp 967 76
all 968
imp 969 76
= 8 411
imp 971 76
all 972
imp 973 76
imp 567 813
all 975
imp 976 76
imp 563 977
imp 978 76
imp 979 76
imp 335 980
imp 981 76
imp 982 76
all 983
imp 984 76
imp 985 76
all 986
imp 987 76
imp 988 169
all 989
imp 974 990
= 8 359
imp 992 76
all 993
imp 994 76
imp 878 360
imp 996 882
imp 997 76
imp 998 385
imp 999 76
imp 1000 76
imp 299 1001
imp 1002 76
imp 1003 76
all 1004
imp 1005 76
imp 1006 76
all 1007
imp 1008 76
imp 567 1009
all 1010
imp 1011 76
imp 563 1012
imp 1013 76
imp 1014 76
imp 335 1015
imp 1016 76
imp 1017 76
all 1018
imp 1019 76
imp 1020 76
all 1021
imp 1022 76
imp 1023 169
all 1024
imp 995 1025
all 1026
spec 586 114 931
spec 1027 99 1028
spec 991 114 1029
spec 79 114 931
mp 970 1030 1031
spec 965 5 1032
mp 640 1033 931
refl 5
law 1035
subst 941 5 0 1034 1036
= 2 114
= 1 5
mp 643 931 931
intro 1040
intro 1041
mp 647 931 1042
intro 1043
dne 1044
refl 114
law 1046
mp 641 1045 1047
refl 1
law 1049
subst 1039 1 99 1048 1050
spec 3 99 931
subst 1038 99 1 1051 1052
subst 940 0 5 1037 1053
subst 939 8 99 1054 931
intro 1055
mp 475 931 931
intro 1057
intro 1058
mp 649 931 1059
intro 1060
dne 1061
mp 475 1056 1062
intro 1063
mp 648 931 931
intro 1065
intro 1066
mp 649 931 1067
intro 1068
dne 1069
mp 648 1064 1070
intro 1071
mp 650 931 931
intro 1073
intro 1074
mp 652 931 1075
intro 1076
dne 1077
mp 650 1072 1078
intro 1079
mp 640 931 931
intro 1081
intro 1082
mp 652 931 1083
intro 1084
dne 1085
mp 640 1080 1086
intro 1087
mp 653 1088 931
mp 938 931 1089
intro 1090
gen 1091
mp 655 931 1092
intro 1093
dne 1094
mp 937 931 1095
intro 1096
gen 1097
mp 658 936 1098
intro 1099
dne 1100
intro 1101
gen 1102
gen 1103
gen 1104
intro 1105
= 7 99
imp 1107 76
all 1108
imp 1109 76
imp 410 169
all 1111
imp 1110 1112
imp 584 1113
all 1114
= 2 17
imp 1116 76
all 1117
imp 1118 76
imp 1119 543
ind 584
imp 508 396
all 1122
imp 1123 76
imp 504 1124
imp 1125 76
imp 1126 76
imp 335 1127
imp 1128 76
imp 1129 76
all 1130
imp 1131 76
imp 1132 76
all 1133
imp 1134 76
imp 1135 169
imp 608 510
imp 1137 613
imp 1138 76
imp 1139 385
imp 1140 76
imp 1141 76
imp 299 1142
imp 1143 76
imp 1144 76
all 1145
imp 1146 76
imp 1147 76
all 1148
imp 1149 76
imp 508 1150
all 1151
imp 1152 76
imp 504 1153
imp 1154 76
imp 1155 76
imp 335 1156
imp 1157 76
imp 1158 76
all 1159
imp 1160 76
imp 1161 76
all 1162
imp 1163 76
imp 1164 169
all 1165
spec 544 17 931
spec 1166 5 1167
spec 1136 1 1168
mp 541 1169 931
intro 1170
gen 1171
intro 1172
mp 1120 1121 1173
imp 678 626
all 1175
imp 1176 76
imp 674 1177
imp 1178 76
imp 1179 76
imp 335 1180
imp 1181 76
imp 1182 76
all 1183
imp 1184 76
imp 1185 76
all 1186
imp 1187 76
imp 607 813
all 1189
imp 1190 76
imp 603 1191
imp 1192 76
imp 1193 76
imp 335 1194
imp 1195 76
imp 1196 76
all 1197
imp 1198 76
imp 1199 76
all 1200
imp 1201 76
= 114 411
imp 1203 829
imp 1203 76
imp 1205 169
imp 1206 76
imp 1204 1207
imp 1208 76
imp 1209 476
imp 1210 76
imp 1211 76
imp 1202 1212
imp 1213 76
imp 1214 76
all 1215
imp 1216 76
imp 1217 76
all 1218
imp 1219 76
imp 1188 1220
imp 356 452
all 1222
imp 1223 76
imp 352 1224
imp 1225 76
imp 1226 76
imp 335 1227
imp 1228 76
imp 1229 76
all 1230
imp 1231 76
imp 1232 76
all 1233
imp 1234 76
= 1 794
imp 878 1236
imp 1237 882
imp 1238 76
imp 1239 385
imp 1240 76
imp 1241 76
imp 299 1242
imp 1243 76
imp 1244 76
all 1245
imp 1246 76
imp 1247 76
all 1248
imp 1249 76
imp 431 1250
all 1251
imp 1252 76
imp 427 1253
imp 1254 76
imp 1255 76
imp 335 1256
imp 1257 76
imp 1258 76
all 1259
imp 1260 76
imp 1261 76
all 1262
imp 1263 76
imp 910 510
imp 1265 914
imp 1266 76
imp 1267 476
imp 1268 76
imp 1269 76
imp 1264 1270
imp 1271 76
imp 1272 76
all 1273
imp 1274 76
imp 1275 76
all 1276
imp 1277 76
imp 1235 1278
all 1279
imp 795 360
imp 1281 800
imp 1282 76
imp 1283 385
imp 1284 76
imp 1285 76
imp 299 1286
imp 1287 76
imp 1288 76
all 1289
imp 1290 76
imp 1291 76
all 1292
imp 1293 76
imp 356 1294
all 1295
imp 1296 76
imp 352 1297
imp 1298 76
imp 1299 76
imp 335 1300
imp 1301 76
imp 1302 76
all 1303
imp 1304 76
imp 1305 76
all 1306
imp 1307 76
v n13
= 17 1309
imp 1310 435
imp 1310 76
imp 1312 169
imp 1313 76
imp 1311 1314
imp 1315 76
imp 1316 385
imp 1317 76
imp 1318 76
imp 299 1319
imp 1320 76
imp 1321 76
all 1322
imp 1323 76
imp 1324 76
all 1325
imp 1326 76
imp 431 1327
all 1328
imp 1329 76
imp 427 1330
imp 1331 76
imp 1332 76
imp 335 1333
imp 1334 76
imp 1335 76
all 1336
imp 1337 76
imp 1338 76
all 1339
imp 1340 76
= 99 357
imp 1342 468
imp 1342 76
imp 1344 169
imp 1345 76
imp 1343 1346
imp 1347 76
imp 1348 476
imp 1349 76
imp 1350 76
imp 1341 1351
imp 1352 76
imp 1353 76
all 1354
imp 1355 76
imp 1356 76
all 1357
imp 1358 76
imp 1308 1359
all 1360
all 1361
spec 491 99 931
spec 1362 17 1363
spec 1280 5 1364
spec 1221 1 1365
mp 410 1366 931
= 5 0
= 17 0
= 13 0
= 336 590
imp 1371 76
all 1372
imp 1373 76
+ 595 99
= 17 1375
imp 1376 76
all 1377
imp 1378 76
imp 1379 76
imp 1374 1380
imp 1381 76
imp 1382 1191
imp 1383 76
imp 1384 76
imp 335 1385
imp 1386 76
imp 1387 76
all 1388
imp 1389 76
imp 1390 76
all 1391
imp 1392 76
imp 1393 169
= 115 411
imp 1395 76
all 1396
imp 1397 76
= 202 411
imp 1399 76
all 1400
imp 1401 76
= 115 201
imp 1403 76
all 1404
imp 1405 76
= 966 204
imp 1407 76
all 1408
imp 1409 76
+ 204 1
= 1411 5
imp 1412 76
all 1413
imp 1414 76
= 966 5
imp 1416 76
all 1417
imp 1418 76
imp 1415 1419
imp 1410 1420
+ 411 1
= 1422 17
imp 1423 76
all 1424
imp 1425 76
= 1422 5
imp 1427 76
all 1428
imp 1429 76
imp 95 1430
imp 1426 1431
all 1432
spec 112 99 931
spec 1433 224 1434
spec 1421 203 1435
spec 89 99 931
mp 1406 1436 1437
mp 1402 1438 931
mp 1398 931 1439
spec 1394 5 1440
mp 466 1441 931
subst 941 5 0 1442 1036
= 2 0
mp 471 931 931
intro 1445
intro 1446
mp 473 931 1447
intro 1448
dne 1449
= 114 1
imp 1451 76
imp 1415 1452
spec 167 99 931
spec 1453 203 1454
mp 1402 1455 931
mp 470 1450 1456
subst 1039 1 0 1457 1050
add0 0
law 1459
subst 1444 0 1 1458 1460
subst 1370 0 5 1443 1461
subst 939 8 0 1462 931
intro 1463
mp 477 931 1059
intro 1465
dne 1466
mp 475 1464 1467
intro 1468
mp 474 931 931
intro 1470
intro 1471
mp 477 931 1472
intro 1473
dne 1474
mp 474 1469 1475
intro 1476
mp 478 931 931
intro 1478
intro 1479
mp 480 931 1480
intro 1481
dne 1482
mp 478 1477 1483
intro 1484
mp 466 931 931
intro 1486
intro 1487
mp 480 931 1488
intro 1489
dne 1490
mp 466 1485 1491
intro 1492
mp 481 1493 931
mp 1369 931 1494
intro 1495
gen 1496
mp 483 931 1497
intro 1498
dne 1499
mp 1368 931 1500
intro 1501
gen 1502
mp 486 1367 1503
intro 1504
dne 1505
intro 1506
gen 1507
intro 1508
intro 1509
gen 1510
mp 1115 1174 1511
gen 1512
gen 1513
mp 587 1106 1514
intro 1515
* 319 17
s 1517
= 202 1518
imp 1519 76
all 1520
imp 1521 76
* 1 1518
+ 1523 114
= 99 1524
imp 1525 76
all 1526
imp 1527 76
imp 1528 76
imp 1522 1529
imp 1530 76
= 7 1518
imp 1532 76
all 1533
imp 1534 76
+ 1523 5
= 99 1536
imp 1537 76
all 1538
imp 1539 76
imp 1540 76
imp 1535 1541
imp 1542 76
imp 1543 939
imp 1531 1544
* 319 99
s 1546
= 147 1547
imp 1548 76
all 1549
imp 1550 76
* 1 1547
+ 1552 17
= 114 1553
imp 1554 76
all 1555
imp 1556 76
imp 1557 76
imp 1551 1558
imp 1559 76
= 7 1547
imp 1561 76
all 1562
imp 1563 76
+ 1552 5
= 114 1565
imp 1566 76
all 1567
imp 1568 76
imp 1569 76
imp 1564 1570
imp 1571 76
imp 1572 91
imp 1560 1573
all 1574
= 411 292
imp 1576 76
all 1577
imp 1578 76
imp 1579 76
imp 290 1580
imp 1581 76
= 411 304
imp 1583 76
all 1584
imp 1585 76
imp 1586 76
imp 303 1587
imp 1588 76
imp 1589 91
imp 1582 1590
all 1591
all 1592
all 1593
spec 317 5 931
spec 1594 1 1595
spec 315 0 1596
spec 1575 17 1597
spec 1545 0 1598
mp 504 1599 931
mp 335 1600 931
intro 1601
mp 529 931 931
intro 1603
intro 1604
mp 531 931 1605
intro 1606
dne 1607
mp 529 1602 1608
intro 1609
mp 504 931 931
intro 1611
intro 1612
mp 531 931 1613
intro 1614
dne 1615
mp 504 1610 1616
intro 1617
mp 532 931 931
intro 1619
intro 1620
mp 534 931 1621
intro 1622
dne 1623
mp 532 1618 1624
intro 1625
mp 335 931 931
intro 1627
intro 1628
mp 534 931 1629
intro 1630
dne 1631
mp 335 1626 1632
intro 1633
mp 535 1634 931
mp 1369 931 1635
intro 1636
gen 1637
mp 537 931 1638
intro 1639
dne 1640
mp 1368 931 1641
intro 1642
gen 1643
mp 540 931 1644
intro 1645
dne 1646
intro 1647
gen 1648
gen 1649
gen 1650
mp 545 1516 1651
intro 1652
= 99 8
imp 1654 76
imp 1209 1655
imp 1656 76
imp 1657 76
imp 1202 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1663 76
all 1664
imp 1665 76
imp 746 1250
all 1667
imp 1668 76
imp 742 1669
imp 1670 76
imp 1671 76
imp 335 1672
imp 1673 76
imp 1674 76
all 1675
imp 1676 76
imp 1677 76
all 1678
imp 1679 76
= 203 359
imp 1681 510
imp 1681 76
imp 1683 169
imp 1684 76
imp 1682 1685
imp 1686 76
= 114 8
imp 1688 76
imp 1687 1689
imp 1690 76
imp 1691 76
imp 1680 1692
imp 1693 76
imp 1694 76
all 1695
imp 1696 76
imp 1697 76
all 1698
imp 1699 76
* 412 99
s 1701
= 147 1702
imp 1703 76
all 1704
imp 1705 76
* 1 1702
+ 1707 17
= 114 1708
imp 1709 76
all 1710
imp 1711 76
imp 1712 76
imp 1706 1713
imp 1714 76
* 693 99
s 1716
= 368 1717
imp 1718 76
all 1719
imp 1720 76
* 1 1717
+ 1722 18
= 114 1723
imp 1724 76
all 1725
imp 1726 76
imp 1727 76
imp 1721 1728
imp 1729 76
imp 1730 76
imp 1687 1731
imp 1732 76
imp 1733 76
imp 1715 1734
imp 1735 76
imp 1736 76
all 1737
imp 1738 76
imp 1739 76
all 1740
= 202 201
imp 1742 76
all 1743
imp 1744 76
spec 397 99 931
spec 79 224 931
mp 1745 1746 1747
s 434
* 1749 5
s 1750
= 202 1751
imp 1752 76
all 1753
imp 1754 76
* 1 1751
+ 1756 114
= 17 1757
imp 1758 76
all 1759
imp 1760 76
imp 1761 76
imp 1755 1762
imp 1763 76
= 7 432
imp 1765 76
all 1766
imp 1767 76
= 1 877
imp 1310 1769
imp 1770 1314
imp 1771 76
imp 1772 385
imp 1773 76
imp 1774 76
imp 299 1775
imp 1776 76
imp 1777 76
all 1778
imp 1779 76
imp 1780 76
all 1781
imp 1782 76
imp 1768 1783
all 1784
imp 1785 76
imp 1764 1786
imp 1787 76
imp 1788 76
imp 335 1789
imp 1790 76
imp 1791 76
all 1792
imp 1793 76
imp 1794 76
all 1795
imp 1796 76
= 411 357
imp 1798 360
imp 1798 76
imp 1800 169
imp 1801 76
imp 1799 1802
imp 1803 76
= 203 8
imp 1805 76
imp 1804 1806
imp 1807 76
imp 1808 76
imp 1797 1809
imp 1810 76
imp 1811 76
all 1812
imp 1813 76
imp 1814 76
all 1815
imp 1816 76
s 432
* 1818 5
s 1819
= 202 1820
imp 1821 76
all 1822
imp 1823 76
* 1 1820
+ 1825 114
= 17 1826
imp 1827 76
all 1828
imp 1829 76
imp 1830 76
imp 1824 1831
imp 1832 76
= 7 794
imp 1834 76
all 1835
imp 1836 76
v n14
= 17 1838
= 1 1309
imp 1839 1840
imp 1839 76
imp 1842 169
imp 1843 76
imp 1841 1844
imp 1845 76
imp 1846 385
imp 1847 76
imp 1848 76
imp 299 1849
imp 1850 76
imp 1851 76
all 1852
imp 1853 76
imp 1854 76
all 1855
imp 1856 76
imp 1837 1857
all 1858
imp 1859 76
imp 1833 1860
imp 1861 76
imp 1862 76
imp 335 1863
imp 1864 76
imp 1865 76
all 1866
imp 1867 76
imp 1868 76
all 1869
imp 1870 76
= 359 434
imp 1872 609
imp 1872 76
imp 1874 169
imp 1875 76
imp 1873 1876
imp 1877 76
= 411 8
imp 1879 76
imp 1878 1880
imp 1881 76
imp 1882 76
imp 1871 1883
imp 1884 76
imp 1885 76
all 1886
imp 1887 76
imp 1888 76
all 1889
imp 1890 76
= 1411 1751
imp 1892 76
all 1893
imp 1894 76
+ 1756 203
= 17 1896
imp 1897 76
all 1898
imp 1899 76
imp 1900 76
imp 1895 1901
imp 1902 76
imp 1903 1786
imp 1904 76
imp 1905 76
imp 335 1906
imp 1907 76
imp 1908 76
all 1909
imp 1910 76
imp 1911 76
all 1912
imp 1913 76
= 203 25
imp 1915 76
imp 1804 1916
imp 1917 76
imp 1918 76
imp 1914 1919
imp 1920 76
imp 1921 76
all 1922
imp 1923 76
spec 1889 5 931
spec 1922 1 931
= 203 328
imp 1927 76
all 1928
imp 1929 76
imp 1930 76
imp 326 1931
imp 1932 76
= 203 1375
imp 1934 76
all 1935
imp 1936 76
imp 1937 76
imp 1374 1938
imp 1939 76
= 357 292
imp 1941 76
all 1942
imp 1943 76
imp 1944 76
imp 290 1945
imp 1946 76
= 357 377
imp 1948 76
all 1949
imp 1950 76
imp 1951 76
imp 375 1952
imp 1953 76
imp 1954 76
imp 802 1955
imp 1956 76
imp 1957 76
imp 1947 1958
imp 1959 76
imp 1960 76
all 1961
imp 1962 76
imp 1963 76
all 1964
imp 1965 76
imp 607 1966
all 1967
imp 1968 76
imp 1940 1969
imp 1970 76
imp 1971 76
imp 1933 1972
imp 1973 76
imp 1974 76
all 1975
imp 1976 76
spec 1678 99 931
= 320 1547
imp 1979 76
all 1980
imp 1981 76
+ 1552 0
= 114 1983
imp 1984 76
all 1985
imp 1986 76
imp 1987 76
imp 1982 1988
imp 1989 76
* 224 411
s 1991
= 147 1992
imp 1993 76
all 1994
imp 1995 76
* 1 1992
+ 1997 17
= 359 1998
imp 1999 76
all 2000
imp 2001 76
imp 2002 76
imp 1996 2003
imp 2004 76
* 369 411
s 2006
= 368 2007
imp 2008 76
all 2009
imp 2010 76
* 1 2007
+ 2012 18
= 359 2013
imp 2014 76
all 2015
imp 2016 76
imp 2017 76
imp 2011 2018
imp 2019 76
imp 2020 76
imp 441 2021
imp 2022 76
imp 2023 76
imp 2005 2024
imp 2025 76
imp 2026 76
all 2027
imp 2028 76
imp 2029 76
all 2030
imp 2031 76
imp 431 2032
all 2033
imp 2034 76
imp 1715 2035
imp 2036 76
imp 2037 76
imp 1990 2038
imp 2039 76
spec 1975 17 931
mp 1990 931 931
mp 1715 931 931
= 7 727
imp 2044 76
all 2045
imp 2046 76
* 224 359
s 2048
= 147 2049
imp 2050 76
all 2051
imp 2052 76
* 1 2049
+ 2054 17
= 357 2055
imp 2056 76
all 2057
imp 2058 76
imp 2059 76
imp 2053 2060
imp 2061 76
* 369 359
s 2063
= 368 2064
imp 2065 76
all 2066
imp 2067 76
* 1 2064
+ 2069 18
= 357 2070
imp 2071 76
all 2072
imp 2073 76
imp 2074 76
imp 2068 2075
imp 2076 76
imp 2077 76
imp 802 2078
imp 2079 76
imp 2080 76
imp 2062 2081
imp 2082 76
imp 2083 76
all 2084
imp 2085 76
imp 2086 76
all 2087
imp 2088 76
imp 2047 2089
spec 2090 1 931
+ 359 1
= 2092 588
imp 2093 76
all 2094
imp 2095 76
= 147 357
imp 2097 76
all 2098
imp 2099 76
+ 357 1
= 2101 5
imp 2102 76
all 2103
imp 2104 76
imp 2105 164
imp 2100 2106
= 336 17
imp 2108 76
all 2109
imp 2110 76
= 336 5
imp 2112 76
all 2113
imp 2114 76
imp 95 2115
imp 2111 2116
all 2117
spec 112 171 931
spec 2118 411 2119
spec 2107 412 2120
mp 431 2121 931
spec 89 411 931
mp 2096 2122 2123
mp 712 2091 2124
intro 2125
gen 2126
mp 2034 2043 2127
intro 2128
mp 2037 2042 2129
intro 2130
mp 2040 2041 2131
intro 2132
mp 1977 1978 2133
intro 2134
mp 1680 931 2135
mp 1687 931 931
= 1411 1717
imp 2138 76
all 2139
imp 2140 76
+ 1722 203
= 114 2142
imp 2143 76
all 2144
imp 2145 76
imp 2146 76
imp 2141 2147
imp 2148 76
+ 412 1
s 588
* 2151 114
s 2152
= 2150 2153
imp 2154 76
all 2155
imp 2156 76
* 1 2153
+ 2158 411
= 203 2159
imp 2160 76
all 2161
imp 2162 76
imp 2163 76
imp 2157 2164
imp 2165 76
= 7 2153
imp 2167 76
all 2168
imp 2169 76
+ 2158 5
= 203 2171
imp 2172 76
all 2173
imp 2174 76
imp 2175 76
imp 2170 2176
imp 2177 76
= 203 1
imp 2178 2179
imp 2166 2180
s 727
* 2182 203
s 2183
= 147 2184
imp 2185 76
all 2186
imp 2187 76
* 1 2184
+ 2189 17
= 411 2190
imp 2191 76
all 2192
imp 2193 76
imp 2194 76
imp 2188 2195
imp 2196 76
= 7 2184
imp 2198 76
all 2199
imp 2200 76
+ 2189 5
= 411 2202
imp 2203 76
all 2204
imp 2205 76
imp 2206 76
imp 2201 2207
imp 2208 76
imp 2209 91
imp 2197 2210
all 2211
= 7 1992
imp 2213 76
all 2214
imp 2215 76
+ 1997 5
= 359 2217
imp 2218 76
all 2219
imp 2220 76
imp 2221 76
imp 2216 2222
imp 2223 76
imp 2224 91
imp 2005 2225
all 2226
all 2227
= 357 304
imp 2229 76
all 2230
imp 2231 76
imp 2232 76
imp 303 2233
imp 2234 76
imp 2235 91
imp 1947 2236
all 2237
all 2238
all 2239
spec 317 99 931
spec 2240 17 2241
spec 2228 204 2242
spec 2212 114 2243
spec 2181 8 2244
mp 2149 2245 931
mp 1730 2246 931
mp 1688 2137 2247
intro 2248
mp 1691 2136 2249
intro 2250
mp 1694 1926 2251
intro 2252
mp 1924 1925 2253
intro 2254
intro 2255
mp 1730 931 931
intro 2257
intro 2258
mp 1732 931 2259
intro 2260
dne 2261
mp 1730 2256 2262
intro 2263
intro 2137
intro 2265
mp 1732 931 2266
intro 2267
dne 2268
mp 1687 2264 2269
intro 2270
mp 1733 931 931
intro 2272
intro 2273
mp 1735 931 2274
intro 2275
dne 2276
mp 1733 2271 2277
intro 2278
intro 2043
intro 2280
mp 1735 931 2281
intro 2282
dne 2283
mp 1715 2279 2284
intro 2285
mp 1736 2286 931
mp 1891 931 2287
intro 2288
gen 2289
mp 1738 931 2290
intro 2291
dne 2292
mp 1817 931 2293
intro 2294
gen 2295
mp 1741 1748 2296
intro 2297
dne 2298
intro 2299
mp 398 931 931
intro 2301
intro 2302
mp 400 931 2303
intro 2304
dne 2305
mp 398 2300 2306
intro 2307
mp 352 931 931
intro 2309
intro 2310
mp 400 931 2311
intro 2312
dne 2313
mp 352 2308 2314
intro 2315
mp 401 931 931
intro 2317
intro 2318
mp 403 931 2319
intro 2320
dne 2321
mp 401 2316 2322
intro 2323
mp 403 931 1629
intro 2325
dne 2326
mp 335 2324 2327
intro 2328
mp 404 2329 931
mp 1700 931 2330
intro 2331
gen 2332
mp 406 931 2333
intro 2334
dne 2335
mp 1666 931 2336
intro 2337
gen 2338
mp 409 931 2339
intro 2340
dne 2341
intro 2342
gen 2343
gen 2344
gen 2345
gen 2346
mp 492 1653 2347
intro 2348
* 286 1
+ 2350 5
= 2351 203
imp 2352 76
all 2353
imp 2354 76
imp 2355 76
imp 303 2356
imp 2357 76
+ 2350 17
= 2359 203
imp 2360 76
all 2361
imp 2362 76
imp 2363 76
imp 290 2364
imp 2365 76
* 201 203
s 2367
= 336 2368
imp 2369 76
all 2370
imp 2371 76
* 2368 1
+ 2373 99
= 2374 411
imp 2375 76
all 2376
imp 2377 76
imp 2378 76
imp 2372 2379
imp 2380 76
= 7 2368
imp 2382 76
all 2383
imp 2384 76
+ 2373 5
= 2386 411
imp 2387 76
all 2388
imp 2389 76
imp 2390 76
imp 2385 2391
imp 2392 76
= 17 1
imp 2393 2394
imp 2381 2395
* 204 411
s 2397
= 147 2398
imp 2399 76
all 2400
imp 2401 76
* 2398 1
+ 2403 17
= 2404 359
imp 2405 76
all 2406
imp 2407 76
imp 2408 76
imp 2402 2409
imp 2410 76
= 7 2398
imp 2412 76
all 2413
imp 2414 76
+ 2403 5
= 2416 359
imp 2417 76
all 2418
imp 2419 76
imp 2420 76
imp 2415 2421
imp 2422 76
imp 2423 91
imp 2411 2424
all 2425
= 230 357
imp 2427 76
all 2428
imp 2429 76
imp 2430 76
imp 228 2431
imp 2432 76
= 242 357
imp 2434 76
all 2435
imp 2436 76
imp 2437 76
imp 241 2438
imp 2439 76
imp 2440 91
imp 2433 2441
all 2442
all 2443
spec 254 114 931
spec 2444 256 2445
spec 2426 5 2446
spec 2396 1 2447
* 1 2368
+ 2449 5
= 411 2450
imp 2451 76
all 2452
imp 2453 76
imp 2454 76
imp 2385 2455
imp 2456 76
imp 2457 2393
* 146 411
s 2459
= 7 2460
imp 2461 76
all 2462
imp 2463 76
* 1 2460
+ 2465 5
= 359 2466
imp 2467 76
all 2468
imp 2469 76
imp 2470 76
imp 2464 2471
imp 2472 76
* 2460 1
+ 2474 5
= 2475 359
imp 2476 76
all 2477
imp 2478 76
imp 2479 76
imp 2464 2480
imp 2481 76
imp 2473 2482
all 2483
= 357 263
imp 2485 76
all 2486
imp 2487 76
imp 2488 76
imp 261 2489
imp 2490 76
= 272 357
imp 2492 76
all 2493
imp 2494 76
imp 2495 76
imp 261 2496
imp 2497 76
imp 2491 2498
all 2499
all 2500
spec 283 114 931
spec 2501 99 2502
spec 2484 17 2503
spec 2458 5 2504
mp 299 2505 931
mp 2366 2448 2506
spec 2458 1 2504
mp 311 2508 931
mp 2358 2507 2509
intro 2510
intro 2511
gen 2512
gen 2513
gen 2514
gen 2515
gen 2516
mp 318 2349 2517
intro 2518
mp 261 931 931
intro 2520
intro 2521
mp 269 931 2522
intro 2523
dne 2524
mp 261 931 2525
mp 267 931 931
intro 2527
intro 2528
mp 269 931 2529
intro 2530
dne 2531
spec 2361 1 931
* 286 5
+ 2534 17
= 2535 1
subst 829 114 263 931 1047
= 2535 42
= 2350 291
spec 59 257 931
spec 2539 1 2540
refl 272
law 2542
subst 2538 271 262 2541 2543
subst 2536 263 114 2537 2544
mp 273 2533 2545
intro 2546
mp 2363 931 2547
intro 2548
gen 2549
mp 266 2532 2550
intro 2551
dne 2552
mp 276 2526 2553
intro 2554
intro 2555
gen 2556
gen 2557
gen 2558
gen 2559
mp 284 2519 2560
intro 2561
imp 214 76
all 2563
= 99 17
+ 209 17
= 210 2566
+ 1 114
+ 1 99
= 2568 2569
= 114 99
imp 2570 2571
+ 1 203
= 2573 13
= 203 5
imp 2574 2575
all 2576
spec 46 99 931
spec 2577 17 2578
spec 2572 209 2579
* 204 17
+ 2581 114
= 2582 1
= 411 1
* 204 1
+ 2585 99
+ 2581 99
= 2586 2587
imp 549 2394
imp 108 2589
spec 192 5 931
spec 2590 1 2591
= 336 204
imp 2593 76
all 2594
imp 2595 76
= 202 412
imp 2597 76
all 2598
imp 2599 76
* 204 5
+ 2601 99
= 2602 411
+ 2585 114
= 2604 411
imp 2605 182
imp 2603 2606
imp 2600 2607
= 1411 588
imp 2609 76
all 2610
imp 2611 76
+ 413 114
= 2613 359
* 412 1
+ 2615 203
= 2616 359
imp 2617 182
imp 2614 2618
imp 2612 2619
all 2620
= 2150 727
imp 2622 76
all 2623
imp 2624 76
+ 589 203
= 2626 357
* 588 1
+ 2628 17
= 2629 357
imp 2630 182
imp 2627 2631
imp 2625 2632
all 2633
all 2634
= 202 1749
imp 2636 76
all 2637
imp 2638 76
+ 728 99
= 2640 434
* 727 1
+ 2642 17
= 2643 434
imp 2644 182
imp 2641 2645
imp 2639 2646
all 2647
all 2648
all 2649
= 210 432
= 213 432
imp 2652 182
imp 2651 2653
imp 208 2654
all 2655
all 2656
all 2657
all 2658
spec 222 203 931
spec 2659 114 2660
spec 2650 17 2661
spec 2635 99 2662
spec 2621 1 2663
spec 2608 5 2664
mp 2596 2665 931
mp 214 2666 931
mp 211 2667 931
mp 95 2592 2668
= 1411 412
imp 2670 76
all 2671
imp 2672 76
= 2582 411
= 2586 411
imp 2675 549
imp 2674 2676
imp 2673 2677
= 2150 588
imp 2679 76
all 2680
imp 2681 76
+ 413 203
= 2683 359
+ 2615 114
= 2685 359
imp 2686 182
imp 2684 2687
imp 2682 2688
all 2689
+ 588 1
= 2691 727
imp 2692 76
all 2693
imp 2694 76
+ 589 411
= 2696 357
imp 2697 2631
imp 2695 2698
all 2699
all 2700
spec 2650 99 2661
spec 2701 17 2702
spec 2690 5 2703
spec 2678 1 2704
mp 208 2705 931
mp 211 2706 931
mp 214 2707 931
mp 182 2669 2708
subst 941 5 1 2709 1036
subst 1039 1 5 2710 1050
refl 2566
law 2712
subst 2588 5 1 2711 2713
= 1 2602
refl 213
law 2716
subst 2715 213 203 931 2717
subst 2584 213 2566 2714 2718
subst 2583 203 2566 2719 931
mp 2567 2580 2720
mp 2565 931 2721
intro 2722
gen 2723
mp 2564 931 2724
intro 2725
dne 2726
mp 37 931 2727
intro 2728
gen 2729
mp 233 931 2730
intro 2731
dne 2732
intro 2733
mp 246 931 931
intro 2735
intro 2736
mp 248 931 2737
intro 2738
dne 2739
mp 246 2734 2740
intro 2741
mp 241 931 931
intro 2743
intro 2744
mp 248 931 2745
intro 2746
dne 2747
mp 241 2742 2748
intro 2749
mp 249 2750 931
intro 2751
mp 234 931 931
intro 2753
intro 2754
mp 236 931 2755
intro 2756
dne 2757
mp 234 2752 2758
intro 2759
mp 228 931 931
intro 2761
intro 2762
mp 236 931 2763
intro 2764
dne 2765
mp 228 2760 2766
intro 2767
mp 237 2768 931
intro 2769
intro 2770
gen 2771
gen 2772
gen 2773
gen 2774
mp 255 2562 2775
intro 2776
s 2582
+ 2778 1
= 2779 2582
imp 2780 76
all 2781
imp 2782 76
spec 159 210 931
+ 2602 1
= 2785 2582
imp 2786 76
all 2787
imp 2788 76
= 2779 2602
imp 2790 76
all 2791
imp 2792 76
+ 1701 203
s 2794
+ 2795 1
* 412 17
+ 2797 114
= 2796 2798
imp 2799 76
all 2800
imp 2801 76
+ 2798 1
= 2803 5
imp 2804 76
all 2805
imp 2806 76
= 2796 5
imp 2808 76
all 2809
imp 2810 76
imp 2807 2811
imp 2802 2812
* 588 114
+ 2814 411
s 2815
+ 2816 1
= 2817 17
imp 2818 76
all 2819
imp 2820 76
= 2817 5
imp 2822 76
all 2823
imp 2824 76
imp 95 2825
imp 2821 2826
all 2827
s 210
spec 112 2829 931
spec 2828 213 2830
spec 2813 210 2831
+ 2581 204
+ 2833 1
= 2834 2602
imp 2835 76
all 2836
imp 2837 76
= 2779 2833
imp 2839 76
all 2840
imp 2841 76
+ 1701 412
= 2796 2843
imp 2844 76
all 2845
imp 2846 76
+ 2843 1
= 2848 5
imp 2849 76
all 2850
imp 2851 76
imp 2852 2811
imp 2847 2853
+ 209 201
spec 2828 2855 2830
spec 2854 213 2856
+ 2581 201
+ 2858 1
= 2859 2833
imp 2860 76
all 2861
imp 2862 76
= 2779 2858
imp 2864 76
all 2865
imp 2866 76
+ 1701 204
= 2796 2868
imp 2869 76
all 2870
imp 2871 76
+ 2868 1
= 2873 5
imp 2874 76
all 2875
imp 2876 76
imp 2877 2811
imp 2872 2878
+ 209 224
spec 2828 2880 2830
spec 2879 2855 2881
= 2829 2880
= 2778 1
imp 2884 2811
spec 97 2829 931
spec 2885 2880 2886
= 1 2858
addS 209 99
law 2889
refl 2880
law 2891
subst 2888 2880 2829 2890 2892
mp 2883 2887 2893
mp 2867 2882 2894
+ 2581 1
= 2896 2581
imp 2897 76
all 2898
imp 2899 76
+ 1701 1
= 2901 1701
imp 2902 76
all 2903
imp 2904 76
+ 1701 5
= 2873 2906
imp 2907 76
all 2908
imp 2909 76
imp 1415 2910
imp 2905 2911
+ 2814 1
= 2913 2814
imp 2914 76
all 2915
imp 2916 76
+ 2814 17
+ 2918 1
+ 2814 5
= 2919 2920
imp 2921 76
all 2922
imp 2923 76
imp 95 2924
imp 2917 2925
all 2926
* 727 203
+ 2928 1
= 2929 99
imp 2930 76
all 2931
imp 2932 76
+ 2928 17
+ 2934 1
= 2935 122
imp 2936 76
all 2937
imp 2938 76
imp 95 2939
imp 2933 2940
all 2941
all 2942
spec 131 209 931
spec 2943 209 2944
spec 2927 224 2945
spec 2912 201 2946
spec 79 209 931
mp 2900 2947 2948
mp 208 2949 931
mp 2863 2895 2950
mp 2842 2857 2951
+ 2601 1
= 2953 2602
imp 2954 76
all 2955
imp 2956 76
= 2834 2601
imp 2958 76
all 2959
imp 2960 76
= 2848 2797
imp 2962 76
all 2963
imp 2964 76
+ 2797 1
= 2966 5
imp 2967 76
all 2968
imp 2969 76
imp 2970 2852
imp 2965 2971
+ 2814 588
+ 2973 1
= 2974 17
imp 2975 76
all 2976
imp 2977 76
= 2974 5
imp 2979 76
all 2980
imp 2981 76
imp 95 2982
imp 2978 2983
all 2984
spec 112 2855 931
spec 2985 212 2986
spec 2972 213 2987
* 204 146
+ 2989 1
= 2990 2601
imp 2991 76
all 2992
imp 2993 76
= 2834 2989
imp 2995 76
all 2996
imp 2997 76
* 412 224
= 2848 2999
imp 3000 76
all 3001
imp 3002 76
+ 2999 1
= 3004 5
imp 3005 76
all 3006
imp 3007 76
imp 3008 2852
imp 3003 3009
* 201 6
spec 2985 3011 2986
spec 3010 212 3012
= 2855 3011
= 2833 1
imp 3015 2852
spec 97 2855 931
spec 3016 3011 3017
= 1 2989
mulS 201 5
law 3020
refl 3011
law 3022
subst 3019 3011 2855 3021 3023
mp 3014 3018 3024
mp 2998 3013 3025
= 1411 204
imp 3027 76
all 3028
imp 3029 76
= 2150 412
imp 3031 76
all 3032
imp 3033 76
= 3004 413
imp 3035 76
all 3036
imp 3037 76
imp 2115 3038
imp 3034 3039
= 2691 588
imp 3041 76
all 3042
imp 3043 76
* 588 17
+ 3045 1
= 3046 589
imp 3047 76
all 3048
imp 3049 76
imp 95 3050
imp 3044 3051
all 3052
+ 727 1
= 3054 99
imp 3055 76
all 3056
imp 3057 76
* 727 17
+ 3059 1
= 3060 135
imp 3061 76
all 3062
imp 3063 76
imp 95 3064
imp 3058 3065
all 3066
all 3067
spec 144 201 931
spec 3068 201 3069
spec 3053 6 3070
spec 3040 1 3071
spec 79 201 931
mp 3030 3072 3073
mp 164 3074 931
mp 2994 3026 3075
mp 2961 2988 3076
= 213 213
spec 2955 17 931
mp 3078 3079 2717
intro 3080
mp 2957 3077 3081
mp 2838 2952 3082
mp 2793 2832 3083
= 213 210
= 2602 1
imp 3086 2807
spec 97 213 931
spec 3087 210 3088
= 1 2582
refl 210
law 3091
subst 3090 210 203 931 3092
subst 3086 203 210 3093 931
mp 3085 3089 3094
mp 2789 3084 3095
mp 2783 2784 3096
intro 3097
imp 182 76
spec 199 1 931
spec 198 5 3100
mp 3099 3101 931
mp 164 3098 3102
intro 3103
dne 3104
intro 3105
intro 3106
intro 3107
gen 3108
gen 3109
gen 3110
gen 3111
gen 3112
gen 3113
mp 223 2777 3114
intro 3115
imp 1039 76
spec 188 1 931
spec 187 5 3118
imp 108 76
imp 3120 549
spec 184 5 931
spec 3121 1 3122
mp 178 3123 931
mp 182 3119 3124
imp 2394 108
spec 97 5 931
spec 3126 1 3127
subst 1039 1 5 931 1050
mp 91 3128 3129
mp 95 931 3130
intro 3131
mp 3117 3125 3132
intro 3133
gen 3134
gen 3135
mp 200 3116 3136
intro 3137
= 147 17
imp 3139 76
all 3140
imp 3141 76
spec 159 5 931
= 202 17
imp 3144 76
all 3145
imp 3146 76
= 202 5
imp 3148 76
all 3149
imp 3150 76
imp 95 3151
imp 3147 3152
all 3153
spec 112 6 931
spec 3154 1 3155
spec 2117 5 3156
imp 2394 76
imp 3158 2115
imp 108 3159
spec 188 5 931
spec 3160 1 3161
mp 95 3162 931
mp 165 3163 931
mp 164 3157 3164
mp 182 3165 931
mp 3142 3143 3166
intro 3167
dne 3168
intro 3169
intro 3170
gen 3171
gen 3172
mp 193 3138 3173
intro 3174
spec 176 1 931
mp 170 3176 931
= 202 99
imp 3178 76
all 3179
imp 3180 76
spec 3179 1 931
+ 201 5
= 3183 1
= 1 120
refl 122
law 3186
subst 3185 122 17 931 3187
refl 17
law 3189
subst 642 17 122 3188 3190
= 3183 115
subst 941 5 171 931 1036
+ 319 2569
+ 99 171
+ 114 6
= 1 3196
= 3196 1
+ 99 320
+ 319 5
+ 114 3200
= 3201 1
+ 319 100
+ 114 5
+ 319 3204
= 3205 320
= 115 2568
spec 15 99 931
spec 3207 1 3208
refl 3203
law 3210
subst 3206 100 2569 3209 3211
+ 114 320
+ 319 115
= 3213 3214
+ 203 8
+ 5 966
= 3216 3217
all 3218
spec 34 99 931
spec 3219 319 3220
spec 3215 1 3221
subst 3202 3203 3194 3212 3222
= 3196 115
= 6 1
+ 1 319
spec 15 1 931
spec 14 319 3227
+ 5 319
= 1 3229
= 3229 1
+ 1 0
s 3232
+ 5 0
s 3234
= 3235 171
add0 1
law 3237
refl 3233
law 3239
subst 3236 3232 1 3238 3240
addS 1 0
law 3242
subst 3231 3233 171 3241 3243
refl 3226
law 3245
subst 3230 3226 171 3244 3246
subst 3225 3226 320 3228 3247
refl 3195
law 3249
subst 3224 171 320 3248 3250
subst 3198 3199 3194 3223 3251
subst 3197 3195 3194 3252 3250
+ 319 99
+ 3254 1
+ 319 114
+ 3256 5
= 3257 1
+ 3256 1
= 3259 3214
+ 3200 1
+ 319 8
= 3261 3262
all 3263
spec 23 319 931
spec 3264 99 3265
spec 3260 1 3266
subst 3258 3203 3194 3212 3267
= 3183 13
= 201 1
+ 99 319
spec 3207 319 3208
+ 114 319
= 1 3273
= 3273 1
+ 99 0
s 3276
+ 114 0
s 3278
= 3279 171
add0 99
law 3281
refl 3277
law 3283
subst 3280 3276 99 3282 3284
addS 99 0
law 3286
subst 3275 3277 224 3285 3287
refl 3271
law 3289
subst 3274 3271 224 3288 3290
subst 3270 3271 3254 3272 3291
refl 336
law 3293
subst 3269 224 3254 3292 3294
subst 3184 3255 3194 3268 3295
subst 3184 3194 3195 3253 3296
subst 3192 171 5 3193 3297
subst 3184 122 17 3191 3298
mp 2108 3182 3299
intro 3300
mp 3181 931 3301
intro 3302
gen 3303
mp 174 3177 3304
intro 3305
dne 3306
mp 2111 931 3307
intro 3308
= 99 100
subst 1039 1 0 931 1050
= 1 3276
+ 17 0
add0 17
law 3314
refl 3313
law 3316
subst 3312 3313 17 3315 3317
subst 3310 0 1 3311 3318
subst 939 25 5 931 3319
mp 37 931 3320
intro 3321
dne 3322
mp 2111 931 3323
intro 3324
mp 170 3309 3325
intro 3326
dne 3327
mp 2111 931 3328
intro 3329
gen 3330
mp 94 931 3331
intro 3332
dne 3333
intro 3334
intro 3335
gen 3336
gen 3337
mp 189 3175 3338
intro 3339
imp 164 76
= 8 146
imp 3342 76
all 3343
imp 3344 76
imp 3341 3345
all 3346
imp 184 3347
all 3348
imp 84 76
= 8 0
imp 3351 76
all 3352
imp 3353 76
imp 3350 3354
all 3355
ind 184
spec 84 1 931
mp 84 931 3358
intro 3359
dne 3360
intro 3361
gen 3362
mp 3356 3357 3363
= 25 224
imp 3365 76
all 3366
imp 3367 76
= 8 201
imp 3369 76
all 3370
imp 3371 76
spec 153 1 931
spec 152 17 3373
= 115 5
imp 3375 76
all 3376
imp 3377 76
imp 3378 76
= 8 114
imp 3380 76
all 3381
imp 3382 76
imp 3379 3383
spec 3384 1 931
= 202 6
imp 3386 76
all 3387
imp 3388 76
imp 3378 3389
spec 153 17 931
spec 3390 1 3391
mp 108 3392 931
subst 3151 171 5 3193 3393
mp 2111 931 3394
intro 3395
mp 3120 3385 3396
mp 549 3374 3397
subst 3372 171 5 3193 3398
mp 3368 931 3399
intro 3400
gen 3401
mp 174 3177 3402
intro 3403
dne 3404
mp 3345 931 3405
intro 3406
= 8 224
imp 3408 76
all 3409
imp 3410 76
spec 84 6 931
subst 3411 0 1 3311 3412
mp 3345 931 3413
intro 3414
mp 170 3407 3415
intro 3416
dne 3417
intro 3418
gen 3419
intro 3420
gen 3421
mp 3349 3364 3422
mp 185 3340 3423
intro 3424
= 171 0
imp 3426 76
= 6 171
imp 3428 76
all 3429
imp 3430 76
imp 3427 3431
imp 176 3432
all 3433
= 0 0
imp 3435 76
= 0 171
imp 3437 76
all 3438
imp 3439 76
imp 3436 3440
ind 176
refl 0
law 3443
mp 3435 931 3444
intro 3445
dne 3446
intro 3447
mp 3441 3442 3448
= 171 171
spec 3429 1 931
refl 171
law 3452
mp 3450 3451 3453
intro 3454
intro 3455
intro 3456
gen 3457
mp 3434 3449 3458
mp 177 3425 3459
intro 3460
mp 164 3157 931
spec 97 1 931
spec 96 5 3463
subst 941 5 1 931 1036
mp 1039 3464 3465
mp 182 3462 3466
mp 3142 3143 3467
intro 3468
intro 3469
gen 3470
gen 3471
mp 168 3461 3472
intro 3473
nz 1
law 3475
+ 5 171
= 3477 3234
+ 1 6
= 3479 3232
= 6 0
imp 3480 3481
+ 1 146
= 3483 13
= 146 5
imp 3484 3485
all 3486
spec 46 171 931
spec 3487 0 3488
spec 3482 5 3489
+ 17 6
= 3491 1
+ 146 5
= 3493 1
= 1 3313
add0 5
law 3496
refl 3234
law 3498
subst 3495 3234 5 3497 3499
subst 3494 5 3234 3500 931
+ 319 13
= 1 3493
+ 319 17
+ 3504 5
= 3505 1
+ 319 18
= 3507 320
= 25 42
spec 15 5 931
spec 3509 1 3510
refl 3262
law 3512
subst 3508 8 13 3511 3513
+ 3504 1
+ 319 25
= 3515 3516
spec 3264 5 3265
spec 3517 1 3518
subst 3506 3262 3502 3514 3519
= 3493 13
= 146 1
spec 3509 319 3510
+ 17 319
= 1 3524
= 3524 1
s 3313
= 3527 171
refl 3235
law 3529
subst 3528 3234 5 3497 3530
addS 5 0
law 3532
subst 3526 3235 6 3531 3533
refl 3229
law 3535
subst 3525 3229 6 3534 3536
subst 3522 3229 3200 3523 3537
refl 7
law 3539
subst 3521 6 3200 3538 3540
subst 3494 3261 3502 3520 3541
subst 3503 7 3502 3542 3540
+ 5 320
+ 17 3200
= 3545 1
+ 17 320
= 3547 3516
+ 99 8
+ 5 100
= 3549 3550
all 3551
spec 34 5 931
spec 3552 319 3553
spec 3548 1 3554
subst 3546 3262 3502 3514 3555
= 3491 25
refl 3477
law 3558
subst 3557 171 320 3248 3559
subst 3492 3544 3502 3556 3560
subst 3492 3502 7 3543 3561
subst 3492 7 3234 3501 3562
mp 3478 3490 3563
mp 3426 3476 3564
mp 76 931 3565
intro 3566
gen 3567
mp 157 931 3568
intro 3569
dne 3570
intro 3571
gen 3572
mp 160 3474 3573
intro 3574
= 336 146
imp 3576 76
all 3577
imp 3578 76
spec 3577 1 931
+ 224 5
= 3581 171
= 1 122
refl 25
law 3584
subst 3583 25 5 931 3585
subst 941 5 25 3586 1036
= 3581 1
+ 319 42
s 25
s 122
= 1 3591
= 3591 1
+ 42 319
+ 5 99
+ 3595 319
= 3596 1
+ 1 3504
= 3544 3262
spec 34 1 931
spec 33 319 3600
spec 3599 17 3601
+ 1 3524
+ 5 3271
= 3604 8
= 100 2569
spec 15 17 931
spec 3606 319 3607
refl 3603
law 3609
subst 3605 3524 3504 3608 3610
+ 3595 1
= 3612 3550
spec 23 1 931
spec 22 17 3614
spec 3613 319 3615
subst 3597 3603 3598 3611 3616
subst 3597 3598 3589 3602 3617
s 42
= 1 3596
+ 42 0
s 3621
+ 3595 0
s 3623
= 3624 171
add0 42
law 3626
refl 3622
law 3628
subst 3625 3621 42 3627 3629
addS 42 0
law 3631
subst 3597 3622 3619 3630 3632
refl 3594
law 3634
subst 3620 3594 3619 3633 3635
= 3591 171
spec 3606 1 3607
refl 3590
law 3639
subst 3637 25 42 3638 3640
subst 3593 3619 3594 3636 3641
subst 3593 3594 3589 3618 3642
subst 3592 3590 3589 3643 3640
+ 3254 5
= 3645 1
+ 319 122
= 3647 320
refl 3516
law 3649
subst 3648 25 42 3638 3650
= 3255 3203
spec 3264 17 3265
spec 3652 1 3653
subst 3646 3516 3589 3651 3654
= 3581 13
= 224 1
= 1 3271
= 3271 1
= 3277 171
refl 3527
law 3661
subst 3660 3313 17 3315 3662
addS 17 0
law 3664
subst 3659 3527 146 3663 3665
refl 3524
law 3667
subst 3658 3524 146 3666 3668
subst 3657 3524 3504 3608 3669
refl 147
law 3671
subst 3656 146 3504 3670 3672
subst 3588 3515 3589 3655 3673
subst 3588 3589 3590 3644 3674
subst 3582 25 5 3587 3675
mp 148 3580 3676
intro 3677
mp 3579 931 3678
intro 3679
gen 3680
mp 94 931 3681
intro 3682
dne 3683
intro 3684
gen 3685
gen 3686
mp 154 3575 3687
intro 3688
* 203 99
+ 3690 1
= 3691 133
imp 3692 76
all 3693
imp 3694 76
* 411 114
+ 3696 1
= 3697 3690
imp 3698 76
all 3699
imp 3700 76
* 5 99
* 114 1
+ 3702 3703
+ 3690 3704
= 3705 133
spec 3699 3704 931
* 17 114
+ 3708 57
+ 3696 3709
* 1 99
= 3710 3711
+ 203 5
+ 411 17
= 1 3714
refl 3713
law 3716
subst 3715 3713 114 931 3717
subst 829 114 3713 3718 1047
* 3714 5
+ 3708 3720
+ 3696 3721
* 3714 1
= 3722 3723
= 1 3204
refl 100
law 3726
subst 3725 100 17 931 3727
subst 642 17 100 3728 3190
= 3722 1
* 1 203
* 99 203
+ 3702 3732
+ 3731 3733
+ 57 3734
* 3713 100
* 3714 3204
= 1 3737
= 3737 1
+ 5 203
* 3740 2569
+ 17 411
+ 5 114
* 3742 3743
= 3744 1
+ 57 3702
+ 3731 3732
+ 3746 3747
* 5 17
+ 3749 3708
* 5 411
* 114 411
+ 3751 3752
+ 3750 3753
= 3754 1
+ 3702 3747
+ 57 3756
+ 3708 3753
+ 3749 3758
+ 3749 1
= 3759 3760
+ 3751 1
+ 3708 3762
+ 3708 1
+ 3751 3764
= 3763 3765
+ 3732 8
+ 3732 1
+ 5 3768
= 3767 3769
all 3770
spec 34 3702 931
spec 3771 3731 3772
spec 3766 3732 3773
refl 3757
law 3775
subst 3761 3756 3734 3774 3776
+ 3750 1
+ 3749 3764
= 3778 3779
* 17 99
+ 3781 5
+ 3782 1
+ 3781 8
= 3783 3784
all 3785
spec 23 57 931
spec 3786 3702 3787
spec 3780 3747 3788
subst 3755 3757 3735 3777 3789
* 5 2569
* 203 2569
+ 3791 3792
* 17 3743
* 411 3743
+ 3794 3795
= 3796 1
+ 3746 3792
+ 3750 3795
= 3799 3778
= 3795 1
* 203 1
+ 3802 3690
* 411 5
+ 3804 3696
= 3805 1
+ 3731 3690
+ 3751 3696
= 3808 3762
* 411 1
* 1 411
= 3810 3811
spec 59 203 931
spec 3812 99 3813
refl 3807
law 3815
subst 3809 3690 3732 3814 3816
+ 1 3696
= 3805 3818
spec 3812 1 3813
refl 3803
law 3821
subst 3819 3802 3731 3820 3822
subst 3806 3807 3747 3817 3823
* 411 8
+ 3804 3810
= 3825 3826
* 359 8
* 359 5
* 359 1
+ 3829 3830
= 3828 3831
all 3832
spec 67 203 931
spec 3833 1 3834
spec 3827 99 3835
subst 3801 3803 3747 3824 3836
refl 3798
law 3838
subst 3800 3792 3747 3837 3839
+ 1 3795
= 3796 3841
= 3794 1
+ 52 3702
+ 62 3708
+ 1 3708
= 3845 3846
* 1 17
= 63 3848
spec 59 5 931
spec 3849 1 3850
refl 3844
law 3852
subst 3847 52 57 3851 3853
* 99 8
* 99 1
+ 135 3856
= 3855 3857
all 3858
spec 67 5 931
spec 3859 1 3860
spec 65 99 3861
subst 3843 3844 3746 3854 3862
refl 3793
law 3864
subst 3842 3791 3746 3863 3865
subst 3797 3798 3748 3840 3866
* 3742 1
+ 63 3810
= 3868 3869
* 122 1
+ 3856 52
= 3871 3872
all 3873
spec 73 5 931
spec 3874 203 3875
spec 3870 2569 3876
subst 3745 3793 3748 3867 3877
subst 3745 3748 3735 3790 3878
* 3740 100
* 3742 3204
= 3881 3868
refl 3880
law 3883
subst 3882 100 2569 3209 3884
* 1 3204
= 3737 3886
+ 1 411
= 1422 3888
spec 15 203 931
spec 3889 5 3890
refl 3736
law 3892
subst 3887 3713 3740 3891 3893
subst 3739 3880 3741 3885 3894
subst 3739 3741 3735 3879 3895
subst 3738 3736 3735 3896 3893
+ 3731 3702
+ 57 3898
+ 3732 3899
+ 3751 3708
+ 3749 3901
+ 3752 3902
= 3903 1
+ 3732 3898
+ 57 3905
+ 3752 3901
+ 3749 3907
= 3908 3760
= 3907 1
+ 3732 3702
+ 3731 3911
+ 3752 3708
+ 3751 3913
= 3914 3762
+ 3752 1
+ 1 3752
= 3916 3917
spec 15 3732 931
spec 3918 3702 3919
refl 3912
law 3921
subst 3915 3911 3733 3920 3922
+ 3752 3762
+ 3751 3916
= 3924 3925
* 203 359
+ 3927 8
+ 3927 1
+ 5 3929
= 3928 3930
all 3931
spec 34 3732 931
spec 3932 3731 3933
spec 3926 3702 3934
subst 3910 3912 3734 3923 3935
refl 3906
law 3937
subst 3909 3905 3734 3936 3938
+ 3752 3760
+ 3749 3916
= 3940 3941
spec 3932 57 3933
spec 3942 3898 3943
subst 3904 3906 3735 3939 3944
* 3713 1
+ 3702 3946
+ 3732 3947
+ 3752 3721
= 3949 3916
= 3721 1
+ 57 3731
+ 3702 3952
+ 3749 3751
+ 3708 3954
= 3955 1
+ 3702 3731
+ 57 3957
+ 3708 3751
+ 3749 3959
= 3960 3760
= 3764 3846
spec 15 3702 931
spec 3962 3731 3963
refl 3958
law 3965
subst 3961 3957 3898 3964 3966
+ 3708 3760
= 3968 3779
spec 3771 57 3772
spec 3969 3731 3970
subst 3956 3958 3899 3967 3971
= 3721 3764
= 3720 1
* 3740 1
* 3742 5
= 3976 1
+ 52 3802
+ 62 3804
= 3979 1
+ 57 3802
+ 3749 3804
= 3982 3760
refl 3981
law 3984
subst 3983 3802 3731 3820 3985
+ 1 3804
= 3979 3987
refl 3978
law 3989
subst 3988 52 57 3851 3990
subst 3980 3981 3952 3986 3991
spec 3870 1 3876
subst 3977 3978 3952 3992 3993
= 3720 57
refl 3946
law 3996
subst 3995 3713 3740 3891 3997
subst 3974 3975 3952 3994 3998
refl 3947
law 4000
subst 3973 3946 3952 3999 4001
subst 3951 3953 3899 3972 4002
refl 3948
law 4004
subst 3950 3947 3899 4003 4005
+ 1 3721
= 3722 4007
+ 3690 3947
refl 4009
law 4010
subst 4008 3690 3732 3814 4011
subst 3730 3948 3900 4006 4012
subst 3730 3900 3735 3945 4013
subst 3730 3735 3736 3897 4014
subst 3724 100 17 3729 4015
subst 3712 3713 114 3719 4016
mp 3706 3707 4017
intro 4018
mp 3701 931 4019
intro 4020
gen 4021
mp 103 931 4022
intro 4023
dne 4024
mp 3695 931 4025
intro 4026
gen 4027
mp 118 931 4028
intro 4029
dne 4030
intro 4031
intro 4032
gen 4033
gen 4034
gen 4035
gen 4036
mp 145 3689 4037
intro 4038
+ 203 99
+ 4040 1
= 4041 120
imp 4042 76
all 4043
imp 4044 76
+ 411 114
+ 4046 1
= 4047 4040
imp 4048 76
all 4049
imp 4050 76
+ 4040 8
= 4052 120
spec 4049 8 931
+ 4046 18
= 4055 2569
+ 3714 1
= 4055 4057
= 4055 1
+ 99 203
+ 5 4060
+ 1 4061
+ 3713 100
+ 3714 3204
= 1 4064
= 4064 1
+ 3740 2569
+ 3742 3743
= 4068 1
+ 1 4060
+ 5 4070
spec 3552 1 3553
spec 32 4060 4072
+ 203 2569
+ 5 4074
+ 411 3743
+ 17 4076
= 4077 25
= 4076 1
+ 1 4040
+ 5 4046
= 4081 8
spec 3889 99 3890
refl 4080
law 4084
subst 4082 4040 4060 4083 4085
+ 411 8
+ 5 1422
= 4087 4088
+ 359 8
+ 5 2092
= 4090 4091
all 4092
spec 34 203 931
spec 4093 1 4094
spec 4089 99 4095
subst 4079 4080 4070 4086 4096
refl 4075
law 4098
subst 4078 4074 4070 4097 4099
+ 3742 1
+ 17 1422
= 4101 4102
+ 122 1
= 4104 3549
all 4105
spec 23 5 931
spec 4106 203 4107
spec 4103 2569 4108
subst 4069 4075 4071 4100 4109
subst 4069 4071 4062 4073 4110
+ 3740 100
+ 3742 3204
= 4113 4101
refl 4112
law 4115
subst 4114 100 2569 3209 4116
+ 1 3204
= 4064 4118
refl 4063
law 4120
subst 4119 3713 3740 3891 4121
subst 4066 4112 4067 4117 4122
subst 4066 4067 4062 4111 4123
subst 4065 4063 4062 4124 4121
+ 4060 13
+ 114 411
+ 5 17
+ 4127 4128
= 4129 1
+ 1 3740
+ 99 4131
+ 5 3742
+ 114 4133
= 4134 1
+ 99 3740
+ 1 4136
+ 114 3742
+ 5 4138
= 4139 8
+ 114 25
+ 17 115
= 4141 4142
spec 3219 5 3220
spec 4143 203 4144
refl 4137
law 4146
subst 4140 4136 4061 4145 4147
+ 114 8
+ 5 115
= 4149 4150
spec 3219 1 3220
spec 4151 3740 4152
subst 4135 4137 4062 4148 4153
+ 203 13
+ 99 4155
+ 411 4128
+ 114 4157
= 4158 115
= 4157 1
+ 1 3713
+ 5 3714
= 4162 8
refl 4161
law 4164
subst 4163 3713 3740 3891 4165
spec 4089 5 4095
subst 4160 4161 4131 4166 4167
refl 4156
law 4169
subst 4159 4155 4131 4168 4170
+ 4127 1
+ 114 1422
= 4172 4173
+ 3713 1
= 4175 3216
all 4176
spec 23 99 931
spec 4177 203 4178
spec 4174 13 4179
subst 4130 4156 4132 4171 4180
subst 4130 4132 4062 4154 4181
+ 4060 8
+ 4127 18
= 4184 4172
refl 4183
law 4186
subst 4185 8 13 3511 4187
+ 1 18
= 4055 4189
refl 4052
law 4191
subst 4190 4040 4060 4083 4192
subst 4059 4183 4126 4188 4193
subst 4059 4126 4062 4182 4194
subst 4059 4062 4063 4125 4195
subst 4058 100 17 3729 4196
subst 4056 3713 114 3719 4197
mp 4053 4054 4198
intro 4199
mp 4051 931 4200
intro 4201
gen 4202
mp 103 931 4203
intro 4204
dne 4205
mp 4045 931 4206
intro 4207
gen 4208
mp 118 931 4209
intro 4210
dne 4211
intro 4212
intro 4213
gen 4214
gen 4215
gen 4216
gen 4217
mp 132 4039 4218
intro 4219
= 115 17
imp 4221 76
all 4222
imp 4223 76
= 966 99
imp 4225 76
all 4226
imp 4227 76
= 4149 17
spec 4226 8 931
+ 203 18
= 4231 1
= 4231 13
+ 203 17
= 1 4234
refl 3204
law 4236
subst 4235 3204 99 931 4237
refl 99
law 4239
subst 468 99 3204 4238 4240
+ 1 3743
+ 3204 1
+ 4234 5
= 1 4244
= 4244 1
+ 3743 1
+ 17 203
+ 4248 5
= 4249 1
+ 5 2568
spec 32 114 4072
+ 17 3713
= 4253 25
= 966 2573
spec 15 114 931
spec 4255 1 4256
refl 4150
law 4258
subst 4254 115 2568 4257 4259
+ 4248 1
+ 17 966
= 4261 4262
spec 4106 114 4107
spec 4263 1 4264
subst 4250 4150 4251 4260 4265
subst 4250 4251 4242 4252 4266
= 4244 13
spec 4255 5 4256
refl 4243
law 4270
subst 4268 3204 3743 4269 4271
subst 4246 4247 4242 4267 4272
subst 4245 4243 4242 4273 4271
+ 114 13
+ 203 4128
= 4276 1
+ 5 4234
= 4278 8
refl 4118
law 4280
subst 4279 3204 3743 4269 4281
all 4089
spec 34 114 931
spec 4283 1 4284
spec 3218 5 4285
subst 4277 4118 4242 4282 4286
= 4231 966
refl 4149
law 4289
subst 4288 8 13 3511 4290
subst 4232 4275 4242 4287 4291
subst 4232 4242 4243 4274 4292
subst 4233 3204 99 4241 4293
subst 4232 100 17 3729 4294
mp 4229 4230 4295
intro 4296
mp 4228 931 4297
intro 4298
gen 4299
mp 103 931 4300
intro 4301
dne 4302
mp 4224 931 4303
intro 4304
gen 4305
mp 103 931 4306
intro 4307
dne 4308
intro 4309
intro 4310
gen 4311
gen 4312
gen 4313
mp 113 4220 4314
intro 4315
= 3234 1
spec 93 0 931
= 3313 1
subst 4319 5 1 931 3497
mp 4317 4318 4320
intro 4321
intro 4322
gen 4323
gen 4324
mp 98 4316 4325
intro 4326
= 3226 171
spec 87 319 931
= 1 6
subst 4330 171 320 3248 3453
subst 3231 320 171 4331 3228
mp 4328 4329 4332
intro 4333
gen 4334
mp 90 4327 4335
intro 4336
spec 82 1 931
spec 3 1 931
mp 3 4338 4339
intro 4340
gen 4341
mp 85 4337 4342
intro 4343
= 3232 1
spec 77 0 931
mp 4345 4346 3238
intro 4347
gen 4348
mp 80 4344 4349
intro 4350
+ 99 17
* 4352 5
= 4353 1
* 1 18
* 5 4352
= 4356 1
+ 3848 57
+ 3702 3749
= 4359 1
+ 63 57
+ 135 3749
+ 135 1
= 4362 4363
spec 59 1 931
spec 58 5 4365
refl 4361
law 4367
subst 4364 57 52 4366 4368
+ 1 3749
= 4359 4370
spec 58 17 4365
refl 4358
law 4373
subst 4371 3848 63 4372 4374
subst 4360 4361 70 4369 4375
* 5 100
+ 3702 52
= 4377 4378
spec 67 1 931
spec 66 17 4380
spec 4379 5 4381
subst 4357 4358 70 4376 4382
* 4352 1
* 1 4352
= 4384 4385
spec 59 18 931
spec 4386 1 4387
subst 4354 4355 70 4383 4388
gen 4389
gen 4390
gen 4391
mp 74 4351 4392
intro 4393
* 17 3477
* 17 171
+ 62 4396
= 4395 4397
imp 65 4398
all 4399
* 5 3232
* 5 0
+ 52 4402
= 4401 4403
ind 65
* 17 3234
= 4406 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 4410 4411
* 17 0
= 1 4413
mul0 5
law 4415
refl 4402
law 4417
subst 4414 4402 0 4416 4418
refl 4409
law 4420
subst 4412 0 4402 4419 4421
= 1 4410
add0 52
law 4424
subst 4423 4409 52 4425 4421
subst 4408 4409 4403 4422 4426
= 4406 63
refl 4401
law 4429
subst 4428 3232 1 3238 4430
subst 4407 52 4403 4427 4431
mp 4404 4405 4432
* 99 3491
= 4434 1
* 17 9
* 99 367
= 4437 1
+ 61 17
* 99 18
+ 4440 99
= 4441 1
+ 64 17
* 99 17
+ 4444 135
+ 4445 99
= 4446 1
+ 63 17
+ 62 4448
+ 135 99
+ 4444 4450
+ 4444 1
= 4451 4452
* 99 6
= 1 4454
mulS 17 1
law 4456
refl 4396
law 4458
subst 4455 4396 4448 4457 4459
refl 4449
law 4461
subst 4453 4448 4396 4460 4462
+ 4445 1
+ 4444 4363
= 4464 4465
* 114 99
+ 4467 5
+ 4468 1
+ 4467 8
= 4469 4470
all 4471
spec 23 62 931
spec 4472 63 4473
spec 4466 17 4474
subst 4447 4449 4397 4463 4475
= 4441 2569
refl 4439
law 4478
subst 4477 61 64 931 4479
subst 4442 4443 4397 4476 4480
mulS 17 8
law 4482
subst 4438 4439 4397 4481 4483
= 4434 3856
addS 5 1
law 4486
refl 4395
law 4488
subst 4485 3477 9 4487 4489
subst 4435 4436 4397 4484 4490
intro 4491
gen 4492
mp 4400 4433 4493
gen 4494
gen 4495
mp 68 4394 4496
intro 4497
* 5 171
* 171 5
= 4499 4500
imp 58 4501
all 4502
* 1 0
= 4504 48
ind 58
= 4402 1
* 0 5
= 1 4508
spec 49 1 931
refl 48
law 4511
subst 4509 48 0 4510 4512
mul0 1
law 4514
subst 4507 0 48 4513 4515
mp 4505 4506 4516
* 17 6
= 4518 1
+ 52 5
+ 62 17
= 4521 1
+ 57 5
* 6 17
= 1 4524
spec 55 1 931
spec 54 5 4526
refl 4500
law 4528
subst 4525 4500 4523 4527 4529
= 4521 42
refl 4520
law 4532
subst 4531 52 57 931 4533
subst 4522 4523 4500 4530 4534
mulS 5 1
law 4536
subst 4519 4520 4500 4535 4537
intro 4538
gen 4539
mp 4503 4517 4540
gen 4541
mp 60 4498 4542
intro 4543
* 6 171
+ 4499 171
= 4545 4546
imp 54 4547
all 4548
* 171 0
+ 4504 0
= 4550 4551
ind 54
* 6 0
= 4554 1
= 0 1
+ 4402 0
= 1 4557
add0 4504
law 4559
refl 4551
law 4561
subst 4558 4551 4504 4560 4562
= 1 4402
refl 4504
law 4565
subst 4564 4504 0 4515 4566
subst 4556 4504 4551 4563 4567
mul0 171
law 4569
subst 4555 0 4551 4568 4570
mp 4552 4553 4571
* 146 6
= 4573 1
+ 51 6
* 146 5
+ 4576 146
= 4577 1
+ 53 6
+ 62 5
+ 4580 146
= 4581 1
+ 53 5
s 4583
+ 4580 17
s 4585
= 4586 1
+ 4520 1
s 4588
+ 4521 5
s 4590
= 4591 1
+ 4520 171
+ 4521 6
= 4594 3479
= 1 4518
refl 4499
law 4597
subst 4596 4499 4520 4537 4598
refl 4593
law 4600
subst 4595 4520 4499 4599 4601
= 1 4594
addS 4520 1
law 4604
subst 4603 4593 4589 4605 4601
subst 4592 4593 4546 4602 4606
= 4586 171
+ 4580 1
+ 4411 5
= 4609 4610
+ 4444 5
+ 4612 1
+ 4452 5
= 4613 4614
all 4615
spec 29 52 931
spec 4616 1 4617
spec 4611 5 4618
refl 4584
law 4620
subst 4608 4583 4588 4619 4621
subst 4587 4589 4546 4607 4622
addS 53 5
law 4624
subst 4582 4584 4546 4623 4625
= 4577 3483
refl 4575
law 4628
subst 4627 51 53 931 4629
subst 4578 4579 4546 4626 4630
mulS 6 1
law 4632
subst 4574 4575 4546 4631 4633
intro 4634
gen 4635
mp 4549 4572 4636
gen 4637
mp 56 4544 4638
intro 4639
* 0 171
= 4641 0
imp 49 4642
all 4643
* 0 0
= 4645 0
ind 49
mul0 0
law 4648
mp 4646 4647 4649
* 0 6
= 4651 1
+ 48 0
+ 4508 0
= 4654 1
add0 48
law 4656
subst 4655 48 0 931 4657
mulS 0 1
law 4659
subst 4652 4653 0 4658 4660
intro 4661
gen 4662
mp 4644 4650 4663
mp 50 4640 4664
intro 4665
= 100 25
imp 4667 2565
= 115 8
= 114 5
imp 4669 4670
all 4671
spec 40 17 931
spec 4672 5 4673
spec 4668 1 4674
= 122 1
= 3595 1
spec 14 5 3227
subst 4677 13 8 4678 931
subst 4676 42 8 4679 3638
mp 36 4675 4680
intro 4681
gen 4682
gen 4683
gen 4684
mp 47 4666 4685
intro 4686
+ 17 171
= 4688 3477
imp 4689 37
imp 38 4690
all 4691
= 3234 3232
imp 4693 91
ind 38
subst 4319 3232 1 3238 931
subst 2394 3234 1 4696 3500
intro 4697
mp 4694 4695 4698
= 3590 9
inj 25 8
law 4701
+ 99 6
= 4703 1
subst 4704 3477 9 4487 931
= 1 4703
addS 17 1
law 4707
refl 4688
law 4709
subst 4706 4688 3590 4708 4710
subst 3593 4688 9 4705 4711
mp 4700 4702 4712
mp 36 931 4713
intro 4714
intro 4715
gen 4716
mp 4692 4699 4717
gen 4718
gen 4719
mp 41 4687 4720
intro 4721
+ 99 18
= 4723 1
+ 4352 5
= 4725 1
+ 4128 1
+ 17 99
+ 4728 1
+ 17 100
= 4729 4730
spec 4106 17 4107
spec 4731 1 4732
= 4725 13
spec 3606 5 3607
refl 19
law 4736
subst 4734 18 4128 4735 4737
subst 4726 4727 31 4733 4738
= 1 4725
+ 4352 1
+ 99 25
= 4741 4742
= 4243 4149
all 4744
spec 23 17 931
spec 4745 5 4746
spec 4743 1 4747
subst 4740 19 20 4748 4737
subst 4724 19 31 4739 4749
gen 4750
gen 4751
gen 4752
mp 35 4722 4753
intro 4754
+ 17 13
+ 122 17
= 1 4757
spec 4745 1 4746
spec 4105 5 4759
refl 26
law 4761
subst 4758 26 4756 4760 4762
= 4723 100
refl 20
law 4765
subst 4764 8 13 3511 4766
subst 4724 4756 26 4763 4767
subst 4726 20 26 4768 4748
gen 4769
gen 4770
gen 4771
mp 30 4755 4772
intro 4773
+ 18 171
+ 17 3477
= 4775 4776
imp 21 4777
all 4778
+ 8 0
+ 5 3232
= 4780 4781
ind 21
+ 18 0
= 4784 1
= 18 25
= 1 3234
refl 3232
law 4788
subst 4787 3232 1 3238 4789
refl 8
law 4791
subst 4786 1 3232 4790 4792
add0 8
law 4794
subst 4785 8 4781 4793 4795
mp 4782 4783 4796
+ 4352 6
= 4798 1
s 19
s 4725
= 4801 1
s 20
s 4723
= 4804 1
+ 17 9
+ 99 367
= 4807 100
= 1 3491
subst 4809 3477 9 4487 3559
refl 4806
law 4811
subst 4808 9 3477 4810 4812
= 1 4807
addS 17 8
law 4815
subst 4814 4806 4803 4816 4812
subst 4805 4806 4776 4813 4817
= 4801 171
refl 4800
law 4820
subst 4819 19 20 931 4821
subst 4802 4803 4776 4818 4822
addS 18 1
law 4824
subst 4799 4800 4776 4823 4825
intro 4826
gen 4827
mp 4779 4797 4828
gen 4829
gen 4830
mp 24 4774 4831
intro 4832
+ 171 5
= 3477 4834
imp 14 4835
all 4836
= 3232 2
ind 14
+ 0 5
= 1 4840
refl 2
law 4842
subst 4841 2 1 4339 4843
subst 4317 1 2 4844 3238
mp 4838 4839 4845
= 367 1
s 13
+ 6 17
= 1 4849
spec 11 1 931
spec 10 5 4851
refl 4834
law 4853
subst 4850 4834 4848 4852 4854
= 367 171
refl 9
law 4857
subst 4856 8 13 931 4858
subst 4847 4848 4834 4855 4859
subst 3492 9 4834 4860 4487
intro 4861
gen 4862
mp 4837 4846 4863
gen 4864
mp 16 4833 4865
intro 4866
+ 6 171
s 3477
= 4868 4869
imp 10 4870
all 4871
+ 171 0
= 4873 3233
ind 10
+ 6 0
= 4876 1
subst 3428 1 3232 4790 3453
add0 171
law 4879
subst 4877 171 3233 4878 4880
mp 4874 4875 4881
+ 146 6
= 4883 1
s 7
s 3493
= 4886 1
s 9
s 367
= 4889 171
refl 4888
law 4891
subst 4890 9 3477 4810 4892
= 4886 171
refl 4885
law 4895
subst 4894 7 9 931 4896
subst 4887 4888 4869 4893 4897
addS 6 1
law 4899
subst 4884 4885 4869 4898 4900
intro 4901
gen 4902
mp 4872 4882 4903
gen 4904
mp 12 4867 4905
intro 4906
+ 0 171
= 4908 171
imp 3 4909
all 4910
+ 0 0
= 4912 0
ind 3
mp 4913 4914 1460
+ 0 6
= 4916 1
s 2
s 4840
= 4919 171
refl 4918
law 4921
subst 4920 2 1 931 4922
addS 0 1
law 4924
subst 4917 4918 171 4923 4925
intro 4926
gen 4927
mp 4911 4915 4928
mp 4 4907 4929"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((∀ n4 : Nat, (((((((∀ n5 : Nat, ((((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n5 : Nat, ((((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) → False)) → False) → (((∀ n5 : Nat, ((n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, ((((Nat.succ n5) + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((((((∀ n8 : Nat, ((((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)) → False)) → False) → False)) → False) → (((((((n5 = n0) → (n7 = n1)) → ((((n5 = n0) → False) → (n7 = 0)) → False)) → False) → (((((∀ n8 : Nat, ((((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) → False)) → False) → (((∀ n8 : Nat, ((n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = n1))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, (∃ n4 : Nat, (((∃ n5 : Nat, (((Nat.succ 0) + n5) = (Nat.succ ((Nat.succ 0) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ 0) * n4))) + 0)))) ∧ (((∃ n5 : Nat, (((Nat.succ n2) + n5) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n4)))) ∧ (∃ n5 : Nat, (n3 = ((n5 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n4))) + n2)))) ∧ (∀ n5 : Nat, ((∃ n6 : Nat, (((Nat.succ n5) + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (((∃ n8 : Nat, (((Nat.succ n6) + n8) = (Nat.succ ((Nat.succ n5) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ n5) * n4))) + n6)))) ∧ ((((n5 = n0) → (n7 = n1)) ∧ (((n5 = n0) → False) → (n7 = 0))) ∧ ((∃ n8 : Nat, (((Nat.succ (n6 + n7)) + n8) = (Nat.succ ((Nat.succ (Nat.succ n5)) * n4)))) ∧ (∃ n8 : Nat, (n3 = ((n8 * (Nat.succ ((Nat.succ (Nat.succ n5)) * n4))) + (n6 + n7))))))))))))))) → (n2 = n1))))) :=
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
