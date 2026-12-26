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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
imp 7 4
s 0
+ 9 1
v n3
= 10 11
imp 12 4
all 13
imp 14 4
z
= 1 16
imp 15 17
+ 11 1
= 19 0
imp 20 4
all 21
imp 22 4
v n6
+ 24 11
v n7
= 25 26
s 16
s 28
+ 29 1
v n1
* 28 31
s 32
= 30 33
imp 34 4
all 35
imp 36 4
v n2
* 1 33
+ 39 28
= 38 40
imp 41 4
all 42
imp 43 4
imp 44 4
imp 37 45
imp 46 4
s 38
+ 48 1
v n12
= 49 50
imp 51 4
all 52
imp 53 4
s 31
+ 55 1
* 48 11
s 57
= 56 58
imp 59 4
all 60
imp 61 4
* 1 58
+ 63 31
= 0 64
imp 65 4
all 66
imp 67 4
imp 68 4
imp 62 69
imp 70 4
* 48 31
s 72
+ 73 1
s 48
* 75 11
s 76
= 74 77
imp 78 4
all 79
imp 80 4
* 1 77
+ 82 72
= 0 83
imp 84 4
all 85
imp 86 4
imp 87 4
imp 81 88
imp 89 4
imp 71 90
imp 54 91
all 92
all 93
v n5
s 95
+ 96 1
v n10
s 98
* 99 31
s 100
= 97 101
imp 102 4
all 103
imp 104 4
* 1 101
+ 106 95
= 38 107
imp 108 4
all 109
imp 110 4
imp 111 4
imp 105 112
imp 113 4
imp 114 4
imp 94 115
imp 116 4
imp 117 4
imp 47 118
imp 119 4
imp 120 4
all 121
imp 122 4
imp 123 4
all 124
imp 125 4
v n11
= 49 127
imp 128 4
all 129
imp 130 4
imp 131 91
all 132
all 133
v n9
s 135
* 136 31
s 137
= 10 138
imp 139 4
all 140
imp 141 4
* 1 138
+ 143 0
= 38 144
imp 145 4
all 146
imp 147 4
imp 148 4
imp 142 149
imp 150 4
imp 151 4
imp 134 152
imp 153 4
imp 154 4
imp 47 155
imp 156 4
imp 157 4
all 158
imp 159 4
imp 160 4
all 161
imp 162 4
v n8
= 49 164
imp 165 4
all 166
imp 167 4
imp 168 91
all 169
all 170
s 11
+ 172 1
s 24
* 174 31
s 175
= 173 176
imp 177 4
all 178
imp 179 4
* 1 176
+ 181 11
= 38 182
imp 183 4
all 184
imp 185 4
imp 186 4
imp 180 187
imp 188 4
imp 189 4
imp 171 190
imp 191 4
imp 192 4
imp 47 193
imp 194 4
imp 195 4
all 196
imp 197 4
imp 198 4
all 199
imp 200 4
* 31 1
* 202 0
= 203 38
imp 204 4
imp 201 205
imp 206 4
imp 207 4
imp 163 208
imp 209 4
imp 210 4
imp 126 211
imp 212 4
imp 213 4
imp 27 214
imp 215 4
imp 216 4
all 217
imp 218 4
imp 219 4
all 220
imp 221 4
imp 222 4
all 223
imp 224 4
imp 225 4
all 226
imp 227 4
imp 23 228
imp 229 4
imp 18 230
imp 231 4
s 26
+ 233 1
= 234 26
imp 235 4
all 236
imp 237 4
imp 238 17
+ 26 1
= 240 26
imp 241 4
all 242
imp 243 4
+ 98 11
= 245 98
v n15
= 49 247
imp 248 4
all 249
imp 250 4
imp 251 91
all 252
all 253
v n13
s 255
* 256 31
s 257
= 97 258
imp 259 4
all 260
imp 261 4
* 1 258
+ 263 95
= 38 264
imp 265 4
all 266
imp 267 4
imp 268 4
imp 262 269
imp 270 4
imp 271 4
imp 254 272
imp 273 4
imp 274 4
imp 47 275
imp 276 4
imp 277 4
all 278
imp 279 4
imp 280 4
all 281
imp 282 4
= 10 258
imp 284 4
all 285
imp 286 4
+ 263 0
= 38 288
imp 289 4
all 290
imp 291 4
imp 292 4
imp 287 293
imp 294 4
imp 295 4
imp 254 296
imp 297 4
imp 298 4
imp 47 299
imp 300 4
imp 301 4
all 302
imp 303 4
imp 304 4
all 305
imp 306 4
imp 307 208
imp 308 4
imp 309 4
imp 283 310
imp 311 4
imp 312 4
imp 246 313
imp 314 4
imp 315 4
all 316
imp 317 4
imp 318 4
all 319
imp 320 4
imp 321 4
all 322
imp 323 4
imp 324 4
all 325
imp 326 4
imp 244 327
imp 328 4
imp 239 329
imp 330 4
= 26 2
imp 332 4
all 333
imp 334 4
= 38 1
imp 335 336
imp 335 4
= 38 16
imp 338 339
imp 340 4
imp 337 341
imp 342 4
imp 343 4
imp 331 344
imp 345 4
imp 346 4
all 347
imp 348 4
+ 174 1
= 350 95
imp 351 4
all 352
imp 353 4
imp 354 17
+ 95 1
= 356 24
imp 357 4
all 358
imp 359 4
+ 164 11
= 361 135
v n14
= 49 363
imp 364 4
all 365
imp 366 4
imp 367 91
all 368
all 369
s 50
* 371 31
s 372
= 97 373
imp 374 4
all 375
imp 376 4
* 1 373
+ 378 95
= 38 379
imp 380 4
all 381
imp 382 4
imp 383 4
imp 377 384
imp 385 4
imp 386 4
imp 370 387
imp 388 4
imp 389 4
imp 47 390
imp 391 4
imp 392 4
all 393
imp 394 4
imp 395 4
all 396
imp 397 4
= 49 255
imp 399 4
all 400
imp 401 4
imp 402 91
all 403
all 404
s 127
* 406 31
s 407
= 10 408
imp 409 4
all 410
imp 411 4
* 1 408
+ 413 0
= 38 414
imp 415 4
all 416
imp 417 4
imp 418 4
imp 412 419
imp 420 4
imp 421 4
imp 405 422
imp 423 4
imp 424 4
imp 47 425
imp 426 4
imp 427 4
all 428
imp 429 4
imp 430 4
all 431
imp 432 4
imp 433 208
imp 434 4
imp 435 4
imp 398 436
imp 437 4
imp 438 4
imp 362 439
imp 440 4
imp 441 4
all 442
imp 443 4
imp 444 4
all 445
imp 446 4
imp 447 4
all 448
imp 449 4
imp 450 4
all 451
imp 452 4
imp 360 453
imp 454 4
imp 355 455
imp 456 4
= 11 202
imp 458 4
imp 457 459
imp 460 4
imp 461 4
imp 349 462
imp 463 4
imp 464 4
all 465
imp 466 4
imp 467 4
all 468
imp 469 4
= 31 16
imp 470 471
imp 232 472
imp 8 473
all 474
all 475
all 476
all 477"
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
imp 186 89
imp 238 204
all 239
all 240
s 51
+ 242 1
* 51 5
s 244
= 243 245
imp 246 89
all 247
imp 248 89
* 1 245
+ 250 51
= 17 251
imp 252 89
all 253
imp 254 89
imp 255 89
imp 249 256
imp 257 89
= 169 0
imp 259 89
all 260
imp 261 89
* 168 112
s 263
= 7 264
imp 265 89
all 266
imp 267 89
* 1 264
+ 269 5
= 127 270
imp 271 89
all 272
imp 273 89
imp 274 89
imp 268 275
imp 276 89
* 168 5
s 278
+ 279 1
s 168
* 281 112
s 282
= 280 283
imp 284 89
all 285
imp 286 89
* 1 283
+ 288 278
= 127 289
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 277 296
imp 262 297
all 298
all 299
imp 258 89
imp 300 301
imp 302 89
imp 303 89
imp 258 304
imp 305 89
imp 306 89
all 307
imp 308 89
imp 309 89
all 310
imp 311 89
+ 51 1
= 313 6
imp 314 89
all 315
imp 316 89
all 317
= 313 17
imp 319 89
all 320
imp 321 89
= 313 5
imp 323 89
all 324
imp 325 89
= 313 69
imp 327 89
all 328
imp 329 89
imp 326 330
imp 322 331
all 332
all 333
* 112 1
= 335 17
imp 336 89
all 337
imp 338 89
= 335 69
imp 340 89
all 341
imp 342 89
imp 339 343
all 344
all 345
all 346
imp 173 108
all 348
all 349
= 25 69
imp 351 89
all 352
imp 353 89
imp 326 354
all 355
all 356
= 8 112
imp 358 89
all 359
imp 360 89
= 59 17
imp 362 89
all 363
imp 364 89
imp 361 365
imp 326 366
all 367
imp 121 89
imp 368 369
imp 370 89
imp 371 89
imp 326 372
imp 373 89
imp 374 89
all 375
imp 376 89
all 377
all 378
s 112
= 7 380
imp 381 89
all 382
imp 383 89
* 380 1
+ 385 5
= 386 17
imp 387 89
all 388
imp 389 89
imp 390 89
imp 384 391
imp 392 89
imp 393 89
all 394
imp 395 89
all 396
all 397
* 264 1
+ 399 5
= 400 127
imp 401 89
all 402
imp 403 89
imp 404 89
imp 268 405
imp 406 89
imp 407 277
all 408
all 409
all 410
all 411
imp 277 89
all 413
imp 414 89
all 415
all 416
all 417
imp 326 197
all 419
* 5 5
* 5 421
s 422
= 58 423
imp 424 89
all 425
imp 426 89
imp 326 427
all 428
* 112 17
* 430 59
* 148 70
= 431 432
all 433
all 434
all 435
all 436
= 313 127
imp 438 89
all 439
imp 440 89
= 8 127
imp 442 89
all 443
imp 444 89
v n5
= 59 446
imp 447 89
all 448
imp 449 89
imp 445 450
imp 326 451
all 452
= 25 112
imp 454 89
all 455
imp 456 89
* 168 446
s 458
* 459 5
* 380 446
s 461
* 462 1
s 463
= 460 464
imp 465 89
all 466
imp 467 89
imp 468 89
all 469
imp 470 89
imp 234 471
imp 457 472
imp 453 473
imp 441 474
all 475
all 476
all 477
all 478
s 70
* 5 480
+ 481 1
* 17 482
s 483
s 69
* 485 480
= 484 486
all 487
all 488
all 489
= 59 112
imp 491 89
all 492
imp 493 89
imp 204 494
imp 326 495
all 496
= 7 112
imp 498 89
all 499
imp 500 89
* 6 127
s 502
* 503 1
* 380 127
s 505
* 506 17
s 507
= 504 508
imp 509 89
all 510
imp 511 89
imp 501 512
all 513
imp 514 89
all 515
imp 516 89
imp 497 517
imp 322 518
all 519
all 520
s 385
+ 430 5
* 522 523
+ 17 524
* 1 523
+ 526 17
* 527 380
+ 528 5
= 525 529
all 530
all 531
all 532
all 533
= 169 506
imp 535 89
all 536
imp 537 89
* 1 506
+ 539 17
= 446 540
imp 541 89
all 542
imp 543 89
imp 544 89
imp 538 545
imp 546 89
* 506 1
= 548 5
imp 549 89
all 550
imp 551 89
+ 446 5
= 553 540
imp 554 89
all 555
imp 556 89
imp 557 89
imp 538 558
imp 559 89
imp 552 560
imp 547 561
all 562
all 563
all 564
all 565
all 566
= 313 112
imp 568 89
all 569
imp 570 89
= 59 127
imp 572 89
all 573
imp 574 89
imp 361 575
imp 326 576
all 577
= 5 540
imp 579 89
all 580
imp 581 89
imp 582 89
imp 538 583
imp 584 89
= 169 446
imp 586 89
all 587
imp 588 89
v n6
* 168 590
s 591
= 7 592
imp 593 89
all 594
imp 595 89
v n7
* 1 592
+ 598 5
= 597 599
imp 600 89
all 601
imp 602 89
imp 603 89
imp 596 604
imp 605 89
= 112 599
imp 607 89
all 608
imp 609 89
imp 610 89
imp 596 611
imp 612 89
imp 606 613
imp 589 614
all 615
all 616
imp 617 89
imp 585 618
imp 619 89
imp 620 89
all 621
imp 622 89
imp 361 623
imp 578 624
imp 571 625
all 626
all 627
all 628
all 629
imp 277 445
all 631
all 632
all 633
all 634
s 127
+ 636 1
s 446
= 637 638
imp 639 89
all 640
imp 641 89
* 636 5
+ 643 112
= 644 446
* 636 1
+ 646 17
= 647 446
imp 648 204
imp 645 649
imp 642 650
all 651
all 652
all 653
all 654
all 655
all 656
= 169 380
imp 658 89
all 659
imp 660 89
+ 385 17
= 662 127
imp 663 89
all 664
imp 665 89
imp 666 89
imp 661 667
imp 668 89
= 386 127
imp 670 89
all 671
imp 672 89
imp 673 89
imp 384 674
imp 675 89
imp 676 104
imp 669 677
all 678
all 679
all 680
all 681
imp 277 407
all 683
all 684
all 685
all 686
= 7 506
imp 688 89
all 689
imp 690 89
+ 539 5
= 446 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 691 697
imp 698 89
imp 699 104
imp 547 700
all 701
all 702
all 703
all 704
all 705
= 128 5
imp 707 89
all 708
imp 709 89
* 168 127
s 711
= 7 712
imp 713 89
all 714
imp 715 89
* 1 712
+ 717 5
= 112 718
imp 719 89
all 720
imp 721 89
imp 722 89
imp 716 723
imp 724 89
imp 606 725
imp 589 726
all 727
all 728
imp 729 89
all 730
imp 731 89
imp 710 732
imp 368 733
imp 326 734
all 735
all 736
all 737
all 738
+ 380 1
s 643
= 740 741
imp 742 89
all 743
imp 744 89
* 1 741
+ 746 112
= 17 747
imp 748 89
all 749
imp 750 89
imp 751 89
imp 745 752
imp 753 89
= 169 590
imp 755 89
all 756
imp 757 89
* 168 597
s 759
= 7 760
imp 761 89
all 762
imp 763 89
v n8
* 1 760
+ 766 5
= 765 767
imp 768 89
all 769
imp 770 89
imp 771 89
imp 764 772
imp 773 89
imp 774 277
imp 758 775
all 776
all 777
imp 778 89
imp 754 779
imp 780 89
imp 781 89
all 782
imp 783 89
imp 784 89
all 785
imp 786 89
all 787
all 788
all 789
all 790
* 168 765
s 792
= 7 793
imp 794 89
all 795
imp 796 89
v n9
* 1 793
+ 799 5
= 798 800
imp 801 89
all 802
imp 803 89
imp 804 89
imp 797 805
imp 806 89
imp 807 606
imp 589 808
all 809
all 810
= 169 112
imp 812 89
all 813
imp 814 89
= 446 718
imp 816 89
all 817
imp 818 89
imp 819 89
imp 716 820
imp 821 89
imp 822 606
imp 815 823
imp 811 824
all 825
all 826
all 827
all 828
all 829
all 830
all 831
imp 758 297
all 833
all 834
imp 754 89
imp 835 836
imp 837 89
imp 838 89
imp 258 839
imp 840 89
imp 841 89
all 842
imp 843 89
imp 844 89
all 845
imp 846 89
s 590
= 169 848
imp 849 89
all 850
imp 851 89
imp 852 297
all 853
all 854
* 636 112
s 856
+ 857 1
s 636
* 859 5
s 860
= 858 861
imp 862 89
all 863
imp 864 89
* 1 861
+ 866 856
= 17 867
imp 868 89
all 869
imp 870 89
imp 871 89
imp 865 872
imp 873 89
imp 874 89
imp 855 875
imp 876 89
imp 877 89
imp 258 878
imp 879 89
imp 880 89
all 881
imp 882 89
imp 883 89
all 884
imp 885 89
imp 847 886
all 887
all 888
imp 847 89
all 890
imp 891 89
all 892
= 740 245
imp 894 89
all 895
imp 896 89
+ 250 112
= 17 898
imp 899 89
all 900
imp 901 89
imp 902 89
imp 897 903
imp 904 89
imp 905 89
imp 300 906
imp 907 89
imp 908 89
imp 258 909
imp 910 89
imp 911 89
all 912
imp 913 89
imp 914 89
all 915
imp 916 89
= 1 51
imp 917 918
all 919
= 740 861
imp 921 89
all 922
imp 923 89
+ 866 112
= 17 925
imp 926 89
all 927
imp 928 89
imp 929 89
imp 924 930
imp 931 89
imp 932 89
imp 855 933
imp 934 89
imp 935 89
imp 258 936
imp 937 89
imp 938 89
all 939
imp 940 89
imp 941 89
all 942
imp 943 89
= 169 597
imp 945 89
all 946
imp 947 89
imp 948 297
all 949
all 950
* 638 5
s 952
= 740 953
imp 954 89
all 955
imp 956 89
* 1 953
+ 958 112
= 17 959
imp 960 89
all 961
imp 962 89
imp 963 89
imp 957 964
imp 965 89
imp 966 89
imp 951 967
imp 968 89
imp 969 89
imp 258 970
imp 971 89
imp 972 89
all 973
imp 974 89
imp 975 89
all 976
imp 977 89
* 168 1
= 5 979
imp 980 89
imp 978 981
imp 982 89
imp 983 89
all 984
imp 985 89
imp 944 986
all 987
all 988
imp 847 326
all 990
all 991
= 637 953
imp 993 89
all 994
imp 995 89
+ 958 127
= 17 997
imp 998 89
all 999
imp 1000 89
imp 1001 89
imp 996 1002
imp 1003 89
imp 1004 89
imp 951 1005
imp 1006 89
imp 1007 89
imp 258 1008
imp 1009 89
imp 1010 89
all 1011
imp 1012 89
imp 1013 89
all 1014
imp 1015 89
imp 978 104
imp 1016 1017
all 1018
all 1019
all 1020
s 597
+ 1022 1
= 1023 590
imp 1024 89
all 1025
imp 1026 89
= 127 0
imp 1027 1028
+ 590 1
= 1030 597
imp 1031 89
all 1032
imp 1033 89
+ 798 112
v n10
= 1035 1036
v n15
= 169 1038
imp 1039 89
all 1040
imp 1041 89
imp 1042 297
all 1043
all 1044
+ 638 1
v n13
s 1047
* 1048 5
s 1049
= 1046 1050
imp 1051 89
all 1052
imp 1053 89
* 1 1050
+ 1055 446
= 17 1056
imp 1057 89
all 1058
imp 1059 89
imp 1060 89
imp 1054 1061
imp 1062 89
imp 1063 89
imp 1045 1064
imp 1065 89
imp 1066 89
imp 258 1067
imp 1068 89
imp 1069 89
all 1070
imp 1071 89
imp 1072 89
all 1073
imp 1074 89
v n14
= 169 1076
imp 1077 89
all 1078
imp 1079 89
imp 1080 297
all 1081
all 1082
v n12
s 1084
* 1085 5
s 1086
= 637 1087
imp 1088 89
all 1089
imp 1090 89
* 1 1087
+ 1092 127
= 17 1093
imp 1094 89
all 1095
imp 1096 89
imp 1097 89
imp 1091 1098
imp 1099 89
imp 1100 89
imp 1083 1101
imp 1102 89
imp 1103 89
imp 258 1104
imp 1105 89
imp 1106 89
all 1107
imp 1108 89
imp 1109 89
all 1110
imp 1111 89
= 169 765
imp 1113 89
all 1114
imp 1115 89
imp 1116 297
all 1117
all 1118
* 848 5
s 1120
= 740 1121
imp 1122 89
all 1123
imp 1124 89
* 1 1121
+ 1126 112
= 17 1127
imp 1128 89
all 1129
imp 1130 89
imp 1131 89
imp 1125 1132
imp 1133 89
imp 1134 89
imp 1119 1135
imp 1136 89
imp 1137 89
imp 258 1138
imp 1139 89
imp 1140 89
all 1141
imp 1142 89
imp 1143 89
all 1144
imp 1145 89
* 59 765
= 1147 17
imp 1148 89
imp 1146 1149
imp 1150 89
imp 1151 89
imp 1112 1152
imp 1153 89
imp 1154 89
imp 1075 1155
imp 1156 89
imp 1157 89
imp 1037 1158
imp 1159 89
imp 1160 89
all 1161
imp 1162 89
imp 1163 89
all 1164
imp 1165 89
imp 1166 89
all 1167
imp 1168 89
imp 1169 89
all 1170
imp 1171 89
imp 1034 1172
imp 1173 89
imp 1029 1174
imp 1175 89
+ 446 112
= 1177 590
v n11
= 169 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 297
all 1184
all 1185
s 798
* 1187 5
s 1188
= 1046 1189
imp 1190 89
all 1191
imp 1192 89
* 1 1189
+ 1194 446
= 17 1195
imp 1196 89
all 1197
imp 1198 89
imp 1199 89
imp 1193 1200
imp 1201 89
imp 1202 89
imp 1186 1203
imp 1204 89
imp 1205 89
imp 258 1206
imp 1207 89
imp 1208 89
all 1209
imp 1210 89
imp 1211 89
all 1212
imp 1213 89
= 169 1036
imp 1215 89
all 1216
imp 1217 89
imp 1218 297
all 1219
all 1220
s 765
* 1222 5
s 1223
= 637 1224
imp 1225 89
all 1226
imp 1227 89
* 1 1224
+ 1229 127
= 17 1230
imp 1231 89
all 1232
imp 1233 89
imp 1234 89
imp 1228 1235
imp 1236 89
imp 1237 89
imp 1221 1238
imp 1239 89
imp 1240 89
imp 258 1241
imp 1242 89
imp 1243 89
all 1244
imp 1245 89
imp 1246 89
all 1247
imp 1248 89
* 59 127
= 1250 17
imp 1146 1251
imp 1249 1252
imp 1214 1253
imp 1178 1254
imp 1176 1255
all 1256
all 1257
all 1258
all 1259
all 1260
all 1261
all 1262
= 740 17
imp 1264 89
all 1265
imp 1266 89
imp 1267 191
imp 1251 89
imp 1146 1269
imp 1270 89
imp 1271 89
imp 1249 1272
imp 1273 89
imp 1274 89
imp 1214 1275
imp 1276 89
imp 1277 89
imp 1178 1278
imp 1279 89
imp 1280 89
all 1281
imp 1282 89
imp 1283 89
all 1284
imp 1285 89
imp 1286 89
all 1287
imp 1288 89
imp 1289 89
all 1290
imp 1291 89
imp 457 1292
imp 1293 89
imp 1268 1294
imp 1295 89
imp 1296 191
imp 1267 1297
all 1298
all 1299
all 1300
= 637 112
imp 1302 89
all 1303
imp 1304 89
= 5 0
imp 1305 1306
= 113 127
imp 1308 89
all 1309
imp 1310 89
+ 590 112
= 1312 597
= 169 1084
imp 1314 89
all 1315
imp 1316 89
imp 1317 297
all 1318
all 1319
s 1036
* 1321 5
s 1322
= 1046 1323
imp 1324 89
all 1325
imp 1326 89
* 1 1323
+ 1328 446
= 17 1329
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1327 1334
imp 1335 89
imp 1336 89
imp 1320 1337
imp 1338 89
imp 1339 89
imp 258 1340
imp 1341 89
imp 1342 89
all 1343
imp 1344 89
imp 1345 89
all 1346
imp 1347 89
= 637 1189
imp 1349 89
all 1350
imp 1351 89
+ 1194 127
= 17 1353
imp 1354 89
all 1355
imp 1356 89
imp 1357 89
imp 1352 1358
imp 1359 89
imp 1360 89
imp 1186 1361
imp 1362 89
imp 1363 89
imp 258 1364
imp 1365 89
imp 1366 89
all 1367
imp 1368 89
imp 1369 89
all 1370
imp 1371 89
* 59 446
= 1373 17
imp 1374 89
imp 1146 1375
imp 1376 89
imp 1377 89
imp 1372 1378
imp 1379 89
imp 1380 89
imp 1348 1381
imp 1382 89
imp 1383 89
imp 1313 1384
imp 1385 89
imp 1386 89
all 1387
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
imp 1311 1398
imp 1399 89
imp 1307 1400
imp 1401 89
imp 1305 191
imp 1372 1272
imp 1404 89
imp 1405 89
imp 1348 1406
imp 1407 89
imp 1408 89
imp 1313 1409
imp 1410 89
imp 1411 89
all 1412
imp 1413 89
imp 1414 89
all 1415
imp 1416 89
imp 1417 89
all 1418
imp 1419 89
imp 1420 89
all 1421
imp 1422 89
imp 1311 1423
imp 1424 89
imp 1403 1425
imp 1426 89
imp 1427 104
imp 1402 1428
all 1429
all 1430
all 1431
all 1432
= 1023 597
imp 1434 89
all 1435
imp 1436 89
imp 1437 191
+ 597 1
= 1439 597
imp 1440 89
all 1441
imp 1442 89
+ 1036 112
= 1444 1036
= 637 1050
imp 1446 89
all 1447
imp 1448 89
+ 1055 127
= 17 1450
imp 1451 89
all 1452
imp 1453 89
imp 1454 89
imp 1449 1455
imp 1456 89
imp 1457 89
imp 1045 1458
imp 1459 89
imp 1460 89
imp 258 1461
imp 1462 89
imp 1463 89
all 1464
imp 1465 89
imp 1466 89
all 1467
imp 1468 89
imp 1469 1272
imp 1470 89
imp 1471 89
imp 1075 1472
imp 1473 89
imp 1474 89
imp 1445 1475
imp 1476 89
imp 1477 89
all 1478
imp 1479 89
imp 1480 89
all 1481
imp 1482 89
imp 1483 89
all 1484
imp 1485 89
imp 1486 89
all 1487
imp 1488 89
imp 1443 1489
imp 1490 89
imp 1438 1491
imp 1492 89
+ 1 1
= 597 1494
imp 1495 89
all 1496
imp 1497 89
= 17 1
imp 1498 1499
imp 1498 89
= 17 0
imp 1501 1502
imp 1503 89
imp 1500 1504
imp 1505 89
imp 1506 89
imp 1493 1507
imp 1508 89
imp 1509 89
all 1510
imp 1511 89
+ 848 1
= 1513 446
imp 1514 89
all 1515
imp 1516 89
imp 1517 191
+ 446 1
= 1519 590
imp 1520 89
all 1521
imp 1522 89
+ 765 112
= 1524 798
= 1046 1087
imp 1526 89
all 1527
imp 1528 89
+ 1092 446
= 17 1530
imp 1531 89
all 1532
imp 1533 89
imp 1534 89
imp 1529 1535
imp 1536 89
imp 1537 89
imp 1083 1538
imp 1539 89
imp 1540 89
imp 258 1541
imp 1542 89
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
all 1547
imp 1548 89
= 169 1047
imp 1550 89
all 1551
imp 1552 89
imp 1553 297
all 1554
all 1555
s 1179
* 1557 5
s 1558
= 637 1559
imp 1560 89
all 1561
imp 1562 89
* 1 1559
+ 1564 127
= 17 1565
imp 1566 89
all 1567
imp 1568 89
imp 1569 89
imp 1563 1570
imp 1571 89
imp 1572 89
imp 1556 1573
imp 1574 89
imp 1575 89
imp 258 1576
imp 1577 89
imp 1578 89
all 1579
imp 1580 89
imp 1581 89
all 1582
imp 1583 89
imp 1584 1272
imp 1585 89
imp 1586 89
imp 1549 1587
imp 1588 89
imp 1589 89
imp 1525 1590
imp 1591 89
imp 1592 89
all 1593
imp 1594 89
imp 1595 89
all 1596
imp 1597 89
imp 1598 89
all 1599
imp 1600 89
imp 1601 89
all 1602
imp 1603 89
imp 1523 1604
imp 1605 89
imp 1518 1606
imp 1607 89
= 112 59
imp 1609 89
imp 1608 1610
imp 1611 89
imp 1612 89
imp 1512 1613
imp 1614 89
imp 1615 89
all 1616
imp 1617 89
imp 1618 89
all 1619
hyp
= 112 0
= 446 1
* 1 17
= 1624 0
= 1 112
mp 1501 1621 1621
refl 17
law 1628
subst 1626 17 0 1627 1629
= 1 17
imp 1027 1622
* 59 597
= 1633 17
imp 1634 89
imp 1146 1635
imp 1636 89
imp 1637 89
imp 1112 1638
imp 1639 89
imp 1640 89
imp 1075 1641
imp 1642 89
imp 1643 89
imp 1037 1644
imp 1645 89
imp 1646 89
all 1647
imp 1648 89
imp 1649 89
all 1650
imp 1651 89
imp 1652 89
all 1653
imp 1654 89
imp 1655 89
all 1656
imp 1657 89
imp 1034 1658
imp 1659 89
imp 1632 1660
imp 1661 89
imp 1027 1306
imp 1112 1378
imp 1664 89
imp 1665 89
imp 1075 1666
imp 1667 89
imp 1668 89
imp 1037 1669
imp 1670 89
imp 1671 89
all 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1034 1683
imp 1684 89
imp 1663 1685
imp 1686 89
+ 1222 1
= 1688 597
imp 1689 89
all 1690
imp 1691 89
imp 1692 1502
= 1439 765
imp 1694 89
all 1695
imp 1696 89
= 1444 1179
v n16
= 169 1699
imp 1700 89
all 1701
imp 1702 89
imp 1703 297
all 1704
all 1705
s 1076
* 1707 5
s 1708
= 1046 1709
imp 1710 89
all 1711
imp 1712 89
* 1 1709
+ 1714 446
= 17 1715
imp 1716 89
all 1717
imp 1718 89
imp 1719 89
imp 1713 1720
imp 1721 89
imp 1722 89
imp 1706 1723
imp 1724 89
imp 1725 89
imp 258 1726
imp 1727 89
imp 1728 89
all 1729
imp 1730 89
imp 1731 89
all 1732
imp 1733 89
* 59 590
= 1735 17
imp 1736 89
imp 1146 1737
imp 1738 89
imp 1739 89
imp 1469 1740
imp 1741 89
imp 1742 89
imp 1734 1743
imp 1744 89
imp 1745 89
imp 1698 1746
imp 1747 89
imp 1748 89
all 1749
imp 1750 89
imp 1751 89
all 1752
imp 1753 89
imp 1754 89
all 1755
imp 1756 89
imp 1757 89
all 1758
imp 1759 89
imp 1697 1760
imp 1761 89
imp 1693 1762
imp 1763 89
imp 1692 191
imp 1734 1472
imp 1766 89
imp 1767 89
imp 1698 1768
imp 1769 89
imp 1770 89
all 1771
imp 1772 89
imp 1773 89
all 1774
imp 1775 89
imp 1776 89
all 1777
imp 1778 89
imp 1779 89
all 1780
imp 1781 89
imp 1697 1782
imp 1783 89
imp 1765 1784
imp 1785 89
imp 1786 1499
imp 1764 1787
+ 1187 1
= 1789 765
imp 1790 89
all 1791
imp 1792 89
imp 1793 1306
+ 765 1
= 1795 798
imp 1796 89
all 1797
imp 1798 89
+ 1179 112
= 1800 1084
v n17
= 169 1802
imp 1803 89
all 1804
imp 1805 89
imp 1806 297
all 1807
all 1808
s 1038
* 1810 5
s 1811
= 1046 1812
imp 1813 89
all 1814
imp 1815 89
* 1 1812
+ 1817 446
= 17 1818
imp 1819 89
all 1820
imp 1821 89
imp 1822 89
imp 1816 1823
imp 1824 89
imp 1825 89
imp 1809 1826
imp 1827 89
imp 1828 89
imp 258 1829
imp 1830 89
imp 1831 89
all 1832
imp 1833 89
imp 1834 89
all 1835
imp 1836 89
= 637 1709
imp 1838 89
all 1839
imp 1840 89
+ 1714 127
= 17 1842
imp 1843 89
all 1844
imp 1845 89
imp 1846 89
imp 1841 1847
imp 1848 89
imp 1849 89
imp 1706 1850
imp 1851 89
imp 1852 89
imp 258 1853
imp 1854 89
imp 1855 89
all 1856
imp 1857 89
imp 1858 89
all 1859
imp 1860 89
imp 1861 1378
imp 1862 89
imp 1863 89
imp 1837 1864
imp 1865 89
imp 1866 89
imp 1801 1867
imp 1868 89
imp 1869 89
all 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 89
all 1879
imp 1880 89
imp 1799 1881
imp 1882 89
imp 1794 1883
imp 1884 89
imp 1793 191
imp 1861 1272
imp 1887 89
imp 1888 89
imp 1837 1889
imp 1890 89
imp 1891 89
imp 1801 1892
imp 1893 89
imp 1894 89
all 1895
imp 1896 89
imp 1897 89
all 1898
imp 1899 89
imp 1900 89
all 1901
imp 1902 89
imp 1903 89
all 1904
imp 1905 89
imp 1799 1906
imp 1907 89
imp 1886 1908
imp 1909 89
imp 1910 104
imp 1885 1911
all 1912
+ 1321 1
= 1914 112
imp 1915 89
all 1916
imp 1917 89
imp 1918 1306
= 113 1036
imp 1920 89
all 1921
imp 1922 89
= 1312 1047
v n18
= 169 1925
imp 1926 89
all 1927
imp 1928 89
imp 1929 297
all 1930
all 1931
s 1699
* 1933 5
s 1934
= 1046 1935
imp 1936 89
all 1937
imp 1938 89
* 1 1935
+ 1940 446
= 17 1941
imp 1942 89
all 1943
imp 1944 89
imp 1945 89
imp 1939 1946
imp 1947 89
imp 1948 89
imp 1932 1949
imp 1950 89
imp 1951 89
imp 258 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1960 1381
imp 1961 89
imp 1962 89
imp 1924 1963
imp 1964 89
imp 1965 89
all 1966
imp 1967 89
imp 1968 89
all 1969
imp 1970 89
imp 1971 89
all 1972
imp 1973 89
imp 1974 89
all 1975
imp 1976 89
imp 1923 1977
imp 1978 89
imp 1919 1979
imp 1980 89
imp 1918 191
imp 1960 1406
imp 1983 89
imp 1984 89
imp 1924 1985
imp 1986 89
imp 1987 89
all 1988
imp 1989 89
imp 1990 89
all 1991
imp 1992 89
imp 1993 89
all 1994
imp 1995 89
imp 1996 89
all 1997
imp 1998 89
imp 1923 1999
imp 2000 89
imp 1982 2001
imp 2002 89
imp 2003 104
imp 1981 2004
all 2005
all 2006
spec 1432 590 1621
spec 2007 446 2008
spec 1913 5 2009
spec 1788 112 2010
mp 1687 2011 1621
mp 1662 2012 1621
refl 5
law 2014
subst 1631 5 112 2013 2015
spec 49 112 1621
subst 49 112 5 2016 2017
subst 1625 0 17 1630 2018
subst 1623 69 0 2019 1621
intro 2020
mp 1503 1621 1621
intro 2022
intro 2023
mp 1505 1621 2024
intro 2025
dne 2026
mp 1503 2021 2027
intro 2028
mp 1500 1621 1621
intro 2030
intro 2031
mp 1505 1621 2032
intro 2033
dne 2034
mp 1500 2029 2035
intro 2036
mp 1506 1621 1621
intro 2038
intro 2039
mp 1508 1621 2040
intro 2041
dne 2042
mp 1506 2037 2043
intro 2044
mp 1493 1621 1621
intro 2046
intro 2047
mp 1508 1621 2048
intro 2049
dne 2050
mp 1493 2045 2051
intro 2052
mp 1509 2053 1621
mp 1028 1621 2054
intro 2055
gen 2056
mp 1511 1621 2057
intro 2058
dne 2059
intro 2060
mp 1609 1621 1621
intro 2062
intro 2063
mp 1611 1621 2064
intro 2065
dne 2066
mp 1609 2061 2067
intro 2068
mp 1608 1621 1621
intro 2070
intro 2071
mp 1611 1621 2072
intro 2073
dne 2074
mp 1608 2069 2075
intro 2076
mp 1612 1621 1621
intro 2078
intro 2079
mp 1614 1621 2080
intro 2081
dne 2082
mp 1612 2077 2083
intro 2084
mp 1512 1621 1621
intro 2086
intro 2087
mp 1614 1621 2088
intro 2089
dne 2090
mp 1512 2085 2091
intro 2092
mp 1615 2093 1621
mp 1622 1621 2094
intro 2095
gen 2096
mp 1617 1621 2097
intro 2098
dne 2099
mp 1502 1621 2100
intro 2101
gen 2102
mp 1620 1621 2103
intro 2104
dne 2105
intro 2106
intro 2107
intro 2108
gen 2109
gen 2110
gen 2111
gen 2112
intro 2113
imp 1305 89
= 1046 5
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
= 8 446
imp 2121 89
all 2122
imp 2123 89
imp 2120 2124
spec 240 112 1621
spec 2125 17 2126
mp 2115 2127 1621
= 740 1224
imp 2129 89
all 2130
imp 2131 89
+ 1229 112
= 17 2133
imp 2134 89
all 2135
imp 2136 89
imp 2137 89
imp 2132 2138
imp 2139 89
imp 2140 89
imp 1221 2141
imp 2142 89
imp 2143 89
imp 258 2144
imp 2145 89
imp 2146 89
all 2147
imp 2148 89
imp 2149 89
all 2150
imp 2151 89
imp 2152 89
all 2153
spec 892 127 1621
= 112 17
= 127 112
imp 1146 89
all 2158
spec 892 17 1621
= 446 127
= 69 193
imp 2162 89
all 2163
= 59 0
imp 2165 89
spec 198 59 1621
= 0 59
= 0 1
imp 2169 89
imp 326 2170
spec 189 0 1621
spec 2171 59 2172
= 313 148
imp 2174 89
all 2175
imp 2176 89
imp 326 2177
imp 571 2178
spec 333 5 1621
spec 2179 1 2180
= 740 1323
imp 2182 89
all 2183
imp 2184 89
+ 1328 112
= 17 2186
imp 2187 89
all 2188
imp 2189 89
imp 2190 89
imp 2185 2191
imp 2192 89
imp 2193 89
imp 1320 2194
imp 2195 89
imp 2196 89
imp 258 2197
imp 2198 89
imp 2199 89
all 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 326
spec 991 590 1621
spec 2206 5 2207
mp 1372 2208 1621
mp 322 2181 2209
= 169 798
imp 2211 89
all 2212
imp 2213 89
imp 2214 297
all 2215
all 2216
* 1022 5
s 2218
= 740 2219
imp 2220 89
all 2221
imp 2222 89
* 1 2219
+ 2224 112
= 17 2225
imp 2226 89
all 2227
imp 2228 89
imp 2229 89
imp 2223 2230
imp 2231 89
imp 2232 89
imp 2217 2233
imp 2234 89
imp 2235 89
imp 258 2236
imp 2237 89
imp 2238 89
all 2239
imp 2240 89
imp 2241 89
all 2242
imp 2243 89
imp 2244 326
spec 991 112 1621
spec 2245 1 2246
mp 1146 2247 1621
mp 326 2210 2248
mp 330 2173 2249
= 1 69
refl 59
law 2252
subst 2251 59 0 1621 2253
mp 2168 2250 2254
intro 2255
mp 2166 2167 2256
= 590 446
* 590 193
* 446 193
= 2259 2260
* 597 193
= 2262 2259
= 597 590
imp 2263 2264
* 765 193
= 2266 221
= 765 5
imp 2267 2268
all 2269
spec 229 590 1621
spec 2270 446 2271
spec 2265 1 2272
* 597 1
* 590 1
= 2274 2275
* 597 430
= 2277 1
* 69 590
* 446 69
* 430 597
= 2281 1
= 127 1
* 69 446
* 430 590
= 2285 1
* 17 446
* 5 2287
* 590 430
= 1 2289
= 2289 1
* 5 17
* 446 2292
* 17 112
* 590 2294
= 2295 1
* 446 17
* 5 2297
* 590 112
* 17 2299
= 2300 70
* 1 590
= 2275 2302
spec 66 446 1621
spec 2303 17 2304
refl 2298
law 2306
subst 2301 2297 2287 2305 2307
* 5 446
* 2309 17
* 17 590
* 2311 1
* 17 2275
= 2312 2313
* 148 1
* 112 59
= 2315 2316
all 2317
spec 86 5 1621
spec 2318 446 2319
spec 2314 17 2320
* 446 5
* 2322 17
* 590 17
* 2324 112
* 1 112
= 2325 2326
spec 2303 5 2304
refl 2323
law 2329
subst 2327 2322 2309 2328 2330
= 1 2325
* 2324 1
* 590 70
= 2333 2334
* 597 5
* 2336 1
* 597 59
= 2337 2338
all 2339
spec 86 446 1621
spec 2340 5 2341
spec 2335 17 2342
subst 2332 2323 2293 2343 2330
subst 2296 2323 2310 2331 2344
subst 2296 2310 2298 2321 2345
subst 2296 2298 2288 2308 2346
= 2289 2275
= 335 2326
spec 66 17 1621
spec 2349 5 2350
refl 2280
law 2352
subst 2348 69 2292 2351 2353
subst 2291 2293 2288 2347 2354
subst 2290 2280 2288 2355 2353
* 2292 446
* 2294 1
* 17 335
= 2358 2359
spec 2318 17 2319
spec 2360 446 2361
= 2285 2302
refl 2284
law 2364
subst 2363 69 2292 2351 2365
subst 2286 2357 2288 2362 2366
subst 2286 2288 2280 2356 2367
= 1 2285
= 637 2219
imp 2370 89
all 2371
imp 2372 89
+ 2224 127
= 17 2374
imp 2375 89
all 2376
imp 2377 89
imp 2378 89
imp 2373 2379
imp 2380 89
imp 2381 89
imp 2217 2382
imp 2383 89
imp 2384 89
imp 258 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
= 1513 1559
imp 2394 89
all 2395
imp 2396 89
+ 1564 590
= 17 2398
imp 2399 89
all 2400
imp 2401 89
imp 2402 89
imp 2397 2403
imp 2404 89
imp 2405 89
imp 1556 2406
imp 2407 89
imp 2408 89
imp 258 2409
imp 2410 89
imp 2411 89
all 2412
imp 2413 89
imp 2414 89
all 2415
imp 2416 89
+ 597 127
= 2418 765
= 446 0
imp 1793 2420
* 59 798
= 2422 17
imp 2423 89
imp 1146 2424
imp 2425 89
imp 2426 89
imp 1861 2427
imp 2428 89
imp 2429 89
imp 1837 2430
imp 2431 89
imp 2432 89
imp 1801 2433
imp 2434 89
imp 2435 89
all 2436
imp 2437 89
imp 2438 89
all 2439
imp 2440 89
imp 2441 89
all 2442
imp 2443 89
imp 2444 89
all 2445
imp 2446 89
imp 1799 2447
imp 2448 89
imp 2421 2449
imp 2450 89
= 1914 798
imp 2452 89
all 2453
imp 2454 89
= 590 0
imp 2455 2456
+ 798 1
= 2458 1036
imp 2459 89
all 2460
imp 2461 89
+ 1084 112
= 2463 1047
= 637 1812
imp 2465 89
all 2466
imp 2467 89
+ 1817 127
= 17 2469
imp 2470 89
all 2471
imp 2472 89
imp 2473 89
imp 2468 2474
imp 2475 89
imp 2476 89
imp 1809 2477
imp 2478 89
imp 2479 89
imp 258 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
* 59 1036
= 2489 17
imp 2490 89
imp 1146 2491
imp 2492 89
imp 2493 89
imp 2488 2494
imp 2495 89
imp 2496 89
imp 1960 2497
imp 2498 89
imp 2499 89
imp 2464 2500
imp 2501 89
imp 2502 89
all 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
imp 2508 89
all 2509
imp 2510 89
imp 2511 89
all 2512
imp 2513 89
imp 2462 2514
imp 2515 89
imp 2457 2516
imp 2517 89
+ 765 446
= 2519 798
= 1023 1087
imp 2521 89
all 2522
imp 2523 89
+ 1092 597
= 17 2525
imp 2526 89
all 2527
imp 2528 89
imp 2529 89
imp 2524 2530
imp 2531 89
imp 2532 89
imp 1083 2533
imp 2534 89
imp 2535 89
imp 258 2536
imp 2537 89
imp 2538 89
all 2539
imp 2540 89
imp 2541 89
all 2542
imp 2543 89
* 335 590
= 2545 127
imp 2152 2546
imp 2417 2547
imp 2544 2548
imp 2520 2549
imp 2518 2550
+ 1557 1
= 2552 1036
imp 2553 89
all 2554
imp 2555 89
= 597 0
imp 2556 2557
+ 1036 1
= 2559 1179
imp 2560 89
all 2561
imp 2562 89
+ 1047 112
= 2564 1076
v n19
= 169 2566
imp 2567 89
all 2568
imp 2569 89
imp 2570 297
all 2571
all 2572
s 1802
* 2574 5
s 2575
= 1046 2576
imp 2577 89
all 2578
imp 2579 89
* 1 2576
+ 2581 446
= 17 2582
imp 2583 89
all 2584
imp 2585 89
imp 2586 89
imp 2580 2587
imp 2588 89
imp 2589 89
imp 2573 2590
imp 2591 89
imp 2592 89
imp 258 2593
imp 2594 89
imp 2595 89
all 2596
imp 2597 89
imp 2598 89
all 2599
imp 2600 89
= 637 1935
imp 2602 89
all 2603
imp 2604 89
+ 1940 127
= 17 2606
imp 2607 89
all 2608
imp 2609 89
imp 2610 89
imp 2605 2611
imp 2612 89
imp 2613 89
imp 1932 2614
imp 2615 89
imp 2616 89
imp 258 2617
imp 2618 89
imp 2619 89
all 2620
imp 2621 89
imp 2622 89
all 2623
imp 2624 89
* 59 1179
= 2626 17
imp 2627 89
imp 1146 2628
imp 2629 89
imp 2630 89
imp 2625 2631
imp 2632 89
imp 2633 89
imp 2601 2634
imp 2635 89
imp 2636 89
imp 2565 2637
imp 2638 89
imp 2639 89
all 2640
imp 2641 89
imp 2642 89
all 2643
imp 2644 89
imp 2645 89
all 2646
imp 2647 89
imp 2648 89
all 2649
imp 2650 89
imp 2563 2651
imp 2652 89
imp 2558 2653
imp 2654 89
+ 798 590
= 2656 1036
= 1688 1050
imp 2658 89
all 2659
imp 2660 89
+ 1055 765
= 17 2662
imp 2663 89
all 2664
imp 2665 89
imp 2666 89
imp 2661 2667
imp 2668 89
imp 2669 89
imp 1045 2670
imp 2671 89
imp 2672 89
imp 258 2673
imp 2674 89
imp 2675 89
all 2676
imp 2677 89
imp 2678 89
all 2679
imp 2680 89
= 740 1189
imp 2682 89
all 2683
imp 2684 89
+ 1194 112
= 17 2686
imp 2687 89
all 2688
imp 2689 89
imp 2690 89
imp 2685 2691
imp 2692 89
imp 2693 89
imp 1186 2694
imp 2695 89
imp 2696 89
imp 258 2697
imp 2698 89
imp 2699 89
all 2700
imp 2701 89
imp 2702 89
all 2703
imp 2704 89
= 1633 446
imp 2705 2706
imp 1112 2707
imp 2681 2708
imp 2657 2709
imp 2655 2710
all 2711
+ 1085 1
= 2713 1179
imp 2714 89
all 2715
imp 2716 89
= 765 0
imp 2717 2718
+ 1179 1
= 2720 1084
imp 2721 89
all 2722
imp 2723 89
+ 1076 112
= 2725 1038
v n20
= 169 2727
imp 2728 89
all 2729
imp 2730 89
imp 2731 297
all 2732
all 2733
s 1925
* 2735 5
s 2736
= 1046 2737
imp 2738 89
all 2739
imp 2740 89
* 1 2737
+ 2742 446
= 17 2743
imp 2744 89
all 2745
imp 2746 89
imp 2747 89
imp 2741 2748
imp 2749 89
imp 2750 89
imp 2734 2751
imp 2752 89
imp 2753 89
imp 258 2754
imp 2755 89
imp 2756 89
all 2757
imp 2758 89
imp 2759 89
all 2760
imp 2761 89
= 637 2576
imp 2763 89
all 2764
imp 2765 89
+ 2581 127
= 17 2767
imp 2768 89
all 2769
imp 2770 89
imp 2771 89
imp 2766 2772
imp 2773 89
imp 2774 89
imp 2573 2775
imp 2776 89
imp 2777 89
imp 258 2778
imp 2779 89
imp 2780 89
all 2781
imp 2782 89
imp 2783 89
all 2784
imp 2785 89
* 59 1084
= 2787 17
imp 2788 89
imp 1146 2789
imp 2790 89
imp 2791 89
imp 2786 2792
imp 2793 89
imp 2794 89
imp 2762 2795
imp 2796 89
imp 2797 89
imp 2726 2798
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
imp 2724 2812
imp 2813 89
imp 2719 2814
imp 2815 89
+ 1036 597
= 2817 1179
imp 2205 1148
imp 1469 2819
imp 1734 2820
imp 2818 2821
imp 2816 2822
all 2823
all 2824
+ 1048 1
= 2826 1084
imp 2827 89
all 2828
imp 2829 89
= 798 0
imp 2830 2831
+ 1084 1
= 2833 1047
imp 2834 89
all 2835
imp 2836 89
+ 1038 112
= 2838 1699
v n21
= 169 2840
imp 2841 89
all 2842
imp 2843 89
imp 2844 297
all 2845
all 2846
s 2566
* 2848 5
s 2849
= 1046 2850
imp 2851 89
all 2852
imp 2853 89
* 1 2850
+ 2855 446
= 17 2856
imp 2857 89
all 2858
imp 2859 89
imp 2860 89
imp 2854 2861
imp 2862 89
imp 2863 89
imp 2847 2864
imp 2865 89
imp 2866 89
imp 258 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
imp 2872 89
all 2873
imp 2874 89
= 637 2737
imp 2876 89
all 2877
imp 2878 89
+ 2742 127
= 17 2880
imp 2881 89
all 2882
imp 2883 89
imp 2884 89
imp 2879 2885
imp 2886 89
imp 2887 89
imp 2734 2888
imp 2889 89
imp 2890 89
imp 258 2891
imp 2892 89
imp 2893 89
all 2894
imp 2895 89
imp 2896 89
all 2897
imp 2898 89
* 59 1047
= 2900 17
imp 2901 89
imp 1146 2902
imp 2903 89
imp 2904 89
imp 2899 2905
imp 2906 89
imp 2907 89
imp 2875 2908
imp 2909 89
imp 2910 89
imp 2839 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2919 89
all 2920
imp 2921 89
imp 2922 89
all 2923
imp 2924 89
imp 2837 2925
imp 2926 89
imp 2832 2927
imp 2928 89
imp 1146 2423
imp 1861 2930
imp 1837 2931
imp 1801 2932
imp 2929 2933
all 2934
all 2935
all 2936
+ 1707 1
= 2938 1047
imp 2939 89
all 2940
imp 2941 89
imp 2942 1028
+ 1047 1
= 2944 1076
imp 2945 89
all 2946
imp 2947 89
+ 1699 112
= 2949 1802
v n22
= 169 2951
imp 2952 89
all 2953
imp 2954 89
imp 2955 297
all 2956
all 2957
s 2727
* 2959 5
s 2960
= 1046 2961
imp 2962 89
all 2963
imp 2964 89
* 1 2961
+ 2966 446
= 17 2967
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
imp 2965 2972
imp 2973 89
imp 2974 89
imp 2958 2975
imp 2976 89
imp 2977 89
imp 258 2978
imp 2979 89
imp 2980 89
all 2981
imp 2982 89
imp 2983 89
all 2984
imp 2985 89
= 637 2850
imp 2987 89
all 2988
imp 2989 89
+ 2855 127
= 17 2991
imp 2992 89
all 2993
imp 2994 89
imp 2995 89
imp 2990 2996
imp 2997 89
imp 2998 89
imp 2847 2999
imp 3000 89
imp 3001 89
imp 258 3002
imp 3003 89
imp 3004 89
all 3005
imp 3006 89
imp 3007 89
all 3008
imp 3009 89
imp 3010 1152
imp 3011 89
imp 3012 89
imp 2986 3013
imp 3014 89
imp 3015 89
imp 2950 3016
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
imp 2948 3030
imp 3031 89
imp 2943 3032
imp 3033 89
imp 2488 1252
imp 1960 3035
imp 2464 3036
imp 3034 3037
all 3038
all 3039
all 3040
all 3041
+ 1810 1
= 3043 590
imp 3044 89
all 3045
imp 3046 89
imp 3047 1028
= 1030 1038
imp 3049 89
all 3050
imp 3051 89
= 1035 1925
v n23
= 169 3054
imp 3055 89
all 3056
imp 3057 89
imp 3058 297
all 3059
all 3060
s 2840
* 3062 5
s 3063
= 1046 3064
imp 3065 89
all 3066
imp 3067 89
* 1 3064
+ 3069 446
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
imp 258 3081
imp 3082 89
imp 3083 89
all 3084
imp 3085 89
imp 3086 89
all 3087
imp 3088 89
imp 3089 1155
imp 3090 89
imp 3091 89
imp 3053 3092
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
imp 3052 3106
imp 3107 89
imp 3048 3108
imp 3109 89
= 1177 1076
imp 2601 1253
imp 3111 3112
imp 3110 3113
all 3114
all 3115
all 3116
all 3117
all 3118
spec 1262 765 1621
spec 3119 597 3120
spec 3042 446 3121
spec 2937 127 3122
spec 2825 112 3123
spec 2712 17 3124
spec 2551 5 3125
mp 2451 3126 1621
mp 2419 3127 1621
mp 2417 3128 1621
mp 1348 3129 1621
mp 2393 3130 1621
subst 2369 2284 112 3131 2365
subst 2283 2284 2280 2368 3132
imp 1793 2456
imp 1861 2494
imp 3135 89
imp 3136 89
imp 1837 3137
imp 3138 89
imp 3139 89
imp 1801 3140
imp 3141 89
imp 3142 89
all 3143
imp 3144 89
imp 3145 89
all 3146
imp 3147 89
imp 3148 89
all 3149
imp 3150 89
imp 3151 89
all 3152
imp 3153 89
imp 1799 3154
imp 3155 89
imp 3134 3156
imp 3157 89
imp 2455 2557
imp 2488 2631
imp 3160 89
imp 3161 89
imp 1960 3162
imp 3163 89
imp 3164 89
imp 2464 3165
imp 3166 89
imp 3167 89
all 3168
imp 3169 89
imp 3170 89
all 3171
imp 3172 89
imp 3173 89
all 3174
imp 3175 89
imp 3176 89
all 3177
imp 3178 89
imp 2462 3179
imp 3180 89
imp 3159 3181
imp 3182 89
* 335 597
= 3184 127
imp 2152 3185
imp 2417 3186
imp 2544 3187
imp 2520 3188
imp 3183 3189
imp 2556 2718
imp 2625 2792
imp 3192 89
imp 3193 89
imp 2601 3194
imp 3195 89
imp 3196 89
imp 2565 3197
imp 3198 89
imp 3199 89
all 3200
imp 3201 89
imp 3202 89
all 3203
imp 3204 89
imp 3205 89
all 3206
imp 3207 89
imp 3208 89
all 3209
imp 3210 89
imp 2563 3211
imp 3212 89
imp 3191 3213
imp 3214 89
= 1147 446
imp 2705 3216
imp 1112 3217
imp 2681 3218
imp 2657 3219
imp 3215 3220
all 3221
imp 2717 2831
imp 2786 2905
imp 3224 89
imp 3225 89
imp 2762 3226
imp 3227 89
imp 3228 89
imp 2726 3229
imp 3230 89
imp 3231 89
all 3232
imp 3233 89
imp 3234 89
all 3235
imp 3236 89
imp 3237 89
all 3238
imp 3239 89
imp 3240 89
all 3241
imp 3242 89
imp 2724 3243
imp 3244 89
imp 3223 3245
imp 3246 89
imp 2205 2423
imp 1469 3248
imp 1734 3249
imp 2818 3250
imp 3247 3251
all 3252
all 3253
= 1036 0
imp 2830 3255
* 59 1076
= 3257 17
imp 3258 89
imp 1146 3259
imp 3260 89
imp 3261 89
imp 2899 3262
imp 3263 89
imp 3264 89
imp 2875 3265
imp 3266 89
imp 3267 89
imp 2839 3268
imp 3269 89
imp 3270 89
all 3271
imp 3272 89
imp 3273 89
all 3274
imp 3275 89
imp 3276 89
all 3277
imp 3278 89
imp 3279 89
all 3280
imp 3281 89
imp 2837 3282
imp 3283 89
imp 3256 3284
imp 3285 89
imp 1146 2490
imp 1861 3287
imp 1837 3288
imp 1801 3289
imp 3286 3290
all 3291
all 3292
all 3293
spec 3042 590 3121
spec 3294 127 3295
spec 3254 112 3296
spec 3222 17 3297
spec 3190 5 3298
mp 3158 3299 1621
mp 2419 3300 1621
mp 2417 3301 1621
mp 1348 3302 1621
mp 2393 3303 1621
subst 2282 112 2280 3133 3304
* 5 2311
= 1 2281
* 2292 590
spec 2360 590 2361
* 1 597
= 2281 3310
refl 2279
law 3312
subst 3311 69 2292 2351 3313
subst 2282 3308 3306 3309 3314
subst 3307 2279 3306 3315 3313
* 590 2292
* 597 2294
= 3318 1
* 5 2324
* 597 112
* 17 3321
= 3322 70
= 2274 3310
spec 66 590 1621
spec 3324 17 3325
refl 3320
law 3327
subst 3323 2324 2311 3326 3328
* 5 590
* 3330 17
* 17 597
* 3332 1
* 17 2274
= 3333 3334
spec 2318 590 2319
spec 3335 17 3336
* 590 5
* 3338 17
* 597 17
* 3340 112
= 3341 2326
spec 3324 5 3325
refl 3339
law 3344
subst 3342 3338 3330 3343 3345
= 1 3341
* 3340 1
* 597 70
= 3348 3349
* 765 5
* 3351 1
* 765 59
= 3352 3353
all 3354
spec 86 590 1621
spec 3355 5 3356
spec 3350 17 3357
subst 3347 3339 3317 3358 3345
subst 3319 3339 3331 3346 3359
subst 3319 3331 3320 3337 3360
subst 3319 3320 3306 3329 3361
= 2277 2274
* 590 69
refl 3364
law 3365
subst 3363 69 2292 2351 3366
subst 2278 3317 3306 3362 3367
subst 2278 3306 2279 3316 3368
subst 2278 2279 2280 3305 3369
subst 2276 69 193 1621 3370
mp 2261 2273 3371
mp 2258 1621 3372
intro 3373
gen 3374
mp 2164 2257 3375
intro 3376
dne 3377
mp 2161 1621 3378
intro 3379
gen 3380
mp 2159 2160 3381
intro 3382
dne 3383
mp 2157 1621 3384
intro 3385
gen 3386
mp 2154 2155 3387
intro 3388
dne 3389
mp 2156 1621 3390
intro 3391
gen 3392
mp 2154 2155 3393
intro 3394
dne 3395
mp 37 1621 3396
intro 3397
gen 3398
mp 1310 2128 3399
intro 3400
dne 3401
mp 104 1621 3402
intro 3403
= 1 5
= 1046 127
imp 3406 89
all 3407
imp 3408 89
imp 3409 191
= 128 446
imp 3411 89
all 3412
imp 3413 89
+ 597 112
= 3415 765
= 1046 1559
imp 3417 89
all 3418
imp 3419 89
+ 1564 446
= 17 3421
imp 3422 89
all 3423
imp 3424 89
imp 3425 89
imp 3420 3426
imp 3427 89
imp 3428 89
imp 1556 3429
imp 3430 89
imp 3431 89
imp 258 3432
imp 3433 89
imp 3434 89
all 3435
imp 3436 89
imp 3437 89
all 3438
imp 3439 89
= 637 1323
imp 3441 89
all 3442
imp 3443 89
+ 1328 127
= 17 3445
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
imp 3444 3450
imp 3451 89
imp 3452 89
imp 1320 3453
imp 3454 89
imp 3455 89
imp 258 3456
imp 3457 89
imp 3458 89
all 3459
imp 3460 89
imp 3461 89
all 3462
imp 3463 89
imp 3464 1272
imp 3465 89
imp 3466 89
imp 3440 3467
imp 3468 89
imp 3469 89
imp 3416 3470
imp 3471 89
imp 3472 89
all 3473
imp 3474 89
imp 3475 89
all 3476
imp 3477 89
imp 3478 89
all 3479
imp 3480 89
imp 3481 89
all 3482
imp 3483 89
imp 3414 3484
imp 3485 89
imp 3410 3486
imp 3487 89
imp 3488 191
imp 3409 3489
= 1513 17
imp 3491 89
all 3492
imp 3493 89
imp 3494 191
= 25 590
imp 3496 89
all 3497
imp 3498 89
= 1177 798
imp 1549 1275
imp 3501 89
imp 3502 89
imp 3500 3503
imp 3504 89
imp 3505 89
all 3506
imp 3507 89
imp 3508 89
all 3509
imp 3510 89
imp 3511 89
all 3512
imp 3513 89
imp 3514 89
all 3515
imp 3516 89
imp 3499 3517
imp 3518 89
imp 3495 3519
imp 3520 89
imp 3521 191
imp 3494 3522
all 3523
spec 1300 112 1621
spec 3524 17 3525
spec 3490 1 3526
mp 1305 3527 1621
mp 1427 3528 1621
refl 1
law 3530
subst 3405 1 0 3529 3531
spec 3490 5 3526
mp 1305 3533 1621
mp 1402 3534 1621
subst 1499 0 1 3532 3535
mp 104 1621 3536
intro 3537
mp 2115 3404 3538
intro 3539
dne 3540
intro 3541
intro 3542
gen 3543
gen 3544
gen 3545
gen 3546
mp 1433 2114 3547
intro 3548
mp 1268 1621 1621
intro 3550
intro 3551
mp 1295 1621 3552
intro 3553
dne 3554
mp 1267 3555 1621
intro 3556
intro 3557
gen 3558
gen 3559
gen 3560
mp 1301 3549 3561
intro 3562
mp 1173 1621 1621
intro 3564
intro 3565
mp 1175 1621 3566
intro 3567
dne 3568
spec 1032 112 1621
mp 1178 3570 1621
intro 3571
mp 1034 3569 3572
= 2284 112
= 2285 127
* 127 112
* 3576 597
= 3577 446
* 446 127
* 3579 765
= 3580 590
* 590 446
* 3582 798
= 3583 1
= 1 597
= 1789 1050
imp 3586 89
all 3587
imp 3588 89
+ 1055 798
= 17 3590
imp 3591 89
all 3592
imp 3593 89
imp 3594 89
imp 3589 3595
imp 3596 89
imp 3597 89
imp 1045 3598
imp 3599 89
imp 3600 89
imp 258 3601
imp 3602 89
imp 3603 89
all 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
= 1914 1709
imp 3610 89
all 3611
imp 3612 89
+ 1714 1036
= 17 3614
imp 3615 89
all 3616
imp 3617 89
imp 3618 89
imp 3613 3619
imp 3620 89
imp 3621 89
imp 1706 3622
imp 3623 89
imp 3624 89
imp 258 3625
imp 3626 89
imp 3627 89
all 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
= 740 1709
imp 3634 89
all 3635
imp 3636 89
+ 1714 112
= 17 3638
imp 3639 89
all 3640
imp 3641 89
imp 3642 89
imp 3637 3643
imp 3644 89
imp 3645 89
imp 1706 3646
imp 3647 89
imp 3648 89
imp 258 3649
imp 3650 89
imp 3651 89
all 3652
imp 3653 89
imp 3654 89
all 3655
imp 3656 89
= 597 1
imp 3657 3658
imp 3633 3659
= 740 1812
imp 3661 89
all 3662
imp 3663 89
+ 1817 112
= 17 3665
imp 3666 89
all 3667
imp 3668 89
imp 3669 89
imp 3664 3670
imp 3671 89
imp 3672 89
imp 1809 3673
imp 3674 89
imp 3675 89
imp 258 3676
imp 3677 89
imp 3678 89
all 3679
imp 3680 89
imp 3681 89
all 3682
imp 3683 89
imp 3684 104
imp 2488 3685
all 3686
spec 1020 1036 1621
spec 3687 590 3688
spec 3660 17 3689
mp 3609 3690 1621
mp 1075 3691 1621
refl 590
law 3693
subst 3585 590 17 3692 3694
* 1 446
* 3696 798
= 3697 112
= 1 590
= 1688 1087
imp 3700 89
all 3701
imp 3702 89
+ 1092 765
= 17 3704
imp 3705 89
all 3706
imp 3707 89
imp 3708 89
imp 3703 3709
imp 3710 89
imp 3711 89
imp 1083 3712
imp 3713 89
imp 3714 89
imp 258 3715
imp 3716 89
imp 3717 89
all 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
= 740 1050
imp 3724 89
all 3725
imp 3726 89
+ 1055 112
= 17 3728
imp 3729 89
all 3730
imp 3731 89
imp 3732 89
imp 3727 3733
imp 3734 89
imp 3735 89
imp 1045 3736
imp 3737 89
imp 3738 89
imp 258 3739
imp 3740 89
imp 3741 89
all 3742
imp 3743 89
imp 3744 89
all 3745
imp 3746 89
= 590 1
imp 3747 3748
imp 3609 3749
imp 3657 104
imp 1861 3751
all 3752
spec 1020 798 1621
spec 3753 446 3754
spec 3750 5 3755
mp 3723 3756 1621
mp 1112 3757 1621
refl 446
law 3759
subst 3699 446 5 3758 3760
* 70 798
= 3762 112
= 1 446
= 1023 1323
imp 3765 89
all 3766
imp 3767 89
+ 1328 597
= 17 3769
imp 3770 89
all 3771
imp 3772 89
imp 3773 89
imp 3768 3774
imp 3775 89
imp 3776 89
imp 1320 3777
imp 3778 89
imp 3779 89
imp 258 3780
imp 3781 89
imp 3782 89
all 3783
imp 3784 89
imp 3785 89
all 3786
imp 3787 89
= 1688 1559
imp 3789 89
all 3790
imp 3791 89
+ 1564 765
= 17 3793
imp 3794 89
all 3795
imp 3796 89
imp 3797 89
imp 3792 3798
imp 3799 89
imp 3800 89
imp 1556 3801
imp 3802 89
imp 3803 89
imp 258 3804
imp 3805 89
imp 3806 89
all 3807
imp 3808 89
imp 3809 89
all 3810
imp 3811 89
= 740 1559
imp 3813 89
all 3814
imp 3815 89
+ 1564 112
= 17 3817
imp 3818 89
all 3819
imp 3820 89
imp 3821 89
imp 3816 3822
imp 3823 89
imp 3824 89
imp 1556 3825
imp 3826 89
imp 3827 89
imp 258 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 1623
imp 3812 3837
= 740 1087
imp 3839 89
all 3840
imp 3841 89
+ 1092 112
= 17 3843
imp 3844 89
all 3845
imp 3846 89
imp 3847 89
imp 3842 3848
imp 3849 89
imp 3850 89
imp 1083 3851
imp 3852 89
imp 3853 89
imp 258 3854
imp 3855 89
imp 3856 89
all 3857
imp 3858 89
imp 3859 89
all 3860
imp 3861 89
imp 3862 104
imp 1112 3863
all 3864
spec 1020 597 1621
spec 3865 127 3866
spec 3838 1 3867
mp 3788 3868 1621
imp 589 297
all 3870
all 3871
* 380 5
s 3873
= 637 3874
imp 3875 89
all 3876
imp 3877 89
* 1 3874
+ 3879 127
= 17 3880
imp 3881 89
all 3882
imp 3883 89
imp 3884 89
imp 3878 3885
imp 3886 89
imp 3887 89
imp 3872 3888
imp 3889 89
imp 3890 89
imp 258 3891
imp 3892 89
imp 3893 89
all 3894
imp 3895 89
imp 3896 89
all 3897
imp 3898 89
+ 798 597
= 1035 3900
+ 1 127
+ 1 765
= 3902 3903
= 127 765
imp 3904 3905
+ 1 446
= 3907 13
= 446 5
imp 3908 3909
all 3910
spec 46 112 1621
spec 3911 597 3912
spec 3906 798 3913
+ 1036 127
= 3915 1
+ 1036 765
= 1 3917
refl 3900
law 3919
subst 3918 3900 1036 1621 3920
subst 3916 1036 3900 3921 1621
mp 3901 3914 3922
subst 3899 112 597 3923 1621
mp 2205 3869 3924
refl 127
law 3926
subst 3764 127 1 3925 3927
subst 3763 1 127 3928 1621
subst 3698 5 446 3761 3929
subst 3584 17 590 3695 3930
intro 3931
mp 1148 1621 1621
intro 3933
intro 3934
mp 1150 1621 3935
intro 3936
dne 3937
mp 1148 3932 3938
intro 3939
mp 1146 1621 1621
intro 3941
intro 3942
mp 1150 1621 3943
intro 3944
dne 3945
mp 1146 3940 3946
intro 3947
mp 1151 1621 1621
intro 3949
intro 3950
mp 1153 1621 3951
intro 3952
dne 3953
mp 1151 3948 3954
intro 3955
mp 1112 1621 1621
intro 3957
intro 3958
mp 1153 1621 3959
intro 3960
dne 3961
mp 1112 3956 3962
intro 3963
mp 1154 1621 1621
intro 3965
intro 3966
mp 1156 1621 3967
intro 3968
dne 3969
mp 1154 3964 3970
intro 3971
mp 1075 1621 1621
intro 3973
intro 3974
mp 1156 1621 3975
intro 3976
dne 3977
mp 1075 3972 3978
intro 3979
mp 1157 1621 1621
intro 3981
intro 3982
mp 1159 1621 3983
intro 3984
dne 3985
mp 1157 3980 3986
intro 3987
mp 1037 1621 1621
intro 3989
intro 3990
mp 1159 1621 3991
intro 3992
dne 3993
mp 1037 3988 3994
intro 3995
mp 1160 3996 1621
mp 3581 1621 3997
intro 3998
gen 3999
mp 1162 1621 4000
intro 4001
dne 4002
mp 3578 1621 4003
intro 4004
gen 4005
mp 1165 1621 4006
intro 4007
dne 4008
mp 3575 1621 4009
intro 4010
gen 4011
mp 1168 1621 4012
intro 4013
dne 4014
mp 3574 1621 4015
intro 4016
gen 4017
mp 1171 3573 4018
intro 4019
dne 4020
intro 4021
intro 4022
intro 4023
intro 4024
intro 4025
gen 4026
gen 4027
gen 4028
gen 4029
gen 4030
gen 4031
gen 4032
mp 1263 3563 4033
intro 4034
= 169 1022
imp 4036 89
all 4037
imp 4038 89
imp 4039 297
all 4040
all 4041
s 638
* 4043 5
s 4044
= 637 4045
imp 4046 89
all 4047
imp 4048 89
* 1 4045
+ 4050 127
= 17 4051
imp 4052 89
all 4053
imp 4054 89
imp 4055 89
imp 4049 4056
imp 4057 89
imp 4058 89
imp 4042 4059
imp 4060 89
imp 4061 89
imp 258 4062
imp 4063 89
imp 4064 89
all 4065
imp 4066 89
imp 4067 89
all 4068
imp 4069 89
= 740 4045
imp 4071 89
all 4072
imp 4073 89
+ 4050 112
= 17 4075
imp 4076 89
all 4077
imp 4078 89
imp 4079 89
imp 4074 4080
imp 4081 89
imp 4082 89
imp 4042 4083
imp 4084 89
imp 4085 89
imp 258 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 104
imp 4070 4095
all 4096
all 4097
imp 1020 4098
all 4099
= 637 245
imp 4101 89
all 4102
imp 4103 89
+ 250 127
= 17 4105
imp 4106 89
all 4107
imp 4108 89
imp 4109 89
imp 4104 4110
imp 4111 89
imp 4112 89
imp 300 4113
imp 4114 89
imp 4115 89
imp 258 4116
imp 4117 89
imp 4118 89
all 4119
imp 4120 89
imp 4121 89
all 4122
imp 4123 89
imp 917 104
imp 4124 4125
all 4126
all 4127
ind 1020
spec 919 1 1621
mp 917 4130 1621
subst 3405 1 51 4131 3531
spec 919 5 1621
mp 4124 4133 1621
subst 1499 51 1 4132 4134
intro 4135
intro 4136
gen 4137
gen 4138
mp 4128 4129 4139
= 17 385
imp 4141 89
imp 1146 4142
imp 4143 89
imp 4144 89
all 4145
= 169 1222
imp 4147 89
all 4148
imp 4149 89
imp 4150 297
all 4151
all 4152
s 848
* 4154 5
s 4155
= 740 4156
imp 4157 89
all 4158
imp 4159 89
* 1 4156
+ 4161 112
= 17 4162
imp 4163 89
all 4164
imp 4165 89
imp 4166 89
imp 4160 4167
imp 4168 89
imp 4169 89
imp 4153 4170
imp 4171 89
imp 4172 89
imp 258 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
= 5 646
imp 4182 89
imp 2244 4183
imp 4184 89
imp 4185 89
all 4186
imp 4187 89
imp 4181 4188
spec 988 17 1621
spec 4189 5 4190
mp 4070 4191 1621
= 17 646
imp 4193 89
imp 2244 4194
imp 4195 89
imp 4196 89
all 4197
= 637 4156
imp 4199 89
all 4200
imp 4201 89
+ 4161 127
= 17 4203
imp 4204 89
all 4205
imp 4206 89
imp 4207 89
imp 4202 4208
imp 4209 89
imp 4210 89
imp 4153 4211
imp 4212 89
imp 4213 89
imp 258 4214
imp 4215 89
imp 4216 89
all 4217
imp 4218 89
imp 4219 89
all 4220
imp 4221 89
= 169 1187
imp 4223 89
all 4224
imp 4225 89
imp 4226 297
all 4227
all 4228
s 1022
* 4230 5
s 4231
= 740 4232
imp 4233 89
all 4234
imp 4235 89
* 1 4232
+ 4237 112
= 17 4238
imp 4239 89
all 4240
imp 4241 89
imp 4242 89
imp 4236 4243
imp 4244 89
imp 4245 89
imp 4229 4246
imp 4247 89
imp 4248 89
imp 258 4249
imp 4250 89
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
all 4255
imp 4256 89
* 638 1
= 5 4258
imp 4259 89
imp 2152 4260
imp 4261 89
imp 4262 89
all 4263
imp 4264 89
imp 4257 4265
spec 988 112 1621
spec 4266 5 4267
mp 4222 4268 1621
* 638 17
= 4270 1
mp 4193 1621 1621
intro 4272
intro 4273
mp 4195 1621 4274
intro 4275
dne 4276
subst 1626 17 646 4277 1629
= 4270 4258
= 1046 1224
imp 4280 89
all 4281
imp 4282 89
+ 1229 446
= 17 4284
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 4283 4289
imp 4290 89
imp 4291 89
imp 1221 4292
imp 4293 89
imp 4294 89
imp 258 4295
imp 4296 89
imp 4297 89
all 4298
imp 4299 89
imp 4300 89
all 4301
imp 4302 89
imp 2152 1499
imp 4303 4304
imp 2705 104
imp 1372 4306
all 4307
spec 4308 5 1621
spec 4305 1 4309
= 112 643
imp 4311 89
imp 2393 4312
mp 2393 1621 1621
intro 4314
intro 4315
mp 4313 1621 4316
intro 4317
dne 4318
mp 2393 4310 4319
mp 2244 1621 1621
intro 4321
intro 4322
mp 4195 1621 4323
intro 4324
dne 4325
mp 2244 4320 4326
refl 643
law 4328
subst 4279 5 1 4327 4329
subst 4271 646 17 4278 4330
mp 4311 1621 1621
intro 4332
intro 4333
mp 4313 1621 4334
intro 4335
dne 4336
subst 2283 643 17 4331 4337
mp 2156 1621 4338
intro 4339
gen 4340
mp 4198 4269 4341
intro 4342
dne 4343
mp 37 1621 4344
intro 4345
gen 4346
mp 4146 4192 4347
intro 4348
dne 4349
intro 4350
intro 4351
gen 4352
gen 4353
intro 4354
gen 4355
mp 4100 4140 4356
mp 1021 4035 4357
intro 4358
imp 944 326
all 4360
imp 991 4361
all 4362
imp 917 326
all 4364
ind 991
spec 317 0 1621
subst 326 51 1 4132 4367
intro 4368
gen 4369
mp 4365 4366 4370
= 5 385
imp 4372 89
imp 1146 4373
imp 4374 89
imp 4375 89
all 4376
imp 4377 89
imp 4094 4378
spec 988 5 1621
spec 4379 1 4380
mp 944 4381 1621
subst 1631 5 979 1621 2015
= 313 380
imp 4384 89
all 4385
imp 4386 89
= 313 636
imp 4388 89
all 4389
imp 4390 89
= 313 643
imp 4392 89
all 4393
imp 4394 89
imp 326 4395
imp 4391 4396
spec 333 168 1621
spec 4397 1 4398
spec 317 17 1621
mp 4387 4399 4400
imp 1146 326
spec 4402 1 1621
mp 978 4403 1621
mp 326 4401 4404
subst 326 979 5 4383 4405
intro 4406
mp 980 1621 1621
intro 4408
intro 4409
mp 982 1621 4410
intro 4411
dne 4412
mp 980 4407 4413
intro 4414
mp 978 1621 1621
intro 4416
intro 4417
mp 982 1621 4418
intro 4419
dne 4420
mp 978 4415 4421
intro 4422
mp 983 4423 1621
mp 322 1621 4424
intro 4425
gen 4426
mp 985 4382 4427
intro 4428
dne 4429
intro 4430
gen 4431
intro 4432
gen 4433
mp 4363 4371 4434
mp 992 4359 4435
intro 4436
imp 4146 89
= 112 646
imp 4439 89
imp 2244 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
s 4270
= 7 4446
imp 4447 89
all 4448
imp 4449 89
* 1 4446
+ 4451 5
= 112 4452
imp 4453 89
all 4454
imp 4455 89
imp 4456 89
imp 4450 4457
imp 4458 89
imp 4459 89
all 4460
= 446 270
imp 4462 89
all 4463
imp 4464 89
imp 4465 89
imp 268 4466
imp 4467 89
imp 4468 89
all 4469
imp 4470 89
all 4471
spec 417 5 1621
spec 4472 1 4473
spec 415 112 4474
= 127 4258
imp 4476 89
imp 2152 4477
imp 4478 89
imp 4479 89
all 4480
imp 4481 89
spec 4480 1 1621
= 127 251
imp 4484 89
all 4485
imp 4486 89
imp 4487 89
imp 249 4488
imp 4489 89
= 590 270
imp 4491 89
all 4492
imp 4493 89
imp 4494 89
imp 268 4495
imp 4496 89
= 590 289
imp 4498 89
all 4499
imp 4500 89
imp 4501 89
imp 287 4502
imp 4503 89
imp 4497 4504
imp 1116 4505
all 4506
all 4507
= 169 1121
imp 4509 89
all 4510
imp 4511 89
+ 1126 17
= 127 4513
imp 4514 89
all 4515
imp 4516 89
imp 4517 89
imp 4512 4518
imp 4519 89
imp 4520 89
imp 4508 4521
imp 4522 89
imp 4523 89
imp 4490 4524
imp 4525 89
imp 4526 89
all 4527
imp 4528 89
spec 2242 17 1621
* 51 17
s 4531
= 243 4532
imp 4533 89
all 4534
imp 4535 89
* 1 4532
+ 4537 51
= 112 4538
imp 4539 89
all 4540
imp 4541 89
imp 4542 89
imp 4536 4543
imp 4544 89
* 281 127
s 4546
= 280 4547
imp 4548 89
all 4549
imp 4550 89
* 1 4547
+ 4552 278
= 446 4553
imp 4554 89
all 4555
imp 4556 89
imp 4557 89
imp 4551 4558
imp 4559 89
imp 822 4560
imp 948 4561
all 4562
all 4563
imp 4564 4460
imp 4565 89
imp 4566 89
imp 4545 4567
imp 4568 89
spec 4527 5 1621
mp 4545 1621 1621
= 740 1222
imp 4572 89
all 4573
imp 4574 89
= 7 462
imp 4576 89
all 4577
imp 4578 89
* 1 462
+ 4580 5
= 590 4581
imp 4582 89
all 4583
imp 4584 89
imp 4585 89
imp 4579 4586
imp 4587 89
+ 3874 1
s 380
* 4590 446
s 4591
= 4589 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 3873
= 590 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
imp 4588 4605
imp 4575 4606
* 281 590
s 4608
= 280 4609
imp 4610 89
all 4611
imp 4612 89
* 1 4609
+ 4614 278
= 597 4615
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
imp 4613 4620
imp 4621 89
imp 606 4622
imp 4226 4623
all 4624
spec 4625 5 1621
spec 4607 1 4626
= 1439 1022
imp 4628 89
all 4629
imp 4630 89
= 740 765
imp 4632 89
all 4633
imp 4634 89
= 1795 5
imp 4636 89
all 4637
imp 4638 89
= 740 5
imp 4640 89
all 4641
imp 4642 89
imp 4639 4643
imp 4635 4644
= 637 17
imp 4646 89
all 4647
imp 4648 89
= 637 5
imp 4650 89
all 4651
imp 4652 89
imp 108 4653
imp 4649 4654
all 4655
spec 125 6 1621
spec 4656 590 4657
spec 4645 848 4658
mp 948 4659 1621
spec 102 590 1621
mp 4631 4660 4661
mp 4039 4627 4662
mp 822 4663 1621
intro 4664
intro 4665
gen 4666
gen 4667
mp 4564 1621 4668
mp 4459 4669 1621
intro 4670
mp 4566 4571 4671
intro 4672
mp 4569 4570 4673
intro 4674
mp 4529 4530 4675
intro 4676
mp 2244 1621 4677
+ 953 1
* 4043 17
s 4680
= 4679 4681
imp 4682 89
all 4683
imp 4684 89
* 1 4681
+ 4686 952
= 112 4687
imp 4688 89
all 4689
imp 4690 89
imp 4691 89
imp 4685 4692
imp 4693 89
= 637 4681
imp 4695 89
all 4696
imp 4697 89
+ 4686 127
= 112 4699
imp 4700 89
all 4701
imp 4702 89
imp 4703 89
imp 4698 4704
imp 4705 89
* 4154 112
s 4707
= 1046 4708
imp 4709 89
all 4710
imp 4711 89
* 1 4708
+ 4713 446
= 127 4714
imp 4715 89
all 4716
imp 4717 89
imp 4718 89
imp 4712 4719
imp 4720 89
= 7 4708
imp 4722 89
all 4723
imp 4724 89
+ 4713 5
= 127 4726
imp 4727 89
all 4728
imp 4729 89
imp 4730 89
imp 4725 4731
imp 4732 89
imp 4733 2283
imp 4721 4734
* 4230 127
s 4736
= 169 4737
imp 4738 89
all 4739
imp 4740 89
* 1 4737
+ 4742 17
= 446 4743
imp 4744 89
all 4745
imp 4746 89
imp 4747 89
imp 4741 4748
imp 4749 89
= 7 4737
imp 4751 89
all 4752
imp 4753 89
+ 4742 5
= 446 4755
imp 4756 89
all 4757
imp 4758 89
imp 4759 89
imp 4754 4760
imp 4761 89
imp 4762 104
imp 4750 4763
all 4764
= 169 462
imp 4766 89
all 4767
imp 4768 89
+ 4580 17
= 590 4770
imp 4771 89
all 4772
imp 4773 89
imp 4774 89
imp 4769 4775
imp 4776 89
imp 4588 104
imp 4777 4778
all 4779
all 4780
= 597 540
imp 4782 89
all 4783
imp 4784 89
imp 4785 89
imp 538 4786
imp 4787 89
= 597 692
imp 4789 89
all 4790
imp 4791 89
imp 4792 89
imp 691 4793
imp 4794 89
imp 4795 104
imp 4788 4796
all 4797
all 4798
all 4799
spec 705 17 1621
spec 4800 5 4801
spec 4781 636 4802
spec 4765 112 4803
spec 4735 646 4804
mp 4706 4805 1621
= 1046 638
imp 4807 89
all 4808
imp 4809 89
= 1513 848
imp 4811 89
all 4812
imp 4813 89
* 848 112
s 4815
= 7 4816
imp 4817 89
all 4818
imp 4819 89
* 1 4816
+ 4821 5
= 127 4822
imp 4823 89
all 4824
imp 4825 89
imp 4826 89
imp 4820 4827
imp 4828 89
+ 1121 1
= 4830 4708
imp 4831 89
all 4832
imp 4833 89
+ 4713 1120
= 127 4835
imp 4836 89
all 4837
imp 4838 89
imp 4839 89
imp 4834 4840
imp 4841 89
imp 4829 4842
imp 4814 4843
imp 4039 4561
all 4845
spec 4846 127 1621
spec 4844 1 4847
spec 92 636 1621
mp 4810 4848 4849
mp 4459 4850 1621
mp 4694 4806 4851
mp 4439 4678 4852
intro 4853
mp 4442 4483 4854
intro 4855
mp 4482 1621 4856
intro 4857
gen 4858
mp 4461 4475 4859
intro 4860
dne 4861
intro 4862
mp 932 1621 1621
intro 4864
intro 4865
mp 934 1621 4866
intro 4867
dne 4868
mp 932 4863 4869
intro 4870
mp 855 1621 1621
intro 4872
intro 4873
mp 934 1621 4874
intro 4875
dne 4876
mp 855 4871 4877
intro 4878
mp 935 1621 1621
intro 4880
intro 4881
mp 937 1621 4882
intro 4883
dne 4884
mp 935 4879 4885
intro 4886
mp 258 1621 1621
intro 4888
intro 4889
mp 937 1621 4890
intro 4891
dne 4892
mp 258 4887 4893
intro 4894
mp 938 4895 1621
mp 4445 1621 4896
intro 4897
gen 4898
mp 940 1621 4899
intro 4900
dne 4901
mp 4438 1621 4902
intro 4903
gen 4904
mp 943 1621 4905
intro 4906
dne 4907
intro 4908
gen 4909
gen 4910
mp 989 4437 4911
intro 4912
= 5 51
= 17 51
= 637 4532
imp 4916 89
all 4917
imp 4918 89
+ 4537 127
= 112 4920
imp 4921 89
all 4922
imp 4923 89
imp 4924 89
imp 4919 4925
imp 4926 89
= 7 4532
imp 4928 89
all 4929
imp 4930 89
+ 4537 5
= 112 4932
imp 4933 89
all 4934
imp 4935 89
imp 4936 89
imp 4931 4937
imp 4938 89
= 112 1
imp 4939 4940
imp 4927 4941
* 51 112
s 4943
= 169 4944
imp 4945 89
all 4946
imp 4947 89
* 1 4944
+ 4949 17
= 127 4950
imp 4951 89
all 4952
imp 4953 89
imp 4954 89
imp 4948 4955
imp 4956 89
= 7 4944
imp 4958 89
all 4959
imp 4960 89
+ 4949 5
= 127 4962
imp 4963 89
all 4964
imp 4965 89
imp 4966 89
imp 4961 4967
imp 4968 89
imp 4969 104
imp 4957 4970
all 4971
= 590 540
imp 4973 89
all 4974
imp 4975 89
imp 4976 89
imp 538 4977
imp 4978 89
= 590 692
imp 4980 89
all 4981
imp 4982 89
imp 4983 89
imp 691 4984
imp 4985 89
imp 4986 104
imp 4979 4987
all 4988
all 4989
all 4990
spec 705 5 1621
spec 4991 1 4992
spec 703 0 4993
spec 4972 17 4994
spec 4942 51 4995
mp 905 4996 1621
mp 258 4997 1621
intro 4998
mp 905 1621 1621
intro 5000
intro 5001
mp 907 1621 5002
intro 5003
dne 5004
mp 905 4999 5005
intro 5006
mp 300 1621 1621
intro 5008
intro 5009
mp 907 1621 5010
intro 5011
dne 5012
mp 300 5007 5013
intro 5014
mp 908 1621 1621
intro 5016
intro 5017
mp 910 1621 5018
intro 5019
dne 5020
mp 908 5015 5021
intro 5022
mp 910 1621 4890
intro 5024
dne 5025
mp 258 5023 5026
intro 5027
mp 911 5028 1621
mp 4915 1621 5029
intro 5030
gen 5031
mp 913 1621 5032
intro 5033
dne 5034
mp 4914 1621 5035
intro 5036
gen 5037
mp 916 1621 5038
intro 5039
dne 5040
intro 5041
gen 5042
mp 920 4913 5043
intro 5044
imp 944 89
all 5046
imp 5047 89
imp 892 5048
all 5049
imp 917 89
all 5051
imp 5052 89
ind 892
spec 5051 51 1621
mp 312 5055 1621
intro 5056
mp 5053 5054 5057
imp 4094 89
all 5059
imp 5060 89
spec 5059 58 1621
* 638 112
s 5063
+ 5064 1
= 5065 4045
imp 5066 89
all 5067
imp 5068 89
+ 4050 5063
= 17 5070
imp 5071 89
all 5072
imp 5073 89
imp 5074 89
imp 5069 5075
imp 5076 89
imp 5077 89
imp 4042 5078
imp 5079 89
imp 5080 89
imp 258 5081
imp 5082 89
imp 5083 89
all 5084
imp 5085 89
imp 5086 89
all 5087
imp 5088 89
imp 978 5089
spec 888 5 1621
spec 5090 1 5091
mp 847 5092 1621
mp 886 5062 5093
intro 5094
mp 5061 1621 5095
intro 5096
gen 5097
mp 891 1621 5098
intro 5099
dne 5100
intro 5101
gen 5102
mp 5050 5058 5103
mp 893 5045 5104
intro 5105
* 638 127
s 5107
+ 5108 1
= 5109 4045
imp 5110 89
all 5111
imp 5112 89
+ 4050 5107
= 17 5114
imp 5115 89
all 5116
imp 5117 89
imp 5118 89
imp 5113 5119
imp 5120 89
imp 5121 89
imp 4042 5122
imp 5123 89
imp 5124 89
imp 258 5125
imp 5126 89
imp 5127 89
all 5128
imp 5129 89
imp 5130 89
all 5131
imp 5132 89
* 848 446
s 5134
+ 5135 1
= 5136 4156
imp 5137 89
all 5138
imp 5139 89
+ 4161 5134
= 17 5141
imp 5142 89
all 5143
imp 5144 89
imp 5145 89
imp 5140 5146
imp 5147 89
imp 5148 89
imp 4153 5149
imp 5150 89
imp 5151 89
imp 258 5152
imp 5153 89
imp 5154 89
all 5155
imp 5156 89
imp 5157 89
all 5158
imp 5159 89
= 7 459
imp 5161 89
all 5162
imp 5163 89
* 1 459
+ 5165 5
= 590 5166
imp 5167 89
all 5168
imp 5169 89
imp 5170 89
imp 5164 5171
imp 5172 89
imp 5173 277
imp 4150 5174
all 5175
all 5176
imp 5177 89
imp 5148 5178
imp 5179 89
imp 5180 89
all 5181
imp 5182 89
imp 5183 89
all 5184
imp 606 277
imp 4226 5186
all 5187
all 5188
imp 5189 89
imp 4245 5190
imp 5191 89
imp 5192 89
all 5193
imp 5194 89
imp 5195 89
all 5196
imp 5197 89
* 380 17
= 798 767
imp 5200 89
all 5201
imp 5202 89
imp 5203 89
imp 764 5204
imp 5205 89
imp 5206 277
imp 758 5207
all 5208
all 5209
imp 5210 89
imp 754 5211
imp 5212 89
imp 5213 89
all 5214
imp 5215 89
imp 5216 89
all 5217
imp 5218 89
all 5219
all 5220
spec 790 5 1621
spec 5221 1 5222
spec 788 380 5223
spec 5198 5199 5224
* 1022 590
s 5226
+ 5227 1
= 5228 4232
imp 5229 89
all 5230
imp 5231 89
+ 4237 5226
= 17 5233
imp 5234 89
all 5235
imp 5236 89
imp 5237 89
imp 5232 5238
imp 5239 89
imp 5240 89
imp 4229 5241
imp 5242 89
imp 5243 89
imp 258 5244
imp 5245 89
imp 5246 89
all 5247
imp 5248 89
imp 5249 89
all 5250
imp 5251 89
= 169 1321
imp 5253 89
all 5254
imp 5255 89
imp 5256 297
all 5257
all 5258
* 1222 597
s 5260
+ 5261 1
s 1222
* 5263 5
s 5264
= 5262 5265
imp 5266 89
all 5267
imp 5268 89
* 1 5265
+ 5270 5260
= 17 5271
imp 5272 89
all 5273
imp 5274 89
imp 5275 89
imp 5269 5276
imp 5277 89
imp 5278 89
imp 5259 5279
imp 5280 89
imp 5281 89
imp 258 5282
imp 5283 89
imp 5284 89
all 5285
imp 5286 89
imp 5287 89
all 5288
imp 5289 89
= 112 251
imp 5291 89
all 5292
imp 5293 89
imp 5294 89
imp 249 5295
imp 5296 89
= 446 289
imp 5298 89
all 5299
imp 5300 89
imp 5301 89
imp 287 5302
imp 5303 89
imp 4468 5304
imp 4226 5305
all 5306
all 5307
= 112 5233
imp 5309 89
all 5310
imp 5311 89
imp 5312 89
imp 5232 5313
imp 5314 89
imp 5315 89
imp 5308 5316
imp 5317 89
imp 5318 89
imp 5297 5319
imp 5320 89
imp 5321 89
all 5322
imp 5323 89
spec 5288 5 1621
spec 5322 1 1621
= 243 4944
imp 5327 89
all 5328
imp 5329 89
+ 4949 51
= 127 5331
imp 5332 89
all 5333
imp 5334 89
imp 5335 89
imp 5330 5336
imp 5337 89
= 313 848
imp 5339 89
all 5340
imp 5341 89
= 313 1022
imp 5343 89
all 5344
imp 5345 89
* 51 127
s 5347
= 7 5348
imp 5349 89
all 5350
imp 5351 89
* 1 5348
+ 5353 5
= 446 5354
imp 5355 89
all 5356
imp 5357 89
imp 5358 89
imp 5352 5359
imp 5360 89
imp 5361 4939
imp 5346 5362
spec 5176 0 1621
spec 5363 51 5364
spec 317 446 1621
mp 5342 5365 5366
mp 5338 5367 1621
mp 258 1621 5368
= 5 597
imp 5370 89
* 281 446
s 5372
= 280 5373
imp 5374 89
all 5375
imp 5376 89
* 1 5373
+ 5378 278
= 590 5379
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
imp 5377 5384
imp 5385 89
+ 281 1
= 5387 1222
imp 5388 89
all 5389
imp 5390 89
+ 4590 1
= 5392 1187
imp 5393 89
all 5394
imp 5395 89
* 4590 590
s 5397
= 7 5398
imp 5399 89
all 5400
imp 5401 89
* 1 5398
+ 5403 5
= 597 5404
imp 5405 89
all 5406
imp 5407 89
imp 5408 89
imp 5402 5409
imp 5410 89
* 4590 127
s 5412
= 7 5413
imp 5414 89
all 5415
imp 5416 89
* 1 5413
+ 5418 5
= 446 5419
imp 5420 89
all 5421
imp 5422 89
imp 5423 89
imp 5417 5424
imp 5425 89
imp 5411 5426
imp 5396 5427
imp 774 5173
imp 5256 5429
all 5430
spec 5431 6 1621
spec 5428 58 5432
= 5392 6
imp 5434 89
all 5435
imp 5436 89
imp 4643 5437
spec 175 6 1621
spec 5438 597 5439
mp 1116 5440 1621
mp 5391 5433 5441
= 740 798
imp 5443 89
all 5444
imp 5445 89
* 380 590
s 5447
= 7 5448
imp 5449 89
all 5450
imp 5451 89
* 1 5448
+ 5453 5
= 597 5454
imp 5455 89
all 5456
imp 5457 89
imp 5458 89
imp 5452 5459
imp 5460 89
= 4589 5398
imp 5462 89
all 5463
imp 5464 89
+ 5403 3873
= 597 5466
imp 5467 89
all 5468
imp 5469 89
imp 5470 89
imp 5465 5471
imp 5472 89
imp 5461 5473
imp 5446 5474
* 281 597
s 5476
= 280 5477
imp 5478 89
all 5479
imp 5480 89
* 1 5477
+ 5482 278
= 765 5483
imp 5484 89
all 5485
imp 5486 89
imp 5487 89
imp 5481 5488
imp 5489 89
imp 774 5490
imp 1218 5491
all 5492
spec 5493 5 1621
spec 5475 1 5494
mp 1116 5495 1621
all 5431
= 169 1557
imp 5498 89
all 5499
imp 5500 89
imp 5501 808
all 5502
all 5503
= 740 1187
imp 5505 89
all 5506
imp 5507 89
imp 699 5461
imp 5508 5509
imp 5504 5510
= 169 1085
imp 5512 89
all 5513
imp 5514 89
* 168 798
s 5516
= 7 5517
imp 5518 89
all 5519
imp 5520 89
* 1 5517
+ 5522 5
= 1036 5523
imp 5524 89
all 5525
imp 5526 89
imp 5527 89
imp 5521 5528
imp 5529 89
imp 5530 774
imp 5515 5531
all 5532
all 5533
imp 5173 774
imp 5256 5535
imp 5534 5536
all 5537
* 168 1036
s 5539
= 7 5540
imp 5541 89
all 5542
imp 5543 89
* 1 5540
+ 5545 5
= 1179 5546
imp 5547 89
all 5548
imp 5549 89
imp 5550 89
imp 5544 5551
imp 5552 89
imp 5553 807
imp 589 5554
all 5555
all 5556
imp 606 807
imp 815 5558
imp 5557 5559
all 5560
all 5561
* 168 1179
s 5563
= 7 5564
imp 5565 89
all 5566
imp 5567 89
* 1 5564
+ 5569 5
= 1084 5570
imp 5571 89
all 5572
imp 5573 89
imp 5574 89
imp 5568 5575
imp 5576 89
= 1036 599
imp 5578 89
all 5579
imp 5580 89
imp 5581 89
imp 596 5582
imp 5583 89
imp 5577 5584
imp 589 5585
all 5586
all 5587
= 765 718
imp 5589 89
all 5590
imp 5591 89
imp 5592 89
imp 716 5593
imp 5594 89
imp 5595 5530
imp 815 5596
imp 5588 5597
all 5598
all 5599
all 5600
* 168 1084
s 5602
= 7 5603
imp 5604 89
all 5605
imp 5606 89
* 1 5603
+ 5608 5
= 1047 5609
imp 5610 89
all 5611
imp 5612 89
imp 5613 89
imp 5607 5614
imp 5615 89
imp 5616 606
imp 589 5617
all 5618
all 5619
imp 822 5553
imp 815 5621
imp 5620 5622
all 5623
all 5624
all 5625
all 5626
= 1076 800
imp 5628 89
all 5629
imp 5630 89
imp 5631 89
imp 797 5632
imp 5633 89
imp 5634 606
imp 589 5635
all 5636
all 5637
= 1084 599
imp 5639 89
all 5640
imp 5641 89
imp 5642 89
imp 596 5643
imp 5644 89
imp 822 5645
imp 815 5646
imp 5638 5647
all 5648
all 5649
all 5650
all 5651
all 5652
spec 831 446 1621
spec 5653 127 5654
spec 5627 112 5655
spec 5601 17 5656
spec 5562 1022 5657
spec 5538 5 5658
spec 5511 1 5659
mp 5497 5660 1621
mp 4150 5661 1621
mp 277 5662 1621
mp 5173 5496 5663
mp 5386 5442 5664
intro 5665
= 25 765
imp 5667 89
all 5668
imp 5669 89
imp 1499 89
imp 5671 4643
imp 121 5672
spec 210 5 1621
spec 5673 597 5674
= 740 6
imp 5676 89
all 5677
imp 5678 89
imp 5679 121
spec 349 5 1621
spec 5680 597 5681
mp 4150 5682 1621
mp 5670 5675 5683
mp 5371 5684 1621
mp 1116 5666 5685
mp 296 1621 5686
intro 5687
* 6 17
s 5689
+ 5690 1
s 6
* 5692 127
s 5693
= 5691 5694
imp 5695 89
all 5696
imp 5697 89
* 1 5694
+ 5699 5689
= 446 5700
imp 5701 89
all 5702
imp 5703 89
imp 5704 89
imp 5698 5705
imp 5706 89
subst 1631 5 597 1621 2015
+ 1189 1
s 1187
* 5710 127
s 5711
= 5709 5712
imp 5713 89
all 5714
imp 5715 89
* 1 5712
+ 5717 1188
= 446 5718
imp 5719 89
all 5720
imp 5721 89
imp 5722 89
imp 5716 5723
imp 5724 89
* 1222 112
s 5726
= 7 5727
imp 5728 89
all 5729
imp 5730 89
* 1 5727
+ 5732 5
= 127 5733
imp 5734 89
all 5735
imp 5736 89
imp 5737 89
imp 5731 5738
imp 5739 89
= 1023 5727
imp 5741 89
all 5742
imp 5743 89
+ 5732 597
= 127 5745
imp 5746 89
all 5747
imp 5748 89
imp 5749 89
imp 5744 5750
imp 5751 89
* 1187 127
s 5753
= 1688 5754
imp 5755 89
all 5756
imp 5757 89
* 1 5754
+ 5759 765
= 446 5760
imp 5761 89
all 5762
imp 5763 89
imp 5764 89
imp 5758 5765
imp 5766 89
= 7 5754
imp 5768 89
all 5769
imp 5770 89
+ 5759 5
= 446 5772
imp 5773 89
all 5774
imp 5775 89
imp 5776 89
imp 5771 5777
imp 5778 89
imp 5779 3658
imp 5767 5780
* 1321 446
s 5782
= 169 5783
imp 5784 89
all 5785
imp 5786 89
* 1 5783
+ 5788 17
= 590 5789
imp 5790 89
all 5791
imp 5792 89
imp 5793 89
imp 5787 5794
imp 5795 89
= 7 5783
imp 5797 89
all 5798
imp 5799 89
+ 5788 5
= 590 5801
imp 5802 89
all 5803
imp 5804 89
imp 5805 89
imp 5800 5806
imp 5807 89
imp 5808 104
imp 5796 5809
all 5810
= 169 5448
imp 5812 89
all 5813
imp 5814 89
+ 5453 17
= 597 5816
imp 5817 89
all 5818
imp 5819 89
imp 5820 89
imp 5815 5821
imp 5822 89
imp 5461 104
imp 5823 5824
all 5825
all 5826
= 765 540
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
imp 538 5832
imp 5833 89
= 765 692
imp 5835 89
all 5836
imp 5837 89
imp 5838 89
imp 691 5839
imp 5840 89
imp 5841 104
imp 5834 5842
all 5843
all 5844
all 5845
spec 705 112 1621
spec 5846 17 5847
spec 5827 597 5848
spec 5811 590 5849
spec 5781 1 5850
* 1222 446
s 5852
= 1023 5853
imp 5854 89
all 5855
imp 5856 89
* 1 5853
+ 5858 597
= 590 5859
imp 5860 89
all 5861
imp 5862 89
imp 5863 89
imp 5857 5864
imp 5865 89
= 1688 1222
imp 5867 89
all 5868
imp 5869 89
= 1789 1187
imp 5871 89
all 5872
imp 5873 89
* 1187 590
s 5875
= 7 5876
imp 5877 89
all 5878
imp 5879 89
* 1 5876
+ 5881 5
= 597 5882
imp 5883 89
all 5884
imp 5885 89
imp 5886 89
imp 5880 5887
imp 5888 89
imp 5889 5779
imp 5874 5890
spec 5431 597 1621
spec 5891 590 5892
spec 92 1022 1621
mp 5870 5893 5894
mp 5866 5895 1621
mp 5752 5851 5896
= 169 503
imp 5898 89
all 5899
imp 5900 89
* 1 503
+ 5902 17
= 446 5903
imp 5904 89
all 5905
imp 5906 89
imp 5907 89
imp 5901 5908
imp 5909 89
subst 5910 5 597 1621 1621
mp 5740 5897 5911
subst 5725 590 1 5912 1621
subst 5707 597 5 5708 5913
mp 296 1621 5914
intro 5915
mp 5371 5688 5916
intro 5917
dne 5918
intro 5919
intro 5920
gen 5921
gen 5922
mp 4153 1621 5923
mp 5148 5924 1621
intro 5925
mp 5151 5369 5926
intro 5927
mp 5154 5326 5928
intro 5929
mp 5324 5325 5930
intro 5931
intro 5932
mp 5177 1621 1621
intro 5934
intro 5935
mp 5179 1621 5936
intro 5937
dne 5938
mp 5177 5933 5939
intro 5940
mp 5148 1621 1621
intro 5942
intro 5943
mp 5179 1621 5944
intro 5945
dne 5946
mp 5148 5941 5947
intro 5948
mp 5180 5949 1621
mp 5290 1621 5950
intro 5951
gen 5952
mp 5182 1621 5953
intro 5954
dne 5955
mp 5252 1621 5956
intro 5957
gen 5958
mp 5185 5225 5959
intro 5960
dne 5961
intro 5962
mp 754 1621 1621
intro 5964
intro 5965
mp 837 1621 5966
intro 5967
dne 5968
mp 754 5963 5969
intro 5970
mp 835 1621 1621
intro 5972
intro 5973
mp 837 1621 5974
intro 5975
dne 5976
mp 835 5971 5977
intro 5978
mp 838 1621 1621
intro 5980
intro 5981
mp 840 1621 5982
intro 5983
dne 5984
mp 838 5979 5985
intro 5986
mp 840 1621 4890
intro 5988
dne 5989
mp 258 5987 5990
intro 5991
mp 841 5992 1621
mp 5160 1621 5993
intro 5994
gen 5995
mp 843 1621 5996
intro 5997
dne 5998
mp 5133 1621 5999
intro 6000
gen 6001
mp 846 1621 6002
intro 6003
dne 6004
intro 6005
gen 6006
gen 6007
mp 889 5106 6008
intro 6009
* 380 597
s 6011
= 7 6012
imp 6013 89
all 6014
imp 6015 89
* 1 6012
+ 6017 5
= 765 6018
imp 6019 89
all 6020
imp 6021 89
imp 6022 89
imp 6016 6023
imp 6024 89
imp 6025 89
all 6026
imp 807 89
all 6028
imp 6029 89
= 1036 270
imp 6031 89
all 6032
imp 6033 89
imp 6034 89
imp 268 6035
imp 6036 89
imp 6037 89
all 6038
imp 6039 89
all 6040
spec 417 590 1621
spec 6041 446 6042
spec 6030 5 6043
= 169 6012
imp 6045 89
all 6046
imp 6047 89
+ 6017 17
= 765 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
* 636 765
s 6057
= 7 6058
imp 6059 89
all 6060
imp 6061 89
* 1 6058
+ 6063 5
= 798 6064
imp 6065 89
all 6066
imp 6067 89
imp 6068 89
imp 6062 6069
imp 6070 89
* 636 590
s 6072
= 169 6073
imp 6074 89
all 6075
imp 6076 89
* 1 6073
+ 6078 17
= 597 6079
imp 6080 89
all 6081
imp 6082 89
imp 6083 89
imp 6077 6084
imp 6085 89
= 7 6073
imp 6087 89
all 6088
imp 6089 89
+ 6078 5
= 597 6091
imp 6092 89
all 6093
imp 6094 89
imp 6095 89
imp 6090 6096
imp 6097 89
imp 6098 104
imp 6086 6099
* 638 597
s 6101
= 169 6102
imp 6103 89
all 6104
imp 6105 89
* 1 6102
+ 6107 17
= 765 6108
imp 6109 89
all 6110
imp 6111 89
imp 6112 89
imp 6106 6113
imp 6114 89
= 7 6102
imp 6116 89
all 6117
imp 6118 89
+ 6107 5
= 765 6120
imp 6121 89
all 6122
imp 6123 89
imp 6124 89
imp 6119 6125
imp 6126 89
imp 6127 104
imp 6115 6128
all 6129
* 380 765
s 6131
= 169 6132
imp 6133 89
all 6134
imp 6135 89
* 1 6132
+ 6137 17
= 798 6138
imp 6139 89
all 6140
imp 6141 89
imp 6142 89
imp 6136 6143
imp 6144 89
= 7 6132
imp 6146 89
all 6147
imp 6148 89
+ 6137 5
= 798 6150
imp 6151 89
all 6152
imp 6153 89
imp 6154 89
imp 6149 6155
imp 6156 89
imp 6157 104
imp 6145 6158
all 6159
all 6160
= 1036 540
imp 6162 89
all 6163
imp 6164 89
imp 6165 89
imp 538 6166
imp 6167 89
= 1036 692
imp 6169 89
all 6170
imp 6171 89
imp 6172 89
imp 691 6173
imp 6174 89
imp 6175 104
imp 6168 6176
all 6177
all 6178
all 6179
spec 705 446 1621
spec 6180 127 6181
spec 6161 17 6182
spec 6130 1 6183
spec 6100 5 6184
= 740 127
imp 6186 89
all 6187
imp 6188 89
= 637 446
imp 6190 89
all 6191
imp 6192 89
imp 6071 6098
imp 6193 6194
imp 758 5531
all 6196
spec 6197 17 1621
spec 6195 1 6198
mp 6189 6199 1621
mp 6025 6200 1621
mp 4588 6185 6201
mp 4777 6202 1621
subst 6071 1 5 6203 1621
mp 6056 1621 6204
intro 6205
gen 6206
mp 6027 6044 6207
intro 6208
dne 6209
intro 6210
intro 6211
intro 6212
gen 6213
gen 6214
gen 6215
gen 6216
gen 6217
gen 6218
gen 6219
mp 832 6010 6220
intro 6221
imp 445 365
imp 326 6223
all 6224
+ 446 17
+ 6226 1
= 6227 5
imp 6228 89
all 6229
imp 6230 89
imp 6231 89
imp 6225 6232
imp 6233 89
imp 6234 89
imp 326 6235
imp 6236 89
imp 6237 89
all 6238
+ 1312 1
= 6240 5
imp 6241 89
all 6242
imp 6243 89
imp 6244 89
imp 368 6245
imp 6246 89
imp 6247 89
imp 326 6248
imp 6249 89
imp 6250 89
all 6251
imp 6252 89
spec 378 113 1621
spec 6253 5 6254
imp 807 277
imp 948 6256
all 6257
all 6258
imp 6259 89
imp 1004 6260
imp 6261 89
imp 6262 89
all 6263
imp 6264 89
imp 6265 89
all 6266
imp 6267 89
imp 774 725
imp 758 6269
all 6270
all 6271
imp 6272 89
all 6273
= 1519 5
imp 6275 89
all 6276
imp 6277 89
imp 2124 365
imp 326 6279
all 6280
= 1030 5
imp 6282 89
all 6283
imp 6284 89
imp 807 725
imp 948 6286
all 6287
all 6288
imp 6289 89
all 6290
imp 6291 89
imp 6285 6292
imp 6281 6293
imp 326 6294
= 1439 5
imp 6296 89
all 6297
imp 6298 89
imp 5530 725
imp 589 6300
all 6301
all 6302
imp 6303 89
all 6304
imp 6305 89
imp 6299 6306
imp 368 6307
imp 326 6308
all 6309
= 1179 599
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
imp 596 6315
imp 6316 89
imp 6317 725
imp 589 6318
all 6319
all 6320
imp 6321 89
all 6322
imp 6323 89
imp 4639 6324
imp 368 6325
imp 326 6326
all 6327
all 6328
spec 738 127 1621
spec 6329 112 6330
spec 6310 17 6331
spec 6295 1 6332
mp 326 6333 1621
mp 6225 6334 1621
= 1519 6226
imp 6336 89
all 6337
imp 6338 89
= 1030 1312
imp 6340 89
all 6341
imp 6342 89
imp 6244 6285
imp 6343 6344
= 1439 17
imp 6346 89
all 6347
imp 6348 89
imp 108 6299
imp 6349 6350
all 6351
+ 127 5
spec 125 127 1621
spec 6352 6353 6354
spec 6345 1 6355
= 6353 6353
spec 6337 5 1621
refl 6353
law 6359
mp 6357 6358 6360
intro 6361
mp 6339 6356 6362
mp 6231 6363 1621
mp 6278 6335 6364
= 1046 1121
imp 6366 89
all 6367
imp 6368 89
+ 1126 446
= 17 6370
imp 6371 89
all 6372
imp 6373 89
imp 6374 89
imp 6369 6375
imp 6376 89
imp 5530 277
imp 1116 6378
all 6379
all 6380
imp 6381 89
imp 6377 6382
imp 6383 89
imp 6384 89
all 6385
imp 6386 89
imp 6387 89
all 6388
imp 6389 89
= 637 5064
imp 6391 89
all 6392
imp 6393 89
* 1 5064
+ 6395 127
= 5 6396
imp 6397 89
all 6398
imp 6399 89
imp 6400 89
imp 6394 6401
imp 6402 89
= 127 5166
imp 6404 89
all 6405
imp 6406 89
imp 6407 89
imp 5164 6408
imp 6409 89
= 112 5166
imp 6411 89
all 6412
imp 6413 89
imp 6414 89
imp 5164 6415
imp 6416 89
imp 6410 6417
imp 948 6418
all 6419
all 6420
imp 6421 89
imp 6403 6422
imp 6423 89
imp 6424 89
all 6425
imp 2124 494
imp 326 6427
all 6428
= 8 590
imp 6430 89
all 6431
imp 6432 89
imp 6433 575
imp 326 6434
all 6435
* 848 127
s 6437
= 169 6438
imp 6439 89
all 6440
imp 6441 89
* 1 6438
+ 6443 17
= 5 6444
imp 6445 89
all 6446
imp 6447 89
imp 6448 89
imp 6442 6449
imp 6450 89
= 446 599
imp 6452 89
all 6453
imp 6454 89
imp 6455 89
imp 596 6456
imp 6457 89
imp 6458 613
imp 1116 6459
all 6460
all 6461
imp 6462 89
imp 6451 6463
imp 6464 89
imp 6465 89
all 6466
imp 6467 89
imp 361 6468
imp 6436 6469
imp 571 6470
imp 361 450
imp 326 6472
all 6473
= 5 4770
imp 6475 89
all 6476
imp 6477 89
imp 6478 89
imp 4769 6479
imp 6480 89
= 590 767
imp 6482 89
all 6483
imp 6484 89
imp 6485 89
imp 764 6486
imp 6487 89
= 112 767
imp 6489 89
all 6490
imp 6491 89
imp 6492 89
imp 764 6493
imp 6494 89
imp 6488 6495
imp 589 6496
all 6497
all 6498
imp 6499 89
imp 6481 6500
imp 6501 89
imp 6502 89
all 6503
imp 6504 89
imp 445 6505
imp 6474 6506
imp 441 6507
all 6508
spec 629 1 1621
spec 628 5 6510
spec 6509 112 6511
spec 6471 17 6512
mp 322 6513 1621
mp 6429 6514 1621
= 6240 17
imp 6516 89
all 6517
imp 6518 89
= 113 1312
imp 6520 89
all 6521
imp 6522 89
= 128 2418
imp 6524 89
all 6525
imp 6526 89
+ 2418 1
= 6528 5
imp 6529 89
all 6530
imp 6531 89
imp 6532 710
imp 6527 6533
= 1519 17
imp 6535 89
all 6536
imp 6537 89
imp 108 6278
imp 6538 6539
all 6540
spec 125 17 1621
spec 6541 6226 6542
spec 6534 5 6543
+ 17 446
= 6545 6226
spec 6521 446 1621
+ 1 112
= 113 6548
spec 15 17 1621
spec 6549 446 6550
mp 6546 6547 6551
intro 6552
mp 6523 6544 6553
mp 6519 6554 1621
mp 117 6515 6555
= 1513 2219
imp 6557 89
all 6558
imp 6559 89
+ 2224 590
= 17 6561
imp 6562 89
all 6563
imp 6564 89
imp 6565 89
imp 6560 6566
imp 6567 89
imp 5553 277
imp 2214 6569
all 6570
all 6571
imp 6572 89
imp 6568 6573
imp 6574 89
imp 6575 89
all 6576
imp 6577 89
imp 6578 89
all 6579
imp 6580 89
spec 6579 1 1621
imp 807 6417
imp 948 6583
all 6584
all 6585
imp 6586 89
imp 6403 6587
imp 6588 89
spec 6385 17 1621
mp 6403 1621 1621
= 446 5454
imp 6592 89
all 6593
imp 6594 89
imp 6595 89
imp 5452 6596
imp 6597 89
= 127 5454
imp 6599 89
all 6600
imp 6601 89
imp 6602 89
imp 5452 6603
imp 6604 89
imp 6598 6605
imp 4635 6606
= 446 767
imp 6608 89
all 6609
imp 6610 89
imp 6611 89
imp 764 6612
imp 6613 89
imp 6488 6614
imp 2214 6615
all 6616
spec 6617 5 1621
spec 6607 1 6618
mp 948 6619 1621
* 380 798
s 6621
= 7 6622
imp 6623 89
all 6624
imp 6625 89
* 1 6622
+ 6627 5
= 1036 6628
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
imp 6626 6633
imp 6634 89
imp 6635 6598
imp 4635 6636
imp 5553 6488
imp 2214 6638
all 6639
spec 6640 5 1621
spec 6637 1 6641
mp 948 6642 1621
mp 807 6643 1621
mp 6410 6620 6644
intro 6645
intro 6646
gen 6647
gen 6648
mp 6586 6591 6649
intro 6650
mp 6589 6590 6651
intro 6652
mp 6387 6582 6653
intro 6654
intro 6655
mp 6421 1621 1621
intro 6657
intro 6658
mp 6423 1621 6659
intro 6660
dne 6661
mp 6421 6656 6662
intro 6663
intro 6591
intro 6665
mp 6423 1621 6666
intro 6667
dne 6668
mp 6403 6664 6669
intro 6670
mp 6424 6671 1621
mp 6581 1621 6672
intro 6673
gen 6674
mp 6426 6556 6675
intro 6676
dne 6677
mp 6390 1621 6678
intro 6679
gen 6680
mp 6274 6365 6681
intro 6682
dne 6683
intro 6684
mp 6231 1621 1621
intro 6686
intro 6687
mp 6233 1621 6688
intro 6689
dne 6690
mp 6231 6685 6691
intro 6692
mp 6225 1621 1621
intro 6694
intro 6695
mp 6233 1621 6696
intro 6697
dne 6698
mp 6225 6693 6699
intro 6700
mp 6234 1621 1621
intro 6702
intro 6703
mp 6236 1621 6704
intro 6705
dne 6706
mp 6234 6701 6707
intro 6708
mp 326 1621 1621
intro 6710
intro 6711
mp 6236 1621 6712
intro 6713
dne 6714
mp 326 6709 6715
intro 6716
mp 6237 6717 1621
mp 6268 1621 6718
intro 6719
gen 6720
mp 6239 6255 6721
intro 6722
dne 6723
gen 6724
gen 6725
gen 6726
gen 6727
mp 791 6222 6728
intro 6729
= 169 127
imp 6731 89
all 6732
imp 6733 89
imp 774 6417
imp 6734 6735
all 6736
all 6737
imp 6738 89
all 6739
imp 6740 89
imp 361 6741
all 6742
= 25 17
imp 6744 89
all 6745
imp 6746 89
spec 6742 5 1621
spec 92 5 1621
mp 6747 6748 6749
intro 6750
= 169 636
imp 6752 89
all 6753
imp 6754 89
imp 6755 6735
all 6756
all 6757
imp 6758 89
all 6759
imp 6760 89
imp 501 6761
imp 6742 6762
all 6763
= 2 17
imp 6765 89
all 6766
imp 6767 89
imp 262 726
all 6769
all 6770
imp 6771 89
all 6772
imp 6773 89
imp 6768 6774
ind 6742
= 0 270
imp 6777 89
all 6778
imp 6779 89
imp 6780 89
imp 268 6781
imp 6782 89
imp 5173 6783
imp 262 6784
all 6785
all 6786
spec 6772 0 1621
= 169 17
imp 6789 89
all 6790
imp 6791 89
spec 181 5 1621
= 740 0
imp 6794 89
all 6795
imp 6796 89
imp 97 4643
imp 6797 6798
spec 4656 0 4657
spec 6799 5 6800
mp 262 6801 1621
spec 97 5 1621
mp 6768 6802 6803
mp 6792 6793 6804
intro 6805
dne 6806
intro 6807
intro 6808
gen 6809
gen 6810
mp 6787 6788 6811
intro 6812
intro 6813
mp 6775 6776 6814
mp 361 1621 1621
= 169 638
imp 6817 89
all 6818
imp 6819 89
imp 807 613
imp 6820 6821
all 6822
all 6823
imp 6824 89
all 6825
imp 6826 89
imp 5461 89
all 6828
imp 774 89
all 6830
imp 6831 89
= 798 270
imp 6833 89
all 6834
imp 6835 89
imp 6836 89
imp 268 6837
imp 6838 89
imp 6839 89
all 6840
imp 6841 89
all 6842
spec 417 446 1621
spec 6843 127 6844
spec 6832 5 6845
imp 5530 6495
imp 852 6847
all 6848
all 6849
imp 6850 89
all 6851
imp 6852 89
* 636 446
s 6854
= 169 6855
imp 6856 89
all 6857
imp 6858 89
* 1 6855
+ 6860 17
= 5 6861
imp 6862 89
all 6863
imp 6864 89
imp 6865 89
imp 6859 6866
imp 6867 89
imp 6614 6495
imp 758 6869
all 6870
all 6871
imp 6872 89
imp 6868 6873
imp 6874 89
imp 6875 89
all 6876
= 313 446
imp 6878 89
all 6879
imp 6880 89
= 59 590
imp 6882 89
all 6883
imp 6884 89
imp 2124 6885
imp 326 6886
all 6887
* 638 590
s 6889
= 169 6890
imp 6891 89
all 6892
imp 6893 89
* 1 6890
+ 6895 17
= 5 6896
imp 6897 89
all 6898
imp 6899 89
imp 6900 89
imp 6894 6901
imp 6902 89
= 590 800
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
imp 797 6908
imp 6909 89
= 112 800
imp 6911 89
all 6912
imp 6913 89
imp 6914 89
imp 797 6915
imp 6916 89
imp 6910 6917
imp 948 6918
all 6919
all 6920
imp 6921 89
imp 6903 6922
imp 6923 89
imp 6924 89
all 6925
imp 6926 89
imp 2124 6927
imp 6888 6928
imp 6881 6929
= 313 590
imp 6931 89
all 6932
imp 6933 89
= 59 597
imp 6935 89
all 6936
imp 6937 89
imp 361 6938
imp 326 6939
all 6940
= 5 6049
imp 6942 89
all 6943
imp 6944 89
imp 6945 89
imp 6048 6946
imp 6947 89
= 597 5523
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
imp 5521 6953
imp 6954 89
= 112 5523
imp 6956 89
all 6957
imp 6958 89
imp 6959 89
imp 5521 6960
imp 6961 89
imp 6955 6962
imp 589 6963
all 6964
all 6965
imp 6966 89
imp 6948 6967
imp 6968 89
imp 6969 89
all 6970
imp 6971 89
imp 6433 6972
imp 6941 6973
imp 6934 6974
all 6975
= 765 599
imp 6977 89
all 6978
imp 6979 89
imp 6980 89
imp 596 6981
imp 6982 89
imp 6983 613
imp 589 6984
all 6985
all 6986
imp 6987 89
imp 585 6988
imp 6989 89
imp 6990 89
all 6991
imp 6992 89
imp 361 6993
imp 578 6994
imp 571 6995
all 6996
all 6997
spec 629 5 1621
spec 6998 112 6999
spec 6976 17 7000
spec 6930 1 7001
mp 441 7002 1621
= 8 597
imp 7004 89
all 7005
imp 7006 89
imp 7007 6885
imp 326 7008
spec 7009 1 1621
mp 326 7010 1621
= 128 590
imp 7012 89
all 7013
imp 7014 89
= 25 446
imp 7016 89
all 7017
imp 7018 89
imp 6278 108
imp 7019 7020
spec 125 1 1621
spec 124 112 7022
spec 7021 446 7023
mp 445 7024 1621
mp 7015 7025 1621
mp 6433 7011 7026
intro 7027
intro 7028
gen 7029
mp 453 7003 7030
= 1439 127
imp 7032 89
all 7033
imp 7034 89
imp 4639 108
imp 5670 7036
spec 124 590 7022
spec 7037 112 7038
* 636 597
s 7040
= 7 7041
imp 7042 89
all 7043
imp 7044 89
* 1 7041
+ 7046 5
= 765 7047
imp 7048 89
all 7049
imp 7050 89
imp 7051 89
imp 7045 7052
imp 7053 89
= 8 765
imp 7055 89
all 7056
imp 7057 89
imp 7054 7058
= 8 798
imp 7060 89
all 7061
imp 7062 89
imp 807 7063
all 7064
= 8 1036
imp 7066 89
all 7067
imp 7068 89
imp 6037 7069
all 7070
all 7071
spec 634 590 1621
spec 7072 446 7073
spec 7065 17 7074
spec 7059 1 7075
mp 5461 7076 1621
mp 7007 7039 7077
mp 7035 7078 1621
mp 445 7031 7079
imp 5553 6917
imp 4039 7081
all 7082
all 7083
imp 7084 89
all 7085
imp 7086 89
spec 7085 1 1621
= 5 446
imp 7089 89
= 740 597
imp 7091 89
all 7092
imp 7093 89
= 590 6150
imp 7095 89
all 7096
imp 7097 89
imp 7098 89
imp 6149 7099
imp 7100 89
= 127 6150
imp 7102 89
all 7103
imp 7104 89
imp 7105 89
imp 6149 7106
imp 7107 89
imp 7101 7108
imp 7094 7109
= 446 5523
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
imp 5521 7115
imp 7116 89
imp 6955 7117
imp 1116 7118
all 7119
spec 7120 5 1621
spec 7110 1 7121
mp 758 7122 1621
* 380 1036
s 7124
= 7 7125
imp 7126 89
all 7127
imp 7128 89
* 1 7125
+ 7130 5
= 1179 7131
imp 7132 89
all 7133
imp 7134 89
imp 7135 89
imp 7129 7136
imp 7137 89
imp 7138 7101
imp 7094 7139
imp 5577 6955
imp 1116 7141
all 7142
spec 7143 5 1621
spec 7140 1 7144
mp 758 7145 1621
mp 5530 7146 1621
mp 6614 7123 7147
intro 7148
spec 5673 446 5674
spec 5680 446 5681
mp 852 7151 1621
mp 3499 7150 7152
mp 7090 7153 1621
mp 758 7149 7154
mp 6495 1621 7155
intro 7156
* 6 765
s 7158
= 169 7159
imp 7160 89
all 7161
imp 7162 89
* 1 7159
+ 7164 17
= 127 7165
imp 7166 89
all 7167
imp 7168 89
imp 7169 89
imp 7163 7170
imp 7171 89
subst 1631 5 446 1621 2015
* 848 798
s 7174
= 7 7175
imp 7176 89
all 7177
imp 7178 89
* 1 7175
+ 7180 5
= 1036 7181
imp 7182 89
all 7183
imp 7184 89
imp 7185 89
imp 7179 7186
imp 7187 89
* 1022 765
s 7189
= 7 7190
imp 7191 89
all 7192
imp 7193 89
* 1 7190
+ 7195 5
= 127 7196
imp 7197 89
all 7198
imp 7199 89
imp 7200 89
imp 7194 7201
imp 7202 89
= 637 7175
imp 7204 89
all 7205
imp 7206 89
+ 7180 127
= 1036 7208
imp 7209 89
all 7210
imp 7211 89
imp 7212 89
imp 7207 7213
imp 7214 89
* 1022 1036
s 7216
= 1046 7217
imp 7218 89
all 7219
imp 7220 89
* 1 7217
+ 7222 446
= 1179 7223
imp 7224 89
all 7225
imp 7226 89
imp 7227 89
imp 7221 7228
imp 7229 89
= 7 7217
imp 7231 89
all 7232
imp 7233 89
+ 7222 5
= 1179 7235
imp 7236 89
all 7237
imp 7238 89
imp 7239 89
imp 7234 7240
imp 7241 89
imp 7242 2283
imp 7230 7243
* 1222 1179
s 7245
= 169 7246
imp 7247 89
all 7248
imp 7249 89
* 1 7246
+ 7251 17
= 1084 7252
imp 7253 89
all 7254
imp 7255 89
imp 7256 89
imp 7250 7257
imp 7258 89
= 7 7246
imp 7260 89
all 7261
imp 7262 89
+ 7251 5
= 1084 7264
imp 7265 89
all 7266
imp 7267 89
imp 7268 89
imp 7263 7269
imp 7270 89
imp 7271 104
imp 7259 7272
all 7273
* 380 1084
s 7275
= 169 7276
imp 7277 89
all 7278
imp 7279 89
* 1 7276
+ 7281 17
= 1047 7282
imp 7283 89
all 7284
imp 7285 89
imp 7286 89
imp 7280 7287
imp 7288 89
= 7 7276
imp 7290 89
all 7291
imp 7292 89
+ 7281 5
= 1047 7294
imp 7295 89
all 7296
imp 7297 89
imp 7298 89
imp 7293 7299
imp 7300 89
imp 7301 104
imp 7289 7302
all 7303
all 7304
= 1076 540
imp 7306 89
all 7307
imp 7308 89
imp 7309 89
imp 538 7310
imp 7311 89
= 1076 692
imp 7313 89
all 7314
imp 7315 89
imp 7316 89
imp 691 7317
imp 7318 89
imp 7319 104
imp 7312 7320
all 7321
all 7322
all 7323
spec 705 798 1621
spec 7324 765 7325
spec 7305 446 7326
spec 7274 112 7327
spec 7244 1 7328
mp 7215 7329 1621
mp 7188 7330 1621
subst 7203 112 1 7331 1621
intro 7332
* 6 1036
s 7334
= 169 7335
imp 7336 89
all 7337
imp 7338 89
* 1 7335
+ 7340 17
= 1179 7341
imp 7342 89
all 7343
imp 7344 89
imp 7345 89
imp 7339 7346
imp 7347 89
subst 3699 446 5 7173 3760
subst 7348 5 446 7349 1621
mp 7188 7333 7350
subst 7172 446 5 7173 7351
mp 6495 1621 7352
intro 7353
mp 7090 7157 7354
intro 7355
dne 7356
intro 7357
intro 7358
gen 7359
gen 7360
mp 6850 7088 7361
intro 7362
intro 7363
mp 6872 1621 1621
intro 7365
intro 7366
mp 6874 1621 7367
intro 7368
dne 7369
mp 6872 7364 7370
intro 7371
mp 6868 1621 1621
intro 7373
intro 7374
mp 6874 1621 7375
intro 7376
dne 7377
mp 6868 7372 7378
intro 7379
mp 6875 7380 1621
mp 7087 1621 7381
intro 7382
gen 7383
mp 6877 7080 7384
intro 7385
dne 7386
mp 6853 1621 7387
intro 7388
gen 7389
mp 6829 6846 7390
intro 7391
dne 7392
mp 6827 1621 7393
intro 7394
gen 7395
mp 6740 6816 7396
intro 7397
dne 7398
intro 7399
= 25 168
imp 7401 89
all 7402
imp 7403 89
imp 186 108
imp 7404 7405
spec 124 193 7022
spec 7406 17 7407
spec 102 1 1621
mp 102 7408 7409
mp 501 7410 1621
mp 361 7400 7411
intro 7412
intro 7413
gen 7414
mp 6764 6815 7415
mp 6743 6751 7416
intro 7417
intro 7418
intro 7419
gen 7420
gen 7421
gen 7422
gen 7423
mp 739 6730 7424
intro 7425
+ 548 5
= 7427 446
imp 7428 89
all 7429
imp 7430 89
imp 7431 89
imp 691 7432
imp 7433 89
+ 548 17
= 7435 446
imp 7436 89
all 7437
imp 7438 89
imp 7439 89
imp 538 7440
imp 7441 89
= 740 6855
imp 7443 89
all 7444
imp 7445 89
* 6855 1
+ 7447 112
= 7448 590
imp 7449 89
all 7450
imp 7451 89
imp 7452 89
imp 7446 7453
imp 7454 89
= 7 6855
imp 7456 89
all 7457
imp 7458 89
+ 7447 5
= 7460 590
imp 7461 89
all 7462
imp 7463 89
imp 7464 89
imp 7459 7465
imp 7466 89
imp 7467 1499
imp 7455 7468
* 6890 1
+ 7470 17
= 7471 597
imp 7472 89
all 7473
imp 7474 89
imp 7475 89
imp 6894 7476
imp 7477 89
= 7 6890
imp 7479 89
all 7480
imp 7481 89
+ 7470 5
= 7483 597
imp 7484 89
all 7485
imp 7486 89
imp 7487 89
imp 7482 7488
imp 7489 89
imp 7490 104
imp 7478 7491
all 7492
= 662 765
imp 7494 89
all 7495
imp 7496 89
imp 7497 89
imp 661 7498
imp 7499 89
= 386 765
imp 7501 89
all 7502
imp 7503 89
imp 7504 89
imp 384 7505
imp 7506 89
imp 7507 104
imp 7500 7508
all 7509
all 7510
spec 681 127 1621
spec 7511 263 7512
spec 7493 5 7513
spec 7469 1 7514
+ 6860 5
= 590 7516
imp 7517 89
all 7518
imp 7519 89
imp 7520 89
imp 7459 7521
imp 7522 89
imp 7523 7467
* 592 1
+ 7525 5
= 7526 597
imp 7527 89
all 7528
imp 7529 89
imp 7530 89
imp 596 7531
imp 7532 89
imp 606 7533
all 7534
= 765 270
imp 7536 89
all 7537
imp 7538 89
imp 7539 89
imp 268 7540
imp 7541 89
= 400 765
imp 7543 89
all 7544
imp 7545 89
imp 7546 89
imp 268 7547
imp 7548 89
imp 7542 7549
all 7550
all 7551
spec 686 127 1621
spec 7552 112 7553
spec 7535 17 7554
spec 7524 5 7555
mp 547 7556 1621
mp 7442 7515 7557
spec 7524 1 7555
mp 699 7559 1621
mp 7434 7558 7560
intro 7561
intro 7562
gen 7563
gen 7564
gen 7565
gen 7566
gen 7567
mp 706 7426 7568
intro 7569
mp 268 1621 1621
intro 7571
intro 7572
mp 276 1621 7573
intro 7574
dne 7575
mp 268 1621 7576
mp 274 1621 1621
intro 7578
intro 7579
mp 276 1621 7580
intro 7581
dne 7582
spec 7437 1 1621
* 506 5
+ 7585 17
= 7586 1
subst 3764 127 270 1621 3927
= 7586 42
= 548 539
spec 66 264 1621
spec 7590 1 7591
refl 400
law 7593
subst 7589 399 269 7592 7594
subst 7587 270 127 7588 7595
mp 401 7584 7596
intro 7597
mp 7439 1621 7598
intro 7599
gen 7600
mp 273 7583 7601
intro 7602
dne 7603
mp 404 7577 7604
intro 7605
intro 7606
gen 7607
gen 7608
gen 7609
gen 7610
mp 687 7570 7611
intro 7612
imp 648 89
all 7614
+ 643 17
= 644 7616
= 3902 6548
imp 7618 2157
spec 3911 17 3912
spec 7619 643 7620
+ 4270 127
= 7622 1
+ 4258 112
+ 4270 112
= 7624 7625
imp 361 1499
imp 121 7627
spec 214 5 1621
spec 7628 1 7629
= 740 638
imp 7631 89
all 7632
imp 7633 89
= 637 848
imp 7635 89
all 7636
imp 7637 89
+ 952 112
= 7639 590
+ 4258 127
= 7641 590
imp 7642 204
imp 7640 7643
imp 7638 7644
= 1046 1022
imp 7646 89
all 7647
imp 7648 89
+ 1120 127
= 7650 597
* 848 1
+ 7652 446
= 7653 597
imp 7654 204
imp 7651 7655
imp 7649 7656
all 7657
= 1513 1222
imp 7659 89
all 7660
imp 7661 89
+ 2218 446
= 7663 765
* 1022 1
+ 7665 17
= 7666 765
imp 7667 204
imp 7664 7668
imp 7662 7669
all 7670
all 7671
= 637 1187
imp 7673 89
all 7674
imp 7675 89
+ 1223 112
= 7677 798
* 1222 1
+ 7679 17
= 7680 798
imp 7681 204
imp 7678 7682
imp 7676 7683
all 7684
all 7685
all 7686
= 644 1036
= 647 1036
imp 7689 204
imp 7688 7690
imp 642 7691
all 7692
all 7693
all 7694
all 7695
spec 656 446 1621
spec 7696 127 7697
spec 7687 17 7698
spec 7672 112 7699
spec 7658 1 7700
spec 7645 5 7701
mp 7634 7702 1621
mp 648 7703 1621
mp 645 7704 1621
mp 108 7630 7705
= 1046 848
imp 7707 89
all 7708
imp 7709 89
= 7622 590
= 7624 590
imp 7712 361
imp 7711 7713
imp 7710 7714
= 1513 1022
imp 7716 89
all 7717
imp 7718 89
+ 1120 446
= 7720 597
+ 7652 127
= 7722 597
imp 7723 204
imp 7721 7724
imp 7719 7725
all 7726
= 1023 1222
imp 7728 89
all 7729
imp 7730 89
+ 2218 590
= 7732 765
imp 7733 7668
imp 7731 7734
all 7735
all 7736
spec 7687 112 7698
spec 7737 17 7738
spec 7727 5 7739
spec 7715 1 7740
mp 642 7741 1621
mp 645 7742 1621
mp 648 7743 1621
mp 204 7706 7744
subst 1631 5 1 7745 2015
subst 3405 1 5 7746 3531
refl 7616
law 7748
subst 7626 5 1 7747 7749
= 1 7639
refl 647
law 7752
subst 7751 647 446 1621 7753
subst 3748 647 7616 7750 7754
subst 7623 446 7616 7755 1621
mp 7617 7621 7756
mp 2156 1621 7757
intro 7758
gen 7759
mp 7615 1621 7760
intro 7761
dne 7762
mp 37 1621 7763
intro 7764
gen 7765
mp 665 1621 7766
intro 7767
dne 7768
intro 7769
mp 673 1621 1621
intro 7771
intro 7772
mp 675 1621 7773
intro 7774
dne 7775
mp 673 7770 7776
intro 7777
mp 384 1621 1621
intro 7779
intro 7780
mp 675 1621 7781
intro 7782
dne 7783
mp 384 7778 7784
intro 7785
mp 676 7786 1621
intro 7787
mp 666 1621 1621
intro 7789
intro 7790
mp 668 1621 7791
intro 7792
dne 7793
mp 666 7788 7794
intro 7795
mp 661 1621 1621
intro 7797
intro 7798
mp 668 1621 7799
intro 7800
dne 7801
mp 661 7796 7802
intro 7803
mp 669 7804 1621
intro 7805
intro 7806
gen 7807
gen 7808
gen 7809
gen 7810
mp 682 7613 7811
intro 7812
s 7622
+ 7814 1
= 7815 7622
imp 7816 89
all 7817
imp 7818 89
spec 181 644 1621
+ 7639 1
= 7821 7622
imp 7822 89
all 7823
imp 7824 89
= 7815 7639
imp 7826 89
all 7827
imp 7828 89
+ 4815 446
s 7830
+ 7831 1
* 848 17
+ 7833 127
= 7832 7834
imp 7835 89
all 7836
imp 7837 89
+ 7834 1
= 7839 5
imp 7840 89
all 7841
imp 7842 89
= 7832 5
imp 7844 89
all 7845
imp 7846 89
imp 7843 7847
imp 7838 7848
* 1022 127
+ 7850 590
s 7851
+ 7852 1
= 7853 17
imp 7854 89
all 7855
imp 7856 89
= 7853 5
imp 7858 89
all 7859
imp 7860 89
imp 108 7861
imp 7857 7862
all 7863
s 644
spec 125 7865 1621
spec 7864 647 7866
spec 7849 644 7867
+ 4270 638
+ 7869 1
= 7870 7639
imp 7871 89
all 7872
imp 7873 89
= 7815 7869
imp 7875 89
all 7876
imp 7877 89
+ 4815 848
= 7832 7879
imp 7880 89
all 7881
imp 7882 89
+ 7879 1
= 7884 5
imp 7885 89
all 7886
imp 7887 89
imp 7888 7847
imp 7883 7889
+ 643 636
spec 7864 7891 7866
spec 7890 647 7892
+ 4270 636
+ 7894 1
= 7895 7869
imp 7896 89
all 7897
imp 7898 89
= 7815 7894
imp 7900 89
all 7901
imp 7902 89
+ 4815 638
= 7832 7904
imp 7905 89
all 7906
imp 7907 89
+ 7904 1
= 7909 5
imp 7910 89
all 7911
imp 7912 89
imp 7913 7847
imp 7908 7914
+ 643 380
spec 7864 7916 7866
spec 7915 7891 7917
= 7865 7916
= 7814 1
imp 7920 7847
spec 110 7865 1621
spec 7921 7916 7922
= 1 7894
addS 643 112
law 7925
refl 7916
law 7927
subst 7924 7916 7865 7926 7928
mp 7919 7923 7929
mp 7903 7918 7930
+ 4270 1
= 7932 4270
imp 7933 89
all 7934
imp 7935 89
+ 4815 1
= 7937 4815
imp 7938 89
all 7939
imp 7940 89
+ 4815 5
= 7909 7942
imp 7943 89
all 7944
imp 7945 89
imp 2119 7946
imp 7941 7947
+ 7850 1
= 7949 7850
imp 7950 89
all 7951
imp 7952 89
+ 7850 17
+ 7954 1
+ 7850 5
= 7955 7956
imp 7957 89
all 7958
imp 7959 89
imp 108 7960
imp 7953 7961
all 7962
+ 5852 1
= 7964 112
imp 7965 89
all 7966
imp 7967 89
+ 5852 17
+ 7969 1
= 7970 135
imp 7971 89
all 7972
imp 7973 89
imp 108 7974
imp 7968 7975
all 7976
all 7977
spec 144 643 1621
spec 7978 643 7979
spec 7963 380 7980
spec 7948 636 7981
spec 92 643 1621
mp 7936 7982 7983
mp 642 7984 1621
mp 7899 7931 7985
mp 7878 7893 7986
+ 952 1
= 7988 7639
imp 7989 89
all 7990
imp 7991 89
= 7870 952
imp 7993 89
all 7994
imp 7995 89
= 7884 7833
imp 7997 89
all 7998
imp 7999 89
+ 7833 1
= 8001 5
imp 8002 89
all 8003
imp 8004 89
imp 8005 7888
imp 8000 8006
+ 7850 1022
+ 8008 1
= 8009 17
imp 8010 89
all 8011
imp 8012 89
= 8009 5
imp 8014 89
all 8015
imp 8016 89
imp 108 8017
imp 8013 8018
all 8019
spec 125 7891 1621
spec 8020 646 8021
spec 8007 647 8022
* 638 168
+ 8024 1
= 8025 952
imp 8026 89
all 8027
imp 8028 89
= 7870 8024
imp 8030 89
all 8031
imp 8032 89
* 848 380
= 7884 8034
imp 8035 89
all 8036
imp 8037 89
+ 8034 1
= 8039 5
imp 8040 89
all 8041
imp 8042 89
imp 8043 7888
imp 8038 8044
* 636 6
spec 8020 8046 8021
spec 8045 646 8047
= 7891 8046
= 7869 1
imp 8050 7888
spec 110 7891 1621
spec 8051 8046 8052
= 1 8024
mulS 636 5
law 8055
refl 8046
law 8057
subst 8054 8046 7891 8056 8058
mp 8049 8053 8059
mp 8033 8048 8060
= 8039 1120
imp 8062 89
all 8063
imp 8064 89
imp 4643 8065
imp 4814 8066
= 1023 1022
imp 8068 89
all 8069
imp 8070 89
* 1022 17
+ 8072 1
= 8073 2218
imp 8074 89
all 8075
imp 8076 89
imp 108 8077
imp 8071 8078
all 8079
= 1688 112
imp 8081 89
all 8082
imp 8083 89
* 1222 17
+ 8085 1
= 8086 148
imp 8087 89
all 8088
imp 8089 89
imp 108 8090
imp 8084 8091
all 8092
all 8093
spec 157 636 1621
spec 8094 636 8095
spec 8080 6 8096
spec 8067 1 8097
mp 4810 8098 4849
mp 186 8099 1621
mp 8029 8061 8100
mp 7996 8023 8101
= 647 647
spec 7990 17 1621
mp 8103 8104 7753
intro 8105
mp 7992 8102 8106
mp 7874 7987 8107
mp 7829 7868 8108
= 647 644
= 7639 1
imp 8111 7843
spec 110 647 1621
spec 8112 644 8113
= 1 7622
refl 644
law 8116
subst 8115 644 446 1621 8117
subst 8111 446 644 8118 1621
mp 8110 8114 8119
mp 7825 8109 8120
mp 7819 7820 8121
intro 8122
imp 204 89
spec 236 1 1621
spec 235 5 8125
mp 8124 8126 1621
mp 186 8123 8127
intro 8128
dne 8129
intro 8130
intro 8131
intro 8132
gen 8133
gen 8134
gen 8135
gen 8136
gen 8137
gen 8138
mp 657 7813 8139
intro 8140
+ 5 269
= 8142 127
spec 7017 269 1621
* 5 506
+ 17 8145
= 8146 1
= 25 42
spec 15 5 1621
spec 8148 269 8149
subst 8147 270 127 7588 8150
mp 8143 8144 8151
intro 8152
mp 7019 1621 8153
intro 8154
gen 8155
mp 273 7583 8156
intro 8157
dne 8158
intro 8159
gen 8160
gen 8161
gen 8162
gen 8163
mp 635 8141 8164
intro 8165
= 7 127
imp 8167 89
all 8168
imp 8169 89
* 6 446
s 8171
* 8172 1
* 6855 17
s 8174
= 8173 8175
imp 8176 89
all 8177
imp 8178 89
imp 8170 8179
all 8180
imp 8181 89
all 8182
imp 204 450
imp 326 8184
all 8185
* 6 590
s 8187
* 8188 1
* 5448 17
s 8190
= 8189 8191
imp 8192 89
all 8193
imp 8194 89
imp 501 8195
all 8196
imp 8197 89
all 8198
imp 8199 89
imp 8186 8200
imp 441 8201
spec 520 17 1621
spec 8202 5 8203
mp 571 8204 1621
mp 578 8205 1621
+ 6860 112
= 5 8207
imp 8208 89
all 8209
imp 8210 89
imp 8211 89
imp 7446 8212
imp 8213 89
imp 774 6495
imp 758 8215
all 8216
all 8217
imp 8218 89
imp 8214 8219
imp 8220 89
imp 8221 89
all 8222
imp 8223 89
s 7585
* 505 446
+ 8226 17
* 8225 8227
+ 446 8228
= 8229 540
imp 8230 89
all 8231
imp 8232 89
imp 8233 89
imp 538 8234
imp 8235 89
* 6890 112
s 8237
* 6889 597
+ 8239 127
* 8238 8240
+ 597 8241
= 8242 599
imp 8243 89
all 8244
imp 8245 89
imp 8246 89
imp 596 8247
imp 8248 89
imp 606 8249
imp 589 8250
all 8251
all 8252
imp 8253 89
imp 8236 8254
imp 8255 89
s 399
* 263 127
+ 8258 5
* 8257 8259
+ 127 8260
spec 8222 8261 1621
= 25 505
imp 8263 89
all 8264
imp 8265 89
imp 121 5679
spec 175 5 1621
spec 8267 263 8268
= 128 505
imp 8270 89
all 8271
imp 8272 89
= 25 127
imp 8274 89
all 8275
imp 8276 89
= 113 446
imp 8278 89
all 8279
imp 8280 89
imp 6278 121
imp 8281 8282
= 128 17
imp 8284 89
all 8285
imp 8286 89
imp 108 710
imp 8287 8288
all 8289
spec 125 5 1621
spec 8290 112 8291
spec 8283 263 8292
mp 8277 8293 1621
+ 5347 1
= 8295 505
imp 8296 89
all 8297
imp 8298 89
= 128 5347
imp 8300 89
all 8301
imp 8302 89
* 51 446
= 1519 8304
imp 8305 89
all 8306
imp 8307 89
+ 8304 1
= 8309 5
imp 8310 89
all 8311
imp 8312 89
imp 8313 6278
imp 8308 8314
= 1030 17
imp 8316 89
all 8317
imp 8318 89
imp 108 6285
imp 8319 8320
all 8321
spec 125 112 1621
spec 8322 4943 8323
spec 8315 263 8324
= 112 4943
imp 2283 6278
spec 110 112 1621
spec 8327 4943 8328
= 1 5347
spec 56 112 1621
refl 4943
law 8332
subst 8330 4943 112 8331 8333
mp 8326 8329 8334
mp 8303 8325 8335
= 128 127
imp 8337 89
all 8338
imp 8339 89
= 8309 643
imp 8341 89
all 8342
imp 8343 89
imp 6278 8344
imp 4391 8345
= 313 638
imp 8347 89
all 8348
imp 8349 89
+ 4531 1
= 8351 952
imp 8352 89
all 8353
imp 8354 89
imp 108 8355
imp 8350 8356
all 8357
= 8351 148
imp 8359 89
all 8360
imp 8361 89
imp 108 8362
imp 571 8363
all 8364
all 8365
spec 157 51 1621
spec 8366 168 8367
spec 8358 112 8368
spec 8346 112 8369
mp 4387 8370 4400
spec 92 112 1621
mp 8340 8371 8372
mp 8299 8336 8373
mp 8273 8294 8374
mp 8266 8269 8375
mp 538 1621 8376
* 1 8259
+ 8378 127
* 8379 264
+ 8380 5
= 8261 8381
spec 8231 8379 1621
s 548
* 8384 8227
+ 446 8385
* 1 8227
+ 8387 446
* 8388 506
+ 8389 17
= 8386 8390
s 7447
* 6854 590
+ 8393 5
* 8392 8394
+ 590 8395
* 1 8394
+ 8397 590
* 8398 6855
+ 8399 5
= 8396 8400
all 8401
s 7470
* 6889 17
+ 8404 5
* 8403 8405
+ 17 8406
* 1 8405
+ 8408 17
* 8409 6890
+ 8410 5
= 8407 8411
all 8412
all 8413
spec 533 263 1621
spec 8414 127 8415
spec 8402 5 8416
spec 8391 1 8417
mp 8382 8383 8418
intro 8419
mp 8233 8377 8420
intro 8421
mp 8236 1621 8422
= 7525 8241
imp 8424 89
all 8425
imp 8426 89
* 6012 1
= 8428 5
imp 8429 89
all 8430
imp 8431 89
+ 765 5
= 8433 6049
imp 8434 89
all 8435
imp 8436 89
imp 8437 89
imp 6048 8438
imp 8439 89
imp 8432 8440
imp 6056 8441
+ 8393 112
* 8175 8443
= 169 6058
imp 8445 89
all 8446
imp 8447 89
+ 6063 17
= 798 8449
imp 8450 89
all 8451
imp 8452 89
imp 8453 89
imp 8448 8454
imp 8455 89
* 6058 1
= 8457 5
imp 8458 89
all 8459
imp 8460 89
+ 798 5
= 8462 8449
imp 8463 89
all 8464
imp 8465 89
imp 8466 89
imp 8448 8467
imp 8468 89
imp 8461 8469
imp 8456 8470
all 8471
= 169 6622
imp 8473 89
all 8474
imp 8475 89
+ 6627 17
= 1036 8477
imp 8478 89
all 8479
imp 8480 89
imp 8481 89
imp 8476 8482
imp 8483 89
* 6622 1
= 8485 5
imp 8486 89
all 8487
imp 8488 89
+ 1036 5
= 8490 8477
imp 8491 89
all 8492
imp 8493 89
imp 8494 89
imp 8476 8495
imp 8496 89
imp 8489 8497
imp 8484 8498
all 8499
all 8500
= 1179 540
imp 8502 89
all 8503
imp 8504 89
imp 8505 89
imp 538 8506
imp 8507 89
+ 1179 5
= 8509 540
imp 8510 89
all 8511
imp 8512 89
imp 8513 89
imp 538 8514
imp 8515 89
imp 552 8516
imp 8508 8517
all 8518
all 8519
all 8520
spec 566 590 1621
spec 8521 446 8522
spec 8501 5 8523
spec 8472 1 8524
spec 8442 8444 8525
mp 606 8526 1621
= 7525 8238
imp 8528 89
all 8529
imp 8530 89
* 848 597
s 8532
* 8533 127
s 8534
= 8428 8535
imp 8536 89
all 8537
imp 8538 89
* 8535 5
= 8428 8540
imp 8541 89
all 8542
imp 8543 89
imp 8539 8544
= 8457 17
imp 8546 89
all 8547
imp 8548 89
= 8457 69
imp 8550 89
all 8551
imp 8552 89
imp 8549 8553
all 8554
spec 346 8172 1621
spec 8555 8175 8556
spec 8545 8443 8557
= 7 590
imp 8559 89
all 8560
imp 8561 89
* 6 597
s 8563
* 8564 1
= 8565 8535
imp 8566 89
all 8567
imp 8568 89
imp 8562 8569
spec 8570 5 1621
mp 589 8571 1621
mp 8531 8558 8572
mp 8427 8527 8573
intro 8574
intro 8575
gen 8576
gen 8577
mp 8253 8423 8578
intro 8579
mp 8256 8262 8580
intro 8581
mp 8224 1621 8582
intro 8583
gen 8584
mp 8183 8206 8585
intro 8586
dne 8587
intro 8588
intro 8589
intro 8590
gen 8591
gen 8592
gen 8593
gen 8594
mp 630 8166 8595
intro 8596
mp 538 1621 1621
intro 8598
intro 8599
mp 546 1621 8600
intro 8601
dne 8602
mp 538 1621 8603
mp 544 1621 1621
intro 8605
intro 8606
mp 546 1621 8607
intro 8608
dne 8609
+ 590 17
= 8611 8207
imp 8612 89
all 8613
imp 8614 89
= 7447 17
imp 8616 89
all 8617
+ 6895 127
= 3415 8619
imp 8620 89
all 8621
imp 8622 89
* 8 6855
+ 8624 112
= 8611 8625
spec 8621 8 1621
* 18 6890
+ 8628 127
= 6548 8629
* 5 6855
+ 8631 112
subst 3585 590 8632 1621 3694
* 17 6890
+ 8634 127
+ 8635 1
= 8636 8629
* 6890 5
= 1 8638
refl 7447
law 8640
subst 8639 7447 17 1621 8641
subst 1626 17 7447 8642 1629
+ 8635 8638
= 8644 1
* 127 446
* 1 8646
* 5 8646
+ 2309 112
+ 8648 8649
+ 5 8650
+ 3696 8651
+ 8647 8652
+ 1 8653
= 1 8629
= 8629 1
+ 8648 2309
+ 5 8657
+ 3696 8658
+ 8647 8659
+ 1 8660
+ 8661 112
* 446 590
* 5 8663
* 17 8663
+ 8665 2311
+ 17 8666
+ 3330 8667
+ 8664 8668
+ 5 8669
+ 8670 127
= 8671 1
+ 8660 112
+ 1 8673
+ 8669 127
+ 5 8675
= 8676 8
= 8675 1
+ 8659 112
+ 8647 8679
+ 8668 127
+ 8664 8681
+ 8664 1
= 8682 8683
= 8681 1
+ 8658 112
+ 3696 8686
+ 8667 127
+ 3330 8688
+ 3330 1
= 8689 8690
= 8688 1
+ 8657 112
+ 5 8693
+ 8666 127
+ 17 8695
= 8696 25
+ 8666 1
+ 2311 1
+ 8665 8699
= 8698 8700
* 590 597
* 112 8702
+ 8703 5
+ 8704 1
+ 8703 8
= 8705 8706
all 8707
spec 23 8648 1621
spec 8708 2309 8709
spec 8701 112 8710
refl 8694
law 8712
subst 8697 8693 8650 8711 8713
+ 8667 1
+ 17 8698
= 8715 8716
+ 112 8
= 159 8718
all 8719
spec 23 5 1621
spec 8720 8657 8721
spec 8717 112 8722
subst 8692 8694 8651 8714 8723
refl 8687
law 8725
subst 8691 8686 8651 8724 8726
+ 8668 1
+ 3330 8715
= 8728 8729
+ 3332 5
+ 8731 1
+ 3332 8
= 8732 8733
all 8734
spec 23 3696 1621
spec 8735 8658 8736
spec 8730 112 8737
subst 8685 8687 8652 8727 8738
refl 8680
law 8740
subst 8684 8679 8652 8739 8741
+ 8669 1
+ 8664 8728
= 8743 8744
* 17 8702
+ 8746 5
+ 8747 1
+ 8746 8
= 8748 8749
all 8750
spec 23 8647 1621
spec 8751 8659 8752
spec 8745 112 8753
subst 8678 8680 8653 8742 8754
refl 8674
law 8756
subst 8677 8673 8653 8755 8757
+ 8670 1
+ 5 8743
= 8759 8760
spec 23 1 1621
spec 22 8660 8762
spec 8761 112 8763
subst 8672 8674 8654 8758 8764
= 8629 3902
= 8628 1
+ 8646 446
+ 51 8768
* 13 8769
+ 5 17
+ 8663 590
+ 51 8772
* 8771 8773
= 8774 1
+ 8647 3696
+ 1 8776
+ 8777 8658
+ 8664 3330
+ 5 8779
+ 8780 8667
= 8781 1
+ 8776 8658
+ 1 8783
+ 8779 8667
+ 5 8785
= 8786 8
+ 8779 1
+ 8664 8690
= 8788 8789
spec 8751 3696 8752
spec 8790 8658 8791
refl 8784
law 8793
subst 8787 8783 8660 8792 8794
+ 8780 1
+ 5 8788
= 8796 8797
spec 22 8776 8762
spec 8798 8658 8799
subst 8782 8784 8661 8795 8800
* 1 8769
* 5 8769
+ 8802 8803
* 5 8773
* 17 8773
+ 8805 8806
= 8807 1
+ 8777 8803
+ 8780 8806
= 8810 8796
= 8806 1
* 5 51
* 5 8768
+ 8813 8814
* 17 51
* 17 8772
+ 8816 8817
= 8818 1
+ 5 8814
+ 17 8817
= 8821 25
+ 8663 1
* 17 8823
+ 8665 70
= 8824 8825
* 112 8
+ 148 335
= 8827 8828
all 8829
spec 74 5 1621
spec 8830 8646 8831
spec 8826 446 8832
refl 8820
law 8834
subst 8822 8814 8657 8833 8835
+ 1 8817
= 8818 8837
spec 53 5 1621
refl 8815
law 8840
subst 8838 8813 5 8839 8841
subst 8819 8820 8658 8836 8842
* 17 313
+ 8816 70
= 8844 8845
spec 8830 51 8831
spec 8846 8768 8847
subst 8812 8815 8658 8843 8848
refl 8809
law 8850
subst 8811 8803 8658 8849 8851
+ 1 8806
= 8807 8853
= 8805 1
* 1 8768
+ 52 8856
* 5 8772
+ 8813 8858
= 8859 1
+ 1 8856
+ 5 8858
= 8862 8
* 5 8823
+ 8664 59
= 8864 8865
spec 74 1 1621
spec 73 8646 8867
spec 8866 446 8868
refl 8861
law 8870
subst 8863 8856 8776 8869 8871
+ 1 8858
= 8859 8873
spec 53 1 1621
refl 8857
law 8876
subst 8874 52 1 8875 8877
subst 8860 8861 8777 8872 8878
* 5 313
+ 8813 59
= 8880 8881
spec 73 51 8867
spec 8882 8768 8883
subst 8855 8857 8777 8879 8884
refl 8804
law 8886
subst 8854 8802 8777 8885 8887
subst 8808 8809 8778 8852 8888
* 8771 1
+ 59 70
= 8890 8891
spec 80 1 1621
spec 79 5 8893
spec 8892 8769 8894
subst 8775 8804 8778 8889 8895
subst 8775 8778 8661 8801 8896
* 13 6855
* 8771 6890
= 8899 8890
= 6890 1
+ 8768 51
+ 8772 51
= 8903 1
+ 51 446
+ 8646 8905
+ 8663 313
+ 51 8823
= 8907 8908
+ 8702 8
+ 8702 1
+ 5 8911
= 8910 8912
all 8913
spec 34 8646 1621
spec 8914 51 8915
spec 8909 446 8916
+ 446 51
+ 8646 8918
+ 590 51
+ 8663 8920
= 8921 8823
+ 1 590
= 1030 8923
spec 15 446 1621
spec 8924 51 8925
refl 8919
law 8927
subst 8922 8918 8905 8926 8928
+ 8772 1
+ 8663 1030
= 8930 8931
+ 8702 5
+ 8933 1
= 8934 8910
all 8935
spec 23 8646 1621
spec 8936 446 8937
spec 8932 51 8938
subst 8904 8919 8906 8929 8939
subst 8904 8906 8769 8917 8940
s 8768
= 1 8903
+ 8768 0
s 8944
+ 8772 0
s 8946
= 8947 193
add0 8768
law 8949
refl 8945
law 8951
subst 8948 8944 8768 8950 8952
addS 8768 0
law 8954
subst 8904 8945 8942 8953 8955
refl 8902
law 8957
subst 8943 8902 8942 8956 8958
= 6890 193
= 6889 1
+ 51 127
* 8962 446
* 8905 590
= 8964 1
+ 446 8646
spec 8924 8646 8925
+ 8304 8646
* 51 590
+ 8969 8663
+ 1 8663
= 8970 8971
spec 56 446 1621
refl 8968
law 8974
subst 8972 8304 446 8973 8975
* 8905 1
* 446 1
+ 55 8978
= 8977 8979
+ 51 5
* 8981 1
+ 55 59
= 8982 8983
all 8984
spec 80 51 1621
spec 8985 127 8986
spec 8980 446 8987
subst 8965 8968 8966 8976 8988
subst 8965 8966 8768 8967 8989
= 6889 2302
= 638 1
+ 127 51
= 1519 3907
spec 15 127 1621
spec 8994 51 8995
= 1 8918
= 8918 1
+ 127 0
s 8999
+ 446 0
s 9001
= 9002 193
add0 127
law 9004
refl 9000
law 9006
subst 9003 8999 127 9005 9007
addS 127 0
law 9009
subst 8998 9000 636 9008 9010
refl 8993
law 9012
subst 8997 8993 636 9011 9013
subst 8992 8993 8962 8996 9014
refl 6854
law 9016
subst 8991 636 8962 9015 9017
subst 8961 8963 8768 8990 9018
refl 6855
law 9020
subst 8960 6854 8768 9019 9021
subst 8901 8942 8902 8959 9022
subst 8901 8902 8769 8941 9023
refl 8898
law 9025
subst 8900 6855 8769 9024 9026
= 8628 6895
spec 8148 1 8149
refl 8624
law 9030
subst 9028 8 13 9029 9031
subst 8767 8898 8770 9027 9032
subst 8767 8770 8661 8897 9033
refl 8625
law 9035
subst 8766 8624 8661 9034 9036
subst 8656 8662 8654 8765 9037
subst 8655 8625 8654 9038 9036
+ 8651 8777
+ 2311 127
+ 8665 9041
+ 17 9042
+ 9043 8780
= 9044 1
+ 3696 8650
+ 8647 9046
+ 1 9047
+ 5 9048
+ 3330 9042
+ 8664 9050
+ 5 9051
+ 17 9052
= 9053 1
+ 5 9047
+ 1 9055
+ 17 9051
+ 5 9057
= 9058 8
= 9057 1
+ 5 9046
+ 8647 9061
+ 17 9050
+ 8664 9063
= 9064 8683
+ 17 8690
+ 3330 25
= 9066 9067
+ 5 113
= 8718 9069
all 9070
spec 34 5 1621
spec 9071 3696 9072
spec 9068 8650 9073
refl 9062
law 9075
subst 9065 9061 8652 9074 9076
+ 17 8683
+ 8664 25
= 9078 9079
spec 9071 8647 9072
spec 9080 9046 9081
subst 9060 9062 8653 9077 9082
refl 9056
law 9084
subst 9059 9055 8653 9083 9085
spec 9071 1 9072
spec 32 9047 9087
subst 9054 9056 8654 9086 9088
+ 8650 8777
+ 5 9090
+ 9042 8780
+ 17 9092
= 9093 25
= 9092 1
+ 3696 8649
+ 8647 9096
+ 1 9097
+ 8648 9098
+ 3330 9041
+ 8664 9100
+ 5 9101
+ 8665 9102
= 9103 1
+ 8648 9097
+ 1 9105
+ 8665 9101
+ 5 9107
= 9108 8
= 9107 1
+ 8648 9096
+ 8647 9111
+ 8665 9100
+ 8664 9113
= 9114 8683
+ 8665 8690
+ 8665 1
+ 3330 9117
= 9116 9118
+ 8703 1
+ 5 9120
= 8706 9121
all 9122
spec 34 8648 1621
spec 9123 3696 9124
spec 9119 8649 9125
refl 9112
law 9127
subst 9115 9111 9046 9126 9128
+ 8665 8683
+ 8664 9117
= 9130 9131
spec 9123 8647 9124
spec 9132 9096 9133
subst 9110 9112 9047 9129 9134
refl 9106
law 9136
subst 9109 9105 9047 9135 9137
+ 8665 8
+ 5 9117
= 9139 9140
spec 9123 1 9124
spec 9141 9097 9142
subst 9104 9106 9048 9138 9143
+ 8649 8777
+ 8648 9145
+ 9041 8780
+ 8665 9147
= 9148 9117
= 9147 1
+ 3696 112
+ 8647 9151
+ 1 9152
+ 2309 9153
+ 3330 127
+ 8664 9155
+ 5 9156
+ 2311 9157
= 9158 1
+ 2309 9152
+ 1 9160
+ 2311 9156
+ 5 9162
= 9163 8
= 9162 1
+ 2309 9151
+ 8647 9166
+ 2311 9155
+ 8664 9168
= 9169 8683
+ 2311 8690
+ 3330 8699
= 9171 9172
* 112 597
+ 9174 8
+ 9174 1
+ 5 9176
= 9175 9177
all 9178
spec 34 2309 1621
spec 9179 3696 9180
spec 9173 112 9181
refl 9167
law 9183
subst 9170 9166 9096 9182 9184
+ 2311 8683
+ 8664 8699
= 9186 9187
spec 9179 8647 9180
spec 9188 9151 9189
subst 9165 9167 9097 9185 9190
refl 9161
law 9192
subst 9164 9160 9097 9191 9193
+ 2311 8
+ 5 8699
= 9195 9196
spec 9179 1 9180
spec 9197 9152 9198
subst 9159 9161 9098 9194 9199
+ 112 8777
+ 2309 9201
+ 127 8780
+ 2311 9203
= 9204 8699
= 9203 1
+ 112 8776
+ 1 9207
+ 127 8779
+ 5 9209
= 9210 8
= 9209 1
+ 112 3696
+ 8647 9213
+ 127 3330
+ 8664 9215
= 9216 8683
= 128 3902
spec 15 112 1621
spec 9218 3696 9219
refl 9214
law 9221
subst 9217 9213 9151 9220 9222
+ 127 8683
+ 8664 128
= 9224 9225
+ 446 8
+ 5 1519
= 9227 9228
all 9229
spec 34 112 1621
spec 9230 8647 9231
spec 9226 3696 9232
subst 9212 9214 9152 9223 9233
refl 9208
law 9235
subst 9211 9207 9152 9234 9236
+ 127 8
+ 5 128
= 9238 9239
spec 9230 1 9231
spec 9240 8776 9241
subst 9206 9208 9153 9237 9242
refl 9202
law 9244
subst 9205 9201 9153 9243 9245
+ 9041 1
+ 2311 128
= 9247 9248
+ 9174 5
+ 9250 1
= 9251 9175
all 9252
spec 23 2309 1621
spec 9253 112 9254
spec 9249 8777 9255
subst 9150 9202 9154 9246 9256
subst 9150 9154 9098 9200 9257
refl 9146
law 9259
subst 9149 9145 9098 9258 9260
+ 9042 1
+ 8665 9247
= 9262 9263
spec 8708 8649 8709
spec 9264 8777 9265
subst 9095 9146 9099 9261 9266
subst 9095 9099 9048 9144 9267
refl 9091
law 9269
subst 9094 9090 9048 9268 9270
+ 9043 1
+ 17 9262
= 9272 9273
spec 8720 8650 8721
spec 9274 8777 9275
subst 9045 9091 9049 9271 9276
subst 9045 9049 8654 9089 9277
+ 8651 7447
+ 9043 8638
= 9280 9272
= 8638 1
* 8769 1
* 8773 5
= 9284 1
* 8768 1
+ 55 9286
* 8772 5
+ 244 9288
= 9289 1
+ 1 9286
+ 5 9288
= 9292 8
= 9288 1
* 8646 1
+ 9295 8978
* 8663 5
+ 9297 3338
= 9298 1
+ 8647 8978
+ 8664 3338
= 9301 8683
spec 2303 1 2304
refl 9300
law 9304
subst 9302 8978 3696 9303 9305
+ 1 3338
= 9298 9307
= 9297 1
* 127 3696
* 446 3330
= 9311 1
* 1 127
* 9313 446
* 2309 1
* 5 8978
= 9315 9316
spec 86 1 1621
spec 85 127 9318
spec 9317 446 9319
* 127 1
* 9321 446
* 2322 590
= 9323 2302
= 8978 3696
spec 66 127 1621
spec 9325 1 9326
refl 9322
law 9328
subst 9324 9321 9313 9327 9329
= 1 9323
* 2322 1
* 446 59
= 9332 9333
* 3338 1
* 590 59
= 9335 9336
all 9337
spec 86 127 1621
spec 9338 1 9339
spec 9334 446 9340
subst 9331 9322 9310 9341 9329
subst 9312 9322 9314 9330 9342
subst 9312 9314 8647 9320 9343
* 127 8978
* 446 3338
= 9346 8978
refl 9345
law 9348
subst 9347 8978 3696 9303 9349
* 8663 1
* 446 2275
= 9351 9352
spec 9338 446 9339
spec 9353 1 9354
subst 9309 9345 9310 9350 9355
subst 9309 9310 8647 9344 9356
refl 9296
law 9358
subst 9308 9295 8647 9357 9359
subst 9299 9300 8776 9306 9360
* 8772 1
+ 9351 2275
= 9362 9363
* 8933 1
* 8702 1
+ 9366 59
= 9365 9367
all 9368
spec 80 8646 1621
spec 9369 446 9370
spec 9364 1 9371
subst 9294 9296 8776 9361 9372
refl 9291
law 9374
subst 9293 9286 8776 9373 9375
+ 1 9288
= 9289 9377
spec 56 1 1621
refl 9287
law 9380
subst 9378 55 1 9379 9381
subst 9290 9291 8777 9376 9382
* 8773 1
+ 55 9362
= 9384 9385
spec 8985 8768 8986
spec 9386 1 9387
subst 9285 9287 8777 9383 9388
= 8638 64
subst 9390 6855 8769 9024 8641
subst 9282 9283 8777 9389 9391
refl 9279
law 9393
subst 9281 7447 8777 9392 9394
+ 1 8638
= 8644 9396
= 8635 1
= 8635 3902
= 8634 1
= 8634 70
refl 8631
law 9402
subst 9401 6855 8769 9024 9403
subst 9400 8803 8658 8849 9404
refl 8632
law 9406
subst 9399 8631 8658 9405 9407
subst 9398 8686 8651 8724 9408
+ 8632 7447
refl 9410
law 9411
subst 9397 8632 8651 9409 9412
subst 8645 9279 9040 9395 9413
subst 8645 9040 8654 9278 9414
subst 8645 8654 8625 9039 9415
subst 8637 7447 17 8643 9416
subst 8630 8632 590 8633 9417
mp 8626 8627 9418
intro 9419
mp 8623 1621 9420
intro 9421
gen 9422
mp 8618 1621 9423
intro 9424
dne 9425
mp 8615 1621 9426
intro 9427
gen 9428
mp 543 8610 9429
intro 9430
dne 9431
mp 557 8604 9432
intro 9433
intro 9434
intro 9435
gen 9436
gen 9437
gen 9438
gen 9439
gen 9440
mp 567 8597 9441
intro 9442
+ 3576 17
* 741 9444
+ 112 9445
= 9446 1
* 5 112
* 1 9448
* 1 2294
* 112 112
* 17 9451
* 1 9452
+ 17 2294
+ 5 9454
+ 9453 9455
+ 9450 9456
+ 9449 9457
+ 64 9458
* 5 9444
+ 9460 112
* 9461 636
+ 9462 17
= 1 9463
= 9463 1
+ 9453 9454
+ 9450 9466
+ 9449 9467
+ 64 9468
+ 9469 5
* 17 127
* 5 9471
* 112 127
* 5 9473
* 127 127
* 112 9475
* 5 9476
+ 112 9473
+ 9477 9478
+ 9474 9479
+ 9472 9480
+ 2292 9481
+ 9482 17
= 9483 1
+ 9468 5
+ 64 9485
+ 9481 17
+ 2292 9487
+ 2292 1
= 9488 9489
= 9487 1
+ 9467 5
+ 9449 9492
+ 9480 17
+ 9472 9494
+ 9472 1
= 9495 9496
= 9494 1
+ 9466 5
+ 9450 9499
+ 9479 17
+ 9474 9501
+ 9474 1
= 9502 9503
= 9501 1
+ 9454 5
+ 9453 9506
+ 9478 17
+ 9477 9508
+ 9477 1
= 9509 9510
= 9508 1
+ 5 2294
+ 17 9513
+ 112 25
+ 17 113
= 9515 9516
all 9240
spec 34 17 1621
spec 9518 5 9519
spec 9517 2294 9520
+ 2294 5
+ 17 9522
+ 9473 17
+ 112 9524
= 9525 113
+ 9473 1
+ 1 9473
= 9527 9528
spec 15 2294 1621
spec 9529 5 9530
refl 9523
law 9532
subst 9526 9522 9513 9531 9533
+ 9478 1
+ 112 9527
= 9535 9536
+ 6353 1
= 9538 9238
all 9539
spec 23 17 1621
spec 9540 2294 9541
spec 9537 5 9542
subst 9512 9523 9514 9534 9543
subst 9512 9514 9455 9521 9544
refl 9507
law 9546
subst 9511 9506 9455 9545 9547
+ 9479 1
+ 9477 9535
= 9549 9550
* 446 446
* 127 9552
* 17 9553
+ 9554 5
+ 9555 1
+ 9554 8
= 9556 9557
all 9558
spec 23 9453 1621
spec 9559 9454 9560
spec 9551 5 9561
subst 9505 9507 9456 9548 9562
refl 9500
law 9564
subst 9504 9499 9456 9563 9565
+ 9480 1
+ 9474 9549
= 9567 9568
* 17 8646
+ 9570 5
+ 9571 1
+ 9570 8
= 9572 9573
all 9574
spec 23 9450 1621
spec 9575 9466 9576
spec 9569 5 9577
subst 9498 9500 9457 9566 9578
refl 9493
law 9580
subst 9497 9492 9457 9579 9581
+ 9481 1
+ 9472 9567
= 9583 9584
* 112 446
* 17 9586
+ 9587 5
+ 9588 1
+ 9587 8
= 9589 9590
all 9591
spec 23 9449 1621
spec 9592 9467 9593
spec 9585 5 9594
subst 9491 9493 9458 9582 9595
refl 9486
law 9597
subst 9490 9485 9458 9596 9598
+ 9482 1
+ 2292 9583
= 9600 9601
+ 9522 1
+ 2294 8
= 9603 9604
all 9605
spec 23 64 1621
spec 9606 9468 9607
spec 9602 5 9608
subst 9484 9486 9459 9599 9609
= 9463 42
= 9462 1
+ 9450 17
+ 64 9613
+ 51 112
* 9614 9615
+ 9474 112
+ 2292 9617
* 9618 8962
= 9619 1
+ 64 9449
+ 9621 9467
+ 2292 9472
+ 9623 1
+ 2292 9496
= 9624 9625
spec 9606 9449 9607
spec 9626 9467 9627
* 64 9615
* 9613 9615
+ 9629 9630
* 2292 8962
* 9617 8962
+ 9632 9633
= 9634 1
+ 9621 9630
+ 9623 9633
= 9637 9624
= 9633 1
+ 9450 9453
+ 9640 9454
+ 9474 9477
+ 9642 1
+ 9474 9510
= 9643 9644
spec 9575 9453 9576
spec 9645 9454 9646
* 9450 9615
* 17 9615
+ 9648 9649
* 9474 8962
* 112 8962
+ 9651 9652
= 9653 1
+ 9640 9649
+ 9642 9652
= 9656 9643
= 9652 1
+ 8816 2294
* 112 51
+ 9660 9473
= 9661 9528
spec 53 17 1621
refl 9659
law 9664
subst 9662 8816 17 9663 9665
* 112 313
+ 9660 335
= 9667 9668
* 127 8
* 127 5
+ 9671 9321
= 9670 9672
all 9673
spec 74 17 1621
spec 9674 51 9675
spec 9669 112 9676
subst 9658 9659 9454 9666 9677
refl 9655
law 9679
subst 9657 9649 9454 9678 9680
+ 1 9652
= 9653 9682
= 9651 1
* 9450 51
* 9450 112
+ 9685 9686
* 9474 51
* 9474 127
+ 9688 9689
= 9690 1
+ 9450 9686
+ 9474 9689
= 9693 9503
= 9689 1
* 2294 112
* 1 9696
* 9473 127
* 5 9698
= 9699 59
* 9473 1
* 112 9321
= 9701 9702
* 9671 1
* 127 59
= 9704 9705
all 9706
spec 86 17 1621
spec 9707 112 9708
spec 9703 112 9709
refl 9697
law 9711
subst 9700 9696 9452 9710 9712
* 9474 1
* 5 9701
= 9714 9715
spec 85 2294 9318
spec 9716 112 9717
subst 9695 9697 9453 9713 9718
refl 9692
law 9720
subst 9694 9686 9453 9719 9721
+ 1 9689
= 9690 9723
spec 53 9450 1621
refl 9687
law 9726
subst 9724 9685 9450 9725 9727
subst 9691 9692 9640 9722 9728
* 9474 313
+ 9688 9714
= 9730 9731
* 9570 8
* 9570 5
* 9570 1
+ 9734 9735
= 9733 9736
all 9737
spec 74 9450 1621
spec 9738 51 9739
spec 9732 112 9740
subst 9684 9687 9640 9729 9741
refl 9650
law 9743
subst 9683 9648 9640 9742 9744
subst 9654 9655 9641 9681 9745
* 9617 1
+ 9714 335
= 9747 9748
* 9571 1
+ 9735 59
= 9750 9751
all 9752
spec 80 9450 1621
spec 9753 17 9754
spec 9749 9615 9755
subst 9639 9650 9641 9746 9756
subst 9639 9641 9467 9647 9757
refl 9636
law 9759
subst 9638 9630 9467 9758 9760
+ 1 9633
= 9634 9762
= 9632 1
* 64 51
* 64 112
+ 9765 9766
* 2292 51
* 2292 127
+ 9768 9769
= 9770 1
+ 64 9766
+ 2292 9769
= 9773 9489
* 2292 1
* 5 70
= 9775 9776
spec 85 5 9318
spec 9777 112 9778
refl 9772
law 9780
subst 9774 9766 9449 9779 9781
+ 1 9769
= 9770 9783
spec 53 64 1621
refl 9767
law 9786
subst 9784 9765 64 9785 9787
subst 9771 9772 9621 9782 9788
* 2292 313
+ 9768 9775
= 9790 9791
* 2294 8
* 2294 5
+ 9794 2358
= 9793 9795
all 9796
spec 74 64 1621
spec 9797 51 9798
spec 9792 112 9799
subst 9764 9767 9621 9789 9800
refl 9631
law 9802
subst 9763 9629 9621 9801 9803
subst 9635 9636 9622 9761 9804
* 9618 1
+ 9775 9747
= 9806 9807
* 9522 1
+ 2358 59
= 9809 9810
all 9811
spec 80 64 1621
spec 9812 9613 9813
spec 9808 9615 9814
subst 9620 9631 9622 9805 9815
subst 9620 9622 9469 9628 9816
* 9614 380
* 9618 636
= 9819 9806
= 636 1
+ 112 51
spec 9218 51 9219
= 1 8993
= 8993 1
+ 112 0
s 9826
= 9000 193
add0 112
law 9829
refl 9827
law 9831
subst 9828 9826 112 9830 9832
addS 112 0
law 9834
subst 9825 9827 380 9833 9835
refl 9822
law 9837
subst 9824 9822 380 9836 9838
subst 9821 9822 9615 9823 9839
refl 9818
law 9841
subst 9820 380 9615 9840 9842
* 1 636
= 9462 9844
= 9461 1
+ 64 9450
+ 9847 17
+ 2292 9474
+ 9849 1
+ 2292 9503
= 9850 9851
spec 9606 9450 9607
spec 9852 17 9853
= 9461 6548
= 9460 1
* 1 9513
* 5 25
+ 2292 59
= 9858 9859
spec 73 5 8867
spec 9860 2294 9861
= 9460 59
= 9444 1
= 9444 42
= 9321 9313
spec 66 112 1621
spec 9866 17 9867
refl 523
law 9869
subst 9865 430 2294 9868 9870
subst 9864 9522 9513 9531 9871
refl 526
law 9873
subst 9863 523 9513 9872 9874
subst 9856 9857 9847 9862 9875
refl 527
law 9877
subst 9855 526 9847 9876 9878
subst 9846 9848 9614 9854 9879
refl 528
law 9881
subst 9845 527 9614 9880 9882
subst 9612 9818 9616 9843 9883
subst 9612 9616 9469 9817 9884
refl 529
law 9886
subst 9611 528 9469 9885 9887
subst 9465 9470 9459 9610 9888
subst 9464 529 9459 9889 9887
+ 9453 9513
+ 9450 9891
+ 9449 9892
+ 64 9893
+ 17 9894
+ 17 9473
+ 9477 9896
+ 9474 9897
+ 9472 9898
+ 2292 9899
+ 112 9900
= 9901 1
+ 17 9893
+ 64 9903
+ 112 9899
+ 2292 9905
= 9906 9489
= 9905 1
+ 17 9892
+ 9449 9909
+ 112 9898
+ 9472 9911
= 9912 9496
= 9911 1
+ 17 9891
+ 9450 9915
+ 112 9897
+ 9474 9917
= 9918 9503
= 9917 1
+ 9453 9514
+ 112 9896
+ 9477 9922
= 9923 9510
refl 9921
law 9925
subst 9924 9514 9455 9521 9926
+ 112 9510
+ 9477 113
= 9928 9929
spec 9518 9453 9519
spec 9930 9513 9931
subst 9920 9921 9456 9927 9932
refl 9916
law 9934
subst 9919 9915 9456 9933 9935
+ 112 9503
+ 9474 113
= 9937 9938
spec 9518 9450 9519
spec 9939 9891 9940
subst 9914 9916 9457 9936 9941
refl 9910
law 9943
subst 9913 9909 9457 9942 9944
+ 112 9496
+ 9472 113
= 9946 9947
spec 9518 9449 9519
spec 9948 9892 9949
subst 9908 9910 9458 9945 9950
refl 9904
law 9952
subst 9907 9903 9458 9951 9953
+ 112 9489
+ 2292 113
= 9955 9956
spec 9518 64 9519
spec 9957 9893 9958
subst 9902 9904 9459 9954 9959
= 9446 113
= 9445 1
+ 1 2326
+ 51 9963
* 9964 9513
* 5 127
+ 5 9966
+ 51 9967
* 9968 9896
= 9969 1
+ 9449 9640
+ 64 9971
+ 9513 9972
+ 9472 9642
+ 2292 9974
+ 9896 9975
= 9976 1
+ 9453 2294
+ 9450 9978
+ 9449 9979
+ 64 9980
+ 5 9981
+ 9477 9473
+ 9474 9983
+ 9472 9984
+ 2292 9985
+ 17 9986
= 9987 1
+ 5 9980
+ 64 9989
+ 17 9985
+ 2292 9991
= 9992 9489
= 9991 1
+ 5 9979
+ 9449 9995
+ 17 9984
+ 9472 9997
= 9998 9496
= 9997 1
+ 5 9978
+ 9450 10001
+ 17 9983
+ 9474 10003
= 10004 9503
+ 17 9510
+ 9477 25
= 10006 10007
spec 9071 9453 9072
spec 10008 2294 10009
refl 10002
law 10011
subst 10005 10001 9891 10010 10012
+ 17 9503
+ 9474 25
= 10014 10015
spec 9071 9450 9072
spec 10016 9978 10017
subst 10000 10002 9892 10013 10018
refl 9996
law 10020
subst 9999 9995 9892 10019 10021
+ 17 9496
+ 9472 25
= 10023 10024
spec 9071 9449 9072
spec 10025 9979 10026
subst 9994 9996 9893 10022 10027
refl 9990
law 10029
subst 9993 9989 9893 10028 10030
+ 17 9489
+ 2292 25
= 10032 10033
spec 9071 64 9072
spec 10034 9980 10035
subst 9988 9990 9894 10031 10036
+ 2294 9972
+ 5 10038
+ 9473 9975
+ 17 10040
= 10041 25
= 10040 1
+ 2294 9971
+ 64 10044
+ 9473 9974
+ 2292 10046
= 10047 9489
= 10046 1
+ 2294 9640
+ 9449 10050
+ 9473 9642
+ 9472 10052
= 10053 9496
= 10052 1
+ 2294 9453
+ 9450 10056
+ 9473 9477
+ 9474 10058
= 10059 9503
spec 9529 9453 9530
refl 10057
law 10062
subst 10060 10056 9978 10061 10063
+ 9473 9503
+ 9474 9527
= 10065 10066
+ 8646 8
+ 8646 1
+ 5 10069
= 10068 10070
all 10071
spec 34 2294 1621
spec 10072 9450 10073
spec 10067 9453 10074
subst 10055 10057 9979 10064 10075
refl 10051
law 10077
subst 10054 10050 9979 10076 10078
+ 9473 9496
+ 9472 9527
= 10080 10081
spec 10072 9449 10073
spec 10082 9640 10083
subst 10049 10051 9980 10079 10084
refl 10045
law 10086
subst 10048 10044 9980 10085 10087
+ 9473 9489
+ 2292 9527
= 10089 10090
spec 10072 64 10073
spec 10091 9971 10092
subst 10043 10045 9981 10088 10093
refl 10039
law 10095
subst 10042 10038 9981 10094 10096
+ 9896 1
+ 17 9527
= 10098 10099
spec 8720 2294 8721
spec 10100 9972 10101
subst 9977 10039 9982 10097 10102
subst 9977 9982 9894 10037 10103
* 51 9513
* 9963 9513
+ 10105 10106
* 51 9896
* 9967 9896
+ 10108 10109
= 10110 1
+ 9513 10106
+ 9896 10109
= 10113 10098
= 10109 1
+ 9449 9453
+ 9847 10116
+ 9472 9477
+ 9849 10118
= 10119 1
+ 9450 10116
+ 64 10121
+ 9474 10118
+ 2292 10123
= 10124 9489
+ 9474 9496
+ 9472 9503
= 10126 10127
+ 9570 1
+ 5 10129
= 9573 10130
all 10131
spec 34 9450 1621
spec 10132 9449 10133
spec 10128 9453 10134
refl 10122
law 10136
subst 10125 10121 9971 10135 10137
spec 9852 10116 9853
subst 10120 10122 9972 10138 10139
* 2326 9513
+ 9857 10141
* 5 9896
* 9966 9896
+ 10143 10144
= 10145 1
+ 9847 10141
+ 9849 10144
= 10148 9850
= 10144 1
* 2326 5
* 2326 2294
+ 10151 10152
* 9966 17
* 9966 9473
+ 10154 10155
= 10156 1
+ 9449 10152
+ 9472 10155
= 10159 9496
= 10155 1
* 112 2294
* 1 10162
* 127 9473
* 5 10164
= 10165 59
= 10164 1
* 430 112
* 3576 127
= 10169 9313
refl 10168
law 10171
subst 10170 430 2294 9868 10172
= 1 10169
* 3576 1
* 127 335
= 10175 10176
all 9334
spec 86 112 1621
spec 10178 17 10179
spec 10177 112 10180
subst 10174 10168 10162 10181 10172
subst 10167 10168 9696 10173 10182
subst 10167 9696 9452 9710 10183
refl 10163
law 10185
subst 10166 10162 9452 10184 10186
* 9966 1
* 5 9321
= 10188 10189
spec 85 112 9318
spec 10190 2294 10191
subst 10161 10163 9453 10187 10192
refl 10158
law 10194
subst 10160 10152 9453 10193 10195
+ 1 10155
= 10156 10197
= 10154 1
* 1 148
* 5 146
= 10201 59
spec 9866 5 9867
refl 10200
law 10204
subst 10202 148 9448 10203 10205
spec 10190 5 10191
subst 10199 10200 9449 10206 10207
refl 10153
law 10209
subst 10198 10151 9449 10208 10210
subst 10157 10158 10116 10196 10211
* 9966 25
+ 10154 10188
= 10213 10214
* 2287 8
* 2287 5
* 2287 1
+ 10217 10218
= 10216 10219
all 10220
spec 74 2326 1621
spec 10221 5 10222
spec 10215 2294 10223
subst 10150 10153 10116 10212 10224
refl 10147
law 10226
subst 10149 10141 10116 10225 10227
+ 1 10144
= 10145 10229
refl 10142
law 10231
subst 10230 9857 9847 9862 10232
subst 10146 10147 10117 10228 10233
* 9967 1
+ 59 10188
= 10235 10236
spec 79 2326 8893
spec 10237 9513 10238
subst 10115 10142 10117 10234 10239
subst 10115 10117 9972 10140 10240
refl 10112
law 10242
subst 10114 10106 9972 10241 10243
+ 1 10109
= 10110 10245
= 10108 1
* 51 2294
+ 244 10248
* 51 9473
+ 4531 10250
= 10251 1
+ 5 10248
+ 17 10250
= 10254 25
spec 56 2294 1621
refl 10253
law 10257
subst 10255 10248 2294 10256 10258
+ 1 10250
= 10251 10260
spec 56 5 1621
refl 10249
law 10263
subst 10261 244 5 10262 10264
subst 10252 10253 9513 10259 10265
* 51 25
+ 4531 55
= 10267 10268
* 51 8
+ 244 55
= 10270 10271
all 10272
spec 74 51 1621
spec 10273 5 10274
spec 10269 2294 10275
subst 10247 10249 9513 10266 10276
refl 10107
law 10278
subst 10246 10105 9513 10277 10279
subst 10111 10112 9973 10244 10280
* 9968 1
+ 55 10235
= 10282 10283
spec 8985 9963 8986
spec 10284 9513 10285
subst 9970 10107 9973 10281 10286
subst 9970 9973 9894 10104 10287
* 9964 523
* 9968 9444
= 10290 10282
refl 10289
law 10292
subst 10291 523 9513 9872 10293
* 1 9444
= 9445 10295
= 741 1
+ 9963 51
+ 9967 51
= 10299 1
+ 51 2326
+ 1 10301
+ 5 313
+ 51 8
= 10303 10304
spec 34 1 1621
spec 33 51 10306
spec 10305 2326 10307
+ 2326 51
+ 1 10309
+ 9966 51
+ 5 10311
= 10312 8
+ 9966 1
+ 1 9966
= 10314 10315
spec 15 2326 1621
spec 10316 51 10317
refl 10310
law 10319
subst 10313 10309 10301 10318 10320
+ 9967 1
+ 5 10314
= 10322 10323
spec 22 2326 8762
spec 10324 51 10325
subst 10300 10310 10302 10321 10326
subst 10300 10302 9964 10308 10327
s 9963
= 1 10299
+ 9963 0
s 10331
+ 9967 0
s 10333
= 10334 193
add0 9963
law 10336
refl 10332
law 10338
subst 10335 10331 9963 10337 10339
addS 9963 0
law 10341
subst 10300 10332 10329 10340 10342
refl 10298
law 10344
subst 10330 10298 10329 10343 10345
= 741 193
= 643 1
* 9615 1
* 8962 5
= 10350 1
+ 55 335
+ 244 9671
= 10353 1
+ 1 335
+ 5 9671
= 10356 8
spec 9866 1 9867
refl 10355
law 10359
subst 10357 335 2326 10358 10360
+ 1 9671
= 10353 10362
refl 10352
law 10364
subst 10363 55 1 9379 10365
subst 10354 10355 9963 10361 10366
* 8962 1
+ 55 9321
= 10368 10369
spec 8985 112 8986
spec 10370 1 10371
subst 10351 10352 9963 10367 10372
= 643 64
refl 385
law 10375
subst 10374 380 9615 9840 10376
subst 10348 10349 9963 10373 10377
refl 522
law 10379
subst 10347 385 9963 10378 10380
subst 10297 10329 10298 10346 10381
subst 10297 10298 9964 10328 10382
refl 524
law 10384
subst 10296 522 9964 10383 10385
subst 9962 10289 9965 10294 10386
subst 9962 9965 9894 10288 10387
refl 525
law 10389
subst 9961 524 9894 10388 10390
subst 9447 9895 9459 9960 10391
subst 9447 9459 529 9890 10392
gen 10393
gen 10394
gen 10395
gen 10396
mp 534 9443 10397
intro 10398
imp 501 8179
all 10400
imp 10401 89
all 10402
imp 10403 89
imp 204 10404
all 10405
spec 10405 1 1621
spec 92 1 1621
mp 92 10407 10408
intro 10409
imp 384 8179
all 10411
imp 10412 89
all 10413
imp 10414 89
imp 234 10415
imp 10405 10416
all 10417
= 7 0
imp 10419 89
all 10420
imp 10421 89
imp 10422 512
all 10423
imp 10424 89
all 10425
imp 10426 89
imp 97 10427
ind 10405
* 6 112
s 10430
* 10431 1
* 264 0
s 10433
= 10432 10434
imp 10435 89
all 10436
imp 10437 89
imp 10422 10438
all 10439
spec 10425 0 1621
spec 181 1 1621
imp 97 186
imp 262 10443
imp 108 4643
imp 1267 10445
all 10446
spec 125 193 1621
spec 10447 0 10448
spec 10444 1 10449
mp 10422 10450 1621
spec 97 1 1621
mp 97 10451 10452
mp 180 10442 10453
intro 10454
dne 10455
intro 10456
gen 10457
mp 10440 10441 10458
intro 10459
intro 10460
mp 10428 10429 10461
spec 7406 5 7407
mp 102 10463 7409
mp 234 10464 1621
mp 204 1621 10465
= 7 636
imp 10467 89
all 10468
imp 10469 89
* 6890 17
s 10471
= 8189 10472
imp 10473 89
all 10474
imp 10475 89
imp 10470 10476
all 10477
imp 10478 89
all 10479
imp 10480 89
* 462 5
= 10482 8392
imp 10483 89
all 10484
imp 10485 89
imp 10486 89
all 10487
= 113 112
imp 10489 89
all 10490
imp 10491 89
* 592 5
= 10493 8403
imp 10494 89
all 10495
imp 10496 89
imp 10497 89
all 10498
imp 10499 89
imp 8170 10500
imp 8340 10501
imp 6888 10502
imp 6881 10503
imp 6433 6938
imp 326 10505
all 10506
* 760 5
s 8428
= 10508 10509
imp 10510 89
all 10511
imp 10512 89
imp 10513 89
all 10514
imp 10515 89
imp 234 10516
imp 7019 10517
imp 10507 10518
imp 6934 10519
all 10520
= 313 597
imp 10522 89
all 10523
imp 10524 89
= 59 765
imp 10526 89
all 10527
imp 10528 89
imp 445 10529
imp 326 10530
all 10531
* 793 5
* 6132 1
s 10534
= 10533 10535
imp 10536 89
all 10537
imp 10538 89
imp 10539 89
all 10540
imp 10541 89
imp 234 10542
imp 457 10543
imp 10532 10544
imp 10525 10545
all 10546
all 10547
spec 478 112 1621
spec 10548 17 10549
spec 10521 17 10550
spec 10504 5 10551
mp 441 10552 1621
mp 453 10553 1621
spec 92 17 1621
mp 10492 10554 10555
mp 815 10556 1621
= 7 638
imp 10558 89
all 10559
imp 10560 89
* 8533 17
s 10562
= 8565 10563
imp 10564 89
all 10565
imp 10566 89
imp 10561 10567
all 10568
imp 10569 89
all 10570
imp 10571 89
= 7 848
imp 10573 89
all 10574
imp 10575 89
* 7159 1
* 7190 17
s 10578
= 10577 10579
imp 10580 89
all 10581
imp 10582 89
imp 10576 10583
all 10584
imp 10585 89
all 10586
imp 10587 89
* 127 10563
+ 10589 17
* 8533 10590
s 10591
= 8565 10592
imp 10593 89
all 10594
imp 10595 89
imp 10561 10596
all 10597
* 17 8392
+ 10599 1
spec 10586 10600 1621
* 793 1
= 10602 5
imp 10603 89
all 10604
imp 10605 89
s 8638
* 8238 10607
* 112 10607
+ 10609 5
* 6890 10610
s 10611
= 1 10592
* 8533 1
s 10614
* 127 10615
+ 10616 1
* 8533 10617
s 10618
* 8535 10615
= 10619 10620
* 7190 1
s 10622
* 5 10623
+ 10624 1
* 7190 10625
s 10626
* 7190 5
s 10628
* 10629 10623
= 10627 10630
all 10631
spec 489 6890 1621
spec 10632 112 10633
spec 10621 5 10634
refl 10612
law 10636
subst 10613 10612 10608 10635 10637
= 1 127
imp 10639 89
* 8535 10563
= 8565 10641
imp 10642 89
all 10643
imp 10644 89
* 7190 446
s 10646
= 10602 10647
imp 10648 89
all 10649
imp 10650 89
* 10647 5
= 10602 10652
imp 10653 89
all 10654
imp 10655 89
imp 10651 10656
= 8485 17
imp 10658 89
all 10659
imp 10660 89
= 8485 69
imp 10662 89
all 10663
imp 10664 89
imp 10661 10665
all 10666
* 193 590
s 10668
spec 346 10669 1621
spec 10667 8238 10670
spec 10657 10607 10671
= 7 446
imp 10673 89
all 10674
imp 10675 89
= 10577 10647
imp 10677 89
all 10678
imp 10679 89
imp 8562 10680
spec 10681 1 1621
spec 210 1 1621
spec 209 127 10683
spec 349 1 1621
spec 348 127 10685
mp 10561 10686 1621
mp 2124 10684 10687
mp 10640 10688 1621
mp 10676 10682 10689
mp 8569 10672 10690
mp 10645 1621 10691
intro 10692
* 7190 112
s 10694
* 10647 10695
= 10577 10696
imp 10697 89
all 10698
imp 10699 89
subst 3405 1 127 1621 3531
* 848 765
s 10702
* 10703 1
= 10704 5
imp 10705 89
all 10706
imp 10707 89
* 10607 8238
= 1 10641
* 8535 1
* 1 8535
= 10711 10712
spec 66 8238 1621
spec 10713 10607 10714
refl 10608
law 10716
subst 10710 10608 10709 10715 10717
* 6102 1
= 10719 10563
imp 10720 89
all 10721
imp 10722 89
= 10704 10695
imp 10724 89
all 10725
imp 10726 89
* 10695 5
= 10704 10728
imp 10729 89
all 10730
imp 10731 89
imp 10727 10732
* 1022 798
s 10734
* 10735 1
= 10736 17
imp 10737 89
all 10738
imp 10739 89
= 10736 69
imp 10741 89
all 10742
imp 10743 89
imp 10740 10744
all 10745
spec 346 6073 1621
spec 10746 10607 10747
spec 10733 8238 10748
* 6073 17
= 10750 10607
spec 10721 17 1621
mp 10751 10752 1621
intro 10753
mp 10723 10749 10754
subst 10708 10709 10608 10718 10755
subst 10700 127 1 10701 10756
mp 10645 1621 10757
intro 10758
mp 10640 10693 10759
intro 10760
dne 10761
subst 10606 10608 10612 10638 10762
intro 10763
gen 10764
mp 10598 10601 10765
intro 10766
mp 10588 1621 10767
intro 10768
gen 10769
mp 10485 1621 10770
intro 10771
dne 10772
mp 10572 1621 10773
intro 10774
gen 10775
mp 10488 10557 10776
intro 10777
dne 10778
mp 10481 1621 10779
intro 10780
gen 10781
mp 10403 10466 10782
intro 10783
dne 10784
intro 10785
intro 10786
gen 10787
mp 10418 10462 10788
mp 10406 10410 10789
intro 10790
intro 10791
gen 10792
gen 10793
mp 521 10399 10794
intro 10795
s 148
* 17 10797
+ 10798 5
* 112 10799
s 10800
= 10801 1
* 17 17
* 5 10803
* 1 10804
+ 1624 2292
+ 10805 10806
+ 51 10807
s 430
* 10809 10797
= 1 10810
= 10810 1
+ 51 2292
+ 51 1624
* 10813 10814
+ 51 2294
+ 51 9448
* 10816 10817
= 10818 1
+ 10805 2292
+ 10814 10820
* 5 9452
+ 10822 2294
+ 10817 10823
= 10824 1
+ 1624 10820
+ 51 10826
+ 9448 10823
+ 51 10828
= 10829 313
+ 10822 1
+ 9448 10831
+ 9448 1
+ 10822 10833
= 10832 10834
+ 9471 8
+ 9471 1
+ 5 10837
= 10836 10838
all 10839
spec 34 1624 1621
spec 10840 10805 10841
spec 10835 2292 10842
refl 10827
law 10844
subst 10830 10826 10807 10843 10845
+ 10817 1
+ 51 10833
= 10847 10848
+ 8981 1
= 10850 10304
all 10851
spec 23 51 1621
spec 10852 1624 10853
spec 10849 10820 10854
subst 10825 10827 10808 10846 10855
* 51 10814
* 2292 10814
+ 10857 10858
* 51 10817
* 2294 10817
+ 10860 10861
= 10862 1
+ 10814 10858
+ 10817 10861
= 10865 10847
= 10861 1
+ 2292 10805
+ 2294 1
+ 1 2294
= 10869 10870
spec 15 2292 1621
spec 10871 10805 10872
* 2292 1624
+ 9768 10874
* 2294 51
* 2294 9448
+ 10876 10877
= 10878 1
+ 2292 10874
+ 2294 10877
= 10881 10869
= 10877 1
* 1 10803
* 5 10884
* 5 9451
* 17 10886
= 10887 1
* 64 10803
spec 9777 10803 9778
* 59 10803
* 69 9451
* 1 9451
= 10892 10893
= 70 1624
spec 66 5 1621
spec 10895 1 10896
refl 10891
law 10898
subst 10894 59 64 10897 10899
= 1 10892
spec 2318 1 2319
spec 84 10803 10902
subst 10901 10891 10885 10903 10899
subst 10888 10891 10889 10900 10904
subst 10888 10889 10805 10890 10905
* 17 1624
* 5 10907
* 112 9448
* 17 10909
= 10910 70
= 10909 1
* 1624 17
* 9448 1
* 5 335
= 10914 10915
spec 85 17 9318
spec 10916 17 10917
* 70 17
* 148 112
= 10920 2326
spec 2349 1 2350
refl 10919
law 10923
subst 10921 70 1624 10922 10924
= 1 10920
spec 9707 1 9708
spec 2317 17 10927
subst 10926 10919 10907 10928 10924
subst 10912 10919 10913 10925 10929
subst 10912 10913 10884 10918 10930
refl 10908
law 10932
subst 10911 10907 10884 10931 10933
spec 2360 1624 2361
subst 10883 10908 10885 10934 10935
subst 10883 10885 10805 10906 10936
refl 10880
law 10938
subst 10882 10874 10805 10937 10939
+ 1 10877
= 10878 10941
spec 53 2292 1621
refl 10875
law 10944
subst 10942 9768 2292 10943 10945
subst 10879 10880 10868 10940 10946
* 2294 313
+ 10876 2358
= 10948 10949
* 9473 8
* 9473 5
+ 10952 9701
= 10951 10953
all 10954
spec 74 2292 1621
spec 10955 51 10956
spec 10950 1624 10957
subst 10867 10875 10868 10947 10958
subst 10867 10868 10820 10873 10959
refl 10864
law 10961
subst 10866 10858 10820 10960 10962
+ 1 10861
= 10862 10964
= 10860 1
* 51 51
* 51 1624
+ 10967 10968
* 51 9448
+ 10967 10970
= 10971 1
+ 51 10968
+ 51 10970
= 10974 313
spec 56 1624 1621
refl 10973
law 10977
subst 10975 10968 1624 10976 10978
+ 1 10970
= 10971 10980
spec 56 51 1621
refl 10969
law 10983
subst 10981 10967 51 10982 10984
subst 10972 10973 10814 10979 10985
* 51 313
+ 10967 55
= 10987 10988
spec 10273 51 10274
spec 10989 1624 10990
subst 10966 10969 10814 10986 10991
refl 10859
law 10993
subst 10965 10857 10814 10992 10994
subst 10863 10864 10821 10963 10995
* 10816 1
+ 55 2358
= 10997 10998
spec 8985 2292 8986
spec 10999 10814 11000
subst 10819 10859 10821 10996 11001
subst 10819 10821 10808 10856 11002
* 10813 480
* 10816 10797
= 11005 10997
= 10797 1
+ 1624 51
+ 1 9448
= 10833 11009
spec 15 1624 1621
spec 11010 51 11011
s 1624
+ 9448 51
= 1 11014
= 11014 1
+ 1624 0
s 11017
+ 9448 0
s 11019
= 11020 193
add0 1624
law 11022
refl 11018
law 11024
subst 11021 11017 1624 11023 11025
addS 1624 0
law 11027
subst 11016 11018 11013 11026 11028
refl 11008
law 11030
subst 11015 11008 11013 11029 11031
= 10797 193
refl 480
law 11034
subst 11033 70 1624 10922 11035
subst 11007 11013 11008 11032 11036
subst 11007 11008 10814 11012 11037
refl 11004
law 11039
subst 11006 480 10814 11038 11040
* 1 10797
= 10810 11042
= 10809 1
+ 2292 51
spec 10871 51 10872
s 2292
+ 2294 51
= 1 11048
= 11048 1
+ 2292 0
s 11051
+ 2294 0
s 11053
= 11054 193
add0 2292
law 11056
refl 11052
law 11058
subst 11055 11051 2292 11057 11059
addS 2292 0
law 11061
subst 11050 11052 11047 11060 11062
refl 11045
law 11064
subst 11049 11045 11047 11063 11065
= 10809 193
refl 485
law 11068
subst 11067 69 2292 2351 11069
subst 11044 11047 11045 11066 11070
subst 11044 11045 10813 11046 11071
refl 486
law 11073
subst 11043 485 10813 11072 11074
subst 10812 11004 10815 11041 11075
subst 10812 10815 10808 11003 11076
subst 10811 486 10808 11077 11074
+ 10807 51
+ 9448 2294
+ 10822 11080
+ 11081 51
= 11082 1
+ 51 10806
+ 10805 11084
+ 10822 313
+ 51 10831
= 11086 11087
* 17 9476
+ 11089 8
+ 11089 1
+ 5 11091
= 11090 11092
all 11093
spec 34 10805 1621
spec 11094 51 11095
spec 11088 10806 11096
+ 10806 51
+ 10805 11098
+ 11080 51
+ 10822 11100
= 11101 10831
= 11100 1
+ 1624 10813
+ 9448 313
= 11105 10848
spec 10840 51 10841
spec 11106 2292 11107
+ 1624 11045
+ 9448 11048
= 11110 10833
refl 11109
law 11112
subst 11111 11045 10813 11046 11113
+ 11080 1
+ 9448 10869
= 11115 11116
+ 9471 5
+ 11118 1
= 11119 10836
all 11120
spec 23 1624 1621
spec 11121 2292 11122
spec 11117 51 11123
subst 11103 11109 11104 11114 11124
subst 11103 11104 11084 11108 11125
refl 11099
law 11127
subst 11102 11098 11084 11126 11128
+ 11081 1
+ 10822 11115
= 11130 11131
+ 11089 5
+ 11133 1
= 11134 11090
all 11135
spec 23 10805 1621
spec 11136 10806 11137
spec 11132 51 11138
subst 11083 11099 11085 11129 11139
subst 11083 11085 10808 11097 11140
s 10807
= 1 11082
+ 10807 0
s 11144
+ 11081 0
s 11146
= 11147 193
add0 10807
law 11149
refl 11145
law 11151
subst 11148 11144 10807 11150 11152
addS 10807 0
law 11154
subst 11083 11145 11142 11153 11155
refl 11079
law 11157
subst 11143 11079 11142 11156 11158
= 10801 193
= 10800 1
* 1 2292
+ 11162 5
+ 1 11163
* 17 11164
* 5 2294
+ 11166 17
+ 5 11167
* 112 11168
= 11169 1
* 17 11163
+ 70 11171
* 112 11167
+ 148 11173
= 11174 1
+ 1624 11171
+ 9448 11173
= 11177 10833
= 11173 1
* 17 11162
+ 11180 69
* 112 11166
+ 11182 430
= 11183 1
+ 10805 69
+ 10822 430
= 11186 10831
refl 11185
law 11188
subst 11187 69 2292 2351 11189
+ 1 430
= 11183 11191
= 11182 1
* 17 2292
* 1 11194
* 5 10162
= 11196 59
= 10162 1
* 2292 17
spec 2360 17 2361
* 69 17
= 10168 2326
refl 11201
law 11203
subst 11202 69 2292 2351 11204
= 1 10168
* 430 1
* 112 70
= 11207 11208
spec 9707 5 9708
spec 11209 17 11210
subst 11206 11201 11194 11211 11204
subst 11198 11201 11199 11205 11212
subst 11198 11199 10804 11200 11213
refl 11195
law 11215
subst 11197 11194 10804 11214 11216
* 1624 2292
spec 10916 2292 10917
* 70 2292
* 148 2294
= 11221 9450
refl 11220
law 11223
subst 11222 70 1624 10922 11224
= 1 11221
spec 2317 2292 10927
subst 11226 11220 11180 11227 11224
subst 11193 11220 11218 11225 11228
subst 11193 11218 11195 11219 11229
subst 11193 11195 10805 11217 11230
refl 11181
law 11232
subst 11192 11180 10805 11231 11233
subst 11184 11185 10820 11190 11234
+ 11166 1
* 112 11236
+ 11182 335
= 11237 11238
spec 9674 11162 9675
spec 11239 5 11240
subst 11179 11181 10820 11235 11241
refl 11176
law 11243
subst 11178 11171 10820 11242 11244
+ 1 11173
= 11174 11246
refl 11172
law 11248
subst 11247 70 1624 10922 11249
subst 11175 11176 10826 11245 11250
spec 9674 1 9675
spec 8829 11163 11252
subst 11170 11172 10826 11251 11253
subst 11170 10826 10807 10843 11254
= 10800 335
= 10799 1
+ 11163 1
+ 11167 5
= 11259 1
+ 11162 13
+ 11166 8
+ 5 11236
= 11262 11263
* 17 9473
+ 11265 8
+ 11265 1
+ 5 11267
= 11266 11268
all 11269
spec 34 11162 1621
spec 11270 1 11271
spec 11264 5 11272
+ 11162 8
+ 11166 18
= 11275 11236
refl 11274
law 11277
subst 11276 8 13 9029 11278
+ 11167 1
+ 11166 25
= 11280 11281
+ 11265 5
+ 11283 1
= 11284 11266
all 11285
spec 23 11162 1621
spec 11286 5 11287
spec 11282 1 11288
subst 11260 11274 11261 11279 11289
subst 11260 11261 11164 11273 11290
= 10799 13
= 10798 1
* 5 10814
* 17 10817
= 11295 1
+ 5 11162
spec 8148 11162 8149
* 5 1624
+ 8813 11299
* 17 9448
+ 8816 11301
= 11302 1
+ 5 11299
+ 17 11301
= 11305 25
= 11301 1
* 64 17
spec 9777 17 9778
* 59 17
* 69 112
= 11311 2326
refl 11310
law 11313
subst 11312 59 64 10897 11314
= 1 11311
spec 84 17 10902
subst 11316 11310 11299 11317 11314
subst 11307 11310 11308 11315 11318
subst 11307 11308 11162 11309 11319
refl 11304
law 11321
subst 11306 11299 11162 11320 11322
+ 1 11301
= 11302 11324
refl 11300
law 11326
subst 11325 8813 5 8839 11327
subst 11303 11304 11297 11323 11328
spec 8846 1624 8847
subst 11296 11300 11297 11329 11330
subst 11296 11297 11163 11298 11331
= 10798 70
refl 481
law 11334
subst 11333 480 10814 11038 11335
subst 11293 11294 11163 11332 11336
refl 482
law 11338
subst 11292 481 11163 11337 11339
subst 11257 11258 11164 11291 11340
refl 483
law 11342
subst 11256 482 11164 11341 11343
subst 11161 11165 10807 11255 11344
refl 484
law 11346
subst 11160 483 10807 11345 11347
subst 10802 11142 11079 11159 11348
subst 10802 11079 10808 11141 11349
subst 10802 10808 486 11078 11350
gen 11351
gen 11352
gen 11353
mp 490 10796 11354
intro 11355
* 5448 5
* 6073 1
s 11358
= 11357 11359
imp 11360 89
all 11361
imp 11362 89
imp 11363 89
all 11364
imp 11365 89
= 58 446
imp 11367 89
all 11368
spec 6887 193 1621
spec 317 1 1621
mp 317 11370 11371
imp 710 186
imp 6734 11373
spec 10447 17 10448
spec 11374 112 11375
+ 193 5
= 11377 17
spec 499 5 1621
+ 6 17
= 11380 1
+ 51 13
+ 168 5
= 1 11383
= 11383 1
+ 51 17
+ 11386 5
= 11387 1
+ 51 18
= 11389 313
refl 10304
law 11391
subst 11390 8 13 9029 11392
+ 11386 1
+ 51 25
= 11394 11395
spec 10852 5 10853
spec 11396 1 11397
subst 11388 10304 11382 11393 11398
= 11383 13
= 168 1
+ 5 51
spec 8148 51 8149
+ 17 51
= 1 11404
= 11404 1
+ 5 0
s 11407
+ 17 0
s 11409
= 11410 193
add0 5
law 11412
refl 11408
law 11414
subst 11411 11407 5 11413 11415
addS 5 0
law 11417
subst 11406 11408 6 11416 11418
refl 11402
law 11420
subst 11405 11402 6 11419 11421
subst 11401 11402 8981 11403 11422
refl 7
law 11424
subst 11400 6 8981 11423 11425
subst 11385 10850 11382 11399 11426
subst 11384 7 11382 11427 11425
+ 313 5
spec 10852 1 10853
spec 10851 5 11430
= 11380 42
= 6 1
+ 1 51
spec 15 1 1621
spec 14 51 11435
= 1 11402
= 11402 1
+ 1 0
s 11439
= 11408 193
add0 1
law 11442
refl 11440
law 11444
subst 11441 11439 1 11443 11445
addS 1 0
law 11447
subst 11438 11440 193 11446 11448
refl 11434
law 11450
subst 11437 11434 193 11449 11451
subst 11433 11434 313 11436 11452
refl 11377
law 11454
subst 11432 193 313 11453 11455
subst 11381 11429 11382 11431 11456
subst 11381 11382 7 11428 11457
subst 11381 7 17 1621 11458
mp 11378 11379 11459
intro 11460
mp 501 11376 11461
mp 1311 11462 1621
mp 8170 11372 11463
* 7041 5
s 10719
= 11465 11466
imp 11467 89
all 11468
imp 11469 89
imp 11470 89
all 11471
imp 11472 89
* 5448 1
* 5447 5447
* 5447 11475
s 11476
= 11474 11477
imp 11478 89
all 11479
= 313 5447
imp 11481 89
all 11482
imp 11483 89
spec 428 458 1621
spec 4397 446 4398
mp 4387 11486 4400
mp 6934 11487 1621
mp 11484 11485 11488
* 638 765
s 11490
* 11491 5
s 10704
= 11492 11493
imp 11494 89
all 11495
imp 11496 89
imp 11497 89
all 11498
imp 11499 89
* 636 17
* 636 7040
* 11501 11502
+ 11503 5
* 7041 11504
= 11505 11466
imp 11506 89
all 11507
imp 11508 89
* 380 5447
* 3873 11510
+ 11511 1
spec 11498 11512 1621
* 5448 11512
* 6073 11511
s 11515
= 11514 11516
spec 11507 11511 1621
= 11505 1
* 5448 11511
+ 11520 11474
* 7041 11503
+ 11522 11465
= 11523 1
+ 11520 11477
* 7040 7040
* 7040 11526
s 11527
+ 11522 11528
= 11529 1
* 591 11511
s 11531
+ 11520 11532
* 6011 11503
s 11534
+ 11522 11535
= 11536 1
+ 5448 591
* 11538 11511
s 11539
+ 7041 6011
* 11541 11503
s 11542
* 1 11503
s 11544
= 11543 11545
= 1 6102
= 6102 1
+ 380 168
* 11549 590
s 11550
+ 636 380
* 11552 597
s 11553
= 11554 1
+ 5447 591
s 11556
= 1 11541
+ 7041 1
+ 7040 1
s 11560
= 11559 11561
spec 11 5447 1621
spec 11562 591 11563
refl 11538
law 11565
subst 11558 11538 11557 11564 11566
= 11554 193
* 11552 1
+ 646 385
= 11569 11570
+ 638 5
* 11572 1
+ 4258 59
= 11573 11574
all 11575
spec 80 380 1621
spec 11576 168 11577
spec 11571 590 11578
refl 11551
law 11580
subst 11568 11550 11556 11579 11581
subst 11555 11557 11538 11567 11582
s 3310
= 6102 11584
+ 380 17
s 11586
= 1 11552
addS 380 17
law 11589
refl 11549
law 11591
subst 11588 11549 11587 11590 11592
= 638 193
+ 636 112
= 1 11595
refl 11586
law 11597
subst 11596 11586 127 1621 11598
refl 636
law 11600
subst 11594 127 11586 11599 11601
subst 8992 11587 11549 11593 11602
refl 6073
law 11604
subst 11585 636 11549 11603 11605
subst 11548 11551 11538 11583 11606
subst 11547 6073 11538 11607 11605
refl 11540
law 11609
subst 11546 11538 6073 11608 11610
+ 11520 11531
s 11612
+ 11522 11534
s 11614
= 11615 193
= 1 11542
* 11541 1
* 7041 1
* 6011 1
+ 11619 11620
= 11618 11621
+ 11491 5
* 11623 1
* 11491 1
+ 11625 59
= 11624 11626
all 11627
spec 80 5448 1621
spec 11628 591 11629
spec 11622 11511 11630
refl 11539
law 11632
subst 11617 11539 11612 11631 11633
refl 11613
law 11635
subst 11616 11612 11539 11634 11636
addS 11520 11531
law 11638
subst 11537 11613 11540 11637 11639
subst 11537 11540 11516 11611 11640
+ 11522 193
= 11529 11642
= 1 11534
= 11534 1
* 168 3873
* 590 11510
* 11646 11647
* 597 11502
* 1 11649
= 11650 11527
* 380 11501
= 1 11652
= 11652 1
* 380 278
* 636 5199
= 11656 646
refl 11655
law 11658
subst 11657 278 590 1621 11659
+ 11166 9448
+ 2292 11661
+ 5 11662
= 1 11656
= 11656 1
+ 5 2292
* 9615 11666
* 8962 9454
= 11668 1
+ 11666 11661
+ 9454 1
+ 17 10869
= 11671 11672
spec 8720 2292 8721
spec 11673 11661 11674
* 51 11666
* 112 11666
+ 11676 11677
* 51 9454
* 127 9454
+ 11679 11680
= 11681 1
+ 11666 11677
+ 9454 11680
= 11684 11671
= 11680 1
+ 9448 11166
+ 1 9471
= 10837 11688
spec 15 9448 1621
spec 11689 11166 11690
* 112 2292
+ 148 11692
* 127 2294
+ 146 11694
= 11695 1
+ 9448 11692
+ 9471 11694
= 11698 10837
= 11694 1
* 5 430
* 17 3576
= 11702 70
refl 11701
law 11704
subst 11703 430 2294 9868 11705
* 9448 17
* 9471 1
* 17 9321
= 11708 11709
spec 2318 112 2319
spec 11710 17 11711
* 148 17
* 146 112
= 11714 2326
refl 11713
law 11716
subst 11715 148 9448 10203 11717
= 1 11714
* 146 1
* 127 70
= 11720 11721
spec 10178 5 10179
spec 11722 17 11723
subst 11719 11713 11692 11724 11717
subst 11700 11713 11707 11718 11725
subst 11700 11707 11701 11712 11726
subst 11700 11701 11166 11706 11727
refl 11697
law 11729
subst 11699 11692 11166 11728 11730
+ 1 11694
= 11695 11732
refl 11693
law 11734
subst 11733 148 9448 10203 11735
subst 11696 11697 11687 11731 11736
* 127 25
+ 146 9321
= 11738 11739
* 446 8
+ 2322 8978
= 11741 11742
all 11743
spec 74 112 1621
spec 11744 5 11745
spec 11740 2292 11746
subst 11686 11693 11687 11737 11747
subst 11686 11687 11661 11691 11748
refl 11683
law 11750
subst 11685 11677 11661 11749 11751
+ 1 11680
= 11681 11753
= 11679 1
* 51 2292
+ 244 11756
+ 4531 10248
= 11758 1
+ 5 11756
+ 17 10248
= 11761 25
spec 56 2292 1621
refl 11760
law 11764
subst 11762 11756 2292 11763 11765
+ 1 10248
= 11758 11767
refl 11757
law 11769
subst 11768 244 5 10262 11770
subst 11759 11760 11666 11766 11771
spec 10269 2292 10275
subst 11755 11757 11666 11772 11773
refl 11678
law 11775
subst 11754 11676 11666 11774 11776
subst 11682 11683 11670 11752 11777
spec 10370 11666 10371
subst 11669 11678 11670 11778 11779
subst 11669 11670 11663 11675 11780
* 9615 278
* 8962 5199
= 11783 10368
= 5199 1
* 11386 5
* 9615 17
= 11787 1
+ 244 69
+ 4531 430
= 11790 1
+ 5 69
+ 17 430
= 11793 25
refl 11792
law 11795
subst 11794 69 2292 2351 11796
= 11790 11191
refl 11789
law 11799
subst 11798 244 5 10262 11800
subst 11791 11792 11666 11797 11801
= 10349 10352
spec 8985 17 8986
spec 11803 5 11804
subst 11788 11789 11666 11802 11805
= 5199 1624
= 380 1
spec 6549 51 6550
= 1 9822
= 9822 1
= 9827 193
add0 17
law 11813
refl 11410
law 11815
subst 11812 11409 17 11814 11816
addS 17 0
law 11818
subst 11811 11410 168 11817 11819
refl 11404
law 11821
subst 11810 11404 168 11820 11822
subst 11808 11404 11386 11809 11823
refl 278
law 11825
subst 11807 168 11386 11824 11826
subst 11785 11786 11666 11806 11827
refl 11782
law 11829
subst 11784 278 11666 11828 11830
* 1 5199
= 11656 11832
subst 11833 380 9615 9840 11659
subst 11665 11782 11667 11831 11834
subst 11665 11667 11663 11781 11835
subst 11664 11655 11663 11836 11659
+ 5 9448
* 11386 11838
+ 17 9471
* 9615 11840
= 11841 1
+ 2292 11166
+ 11838 11843
+ 2294 11265
+ 11840 11845
= 11846 1
+ 9448 11843
+ 5 11848
+ 9471 11845
+ 17 11850
= 11851 25
= 11850 1
+ 2292 11687
+ 9471 11265
+ 2294 11855
= 11856 10869
refl 11854
law 11858
subst 11857 11687 11661 11691 11859
+ 9471 10869
+ 2294 10837
= 11861 11862
+ 9586 8
+ 9586 1
+ 5 11865
= 11864 11866
all 11867
spec 34 9448 1621
spec 11868 2292 11869
spec 11863 11166 11870
subst 11853 11854 11662 11860 11871
refl 11849
law 11873
subst 11852 11848 11662 11872 11874
+ 11840 1
+ 17 10837
= 11876 11877
spec 8720 9448 8721
spec 11878 11843 11879
subst 11847 11849 11663 11875 11880
* 51 11838
* 17 11838
+ 11882 11883
* 51 11840
* 112 11840
+ 11885 11886
= 11887 1
+ 11838 11883
+ 11840 11886
= 11890 11876
= 11886 1
+ 69 11301
* 112 9471
+ 430 11894
= 11895 1
+ 2292 11301
+ 2294 11894
= 11898 10869
= 11894 1
* 2292 112
spec 2360 112 2361
* 430 127
= 11903 9313
refl 11311
law 11905
subst 11904 69 2292 2351 11906
= 1 11903
spec 11209 112 11210
subst 11908 11311 11301 11909 11906
subst 11900 11311 11901 11907 11910
subst 11900 11901 11166 11902 11911
refl 11897
law 11913
subst 11899 11301 11166 11912 11914
+ 1 11894
= 11895 11916
refl 11893
law 11918
subst 11917 69 2292 2351 11919
subst 11896 11897 11843 11915 11920
* 112 25
+ 430 335
= 11922 11923
spec 9674 5 9675
spec 11924 9448 11925
subst 11892 11893 11843 11921 11926
refl 11889
law 11928
subst 11891 11883 11843 11927 11929
+ 1 11886
= 11887 11931
= 11885 1
+ 244 10970
* 51 9471
+ 4531 11935
= 11936 1
+ 5 10970
+ 17 11935
= 11939 25
spec 56 9448 1621
refl 11938
law 11942
subst 11940 10970 9448 11941 11943
+ 1 11935
= 11936 11945
refl 11934
law 11947
subst 11946 244 5 10262 11948
subst 11937 11938 11838 11944 11949
spec 10269 9448 10275
subst 11933 11934 11838 11950 11951
refl 11884
law 11953
subst 11932 11882 11838 11952 11954
subst 11888 11889 11844 11930 11955
spec 11803 11838 11804
subst 11842 11884 11844 11956 11957
subst 11842 11844 11663 11881 11958
* 11386 3873
* 9615 11501
= 11961 10349
= 11501 1
* 9615 5
* 8962 17
= 11965 1
+ 244 148
+ 4531 146
= 11968 1
+ 5 148
+ 17 146
= 11971 25
refl 11970
law 11973
subst 11972 148 9448 10203 11974
+ 1 146
= 11968 11976
refl 11967
law 11978
subst 11977 244 5 10262 11979
subst 11969 11970 11838 11975 11980
spec 10370 5 10371
subst 11966 11967 11838 11981 11982
= 11501 1624
refl 3873
law 11985
subst 11984 380 9615 9840 11986
subst 11963 11964 11838 11983 11987
refl 11960
law 11989
subst 11962 3873 11838 11988 11990
* 1 11501
= 11652 11992
refl 11646
law 11994
subst 11993 168 11386 11824 11995
subst 11654 11960 11839 11991 11996
subst 11654 11839 11663 11959 11997
subst 11654 11663 11655 11837 11998
subst 11654 11655 5447 11660 11999
subst 11653 11646 5447 12000 11995
* 7040 1
= 12002 11527
= 1 11649
= 11649 1
* 590 380
* 12006 5447
* 597 636
* 12008 7040
* 1 7040
= 12009 12010
spec 3324 380 3325
refl 12007
law 12013
subst 12011 12006 5447 12012 12014
= 1 12009
* 12008 1
* 597 646
= 12017 12018
spec 3355 380 3356
spec 12019 5447 12020
subst 12016 12007 11647 12021 12014
subst 12005 12007 11475 12015 12022
refl 11647
law 12024
subst 12004 11647 11475 12023 12025
refl 11476
law 12027
subst 12003 11475 11647 12026 12028
subst 11651 5447 11646 12001 12029
* 11501 1
* 6011 12031
* 11652 2274
= 12032 12033
* 6057 59
* 765 1
* 643 12036
= 12035 12037
all 12038
* 4270 59
* 952 70
= 12040 12041
all 12042
all 12043
spec 436 168 1621
spec 12044 590 12045
spec 12039 3873 12046
spec 12034 11510 12047
subst 11645 11648 11476 12030 12048
refl 11531
law 12050
subst 11644 11531 11476 12049 12051
refl 11525
law 12053
subst 11643 11476 11531 12052 12054
subst 11530 11533 11516 11641 12055
+ 11522 1
= 11523 12057
refl 11521
law 12059
subst 12058 11474 11477 1621 12060
subst 11524 11525 11516 12056 12061
+ 11503 1
* 7041 12063
+ 11522 11619
= 12064 12065
* 11491 8
+ 11492 11625
= 12067 12068
all 12069
spec 74 5448 1621
spec 12070 11511 12071
spec 12066 1 12072
subst 11519 11521 11516 12062 12073
mp 11517 11518 12074
intro 12075
mp 11509 11513 12076
intro 12077
mp 11500 1621 12078
intro 12079
gen 12080
mp 11480 11489 12081
intro 12082
dne 12083
mp 11473 1621 12084
intro 12085
gen 12086
mp 11369 11464 12087
intro 12088
dne 12089
mp 11366 1621 12090
intro 12091
gen 12092
mp 233 1621 12093
intro 12094
dne 12095
intro 12096
intro 12097
intro 12098
intro 12099
gen 12100
gen 12101
gen 12102
gen 12103
mp 479 11356 12104
intro 12105
* 3576 69
= 12107 1
* 112 83
* 112 69
* 127 12110
= 12111 1
* 112 9776
* 146 148
= 1 12114
spec 11722 70 11723
refl 432
law 12117
subst 12115 432 12113 12116 12118
= 12111 9321
= 12110 1
* 17 148
= 1 12122
= 12122 1
= 12122 70
refl 9776
law 12126
subst 12125 70 1624 10922 12127
subst 12124 11299 11162 11320 12128
subst 12123 9776 11162 12129 12127
* 17 64
= 11692 1
* 1 69
= 11701 59
refl 12133
law 12135
subst 12134 69 2292 2351 12136
* 1624 5
spec 10916 5 10917
* 70 5
= 11713 1624
refl 12140
law 12142
subst 12141 70 1624 10922 12143
= 1 11713
spec 2317 5 10927
subst 12145 12140 12131 12146 12143
subst 12132 12140 12138 12144 12147
subst 12132 12138 12133 12139 12148
subst 12132 12133 11162 12137 12149
= 12110 335
refl 83
law 12152
subst 12151 59 64 10897 12153
subst 12121 12131 11162 12150 12154
subst 12121 11162 9776 12130 12155
refl 12109
law 12157
subst 12120 83 9776 12156 12158
subst 12112 12113 432 12119 12159
spec 10177 59 10180
subst 12108 12109 432 12160 12161
gen 12162
gen 12163
gen 12164
gen 12165
mp 437 12106 12166
intro 12167
spec 419 1 1621
mp 326 12169 1621
* 17 10803
s 12171
= 979 12172
imp 12173 89
all 12174
imp 12175 89
s 59
* 6 12177
= 12178 423
spec 12174 12177 1621
s 64
* 193 12181
* 1 1
* 1 12183
s 12184
= 12182 12185
subst 1631 5 193 1621 2015
* 6 5
s 12188
* 5692 12189
= 12190 1
+ 12183 12184
+ 12183 12192
+ 12183 12193
+ 1 12194
+ 1 12195
+ 1 12196
+ 51 12197
+ 51 12198
* 193 193
* 193 12200
s 12201
* 6 6
* 6 12203
s 12204
= 1 12205
= 12205 1
+ 12198 51
+ 421 422
+ 421 12209
+ 421 12210
+ 5 12211
+ 5 12212
+ 5 12213
+ 51 12214
+ 12215 51
= 12216 1
+ 12197 51
+ 51 12218
+ 12214 51
+ 51 12220
= 12221 313
= 12220 1
+ 51 12196
+ 1 12224
spec 10305 12196 10307
+ 12196 51
+ 1 12227
+ 12213 51
+ 5 12229
= 12230 8
= 12229 1
+ 51 12195
+ 1 12233
spec 10305 12195 10307
+ 12195 51
+ 1 12236
+ 12212 51
+ 5 12238
= 12239 8
= 12238 1
+ 51 12194
+ 1 12242
spec 10305 12194 10307
+ 12194 51
+ 1 12245
+ 12211 51
+ 5 12247
= 12248 8
= 12247 1
+ 51 12193
+ 12183 12251
+ 421 313
+ 421 1
+ 51 12254
= 12253 12255
+ 10803 8
+ 10803 1
+ 5 12258
= 12257 12259
all 12260
spec 34 12183 1621
spec 12261 51 12262
spec 12256 12193 12263
+ 12193 51
+ 12183 12265
+ 12210 51
+ 421 12267
= 12268 12254
= 12267 1
+ 51 12192
+ 12183 12271
spec 12256 12192 12263
+ 12192 51
+ 12183 12274
+ 12209 51
+ 421 12276
= 12277 12254
= 12276 1
+ 51 12184
+ 12183 12280
spec 12256 12184 12263
+ 12184 51
+ 12183 12283
+ 422 51
+ 421 12285
= 12286 12254
+ 422 1
+ 1 422
= 12288 12289
spec 15 12184 1621
spec 12290 51 12291
refl 12284
law 12293
subst 12287 12283 12280 12292 12294
+ 12209 1
+ 421 12288
= 12296 12297
+ 10803 5
+ 12299 1
= 12300 12257
all 12301
spec 23 12183 1621
spec 12302 12184 12303
spec 12298 51 12304
subst 12279 12284 12281 12295 12305
subst 12279 12281 12271 12282 12306
refl 12275
law 12308
subst 12278 12274 12271 12307 12309
+ 12210 1
+ 421 12296
= 12311 12312
spec 12302 12192 12303
spec 12313 51 12314
subst 12270 12275 12272 12310 12315
subst 12270 12272 12251 12273 12316
refl 12266
law 12318
subst 12269 12265 12251 12317 12319
+ 12211 1
+ 421 12311
= 12321 12322
spec 12302 12193 12303
spec 12323 51 12324
subst 12250 12266 12252 12320 12325
subst 12250 12252 12242 12264 12326
refl 12246
law 12328
subst 12249 12245 12242 12327 12329
+ 12212 1
+ 5 12321
= 12331 12332
spec 22 12194 8762
spec 12333 51 12334
subst 12241 12246 12243 12330 12335
subst 12241 12243 12233 12244 12336
refl 12237
law 12338
subst 12240 12236 12233 12337 12339
+ 12213 1
+ 5 12331
= 12341 12342
spec 22 12195 8762
spec 12343 51 12344
subst 12232 12237 12234 12340 12345
subst 12232 12234 12224 12235 12346
refl 12228
law 12348
subst 12231 12227 12224 12347 12349
+ 12214 1
+ 5 12341
= 12351 12352
spec 22 12196 8762
spec 12353 51 12354
subst 12223 12228 12225 12350 12355
subst 12223 12225 12198 12226 12356
refl 12219
law 12358
subst 12222 12218 12198 12357 12359
+ 12215 1
+ 51 12351
= 12361 12362
spec 10852 12197 10853
spec 12363 51 12364
subst 12217 12219 12199 12360 12365
s 12198
= 1 12216
+ 12198 0
s 12369
+ 12215 0
s 12371
= 12372 193
add0 12198
law 12374
refl 12370
law 12376
subst 12373 12369 12198 12375 12377
addS 12198 0
law 12379
subst 12217 12370 12367 12378 12380
refl 12208
law 12382
subst 12368 12208 12367 12381 12383
= 12205 193
= 12204 1
+ 1 12183
+ 1 12387
+ 51 12388
* 313 12389
+ 5 421
+ 5 12391
+ 51 12392
* 8981 12393
= 12394 1
+ 1 12193
+ 12389 12396
+ 5 12210
+ 12393 12398
= 12399 1
+ 12388 12396
+ 51 12401
+ 12392 12398
+ 51 12403
= 12404 313
= 12403 1
+ 12387 12396
+ 1 12407
+ 12391 12398
+ 5 12409
= 12410 8
= 12409 1
+ 12183 12396
+ 1 12413
+ 421 12398
+ 5 12415
= 12416 8
+ 421 8
+ 5 12254
= 12418 12419
spec 12261 1 12262
spec 12420 12193 12421
refl 12414
law 12423
subst 12417 12413 12195 12422 12424
+ 12391 1
= 12426 12419
spec 22 12183 8762
spec 12427 12396 12428
subst 12412 12414 12196 12425 12429
refl 12408
law 12431
subst 12411 12407 12196 12430 12432
+ 12392 1
+ 5 12426
= 12434 12435
spec 22 12387 8762
spec 12436 12396 12437
subst 12406 12408 12197 12433 12438
refl 12402
law 12440
subst 12405 12401 12197 12439 12441
+ 12393 1
+ 51 12434
= 12443 12444
spec 10852 12388 10853
spec 12445 12396 12446
subst 12400 12402 12198 12442 12447
* 51 12389
* 1 12389
+ 12449 12450
* 51 12393
* 5 12393
+ 12452 12453
= 12454 1
+ 12389 12450
+ 12393 12453
= 12457 12443
= 12453 1
* 1 12388
+ 52 12460
* 5 12392
+ 8813 12462
= 12463 1
+ 1 12460
+ 5 12462
= 12466 8
= 12462 1
* 1 12387
+ 12183 12469
* 5 12391
+ 421 12471
= 12472 12254
* 5 8
+ 421 59
= 12474 12475
spec 73 1 8867
spec 12476 12183 12477
refl 12470
law 12479
subst 12473 12469 12192 12478 12480
spec 12476 12387 12477
subst 12468 12470 12193 12481 12482
refl 12465
law 12484
subst 12467 12460 12193 12483 12485
+ 1 12462
= 12463 12487
refl 12461
law 12489
subst 12488 52 1 8875 12490
subst 12464 12465 12396 12486 12491
spec 8882 12388 8883
subst 12459 12461 12396 12492 12493
refl 12456
law 12495
subst 12458 12450 12396 12494 12496
+ 1 12453
= 12454 12498
= 12452 1
* 51 12388
+ 10967 12501
* 51 12392
+ 10967 12503
= 12504 1
+ 51 12501
+ 51 12503
= 12507 313
= 12503 1
* 51 12387
+ 55 12510
* 51 12391
+ 244 12512
= 12513 1
+ 1 12510
+ 5 12512
= 12516 8
= 12512 1
* 51 12183
+ 55 12519
* 51 421
+ 244 12521
= 12522 1
+ 1 12519
+ 5 12521
= 12525 8
spec 56 12183 1621
refl 12524
law 12528
subst 12526 12519 12183 12527 12529
+ 1 12521
= 12522 12531
refl 12520
law 12533
subst 12532 55 1 9379 12534
subst 12523 12524 12387 12530 12535
spec 10273 1 10274
spec 10272 12183 12537
subst 12518 12520 12387 12536 12538
refl 12515
law 12540
subst 12517 12510 12387 12539 12541
+ 1 12512
= 12513 12543
refl 12511
law 12545
subst 12544 55 1 9379 12546
subst 12514 12515 12388 12542 12547
spec 10272 12387 12537
subst 12509 12511 12388 12548 12549
refl 12506
law 12551
subst 12508 12501 12388 12550 12552
+ 1 12503
= 12504 12554
refl 12502
law 12556
subst 12555 10967 51 10982 12557
subst 12505 12506 12389 12553 12558
spec 10989 12388 10990
subst 12500 12502 12389 12559 12560
refl 12451
law 12562
subst 12499 12449 12389 12561 12563
subst 12455 12456 12397 12497 12564
spec 8985 1 8986
spec 8984 12389 12566
subst 12395 12451 12397 12565 12567
subst 12395 12397 12198 12448 12568
* 313 12200
* 8981 12203
= 12571 8982
= 12203 1
* 313 313
* 8981 8981
= 12575 1
+ 313 12387
spec 10851 12387 11430
* 1 313
+ 10987 12579
* 51 8981
* 5 8981
+ 12581 12582
= 12583 1
+ 313 12579
+ 8981 12582
= 12586 10850
= 12582 1
+ 52 12183
+ 8813 421
+ 1 421
= 12590 12591
refl 12589
law 12593
subst 12592 52 1 8875 12594
spec 8882 1 8883
subst 12588 12589 12387 12595 12596
refl 12585
law 12598
subst 12587 12579 12387 12597 12599
+ 1 12582
= 12583 12601
= 12581 1
+ 10967 244
= 12604 1
+ 51 55
+ 51 244
= 12607 313
refl 12606
law 12609
subst 12608 55 1 9379 12610
+ 1 244
= 12604 12612
refl 10988
law 12614
subst 12613 10967 51 10982 12615
subst 12605 12606 313 12611 12616
spec 10989 1 10990
subst 12603 10988 313 12617 12618
refl 12580
law 12620
subst 12602 10987 313 12619 12621
subst 12584 12585 12577 12600 12622
spec 8984 313 12566
subst 12576 12580 12577 12623 12624
subst 12576 12577 12389 12578 12625
* 313 193
* 8981 6
= 12628 8982
refl 12627
law 12630
subst 12629 193 313 11453 12631
* 1 6
= 12203 12633
refl 12200
law 12635
subst 12634 193 313 11453 12636
subst 12573 12627 12574 12632 12637
subst 12573 12574 12389 12626 12638
refl 12570
law 12640
subst 12572 12200 12389 12639 12641
* 1 12203
= 12204 12643
refl 12201
law 12645
subst 12644 193 313 11453 12646
subst 12386 12570 12390 12642 12647
subst 12386 12390 12198 12569 12648
refl 12202
law 12650
subst 12385 12201 12198 12649 12651
subst 12207 12367 12208 12384 12652
subst 12207 12208 12199 12366 12653
subst 12206 12202 12199 12654 12651
+ 51 313
+ 51 12387
* 12656 12657
+ 51 8981
+ 51 12391
* 12659 12660
= 12661 1
+ 1 12396
+ 51 12663
+ 12657 12664
+ 5 12398
+ 51 12666
+ 12660 12667
= 12668 1
+ 12387 12664
+ 51 12670
+ 12391 12667
+ 51 12672
= 12673 313
= 12672 1
+ 12183 12664
+ 1 12676
+ 421 12667
+ 5 12678
= 12679 8
= 12678 1
+ 12183 12663
+ 51 12682
+ 421 12666
+ 51 12684
= 12685 313
= 12684 1
spec 12420 12396 12421
subst 12687 12414 12196 12425 12688
refl 12683
law 12690
subst 12686 12682 12196 12689 12691
spec 12256 12663 12263
subst 12681 12683 12224 12692 12693
refl 12677
law 12695
subst 12680 12676 12224 12694 12696
spec 12427 12664 12428
subst 12675 12677 12225 12697 12698
subst 12675 12225 12198 12226 12699
refl 12671
law 12701
subst 12674 12670 12198 12700 12702
+ 12660 1
+ 51 12426
= 12704 12705
spec 10852 12387 10853
spec 12706 12664 12707
subst 12669 12671 12199 12703 12708
* 51 12657
* 313 12657
+ 12710 12711
* 51 12660
* 8981 12660
+ 12713 12714
= 12715 1
+ 12657 12711
+ 12660 12714
= 12718 12704
= 12714 1
+ 1 12192
+ 12657 12721
+ 5 12209
+ 12660 12723
= 12724 1
+ 12387 12721
+ 51 12726
+ 12391 12723
+ 51 12728
= 12729 313
= 12728 1
+ 12183 12721
+ 1 12732
+ 421 12723
+ 5 12734
= 12735 8
spec 12420 12192 12421
refl 12733
law 12738
subst 12736 12732 12396 12737 12739
spec 12427 12721 12428
subst 12731 12733 12663 12740 12741
refl 12727
law 12743
subst 12730 12726 12663 12742 12744
spec 12706 12721 12707
subst 12725 12727 12664 12745 12746
* 1 12657
+ 12710 12748
* 5 12660
+ 12713 12750
= 12751 1
+ 12657 12748
+ 12660 12750
= 12754 12704
= 12750 1
+ 52 12469
+ 8813 12471
= 12758 1
+ 1 12469
+ 5 12471
= 12761 8
refl 12760
law 12763
subst 12762 12469 12192 12478 12764
+ 1 12471
= 12758 12766
refl 12757
law 12768
subst 12767 52 1 8875 12769
subst 12759 12760 12721 12765 12770
spec 8882 12387 8883
subst 12756 12757 12721 12771 12772
refl 12753
law 12774
subst 12755 12748 12721 12773 12775
+ 1 12750
= 12751 12777
= 12713 1
+ 10967 12510
+ 10967 12512
= 12781 1
+ 51 12510
+ 51 12512
= 12784 313
refl 12783
law 12786
subst 12785 12510 12387 12539 12787
= 12781 12543
refl 12780
law 12790
subst 12789 10967 51 10982 12791
subst 12782 12783 12657 12788 12792
spec 10989 12387 10990
subst 12779 12780 12657 12793 12794
refl 12749
law 12796
subst 12778 12710 12657 12795 12797
subst 12752 12753 12722 12776 12798
spec 8984 12657 12566
subst 12720 12749 12722 12799 12800
subst 12720 12722 12664 12747 12801
refl 12717
law 12803
subst 12719 12711 12664 12802 12804
+ 1 12714
= 12715 12806
refl 12712
law 12808
subst 12807 12710 12657 12795 12809
subst 12716 12717 12665 12805 12810
* 12659 1
+ 55 8982
= 12812 12813
spec 8985 313 8986
spec 12814 12657 12815
subst 12662 12712 12665 12811 12816
subst 12662 12665 12199 12709 12817
* 193 1
s 12819
* 12656 12820
* 12659 12189
= 12822 12812
= 12189 1
+ 12387 51
+ 12391 51
= 12826 1
+ 51 12183
+ 1 12828
spec 10305 12183 10307
+ 12183 51
+ 1 12831
+ 421 51
+ 5 12833
= 12834 8
= 12254 12591
spec 15 12183 1621
spec 12836 51 12837
refl 12832
law 12839
subst 12835 12831 12828 12838 12840
spec 12427 51 12428
subst 12827 12832 12829 12841 12842
subst 12827 12829 12657 12830 12843
s 12387
= 1 12826
+ 12387 0
s 12847
+ 12391 0
s 12849
= 12850 193
add0 12387
law 12852
refl 12848
law 12854
subst 12851 12847 12387 12853 12855
addS 12387 0
law 12857
subst 12827 12848 12845 12856 12858
refl 12825
law 12860
subst 12846 12825 12845 12859 12861
= 12189 193
= 12188 1
* 313 1
* 8981 5
= 12866 1
+ 55 12183
+ 244 421
= 12869 12591
refl 12868
law 12871
subst 12870 55 1 9379 12872
spec 8984 1 12566
subst 12867 12868 12387 12873 12874
= 12188 64
refl 12819
law 12877
subst 12876 193 313 11453 12878
subst 12864 12865 12387 12875 12879
refl 12820
law 12881
subst 12863 12819 12387 12880 12882
subst 12824 12845 12825 12862 12883
subst 12824 12825 12657 12844 12884
refl 12821
law 12886
subst 12823 12820 12657 12885 12887
* 1 12189
= 12190 12889
s 193
= 5692 1
+ 313 51
+ 8981 51
= 12894 1
+ 51 11434
+ 51 11402
= 12897 313
refl 12896
law 12899
subst 12898 11434 313 11436 12900
spec 10851 51 11430
subst 12895 12896 12656 12901 12902
s 313
= 1 12894
+ 313 0
s 12906
+ 8981 0
s 12908
= 12909 193
add0 313
law 12911
refl 12907
law 12913
subst 12910 12906 313 12912 12914
addS 313 0
law 12916
subst 12895 12907 12904 12915 12917
refl 12893
law 12919
subst 12905 12893 12904 12918 12920
= 5692 193
refl 12891
law 12923
subst 12922 193 313 11453 12924
subst 12892 12904 12893 12921 12925
subst 12892 12893 12656 12903 12926
* 12891 12820
refl 12928
law 12929
subst 12890 12891 12656 12927 12930
subst 12191 12821 12658 12888 12931
subst 12191 12658 12199 12818 12932
subst 12191 12199 12202 12655 12933
subst 12186 193 5 12187 12934
mp 12179 12180 12935
intro 12936
mp 12176 1621 12937
intro 12938
gen 12939
mp 196 12170 12940
intro 12941
dne 12942
intro 12943
gen 12944
mp 429 12168 12945
intro 12946
spec 198 1 1621
spec 2171 1 2172
mp 326 12949 1621
subst 3405 1 0 1621 3531
mp 2169 12950 12951
intro 12952
mp 192 12948 12953
intro 12954
gen 12955
mp 420 12947 12956
intro 12957
imp 407 89
all 12959
= 7427 17
imp 12961 89
all 12962
imp 12963 89
imp 12964 89
imp 691 12965
imp 12966 89
imp 12967 89
all 12968
imp 12969 89
* 193 5
spec 397 12971 1621
spec 12970 17 12972
imp 699 89
all 12974
imp 12975 89
spec 12974 1 1621
imp 7434 699
* 459 1
+ 12979 5
= 12980 590
imp 12981 89
all 12982
imp 12983 89
imp 12984 89
imp 5164 12985
imp 12986 89
imp 12987 5173
all 12988
= 400 597
imp 12990 89
all 12991
imp 12992 89
imp 12993 89
imp 268 12994
imp 12995 89
= 597 270
imp 12997 89
all 12998
imp 12999 89
imp 13000 89
imp 268 13001
imp 13002 89
imp 12996 13003
all 13004
all 13005
spec 411 112 1621
spec 13006 17 13007
spec 12989 5 13008
spec 12978 1 13009
mp 407 13010 1621
mp 277 12977 13011
intro 13012
mp 12976 1621 13013
intro 13014
gen 13015
mp 12960 12973 13016
intro 13017
dne 13018
gen 13019
gen 13020
gen 13021
mp 418 12958 13022
intro 13023
mp 406 1621 7573
intro 13025
dne 13026
mp 268 1621 13027
mp 404 1621 1621
intro 13029
intro 13030
mp 406 1621 13031
intro 13032
dne 13033
spec 542 1 1621
= 1 7586
subst 13036 400 127 1621 7594
subst 1623 400 270 7595 13037
mp 271 13035 13038
intro 13039
mp 544 1621 13040
intro 13041
gen 13042
mp 403 13034 13043
intro 13044
dne 13045
mp 274 13028 13046
intro 13047
intro 13048
gen 13049
gen 13050
gen 13051
gen 13052
mp 412 13024 13053
intro 13054
= 386 168
imp 13056 89
all 13057
imp 13058 89
imp 13059 89
imp 384 13060
imp 13061 89
imp 13062 89
all 13063
imp 13064 89
imp 396 13065
all 13066
= 7 168
imp 13068 89
all 13069
imp 13070 89
+ 979 5
= 13072 0
imp 13073 89
all 13074
imp 13075 89
imp 13076 89
imp 13071 13077
imp 13078 89
imp 13079 89
all 13080
imp 13081 89
ind 396
+ 58 0
= 13084 0
imp 13085 89
all 13086
imp 13087 89
imp 13088 89
imp 317 13089
imp 13090 89
spec 13080 0 1621
mp 317 1621 11371
* 193 0
+ 13094 0
= 13095 0
spec 13086 0 1621
* 6 0
+ 13098 0
= 13099 1
mul0 193
law 13101
add0 13094
law 13103
subst 13100 13094 0 13102 13104
mp 13096 13097 13105
intro 13106
mp 13088 13093 13107
intro 13108
mp 13091 13092 13109
intro 13110
mp 13082 13083 13111
+ 646 5
= 13113 380
imp 13114 89
all 13115
imp 13116 89
imp 13117 89
imp 10470 13118
imp 13119 89
imp 13120 89
all 13121
imp 13122 89
mp 390 1621 1621
intro 13124
intro 13125
mp 392 1621 13126
intro 13127
dne 13128
+ 4258 5
= 13130 636
imp 13131 89
all 13132
imp 13133 89
imp 13134 89
imp 10561 13135
imp 13136 89
imp 13137 89
all 13138
imp 13139 89
= 6 380
imp 13141 89
= 5387 636
imp 13143 89
all 13144
imp 13145 89
+ 646 168
= 13147 380
imp 13148 89
all 13149
imp 13150 89
imp 13151 89
imp 13146 13152
imp 13153 89
spec 13138 6 1621
imp 11401 89
= 5392 5
imp 13157 89
all 13158
imp 13159 89
imp 13156 13160
imp 4643 13161
spec 210 6 1621
spec 13162 380 13163
mp 6755 13164 1621
mp 13142 13165 1621
mp 13146 1621 13166
+ 385 6
= 13168 168
spec 13149 1 1621
+ 643 168
= 13171 1
s 386
s 7616
= 13174 193
refl 13173
law 13176
subst 13175 386 17 1621 13177
addS 385 5
law 13179
subst 13172 13173 168 13178 13180
mp 13169 13170 13181
intro 13182
mp 13151 13167 13183
intro 13184
mp 13154 13155 13185
intro 13186
mp 13140 1621 13187
intro 13188
+ 646 0
= 13190 380
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 4391 13195
imp 13196 89
spec 13138 0 1621
spec 317 112 1621
mp 4391 1621 13199
* 380 193
+ 13201 0
= 13202 168
spec 13192 193 1621
+ 8046 0
= 13205 1
+ 385 380
= 7891 1
+ 64 1
+ 64 168
= 13209 13210
= 1 636
= 1 168
refl 6
law 13214
subst 13213 6 380 1621 13215
refl 380
law 13217
subst 13212 380 6 13216 13218
+ 58 6
refl 13220
law 13221
subst 13211 6 380 13219 13222
subst 13208 13168 168 13181 13223
mulS 380 1
law 13225
add0 13201
law 13227
subst 13206 13201 13207 13226 13228
subst 13206 13207 168 13224 13229
mp 13203 13204 13230
intro 13231
mp 13194 13200 13232
intro 13233
mp 13197 13198 13234
intro 13235
mp 13140 1621 13236
intro 13237
mp 13142 13189 13238
intro 13239
dne 13240
mp 13140 1621 13241
intro 13242
gen 13243
mp 389 13129 13244
intro 13245
dne 13246
intro 13247
mp 392 1621 7781
intro 13249
dne 13250
mp 384 13248 13251
mp 13123 1621 13252
intro 13253
gen 13254
mp 395 1621 13255
intro 13256
dne 13257
intro 13258
gen 13259
mp 13067 13112 13260
gen 13261
mp 398 13055 13262
intro 13263
= 8 380
imp 13265 89
all 13266
imp 13267 89
imp 13268 365
imp 326 13269
all 13270
imp 13271 369
imp 13272 89
imp 13273 89
imp 326 13274
imp 13275 89
imp 13276 89
all 13277
imp 13278 89
imp 377 13279
all 13280
imp 216 89
all 13282
imp 13283 89
imp 13284 365
imp 326 13285
all 13286
imp 13287 200
imp 13288 89
imp 13289 89
imp 326 13290
imp 13291 89
imp 13292 89
all 13293
imp 13294 89
ind 377
= 59 168
imp 13297 89
all 13298
imp 13299 89
imp 13284 13300
imp 326 13301
all 13302
imp 102 89
imp 13303 13304
imp 13305 89
imp 13306 89
imp 317 13307
imp 13308 89
spec 13293 193 1621
= 313 0
imp 13311 89
all 13312
imp 13313 89
spec 181 0 1621
imp 108 326
imp 322 13316
all 13317
spec 125 51 1621
spec 13318 1 13319
spec 13317 0 13320
mp 326 13321 1621
mp 13284 13322 1621
mp 13314 13315 13323
intro 13324
dne 13325
intro 13326
intro 13327
gen 13328
mp 13303 1621 13329
mp 102 13330 7409
intro 13331
mp 13306 13093 13332
intro 13333
mp 13309 13310 13334
intro 13335
mp 13295 13296 13336
= 8 636
imp 13338 89
all 13339
imp 13340 89
imp 13341 365
imp 326 13342
all 13343
imp 710 89
imp 13344 13345
imp 13346 89
imp 13347 89
imp 326 13348
imp 13349 89
imp 13350 89
all 13351
imp 13352 89
* 5 168
= 313 13354
imp 13355 89
all 13356
imp 13357 89
* 17 380
= 59 13359
imp 13360 89
all 13361
imp 13362 89
imp 13268 13363
imp 326 13364
all 13365
= 113 13354
imp 13367 89
all 13368
imp 13369 89
imp 13370 89
imp 13366 13371
imp 13372 89
imp 13373 89
imp 13358 13374
imp 13375 89
spec 13351 12633 1621
= 313 168
imp 13378 89
all 13379
imp 13380 89
spec 333 1 1621
spec 332 6 13382
mp 326 13383 1621
spec 317 5 1621
mp 13381 13384 13385
mp 13358 1621 13386
imp 13213 89
= 70 112
imp 13389 89
all 13390
imp 13391 89
= 70 148
imp 13393 89
all 13394
imp 13395 89
imp 13392 13396
spec 346 1 1621
spec 345 5 13398
spec 13397 168 13399
imp 445 494
imp 326 13401
spec 13402 1 1621
mp 326 13403 1621
spec 348 17 10685
spec 209 168 10683
mp 13268 13406 1621
mp 13388 13407 1621
mp 384 13405 13408
mp 361 13404 13409
mp 365 13400 13410
mp 13363 1621 13411
intro 13412
= 64 13354
spec 13361 5 1621
= 1624 13359
subst 3405 1 168 1621 3531
* 1 380
= 385 13418
spec 66 168 1621
spec 13419 5 13420
subst 13416 168 1 13417 13421
mp 13414 13415 13422
intro 13423
mp 13363 1621 13424
intro 13425
mp 13388 13413 13426
intro 13427
dne 13428
intro 13429
intro 13430
gen 13431
mp 13366 1621 13432
= 8 13354
imp 13434 89
all 13435
imp 13436 89
spec 6541 1 6542
spec 8289 12633 13438
mp 121 13439 1621
spec 356 1 1621
spec 355 6 13441
mp 13381 13442 13385
mp 13437 13440 13443
mp 13370 13433 13444
intro 13445
mp 13373 13387 13446
intro 13447
mp 13376 13377 13448
intro 13449
intro 13450
mp 121 1621 1621
intro 13452
intro 13453
mp 370 1621 13454
intro 13455
dne 13456
mp 121 13451 13457
intro 13458
mp 368 1621 1621
intro 13460
intro 13461
mp 370 1621 13462
intro 13463
dne 13464
mp 368 13459 13465
intro 13466
mp 371 1621 1621
intro 13468
intro 13469
mp 373 1621 13470
intro 13471
dne 13472
mp 371 13467 13473
intro 13474
mp 373 1621 6712
intro 13476
dne 13477
mp 326 13475 13478
intro 13479
mp 374 13480 1621
mp 13353 1621 13481
intro 13482
gen 13483
mp 376 1621 13484
intro 13485
dne 13486
intro 13487
gen 13488
mp 13281 13337 13489
gen 13490
mp 379 13264 13491
intro 13492
+ 8816 1
= 13494 69
imp 13495 89
all 13496
imp 13497 89
= 25 8816
imp 13499 89
all 13500
imp 13501 89
= 113 9660
imp 13503 89
all 13504
imp 13505 89
+ 9660 1
= 13507 5
imp 13508 89
all 13509
imp 13510 89
imp 13511 121
imp 13506 13512
spec 8290 8813 8291
spec 13513 59 13514
= 5 8813
imp 1499 121
spec 110 5 1621
spec 13517 8813 13518
= 1 8816
refl 8813
law 13521
subst 13520 8813 5 8839 13522
mp 13516 13519 13523
mp 13502 13515 13524
= 13507 148
imp 13526 89
all 13527
imp 13528 89
imp 326 13529
imp 10492 13530
= 147 9671
imp 13532 89
all 13533
imp 13534 89
imp 108 13535
imp 8340 13536
all 13537
= 1519 112
imp 13539 89
all 13540
imp 13541 89
+ 2297 1
= 13543 148
imp 13544 89
all 13545
imp 13546 89
imp 108 13547
imp 13542 13548
all 13549
all 13550
spec 157 5 1621
spec 13551 5 13552
spec 13538 51 13553
spec 13531 1 13554
mp 6747 13555 6749
mp 326 13556 1621
mp 13498 13525 13557
intro 13558
gen 13559
gen 13560
mp 357 13493 13561
intro 13562
+ 11404 1
= 13564 11402
imp 13565 89
all 13566
imp 13567 89
= 9538 18
imp 13569 89
all 13570
imp 13571 89
imp 13572 8287
all 13573
spec 166 5 1621
spec 13574 1 13575
spec 164 51 13576
= 169 11402
imp 13578 89
all 13579
imp 13580 89
= 13564 168
imp 13582 89
all 13583
imp 13584 89
+ 9822 1
= 13586 380
imp 13587 89
all 13588
imp 13589 89
= 13586 5
imp 13591 89
all 13592
imp 13593 89
imp 4643 13594
imp 13590 13595
+ 8993 1
= 13597 17
imp 13598 89
all 13599
imp 13600 89
= 13597 5
imp 13602 89
all 13603
imp 13604 89
imp 108 13605
imp 13601 13606
all 13607
spec 125 11402 1621
spec 13608 6 13609
spec 13596 11434 13610
= 11402 6
imp 11406 13594
spec 110 11402 1621
spec 13613 6 13614
subst 13213 6 8981 11423 13215
subst 11406 8981 6 13616 11403
mp 13612 13615 13617
mp 13585 13611 13618
= 7 11402
imp 13620 89
all 13621
imp 13622 89
= 740 168
imp 13624 89
all 13625
imp 13626 89
imp 186 4643
imp 13627 13628
spec 4656 193 4657
spec 13629 11434 13630
mp 173 13631 1621
= 193 11434
imp 11433 186
spec 110 193 1621
spec 13634 11434 13635
subst 11437 11434 313 11436 11451
subst 11433 313 11434 13637 11453
mp 13633 13636 13638
mp 13623 13632 13639
mp 13581 13619 13640
mp 13568 13577 13641
intro 13642
gen 13643
gen 13644
mp 350 13563 13645
intro 13646
= 9321 430
imp 13648 89
all 13649
imp 13650 89
* 112 64
= 13652 69
spec 13649 64 1621
* 127 2292
= 13655 1
* 335 5
* 9671 17
= 13658 1624
refl 13657
law 13660
subst 13659 335 17 1621 13661
= 1 13658
spec 10178 1 10179
spec 9706 5 13664
subst 13663 13657 13652 13665 13661
subst 13656 13657 69 13662 13666
mp 13653 13654 13667
intro 13668
mp 13651 1621 13669
intro 13670
gen 13671
mp 338 1621 13672
intro 13673
dne 13674
intro 13675
gen 13676
gen 13677
gen 13678
mp 347 13647 13679
intro 13680
+ 10967 1
= 13682 69
imp 13683 89
all 13684
imp 13685 89
= 313 10967
imp 13687 89
all 13688
imp 13689 89
= 13682 5
imp 13691 89
all 13692
imp 13693 89
imp 13694 326
imp 13690 13695
spec 13318 10967 13319
spec 13696 59 13697
= 51 10967
= 51 1
imp 13700 326
spec 110 51 1621
spec 13701 10967 13702
= 1 10967
refl 10967
law 13705
subst 13704 10967 51 10982 13706
mp 13699 13703 13707
mp 13690 13698 13708
= 13682 148
imp 13710 89
all 13711
imp 13712 89
imp 326 13713
imp 571 13714
= 8351 9671
imp 13716 89
all 13717
imp 13718 89
imp 108 13719
imp 441 13720
all 13721
spec 8366 5 8367
spec 13722 51 13723
spec 13715 1 13724
mp 322 13725 1621
mp 326 13726 1621
mp 13686 13709 13727
intro 13728
intro 13729
gen 13730
gen 13731
mp 334 13681 13732
intro 13733
imp 97 317
spec 175 0 1621
spec 13735 1 13736
mp 97 13737 10452
gen 13738
mp 318 13734 13739
intro 13740
= 51 251
imp 13742 89
all 13743
imp 13744 89
imp 13745 89
imp 249 13746
imp 13747 89
= 51 270
imp 13749 89
all 13750
imp 13751 89
imp 13752 89
imp 268 13753
imp 13754 89
= 51 289
imp 13756 89
all 13757
imp 13758 89
imp 13759 89
imp 287 13760
imp 13761 89
imp 13755 13762
imp 262 13763
all 13764
all 13765
imp 13748 89
imp 13766 13767
imp 13768 89
imp 13769 89
imp 13748 13770
imp 13771 89
imp 13772 89
all 13773
imp 13774 89
spec 310 51 1621
s 10967
= 243 13777
imp 13778 89
all 13779
imp 13780 89
* 1 13777
+ 13782 51
= 51 13783
imp 13784 89
all 13785
imp 13786 89
imp 13787 89
imp 13781 13788
imp 13789 89
* 168 51
s 13791
= 7 13792
imp 13793 89
all 13794
imp 13795 89
* 1 13792
+ 13797 5
= 51 13798
imp 13799 89
all 13800
imp 13801 89
imp 13802 89
imp 13796 13803
imp 13804 89
* 281 51
s 13806
= 280 13807
imp 13808 89
all 13809
imp 13810 89
* 1 13807
+ 13812 278
= 51 13813
imp 13814 89
all 13815
imp 13816 89
imp 13817 89
imp 13811 13818
imp 13819 89
imp 13805 13820
imp 262 13821
all 13822
all 13823
imp 13790 89
imp 13824 13825
imp 13826 89
imp 13827 89
imp 13790 13828
imp 13829 89
spec 13773 51 1621
+ 242 0
= 13832 13777
spec 13779 0 1621
= 13832 1
+ 51 51
= 1 13777
= 13777 1
= 1 13836
= 13836 1
+ 51 0
s 13841
= 13842 193
add0 51
law 13844
refl 13842
law 13846
subst 13843 13841 51 13845 13847
addS 51 0
law 13849
subst 13840 13842 242 13848 13850
refl 13836
law 13852
subst 13839 13836 242 13851 13853
= 13777 193
refl 13777
law 13856
subst 13855 10967 51 10982 13857
subst 13838 242 13836 13854 13858
subst 13837 13777 13836 13859 13857
+ 13836 0
add0 13836
law 13862
= 13832 11439
refl 13832
law 13865
subst 13864 242 13836 13854 13866
subst 13835 13861 13836 13863 13867
subst 13835 13836 13777 13860 13868
mp 13833 13834 13869
intro 13870
mp 13781 1621 13871
* 0 13777
+ 13873 51
= 51 13874
spec 13785 0 1621
= 1 13874
= 13874 1
+ 0 51
spec 3 51 1621
= 13874 11434
= 13873 1
* 0 13836
spec 49 13836 1621
= 13873 48
refl 13873
law 13886
subst 13885 13777 13836 13859 13887
subst 13882 13883 0 13884 13888
refl 13874
law 13890
subst 13881 13873 0 13889 13891
subst 13878 13879 51 13880 13892
subst 13877 13874 51 13893 13891
mp 13875 13876 13894
intro 13895
mp 13787 13872 13896
intro 13897
mp 13790 1621 13898
mp 13824 1621 6811
mp 13790 13900 13898
intro 13901
mp 13827 13899 13902
intro 13903
mp 13830 13831 13904
intro 13905
mp 13775 13776 13906
intro 13907
mp 312 13741 13908
intro 13909
mp 186 1621 8127
intro 13911
dne 13912
intro 13913
gen 13914
gen 13915
mp 241 13910 13916
intro 13917
imp 3405 89
spec 209 5 10683
imp 369 361
spec 206 5 1621
spec 13921 1 13922
mp 200 13923 1621
mp 204 13920 13924
spec 13517 1 13518
subst 3405 1 5 1621 3531
mp 104 13926 13927
mp 108 1621 13928
intro 13929
mp 13919 13925 13930
intro 13931
gen 13932
gen 13933
mp 237 13918 13934
intro 13935
imp 117 89
= 221 220
* 112 193
= 220 13939
= 17 112
imp 13940 13941
imp 1311 13942
= 13939 221
= 112 5
imp 13944 13945
imp 8287 13946
all 13947
spec 226 5 1621
spec 13948 17 13949
spec 13943 1 13950
imp 13345 445
spec 206 17 1621
spec 13952 5 13953
mp 13937 13954 1621
mp 457 13951 13955
* 112 6
= 1 13957
refl 220
law 13959
subst 13958 220 221 1621 13960
mp 13938 13956 13961
subst 1631 5 17 13962 2015
mp 37 1621 13963
intro 13964
= 13939 220
imp 13966 2156
imp 132 13967
* 127 193
= 13969 221
= 127 5
imp 13970 13971
imp 6538 13972
all 13973
spec 226 17 1621
spec 13974 5 13975
spec 13968 1 13976
mp 117 13977 1621
mp 222 13978 1621
mp 37 1621 13979
intro 13980
mp 13937 13965 13981
intro 13982
dne 13983
intro 13984
gen 13985
gen 13986
gen 13987
mp 230 13936 13988
intro 13989
= 12633 0
= 127 128
= 1 8999
refl 9826
law 13994
subst 13993 9826 112 9830 13995
subst 13992 0 1 12951 13996
subst 2283 113 17 1621 13997
intro 13998
= 13209 0
= 9489 0
imp 14001 191
spec 218 64 1621
spec 14002 1 14003
+ 2292 5
= 14005 1
= 1 13354
mulS 1 5
law 14008
refl 12633
law 14010
subst 14007 12633 13209 14009 14011
subst 14006 12633 0 1621 14012
mp 14000 14004 14013
mp 191 13999 14014
intro 14015
+ 13957 12633
+ 13957 0
= 14017 14018
+ 1 13354
= 14020 11439
= 13354 0
imp 14021 14022
+ 1 13359
= 14024 13
= 13359 5
imp 14025 14026
all 14027
spec 46 12633 1621
spec 14028 0 14029
spec 14023 13957 14030
* 127 168
+ 14032 13354
= 14033 1
* 113 6
* 6353 168
= 14036 1
* 17 6
* 112 168
= 14039 1
+ 14032 0
= 1 14041
add0 13957
law 14043
refl 14018
law 14045
subst 14042 14018 13957 14044 14046
= 1 14032
refl 13957
law 14049
subst 14048 13957 14038 1621 14050
subst 14040 13957 14018 14047 14051
* 1 168
= 14036 14053
refl 14035
law 14055
subst 14054 113 17 1621 14056
subst 14037 14038 14018 14052 14057
+ 9448 112
+ 64 14059
+ 1 14060
= 1 14036
* 6548 8981
+ 5 127
* 14064 11386
= 14065 1
+ 1 64
+ 14067 14059
+ 11666 1
+ 5 9489
= 14069 14070
spec 22 64 8762
spec 14071 14059 14072
* 1 8981
* 112 8981
+ 14074 14075
* 5 11386
* 127 11386
+ 14077 14078
= 14079 1
+ 14067 14075
+ 11666 14078
= 14082 14069
= 14078 1
+ 112 9448
spec 9218 9448 9219
+ 9660 148
* 127 51
+ 14088 146
= 14089 1
+ 112 148
+ 127 146
= 14092 128
refl 14091
law 14094
subst 14093 148 9448 10203 14095
= 14089 11976
spec 53 112 1621
refl 14087
law 14099
subst 14097 9660 112 14098 14100
subst 14090 14091 14085 14096 14101
* 127 313
+ 14088 9321
= 14103 14104
spec 11744 51 11745
spec 14105 5 14106
subst 14084 14087 14085 14102 14107
subst 14084 14085 14059 14086 14108
refl 14081
law 14110
subst 14083 14075 14059 14109 14111
+ 1 14078
= 14079 14113
= 14077 1
+ 52 64
+ 8813 2292
+ 1 2292
= 14117 14118
refl 14116
law 14120
subst 14119 52 1 8875 14121
spec 8882 5 8883
subst 14115 14116 14067 14122 14123
refl 14076
law 14125
subst 14114 14074 14067 14124 14126
subst 14080 14081 14068 14112 14127
* 14064 1
+ 59 9321
= 14129 14130
spec 79 112 8893
spec 14131 8981 14132
subst 14066 14076 14068 14128 14133
subst 14066 14068 14061 14073 14134
* 6548 6
* 14064 168
= 14137 14129
refl 14136
law 14139
subst 14138 6 8981 11423 14140
spec 9218 1 9219
subst 14054 113 6548 14142 14056
subst 14037 14136 14063 14141 14143
subst 14037 14063 14061 14135 14144
subst 14062 14035 14061 14145 14056
+ 14059 14067
+ 9471 127
+ 14148 11666
= 14149 1
+ 64 112
+ 1 14151
+ 9448 14152
+ 2292 127
+ 5 14154
+ 9471 14155
= 14156 1
+ 9448 14151
+ 1 14158
+ 9471 14154
+ 5 14160
= 14161 8
+ 9471 9489
+ 2292 10837
= 14163 14164
spec 11868 64 11869
spec 14165 112 14166
refl 14159
law 14168
subst 14162 14158 14060 14167 14169
spec 11868 1 11869
spec 10839 14151 14171
subst 14157 14159 14061 14170 14172
+ 112 14067
+ 9448 14174
+ 127 11666
+ 9471 14176
= 14177 10837
= 14176 1
+ 112 64
+ 1 14180
+ 127 2292
+ 5 14182
= 14183 8
spec 9218 64 9219
refl 14181
law 14186
subst 14184 14180 14151 14185 14187
spec 9240 64 9241
subst 14179 14181 14152 14188 14189
refl 14175
law 14191
subst 14178 14174 14152 14190 14192
+ 14148 1
+ 9471 128
= 14194 14195
+ 9586 5
+ 14197 1
= 14198 11864
all 14199
spec 23 9448 1621
spec 14200 112 14201
spec 14196 14067 14202
subst 14150 14175 14153 14193 14203
subst 14150 14153 14061 14173 14204
+ 14059 12633
+ 14148 13354
= 14207 14194
= 13354 1
= 13354 59
subst 14210 6 8981 11423 14011
subst 14209 14074 14067 14124 14211
refl 14206
law 14213
subst 14208 12633 14067 14212 14214
= 14033 14020
= 14032 1
= 14032 9321
subst 14218 6 8981 11423 14050
subst 14217 14075 14059 14109 14219
refl 14017
law 14221
subst 14216 13957 14059 14220 14222
subst 14034 14206 14147 14215 14223
subst 14034 14147 14061 14205 14224
subst 14034 14061 14035 14146 14225
subst 14034 14035 14018 14058 14226
mp 14019 14031 14227
mp 13991 14016 14228
mp 2156 1621 14229
intro 14230
gen 14231
mp 116 1621 14232
intro 14233
dne 14234
intro 14235
intro 14236
gen 14237
gen 14238
gen 14239
mp 227 13990 14240
intro 14241
+ 5 193
= 14243 0
= 193 0
imp 14244 14245
imp 217 14246
all 14247
= 11439 0
= 0 0
imp 14249 14250
ind 217
refl 0
law 14253
intro 14254
mp 14251 14252 14255
= 9 0
nz 8
law 14258
s 18
= 14260 1
+ 17 6
= 1 14262
addS 5 1
law 14264
refl 14243
law 14266
subst 14263 14243 9 14265 14267
subst 14261 14243 0 1621 14268
mp 14257 14259 14269
intro 14270
dne 14271
intro 14272
intro 14273
gen 14274
mp 14248 14256 14275
gen 14276
mp 219 14242 14277
intro 14278
spec 4656 1 4657
spec 10446 5 14280
spec 5673 1 5674
mp 108 14282 1621
mp 187 14283 1621
mp 186 14281 14284
mp 204 14285 1621
mp 6792 6793 14286
intro 14287
dne 14288
intro 14289
intro 14290
gen 14291
gen 14292
mp 215 14279 14293
intro 14294
mp 192 12948 1621
spec 1303 1 1621
+ 636 5
= 14298 1
= 1 133
refl 135
law 14301
subst 14300 135 17 1621 14302
subst 1626 17 135 14303 1629
= 14298 128
+ 51 6548
+ 112 193
+ 127 6
= 1 14308
= 14308 1
+ 112 313
+ 127 8981
= 14312 1
+ 51 113
+ 51 6353
= 14315 313
refl 14314
law 14317
subst 14316 113 6548 14142 14318
+ 127 313
+ 51 128
= 14320 14321
spec 9230 51 9231
spec 14322 1 14323
subst 14313 14314 14306 14319 14324
= 14308 128
refl 14307
law 14327
subst 14326 193 313 11453 14328
subst 14310 14311 14306 14325 14329
subst 14309 14307 14306 14330 14328
+ 9615 1
+ 8962 5
= 14333 1
+ 8962 1
= 14335 14321
spec 10852 112 10853
spec 14336 1 14337
subst 14334 14314 14306 14319 14338
= 14298 13
refl 740
law 14341
subst 14340 380 9615 9840 14342
subst 14299 14332 14306 14339 14343
subst 14299 14306 14307 14331 14344
subst 14305 193 5 12187 14345
subst 14299 135 17 14304 14346
mp 1264 14297 14347
intro 14348
mp 1305 1621 14349
intro 14350
gen 14351
mp 196 14296 14352
intro 14353
dne 14354
mp 1267 1621 14355
intro 14356
= 112 113
= 1 9826
refl 11409
law 14360
subst 14359 11409 17 11814 14361
subst 14358 0 1 12951 14362
subst 4940 25 5 1621 14363
mp 37 1621 14364
intro 14365
dne 14366
mp 1267 1621 14367
intro 14368
mp 192 14357 14369
intro 14370
dne 14371
mp 1267 1621 14372
intro 14373
gen 14374
mp 107 1621 14375
intro 14376
dne 14377
intro 14378
intro 14379
gen 14380
gen 14381
mp 211 14295 14382
intro 14383
= 8 168
imp 14385 89
all 14386
imp 14387 89
imp 238 14388
all 14389
imp 206 14390
all 14391
imp 97 89
imp 14393 13284
all 14394
ind 206
mp 97 1621 10452
intro 14397
dne 14398
intro 14399
gen 14400
mp 14395 14396 14401
= 25 380
imp 14403 89
all 14404
imp 14405 89
spec 175 1 1621
spec 174 17 14407
spec 13952 1 1621
= 637 6
imp 14410 89
all 14411
imp 14412 89
imp 710 14413
spec 175 17 1621
spec 14414 1 14415
mp 121 14416 1621
subst 4653 193 5 12187 14417
mp 1267 1621 14418
intro 14419
mp 369 14409 14420
mp 361 14408 14421
subst 13341 193 5 12187 14422
mp 14406 1621 14423
intro 14424
gen 14425
mp 196 14296 14426
intro 14427
dne 14428
mp 14388 1621 14429
intro 14430
spec 97 6 1621
subst 13268 0 1 12951 14432
mp 14388 1621 14433
intro 14434
mp 192 14431 14435
intro 14436
dne 14437
intro 14438
gen 14439
intro 14440
gen 14441
mp 14392 14402 14442
mp 207 14384 14443
intro 14444
imp 14245 89
= 6 193
imp 14447 89
all 14448
imp 14449 89
imp 14446 14450
imp 198 14451
all 14452
imp 14250 89
= 0 193
imp 14455 89
all 14456
imp 14457 89
imp 14454 14458
ind 198
mp 14250 1621 14254
intro 14461
dne 14462
intro 14463
mp 14459 14460 14464
= 193 193
spec 14448 1 1621
refl 193
law 14468
mp 14466 14467 14469
intro 14470
intro 14471
intro 14472
gen 14473
mp 14453 14465 14474
mp 199 14445 14475
intro 14476
mp 186 14281 1621
spec 110 1 1621
spec 109 5 14479
subst 1631 5 1 1621 2015
mp 3405 14480 14481
mp 204 14478 14482
mp 6792 6793 14483
intro 14484
intro 14485
gen 14486
gen 14487
mp 190 14477 14488
intro 14489
nz 1
law 14491
= 14243 11407
+ 1 6
= 14494 11439
= 6 0
imp 14495 14496
+ 1 168
= 14498 13
= 168 5
imp 14499 14500
all 14501
spec 46 193 1621
spec 14502 0 14503
spec 14497 5 14504
= 14262 1
= 1 11409
refl 11407
law 14508
subst 14507 11407 5 11413 14509
subst 11385 5 11407 14510 1621
+ 17 8981
= 14512 1
+ 17 313
= 14514 11395
spec 9071 51 9072
spec 14515 1 14516
subst 14513 10304 11382 11393 14517
= 14262 25
subst 14519 193 313 11453 14267
subst 14506 10303 11382 14518 14520
subst 14506 11382 7 11428 14521
subst 14506 7 11407 14511 14522
mp 14493 14505 14523
mp 14245 14492 14524
mp 89 1621 14525
intro 14526
gen 14527
mp 179 1621 14528
intro 14529
dne 14530
intro 14531
gen 14532
mp 182 14490 14533
intro 14534
spec 13625 1 1621
+ 380 5
= 14537 193
= 1 135
refl 25
law 14540
subst 14539 25 5 1621 14541
subst 1631 5 25 14542 2015
= 14537 1
+ 51 42
s 25
s 135
= 1 14547
= 14547 1
+ 42 51
+ 5 112
+ 14551 51
= 14552 1
+ 1 11386
spec 10305 17 10307
+ 1 11404
+ 5 9822
= 14557 8
refl 14556
law 14559
subst 14558 11404 11386 11809 14560
+ 14551 1
= 14562 9069
spec 22 17 8762
spec 14563 51 14564
subst 14553 14556 14554 14561 14565
subst 14553 14554 14545 14555 14566
s 42
= 1 14552
+ 42 0
s 14570
+ 14551 0
s 14572
= 14573 193
add0 42
law 14575
refl 14571
law 14577
subst 14574 14570 42 14576 14578
addS 42 0
law 14580
subst 14553 14571 14568 14579 14581
refl 14550
law 14583
subst 14569 14550 14568 14582 14584
= 14547 193
spec 6549 1 6550
refl 14546
law 14588
subst 14586 25 42 14587 14589
subst 14549 14568 14550 14585 14590
subst 14549 14550 14545 14567 14591
subst 14548 14546 14545 14592 14589
+ 9615 5
= 14594 1
+ 51 135
= 14596 313
refl 11395
law 14598
subst 14597 25 42 14587 14599
= 14332 14314
spec 10852 17 10853
spec 14601 1 14602
subst 14595 11395 14545 14600 14603
= 14537 13
refl 169
law 14606
subst 14605 168 11386 11824 14607
subst 14544 11394 14545 14604 14608
subst 14544 14545 14546 14593 14609
subst 14538 25 5 14543 14610
mp 170 14536 14611
intro 14612
mp 13627 1621 14613
intro 14614
gen 14615
mp 107 1621 14616
intro 14617
dne 14618
intro 14619
gen 14620
gen 14621
mp 176 14535 14622
intro 14623
spec 130 1 1621
+ 113 5
= 14626 18
= 9538 113
= 6353 112
imp 14628 14629
= 6227 8
= 6226 5
imp 14631 14632
all 14633
spec 40 113 1621
spec 14634 17 14635
spec 14630 5 14636
+ 6353 17
= 14638 1
+ 1 14551
+ 133 5
= 1 14641
= 14641 1
+ 17 127
+ 14644 5
= 14645 1
+ 5 6548
spec 32 112 9087
+ 17 6353
= 14649 25
refl 9069
law 14651
subst 14650 113 6548 14142 14652
+ 14644 1
+ 17 128
= 14654 14655
spec 8720 112 8721
spec 14656 1 14657
subst 14646 9069 14647 14653 14658
subst 14646 14647 14640 14648 14659
= 14641 13
spec 9218 5 9219
refl 159
law 14663
subst 14661 135 14551 14662 14664
subst 14643 14562 14640 14660 14665
subst 14642 159 14640 14666 14664
+ 6548 5
+ 14064 17
= 14669 1
+ 1 135
+ 5 133
= 14672 8
refl 14671
law 14674
subst 14673 135 14551 14662 14675
+ 14064 1
= 14677 9239
spec 22 112 8762
spec 14678 5 14679
subst 14670 14671 14640 14676 14680
= 14638 42
refl 14626
law 14683
subst 14682 113 6548 14142 14684
subst 14639 14668 14640 14681 14685
subst 14639 14640 159 14667 14686
subst 14639 159 18 1621 14687
mp 14627 14637 14688
mp 114 14625 14689
intro 14690
mp 132 1621 14691
intro 14692
gen 14693
mp 162 1621 14694
intro 14695
dne 14696
intro 14697
gen 14698
gen 14699
gen 14700
mp 167 14624 14701
intro 14702
* 446 112
+ 14704 1
= 14705 146
imp 14706 89
all 14707
imp 14708 89
* 590 127
+ 14710 1
= 14711 14704
imp 14712 89
all 14713
imp 14714 89
+ 9448 9321
+ 14704 14716
= 14717 146
spec 14713 14716 1621
+ 9471 64
+ 14710 14720
= 14721 2326
= 1 8611
refl 553
law 14724
subst 14723 553 127 1621 14725
subst 3764 127 553 14726 3927
* 8611 5
+ 9471 14728
+ 14710 14729
* 8611 1
= 14730 14731
= 1 6353
refl 113
law 14734
subst 14733 113 17 1621 14735
subst 1626 17 113 14736 1629
= 14730 1
+ 9448 9586
+ 3696 14739
+ 64 14740
* 553 113
* 8611 6353
= 1 14743
= 14743 1
+ 5 446
* 14746 6548
+ 17 590
* 14748 14064
= 14749 1
+ 64 9448
+ 3696 9586
+ 14751 14752
+ 2292 9471
* 127 590
+ 3330 14755
+ 14754 14756
= 14757 1
+ 9448 14752
+ 64 14759
+ 9471 14756
+ 2292 14761
= 14762 9489
+ 9471 8690
+ 3330 10837
= 14764 14765
spec 11868 3696 11869
spec 14766 9586 14767
refl 14760
law 14769
subst 14763 14759 14740 14768 14770
+ 14754 1
= 14772 14164
spec 9606 9448 9607
spec 14773 14752 14774
subst 14758 14760 14741 14771 14775
* 5 6548
* 446 6548
+ 14777 14778
* 17 14064
* 590 14064
+ 14780 14781
= 14782 1
+ 14751 14778
+ 14754 14781
= 14785 14772
= 14781 1
+ 8978 14704
+ 3338 14710
= 14789 1
+ 3696 14704
+ 3330 14710
= 14792 8690
spec 2303 112 2304
refl 14791
law 14795
subst 14793 14704 9586 14794 14796
+ 1 14710
= 14789 14798
refl 14788
law 14800
subst 14799 8978 3696 9303 14801
subst 14790 14791 14752 14797 14802
* 590 8
+ 3338 2275
= 14804 14805
* 597 8
+ 2336 2274
= 14807 14808
all 14809
spec 74 446 1621
spec 14810 1 14811
spec 14806 112 14812
subst 14787 14788 14752 14803 14813
refl 14784
law 14815
subst 14786 14778 14752 14814 14816
+ 1 14781
= 14782 14818
= 14780 1
+ 59 9448
+ 69 9471
= 14822 11688
refl 14821
law 14824
subst 14823 59 64 10897 14825
spec 8830 1 8831
spec 72 112 14827
subst 14820 14821 14751 14826 14828
refl 14779
law 14830
subst 14819 14777 14751 14829 14831
subst 14783 14784 14753 14817 14832
* 14748 1
+ 70 2275
= 14834 14835
* 135 1
+ 335 59
= 14837 14838
all 14839
spec 80 5 1621
spec 14840 446 14841
spec 14836 6548 14842
subst 14750 14779 14753 14833 14843
subst 14750 14753 14741 14776 14844
* 14746 113
* 14748 6353
= 14847 14834
refl 14846
law 14849
subst 14848 113 6548 14142 14850
* 1 6353
= 14743 14852
spec 8924 5 8925
refl 14742
law 14855
subst 14853 553 14746 14854 14856
subst 14745 14846 14747 14851 14857
subst 14745 14747 14741 14845 14858
subst 14744 14742 14741 14859 14856
+ 3696 9448
+ 64 14861
+ 9586 14862
+ 3330 9471
+ 2292 14864
+ 14755 14865
= 14866 1
+ 9586 14861
+ 64 14868
+ 14755 14864
+ 2292 14870
= 14871 9489
= 14870 1
+ 9586 9448
+ 3696 14874
+ 14755 9471
+ 3330 14876
= 14877 8690
+ 14755 1
+ 1 14755
= 14879 14880
spec 15 9586 1621
spec 14881 9448 14882
refl 14875
law 14884
subst 14878 14874 14739 14883 14885
+ 14755 8690
+ 3330 14879
= 14887 14888
* 446 597
+ 14890 8
+ 14890 1
+ 5 14892
= 14891 14893
all 14894
spec 34 9586 1621
spec 14895 3696 14896
spec 14889 9448 14897
subst 14873 14875 14740 14886 14898
refl 14869
law 14900
subst 14872 14868 14740 14899 14901
+ 14755 9489
+ 2292 14879
= 14903 14904
spec 14895 64 14896
spec 14905 14861 14906
subst 14867 14869 14741 14902 14907
* 553 1
+ 9448 14909
+ 9586 14910
+ 14755 14729
= 14912 14879
= 14729 1
+ 64 3696
+ 9448 14915
+ 2292 3330
+ 9471 14917
= 14918 1
+ 9448 3696
+ 64 14920
+ 9471 3330
+ 2292 14922
= 14923 9489
spec 11689 3696 11690
refl 14921
law 14926
subst 14924 14920 14861 14925 14927
spec 14165 3696 14166
subst 14919 14921 14862 14928 14929
= 14729 10837
= 14728 1
* 14746 1
* 14748 5
= 14934 1
+ 59 8978
+ 69 3338
= 14937 1
+ 64 8978
+ 2292 3338
= 14940 9489
refl 14939
law 14942
subst 14941 8978 3696 9303 14943
= 14937 9307
refl 14936
law 14946
subst 14945 59 64 10897 14947
subst 14938 14939 14915 14944 14948
spec 14836 1 14842
subst 14935 14936 14915 14949 14950
= 14728 64
refl 14909
law 14953
subst 14952 553 14746 14854 14954
subst 14932 14933 14915 14951 14955
refl 14910
law 14957
subst 14931 14909 14915 14956 14958
subst 14914 14916 14862 14930 14959
refl 14911
law 14961
subst 14913 14910 14862 14960 14962
+ 1 14729
= 14730 14964
+ 14704 14910
refl 14966
law 14967
subst 14965 14704 9586 14794 14968
subst 14738 14911 14863 14963 14969
subst 14738 14863 14741 14908 14970
subst 14738 14741 14742 14860 14971
subst 14732 113 17 14737 14972
subst 14722 553 127 14727 14973
mp 14718 14719 14974
intro 14975
mp 14715 1621 14976
intro 14977
gen 14978
mp 116 1621 14979
intro 14980
dne 14981
mp 14709 1621 14982
intro 14983
gen 14984
mp 131 1621 14985
intro 14986
dne 14987
intro 14988
intro 14989
gen 14990
gen 14991
gen 14992
gen 14993
mp 158 14703 14994
intro 14995
+ 1177 1
= 14997 133
imp 14998 89
all 14999
imp 15000 89
+ 590 127
+ 15002 1
= 15003 1177
imp 15004 89
all 15005
imp 15006 89
+ 1177 8
= 15008 133
spec 15005 8 1621
+ 15002 18
= 15011 6548
+ 8611 1
= 15011 15013
= 15011 1
+ 112 446
+ 5 15016
+ 1 15017
+ 553 113
+ 8611 6353
= 1 15020
= 15020 1
+ 14746 6548
+ 14748 14064
= 15024 1
+ 1 15016
+ 5 15026
spec 32 15016 9087
+ 446 6548
+ 5 15029
+ 590 14064
+ 17 15031
= 15032 25
= 15031 1
+ 1 1177
+ 5 15002
= 15036 8
spec 8924 112 8925
refl 15035
law 15039
subst 15037 1177 15016 15038 15040
+ 590 8
+ 5 1030
= 15042 15043
+ 597 8
+ 5 1439
= 15045 15046
all 15047
spec 34 446 1621
spec 15048 1 15049
spec 15044 112 15050
subst 15034 15035 15026 15041 15051
refl 15030
law 15053
subst 15033 15029 15026 15052 15054
+ 14748 1
+ 17 1030
= 15056 15057
spec 8720 446 8721
spec 15058 6548 15059
subst 15025 15030 15027 15055 15060
subst 15025 15027 15018 15028 15061
+ 14746 113
+ 14748 6353
= 15064 15056
refl 15063
law 15066
subst 15065 113 6548 14142 15067
+ 1 6353
= 15020 15069
refl 15019
law 15071
subst 15070 553 14746 14854 15072
subst 15022 15063 15023 15068 15073
subst 15022 15023 15018 15062 15074
subst 15021 15019 15018 15075 15072
+ 15016 13
+ 127 590
+ 15078 8771
= 15079 1
+ 1 14746
+ 112 15081
+ 5 14748
+ 127 15083
= 15084 1
+ 112 14746
+ 1 15086
+ 127 14748
+ 5 15088
= 15089 8
+ 127 25
= 15091 14655
spec 9230 5 9231
spec 15092 446 15093
refl 15087
law 15095
subst 15090 15086 15017 15094 15096
spec 9240 14746 9241
subst 15085 15087 15018 15097 15098
+ 446 13
+ 112 15100
+ 590 8771
+ 127 15102
= 15103 128
= 15102 1
+ 1 553
+ 5 8611
= 15107 8
refl 15106
law 15109
subst 15108 553 14746 14854 15110
spec 15044 5 15050
subst 15105 15106 15081 15111 15112
refl 15101
law 15114
subst 15104 15100 15081 15113 15115
+ 15078 1
+ 127 1030
= 15117 15118
+ 553 1
= 15120 9227
all 15121
spec 23 112 1621
spec 15122 446 15123
spec 15119 13 15124
subst 15080 15101 15082 15116 15125
subst 15080 15082 15018 15099 15126
+ 15016 8
+ 15078 18
= 15129 15117
refl 15128
law 15131
subst 15130 8 13 9029 15132
+ 1 18
= 15011 15134
refl 15008
law 15136
subst 15135 1177 15016 15038 15137
subst 15015 15128 15077 15133 15138
subst 15015 15077 15018 15127 15139
subst 15015 15018 15019 15076 15140
subst 15014 113 17 14737 15141
subst 15012 553 127 14727 15142
mp 15009 15010 15143
intro 15144
mp 15007 1621 15145
intro 15146
gen 15147
mp 116 1621 15148
intro 15149
dne 15150
mp 15001 1621 15151
intro 15152
gen 15153
mp 131 1621 15154
intro 15155
dne 15156
intro 15157
intro 15158
gen 15159
gen 15160
gen 15161
gen 15162
mp 145 14996 15163
intro 15164
= 9238 17
spec 13540 8 1621
+ 446 18
= 15168 1
= 15168 13
= 1 6226
subst 15171 6353 112 1621 6360
refl 112
law 15173
subst 10639 112 6353 15172 15174
+ 1 14064
+ 6226 5
= 1 15177
= 15177 1
+ 6545 5
= 15180 1
+ 5 3902
spec 32 127 9087
+ 17 553
= 15184 25
spec 8994 1 8995
refl 9239
law 15187
subst 15185 128 3902 15186 15188
+ 6545 1
+ 17 1519
= 15190 15191
spec 8720 127 8721
spec 15192 1 15193
subst 15181 9239 15182 15189 15194
subst 15181 15182 15176 15183 15195
= 15177 13
spec 8994 5 8995
refl 9538
law 15199
subst 15197 6353 14064 15198 15200
subst 15179 14677 15176 15196 15201
subst 15178 9538 15176 15202 15200
+ 127 13
+ 446 8771
= 15205 1
+ 5 6226
= 15207 8
refl 15069
law 15209
subst 15208 6353 14064 15198 15210
all 15044
spec 34 127 1621
spec 15212 1 15213
spec 9229 5 15214
subst 15206 15069 15176 15211 15215
= 15168 1519
refl 9238
law 15218
subst 15217 8 13 9029 15219
subst 15169 15204 15176 15216 15220
subst 15169 15176 9538 15203 15221
subst 15170 6353 112 15175 15222
subst 15169 113 17 14737 15223
mp 15166 15167 15224
intro 15225
mp 13542 1621 15226
intro 15227
gen 15228
mp 116 1621 15229
intro 15230
dne 15231
mp 8287 1621 15232
intro 15233
gen 15234
mp 116 1621 15235
intro 15236
dne 15237
intro 15238
intro 15239
gen 15240
gen 15241
gen 15242
mp 126 15165 15243
intro 15244
= 11407 1
spec 106 0 1621
= 11409 1
subst 15248 5 1 1621 11413
mp 15246 15247 15249
intro 15250
intro 15251
gen 15252
gen 15253
mp 111 15245 15254
intro 15255
= 11434 193
spec 100 51 1621
= 1 6
subst 15259 193 313 11453 14469
subst 11438 313 193 15260 11436
mp 15257 15258 15261
intro 15262
gen 15263
mp 103 15256 15264
intro 15265
spec 95 1 1621
spec 3 1 1621
mp 3 15267 15268
intro 15269
gen 15270
mp 98 15266 15271
intro 15272
= 11439 1
spec 90 0 1621
mp 15274 15275 11443
intro 15276
gen 15277
mp 93 15273 15278
intro 15279
* 69 193
* 17 221
= 15281 15282
imp 84 15283
all 15284
* 59 0
* 1 0
* 5 15287
= 15286 15288
ind 84
* 69 0
= 15291 1
* 5 0
* 17 0
= 15294 70
= 1 15293
mul0 1
law 15297
refl 15287
law 15299
subst 15296 15287 0 15298 15300
refl 15293
law 15302
subst 15295 0 15287 15301 15303
= 1 15294
mul0 5
law 15306
subst 15305 15293 0 15307 15303
subst 2169 15293 15288 15304 15308
mul0 59
law 15310
subst 15292 0 15288 15309 15311
mp 15289 15290 15312
* 430 6
= 15314 1
+ 82 69
* 430 5
+ 15317 430
= 15318 1
+ 83 69
+ 12110 430
= 15321 1
+ 59 5
* 17 15323
+ 69 17
* 112 15325
= 15326 335
= 1 14038
mulS 5 1
law 15329
refl 221
law 15331
subst 15328 221 15323 15330 15332
refl 15324
law 15334
subst 15327 15323 221 15333 15335
= 1 15326
+ 69 1
* 112 15338
+ 12110 335
= 15339 15340
spec 9674 59 9675
spec 15341 5 15342
subst 15337 15324 15320 15343 15335
subst 15322 15324 15282 15336 15344
= 15318 11191
refl 15316
law 15347
subst 15346 82 83 1621 15348
subst 15319 15320 15282 15345 15349
mulS 69 1
law 15351
subst 15315 15316 15282 15350 15352
intro 15353
gen 15354
mp 15285 15313 15355
gen 15356
gen 15357
mp 87 15280 15358
intro 15359
+ 112 17
* 15361 5
= 15362 1
* 1 18
* 5 15361
= 15365 1
+ 1624 64
+ 9448 2292
= 15368 1
+ 70 64
+ 148 2292
+ 148 1
= 15371 15372
spec 66 1 1621
spec 65 5 15374
refl 15370
law 15376
subst 15373 64 59 15375 15377
= 15368 14118
spec 65 17 15374
refl 15367
law 15381
subst 15379 1624 70 15380 15382
subst 15369 15370 77 15378 15383
* 5 113
+ 9448 59
= 15385 15386
spec 73 17 8867
spec 15387 5 15388
subst 15366 15367 77 15384 15389
* 15361 1
* 1 15361
= 15391 15392
spec 66 18 1621
spec 15393 1 15394
subst 15363 15364 77 15390 15395
gen 15396
gen 15397
gen 15398
mp 81 15360 15399
intro 15400
* 17 14243
+ 69 220
= 15402 15403
imp 72 15404
all 15405
* 5 11439
+ 59 15293
= 15407 15408
ind 72
* 17 11407
= 15411 1
= 69 1
+ 59 0
+ 69 0
= 15415 15338
refl 15414
law 15417
subst 15416 0 15293 15308 15418
= 1 15415
add0 59
law 15421
subst 15420 15414 59 15422 15418
subst 15413 15414 15408 15419 15423
= 15411 70
refl 15407
law 15426
subst 15425 11439 1 11443 15427
subst 15412 59 15408 15424 15428
mp 15409 15410 15429
* 112 14262
= 15431 1
* 17 9
* 112 14260
= 15434 1
+ 68 17
* 112 18
+ 15437 112
= 15438 1
+ 71 17
+ 430 148
+ 15441 112
= 15442 1
+ 70 17
+ 69 15444
+ 148 112
+ 430 15446
+ 430 1
= 15447 15448
mulS 17 1
law 15450
subst 13958 220 15444 15451 13960
refl 15445
law 15453
subst 15449 15444 220 15452 15454
+ 15441 1
+ 430 15372
= 15456 15457
+ 3576 5
+ 15459 1
+ 3576 8
= 15460 15461
all 15462
spec 23 69 1621
spec 15463 70 15464
spec 15458 17 15465
subst 15443 15445 15403 15455 15466
= 15438 6548
refl 15436
law 15469
subst 15468 68 71 1621 15470
subst 15439 15440 15403 15467 15471
mulS 17 8
law 15473
subst 15435 15436 15403 15472 15474
= 15431 335
refl 15402
law 15477
subst 15476 14243 9 14265 15478
subst 15432 15433 15403 15475 15479
intro 15480
gen 15481
mp 15406 15430 15482
gen 15483
gen 15484
mp 75 15401 15485
intro 15486
= 221 12971
imp 65 15488
all 15489
= 15287 48
ind 65
= 15293 1
* 0 5
= 1 15494
spec 49 1 1621
refl 48
law 15497
subst 15495 48 0 15496 15498
subst 15493 0 48 15499 15298
mp 15491 15492 15500
= 14038 1
= 15325 1
+ 64 5
= 1 5689
spec 62 1 1621
spec 61 5 15506
refl 12971
law 15508
subst 15505 12971 15504 15507 15509
= 15325 42
refl 15323
law 15512
subst 15511 59 64 1621 15513
subst 15503 15504 12971 15510 15514
subst 15502 15323 12971 15515 15330
intro 15516
gen 15517
mp 15490 15501 15518
gen 15519
mp 67 15487 15520
intro 15521
* 6 193
+ 221 193
= 15523 15524
imp 61 15525
all 15526
+ 15287 0
= 13094 15528
ind 61
= 13098 1
+ 15293 0
= 1 15532
add0 15287
law 15534
refl 15528
law 15536
subst 15533 15528 15287 15535 15537
subst 2169 15287 15528 15538 15301
subst 15531 0 15528 15539 13102
mp 15529 15530 15540
* 168 6
= 15542 1
+ 278 168
= 15544 1
+ 60 6
+ 69 5
+ 15547 168
= 15548 1
+ 60 5
s 15550
+ 15547 17
s 15552
= 15553 1
+ 15323 1
s 15555
+ 15325 5
s 15557
= 15558 1
+ 15323 193
+ 15325 6
= 15561 14494
refl 15560
law 15563
subst 15562 15323 221 15333 15564
= 1 15561
addS 15323 1
law 15567
subst 15566 15560 15556 15568 15564
subst 15559 15560 15524 15565 15569
= 15553 193
+ 15547 1
+ 15338 5
= 15572 15573
+ 523 1
+ 15448 5
= 15575 15576
all 15577
spec 29 59 1621
spec 15578 1 15579
spec 15574 5 15580
refl 15551
law 15582
subst 15571 15550 15555 15581 15583
subst 15554 15556 15524 15570 15584
addS 60 5
law 15586
subst 15549 15551 15524 15585 15587
= 15544 14498
subst 15589 58 60 1621 13222
subst 15545 15546 15524 15588 15590
mulS 6 1
law 15592
subst 15543 13220 15524 15591 15593
intro 15594
gen 15595
mp 15527 15541 15596
gen 15597
mp 63 15522 15598
intro 15599
* 51 193
= 15601 193
imp 56 15602
all 15603
* 51 0
= 15605 0
ind 56
mul0 51
law 15608
mp 15606 15607 15609
* 51 6
= 15611 1
+ 55 51
+ 244 51
= 15614 1
+ 55 0
s 15616
+ 244 0
s 15618
= 15619 1
s 55
= 245 193
refl 15621
law 15623
subst 15622 55 1 1621 15624
= 15619 193
add0 55
law 15627
refl 15617
law 15629
subst 15626 15616 55 15628 15630
subst 15620 15621 193 15625 15631
addS 55 0
law 15633
subst 15615 15617 193 15632 15634
mulS 51 1
law 15636
subst 15612 15613 193 15635 15637
intro 15638
gen 15639
mp 15604 15610 15640
mp 57 15600 15641
intro 15642
= 8813 1
+ 15287 1
+ 15293 5
= 15646 1
= 15646 13
refl 15645
law 15649
subst 15648 15287 0 15298 15650
subst 15647 2 1 15268 15651
mulS 1 0
law 15653
subst 15644 15645 1 15652 15654
gen 15655
mp 54 15643 15656
intro 15657
* 0 193
= 15659 0
imp 49 15660
all 15661
* 0 0
= 15663 0
ind 49
mul0 0
law 15666
mp 15664 15665 15667
* 0 6
= 15669 1
+ 48 0
+ 15494 0
= 15672 1
add0 48
law 15674
subst 15673 48 0 1621 15675
mulS 0 1
law 15677
subst 15670 15671 0 15676 15678
intro 15679
gen 15680
mp 15662 15668 15681
mp 50 15658 15682
intro 15683
= 113 25
imp 15685 2156
= 128 8
imp 15687 13971
all 15688
spec 40 17 1621
spec 15689 5 15690
spec 15686 1 15691
= 135 1
= 14551 1
spec 14 5 11435
subst 15694 13 8 15695 1621
subst 15693 42 8 15696 14587
mp 36 15692 15697
intro 15698
gen 15699
gen 15700
gen 15701
mp 47 15684 15702
intro 15703
+ 17 193
= 15705 14243
imp 15706 37
imp 38 15707
all 15708
= 11407 11439
imp 15710 104
ind 38
subst 15248 11439 1 11443 1621
subst 1499 11407 1 15713 14510
intro 15714
mp 15711 15712 15715
= 14546 9
inj 25 8
law 15718
+ 112 6
= 15720 1
subst 15721 14243 9 14265 1621
= 1 15720
addS 17 1
law 15724
refl 15705
law 15726
subst 15723 15705 14546 15725 15727
subst 14549 15705 9 15722 15728
mp 15717 15719 15729
mp 36 1621 15730
intro 15731
intro 15732
gen 15733
mp 15709 15716 15734
gen 15735
gen 15736
mp 41 15704 15737
intro 15738
+ 112 18
= 15740 1
+ 15361 5
= 15742 1
+ 8771 1
+ 17 112
+ 15745 1
= 15746 9516
spec 8720 17 8721
spec 15747 1 15748
= 15742 13
spec 6549 5 6550
refl 19
law 15752
subst 15750 18 8771 15751 15753
subst 15743 15744 31 15749 15754
= 1 15742
+ 15361 1
= 15757 9515
spec 9540 5 9541
spec 15758 1 15759
subst 15756 19 20 15760 15753
subst 15741 19 31 15755 15761
gen 15762
gen 15763
gen 15764
mp 35 15739 15765
intro 15766
+ 17 13
+ 135 17
= 1 15769
spec 9540 1 9541
spec 8719 5 15771
refl 26
law 15773
subst 15770 26 15768 15772 15774
= 15740 113
refl 20
law 15777
subst 15776 8 13 9029 15778
subst 15741 15768 26 15775 15779
subst 15743 20 26 15780 15760
gen 15781
gen 15782
gen 15783
mp 30 15767 15784
intro 15785
+ 18 193
+ 17 14243
= 15787 15788
imp 21 15789
all 15790
+ 8 0
+ 5 11439
= 15792 15793
ind 21
+ 18 0
= 15796 1
= 18 25
= 1 11407
refl 11439
law 15800
subst 15799 11439 1 11443 15801
refl 8
law 15803
subst 15798 1 11439 15802 15804
add0 8
law 15806
subst 15797 8 15793 15805 15807
mp 15794 15795 15808
+ 15361 6
= 15810 1
s 19
s 15742
= 15813 1
s 20
s 15740
= 15816 1
+ 17 9
+ 112 14260
= 15819 113
refl 15818
law 15821
subst 15820 9 14243 14268 15822
= 1 15819
addS 17 8
law 15825
subst 15824 15818 15815 15826 15822
subst 15817 15818 15788 15823 15827
= 15813 193
refl 15812
law 15830
subst 15829 19 20 1621 15831
subst 15814 15815 15788 15828 15832
addS 18 1
law 15834
subst 15811 15812 15788 15833 15835
intro 15836
gen 15837
mp 15791 15809 15838
gen 15839
gen 15840
mp 24 15786 15841
intro 15842
= 14243 11377
imp 14 15844
all 15845
= 11439 2
ind 14
+ 0 5
= 1 15849
refl 2
law 15851
subst 15850 2 1 15268 15852
subst 15246 1 2 15853 11443
mp 15847 15848 15854
s 13
= 1 11380
spec 11 1 1621
spec 10 5 15858
subst 15857 11377 15856 15859 11455
= 14260 193
refl 9
law 15862
subst 15861 8 13 1621 15863
subst 14261 15856 11377 15860 15864
subst 14506 9 11377 15865 14265
intro 15866
gen 15867
mp 15846 15855 15868
gen 15869
mp 16 15843 15870
intro 15871
+ 6 193
s 14243
= 15873 15874
imp 10 15875
all 15876
+ 193 0
= 15878 11440
ind 10
+ 6 0
= 15881 1
subst 14447 1 11439 15802 14469
add0 193
law 15884
subst 15882 193 11440 15883 15885
mp 15879 15880 15886
+ 168 6
= 15888 1
s 7
s 11383
= 15891 1
s 9
s 14260
= 15894 193
refl 15893
law 15896
subst 15895 9 14243 14268 15897
= 15891 193
refl 15890
law 15900
subst 15899 7 9 1621 15901
subst 15892 15893 15874 15898 15902
addS 6 1
law 15904
subst 15889 15890 15874 15903 15905
intro 15906
gen 15907
mp 15877 15887 15908
gen 15909
mp 12 15872 15910
intro 15911
+ 0 193
= 15913 193
imp 3 15914
all 15915
+ 0 0
= 15917 0
ind 3
add0 0
law 15920
mp 15918 15919 15921
+ 0 6
= 15923 1
s 2
s 15849
= 15926 193
refl 15925
law 15928
subst 15927 2 1 1621 15929
addS 0 1
law 15931
subst 15924 15925 193 15930 15932
intro 15933
gen 15934
mp 15916 15922 15935
mp 4 15912 15936"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((((∀ n4 : Nat, ((n0 = (n4 + n4)) → False)) → False) → False) → ((((((∀ n4 : Nat, ((((Nat.succ n0) + n4) = n1) → False)) → False) → (n3 = 0)) → ((((∀ n4 : Nat, (((n1 + n4) = n0) → False)) → False) → ((∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((∀ n7 : Nat, (((((n1 + n4) = n0) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n0) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n1) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, ((((Nat.succ n10) + n12) = n4) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, ((((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n12 : Nat, ((n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))) → False)) → False) → False)) → False))))) → (((((∀ n10 : Nat, ((((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n6 * n7) * n3) = n5) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n4 : Nat, (((∀ n5 : Nat, (((((∀ n6 : Nat, ((((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n0) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n0 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n0 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n7 : Nat, ((n0 = (n7 + n7)) → False)) → False) → (n4 = n6)) → (((((∀ n7 : Nat, ((n0 = (n7 + n7)) → False)) → False) → False) → (n4 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n2 = (n4 * n5)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = 0)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (((∃ n4 : Nat, (n0 = (n4 + n4))) → False) → ((((∃ n4 : Nat, (((Nat.succ n0) + n4) = n1)) → (n3 = 0)) ∧ ((∃ n4 : Nat, ((n1 + n4) = n0)) → (∃ n4 : Nat, (∃ n5 : Nat, (∃ n6 : Nat, (∃ n7 : Nat, (((n1 + n4) = n0) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n0)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n0) * n9))) + n5)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n1)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n1) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n1) * n9))) + n6)))))))) ∧ ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ (Nat.succ 0)) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + (Nat.succ 0))))) ∧ ((∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (((Nat.succ n10) + n12) = n4)) → (((∃ n12 : Nat, (((Nat.succ n11) + n12) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) → ((∃ n12 : Nat, (((Nat.succ ((Nat.succ n10) * n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n12 : Nat, (n8 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + ((Nat.succ n10) * n11))))))))) ∧ ((∃ n10 : Nat, (((Nat.succ n7) + n10) = (Nat.succ ((Nat.succ n4) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n4) * n9))) + n7)))))))) ∧ (((n6 * n7) * n3) = n5))))))))))) → ((∃ n4 : Nat, (∃ n5 : Nat, ((∃ n6 : Nat, ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n0)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n0 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (((∃ n7 : Nat, (n0 = (n7 + n7))) → (n4 = n6)) ∧ (((∃ n7 : Nat, (n0 = (n7 + n7))) → False) → (n4 = 0))))) ∧ ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (n2 = (n4 * n5)))))) → (n2 = 0)))))))) :=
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
