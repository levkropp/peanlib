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
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
+ 0 1
v n7
= 8 9
imp 10 4
all 11
imp 12 4
v n5
v n3
+ 14 15
= 16 0
imp 13 17
+ 9 1
= 19 0
imp 20 4
all 21
imp 22 4
z
= 15 24
imp 23 25
imp 26 4
imp 18 27
imp 28 4
s 9
+ 30 1
= 31 0
imp 32 4
all 33
imp 34 4
v n2
= 36 24
imp 35 37
v n9
+ 39 15
v n10
= 40 41
s 24
s 43
+ 44 1
v n1
* 43 46
s 47
= 45 48
imp 49 4
all 50
imp 51 4
* 1 48
+ 53 43
= 36 54
imp 55 4
all 56
imp 57 4
imp 58 4
imp 52 59
imp 60 4
s 36
+ 62 1
v n15
= 63 64
imp 65 4
all 66
imp 67 4
s 46
+ 69 1
* 62 15
s 71
= 70 72
imp 73 4
all 74
imp 75 4
v n4
* 1 72
+ 78 46
= 77 79
imp 80 4
all 81
imp 82 4
imp 83 4
imp 76 84
imp 85 4
* 62 46
s 87
+ 88 1
s 62
* 90 15
s 91
= 89 92
imp 93 4
all 94
imp 95 4
* 1 92
+ 97 87
= 77 98
imp 99 4
all 100
imp 101 4
imp 102 4
imp 96 103
imp 104 4
imp 86 105
imp 68 106
all 107
all 108
s 14
+ 110 1
v n13
s 112
* 113 46
s 114
= 111 115
imp 116 4
all 117
imp 118 4
* 1 115
+ 120 14
= 36 121
imp 122 4
all 123
imp 124 4
imp 125 4
imp 119 126
imp 127 4
imp 128 4
imp 109 129
imp 130 4
imp 131 4
imp 61 132
imp 133 4
imp 134 4
all 135
imp 136 4
imp 137 4
all 138
imp 139 4
v n14
= 63 141
imp 142 4
all 143
imp 144 4
imp 145 106
all 146
all 147
s 77
+ 149 1
v n12
s 151
* 152 46
s 153
= 150 154
imp 155 4
all 156
imp 157 4
* 1 154
+ 159 77
= 36 160
imp 161 4
all 162
imp 163 4
imp 164 4
imp 158 165
imp 166 4
imp 167 4
imp 148 168
imp 169 4
imp 170 4
imp 61 171
imp 172 4
imp 173 4
all 174
imp 175 4
imp 176 4
all 177
imp 178 4
v n8
= 63 180
imp 181 4
all 182
imp 183 4
imp 184 106
all 185
all 186
s 15
+ 188 1
s 0
* 190 46
s 191
= 189 192
imp 193 4
all 194
imp 195 4
* 1 192
+ 197 15
= 36 198
imp 199 4
all 200
imp 201 4
imp 202 4
imp 196 203
imp 204 4
imp 205 4
imp 187 206
imp 207 4
imp 208 4
imp 61 209
imp 210 4
imp 211 4
all 212
imp 213 4
imp 214 4
all 215
imp 216 4
* 46 1
* 218 0
= 219 36
imp 220 4
imp 217 221
imp 222 4
imp 223 4
imp 179 224
imp 225 4
imp 226 4
imp 140 227
imp 228 4
imp 229 4
imp 42 230
imp 231 4
imp 232 4
all 233
imp 234 4
imp 235 4
all 236
imp 237 4
imp 238 4
all 239
imp 240 4
imp 241 4
all 242
imp 243 4
imp 13 244
imp 245 4
imp 38 246
imp 247 4
s 41
+ 249 1
+ 39 180
= 250 251
imp 252 4
all 253
imp 254 4
= 1 24
imp 255 256
+ 251 1
= 258 41
imp 259 4
all 260
imp 261 4
v n11
+ 151 263
+ 264 15
= 265 112
v n18
= 63 267
imp 268 4
all 269
imp 270 4
imp 271 106
all 272
all 273
v n16
s 275
* 276 46
s 277
= 111 278
imp 279 4
all 280
imp 281 4
* 1 278
+ 283 14
= 36 284
imp 285 4
all 286
imp 287 4
imp 288 4
imp 282 289
imp 290 4
imp 291 4
imp 274 292
imp 293 4
imp 294 4
imp 61 295
imp 296 4
imp 297 4
all 298
imp 299 4
imp 300 4
all 301
imp 302 4
v n17
+ 304 275
= 63 305
imp 306 4
all 307
imp 308 4
imp 309 106
all 310
all 311
+ 64 141
s 313
* 314 46
s 315
= 150 316
imp 317 4
all 318
imp 319 4
* 1 316
+ 321 77
= 36 322
imp 323 4
all 324
imp 325 4
imp 326 4
imp 320 327
imp 328 4
imp 329 4
imp 312 330
imp 331 4
imp 332 4
imp 61 333
imp 334 4
imp 335 4
all 336
imp 337 4
imp 338 4
all 339
imp 340 4
* 218 77
= 342 36
imp 343 4
imp 217 344
imp 345 4
imp 346 4
imp 341 347
imp 348 4
imp 349 4
imp 303 350
imp 351 4
imp 352 4
imp 266 353
imp 354 4
imp 355 4
all 356
imp 357 4
imp 358 4
all 359
imp 360 4
imp 361 4
all 362
imp 363 4
imp 364 4
all 365
imp 366 4
imp 262 367
imp 368 4
imp 257 369
imp 370 4
= 251 2
imp 372 4
all 373
imp 374 4
= 36 1
imp 375 376
imp 375 4
imp 378 37
imp 379 4
imp 377 380
imp 381 4
imp 382 4
imp 371 383
imp 384 4
imp 385 4
all 386
imp 387 4
+ 180 9
s 389
+ 390 1
= 391 180
imp 392 4
all 393
imp 394 4
imp 395 256
+ 180 1
= 397 389
imp 398 4
all 399
imp 400 4
+ 263 15
+ 263 41
= 402 403
+ 275 64
= 63 405
imp 406 4
all 407
imp 408 4
imp 409 106
all 410
all 411
+ 141 112
s 413
* 414 46
s 415
= 111 416
imp 417 4
all 418
imp 419 4
* 1 416
+ 421 14
= 36 422
imp 423 4
all 424
imp 425 4
imp 426 4
imp 420 427
imp 428 4
imp 429 4
imp 412 430
imp 431 4
imp 432 4
imp 61 433
imp 434 4
imp 435 4
all 436
imp 437 4
imp 438 4
all 439
imp 440 4
= 63 275
imp 442 4
all 443
imp 444 4
imp 445 106
all 446
all 447
s 141
* 449 46
s 450
= 150 451
imp 452 4
all 453
imp 454 4
* 1 451
+ 456 77
= 36 457
imp 458 4
all 459
imp 460 4
imp 461 4
imp 455 462
imp 463 4
imp 464 4
imp 448 465
imp 466 4
imp 467 4
imp 61 468
imp 469 4
imp 470 4
all 471
imp 472 4
imp 473 4
all 474
imp 475 4
imp 476 347
imp 477 4
imp 478 4
imp 441 479
imp 480 4
imp 481 4
imp 404 482
imp 483 4
imp 484 4
all 485
imp 486 4
imp 487 4
all 488
imp 489 4
imp 490 4
all 491
imp 492 4
imp 493 4
all 494
imp 495 4
imp 401 496
imp 497 4
imp 396 498
imp 499 4
= 15 218
imp 501 4
imp 500 502
imp 503 4
imp 504 4
imp 388 505
imp 506 4
imp 507 4
all 508
imp 509 4
imp 510 4
all 511
imp 512 4
= 111 0
imp 514 4
all 515
imp 516 4
imp 517 256
= 8 14
imp 519 4
all 520
imp 521 4
= 40 180
= 63 112
imp 524 4
all 525
imp 526 4
imp 527 106
all 528
all 529
s 263
* 531 46
s 532
= 111 533
imp 534 4
all 535
imp 536 4
* 1 533
+ 538 14
= 36 539
imp 540 4
all 541
imp 542 4
imp 543 4
imp 537 544
imp 545 4
imp 546 4
imp 530 547
imp 548 4
imp 549 4
imp 61 550
imp 551 4
imp 552 4
all 553
imp 554 4
imp 555 4
all 556
imp 557 4
imp 179 347
imp 559 4
imp 560 4
imp 558 561
imp 562 4
imp 563 4
imp 523 564
imp 565 4
imp 566 4
all 567
imp 568 4
imp 569 4
all 570
imp 571 4
imp 572 4
all 573
imp 574 4
imp 575 4
all 576
imp 577 4
imp 522 578
imp 579 4
imp 518 580
imp 581 4
= 46 1
imp 7 583
imp 7 4
= 46 24
imp 585 586
imp 587 4
imp 584 588
imp 589 4
imp 590 4
imp 582 591
imp 592 4
imp 593 4
all 594
imp 595 4
* 36 1
= 46 597
imp 596 598
imp 513 599
imp 248 600
imp 29 601
imp 7 602
all 603
all 604
all 605
all 606
all 607
all 608
all 609"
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
= 59 0
bot
imp 88 89
all 90
imp 91 89
all 92
= 8 5
imp 94 89
all 95
imp 96 89
all 97
= 2 5
imp 99 89
all 100
imp 101 89
all 102
= 8 6
imp 104 89
all 105
imp 106 89
all 107
= 5 1
= 25 5
imp 110 89
all 111
imp 112 89
imp 109 113
all 114
all 115
v n3
+ 117 1
= 118 17
imp 119 89
all 120
imp 121 89
= 118 5
imp 123 89
all 124
imp 125 89
imp 113 126
imp 122 127
all 128
all 129
all 130
v n4
+ 132 1
= 133 117
imp 134 89
all 135
imp 136 89
+ 132 17
+ 138 1
+ 117 5
= 139 140
imp 141 89
all 142
imp 143 89
imp 113 144
imp 137 145
all 146
all 147
all 148
all 149
* 132 17
+ 151 1
* 117 5
= 152 153
imp 154 89
all 155
imp 156 89
imp 113 157
imp 137 158
all 159
all 160
all 161
all 162
+ 140 1
= 164 18
imp 165 89
all 166
imp 167 89
imp 168 122
all 169
all 170
all 171
s 17
+ 173 1
= 174 6
imp 175 89
all 176
imp 177 89
imp 113 178
all 179
all 180
= 7 5
imp 182 89
all 183
imp 184 89
imp 185 89
all 186
= 174 5
imp 188 89
all 189
imp 190 89
imp 109 89
imp 191 192
all 193
all 194
= 1 0
imp 196 89
s 1
= 5 198
imp 199 89
all 200
imp 201 89
imp 197 202
all 203
imp 113 89
= 8 17
imp 206 89
all 207
imp 208 89
imp 205 209
all 210
all 211
imp 192 191
imp 113 213
all 214
all 215
imp 209 109
imp 113 217
all 218
all 219
= 8 0
imp 221 196
all 222
all 223
* 17 198
* 5 198
= 225 226
imp 227 37
imp 122 228
all 229
all 230
all 231
all 228
all 233
all 234
+ 1 1
= 5 236
imp 237 89
all 238
imp 239 89
s 51
* 241 1
= 242 5
imp 243 89
all 244
imp 245 89
imp 240 246
imp 246 240
imp 248 89
imp 247 249
imp 250 89
all 251
imp 221 89
all 253
imp 254 89
imp 255 196
all 256
* 117 1
= 258 17
imp 259 89
all 260
imp 261 89
= 258 18
imp 263 89
all 264
imp 265 89
= 258 5
imp 267 89
all 268
imp 269 89
imp 266 270
imp 262 271
all 272
all 273
all 274
imp 266 262
imp 270 276
all 277
all 278
all 279
+ 17 153
+ 0 258
= 281 282
imp 283 89
all 284
imp 285 89
imp 286 89
all 287
imp 288 89
= 70 5
imp 290 89
all 291
imp 292 89
imp 289 293
all 294
all 295
v n5
* 297 5
+ 132 298
* 297 1
+ 117 300
= 299 301
imp 302 89
all 303
imp 304 89
imp 305 89
all 306
imp 307 89
+ 117 298
+ 17 300
= 309 310
imp 311 89
all 312
imp 313 89
imp 314 89
all 315
imp 316 89
= 299 310
imp 318 89
all 319
imp 320 89
imp 321 89
all 322
imp 323 89
imp 317 324
imp 308 325
all 326
all 327
all 328
all 329
* 132 5
+ 117 331
* 132 1
+ 17 333
= 332 334
imp 335 89
all 336
imp 337 89
imp 338 89
all 339
imp 340 89
+ 17 331
+ 117 333
= 342 343
imp 344 89
all 345
imp 346 89
imp 347 89
all 348
imp 349 89
imp 341 350
all 351
all 352
all 353
imp 293 289
all 355
all 356
+ 51 1
= 358 5
imp 359 89
all 360
imp 361 89
imp 362 202
all 363
= 358 6
imp 365 89
all 366
imp 367 89
all 368
s 117
= 7 370
imp 371 89
all 372
imp 373 89
* 370 1
+ 375 5
= 376 17
imp 377 89
all 378
imp 379 89
imp 380 89
imp 374 381
imp 382 89
imp 383 89
all 384
imp 385 89
all 386
all 387
= 7 117
imp 389 89
all 390
imp 391 89
+ 69 1
= 393 117
imp 394 89
imp 392 395
imp 396 89
imp 397 89
all 398
imp 399 89
imp 400 89
all 401
imp 402 89
imp 362 403
all 404
all 405
= 17 0
= 1 117
imp 407 408
= 358 117
imp 410 89
all 411
imp 412 89
+ 258 5
= 414 132
imp 415 89
all 416
imp 417 89
imp 418 89
imp 392 419
imp 420 89
imp 413 421
imp 422 89
imp 409 423
imp 424 89
imp 397 425
all 426
all 427
all 428
all 429
= 5 0
= 1 17
imp 431 432
= 358 17
imp 434 89
all 435
imp 436 89
= 7 17
imp 438 89
all 439
imp 440 89
+ 70 5
= 442 117
imp 443 89
all 444
imp 445 89
imp 446 89
imp 441 447
imp 448 89
imp 437 449
imp 450 89
imp 433 451
imp 452 89
imp 453 89
all 454
imp 455 89
all 456
all 457
imp 178 113
all 459
all 460
= 241 0
= 1 5
imp 462 463
= 358 241
imp 465 89
all 466
imp 467 89
= 7 241
imp 469 89
all 470
imp 471 89
+ 242 5
= 473 17
imp 474 89
all 475
imp 476 89
imp 477 89
imp 472 478
imp 479 89
imp 468 480
imp 481 89
imp 464 482
imp 483 89
= 1 51
imp 197 485
imp 484 486
all 487
all 488
imp 407 431
= 7 132
imp 491 89
all 492
imp 493 89
* 117 17
+ 495 1
= 496 132
imp 497 89
imp 494 498
imp 499 89
imp 500 89
all 501
imp 502 89
imp 413 503
imp 504 89
imp 490 505
imp 506 89
imp 397 507
all 508
all 509
all 510
all 511
imp 431 196
imp 437 400
imp 514 89
imp 513 515
imp 516 89
imp 517 89
all 518
imp 519 89
all 520
all 521
imp 205 441
all 523
all 524
s 132
+ 526 1
s 297
= 527 528
imp 529 89
all 530
imp 531 89
* 526 5
+ 533 117
= 534 297
* 526 1
+ 536 17
= 537 297
imp 538 209
imp 535 539
imp 532 540
all 541
all 542
all 543
all 544
all 545
all 546
+ 370 1
= 548 297
imp 549 89
all 550
imp 551 89
* 132 117
+ 553 17
= 554 297
imp 555 89
imp 552 556
imp 557 89
= 7 297
imp 559 89
all 560
imp 561 89
+ 331 1
= 563 297
imp 564 89
imp 562 565
imp 566 89
= 117 5
= 17 1
imp 569 89
imp 568 570
imp 571 89
imp 567 572
imp 558 573
all 574
all 575
all 576
all 577
all 578
all 579
imp 425 397
imp 507 581
imp 413 582
all 583
all 584
all 585
all 586
imp 425 394
imp 507 588
all 589
all 590
all 591
all 592
+ 132 258
= 281 594
imp 595 89
all 596
imp 597 89
imp 598 89
all 599
imp 600 89
imp 453 601
all 602
all 603
all 604
= 25 69
imp 606 89
all 607
imp 608 89
imp 362 609
all 610
all 611
imp 197 113
imp 293 613
all 614
all 615
+ 17 132
+ 617 298
+ 17 117
+ 619 300
= 618 620
imp 621 89
all 622
imp 623 89
imp 624 89
all 625
imp 626 89
imp 627 308
all 628
all 629
all 630
all 631
imp 308 627
all 633
all 634
all 635
all 636
+ 117 17
+ 638 333
= 332 639
imp 640 89
all 641
imp 642 89
imp 643 89
all 644
imp 645 89
imp 646 270
imp 270 646
imp 648 89
imp 647 649
imp 650 89
all 651
all 652
all 653
+ 619 1
= 655 5
imp 656 89
all 657
imp 658 89
imp 191 659
imp 341 660
all 661
all 662
all 663
+ 5 117
= 174 665
imp 666 89
all 667
imp 668 89
imp 669 113
imp 341 670
all 671
all 672
all 673
= 174 117
imp 675 89
all 676
imp 677 89
imp 392 109
imp 678 679
imp 341 680
all 681
all 682
all 683
+ 17 258
= 281 685
imp 686 89
all 687
imp 688 89
imp 689 89
all 690
imp 691 89
all 692
all 693
* 0 5
+ 117 695
+ 17 48
= 696 697
imp 698 89
all 699
imp 700 89
imp 701 89
all 702
imp 703 89
imp 704 109
imp 109 704
imp 706 89
imp 705 707
imp 708 89
all 709
all 710
= 132 0
= 5 117
imp 712 713
= 358 297
imp 715 89
all 716
imp 717 89
= 174 297
imp 719 89
all 720
imp 721 89
+ 300 17
= 723 132
imp 724 89
all 725
imp 726 89
imp 727 89
imp 722 728
imp 729 89
imp 718 730
imp 731 89
imp 714 732
imp 733 89
imp 712 432
+ 300 5
= 736 117
imp 737 89
all 738
imp 739 89
imp 740 89
imp 562 741
imp 742 89
imp 718 743
imp 744 89
imp 735 745
imp 746 89
v n6
* 748 5
+ 297 749
* 748 1
+ 132 751
= 750 752
imp 753 89
all 754
imp 755 89
imp 756 89
all 757
imp 758 89
imp 759 109
imp 109 759
imp 761 89
imp 760 762
imp 763 89
imp 747 764
imp 734 765
all 766
all 767
all 768
all 769
all 770
imp 407 713
+ 258 17
= 773 132
imp 774 89
all 775
imp 776 89
imp 777 89
imp 678 778
imp 779 89
imp 413 780
imp 781 89
imp 772 782
imp 783 89
imp 425 109
imp 784 785
all 786
all 787
all 788
all 789
= 442 0
imp 791 89
all 792
imp 793 89
imp 794 89
imp 441 795
imp 796 89
imp 437 797
imp 798 89
imp 513 799
imp 800 89
imp 801 196
all 802
all 803
= 70 117
imp 805 89
all 806
imp 807 89
imp 196 808
imp 808 196
imp 810 89
imp 809 811
imp 812 89
imp 453 813
all 814
all 815
all 816
+ 132 69
+ 117 70
= 818 819
imp 820 89
all 821
imp 822 89
imp 823 89
all 824
imp 825 89
imp 431 408
= 442 132
imp 828 89
all 829
imp 830 89
imp 831 89
imp 441 832
imp 833 89
imp 437 834
imp 835 89
imp 827 836
imp 837 89
imp 838 432
all 839
imp 191 840
imp 826 841
all 842
all 843
all 844
imp 484 196
all 846
imp 240 847
imp 847 240
imp 849 89
imp 848 850
imp 851 89
all 852
imp 240 89
imp 484 485
all 855
imp 854 856
imp 856 854
imp 858 89
imp 857 859
imp 860 89
all 861
* 241 5
+ 117 863
+ 17 242
= 864 865
imp 866 89
all 867
imp 868 89
imp 869 89
all 870
imp 871 89
= 17 236
imp 873 89
all 874
imp 875 89
imp 876 240
imp 240 876
imp 878 89
imp 877 879
imp 880 89
imp 872 881
imp 881 872
imp 883 89
imp 882 884
imp 885 89
all 886
all 887
+ 138 298
+ 638 300
= 889 890
imp 891 89
all 892
imp 893 89
imp 894 89
all 895
imp 896 89
imp 897 308
all 898
all 899
all 900
all 901
imp 308 897
all 903
all 904
all 905
all 906
= 18 236
imp 908 89
all 909
imp 910 89
imp 911 881
imp 881 911
imp 913 89
imp 912 914
imp 915 89
all 916
all 917
= 548 17
imp 919 89
all 920
imp 921 89
imp 922 196
= 25 117
imp 924 89
all 925
imp 926 89
+ 297 117
= 928 748
+ 241 1
* 51 5
s 931
= 930 932
imp 933 89
all 934
imp 935 89
* 1 932
+ 937 51
= 17 938
imp 939 89
all 940
imp 941 89
imp 942 89
imp 936 943
imp 944 89
v n11
= 174 946
imp 947 89
all 948
imp 949 89
* 173 117
s 951
= 7 952
imp 953 89
all 954
imp 955 89
* 1 952
+ 957 5
= 132 958
imp 959 89
all 960
imp 961 89
imp 962 89
imp 956 963
imp 964 89
* 173 5
s 966
+ 967 1
s 173
* 969 117
s 970
= 968 971
imp 972 89
all 973
imp 974 89
* 1 971
+ 976 966
= 132 977
imp 978 89
all 979
imp 980 89
imp 981 89
imp 975 982
imp 983 89
imp 965 984
imp 950 985
all 986
all 987
+ 528 1
v n9
s 990
* 991 5
s 992
= 989 993
imp 994 89
all 995
imp 996 89
* 1 993
+ 998 297
= 17 999
imp 1000 89
all 1001
imp 1002 89
imp 1003 89
imp 997 1004
imp 1005 89
imp 1006 89
imp 988 1007
imp 1008 89
imp 1009 89
imp 945 1010
imp 1011 89
imp 1012 89
all 1013
imp 1014 89
imp 1015 89
all 1016
imp 1017 89
v n10
= 174 1019
imp 1020 89
all 1021
imp 1022 89
imp 1023 985
all 1024
all 1025
v n8
s 1027
* 1028 5
s 1029
= 527 1030
imp 1031 89
all 1032
imp 1033 89
* 1 1030
+ 1035 132
= 17 1036
imp 1037 89
all 1038
imp 1039 89
imp 1040 89
imp 1034 1041
imp 1042 89
imp 1043 89
imp 1026 1044
imp 1045 89
imp 1046 89
imp 945 1047
imp 1048 89
imp 1049 89
all 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
= 174 1027
imp 1056 89
all 1057
imp 1058 89
imp 1059 985
all 1060
all 1061
s 748
* 1063 5
s 1064
= 548 1065
imp 1066 89
all 1067
imp 1068 89
* 1 1065
+ 1070 117
= 17 1071
imp 1072 89
all 1073
imp 1074 89
imp 1075 89
imp 1069 1076
imp 1077 89
imp 1078 89
imp 1062 1079
imp 1080 89
imp 1081 89
imp 945 1082
imp 1083 89
imp 1084 89
all 1085
imp 1086 89
imp 1087 89
all 1088
imp 1089 89
* 59 132
= 1091 17
imp 1092 89
imp 1090 1093
imp 1094 89
imp 1095 89
imp 1055 1096
imp 1097 89
imp 1098 89
imp 1018 1099
imp 1100 89
imp 1101 89
imp 929 1102
imp 1103 89
imp 1104 89
all 1105
imp 1106 89
imp 1107 89
all 1108
imp 1109 89
imp 1110 89
all 1111
imp 1112 89
imp 1113 89
all 1114
imp 1115 89
imp 927 1116
imp 1117 89
imp 923 1118
imp 1119 89
imp 1120 196
imp 922 1121
all 1122
all 1123
all 1124
imp 191 89
imp 1126 209
all 1127
all 1128
= 174 0
imp 1130 89
all 1131
imp 1132 89
imp 1133 985
all 1134
all 1135
imp 945 89
imp 1136 1137
imp 1138 89
imp 1139 89
imp 945 1140
imp 1141 89
imp 1142 89
all 1143
imp 1144 89
imp 1145 89
all 1146
imp 1147 89
= 358 69
imp 1149 89
all 1150
imp 1151 89
imp 362 1152
imp 437 1153
all 1154
all 1155
= 258 69
imp 1157 89
all 1158
imp 1159 89
imp 262 1160
all 1161
all 1162
all 1163
= 8 117
imp 1165 89
all 1166
imp 1167 89
= 59 17
imp 1169 89
all 1170
imp 1171 89
imp 1168 1172
imp 362 1173
all 1174
imp 126 89
imp 1175 1176
imp 1177 89
imp 1178 89
imp 362 1179
imp 1180 89
imp 1181 89
all 1182
imp 1183 89
all 1184
all 1185
* 952 1
+ 1187 5
= 1188 132
imp 1189 89
all 1190
imp 1191 89
imp 1192 89
imp 956 1193
imp 1194 89
imp 1195 965
all 1196
all 1197
all 1198
all 1199
imp 965 89
all 1201
imp 1202 89
all 1203
all 1204
all 1205
* 5 5
* 5 1207
s 1208
= 58 1209
imp 1210 89
all 1211
imp 1212 89
imp 362 1213
all 1214
* 495 59
* 153 70
= 1216 1217
all 1218
all 1219
all 1220
all 1221
= 358 132
imp 1223 89
all 1224
imp 1225 89
= 8 132
imp 1227 89
all 1228
imp 1229 89
= 59 297
imp 1231 89
all 1232
imp 1233 89
imp 1230 1234
imp 362 1235
all 1236
* 173 297
s 1238
* 1239 5
* 370 297
s 1241
* 1242 1
s 1243
= 1240 1244
imp 1245 89
all 1246
imp 1247 89
imp 1248 89
all 1249
imp 1250 89
imp 441 1251
imp 927 1252
imp 1237 1253
imp 1226 1254
all 1255
all 1256
all 1257
all 1258
s 70
* 5 1260
+ 1261 1
* 17 1262
s 1263
s 69
* 1265 1260
= 1264 1266
all 1267
all 1268
all 1269
= 59 117
imp 1271 89
all 1272
imp 1273 89
imp 209 1274
imp 362 1275
all 1276
* 6 132
s 1278
* 1279 1
* 370 132
s 1281
* 1282 17
s 1283
= 1280 1284
imp 1285 89
all 1286
imp 1287 89
imp 392 1288
all 1289
imp 1290 89
all 1291
imp 1292 89
imp 1277 1293
imp 437 1294
all 1295
all 1296
s 375
+ 495 5
* 1298 1299
+ 17 1300
* 1 1299
+ 1302 17
* 1303 370
+ 1304 5
= 1301 1305
all 1306
all 1307
all 1308
all 1309
= 174 1282
imp 1311 89
all 1312
imp 1313 89
* 1 1282
+ 1315 17
= 297 1316
imp 1317 89
all 1318
imp 1319 89
imp 1320 89
imp 1314 1321
imp 1322 89
* 1282 1
= 1324 5
imp 1325 89
all 1326
imp 1327 89
+ 297 5
= 1329 1316
imp 1330 89
all 1331
imp 1332 89
imp 1333 89
imp 1314 1334
imp 1335 89
imp 1328 1336
imp 1323 1337
all 1338
all 1339
all 1340
all 1341
all 1342
= 59 132
imp 1344 89
all 1345
imp 1346 89
imp 1168 1347
imp 362 1348
all 1349
= 5 1316
imp 1351 89
all 1352
imp 1353 89
imp 1354 89
imp 1314 1355
imp 1356 89
* 173 748
s 1358
= 7 1359
imp 1360 89
all 1361
imp 1362 89
v n7
* 1 1359
+ 1365 5
= 1364 1366
imp 1367 89
all 1368
imp 1369 89
imp 1370 89
imp 1363 1371
imp 1372 89
= 117 1366
imp 1374 89
all 1375
imp 1376 89
imp 1377 89
imp 1363 1378
imp 1379 89
imp 1373 1380
imp 722 1381
all 1382
all 1383
imp 1384 89
imp 1357 1385
imp 1386 89
imp 1387 89
all 1388
imp 1389 89
imp 1168 1390
imp 1350 1391
imp 413 1392
all 1393
all 1394
all 1395
all 1396
imp 965 1230
all 1398
all 1399
all 1400
all 1401
= 174 370
imp 1403 89
all 1404
imp 1405 89
+ 375 17
= 1407 132
imp 1408 89
all 1409
imp 1410 89
imp 1411 89
imp 1406 1412
imp 1413 89
= 376 132
imp 1415 89
all 1416
imp 1417 89
imp 1418 89
imp 374 1419
imp 1420 89
imp 1421 109
imp 1414 1422
all 1423
all 1424
all 1425
all 1426
imp 965 1195
all 1428
all 1429
all 1430
all 1431
= 7 1282
imp 1433 89
all 1434
imp 1435 89
+ 1315 5
= 297 1437
imp 1438 89
all 1439
imp 1440 89
imp 1441 89
imp 1436 1442
imp 1443 89
imp 1444 109
imp 1323 1445
all 1446
all 1447
all 1448
all 1449
all 1450
= 133 5
imp 1452 89
all 1453
imp 1454 89
* 173 132
s 1456
= 7 1457
imp 1458 89
all 1459
imp 1460 89
* 1 1457
+ 1462 5
= 117 1463
imp 1464 89
all 1465
imp 1466 89
imp 1467 89
imp 1461 1468
imp 1469 89
imp 1373 1470
imp 722 1471
all 1472
all 1473
imp 1474 89
all 1475
imp 1476 89
imp 1455 1477
imp 1175 1478
imp 362 1479
all 1480
all 1481
all 1482
all 1483
s 533
= 548 1485
imp 1486 89
all 1487
imp 1488 89
* 1 1485
+ 1490 117
= 17 1491
imp 1492 89
all 1493
imp 1494 89
imp 1495 89
imp 1489 1496
imp 1497 89
= 174 748
imp 1499 89
all 1500
imp 1501 89
* 173 1364
s 1503
= 7 1504
imp 1505 89
all 1506
imp 1507 89
* 1 1504
+ 1509 5
= 1027 1510
imp 1511 89
all 1512
imp 1513 89
imp 1514 89
imp 1508 1515
imp 1516 89
imp 1517 965
imp 1502 1518
all 1519
all 1520
imp 1521 89
imp 1498 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
imp 1527 89
all 1528
imp 1529 89
all 1530
all 1531
all 1532
all 1533
* 173 1027
s 1535
= 7 1536
imp 1537 89
all 1538
imp 1539 89
* 1 1536
+ 1541 5
= 990 1542
imp 1543 89
all 1544
imp 1545 89
imp 1546 89
imp 1540 1547
imp 1548 89
imp 1549 1373
imp 722 1550
all 1551
all 1552
= 297 1463
imp 1554 89
all 1555
imp 1556 89
imp 1557 89
imp 1461 1558
imp 1559 89
imp 1560 1373
imp 678 1561
imp 1553 1562
all 1563
all 1564
all 1565
all 1566
all 1567
all 1568
all 1569
imp 1502 985
all 1571
all 1572
imp 1498 89
imp 1573 1574
imp 1575 89
imp 1576 89
imp 945 1577
imp 1578 89
imp 1579 89
all 1580
imp 1581 89
imp 1582 89
all 1583
imp 1584 89
= 174 1063
imp 1586 89
all 1587
imp 1588 89
imp 1589 985
all 1590
all 1591
* 526 117
s 1593
+ 1594 1
s 526
* 1596 5
s 1597
= 1595 1598
imp 1599 89
all 1600
imp 1601 89
* 1 1598
+ 1603 1593
= 17 1604
imp 1605 89
all 1606
imp 1607 89
imp 1608 89
imp 1602 1609
imp 1610 89
imp 1611 89
imp 1592 1612
imp 1613 89
imp 1614 89
imp 945 1615
imp 1616 89
imp 1617 89
all 1618
imp 1619 89
imp 1620 89
all 1621
imp 1622 89
imp 1585 1623
all 1624
all 1625
imp 1585 89
all 1627
imp 1628 89
all 1629
= 548 932
imp 1631 89
all 1632
imp 1633 89
+ 937 117
= 17 1635
imp 1636 89
all 1637
imp 1638 89
imp 1639 89
imp 1634 1640
imp 1641 89
imp 1642 89
imp 1136 1643
imp 1644 89
imp 1645 89
imp 945 1646
imp 1647 89
imp 1648 89
all 1649
imp 1650 89
imp 1651 89
all 1652
imp 1653 89
imp 1654 485
all 1655
= 548 1598
imp 1657 89
all 1658
imp 1659 89
+ 1603 117
= 17 1661
imp 1662 89
all 1663
imp 1664 89
imp 1665 89
imp 1660 1666
imp 1667 89
imp 1668 89
imp 1592 1669
imp 1670 89
imp 1671 89
imp 945 1672
imp 1673 89
imp 1674 89
all 1675
imp 1676 89
imp 1677 89
all 1678
imp 1679 89
= 174 1364
imp 1681 89
all 1682
imp 1683 89
imp 1684 985
all 1685
all 1686
* 528 5
s 1688
= 548 1689
imp 1690 89
all 1691
imp 1692 89
* 1 1689
+ 1694 117
= 17 1695
imp 1696 89
all 1697
imp 1698 89
imp 1699 89
imp 1693 1700
imp 1701 89
imp 1702 89
imp 1687 1703
imp 1704 89
imp 1705 89
imp 945 1706
imp 1707 89
imp 1708 89
all 1709
imp 1710 89
imp 1711 89
all 1712
imp 1713 89
* 173 1
= 5 1715
imp 1716 89
imp 1714 1717
imp 1718 89
imp 1719 89
all 1720
imp 1721 89
imp 1680 1722
all 1723
all 1724
imp 1585 362
all 1726
all 1727
= 527 1689
imp 1729 89
all 1730
imp 1731 89
+ 1694 132
= 17 1733
imp 1734 89
all 1735
imp 1736 89
imp 1737 89
imp 1732 1738
imp 1739 89
imp 1740 89
imp 1687 1741
imp 1742 89
imp 1743 89
imp 945 1744
imp 1745 89
imp 1746 89
all 1747
imp 1748 89
imp 1749 89
all 1750
imp 1751 89
imp 1714 109
imp 1752 1753
all 1754
all 1755
all 1756
s 1364
+ 1758 1
= 1759 748
imp 1760 89
all 1761
imp 1762 89
imp 1763 712
+ 748 1
= 1765 1364
imp 1766 89
all 1767
imp 1768 89
+ 990 117
= 1770 1019
v n15
= 174 1772
imp 1773 89
all 1774
imp 1775 89
imp 1776 985
all 1777
all 1778
v n13
s 1780
* 1781 5
s 1782
= 989 1783
imp 1784 89
all 1785
imp 1786 89
* 1 1783
+ 1788 297
= 17 1789
imp 1790 89
all 1791
imp 1792 89
imp 1793 89
imp 1787 1794
imp 1795 89
imp 1796 89
imp 1779 1797
imp 1798 89
imp 1799 89
imp 945 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
v n14
= 174 1809
imp 1810 89
all 1811
imp 1812 89
imp 1813 985
all 1814
all 1815
v n12
s 1817
* 1818 5
s 1819
= 527 1820
imp 1821 89
all 1822
imp 1823 89
* 1 1820
+ 1825 132
= 17 1826
imp 1827 89
all 1828
imp 1829 89
imp 1830 89
imp 1824 1831
imp 1832 89
imp 1833 89
imp 1816 1834
imp 1835 89
imp 1836 89
imp 945 1837
imp 1838 89
imp 1839 89
all 1840
imp 1841 89
imp 1842 89
all 1843
imp 1844 89
* 59 1027
= 1846 17
imp 1847 89
imp 1090 1848
imp 1849 89
imp 1850 89
imp 1845 1851
imp 1852 89
imp 1853 89
imp 1808 1854
imp 1855 89
imp 1856 89
imp 1771 1857
imp 1858 89
imp 1859 89
all 1860
imp 1861 89
imp 1862 89
all 1863
imp 1864 89
imp 1865 89
all 1866
imp 1867 89
imp 1868 89
all 1869
imp 1870 89
imp 1769 1871
imp 1872 89
imp 1764 1873
imp 1874 89
imp 1090 1092
imp 1055 1876
imp 1018 1877
imp 929 1878
imp 1875 1879
all 1880
all 1881
all 1882
all 1883
all 1884
all 1885
all 1886
+ 991 1
= 1888 1027
imp 1889 89
all 1890
imp 1891 89
= 297 0
imp 1892 1893
+ 1027 1
= 1895 990
imp 1896 89
all 1897
imp 1898 89
+ 946 117
= 1900 1817
v n17
= 174 1902
imp 1903 89
all 1904
imp 1905 89
imp 1906 985
all 1907
all 1908
s 1772
* 1910 5
s 1911
= 989 1912
imp 1913 89
all 1914
imp 1915 89
* 1 1912
+ 1917 297
= 17 1918
imp 1919 89
all 1920
imp 1921 89
imp 1922 89
imp 1916 1923
imp 1924 89
imp 1925 89
imp 1909 1926
imp 1927 89
imp 1928 89
imp 945 1929
imp 1930 89
imp 1931 89
all 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
v n16
= 174 1938
imp 1939 89
all 1940
imp 1941 89
imp 1942 985
all 1943
all 1944
s 1809
* 1946 5
s 1947
= 527 1948
imp 1949 89
all 1950
imp 1951 89
* 1 1948
+ 1953 132
= 17 1954
imp 1955 89
all 1956
imp 1957 89
imp 1958 89
imp 1952 1959
imp 1960 89
imp 1961 89
imp 1945 1962
imp 1963 89
imp 1964 89
imp 945 1965
imp 1966 89
imp 1967 89
all 1968
imp 1969 89
imp 1970 89
all 1971
imp 1972 89
* 59 990
= 1974 17
imp 1975 89
imp 1090 1976
imp 1977 89
imp 1978 89
imp 1973 1979
imp 1980 89
imp 1981 89
imp 1937 1982
imp 1983 89
imp 1984 89
imp 1901 1985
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
imp 1899 1999
imp 2000 89
imp 1894 2001
imp 2002 89
+ 1028 1
= 2004 1364
imp 2005 89
all 2006
imp 2007 89
imp 2008 712
+ 1364 1
= 2010 1027
imp 2011 89
all 2012
imp 2013 89
+ 1019 117
= 2015 946
= 989 1948
imp 2017 89
all 2018
imp 2019 89
+ 1953 297
= 17 2021
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 2020 2026
imp 2027 89
imp 2028 89
imp 1945 2029
imp 2030 89
imp 2031 89
imp 945 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
= 527 1783
imp 2041 89
all 2042
imp 2043 89
+ 1788 132
= 17 2045
imp 2046 89
all 2047
imp 2048 89
imp 2049 89
imp 2044 2050
imp 2051 89
imp 2052 89
imp 1779 2053
imp 2054 89
imp 2055 89
imp 945 2056
imp 2057 89
imp 2058 89
all 2059
imp 2060 89
imp 2061 89
all 2062
imp 2063 89
imp 2064 1851
imp 2065 89
imp 2066 89
imp 2040 2067
imp 2068 89
imp 2069 89
imp 2016 2070
imp 2071 89
imp 2072 89
all 2073
imp 2074 89
imp 2075 89
all 2076
imp 2077 89
imp 2078 89
all 2079
imp 2080 89
imp 2081 89
all 2082
imp 2083 89
imp 2014 2084
imp 2085 89
imp 2009 2086
imp 2087 89
= 1888 1364
imp 2089 89
all 2090
imp 2091 89
= 117 0
imp 2092 2093
= 2010 990
imp 2095 89
all 2096
imp 2097 89
= 2015 1817
* 59 1364
= 2100 17
imp 2101 89
imp 1090 2102
imp 2103 89
imp 2104 89
imp 2064 2105
imp 2106 89
imp 2107 89
imp 1937 2108
imp 2109 89
imp 2110 89
imp 2099 2111
imp 2112 89
imp 2113 89
all 2114
imp 2115 89
imp 2116 89
all 2117
imp 2118 89
imp 2119 89
all 2120
imp 2121 89
imp 2122 89
all 2123
imp 2124 89
imp 2098 2125
imp 2126 89
imp 2094 2127
imp 2128 89
+ 748 17
= 2130 1027
imp 2098 2131
+ 990 1
= 2133 1364
imp 2134 89
all 2135
imp 2136 89
imp 2137 407
imp 2138 89
imp 2132 2139
imp 2140 89
+ 748 5
= 2142 1364
imp 2014 2143
= 1895 1364
imp 2145 89
all 2146
imp 2147 89
imp 2148 431
imp 2149 89
imp 2144 2150
imp 2151 89
* 297 132
= 2153 258
imp 1120 2154
imp 2152 2155
imp 2141 2156
imp 2129 2157
imp 2088 2158
imp 2003 2159
all 2160
all 2161
all 2162
all 2163
all 2164
all 2165
imp 209 2166
all 2167
all 2168
all 2169
imp 927 206
imp 122 196
imp 2172 89
imp 2171 2173
imp 2174 89
imp 2175 89
all 2176
imp 2177 89
all 2178
all 2179
= 118 638
imp 2181 89
all 2182
imp 2183 89
= 25 18
imp 2184 2185
+ 638 1
= 2187 117
imp 2188 89
all 2189
imp 2190 89
imp 2191 196
imp 2192 89
imp 2186 2193
imp 2194 89
imp 2195 463
all 2196
all 2197
all 2198
s 1019
+ 2200 1
+ 990 1027
= 2201 2202
imp 2203 89
all 2204
imp 2205 89
imp 2206 196
+ 2202 1
= 2208 1019
imp 2209 89
all 2210
imp 2211 89
+ 1817 946
+ 2213 117
= 2214 1780
v n18
= 174 2216
imp 2217 89
all 2218
imp 2219 89
imp 2220 985
all 2221
all 2222
s 1938
* 2224 5
s 2225
= 989 2226
imp 2227 89
all 2228
imp 2229 89
* 1 2226
+ 2231 297
= 17 2232
imp 2233 89
all 2234
imp 2235 89
imp 2236 89
imp 2230 2237
imp 2238 89
imp 2239 89
imp 2223 2240
imp 2241 89
imp 2242 89
imp 945 2243
imp 2244 89
imp 2245 89
all 2246
imp 2247 89
imp 2248 89
all 2249
imp 2250 89
+ 1902 1938
= 174 2252
imp 2253 89
all 2254
imp 2255 89
imp 2256 985
all 2257
all 2258
+ 1772 1809
s 2260
* 2261 5
s 2262
= 527 2263
imp 2264 89
all 2265
imp 2266 89
* 1 2263
+ 2268 132
= 17 2269
imp 2270 89
all 2271
imp 2272 89
imp 2273 89
imp 2267 2274
imp 2275 89
imp 2276 89
imp 2259 2277
imp 2278 89
imp 2279 89
imp 945 2280
imp 2281 89
imp 2282 89
all 2283
imp 2284 89
imp 2285 89
all 2286
imp 2287 89
imp 2288 1096
imp 2289 89
imp 2290 89
imp 2251 2291
imp 2292 89
imp 2293 89
imp 2215 2294
imp 2295 89
imp 2296 89
all 2297
imp 2298 89
imp 2299 89
all 2300
imp 2301 89
imp 2302 89
all 2303
imp 2304 89
imp 2305 89
all 2306
imp 2307 89
imp 2212 2308
imp 2309 89
imp 2207 2310
imp 2311 89
= 2202 236
imp 2313 89
all 2314
imp 2315 89
imp 2316 569
imp 2316 89
imp 2318 407
imp 2319 89
imp 2317 2320
imp 2321 89
imp 2322 89
imp 2312 2323
imp 2324 89
imp 2325 89
all 2326
imp 2327 89
+ 1027 1364
s 2329
+ 2330 1
= 2331 1027
imp 2332 89
all 2333
imp 2334 89
imp 2335 196
= 1895 2329
imp 2337 89
all 2338
imp 2339 89
+ 946 1019
= 1900 2341
+ 1938 1772
= 174 2343
imp 2344 89
all 2345
imp 2346 89
imp 2347 985
all 2348
all 2349
+ 1809 1780
s 2351
* 2352 5
s 2353
= 989 2354
imp 2355 89
all 2356
imp 2357 89
* 1 2354
+ 2359 297
= 17 2360
imp 2361 89
all 2362
imp 2363 89
imp 2364 89
imp 2358 2365
imp 2366 89
imp 2367 89
imp 2350 2368
imp 2369 89
imp 2370 89
imp 945 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
imp 1973 1096
imp 2380 89
imp 2381 89
imp 2379 2382
imp 2383 89
imp 2384 89
imp 2342 2385
imp 2386 89
imp 2387 89
all 2388
imp 2389 89
imp 2390 89
all 2391
imp 2392 89
imp 2393 89
all 2394
imp 2395 89
imp 2396 89
all 2397
imp 2398 89
imp 2340 2399
imp 2400 89
imp 2336 2401
imp 2402 89
= 117 59
imp 2404 89
imp 2403 2405
imp 2406 89
imp 2407 89
imp 2328 2408
imp 2409 89
imp 2410 89
all 2411
imp 2412 89
imp 2413 89
all 2414
hyp
= 17 153
= 117 151
* 297 117
= 132 2419
= 2004 990
imp 2421 89
all 2422
imp 2423 89
imp 2424 196
= 2133 1027
imp 2426 89
all 2427
imp 2428 89
+ 1817 117
= 2430 946
= 527 1912
imp 2432 89
all 2433
imp 2434 89
+ 1917 132
= 17 2436
imp 2437 89
all 2438
imp 2439 89
imp 2440 89
imp 2435 2441
imp 2442 89
imp 2443 89
imp 1909 2444
imp 2445 89
imp 2446 89
imp 945 2447
imp 2448 89
imp 2449 89
all 2450
imp 2451 89
imp 2452 89
all 2453
imp 2454 89
imp 2455 1096
imp 2456 89
imp 2457 89
imp 2040 2458
imp 2459 89
imp 2460 89
imp 2431 2461
imp 2462 89
imp 2463 89
all 2464
imp 2465 89
imp 2466 89
all 2467
imp 2468 89
imp 2469 89
all 2470
imp 2471 89
imp 2472 89
all 2473
imp 2474 89
imp 2429 2475
imp 2476 89
imp 2425 2477
imp 2478 89
= 990 236
imp 2480 89
all 2481
imp 2482 89
= 132 1
imp 2483 2484
imp 2483 89
imp 2486 712
imp 2487 89
imp 2485 2488
imp 2489 89
imp 2490 89
imp 2479 2491
imp 2492 89
imp 2493 89
all 2494
* 748 132
= 297 2496
= 748 1
= 553 1
* 1364 1
= 0 2500
= 1 297
mp 2486 2416 2416
refl 132
law 2504
subst 2502 132 0 2503 2505
* 1364 0
= 1 2507
* 748 0
mul0 748
law 2510
refl 2509
law 2512
subst 2508 2509 0 2511 2513
subst 2501 0 132 2506 2514
* 1 117
= 2516 0
= 1 132
+ 1019 990
= 2519 236
imp 2520 89
all 2521
imp 2522 89
imp 2523 89
= 1019 236
imp 2525 89
all 2526
imp 2527 89
imp 2528 2483
imp 2483 2528
imp 2530 89
imp 2529 2531
imp 2532 89
imp 2523 2533
imp 2533 2523
imp 2535 89
imp 2534 2536
+ 946 5
= 2538 236
imp 2539 89
all 2540
imp 2541 89
= 946 236
imp 2543 89
all 2544
imp 2545 89
imp 2546 240
imp 240 2546
imp 2548 89
imp 2547 2549
imp 2550 89
imp 2542 2551
imp 2551 2542
imp 2553 89
imp 2552 2554
imp 2555 89
spec 917 990 2416
spec 2556 1027 2557
mp 2534 2416 2416
intro 2559
intro 2560
mp 2537 2558 2561
intro 2562
dne 2563
mp 2523 2564 2416
mp 2529 2416 2416
intro 2566
intro 2567
mp 2532 2565 2568
intro 2569
dne 2570
mp 2528 2571 2416
mp 2483 2416 2572
intro 2573
mp 2524 2416 2574
refl 117
law 2576
subst 2518 117 0 2575 2577
spec 49 17 2416
subst 2517 0 117 2578 2579
subst 2499 0 2496 2515 2580
subst 2498 495 2496 2581 2416
mp 2497 2416 2582
intro 2583
* 5 17
* 17 117
= 2586 1
* 1364 297
= 2500 2588
mp 2483 2416 2416
subst 2502 132 1 2590 2505
refl 1
law 2592
subst 463 1 132 2591 2593
refl 2496
law 2595
subst 2589 132 1 2594 2596
+ 1019 1
= 2598 2519
imp 2599 89
all 2600
imp 2601 89
= 2202 2202
imp 2602 2603
+ 2519 1
= 2605 1019
imp 2606 89
all 2607
imp 2608 89
= 1027 0
imp 2609 2610
imp 2611 89
imp 2604 2612
imp 2613 89
= 2598 946
imp 2615 89
all 2616
imp 2617 89
+ 990 1364
= 2619 1019
imp 2618 2620
+ 946 1
= 2622 1019
imp 2623 89
all 2624
imp 2625 89
= 1364 0
imp 2626 2627
imp 2628 89
imp 2621 2629
imp 2630 89
s 946
+ 2632 1
= 2633 1019
imp 2634 89
all 2635
imp 2636 89
= 748 0
imp 2637 2638
+ 1780 117
= 2640 1809
v n19
= 174 2642
imp 2643 89
all 2644
imp 2645 89
imp 2646 985
all 2647
all 2648
s 1902
* 2650 5
s 2651
= 989 2652
imp 2653 89
all 2654
imp 2655 89
* 1 2652
+ 2657 297
= 17 2658
imp 2659 89
all 2660
imp 2661 89
imp 2662 89
imp 2656 2663
imp 2664 89
imp 2665 89
imp 2649 2666
imp 2667 89
imp 2668 89
imp 945 2669
imp 2670 89
imp 2671 89
all 2672
imp 2673 89
imp 2674 89
all 2675
imp 2676 89
= 527 2226
imp 2678 89
all 2679
imp 2680 89
+ 2231 132
= 17 2682
imp 2683 89
all 2684
imp 2685 89
imp 2686 89
imp 2681 2687
imp 2688 89
imp 2689 89
imp 2223 2690
imp 2691 89
imp 2692 89
imp 945 2693
imp 2694 89
imp 2695 89
all 2696
imp 2697 89
imp 2698 89
all 2699
imp 2700 89
* 59 1019
= 2702 17
imp 2703 89
imp 1090 2704
imp 2705 89
imp 2706 89
imp 2701 2707
imp 2708 89
imp 2709 89
imp 2677 2710
imp 2711 89
imp 2712 89
imp 2641 2713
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
imp 2618 2727
imp 2728 89
imp 2639 2729
imp 2730 89
s 2519
+ 2732 1
= 2733 1019
imp 2734 89
all 2735
imp 2736 89
imp 2737 407
+ 1780 1817
= 2640 2739
+ 2216 1902
= 174 2741
imp 2742 89
all 2743
imp 2744 89
imp 2745 985
all 2746
all 2747
s 2343
* 2749 5
s 2750
= 989 2751
imp 2752 89
all 2753
imp 2754 89
* 1 2751
+ 2756 297
= 17 2757
imp 2758 89
all 2759
imp 2760 89
imp 2761 89
imp 2755 2762
imp 2763 89
imp 2764 89
imp 2748 2765
imp 2766 89
imp 2767 89
imp 945 2768
imp 2769 89
imp 2770 89
all 2771
imp 2772 89
imp 2773 89
all 2774
imp 2775 89
* 59 748
= 2777 17
imp 2778 89
imp 1090 2779
imp 2780 89
imp 2781 89
imp 2701 2782
imp 2783 89
imp 2784 89
imp 2776 2785
imp 2786 89
imp 2787 89
imp 2740 2788
imp 2789 89
imp 2790 89
all 2791
imp 2792 89
imp 2793 89
all 2794
imp 2795 89
imp 2796 89
all 2797
imp 2798 89
imp 2799 89
all 2800
imp 2801 89
imp 2602 2802
imp 2803 89
imp 2738 2804
imp 2805 89
= 2633 2519
imp 2807 89
all 2808
imp 2809 89
imp 2810 431
= 2605 946
imp 2812 89
all 2813
imp 2814 89
+ 2739 117
= 2816 1809
= 527 2751
imp 2818 89
all 2819
imp 2820 89
+ 2756 132
= 17 2822
imp 2823 89
all 2824
imp 2825 89
imp 2826 89
imp 2821 2827
imp 2828 89
imp 2829 89
imp 2748 2830
imp 2831 89
imp 2832 89
imp 945 2833
imp 2834 89
imp 2835 89
all 2836
imp 2837 89
imp 2838 89
all 2839
imp 2840 89
* 59 297
= 2842 17
imp 2843 89
imp 1090 2844
imp 2845 89
imp 2846 89
imp 2841 2847
imp 2848 89
imp 2849 89
imp 2677 2850
imp 2851 89
imp 2852 89
imp 2817 2853
imp 2854 89
imp 2855 89
all 2856
imp 2857 89
imp 2858 89
all 2859
imp 2860 89
imp 2861 89
all 2862
imp 2863 89
imp 2864 89
all 2865
imp 2866 89
imp 2815 2867
imp 2868 89
imp 2811 2869
imp 2870 89
+ 1818 1
= 2872 2341
imp 2873 89
all 2874
imp 2875 89
imp 2876 407
+ 2341 1
= 2878 1817
imp 2879 89
all 2880
imp 2881 89
+ 2351 117
= 2883 1772
v n20
= 174 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 985
all 2890
all 2891
s 2216
* 2893 5
s 2894
= 989 2895
imp 2896 89
all 2897
imp 2898 89
* 1 2895
+ 2900 297
= 17 2901
imp 2902 89
all 2903
imp 2904 89
imp 2905 89
imp 2899 2906
imp 2907 89
imp 2908 89
imp 2892 2909
imp 2910 89
imp 2911 89
imp 945 2912
imp 2913 89
imp 2914 89
all 2915
imp 2916 89
imp 2917 89
all 2918
imp 2919 89
+ 2642 2216
= 174 2921
imp 2922 89
all 2923
imp 2924 89
imp 2925 985
all 2926
all 2927
s 2252
* 2929 5
s 2930
= 527 2931
imp 2932 89
all 2933
imp 2934 89
* 1 2931
+ 2936 132
= 17 2937
imp 2938 89
all 2939
imp 2940 89
imp 2941 89
imp 2935 2942
imp 2943 89
imp 2944 89
imp 2928 2945
imp 2946 89
imp 2947 89
imp 945 2948
imp 2949 89
imp 2950 89
all 2951
imp 2952 89
imp 2953 89
all 2954
imp 2955 89
imp 2956 2782
imp 2957 89
imp 2958 89
imp 2920 2959
imp 2960 89
imp 2961 89
imp 2884 2962
imp 2963 89
imp 2964 89
all 2965
imp 2966 89
imp 2967 89
all 2968
imp 2969 89
imp 2970 89
all 2971
imp 2972 89
imp 2973 89
all 2974
imp 2975 89
imp 2882 2976
imp 2977 89
imp 2877 2978
imp 2979 89
s 2341
+ 2981 1
= 2982 946
imp 2983 89
all 2984
imp 2985 89
imp 2986 2093
= 2622 2341
imp 2988 89
all 2989
imp 2990 89
+ 1809 117
= 2992 2351
= 989 2931
imp 2994 89
all 2995
imp 2996 89
+ 2936 297
= 17 2998
imp 2999 89
all 3000
imp 3001 89
imp 3002 89
imp 2997 3003
imp 3004 89
imp 3005 89
imp 2928 3006
imp 3007 89
imp 3008 89
imp 945 3009
imp 3010 89
imp 3011 89
all 3012
imp 3013 89
imp 3014 89
all 3015
imp 3016 89
= 527 2652
imp 3018 89
all 3019
imp 3020 89
+ 2657 132
= 17 3022
imp 3023 89
all 3024
imp 3025 89
imp 3026 89
imp 3021 3027
imp 3028 89
imp 3029 89
imp 2649 3030
imp 3031 89
imp 3032 89
imp 945 3033
imp 3034 89
imp 3035 89
all 3036
imp 3037 89
imp 3038 89
all 3039
imp 3040 89
imp 3041 2105
imp 3042 89
imp 3043 89
imp 3017 3044
imp 3045 89
imp 3046 89
imp 2993 3047
imp 3048 89
imp 3049 89
all 3050
imp 3051 89
imp 3052 89
all 3053
imp 3054 89
imp 3055 89
all 3056
imp 3057 89
imp 3058 89
all 3059
imp 3060 89
imp 2991 3061
imp 3062 89
imp 2987 3063
imp 3064 89
= 2872 946
imp 3066 89
all 3067
imp 3068 89
imp 3069 2627
= 2622 1817
imp 3071 89
all 3072
imp 3073 89
= 2992 1772
* 59 946
= 3076 17
imp 3077 89
imp 1090 3078
imp 3079 89
imp 3080 89
imp 3041 3081
imp 3082 89
imp 3083 89
imp 2920 3084
imp 3085 89
imp 3086 89
imp 3075 3087
imp 3088 89
imp 3089 89
all 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
imp 3095 89
all 3096
imp 3097 89
imp 3098 89
all 3099
imp 3100 89
imp 3074 3101
imp 3102 89
imp 3070 3103
imp 3104 89
+ 1019 1027
= 3106 946
imp 3074 3107
+ 1817 1
= 3109 946
imp 3110 89
all 3111
imp 3112 89
imp 3113 2610
imp 3114 89
imp 3108 3115
imp 3116 89
= 2519 2519
imp 2991 3118
= 2878 946
imp 3120 89
all 3121
imp 3122 89
= 990 0
imp 3123 3124
imp 3125 89
imp 3119 3126
imp 3127 89
= 1888 1019
imp 3129 89
all 3130
imp 3131 89
imp 3132 196
= 2598 990
imp 3134 89
all 3135
imp 3136 89
= 2640 1817
imp 2701 1096
imp 3139 89
imp 3140 89
imp 1937 3141
imp 3142 89
imp 3143 89
imp 3138 3144
imp 3145 89
imp 3146 89
all 3147
imp 3148 89
imp 3149 89
all 3150
imp 3151 89
imp 3152 89
all 3153
imp 3154 89
imp 3155 89
all 3156
imp 3157 89
imp 3137 3158
imp 3159 89
imp 3133 3160
imp 3161 89
= 2586 2500
imp 3162 3163
imp 3128 3164
imp 3117 3165
imp 3105 3166
imp 3065 3167
imp 2980 3168
+ 1781 1
= 3170 2213
imp 3171 89
all 3172
imp 3173 89
imp 3174 2093
+ 2213 1
= 3176 1780
imp 3177 89
all 3178
imp 3179 89
+ 2260 117
= 3181 1938
v n21
= 174 3183
imp 3184 89
all 3185
imp 3186 89
imp 3187 985
all 3188
all 3189
s 2642
* 3191 5
s 3192
= 989 3193
imp 3194 89
all 3195
imp 3196 89
* 1 3193
+ 3198 297
= 17 3199
imp 3200 89
all 3201
imp 3202 89
imp 3203 89
imp 3197 3204
imp 3205 89
imp 3206 89
imp 3190 3207
imp 3208 89
imp 3209 89
imp 945 3210
imp 3211 89
imp 3212 89
all 3213
imp 3214 89
imp 3215 89
all 3216
imp 3217 89
+ 2885 2642
= 174 3219
imp 3220 89
all 3221
imp 3222 89
imp 3223 985
all 3224
all 3225
s 2741
* 3227 5
s 3228
= 527 3229
imp 3230 89
all 3231
imp 3232 89
* 1 3229
+ 3234 132
= 17 3235
imp 3236 89
all 3237
imp 3238 89
imp 3239 89
imp 3233 3240
imp 3241 89
imp 3242 89
imp 3226 3243
imp 3244 89
imp 3245 89
imp 945 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
imp 3251 89
all 3252
imp 3253 89
imp 3254 2105
imp 3255 89
imp 3256 89
imp 3218 3257
imp 3258 89
imp 3259 89
imp 3182 3260
imp 3261 89
imp 3262 89
all 3263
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
imp 3180 3274
imp 3275 89
imp 3175 3276
imp 3277 89
s 2213
+ 3279 1
= 3280 1817
imp 3281 89
all 3282
imp 3283 89
imp 3284 712
= 3109 2213
imp 3286 89
all 3287
imp 3288 89
+ 1772 117
= 3290 2260
= 989 3229
imp 3292 89
all 3293
imp 3294 89
+ 3234 297
= 17 3296
imp 3297 89
all 3298
imp 3299 89
imp 3300 89
imp 3295 3301
imp 3302 89
imp 3303 89
imp 3226 3304
imp 3305 89
imp 3306 89
imp 945 3307
imp 3308 89
imp 3309 89
all 3310
imp 3311 89
imp 3312 89
all 3313
imp 3314 89
= 527 2895
imp 3316 89
all 3317
imp 3318 89
+ 2900 132
= 17 3320
imp 3321 89
all 3322
imp 3323 89
imp 3324 89
imp 3319 3325
imp 3326 89
imp 3327 89
imp 2892 3328
imp 3329 89
imp 3330 89
imp 945 3331
imp 3332 89
imp 3333 89
all 3334
imp 3335 89
imp 3336 89
all 3337
imp 3338 89
imp 3339 1851
imp 3340 89
imp 3341 89
imp 3315 3342
imp 3343 89
imp 3344 89
imp 3291 3345
imp 3346 89
imp 3347 89
all 3348
imp 3349 89
imp 3350 89
all 3351
imp 3352 89
imp 3353 89
all 3354
imp 3355 89
imp 3356 89
all 3357
imp 3358 89
imp 3289 3359
imp 3360 89
imp 3285 3361
imp 3362 89
= 3170 1817
imp 3364 89
all 3365
imp 3366 89
imp 3367 2610
= 3109 1780
imp 3369 89
all 3370
imp 3371 89
= 3290 1938
* 59 1817
= 3374 17
imp 3375 89
imp 1090 3376
imp 3377 89
imp 3378 89
imp 3339 3379
imp 3380 89
imp 3381 89
imp 3218 3382
imp 3383 89
imp 3384 89
imp 3373 3385
imp 3386 89
imp 3387 89
all 3388
imp 3389 89
imp 3390 89
all 3391
imp 3392 89
imp 3393 89
all 3394
imp 3395 89
imp 3396 89
all 3397
imp 3398 89
imp 3372 3399
imp 3400 89
imp 3368 3401
imp 3402 89
+ 946 990
= 3404 1817
imp 3372 3405
+ 1780 1
= 3407 1817
imp 3408 89
all 3409
imp 3410 89
imp 3411 3124
imp 3412 89
imp 3406 3413
imp 3414 89
= 2538 2341
imp 3289 3416
= 3176 1817
imp 3418 89
all 3419
imp 3420 89
imp 3421 431
imp 3422 89
imp 3417 3423
imp 3424 89
= 2201 17
imp 3426 89
all 3427
imp 3428 89
imp 3429 196
= 25 1019
imp 3431 89
all 3432
imp 3433 89
= 928 1780
imp 2251 1099
imp 3436 89
imp 3437 89
imp 3435 3438
imp 3439 89
imp 3440 89
all 3441
imp 3442 89
imp 3443 89
all 3444
imp 3445 89
imp 3446 89
all 3447
imp 3448 89
imp 3449 89
all 3450
imp 3451 89
imp 3434 3452
imp 3453 89
imp 3430 3454
imp 3455 89
* 117 132
* 1027 1
= 3457 3458
imp 3456 3459
imp 3425 3460
imp 3415 3461
imp 3403 3462
imp 3363 3463
imp 3278 3464
all 3465
+ 1946 1
= 3467 2739
imp 3468 89
all 3469
imp 3470 89
imp 3471 712
+ 2739 1
= 3473 1809
imp 3474 89
all 3475
imp 3476 89
+ 2343 117
= 3478 1902
v n22
= 174 3480
imp 3481 89
all 3482
imp 3483 89
imp 3484 985
all 3485
all 3486
s 2885
* 3488 5
s 3489
= 989 3490
imp 3491 89
all 3492
imp 3493 89
* 1 3490
+ 3495 297
= 17 3496
imp 3497 89
all 3498
imp 3499 89
imp 3500 89
imp 3494 3501
imp 3502 89
imp 3503 89
imp 3487 3504
imp 3505 89
imp 3506 89
imp 945 3507
imp 3508 89
imp 3509 89
all 3510
imp 3511 89
imp 3512 89
all 3513
imp 3514 89
+ 3183 2885
= 174 3516
imp 3517 89
all 3518
imp 3519 89
imp 3520 985
all 3521
all 3522
s 2921
* 3524 5
s 3525
= 527 3526
imp 3527 89
all 3528
imp 3529 89
* 1 3526
+ 3531 132
= 17 3532
imp 3533 89
all 3534
imp 3535 89
imp 3536 89
imp 3530 3537
imp 3538 89
imp 3539 89
imp 3523 3540
imp 3541 89
imp 3542 89
imp 945 3543
imp 3544 89
imp 3545 89
all 3546
imp 3547 89
imp 3548 89
all 3549
imp 3550 89
imp 3551 1851
imp 3552 89
imp 3553 89
imp 3515 3554
imp 3555 89
imp 3556 89
imp 3479 3557
imp 3558 89
imp 3559 89
all 3560
imp 3561 89
imp 3562 89
all 3563
imp 3564 89
imp 3565 89
all 3566
imp 3567 89
imp 3568 89
all 3569
imp 3570 89
imp 3477 3571
imp 3572 89
imp 3472 3573
imp 3574 89
s 2739
+ 3576 1
= 3577 1780
imp 3578 89
all 3579
imp 3580 89
imp 3581 1893
= 3407 2739
imp 3583 89
all 3584
imp 3585 89
+ 1938 117
= 3587 2343
= 989 3526
imp 3589 89
all 3590
imp 3591 89
+ 3531 297
= 17 3593
imp 3594 89
all 3595
imp 3596 89
imp 3597 89
imp 3592 3598
imp 3599 89
imp 3600 89
imp 3523 3601
imp 3602 89
imp 3603 89
imp 945 3604
imp 3605 89
imp 3606 89
all 3607
imp 3608 89
imp 3609 89
all 3610
imp 3611 89
= 527 3193
imp 3613 89
all 3614
imp 3615 89
+ 3198 132
= 17 3617
imp 3618 89
all 3619
imp 3620 89
imp 3621 89
imp 3616 3622
imp 3623 89
imp 3624 89
imp 3190 3625
imp 3626 89
imp 3627 89
imp 945 3628
imp 3629 89
imp 3630 89
all 3631
imp 3632 89
imp 3633 89
all 3634
imp 3635 89
imp 3636 1979
imp 3637 89
imp 3638 89
imp 3612 3639
imp 3640 89
imp 3641 89
imp 3588 3642
imp 3643 89
imp 3644 89
all 3645
imp 3646 89
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
all 3651
imp 3652 89
imp 3653 89
all 3654
imp 3655 89
imp 3586 3656
imp 3657 89
imp 3582 3658
imp 3659 89
= 3467 1780
imp 3661 89
all 3662
imp 3663 89
imp 3664 3124
= 3407 1809
imp 3666 89
all 3667
imp 3668 89
= 3587 1902
* 59 1780
= 3671 17
imp 3672 89
imp 1090 3673
imp 3674 89
imp 3675 89
imp 3636 3676
imp 3677 89
imp 3678 89
imp 3515 3679
imp 3680 89
imp 3681 89
imp 3670 3682
imp 3683 89
imp 3684 89
all 3685
imp 3686 89
imp 3687 89
all 3688
imp 3689 89
imp 3690 89
all 3691
imp 3692 89
imp 3693 89
all 3694
imp 3695 89
imp 3669 3696
imp 3697 89
imp 3665 3698
imp 3699 89
+ 1817 17
= 3701 1780
imp 3669 3702
+ 1809 1
= 3704 1780
imp 3705 89
all 3706
imp 3707 89
imp 3708 407
imp 3709 89
imp 3703 3710
imp 3711 89
+ 1817 5
= 3713 2213
imp 3586 3714
= 3473 1780
imp 3716 89
all 3717
imp 3718 89
imp 3719 431
imp 3720 89
imp 3715 3721
imp 3722 89
* 132 297
* 990 1
= 3724 3725
imp 1120 3726
imp 3723 3727
imp 3712 3728
imp 3700 3729
imp 3660 3730
imp 3575 3731
all 3732
all 3733
+ 1910 1
= 3735 2351
imp 3736 89
all 3737
imp 3738 89
imp 3739 1893
+ 2351 1
= 3741 1772
imp 3742 89
all 3743
imp 3744 89
+ 2252 117
= 3746 2216
v n23
= 174 3748
imp 3749 89
all 3750
imp 3751 89
imp 3752 985
all 3753
all 3754
s 3183
* 3756 5
s 3757
= 989 3758
imp 3759 89
all 3760
imp 3761 89
* 1 3758
+ 3763 297
= 17 3764
imp 3765 89
all 3766
imp 3767 89
imp 3768 89
imp 3762 3769
imp 3770 89
imp 3771 89
imp 3755 3772
imp 3773 89
imp 3774 89
imp 945 3775
imp 3776 89
imp 3777 89
all 3778
imp 3779 89
imp 3780 89
all 3781
imp 3782 89
+ 3480 3183
= 174 3784
imp 3785 89
all 3786
imp 3787 89
imp 3788 985
all 3789
all 3790
s 3219
* 3792 5
s 3793
= 527 3794
imp 3795 89
all 3796
imp 3797 89
* 1 3794
+ 3799 132
= 17 3800
imp 3801 89
all 3802
imp 3803 89
imp 3804 89
imp 3798 3805
imp 3806 89
imp 3807 89
imp 3791 3808
imp 3809 89
imp 3810 89
imp 945 3811
imp 3812 89
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
all 3817
imp 3818 89
imp 3819 1979
imp 3820 89
imp 3821 89
imp 3783 3822
imp 3823 89
imp 3824 89
imp 3747 3825
imp 3826 89
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
all 3831
imp 3832 89
imp 3833 89
all 3834
imp 3835 89
imp 3836 89
all 3837
imp 3838 89
imp 3745 3839
imp 3840 89
imp 3740 3841
imp 3842 89
+ 2352 1
= 3844 1809
imp 3845 89
all 3846
imp 3847 89
imp 3848 2638
= 3704 2351
imp 3850 89
all 3851
imp 3852 89
+ 1902 117
= 3854 2252
= 989 3794
imp 3856 89
all 3857
imp 3858 89
+ 3799 297
= 17 3860
imp 3861 89
all 3862
imp 3863 89
imp 3864 89
imp 3859 3865
imp 3866 89
imp 3867 89
imp 3791 3868
imp 3869 89
imp 3870 89
imp 945 3871
imp 3872 89
imp 3873 89
all 3874
imp 3875 89
imp 3876 89
all 3877
imp 3878 89
= 527 3490
imp 3880 89
all 3881
imp 3882 89
+ 3495 132
= 17 3884
imp 3885 89
all 3886
imp 3887 89
imp 3888 89
imp 3883 3889
imp 3890 89
imp 3891 89
imp 3487 3892
imp 3893 89
imp 3894 89
imp 945 3895
imp 3896 89
imp 3897 89
all 3898
imp 3899 89
imp 3900 89
all 3901
imp 3902 89
imp 3903 2707
imp 3904 89
imp 3905 89
imp 3879 3906
imp 3907 89
imp 3908 89
imp 3855 3909
imp 3910 89
imp 3911 89
all 3912
imp 3913 89
imp 3914 89
all 3915
imp 3916 89
imp 3917 89
all 3918
imp 3919 89
imp 3920 89
all 3921
imp 3922 89
imp 3853 3923
imp 3924 89
imp 3849 3925
imp 3926 89
= 3735 1809
imp 3928 89
all 3929
imp 3930 89
imp 3931 2093
= 3704 1772
imp 3933 89
all 3934
imp 3935 89
= 3854 2216
imp 3903 2105
imp 3938 89
imp 3939 89
imp 3783 3940
imp 3941 89
imp 3942 89
imp 3937 3943
imp 3944 89
imp 3945 89
all 3946
imp 3947 89
imp 3948 89
all 3949
imp 3950 89
imp 3951 89
all 3952
imp 3953 89
imp 3954 89
all 3955
imp 3956 89
imp 3936 3957
imp 3958 89
imp 3932 3959
imp 3960 89
+ 1780 17
= 3962 1809
imp 3936 3963
+ 1772 1
= 3965 1809
imp 3966 89
all 3967
imp 3968 89
imp 3969 407
imp 3970 89
imp 3964 3971
imp 3972 89
+ 1780 5
= 3974 2739
imp 3853 3975
= 3741 1809
imp 3977 89
all 3978
imp 3979 89
imp 3980 431
imp 3981 89
imp 3976 3982
imp 3983 89
* 297 748
= 3985 258
imp 1120 3986
imp 3984 3987
imp 3973 3988
imp 3961 3989
imp 3927 3990
imp 3843 3991
all 3992
all 3993
all 3994
+ 2224 1
= 3996 2260
imp 3997 89
all 3998
imp 3999 89
imp 4000 2638
+ 2260 1
= 4002 1938
imp 4003 89
all 4004
imp 4005 89
+ 2741 117
= 4007 2642
v n24
= 174 4009
imp 4010 89
all 4011
imp 4012 89
imp 4013 985
all 4014
all 4015
s 3480
* 4017 5
s 4018
= 989 4019
imp 4020 89
all 4021
imp 4022 89
* 1 4019
+ 4024 297
= 17 4025
imp 4026 89
all 4027
imp 4028 89
imp 4029 89
imp 4023 4030
imp 4031 89
imp 4032 89
imp 4016 4033
imp 4034 89
imp 4035 89
imp 945 4036
imp 4037 89
imp 4038 89
all 4039
imp 4040 89
imp 4041 89
all 4042
imp 4043 89
+ 3748 3480
= 174 4045
imp 4046 89
all 4047
imp 4048 89
imp 4049 985
all 4050
all 4051
s 3516
* 4053 5
s 4054
= 527 4055
imp 4056 89
all 4057
imp 4058 89
* 1 4055
+ 4060 132
= 17 4061
imp 4062 89
all 4063
imp 4064 89
imp 4065 89
imp 4059 4066
imp 4067 89
imp 4068 89
imp 4052 4069
imp 4070 89
imp 4071 89
imp 945 4072
imp 4073 89
imp 4074 89
all 4075
imp 4076 89
imp 4077 89
all 4078
imp 4079 89
imp 4080 2707
imp 4081 89
imp 4082 89
imp 4044 4083
imp 4084 89
imp 4085 89
imp 4008 4086
imp 4087 89
imp 4088 89
all 4089
imp 4090 89
imp 4091 89
all 4092
imp 4093 89
imp 4094 89
all 4095
imp 4096 89
imp 4097 89
all 4098
imp 4099 89
imp 4006 4100
imp 4101 89
imp 4001 4102
imp 4103 89
+ 2261 1
= 4105 1772
imp 4106 89
all 4107
imp 4108 89
imp 4109 712
= 3965 2260
imp 4111 89
all 4112
imp 4113 89
+ 2216 117
= 4115 2741
= 989 4055
imp 4117 89
all 4118
imp 4119 89
+ 4060 297
= 17 4121
imp 4122 89
all 4123
imp 4124 89
imp 4125 89
imp 4120 4126
imp 4127 89
imp 4128 89
imp 4052 4129
imp 4130 89
imp 4131 89
imp 945 4132
imp 4133 89
imp 4134 89
all 4135
imp 4136 89
imp 4137 89
all 4138
imp 4139 89
= 527 3758
imp 4141 89
all 4142
imp 4143 89
+ 3763 132
= 17 4145
imp 4146 89
all 4147
imp 4148 89
imp 4149 89
imp 4144 4150
imp 4151 89
imp 4152 89
imp 3755 4153
imp 4154 89
imp 4155 89
imp 945 4156
imp 4157 89
imp 4158 89
all 4159
imp 4160 89
imp 4161 89
all 4162
imp 4163 89
imp 4164 1851
imp 4165 89
imp 4166 89
imp 4140 4167
imp 4168 89
imp 4169 89
imp 4116 4170
imp 4171 89
imp 4172 89
all 4173
imp 4174 89
imp 4175 89
all 4176
imp 4177 89
imp 4178 89
all 4179
imp 4180 89
imp 4181 89
all 4182
imp 4183 89
imp 4114 4184
imp 4185 89
imp 4110 4186
imp 4187 89
= 3996 1772
imp 4189 89
all 4190
imp 4191 89
imp 4192 2093
= 3965 1938
imp 4194 89
all 4195
imp 4196 89
= 4115 2642
imp 4164 2105
imp 4199 89
imp 4200 89
imp 4044 4201
imp 4202 89
imp 4203 89
imp 4198 4204
imp 4205 89
imp 4206 89
all 4207
imp 4208 89
imp 4209 89
all 4210
imp 4211 89
imp 4212 89
all 4213
imp 4214 89
imp 4215 89
all 4216
imp 4217 89
imp 4197 4218
imp 4219 89
imp 4193 4220
imp 4221 89
+ 1809 17
= 4223 1772
imp 4197 4224
+ 1938 1
= 4226 1772
imp 4227 89
all 4228
imp 4229 89
imp 4230 407
imp 4231 89
imp 4225 4232
imp 4233 89
+ 1809 5
= 4235 2351
imp 4114 4236
= 4002 1772
imp 4238 89
all 4239
imp 4240 89
imp 4241 431
imp 4242 89
imp 4237 4243
imp 4244 89
= 2496 258
imp 1120 4246
imp 4245 4247
imp 4234 4248
imp 4222 4249
imp 4188 4250
imp 4104 4251
all 4252
all 4253
all 4254
all 4255
+ 2650 1
= 4257 2343
imp 4258 89
all 4259
imp 4260 89
imp 4261 1893
+ 2343 1
= 4263 1902
imp 4264 89
all 4265
imp 4266 89
+ 2921 117
= 4268 2885
v n25
= 174 4270
imp 4271 89
all 4272
imp 4273 89
imp 4274 985
all 4275
all 4276
s 3748
* 4278 5
s 4279
= 989 4280
imp 4281 89
all 4282
imp 4283 89
* 1 4280
+ 4285 297
= 17 4286
imp 4287 89
all 4288
imp 4289 89
imp 4290 89
imp 4284 4291
imp 4292 89
imp 4293 89
imp 4277 4294
imp 4295 89
imp 4296 89
imp 945 4297
imp 4298 89
imp 4299 89
all 4300
imp 4301 89
imp 4302 89
all 4303
imp 4304 89
+ 4009 3748
= 174 4306
imp 4307 89
all 4308
imp 4309 89
imp 4310 985
all 4311
all 4312
s 3784
* 4314 5
s 4315
= 527 4316
imp 4317 89
all 4318
imp 4319 89
* 1 4316
+ 4321 132
= 17 4322
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 4320 4327
imp 4328 89
imp 4329 89
imp 4313 4330
imp 4331 89
imp 4332 89
imp 945 4333
imp 4334 89
imp 4335 89
all 4336
imp 4337 89
imp 4338 89
all 4339
imp 4340 89
imp 4341 1979
imp 4342 89
imp 4343 89
imp 4305 4344
imp 4345 89
imp 4346 89
imp 4269 4347
imp 4348 89
imp 4349 89
all 4350
imp 4351 89
imp 4352 89
all 4353
imp 4354 89
imp 4355 89
all 4356
imp 4357 89
imp 4358 89
all 4359
imp 4360 89
imp 4267 4361
imp 4362 89
imp 4262 4363
imp 4364 89
+ 2749 1
= 4366 1938
imp 4367 89
all 4368
imp 4369 89
imp 4370 712
= 4226 2343
imp 4372 89
all 4373
imp 4374 89
+ 2642 117
= 4376 2921
= 989 4316
imp 4378 89
all 4379
imp 4380 89
+ 4321 297
= 17 4382
imp 4383 89
all 4384
imp 4385 89
imp 4386 89
imp 4381 4387
imp 4388 89
imp 4389 89
imp 4313 4390
imp 4391 89
imp 4392 89
imp 945 4393
imp 4394 89
imp 4395 89
all 4396
imp 4397 89
imp 4398 89
all 4399
imp 4400 89
= 527 4019
imp 4402 89
all 4403
imp 4404 89
+ 4024 132
= 17 4406
imp 4407 89
all 4408
imp 4409 89
imp 4410 89
imp 4405 4411
imp 4412 89
imp 4413 89
imp 4016 4414
imp 4415 89
imp 4416 89
imp 945 4417
imp 4418 89
imp 4419 89
all 4420
imp 4421 89
imp 4422 89
all 4423
imp 4424 89
imp 4425 1851
imp 4426 89
imp 4427 89
imp 4401 4428
imp 4429 89
imp 4430 89
imp 4377 4431
imp 4432 89
imp 4433 89
all 4434
imp 4435 89
imp 4436 89
all 4437
imp 4438 89
imp 4439 89
all 4440
imp 4441 89
imp 4442 89
all 4443
imp 4444 89
imp 4375 4445
imp 4446 89
imp 4371 4447
imp 4448 89
= 4257 1938
imp 4450 89
all 4451
imp 4452 89
imp 4453 2093
= 4226 1902
imp 4455 89
all 4456
imp 4457 89
= 4376 2885
imp 4425 2105
imp 4460 89
imp 4461 89
imp 4305 4462
imp 4463 89
imp 4464 89
imp 4459 4465
imp 4466 89
imp 4467 89
all 4468
imp 4469 89
imp 4470 89
all 4471
imp 4472 89
imp 4473 89
all 4474
imp 4475 89
imp 4476 89
all 4477
imp 4478 89
imp 4458 4479
imp 4480 89
imp 4454 4481
imp 4482 89
+ 1772 17
= 4484 1938
imp 4458 4485
+ 1902 1
= 4487 1938
imp 4488 89
all 4489
imp 4490 89
imp 4491 407
imp 4492 89
imp 4486 4493
imp 4494 89
+ 1772 5
= 4496 2260
imp 4375 4497
= 4263 1938
imp 4499 89
all 4500
imp 4501 89
imp 4502 431
imp 4503 89
imp 4498 4504
imp 4505 89
imp 4506 2155
imp 4495 4507
imp 4483 4508
imp 4449 4509
imp 4365 4510
all 4511
all 4512
all 4513
all 4514
all 4515
= 8 2341
imp 4517 89
all 4518
imp 4519 89
+ 2893 1
= 4521 2252
imp 4522 89
all 4523
imp 4524 89
imp 4525 1893
+ 2252 1
= 4527 2216
imp 4528 89
all 4529
imp 4530 89
+ 3219 117
= 4532 3183
v n26
= 174 4534
imp 4535 89
all 4536
imp 4537 89
imp 4538 985
all 4539
all 4540
s 4009
* 4542 5
s 4543
= 989 4544
imp 4545 89
all 4546
imp 4547 89
* 1 4544
+ 4549 297
= 17 4550
imp 4551 89
all 4552
imp 4553 89
imp 4554 89
imp 4548 4555
imp 4556 89
imp 4557 89
imp 4541 4558
imp 4559 89
imp 4560 89
imp 945 4561
imp 4562 89
imp 4563 89
all 4564
imp 4565 89
imp 4566 89
all 4567
imp 4568 89
+ 4270 4009
= 174 4570
imp 4571 89
all 4572
imp 4573 89
imp 4574 985
all 4575
all 4576
s 4045
* 4578 5
s 4579
= 527 4580
imp 4581 89
all 4582
imp 4583 89
* 1 4580
+ 4585 132
= 17 4586
imp 4587 89
all 4588
imp 4589 89
imp 4590 89
imp 4584 4591
imp 4592 89
imp 4593 89
imp 4577 4594
imp 4595 89
imp 4596 89
imp 945 4597
imp 4598 89
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
all 4603
imp 4604 89
imp 4605 1979
imp 4606 89
imp 4607 89
imp 4569 4608
imp 4609 89
imp 4610 89
imp 4533 4611
imp 4612 89
imp 4613 89
all 4614
imp 4615 89
imp 4616 89
all 4617
imp 4618 89
imp 4619 89
all 4620
imp 4621 89
imp 4622 89
all 4623
imp 4624 89
imp 4531 4625
imp 4626 89
imp 4526 4627
imp 4628 89
+ 2929 1
= 4630 1364
imp 4631 89
all 4632
imp 4633 89
imp 4634 712
= 2010 2252
imp 4636 89
all 4637
imp 4638 89
= 2015 3219
= 989 4580
imp 4641 89
all 4642
imp 4643 89
+ 4585 297
= 17 4645
imp 4646 89
all 4647
imp 4648 89
imp 4649 89
imp 4644 4650
imp 4651 89
imp 4652 89
imp 4577 4653
imp 4654 89
imp 4655 89
imp 945 4656
imp 4657 89
imp 4658 89
all 4659
imp 4660 89
imp 4661 89
all 4662
imp 4663 89
imp 4664 2067
imp 4665 89
imp 4666 89
imp 4640 4667
imp 4668 89
imp 4669 89
all 4670
imp 4671 89
imp 4672 89
all 4673
imp 4674 89
imp 4675 89
all 4676
imp 4677 89
imp 4678 89
all 4679
imp 4680 89
imp 4639 4681
imp 4682 89
imp 4635 4683
imp 4684 89
= 4521 1364
imp 4686 89
all 4687
imp 4688 89
imp 4689 2093
= 2010 2216
imp 4691 89
all 4692
imp 4693 89
= 2015 3183
imp 4569 2108
imp 4696 89
imp 4697 89
imp 4695 4698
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
all 4710
imp 4711 89
imp 4694 4712
imp 4713 89
imp 4690 4714
imp 4715 89
= 2130 1902
imp 4694 4717
+ 2216 1
= 4719 1364
imp 4720 89
all 4721
imp 4722 89
imp 4723 407
imp 4724 89
imp 4718 4725
imp 4726 89
= 2142 2343
imp 4639 4728
= 4527 1364
imp 4730 89
all 4731
imp 4732 89
imp 4733 431
imp 4734 89
imp 4729 4735
imp 4736 89
imp 4737 2155
imp 4727 4738
imp 4716 4739
imp 4685 4740
imp 4629 4741
all 4742
all 4743
all 4744
all 4745
all 4746
all 4747
imp 4520 4748
+ 3191 1
= 4750 1027
imp 4751 89
all 4752
imp 4753 89
imp 4754 1893
= 1895 2642
imp 4756 89
all 4757
imp 4758 89
= 1900 3480
v n27
= 174 4761
imp 4762 89
all 4763
imp 4764 89
imp 4765 985
all 4766
all 4767
s 4270
* 4769 5
s 4770
= 989 4771
imp 4772 89
all 4773
imp 4774 89
* 1 4771
+ 4776 297
= 17 4777
imp 4778 89
all 4779
imp 4780 89
imp 4781 89
imp 4775 4782
imp 4783 89
imp 4784 89
imp 4768 4785
imp 4786 89
imp 4787 89
imp 945 4788
imp 4789 89
imp 4790 89
all 4791
imp 4792 89
imp 4793 89
all 4794
imp 4795 89
imp 4796 1982
imp 4797 89
imp 4798 89
imp 4760 4799
imp 4800 89
imp 4801 89
all 4802
imp 4803 89
imp 4804 89
all 4805
imp 4806 89
imp 4807 89
all 4808
imp 4809 89
imp 4810 89
all 4811
imp 4812 89
imp 4759 4813
imp 4814 89
imp 4755 4815
imp 4816 89
= 4750 1364
imp 4818 89
all 4819
imp 4820 89
imp 4821 2093
= 2010 2642
imp 4823 89
all 4824
imp 4825 89
= 2015 3480
imp 4796 2108
imp 4828 89
imp 4829 89
imp 4827 4830
imp 4831 89
imp 4832 89
all 4833
imp 4834 89
imp 4835 89
all 4836
imp 4837 89
imp 4838 89
all 4839
imp 4840 89
imp 4841 89
all 4842
imp 4843 89
imp 4826 4844
imp 4845 89
imp 4822 4846
imp 4847 89
= 2130 2216
imp 4826 4849
+ 2642 1
= 4851 1364
imp 4852 89
all 4853
imp 4854 89
imp 4855 407
imp 4856 89
imp 4850 4857
imp 4858 89
imp 4859 2156
imp 4848 4860
imp 2088 4861
imp 4817 4862
all 4863
all 4864
all 4865
all 4866
all 4867
all 4868
imp 209 4869
all 4870
spec 2169 1019 2416
spec 4871 2202 4872
spec 4749 990 4873
spec 2600 1027 2416
refl 2202
law 4876
mp 2603 4875 4877
intro 4878
mp 2602 4874 4879
spec 4516 5 4880
spec 4256 17 4881
spec 3995 748 4882
spec 3734 1364 4883
spec 3466 1027 4884
spec 3169 1 4885
mp 2871 4886 2416
mp 2806 4887 2416
mp 2731 4888 2416
mp 2631 4889 2416
imp 2991 2599
imp 3123 196
imp 4892 89
imp 4891 4893
imp 4894 89
imp 4895 89
all 4896
= 25 2213
imp 4898 89
all 4899
imp 4900 89
imp 4901 4517
= 3176 17
imp 4903 89
all 4904
imp 4905 89
imp 4906 196
imp 4907 89
imp 4902 4908
imp 4909 89
imp 4910 89
all 4911
imp 4912 89
spec 2179 2202 2416
spec 4913 990 4914
imp 3289 2988
imp 3421 196
imp 4917 89
imp 4916 4918
imp 4919 89
= 1 1019
imp 4920 4921
= 3407 3962
imp 4923 89
all 4924
imp 4925 89
= 3109 3713
imp 4926 4927
+ 3962 1
= 4929 1780
imp 4930 89
all 4931
imp 4932 89
imp 4933 196
imp 4934 89
imp 4928 4935
imp 4936 89
imp 4937 463
all 4938
spec 2198 1019 2416
spec 4939 990 4940
spec 4922 1 4941
mp 4895 4942 2416
subst 4920 1 990 4943 2416
mp 3128 2416 4944
intro 4945
gen 4946
mp 4897 4915 4947
intro 4948
dne 4949
mp 2614 4890 4950
mp 2479 4951 2416
subst 2587 751 2496 2597 4952
= 2516 2586
mp 2535 2416 2416
intro 4955
intro 4956
mp 2537 2558 4957
intro 4958
dne 4959
intro 2416
mp 2529 2416 4961
mp 2530 4962 4961
intro 4963
mp 2533 4960 4964
mp 2523 2416 4965
subst 2518 117 5 4966 2577
refl 2585
law 4968
subst 4954 5 117 4967 4969
subst 2499 2585 2496 4953 4970
subst 2498 495 2496 4971 2416
mp 2497 2416 4972
intro 4973
mp 2486 2584 4974
intro 4975
dne 4976
intro 4977
mp 2487 2416 2416
intro 4979
intro 4980
mp 2489 2416 4981
intro 4982
dne 4983
mp 2487 4978 4984
intro 4985
mp 2485 2416 2416
intro 4987
intro 4988
mp 2489 2416 4989
intro 4990
dne 4991
mp 2485 4986 4992
intro 4993
mp 2490 2416 2416
intro 4995
intro 4996
mp 2492 2416 4997
intro 4998
dne 4999
mp 2490 4994 5000
intro 5001
mp 2479 2416 2416
intro 5003
intro 5004
mp 2492 2416 5005
intro 5006
dne 5007
mp 2479 5002 5008
intro 5009
mp 2493 5010 2416
mp 2497 2416 5011
intro 5012
gen 5013
mp 2495 2416 5014
intro 5015
dne 5016
intro 5017
mp 2319 2416 2416
intro 5019
intro 5020
mp 2321 2416 5021
intro 5022
dne 5023
mp 2319 5018 5024
intro 5025
mp 2317 2416 2416
intro 5027
intro 5028
mp 2321 2416 5029
intro 5030
dne 5031
mp 2317 5026 5032
intro 5033
mp 2322 2416 2416
intro 5035
intro 5036
mp 2324 2416 5037
intro 5038
dne 5039
mp 2322 5034 5040
intro 5041
mp 2312 2416 2416
intro 5043
intro 5044
mp 2324 2416 5045
intro 5046
dne 5047
mp 2312 5042 5048
intro 5049
mp 2325 5050 2416
mp 2420 2416 5051
intro 5052
gen 5053
mp 2327 2416 5054
intro 5055
dne 5056
intro 5057
mp 2404 2416 2416
intro 5059
intro 5060
mp 2406 2416 5061
intro 5062
dne 5063
mp 2404 5058 5064
intro 5065
mp 2403 2416 2416
intro 5067
intro 5068
mp 2406 2416 5069
intro 5070
dne 5071
mp 2403 5066 5072
intro 5073
mp 2407 2416 2416
intro 5075
intro 5076
mp 2409 2416 5077
intro 5078
dne 5079
mp 2407 5074 5080
intro 5081
mp 2328 2416 2416
intro 5083
intro 5084
mp 2409 2416 5085
intro 5086
dne 5087
mp 2328 5082 5088
intro 5089
mp 2410 5090 2416
mp 2418 2416 5091
intro 5092
gen 5093
mp 2412 2416 5094
intro 5095
dne 5096
mp 2417 2416 5097
intro 5098
gen 5099
mp 2415 2416 5100
intro 5101
dne 5102
intro 5103
intro 5104
intro 5105
intro 5106
intro 5107
gen 5108
gen 5109
gen 5110
gen 5111
gen 5112
gen 5113
gen 5114
intro 5115
= 13 42
= 5 17
imp 5117 5118
spec 46 1 2416
spec 45 5 5120
spec 5119 17 5121
mp 2186 2416 2416
intro 5123
intro 5124
mp 2194 2416 5125
intro 5126
dne 5127
= 18 18
spec 2182 5 2416
refl 18
law 5131
mp 5129 5130 5132
intro 5133
mp 2184 5128 5134
mp 2185 5122 5135
intro 5136
gen 5137
gen 5138
gen 5139
mp 2199 5116 5140
intro 5141
imp 1176 1168
spec 211 5 2416
spec 5143 1 5144
mp 205 5145 2416
= 118 132
imp 5147 89
all 5148
imp 5149 89
imp 5150 924
imp 137 196
imp 5152 89
imp 5151 5153
imp 5154 89
imp 5155 89
all 5156
imp 5157 89
spec 5156 1 2416
mp 2171 2416 4961
mp 122 2416 2416
intro 5161
dne 5162
intro 5163
mp 2172 5160 5164
intro 5165
mp 2175 5159 5166
intro 5167
mp 5158 2416 5168
intro 5169
gen 5170
mp 208 5146 5171
intro 5172
dne 5173
mp 2178 2416 5174
intro 5175
+ 1 0
= 5177 5
imp 209 5178
= 0 0
imp 113 5180
imp 5181 89
imp 5179 5182
imp 5183 89
spec 2176 0 2416
+ 5 0
= 5186 1
spec 219 1 2416
spec 218 5 5188
mp 209 5189 2416
mp 113 5190 2416
add0 1
law 5192
subst 5187 1 5 5191 5193
intro 5194
mp 5179 2416 5195
refl 0
law 5197
intro 5198
mp 5181 5196 5199
intro 5200
mp 5184 5185 5201
intro 5202
mp 2178 2416 5203
intro 5204
mp 205 5176 5205
intro 5206
dne 5207
gen 5208
gen 5209
mp 2180 5142 5210
intro 5211
imp 1899 89
imp 2092 89
* 1 297
= 5215 331
= 1 748
= 2201 990
imp 5218 89
all 5219
imp 5220 89
imp 5221 196
= 2133 1019
imp 5223 89
all 5224
imp 5225 89
= 2430 1780
imp 2251 2458
imp 5228 89
imp 5229 89
imp 5227 5230
imp 5231 89
imp 5232 89
all 5233
imp 5234 89
imp 5235 89
all 5236
imp 5237 89
imp 5238 89
all 5239
imp 5240 89
imp 5241 89
all 5242
imp 5243 89
imp 5226 5244
imp 5245 89
imp 5222 5246
imp 5247 89
imp 5248 196
imp 5221 5249
= 2633 17
imp 5251 89
all 5252
imp 5253 89
imp 5254 196
= 25 946
imp 5256 89
all 5257
imp 5258 89
= 928 1809
imp 2677 1099
imp 5261 89
imp 5262 89
imp 5260 5263
imp 5264 89
imp 5265 89
all 5266
imp 5267 89
imp 5268 89
all 5269
imp 5270 89
imp 5271 89
all 5272
imp 5273 89
imp 5274 89
all 5275
imp 5276 89
imp 5259 5277
imp 5278 89
imp 5255 5279
imp 5280 89
imp 5281 196
imp 5254 5282
all 5283
spec 1124 1027 2416
spec 5284 1364 5285
spec 5250 297 5286
= 2133 5
imp 5288 89
all 5289
imp 5290 89
imp 5291 89
= 7 990
imp 5293 89
all 5294
imp 5295 89
imp 5292 5296
spec 524 1364 2416
spec 5297 1027 5298
mp 5213 5299 2416
mp 1892 5287 5300
mp 2003 5301 2416
refl 297
law 5303
subst 5217 297 0 5302 5304
* 0 297
= 5306 333
= 527 117
imp 5308 89
all 5309
imp 5310 89
imp 5311 196
+ 748 117
= 5313 1364
= 174 1817
imp 5315 89
all 5316
imp 5317 89
imp 5318 985
all 5319
all 5320
* 2200 5
s 5322
= 989 5323
imp 5324 89
all 5325
imp 5326 89
* 1 5323
+ 5328 297
= 17 5329
imp 5330 89
all 5331
imp 5332 89
imp 5333 89
imp 5327 5334
imp 5335 89
imp 5336 89
imp 5321 5337
imp 5338 89
imp 5339 89
imp 945 5340
imp 5341 89
imp 5342 89
all 5343
imp 5344 89
imp 5345 89
all 5346
imp 5347 89
= 527 993
imp 5349 89
all 5350
imp 5351 89
+ 998 132
= 17 5353
imp 5354 89
all 5355
imp 5356 89
imp 5357 89
imp 5352 5358
imp 5359 89
imp 5360 89
imp 988 5361
imp 5362 89
imp 5363 89
imp 945 5364
imp 5365 89
imp 5366 89
all 5367
imp 5368 89
imp 5369 89
all 5370
imp 5371 89
imp 5372 1096
imp 5373 89
imp 5374 89
imp 5348 5375
imp 5376 89
imp 5377 89
imp 5314 5378
imp 5379 89
imp 5380 89
all 5381
imp 5382 89
imp 5383 89
all 5384
imp 5385 89
imp 5386 89
all 5387
imp 5388 89
imp 5389 89
all 5390
imp 5391 89
imp 5150 5392
imp 5393 89
imp 5312 5394
imp 5395 89
imp 5396 196
imp 5311 5397
= 989 17
imp 5399 89
all 5400
imp 5401 89
imp 5402 196
= 25 297
imp 5404 89
all 5405
imp 5406 89
= 928 1027
= 174 1780
imp 5409 89
all 5410
imp 5411 89
imp 5412 985
all 5413
all 5414
* 2632 5
s 5416
= 989 5417
imp 5418 89
all 5419
imp 5420 89
* 1 5417
+ 5422 297
= 17 5423
imp 5424 89
all 5425
imp 5426 89
imp 5427 89
imp 5421 5428
imp 5429 89
imp 5430 89
imp 5415 5431
imp 5432 89
imp 5433 89
imp 945 5434
imp 5435 89
imp 5436 89
all 5437
imp 5438 89
imp 5439 89
all 5440
imp 5441 89
imp 5442 1099
imp 5443 89
imp 5444 89
imp 5408 5445
imp 5446 89
imp 5447 89
all 5448
imp 5449 89
imp 5450 89
all 5451
imp 5452 89
imp 5453 89
all 5454
imp 5455 89
imp 5456 89
all 5457
imp 5458 89
imp 5407 5459
imp 5460 89
imp 5403 5461
imp 5462 89
imp 5463 196
imp 5402 5464
all 5465
spec 1124 17 2416
spec 5466 5 5467
spec 5398 1 5468
imp 927 89
imp 1176 392
spec 524 5 2416
spec 5471 17 5472
= 1888 990
imp 5474 89
all 5475
imp 5476 89
spec 186 1027 2416
= 2201 5
imp 5479 89
all 5480
imp 5481 89
imp 5291 5482
imp 5221 5483
= 2633 5
imp 5485 89
all 5486
imp 5487 89
imp 113 5488
imp 5254 5489
all 5490
spec 130 1028 2416
spec 5491 1364 5492
spec 5484 1027 5493
mp 1892 5494 2416
+ 1364 17
+ 5496 1
= 5497 990
imp 5498 89
all 5499
imp 5500 89
= 1895 5496
imp 5502 89
all 5503
imp 5504 89
+ 1027 117
= 2133 5506
imp 5507 89
all 5508
imp 5509 89
+ 5506 1
= 5511 5
imp 5512 89
all 5513
imp 5514 89
imp 5515 5291
imp 5510 5516
= 2598 17
imp 5518 89
all 5519
imp 5520 89
= 2598 5
imp 5522 89
all 5523
imp 5524 89
imp 113 5525
imp 5521 5526
all 5527
spec 130 1364 2416
spec 5528 2142 5529
spec 5517 1027 5530
= 1364 2142
= 1027 1
imp 5533 5291
spec 115 1364 2416
spec 5534 2142 5535
= 1 5496
mp 2144 2416 2416
intro 5538
intro 5539
mp 2151 2416 5540
intro 5541
dne 5542
mp 2014 5543 2416
refl 2142
law 5545
subst 5537 2142 1364 5544 5546
mp 5532 5536 5547
mp 5505 5531 5548
+ 1364 117
+ 5550 1
= 5551 990
imp 5552 89
all 5553
imp 5554 89
= 5497 5550
imp 5556 89
all 5557
imp 5558 89
+ 1027 132
= 5511 5560
imp 5561 89
all 5562
imp 5563 89
+ 5560 1
= 5565 5
imp 5566 89
all 5567
imp 5568 89
imp 5569 5515
imp 5564 5570
+ 990 132
+ 5572 1
= 5573 17
imp 5574 89
all 5575
imp 5576 89
= 5573 5
imp 5578 89
all 5579
imp 5580 89
imp 113 5581
imp 5577 5582
all 5583
spec 130 2142 2416
spec 5584 2130 5585
spec 5571 1027 5586
= 2010 1364
imp 5588 89
all 5589
imp 5590 89
= 1895 1027
imp 5592 89
all 5593
imp 5594 89
+ 1027 5
= 5511 5596
imp 5597 89
all 5598
imp 5599 89
imp 126 5600
imp 5595 5601
= 2133 990
imp 5603 89
all 5604
imp 5605 89
+ 990 17
+ 5607 1
+ 990 5
= 5608 5609
imp 5610 89
all 5611
imp 5612 89
imp 113 5613
imp 5606 5614
all 5615
= 2598 117
imp 5617 89
all 5618
imp 5619 89
+ 1019 17
+ 5621 1
= 5622 140
imp 5623 89
all 5624
imp 5625 89
imp 113 5626
imp 5620 5627
all 5628
all 5629
spec 149 748 2416
spec 5630 748 5631
spec 5616 5 5632
spec 5602 17 5633
spec 97 748 2416
mp 5591 5634 5635
mp 927 5636 2416
mp 5559 5587 5637
= 5550 1
imp 5639 5569
spec 115 2130 2416
spec 5640 1027 5641
mp 2132 2416 2416
intro 5643
intro 5644
mp 2140 2416 5645
intro 5646
dne 5647
imp 5482 89
= 8 1019
imp 5650 89
all 5651
imp 5652 89
imp 5649 5653
spec 1128 1027 2416
spec 5654 748 5655
mp 5214 5656 2416
mp 2098 5648 5657
mp 2131 5642 5658
mp 5555 5638 5659
mp 5501 5549 5660
mp 1899 5495 5661
mp 5477 5478 5662
intro 5663
mp 5470 5473 5664
mp 922 5469 5665
mp 1120 5666 2416
subst 463 1 0 5667 2593
= 5306 1
* 117 0
* 132 0
= 1 5671
mul0 117
law 5673
refl 5670
law 5675
subst 5672 5670 0 5674 5676
spec 49 132 2416
subst 5669 0 5670 5677 5678
subst 5307 0 1 5668 5679
subst 5216 0 297 5305 5680
mp 2154 2416 5681
intro 5682
= 5306 64
= 2201 1027
imp 5685 89
all 5686
imp 5687 89
imp 5688 196
= 1895 1019
imp 5690 89
all 5691
imp 5692 89
= 1900 1780
imp 2251 2382
imp 5695 89
imp 5696 89
imp 5694 5697
imp 5698 89
imp 5699 89
all 5700
imp 5701 89
imp 5702 89
all 5703
imp 5704 89
imp 5705 89
all 5706
imp 5707 89
imp 5708 89
all 5709
imp 5710 89
imp 5693 5711
imp 5712 89
imp 5689 5713
imp 5714 89
imp 5715 196
imp 5688 5716
spec 5284 748 5285
spec 5717 117 5718
mp 2092 5719 2416
mp 2129 5720 2416
subst 2518 117 0 5721 2577
= 1 695
spec 49 1 2416
refl 48
law 5725
subst 5723 48 0 5724 5726
subst 5669 0 48 5727 5678
subst 5684 0 117 5722 5728
subst 5216 0 297 5305 5729
mp 2154 2416 5730
intro 5731
mp 5214 5683 5732
intro 5733
dne 5734
intro 5735
mp 1892 5736 5300
mp 2154 2416 5737
intro 5738
* 748 297
= 5740 331
= 548 1783
imp 5742 89
all 5743
imp 5744 89
+ 1788 117
= 17 5746
imp 5747 89
all 5748
imp 5749 89
imp 5750 89
imp 5745 5751
imp 5752 89
imp 5753 89
imp 1779 5754
imp 5755 89
imp 5756 89
imp 945 5757
imp 5758 89
imp 5759 89
all 5760
imp 5761 89
imp 5762 89
all 5763
imp 5764 89
imp 5765 89
all 5766
spec 1629 990 2416
* 1364 748
* 297 17
= 5769 5770
* 1027 1364
* 748 117
= 5772 5773
* 990 1027
* 1364 132
= 5775 5776
= 548 5323
imp 5778 89
all 5779
imp 5780 89
+ 5328 117
= 17 5782
imp 5783 89
all 5784
imp 5785 89
imp 5786 89
imp 5781 5787
imp 5788 89
imp 5789 89
imp 5321 5790
imp 5791 89
imp 5792 89
imp 945 5793
imp 5794 89
imp 5795 89
all 5796
imp 5797 89
imp 5798 89
all 5799
imp 5800 89
imp 5801 89
all 5802
spec 1629 748 2416
* 1019 990
* 1027 297
= 5805 5806
* 946 1019
* 990 748
= 5808 5809
= 548 993
imp 5811 89
all 5812
imp 5813 89
+ 998 117
= 17 5815
imp 5816 89
all 5817
imp 5818 89
imp 5819 89
imp 5814 5820
imp 5821 89
imp 5822 89
imp 988 5823
imp 5824 89
imp 5825 89
imp 945 5826
imp 5827 89
imp 5828 89
all 5829
imp 5830 89
imp 5831 89
all 5832
imp 5833 89
imp 5834 89
all 5835
spec 1629 297 2416
* 1817 946
* 1019 1364
= 5838 5839
* 151 5
= 5841 198
imp 5842 89
all 5843
* 153 1
= 5845 0
imp 5846 89
spec 203 5845 2416
= 0 5845
= 358 5841
imp 5850 89
all 5851
imp 5852 89
= 0 1
imp 5854 89
imp 362 5855
spec 194 0 2416
spec 5856 5845 5857
= 358 151
imp 5859 89
all 5860
imp 5861 89
= 358 2419
imp 5863 89
all 5864
imp 5865 89
* 2419 5
= 358 5867
imp 5868 89
all 5869
imp 5870 89
imp 362 5871
imp 5866 5872
spec 1155 153 2416
spec 5873 1 5874
= 358 298
imp 5876 89
all 5877
imp 5878 89
imp 362 5879
imp 718 5880
spec 1155 117 2416
spec 5881 5 5882
+ 1063 1
= 5884 2226
imp 5885 89
all 5886
imp 5887 89
+ 2231 748
= 17 5889
imp 5890 89
all 5891
imp 5892 89
imp 5893 89
imp 5888 5894
imp 5895 89
imp 5896 89
imp 2223 5897
imp 5898 89
imp 5899 89
imp 945 5900
imp 5901 89
imp 5902 89
all 5903
imp 5904 89
imp 5905 89
all 5906
imp 5907 89
= 548 2652
imp 5909 89
all 5910
imp 5911 89
+ 2657 117
= 17 5913
imp 5914 89
all 5915
imp 5916 89
imp 5917 89
imp 5912 5918
imp 5919 89
imp 5920 89
imp 2649 5921
imp 5922 89
imp 5923 89
imp 945 5924
imp 5925 89
imp 5926 89
all 5927
imp 5928 89
imp 5929 89
all 5930
imp 5931 89
imp 5932 362
spec 1727 1780 2416
spec 5933 117 5934
mp 5908 5935 2416
mp 1226 5883 5936
= 527 5417
imp 5938 89
all 5939
imp 5940 89
+ 5422 132
= 17 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
imp 5949 89
imp 5415 5950
imp 5951 89
imp 5952 89
imp 945 5953
imp 5954 89
imp 5955 89
all 5956
imp 5957 89
imp 5958 89
all 5959
imp 5960 89
= 548 1820
imp 5962 89
all 5963
imp 5964 89
+ 1825 117
= 17 5966
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 5965 5971
imp 5972 89
imp 5973 89
imp 1816 5974
imp 5975 89
imp 5976 89
imp 945 5977
imp 5978 89
imp 5979 89
all 5980
imp 5981 89
imp 5982 89
all 5983
imp 5984 89
imp 5985 362
spec 1727 1027 2416
spec 5986 5 5987
mp 5961 5988 2416
mp 437 5937 5989
mp 5862 5875 5990
imp 5801 362
spec 1727 748 2416
spec 5992 1 5993
mp 5834 5994 2416
mp 362 5991 5995
mp 5853 5858 5996
= 1 5841
refl 5845
law 5999
subst 5998 5845 0 2416 6000
mp 5849 5997 6001
intro 6002
mp 5847 5848 6003
* 1780 1817
* 946 1027
= 6005 6006
* 6005 198
* 6006 198
= 6008 6009
* 1809 1780
* 6011 198
* 1817 990
* 6013 198
= 6012 6014
= 6011 6013
imp 6015 6016
* 1772 1809
* 6018 198
= 6019 226
= 6018 5
imp 6020 6021
all 6022
spec 234 6005 2416
spec 6023 6006 6024
spec 6017 1 6025
* 6011 1
* 6013 1
= 6027 6028
* 2419 17
* 6011 6030
= 6031 1
* 6006 5841
* 6013 6030
= 1 6034
= 6034 1
* 69 1027
* 132 6037
* 6038 946
* 495 990
* 297 6040
* 6041 1817
= 6042 1
* 553 946
= 5884 1783
imp 6045 89
all 6046
imp 6047 89
+ 1788 748
= 17 6049
imp 6050 89
all 6051
imp 6052 89
imp 6053 89
imp 6048 6054
imp 6055 89
imp 6056 89
imp 1779 6057
imp 6058 89
imp 6059 89
imp 945 6060
imp 6061 89
imp 6062 89
all 6063
imp 6064 89
imp 6065 89
all 6066
imp 6067 89
= 1759 2652
imp 6069 89
all 6070
imp 6071 89
+ 2657 1364
= 17 6073
imp 6074 89
all 6075
imp 6076 89
imp 6077 89
imp 6072 6078
imp 6079 89
imp 6080 89
imp 2649 6081
imp 6082 89
imp 6083 89
imp 945 6084
imp 6085 89
imp 6086 89
all 6087
imp 6088 89
imp 6089 89
all 6090
imp 6091 89
= 1888 3193
imp 6093 89
all 6094
imp 6095 89
+ 3198 990
= 17 6097
imp 6098 89
all 6099
imp 6100 89
imp 6101 89
imp 6096 6102
imp 6103 89
imp 6104 89
imp 3190 6105
imp 6106 89
imp 6107 89
imp 945 6108
imp 6109 89
imp 6110 89
all 6111
imp 6112 89
imp 6113 89
all 6114
imp 6115 89
+ 1809 1019
= 6117 1938
= 4257 1772
imp 6119 89
all 6120
imp 6121 89
= 946 0
imp 6122 6123
= 3965 1902
imp 6125 89
all 6126
imp 6127 89
= 4115 2885
* 59 1772
= 6130 17
imp 6131 89
imp 1090 6132
imp 6133 89
imp 6134 89
imp 4164 6135
imp 6136 89
imp 6137 89
imp 4305 6138
imp 6139 89
imp 6140 89
imp 6129 6141
imp 6142 89
imp 6143 89
all 6144
imp 6145 89
imp 6146 89
all 6147
imp 6148 89
imp 6149 89
all 6150
imp 6151 89
imp 6152 89
all 6153
imp 6154 89
imp 6128 6155
imp 6156 89
imp 6124 6157
imp 6158 89
= 4521 1938
imp 6160 89
all 6161
imp 6162 89
= 1817 0
imp 6163 6164
= 4226 2216
imp 6166 89
all 6167
imp 6168 89
= 4376 3183
* 59 1938
= 6171 17
imp 6172 89
imp 1090 6173
imp 6174 89
imp 6175 89
imp 4425 6176
imp 6177 89
imp 6178 89
imp 4569 6179
imp 6180 89
imp 6181 89
imp 6170 6182
imp 6183 89
imp 6184 89
all 6185
imp 6186 89
imp 6187 89
all 6188
imp 6189 89
imp 6190 89
all 6191
imp 6192 89
imp 6193 89
all 6194
imp 6195 89
imp 6169 6196
imp 6197 89
imp 6165 6198
imp 6199 89
+ 1772 946
= 6201 1902
= 2201 3490
imp 6203 89
all 6204
imp 6205 89
+ 3495 1019
= 17 6207
imp 6208 89
all 6209
imp 6210 89
imp 6211 89
imp 6206 6212
imp 6213 89
imp 6214 89
imp 3487 6215
imp 6216 89
imp 6217 89
imp 945 6218
imp 6219 89
imp 6220 89
all 6221
imp 6222 89
imp 6223 89
all 6224
imp 6225 89
= 2004 2895
imp 6227 89
all 6228
imp 6229 89
+ 2900 1027
= 17 6231
imp 6232 89
all 6233
imp 6234 89
imp 6235 89
imp 6230 6236
imp 6237 89
imp 6238 89
imp 2892 6239
imp 6240 89
imp 6241 89
imp 945 6242
imp 6243 89
imp 6244 89
all 6245
imp 6246 89
imp 6247 89
all 6248
imp 6249 89
= 548 1948
imp 6251 89
all 6252
imp 6253 89
+ 1953 117
= 17 6255
imp 6256 89
all 6257
imp 6258 89
imp 6259 89
imp 6254 6260
imp 6261 89
imp 6262 89
imp 1945 6263
imp 6264 89
imp 6265 89
imp 945 6266
imp 6267 89
imp 6268 89
all 6269
imp 6270 89
imp 6271 89
all 6272
imp 6273 89
* 300 1817
= 6275 1364
imp 6274 6276
imp 6250 6277
imp 6226 6278
imp 6202 6279
imp 6200 6280
= 4750 1902
imp 6282 89
all 6283
imp 6284 89
= 1780 0
imp 6285 6286
= 4487 2642
imp 6288 89
all 6289
imp 6290 89
+ 2885 117
= 6292 3480
= 527 4280
imp 6294 89
all 6295
imp 6296 89
+ 4285 132
= 17 6298
imp 6299 89
all 6300
imp 6301 89
imp 6302 89
imp 6297 6303
imp 6304 89
imp 6305 89
imp 4277 6306
imp 6307 89
imp 6308 89
imp 945 6309
imp 6310 89
imp 6311 89
all 6312
imp 6313 89
imp 6314 89
all 6315
imp 6316 89
* 59 1902
= 6318 17
imp 6319 89
imp 1090 6320
imp 6321 89
imp 6322 89
imp 6317 6323
imp 6324 89
imp 6325 89
imp 4796 6326
imp 6327 89
imp 6328 89
imp 6293 6329
imp 6330 89
imp 6331 89
all 6332
imp 6333 89
imp 6334 89
all 6335
imp 6336 89
imp 6337 89
all 6338
imp 6339 89
imp 6340 89
all 6341
imp 6342 89
imp 6291 6343
imp 6344 89
imp 6287 6345
imp 6346 89
+ 1938 1817
= 6348 2216
= 2633 3758
imp 6350 89
all 6351
imp 6352 89
+ 3763 946
= 17 6354
imp 6355 89
all 6356
imp 6357 89
imp 6358 89
imp 6353 6359
imp 6360 89
imp 6361 89
imp 3755 6362
imp 6363 89
imp 6364 89
imp 945 6365
imp 6366 89
imp 6367 89
all 6368
imp 6369 89
imp 6370 89
all 6371
imp 6372 89
= 548 1912
imp 6374 89
all 6375
imp 6376 89
+ 1917 117
= 17 6378
imp 6379 89
all 6380
imp 6381 89
imp 6382 89
imp 6377 6383
imp 6384 89
imp 6385 89
imp 1909 6386
imp 6387 89
imp 6388 89
imp 945 6389
imp 6390 89
imp 6391 89
all 6392
imp 6393 89
imp 6394 89
all 6395
imp 6396 89
= 3671 1027
imp 6397 6398
imp 3636 6399
imp 6373 6400
imp 6349 6401
imp 6347 6402
all 6403
+ 3488 1
= 6405 2216
imp 6406 89
all 6407
imp 6408 89
= 1809 0
imp 6409 6410
= 4719 2885
imp 6412 89
all 6413
imp 6414 89
+ 3183 117
= 6416 3748
v n28
= 174 6418
imp 6419 89
all 6420
imp 6421 89
imp 6422 985
all 6423
all 6424
s 4534
* 6426 5
s 6427
= 989 6428
imp 6429 89
all 6430
imp 6431 89
* 1 6428
+ 6433 297
= 17 6434
imp 6435 89
all 6436
imp 6437 89
imp 6438 89
imp 6432 6439
imp 6440 89
imp 6441 89
imp 6425 6442
imp 6443 89
imp 6444 89
imp 945 6445
imp 6446 89
imp 6447 89
all 6448
imp 6449 89
imp 6450 89
all 6451
imp 6452 89
= 527 4544
imp 6454 89
all 6455
imp 6456 89
+ 4549 132
= 17 6458
imp 6459 89
all 6460
imp 6461 89
imp 6462 89
imp 6457 6463
imp 6464 89
imp 6465 89
imp 4541 6466
imp 6467 89
imp 6468 89
imp 945 6469
imp 6470 89
imp 6471 89
all 6472
imp 6473 89
imp 6474 89
all 6475
imp 6476 89
* 59 2216
= 6478 17
imp 6479 89
imp 1090 6480
imp 6481 89
imp 6482 89
imp 6477 6483
imp 6484 89
imp 6485 89
imp 6453 6486
imp 6487 89
imp 6488 89
imp 6417 6489
imp 6490 89
imp 6491 89
all 6492
imp 6493 89
imp 6494 89
all 6495
imp 6496 89
imp 6497 89
all 6498
imp 6499 89
imp 6500 89
all 6501
imp 6502 89
imp 6415 6503
imp 6504 89
imp 6411 6505
imp 6506 89
+ 1902 1780
= 6508 2642
= 548 2226
imp 6510 89
all 6511
imp 6512 89
+ 2231 117
= 17 6514
imp 6515 89
all 6516
imp 6517 89
imp 6518 89
imp 6513 6519
imp 6520 89
imp 6521 89
imp 2223 6522
imp 6523 89
imp 6524 89
imp 945 6525
imp 6526 89
imp 6527 89
all 6528
imp 6529 89
imp 6530 89
all 6531
imp 6532 89
* 59 1809
= 6534 17
imp 6533 6535
imp 3903 6536
imp 4044 6537
imp 6509 6538
imp 6507 6539
all 6540
all 6541
+ 3756 1
= 6543 2642
imp 6544 89
all 6545
imp 6546 89
= 1772 0
imp 6547 6548
= 4851 3183
imp 6550 89
all 6551
imp 6552 89
+ 3480 117
= 6554 4009
v n29
= 174 6556
imp 6557 89
all 6558
imp 6559 89
imp 6560 985
all 6561
all 6562
s 4761
* 6564 5
s 6565
= 989 6566
imp 6567 89
all 6568
imp 6569 89
* 1 6566
+ 6571 297
= 17 6572
imp 6573 89
all 6574
imp 6575 89
imp 6576 89
imp 6570 6577
imp 6578 89
imp 6579 89
imp 6563 6580
imp 6581 89
imp 6582 89
imp 945 6583
imp 6584 89
imp 6585 89
all 6586
imp 6587 89
imp 6588 89
all 6589
imp 6590 89
= 527 4771
imp 6592 89
all 6593
imp 6594 89
+ 4776 132
= 17 6596
imp 6597 89
all 6598
imp 6599 89
imp 6600 89
imp 6595 6601
imp 6602 89
imp 6603 89
imp 4768 6604
imp 6605 89
imp 6606 89
imp 945 6607
imp 6608 89
imp 6609 89
all 6610
imp 6611 89
imp 6612 89
all 6613
imp 6614 89
* 59 2642
= 6616 17
imp 6617 89
imp 1090 6618
imp 6619 89
imp 6620 89
imp 6615 6621
imp 6622 89
imp 6623 89
imp 6591 6624
imp 6625 89
imp 6626 89
imp 6555 6627
imp 6628 89
imp 6629 89
all 6630
imp 6631 89
imp 6632 89
all 6633
imp 6634 89
imp 6635 89
all 6636
imp 6637 89
imp 6638 89
all 6639
imp 6640 89
imp 6553 6641
imp 6642 89
imp 6549 6643
imp 6644 89
imp 1090 6131
imp 4164 6646
imp 4305 6647
imp 6129 6648
imp 6645 6649
all 6650
all 6651
all 6652
+ 4017 1
= 6654 2885
imp 6655 89
all 6656
imp 6657 89
imp 6658 712
+ 2885 1
= 6660 3480
imp 6661 89
all 6662
imp 6663 89
+ 3748 117
= 6665 4270
v n30
= 174 6667
imp 6668 89
all 6669
imp 6670 89
imp 6671 985
all 6672
all 6673
s 6418
* 6675 5
s 6676
= 989 6677
imp 6678 89
all 6679
imp 6680 89
* 1 6677
+ 6682 297
= 17 6683
imp 6684 89
all 6685
imp 6686 89
imp 6687 89
imp 6681 6688
imp 6689 89
imp 6690 89
imp 6674 6691
imp 6692 89
imp 6693 89
imp 945 6694
imp 6695 89
imp 6696 89
all 6697
imp 6698 89
imp 6699 89
all 6700
imp 6701 89
= 527 6428
imp 6703 89
all 6704
imp 6705 89
+ 6433 132
= 17 6707
imp 6708 89
all 6709
imp 6710 89
imp 6711 89
imp 6706 6712
imp 6713 89
imp 6714 89
imp 6425 6715
imp 6716 89
imp 6717 89
imp 945 6718
imp 6719 89
imp 6720 89
all 6721
imp 6722 89
imp 6723 89
all 6724
imp 6725 89
imp 6726 1851
imp 6727 89
imp 6728 89
imp 6702 6729
imp 6730 89
imp 6731 89
imp 6666 6732
imp 6733 89
imp 6734 89
all 6735
imp 6736 89
imp 6737 89
all 6738
imp 6739 89
imp 6740 89
all 6741
imp 6742 89
imp 6743 89
all 6744
imp 6745 89
imp 6664 6746
imp 6747 89
imp 6659 6748
imp 6749 89
imp 4425 1876
imp 4569 6751
imp 6170 6752
imp 6750 6753
all 6754
all 6755
all 6756
all 6757
+ 4278 1
= 6759 748
imp 6760 89
all 6761
imp 6762 89
imp 6763 712
= 1765 3748
imp 6765 89
all 6766
imp 6767 89
= 1770 4534
v n31
= 174 6770
imp 6771 89
all 6772
imp 6773 89
imp 6774 985
all 6775
all 6776
s 6556
* 6778 5
s 6779
= 989 6780
imp 6781 89
all 6782
imp 6783 89
* 1 6780
+ 6785 297
= 17 6786
imp 6787 89
all 6788
imp 6789 89
imp 6790 89
imp 6784 6791
imp 6792 89
imp 6793 89
imp 6777 6794
imp 6795 89
imp 6796 89
imp 945 6797
imp 6798 89
imp 6799 89
all 6800
imp 6801 89
imp 6802 89
all 6803
imp 6804 89
imp 6805 1854
imp 6806 89
imp 6807 89
imp 6769 6808
imp 6809 89
imp 6810 89
all 6811
imp 6812 89
imp 6813 89
all 6814
imp 6815 89
imp 6816 89
all 6817
imp 6818 89
imp 6819 89
all 6820
imp 6821 89
imp 6768 6822
imp 6823 89
imp 6764 6824
imp 6825 89
= 928 3480
imp 4796 1877
imp 6827 6828
imp 6826 6829
all 6830
all 6831
all 6832
all 6833
all 6834
spec 1886 1938 2416
spec 6835 1809 6836
spec 6758 946 6837
spec 6653 1019 6838
spec 6542 748 6839
spec 6404 132 6840
spec 6281 117 6841
mp 6159 6842 2416
imp 6128 6118
= 4487 1772
imp 6845 89
all 6846
imp 6847 89
= 1019 0
imp 6848 6849
imp 6850 89
imp 6844 6851
mp 6844 2416 2416
intro 6853
intro 6854
mp 6852 2416 6855
intro 6856
dne 6857
= 4487 5
imp 6859 89
all 6860
imp 6861 89
= 4226 5
imp 6863 89
all 6864
imp 6865 89
imp 6862 6866
imp 4458 6867
= 4487 17
imp 6869 89
all 6870
imp 6871 89
imp 113 6862
imp 6872 6873
all 6874
spec 130 1809 2416
spec 6875 1772 6876
spec 6868 1938 6877
mp 4197 6878 2416
mp 4458 6879 2416
mp 6128 6858 6880
mp 6118 6843 6881
mp 6116 6882 2416
mp 6092 6883 2416
mp 6068 6884 2416
= 6042 6275
= 527 5323
imp 6887 89
all 6888
imp 6889 89
+ 5328 132
= 17 6891
imp 6892 89
all 6893
imp 6894 89
imp 6895 89
imp 6890 6896
imp 6897 89
imp 6898 89
imp 5321 6899
imp 6900 89
imp 6901 89
imp 945 6902
imp 6903 89
imp 6904 89
all 6905
imp 6906 89
imp 6907 89
all 6908
imp 6909 89
= 989 1820
imp 6911 89
all 6912
imp 6913 89
+ 1825 297
= 17 6915
imp 6916 89
all 6917
imp 6918 89
imp 6919 89
imp 6914 6920
imp 6921 89
imp 6922 89
imp 1816 6923
imp 6924 89
imp 6925 89
imp 945 6926
imp 6927 89
imp 6928 89
all 6929
imp 6930 89
imp 6931 89
all 6932
imp 6933 89
imp 2637 2610
imp 2701 3379
imp 6936 89
imp 6937 89
imp 2677 6938
imp 6939 89
imp 6940 89
imp 2641 6941
imp 6942 89
imp 6943 89
all 6944
imp 6945 89
imp 6946 89
all 6947
imp 6948 89
imp 6949 89
all 6950
imp 6951 89
imp 6952 89
all 6953
imp 6954 89
imp 2618 6955
imp 6956 89
imp 6935 6957
imp 6958 89
imp 3069 3124
imp 3041 3676
imp 6961 89
imp 6962 89
imp 2920 6963
imp 6964 89
imp 6965 89
imp 3075 6966
imp 6967 89
imp 6968 89
all 6969
imp 6970 89
imp 6971 89
all 6972
imp 6973 89
imp 6974 89
all 6975
imp 6976 89
imp 6977 89
all 6978
imp 6979 89
imp 3074 6980
imp 6981 89
imp 6960 6982
imp 6983 89
= 1759 1948
imp 6985 89
all 6986
imp 6987 89
+ 1953 1364
= 17 6989
imp 6990 89
all 6991
imp 6992 89
imp 6993 89
imp 6988 6994
imp 6995 89
imp 6996 89
imp 1945 6997
imp 6998 89
imp 6999 89
imp 945 7000
imp 7001 89
imp 7002 89
all 7003
imp 7004 89
imp 7005 89
all 7006
imp 7007 89
= 548 5417
imp 7009 89
all 7010
imp 7011 89
+ 5422 117
= 17 7013
imp 7014 89
all 7015
imp 7016 89
imp 7017 89
imp 7012 7018
imp 7019 89
imp 7020 89
imp 5415 7021
imp 7022 89
imp 7023 89
imp 945 7024
imp 7025 89
imp 7026 89
all 7027
imp 7028 89
imp 7029 89
all 7030
imp 7031 89
* 258 990
= 7033 132
imp 7032 7034
imp 6068 7035
imp 7008 7036
imp 3107 7037
imp 6984 7038
imp 3367 6849
imp 6535 89
imp 1090 7041
imp 7042 89
imp 7043 89
imp 3339 7044
imp 7045 89
imp 7046 89
imp 3218 7047
imp 7048 89
imp 7049 89
imp 3373 7050
imp 7051 89
imp 7052 89
all 7053
imp 7054 89
imp 7055 89
all 7056
imp 7057 89
imp 7058 89
all 7059
imp 7060 89
imp 7061 89
all 7062
imp 7063 89
imp 3372 7064
imp 7065 89
imp 7040 7066
imp 7067 89
= 2004 1912
imp 7069 89
all 7070
imp 7071 89
+ 1917 1027
= 17 7073
imp 7074 89
all 7075
imp 7076 89
imp 7077 89
imp 7072 7078
imp 7079 89
imp 7080 89
imp 1909 7081
imp 7082 89
imp 7083 89
imp 945 7084
imp 7085 89
imp 7086 89
all 7087
imp 7088 89
imp 7089 89
all 7090
imp 7091 89
= 2702 297
imp 5985 7093
imp 1973 7094
imp 7092 7095
imp 3405 7096
imp 7068 7097
all 7098
imp 3664 6123
imp 3636 6135
imp 7101 89
imp 7102 89
imp 3515 7103
imp 7104 89
imp 7105 89
imp 3670 7106
imp 7107 89
imp 7108 89
all 7109
imp 7110 89
imp 7111 89
all 7112
imp 7113 89
imp 7114 89
all 7115
imp 7116 89
imp 7117 89
all 7118
imp 7119 89
imp 3669 7120
imp 7121 89
imp 7100 7122
imp 7123 89
+ 1817 1019
= 7125 1780
imp 5765 3077
imp 2455 7127
imp 2251 7128
imp 7126 7129
imp 7124 7130
all 7131
all 7132
imp 3931 6164
imp 3903 6176
imp 7135 89
imp 7136 89
imp 3783 7137
imp 7138 89
imp 7139 89
imp 3937 7140
imp 7141 89
imp 7142 89
all 7143
imp 7144 89
imp 7145 89
all 7146
imp 7147 89
imp 7148 89
all 7149
imp 7150 89
imp 7151 89
all 7152
imp 7153 89
imp 3936 7154
imp 7155 89
imp 7134 7156
imp 7157 89
imp 1090 3375
imp 2701 7159
imp 2677 7160
imp 2641 7161
imp 7158 7162
all 7163
all 7164
all 7165
imp 4192 712
imp 4044 4167
imp 7168 89
imp 7169 89
imp 4198 7170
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
imp 7181 89
all 7182
imp 7183 89
imp 4197 7184
imp 7185 89
imp 7167 7186
imp 7187 89
imp 3041 1876
imp 2920 7189
imp 3075 7190
imp 7188 7191
all 7192
all 7193
all 7194
all 7195
= 4257 748
imp 7197 89
all 7198
imp 7199 89
imp 7200 712
= 1765 1902
imp 7202 89
all 7203
imp 7204 89
= 1770 2885
imp 4305 1854
imp 7207 89
imp 7208 89
imp 7206 7209
imp 7210 89
imp 7211 89
all 7212
imp 7213 89
imp 7214 89
all 7215
imp 7216 89
imp 7217 89
all 7218
imp 7219 89
imp 7220 89
all 7221
imp 7222 89
imp 7205 7223
imp 7224 89
imp 7201 7225
imp 7226 89
= 928 1938
imp 3218 1877
imp 7228 7229
imp 7227 7230
all 7231
all 7232
all 7233
all 7234
all 7235
spec 1886 1019 2416
spec 7236 990 7237
spec 7196 1027 7238
spec 7166 1364 7239
spec 7133 117 7240
spec 7099 17 7241
spec 7039 5 7242
mp 6959 7243 2416
= 1 946
+ 1809 2619
= 6117 7246
+ 1 946
+ 1 3106
= 7248 7249
= 946 3106
imp 7250 7251
+ 1 1817
= 7253 13
= 1817 5
imp 7254 7255
all 7256
spec 46 1019 2416
spec 7257 2619 7258
spec 7252 1809 7259
= 6201 1
= 1902 1
+ 1772 1364
+ 1 1027
+ 1772 3106
= 7264 7265
+ 1809 990
= 1 1938
+ 1772 1019
= 1 7269
= 7267 1772
imp 4197 7271
imp 4230 3124
imp 7273 89
imp 7272 7274
mp 7272 2416 2416
intro 7276
intro 7277
mp 7275 2416 7278
intro 7279
dne 7280
mp 4197 7281 2416
refl 7267
law 7283
subst 7270 7267 1772 7282 7284
refl 1772
law 7286
subst 7268 1772 7267 7285 7287
+ 7269 1027
= 7289 1
+ 990 1809
+ 1364 7291
= 1 7265
= 7265 1
+ 1364 990
+ 1809 7295
+ 1027 1019
+ 1772 7297
= 7298 1
+ 1364 7267
+ 1027 7269
= 7301 1895
+ 1 1772
= 3965 7303
spec 15 1809 2416
spec 7304 990 7305
refl 7300
law 7307
subst 7302 7267 7291 7306 7308
+ 1772 1895
+ 1027 3965
= 7310 7311
+ 1938 8
+ 5 4226
= 7313 7314
all 7315
spec 34 1809 2416
spec 7316 1364 7317
spec 7312 990 7318
subst 7299 7300 7292 7309 7319
= 7265 3965
+ 1 1019
= 2598 7322
spec 15 990 2416
spec 7323 1364 7324
refl 7246
law 7326
subst 7321 2619 7295 7325 7327
subst 7294 7296 7292 7320 7328
subst 7293 7246 7292 7329 7327
+ 7291 1364
+ 1019 1772
+ 7332 1027
= 7333 1
+ 1364 1809
+ 990 7335
+ 1019 1895
+ 1027 2598
= 7337 7338
+ 946 8
+ 5 2622
= 7340 7341
all 7342
spec 34 990 2416
spec 7343 1364 7344
spec 7339 1809 7345
+ 1809 1364
+ 990 7347
+ 1772 1027
+ 1019 7349
= 7350 2598
spec 7304 1364 7305
refl 7348
law 7353
subst 7351 7347 7335 7352 7354
+ 7332 1
+ 1019 3965
= 7356 7357
+ 2538 1
= 7359 7340
all 7360
spec 23 990 2416
spec 7361 1809 7362
spec 7358 1364 7363
subst 7334 7348 7336 7355 7364
subst 7334 7336 7292 7346 7365
= 7289 7264
+ 7267 1364
refl 7368
law 7369
subst 7367 7267 7291 7306 7370
subst 7290 7331 7292 7366 7371
subst 7290 7292 7246 7330 7372
subst 7266 7267 1772 7288 7373
+ 1938 1027
= 1 7375
refl 7263
law 7377
subst 7376 7263 1938 2416 7378
subst 7262 7263 7246 7374 7379
subst 7261 1938 7246 7380 6881
mp 7247 7260 7381
refl 1019
law 7383
subst 7245 1019 2619 7382 7384
mp 2620 7244 7385
mp 6068 7386 2416
mp 6934 7387 2416
mp 6910 7388 2416
refl 6039
law 7390
subst 6886 6037 117 7389 7391
subst 6043 6044 748 6885 7392
* 1027 946
* 132 7394
* 17 7395
* 5 7396
= 1 6042
* 132 1027
* 17 7399
* 5 7400
* 7401 946
* 297 990
* 117 7403
* 17 7404
* 7405 1817
= 7406 1
* 7400 946
* 5 7408
* 7404 1817
* 17 7410
= 7411 70
= 7410 1
* 7399 946
* 17 7414
* 7403 1817
* 117 7416
= 7417 258
* 7403 1
* 297 3725
= 7419 7420
* 749 1
* 748 59
= 7422 7423
all 7424
spec 86 132 2416
spec 7425 1027 7426
spec 7421 946 7427
refl 7415
law 7429
subst 7418 7414 7395 7428 7430
* 7404 1
* 117 7419
= 7432 7433
* 331 1
* 132 59
= 7435 7436
all 7437
spec 86 17 2416
spec 7438 7399 7439
spec 7434 946 7440
subst 7413 7415 7396 7431 7441
refl 7409
law 7443
subst 7412 7408 7396 7442 7444
* 7405 1
* 17 7432
= 7446 7447
* 117 59
= 5845 7449
all 7450
spec 86 5 2416
spec 7451 7400 7452
spec 7448 946 7453
subst 7407 7409 7397 7445 7454
* 1 1817
= 6042 7456
= 6041 1
* 17 1027
* 5 7459
* 132 7460
* 117 990
* 17 7462
* 297 7463
= 7464 1
* 132 7459
* 5 7466
* 297 7462
* 17 7468
= 7469 70
= 7468 1
* 17 132
* 7472 1027
* 117 297
* 7474 1
* 117 300
= 7475 7476
spec 7438 132 7439
spec 7477 1027 7478
* 151 1027
* 2419 990
* 1 990
= 7481 7482
= 300 5215
spec 66 132 2416
spec 7484 17 7485
refl 7480
law 7487
subst 7483 151 7472 7486 7488
= 1 7481
* 2419 1
* 297 258
= 7491 7492
spec 7425 17 7426
spec 7493 1027 7494
subst 7490 7480 7466 7495 7488
subst 7471 7480 7473 7489 7496
subst 7471 7473 7400 7479 7497
refl 7467
law 7499
subst 7470 7466 7400 7498 7500
* 5 132
* 7502 7459
* 17 297
* 7504 1
* 17 300
= 7505 7506
spec 7451 132 7452
spec 7507 7459 7508
* 331 7459
* 5770 7462
* 1 7462
= 7511 7512
spec 7484 5 7485
refl 7510
law 7515
subst 7513 331 7502 7514 7516
= 1 7511
* 5770 1
* 297 70
= 7519 7520
spec 7425 5 7426
spec 7521 7459 7522
subst 7518 7510 7461 7523 7516
subst 7465 7510 7503 7517 7524
subst 7465 7503 7467 7509 7525
subst 7465 7467 7401 7501 7526
= 6041 300
= 6040 1
* 2585 1027
* 2586 1
* 17 258
= 7531 7532
spec 7451 17 7452
spec 7533 1027 7534
= 6040 7482
= 258 2516
spec 66 17 2416
spec 7537 5 7538
refl 6037
law 7540
subst 7536 69 2585 7539 7541
subst 7529 7530 7460 7535 7542
refl 6038
law 7544
subst 7528 6037 7460 7543 7545
subst 7458 7461 7401 7527 7546
subst 7457 6038 7401 7547 7391
subst 6043 7402 7397 7455 7548
subst 7398 6039 7397 7549 7391
* 5 7472
* 7394 7551
* 990 1817
* 17 7474
* 7553 7554
= 7555 1
* 132 946
* 17 7557
* 5 7558
* 1027 7559
* 297 1817
* 117 7561
* 17 7562
* 990 7563
= 7564 1
* 1027 7558
* 5 7566
* 990 7562
* 17 7568
= 7569 70
= 7568 1
* 1027 7557
* 17 7572
* 990 7561
* 117 7574
= 7575 258
= 7574 1
* 1027 132
* 7578 946
* 990 297
* 7580 1817
= 7581 7456
= 3725 7482
spec 66 1027 2416
spec 7583 132 7584
refl 7579
law 7586
subst 7582 7578 7399 7585 7587
= 1 7581
* 7580 1
* 990 300
= 7590 7591
* 1019 5
* 7593 1
* 1019 59
= 7594 7595
all 7596
spec 86 1027 2416
spec 7597 132 7598
spec 7592 946 7599
subst 7589 7579 7572 7600 7587
subst 7577 7579 7414 7588 7601
subst 7577 7414 7395 7428 7602
refl 7573
law 7604
subst 7576 7572 7395 7603 7605
* 7459 7557
* 7462 1
* 117 3725
= 7608 7609
spec 7438 1027 7439
spec 7610 7557 7611
* 1027 17
* 7613 7557
* 990 117
* 7615 7561
* 1 7561
= 7616 7617
spec 7583 17 7584
refl 7614
law 7620
subst 7618 7613 7459 7619 7621
= 1 7616
* 7615 1
* 990 258
= 7624 7625
spec 7597 17 7598
spec 7626 7557 7627
subst 7623 7614 7566 7628 7621
subst 7571 7614 7607 7622 7629
subst 7571 7607 7573 7612 7630
subst 7571 7573 7396 7606 7631
refl 7567
law 7633
subst 7570 7566 7396 7632 7634
* 5 1027
* 7636 7558
* 17 990
* 7638 1
* 17 3725
= 7639 7640
spec 7451 1027 7452
spec 7641 7558 7642
* 1027 5
* 7644 7558
* 990 17
* 7646 7562
* 1 7562
= 7647 7648
spec 7583 5 7584
refl 7645
law 7651
subst 7649 7644 7636 7650 7652
= 1 7647
* 7646 1
* 990 70
= 7655 7656
spec 7597 5 7598
spec 7657 7558 7658
subst 7654 7645 7560 7659 7652
subst 7565 7645 7637 7653 7660
subst 7565 7637 7567 7643 7661
subst 7565 7567 7397 7635 7662
* 946 7551
* 1027 7664
* 1817 7554
* 990 7666
= 7667 3725
= 7666 1
* 946 7472
* 5 7670
* 1817 7474
* 17 7672
= 7673 70
= 7672 1
* 946 132
* 17 7676
* 1817 297
* 117 7678
= 7679 258
* 1817 1
= 7681 7456
spec 66 946 2416
spec 7682 132 7683
refl 7677
law 7685
subst 7680 7676 7557 7684 7686
* 17 946
* 7688 132
* 117 1817
* 7690 1
* 117 7681
= 7691 7692
spec 7438 946 7439
spec 7693 132 7694
* 946 17
* 7696 132
* 1817 117
* 7698 297
= 7699 5215
spec 7682 17 7683
refl 7697
law 7702
subst 7700 7696 7688 7701 7703
= 1 7699
* 7698 1
* 1817 258
= 7706 7707
* 1780 5
* 7709 1
* 1780 59
= 7710 7711
all 7712
spec 86 946 2416
spec 7713 17 7714
spec 7708 132 7715
subst 7705 7697 7670 7716 7703
subst 7675 7697 7689 7704 7717
subst 7675 7689 7677 7695 7718
subst 7675 7677 7558 7687 7719
refl 7671
law 7721
subst 7674 7670 7558 7720 7722
* 5 946
* 7724 7472
* 17 1817
* 7726 1
* 17 7681
= 7727 7728
spec 7451 946 7452
spec 7729 7472 7730
* 946 5
* 7732 7472
* 1817 17
* 7734 7474
* 1 7474
= 7735 7736
spec 7682 5 7683
refl 7733
law 7739
subst 7737 7732 7724 7738 7740
= 1 7735
* 7734 1
* 1817 70
= 7743 7744
spec 7713 5 7714
spec 7745 7472 7746
subst 7742 7733 7664 7747 7740
subst 7669 7733 7725 7741 7748
subst 7669 7725 7671 7731 7749
subst 7669 7671 7559 7723 7750
refl 7665
law 7752
subst 7668 7664 7559 7751 7753
* 7553 1
* 990 7681
= 7755 7756
spec 7597 946 7598
spec 7757 7551 7758
subst 7556 7665 7560 7754 7759
subst 7556 7560 7397 7663 7760
* 7394 5841
* 7553 6030
= 7763 7755
= 6030 1
* 7472 5
* 7474 17
= 7767 1
* 17 7502
* 117 7504
= 7770 1
* 2585 132
spec 7533 132 7534
* 69 132
* 495 297
= 7775 5215
refl 7774
law 7777
subst 7776 69 2585 7539 7778
= 1 7775
* 495 1
* 117 70
= 7781 7782
spec 7438 5 7439
spec 7783 132 7784
subst 7780 7774 7769 7785 7778
subst 7771 7774 7772 7779 7786
subst 7771 7772 7551 7773 7787
* 17 331
* 117 5770
= 7790 258
refl 7789
law 7792
subst 7791 331 7502 7514 7793
spec 7477 5 7478
subst 7768 7789 7769 7794 7795
subst 7768 7769 7551 7788 7796
* 1 17
= 6030 7798
refl 5841
law 7800
subst 7799 151 7472 7486 7801
subst 7765 7766 7551 7797 7802
refl 7762
law 7804
subst 7764 5841 7551 7803 7805
* 1 6030
= 6034 7807
spec 7682 1027 7683
refl 6033
law 7810
subst 7808 6006 7394 7809 7811
subst 6036 7762 7552 7806 7812
subst 6036 7552 7397 7761 7813
subst 6036 7397 6039 7550 7814
subst 6036 6039 748 7393 7815
subst 6035 6033 748 7816 7811
* 151 1817
* 7818 5
* 7819 1780
* 2419 1780
* 7821 17
* 7822 1809
= 7823 1
* 298 1780
= 7263 1938
imp 4453 6286
imp 4425 6323
imp 7828 89
imp 7829 89
imp 4305 7830
imp 7831 89
imp 7832 89
imp 4459 7833
imp 7834 89
imp 7835 89
all 7836
imp 7837 89
imp 7838 89
all 7839
imp 7840 89
imp 7841 89
all 7842
imp 7843 89
imp 7844 89
all 7845
imp 7846 89
imp 4458 7847
imp 7848 89
imp 7827 7849
imp 7850 89
= 4521 1902
imp 7852 89
all 7853
imp 7854 89
imp 7855 6410
= 4487 2216
imp 7857 89
all 7858
imp 7859 89
= 6292 3183
imp 6317 6483
imp 7862 89
imp 7863 89
imp 4569 7864
imp 7865 89
imp 7866 89
imp 7861 7867
imp 7868 89
imp 7869 89
all 7870
imp 7871 89
imp 7872 89
all 7873
imp 7874 89
imp 7875 89
all 7876
imp 7877 89
imp 7878 89
all 7879
imp 7880 89
imp 7860 7881
imp 7882 89
imp 7856 7883
imp 7884 89
= 7375 1902
* 751 1809
= 7887 1364
imp 7032 7888
imp 6116 7889
imp 6226 7890
imp 7886 7891
imp 7885 7892
= 4750 2216
imp 7894 89
all 7895
imp 7896 89
imp 7897 6548
= 4719 2642
imp 7899 89
all 7900
imp 7901 89
= 6416 3480
imp 6477 6621
imp 7904 89
imp 7905 89
imp 4796 7906
imp 7907 89
imp 7908 89
imp 7903 7909
imp 7910 89
imp 7911 89
all 7912
imp 7913 89
imp 7914 89
all 7915
imp 7916 89
imp 7917 89
all 7918
imp 7919 89
imp 7920 89
all 7921
imp 7922 89
imp 7902 7923
imp 7924 89
imp 7898 7925
imp 7926 89
+ 1902 990
= 7928 2216
= 6130 1027
imp 5985 7930
imp 3903 7931
imp 6373 7932
imp 7929 7933
imp 7927 7934
all 7935
= 6405 2642
imp 7937 89
all 7938
imp 7939 89
= 1938 0
imp 7940 7941
= 4851 2885
imp 7943 89
all 7944
imp 7945 89
= 6554 3748
* 59 2885
= 7948 17
imp 7949 89
imp 1090 7950
imp 7951 89
imp 7952 89
imp 6615 7953
imp 7954 89
imp 7955 89
imp 6453 7956
imp 7957 89
imp 7958 89
imp 7947 7959
imp 7960 89
imp 7961 89
all 7962
imp 7963 89
imp 7964 89
all 7965
imp 7966 89
imp 7967 89
all 7968
imp 7969 89
imp 7970 89
all 7971
imp 7972 89
imp 7946 7973
imp 7974 89
imp 7942 7975
imp 7976 89
+ 2216 1019
= 7978 2642
imp 5765 6172
imp 4164 7980
imp 4044 7981
imp 7979 7982
imp 7977 7983
all 7984
all 7985
= 6543 2885
imp 7987 89
all 7988
imp 7989 89
= 1902 0
imp 7990 7991
= 6660 3183
imp 7993 89
all 7994
imp 7995 89
= 6665 4009
* 59 3183
= 7998 17
imp 7999 89
imp 1090 8000
imp 8001 89
imp 8002 89
imp 6726 8003
imp 8004 89
imp 8005 89
imp 6591 8006
imp 8007 89
imp 8008 89
imp 7997 8009
imp 8010 89
imp 8011 89
all 8012
imp 8013 89
imp 8014 89
all 8015
imp 8016 89
imp 8017 89
all 8018
imp 8019 89
imp 8020 89
all 8021
imp 8022 89
imp 7996 8023
imp 8024 89
imp 7992 8025
imp 8026 89
imp 1090 6319
imp 4425 8028
imp 4305 8029
imp 4459 8030
imp 8027 8031
all 8032
all 8033
all 8034
= 6654 3183
imp 8036 89
all 8037
imp 8038 89
imp 8039 712
+ 3183 1
= 8041 3480
imp 8042 89
all 8043
imp 8044 89
+ 4009 117
= 8046 4270
= 527 6566
imp 8048 89
all 8049
imp 8050 89
+ 6571 132
= 17 8052
imp 8053 89
all 8054
imp 8055 89
imp 8056 89
imp 8051 8057
imp 8058 89
imp 8059 89
imp 6563 8060
imp 8061 89
imp 8062 89
imp 945 8063
imp 8064 89
imp 8065 89
all 8066
imp 8067 89
imp 8068 89
all 8069
imp 8070 89
imp 8071 1851
imp 8072 89
imp 8073 89
imp 6702 8074
imp 8075 89
imp 8076 89
imp 8047 8077
imp 8078 89
imp 8079 89
all 8080
imp 8081 89
imp 8082 89
all 8083
imp 8084 89
imp 8085 89
all 8086
imp 8087 89
imp 8088 89
all 8089
imp 8090 89
imp 8045 8091
imp 8092 89
imp 8040 8093
imp 8094 89
imp 6317 1876
imp 4569 8096
imp 7861 8097
imp 8095 8098
all 8099
all 8100
all 8101
all 8102
spec 6835 1772 6836
spec 8103 1780 8104
spec 8035 1364 8105
spec 7986 748 8106
spec 7936 297 8107
spec 7893 5 8108
mp 7851 8109 2416
mp 7826 8110 2416
mp 6116 8111 2416
mp 6250 8112 2416
mp 6910 8113 2416
* 7798 1809
= 7823 8115
imp 4192 6164
imp 4164 6176
imp 8118 89
imp 8119 89
imp 4044 8120
imp 8121 89
imp 8122 89
imp 4198 8123
imp 8124 89
imp 8125 89
all 8126
imp 8127 89
imp 8128 89
all 8129
imp 8130 89
imp 8131 89
all 8132
imp 8133 89
imp 8134 89
all 8135
imp 8136 89
imp 4197 8137
imp 8138 89
imp 8117 8139
imp 8140 89
= 7269 1938
* 300 1780
= 8143 748
imp 5765 8144
imp 6250 8145
imp 6116 8146
imp 8142 8147
imp 7851 8148
+ 1938 946
= 8150 1902
= 6534 1364
imp 6274 8152
imp 3636 8153
imp 6226 8154
imp 8151 8155
imp 7885 8156
all 8157
+ 1902 1817
= 8159 2216
imp 6397 6131
imp 3903 8161
imp 3783 8162
imp 8160 8163
imp 7927 8164
all 8165
all 8166
imp 1090 6172
imp 4164 8168
imp 4044 8169
imp 4198 8170
imp 7977 8171
all 8172
all 8173
all 8174
imp 7990 712
imp 6591 6729
imp 8177 89
imp 8178 89
imp 7997 8179
imp 8180 89
imp 8181 89
all 8182
imp 8183 89
imp 8184 89
all 8185
imp 8186 89
imp 8187 89
all 8188
imp 8189 89
imp 8190 89
all 8191
imp 8192 89
imp 7996 8193
imp 8194 89
imp 8176 8195
imp 8196 89
imp 4305 6751
imp 4459 8198
imp 8197 8199
all 8200
all 8201
all 8202
all 8203
= 6654 748
imp 8205 89
all 8206
imp 8207 89
imp 8208 712
= 1765 3480
imp 8210 89
all 8211
imp 8212 89
= 1770 4270
imp 6702 1854
imp 8215 89
imp 8216 89
imp 8214 8217
imp 8218 89
imp 8219 89
all 8220
imp 8221 89
imp 8222 89
all 8223
imp 8224 89
imp 8225 89
all 8226
imp 8227 89
imp 8228 89
all 8229
imp 8230 89
imp 8213 8231
imp 8232 89
imp 8209 8233
imp 8234 89
= 928 3183
imp 4569 1877
imp 8236 8237
imp 8235 8238
all 8239
all 8240
all 8241
all 8242
all 8243
spec 1886 1772 2416
spec 8244 1809 8245
spec 8204 1817 8246
spec 8175 990 8247
spec 8167 297 8248
spec 8158 132 8249
spec 8149 17 8250
mp 8141 8251 2416
mp 7271 8252 7282
mp 6250 8253 2416
mp 6092 8254 2416
mp 6934 8255 2416
refl 7820
law 8257
subst 8116 7818 297 8256 8258
subst 7824 7825 748 8114 8259
* 1817 1780
* 132 8261
* 17 8262
* 5 8263
= 1 7823
* 132 1817
* 17 8266
* 5 8267
* 8268 1780
* 297 1780
* 117 8270
* 17 8271
* 8272 1809
= 8273 1
* 8267 1780
* 5 8275
* 8271 1809
* 17 8277
= 8278 70
= 8277 1
* 8266 1780
* 17 8281
* 8270 1809
* 117 8283
= 8284 258
* 8270 1
* 1780 1
* 297 8287
= 8286 8288
spec 7425 1817 7426
spec 8289 1780 8290
refl 8282
law 8292
subst 8285 8281 8262 8291 8293
* 8271 1
* 117 8286
= 8295 8296
spec 7438 8266 7439
spec 8297 1780 8298
subst 8280 8282 8263 8294 8299
refl 8276
law 8301
subst 8279 8275 8263 8300 8302
* 8272 1
* 17 8295
= 8304 8305
spec 7451 8267 7452
spec 8306 1780 8307
subst 8274 8276 8264 8303 8308
* 1 1809
= 7823 8310
= 7822 1
* 8267 5
* 8271 17
= 8314 1
* 5 8266
* 17 8316
* 17 8270
* 117 8318
= 8319 1
* 2585 8266
spec 7533 8266 7534
* 69 8266
* 495 8270
* 1 8270
= 8324 8325
refl 8323
law 8327
subst 8326 69 2585 7539 8328
= 1 8324
spec 7783 8266 7784
subst 8330 8323 8317 8331 8328
subst 8320 8323 8321 8329 8332
subst 8320 8321 8268 8322 8333
* 8266 5
* 17 8335
* 8270 17
* 117 8337
= 8338 258
= 8337 1
* 5 1817
* 132 8341
* 17 1780
* 297 8343
= 8344 1
* 7502 1817
spec 7507 1817 7508
* 331 1817
* 5770 1780
* 1 1780
= 8349 8350
refl 8348
law 8352
subst 8351 331 7502 7514 8353
= 1 8349
spec 7521 1817 7522
subst 8355 8348 8342 8356 8353
subst 8345 8348 8346 8354 8357
subst 8345 8346 8316 8347 8358
* 1817 5
* 132 8360
* 1780 17
* 297 8362
= 8363 300
= 8287 8350
spec 66 1817 2416
spec 8365 5 8366
refl 8361
law 8368
subst 8364 8360 8341 8367 8369
spec 8289 5 8290
subst 8340 8361 8342 8370 8371
subst 8340 8342 8316 8359 8372
refl 8336
law 8374
subst 8339 8335 8316 8373 8375
spec 8297 5 8298
subst 8315 8336 8317 8376 8377
subst 8315 8317 8268 8334 8378
= 7822 7798
= 7821 1
* 7472 1817
spec 7477 1817 7478
= 7821 8350
refl 7818
law 8385
subst 8384 151 7472 7486 8386
subst 8381 8382 8267 8383 8387
refl 7819
law 8389
subst 8380 7818 8267 8388 8390
subst 8312 8313 8268 8379 8391
subst 8311 7819 8268 8392 8258
subst 7824 8269 8264 8309 8393
subst 8265 7820 8264 8394 8258
* 8261 7551
* 1780 1809
* 8397 7554
= 8398 1
* 132 1780
* 17 8400
* 5 8401
* 1817 8402
* 297 1809
* 117 8404
* 17 8405
* 1780 8406
= 8407 1
* 1817 8401
* 5 8409
* 1780 8405
* 17 8411
= 8412 70
= 8411 1
* 1817 8400
* 17 8415
* 1780 8404
* 117 8417
= 8418 258
= 8417 1
* 1817 132
* 8421 1780
* 1780 297
* 8423 1809
= 8424 8310
spec 8365 132 8366
refl 8422
law 8427
subst 8425 8421 8266 8426 8428
= 1 8424
* 8423 1
* 1780 300
= 8431 8432
* 1809 5
* 8434 1
* 1809 59
= 8435 8436
all 8437
spec 86 1817 2416
spec 8438 132 8439
spec 8433 1780 8440
subst 8430 8422 8415 8441 8428
subst 8420 8422 8281 8429 8442
subst 8420 8281 8262 8291 8443
refl 8416
law 8445
subst 8419 8415 8262 8444 8446
* 7726 8400
* 117 1780
* 8449 1
* 117 8287
= 8450 8451
spec 7438 1817 7439
spec 8452 8400 8453
* 7734 8400
* 1780 117
* 8456 8404
* 1 8404
= 8457 8458
spec 8365 17 8366
refl 8455
law 8461
subst 8459 7734 7726 8460 8462
= 1 8457
* 8456 1
* 1780 258
= 8465 8466
spec 8438 17 8439
spec 8467 8400 8468
subst 8464 8455 8409 8469 8462
subst 8414 8455 8448 8463 8470
subst 8414 8448 8416 8454 8471
subst 8414 8416 8263 8447 8472
refl 8410
law 8474
subst 8413 8409 8263 8473 8475
* 8341 8401
* 8343 1
* 17 8287
= 8478 8479
spec 7451 1817 7452
spec 8480 8401 8481
* 8360 8401
* 8362 8405
* 1 8405
= 8484 8485
refl 8483
law 8487
subst 8486 8360 8341 8367 8488
= 1 8484
* 8362 1
* 1780 70
= 8491 8492
spec 8438 5 8439
spec 8493 8401 8494
subst 8490 8483 8403 8495 8488
subst 8408 8483 8477 8489 8496
subst 8408 8477 8410 8482 8497
subst 8408 8410 8264 8476 8498
* 1780 7551
* 1817 8500
* 1809 7554
* 1780 8502
= 8503 8287
= 8502 1
* 1780 7472
* 5 8506
* 1809 7474
* 17 8508
= 8509 70
= 8508 1
* 1780 132
* 17 8512
* 1809 297
* 117 8514
= 8515 258
* 1809 1
= 8517 8310
spec 66 1780 2416
spec 8518 132 8519
refl 8513
law 8521
subst 8516 8512 8400 8520 8522
* 8343 132
* 117 1809
* 8525 1
* 117 8517
= 8526 8527
spec 7438 1780 7439
spec 8528 132 8529
* 8362 132
* 1809 117
* 8532 297
= 8533 5215
spec 8518 17 8519
refl 8531
law 8536
subst 8534 8362 8343 8535 8537
= 1 8533
* 8532 1
* 1809 258
= 8540 8541
* 1772 5
* 8543 1
* 1772 59
= 8544 8545
all 8546
spec 86 1780 2416
spec 8547 17 8548
spec 8542 132 8549
subst 8539 8531 8506 8550 8537
subst 8511 8531 8524 8538 8551
subst 8511 8524 8513 8530 8552
subst 8511 8513 8401 8523 8553
refl 8507
law 8555
subst 8510 8506 8401 8554 8556
* 5 1780
* 8558 7472
* 17 1809
* 8560 1
* 17 8517
= 8561 8562
spec 7451 1780 7452
spec 8563 7472 8564
* 7709 7472
* 1809 17
* 8567 7474
= 8568 7736
spec 8518 5 8519
refl 8566
law 8571
subst 8569 7709 8558 8570 8572
= 1 8568
* 8567 1
* 1809 70
= 8575 8576
spec 8547 5 8548
spec 8577 7472 8578
subst 8574 8566 8500 8579 8572
subst 8505 8566 8559 8573 8580
subst 8505 8559 8507 8565 8581
subst 8505 8507 8402 8557 8582
refl 8501
law 8584
subst 8504 8500 8402 8583 8585
* 8397 1
* 1780 8517
= 8587 8588
spec 8438 1780 8439
spec 8589 7551 8590
subst 8399 8501 8403 8586 8591
subst 8399 8403 8264 8499 8592
* 8261 5841
* 8397 6030
= 8595 8587
refl 8594
law 8597
subst 8596 5841 7551 7803 8598
= 6031 7807
spec 8518 1817 8519
* 6005 5841
refl 8602
law 8603
subst 8600 6005 8261 8601 8604
subst 6032 8594 8396 8599 8605
subst 6032 8396 8264 8593 8606
subst 6032 8264 7820 8395 8607
subst 6032 7820 748 8260 8608
subst 6032 748 6033 7817 8609
subst 6029 5841 198 2416 8610
mp 6010 6026 8611
mp 6007 2416 8612
intro 8613
gen 8614
mp 5844 6004 8615
intro 8616
dne 8617
mp 5840 2416 8618
intro 8619
gen 8620
mp 5836 5837 8621
intro 8622
dne 8623
mp 5810 2416 8624
intro 8625
gen 8626
mp 5803 5804 8627
intro 8628
dne 8629
mp 5807 2416 8630
intro 8631
gen 8632
mp 5803 5804 8633
intro 8634
dne 8635
mp 5777 2416 8636
intro 8637
gen 8638
mp 5767 5768 8639
intro 8640
dne 8641
mp 5774 2416 8642
intro 8643
gen 8644
mp 5767 5768 8645
intro 8646
dne 8647
mp 5771 2416 8648
intro 8649
gen 8650
mp 5767 5768 8651
intro 8652
dne 8653
mp 5741 2416 8654
intro 8655
gen 8656
mp 1898 2416 8657
intro 8658
dne 8659
mp 2154 2416 8660
intro 8661
mp 5213 5739 8662
intro 8663
dne 8664
intro 8665
intro 8666
intro 8667
intro 8668
intro 8669
intro 8670
gen 8671
gen 8672
gen 8673
gen 8674
gen 8675
gen 8676
intro 8677
gen 8678
gen 8679
gen 8680
mp 2170 5212 8681
intro 8682
mp 1872 2416 2416
intro 8684
intro 8685
mp 1874 2416 8686
intro 8687
dne 8688
spec 1767 117 2416
mp 929 8690 2416
intro 8691
mp 1769 8689 8692
* 69 297
= 8694 117
* 495 748
= 8696 132
* 553 1364
= 8698 297
* 2153 1027
= 8700 748
* 5740 990
= 8702 1
= 1 1364
= 1888 1783
imp 8705 89
all 8706
imp 8707 89
+ 1788 990
= 17 8709
imp 8710 89
all 8711
imp 8712 89
imp 8713 89
imp 8708 8714
imp 8715 89
imp 8716 89
imp 1779 8717
imp 8718 89
imp 8719 89
imp 945 8720
imp 8721 89
imp 8722 89
all 8723
imp 8724 89
imp 8725 89
all 8726
imp 8727 89
= 2201 1948
imp 8729 89
all 8730
imp 8731 89
+ 1953 1019
= 17 8733
imp 8734 89
all 8735
imp 8736 89
imp 8737 89
imp 8732 8738
imp 8739 89
imp 8740 89
imp 1945 8741
imp 8742 89
imp 8743 89
imp 945 8744
imp 8745 89
imp 8746 89
all 8747
imp 8748 89
imp 8749 89
all 8750
imp 8751 89
= 1364 1
imp 6274 8753
imp 8752 8754
imp 6397 109
imp 2455 8756
all 8757
spec 1756 1019 2416
spec 8758 748 8759
spec 8755 17 8760
mp 8728 8761 2416
mp 1808 8762 2416
refl 748
law 8764
subst 8704 748 17 8763 8765
* 5215 990
= 8767 117
= 2004 1820
imp 8769 89
all 8770
imp 8771 89
+ 1825 1027
= 17 8773
imp 8774 89
all 8775
imp 8776 89
imp 8777 89
imp 8772 8778
imp 8779 89
imp 8780 89
imp 1816 8781
imp 8782 89
imp 8783 89
imp 945 8784
imp 8785 89
imp 8786 89
all 8787
imp 8788 89
imp 8789 89
all 8790
imp 8791 89
imp 5765 2498
imp 8728 8793
imp 6274 109
imp 1973 8795
all 8796
spec 1756 990 2416
spec 8797 297 8798
spec 8794 5 8799
mp 8792 8800 2416
mp 1845 8801 2416
subst 5217 297 5 8802 5304
* 70 990
= 8804 117
= 1759 5323
imp 8806 89
all 8807
imp 8808 89
+ 5328 1364
= 17 8810
imp 8811 89
all 8812
imp 8813 89
imp 8814 89
imp 8809 8815
imp 8816 89
imp 8817 89
imp 5321 8818
imp 8819 89
imp 8820 89
imp 945 8821
imp 8822 89
imp 8823 89
all 8824
imp 8825 89
imp 8826 89
all 8827
imp 8828 89
= 2004 5417
imp 8830 89
all 8831
imp 8832 89
+ 5422 1027
= 17 8834
imp 8835 89
all 8836
imp 8837 89
imp 8838 89
imp 8833 8839
imp 8840 89
imp 8841 89
imp 5415 8842
imp 8843 89
imp 8844 89
imp 945 8845
imp 8846 89
imp 8847 89
all 8848
imp 8849 89
imp 8850 89
all 8851
imp 8852 89
= 297 1
imp 7032 8854
imp 8853 8855
imp 5985 109
imp 1845 8857
all 8858
spec 1756 1364 2416
spec 8859 132 8860
spec 8856 1 8861
mp 8829 8862 2416
imp 722 985
all 8864
all 8865
* 370 5
s 8867
= 527 8868
imp 8869 89
all 8870
imp 8871 89
* 1 8868
+ 8873 132
= 17 8874
imp 8875 89
all 8876
imp 8877 89
imp 8878 89
imp 8872 8879
imp 8880 89
imp 8881 89
imp 8866 8882
imp 8883 89
imp 8884 89
imp 945 8885
imp 8886 89
imp 8887 89
all 8888
imp 8889 89
imp 8890 89
all 8891
imp 8892 89
= 1770 2619
+ 1 132
= 8895 7264
= 132 1027
imp 8896 8897
+ 1 297
= 8899 13
= 297 5
imp 8900 8901
all 8902
spec 46 117 2416
spec 8903 1364 8904
spec 8898 990 8905
+ 1019 132
= 8907 1
= 1 3106
refl 2619
law 8910
subst 8909 2619 1019 2416 8911
subst 8908 1019 2619 8912 2416
mp 8894 8906 8913
subst 8893 117 1364 8914 2416
mp 5801 8863 8915
subst 2502 132 1 8916 2505
subst 8805 1 132 8917 2416
subst 8768 5 297 8803 8918
subst 8703 17 748 8766 8919
intro 8920
mp 1847 2416 2416
intro 8922
intro 8923
mp 1849 2416 8924
intro 8925
dne 8926
mp 1847 8921 8927
intro 8928
mp 1090 2416 2416
intro 8930
intro 8931
mp 1849 2416 8932
intro 8933
dne 8934
mp 1090 8929 8935
intro 8936
mp 1850 2416 2416
intro 8938
intro 8939
mp 1852 2416 8940
intro 8941
dne 8942
mp 1850 8937 8943
intro 8944
mp 1845 2416 2416
intro 8946
intro 8947
mp 1852 2416 8948
intro 8949
dne 8950
mp 1845 8945 8951
intro 8952
mp 1853 2416 2416
intro 8954
intro 8955
mp 1855 2416 8956
intro 8957
dne 8958
mp 1853 8953 8959
intro 8960
mp 1808 2416 2416
intro 8962
intro 8963
mp 1855 2416 8964
intro 8965
dne 8966
mp 1808 8961 8967
intro 8968
mp 1856 2416 2416
intro 8970
intro 8971
mp 1858 2416 8972
intro 8973
dne 8974
mp 1856 8969 8975
intro 8976
mp 1771 2416 2416
intro 8978
intro 8979
mp 1858 2416 8980
intro 8981
dne 8982
mp 1771 8977 8983
intro 8984
mp 1859 8985 2416
mp 8701 2416 8986
intro 8987
gen 8988
mp 1861 2416 8989
intro 8990
dne 8991
mp 8699 2416 8992
intro 8993
gen 8994
mp 1864 2416 8995
intro 8996
dne 8997
mp 8697 2416 8998
intro 8999
gen 9000
mp 1867 2416 9001
intro 9002
dne 9003
mp 8695 2416 9004
intro 9005
gen 9006
mp 1870 8693 9007
intro 9008
dne 9009
intro 9010
intro 9011
intro 9012
intro 9013
intro 9014
gen 9015
gen 9016
gen 9017
gen 9018
gen 9019
gen 9020
gen 9021
mp 1887 8683 9022
intro 9023
= 174 1758
imp 9025 89
all 9026
imp 9027 89
imp 9028 985
all 9029
all 9030
s 528
* 9032 5
s 9033
= 527 9034
imp 9035 89
all 9036
imp 9037 89
* 1 9034
+ 9039 132
= 17 9040
imp 9041 89
all 9042
imp 9043 89
imp 9044 89
imp 9038 9045
imp 9046 89
imp 9047 89
imp 9031 9048
imp 9049 89
imp 9050 89
imp 945 9051
imp 9052 89
imp 9053 89
all 9054
imp 9055 89
imp 9056 89
all 9057
imp 9058 89
= 548 9034
imp 9060 89
all 9061
imp 9062 89
+ 9039 117
= 17 9064
imp 9065 89
all 9066
imp 9067 89
imp 9068 89
imp 9063 9069
imp 9070 89
imp 9071 89
imp 9031 9072
imp 9073 89
imp 9074 89
imp 945 9075
imp 9076 89
imp 9077 89
all 9078
imp 9079 89
imp 9080 89
all 9081
imp 9082 89
imp 9083 109
imp 9059 9084
all 9085
all 9086
imp 1756 9087
all 9088
= 527 932
imp 9090 89
all 9091
imp 9092 89
+ 937 132
= 17 9094
imp 9095 89
all 9096
imp 9097 89
imp 9098 89
imp 9093 9099
imp 9100 89
imp 9101 89
imp 1136 9102
imp 9103 89
imp 9104 89
imp 945 9105
imp 9106 89
imp 9107 89
all 9108
imp 9109 89
imp 9110 89
all 9111
imp 9112 89
imp 1654 109
imp 9113 9114
all 9115
all 9116
ind 1756
spec 1655 1 2416
mp 1654 9119 2416
subst 463 1 51 9120 2593
spec 1655 5 2416
mp 9113 9122 2416
subst 569 51 1 9121 9123
intro 9124
intro 9125
gen 9126
gen 9127
mp 9117 9118 9128
= 17 375
imp 9130 89
imp 1090 9131
imp 9132 89
imp 9133 89
all 9134
= 174 1028
imp 9136 89
all 9137
imp 9138 89
imp 9139 985
all 9140
all 9141
s 1063
* 9143 5
s 9144
= 548 9145
imp 9146 89
all 9147
imp 9148 89
* 1 9145
+ 9150 117
= 17 9151
imp 9152 89
all 9153
imp 9154 89
imp 9155 89
imp 9149 9156
imp 9157 89
imp 9158 89
imp 9142 9159
imp 9160 89
imp 9161 89
imp 945 9162
imp 9163 89
imp 9164 89
all 9165
imp 9166 89
imp 9167 89
all 9168
imp 9169 89
= 174 990
imp 9171 89
all 9172
imp 9173 89
imp 9174 985
all 9175
all 9176
* 1758 5
s 9178
= 548 9179
imp 9180 89
all 9181
imp 9182 89
* 1 9179
+ 9184 117
= 17 9185
imp 9186 89
all 9187
imp 9188 89
imp 9189 89
imp 9183 9190
imp 9191 89
imp 9192 89
imp 9177 9193
imp 9194 89
imp 9195 89
imp 945 9196
imp 9197 89
imp 9198 89
all 9199
imp 9200 89
imp 9201 89
all 9202
imp 9203 89
= 5 536
imp 9205 89
imp 9204 9206
imp 9207 89
imp 9208 89
all 9209
imp 9210 89
imp 9170 9211
spec 1724 17 2416
spec 9212 5 9213
mp 9059 9214 2416
= 17 536
imp 9216 89
imp 9204 9217
imp 9218 89
imp 9219 89
all 9220
= 527 9145
imp 9222 89
all 9223
imp 9224 89
+ 9150 132
= 17 9226
imp 9227 89
all 9228
imp 9229 89
imp 9230 89
imp 9225 9231
imp 9232 89
imp 9233 89
imp 9142 9234
imp 9235 89
imp 9236 89
imp 945 9237
imp 9238 89
imp 9239 89
all 9240
imp 9241 89
imp 9242 89
all 9243
imp 9244 89
= 174 991
imp 9246 89
all 9247
imp 9248 89
imp 9249 985
all 9250
all 9251
s 1758
* 9253 5
s 9254
= 548 9255
imp 9256 89
all 9257
imp 9258 89
* 1 9255
+ 9260 117
= 17 9261
imp 9262 89
all 9263
imp 9264 89
imp 9265 89
imp 9259 9266
imp 9267 89
imp 9268 89
imp 9252 9269
imp 9270 89
imp 9271 89
imp 945 9272
imp 9273 89
imp 9274 89
all 9275
imp 9276 89
imp 9277 89
all 9278
imp 9279 89
= 548 1030
imp 9281 89
all 9282
imp 9283 89
+ 1035 117
= 17 9285
imp 9286 89
all 9287
imp 9288 89
imp 9289 89
imp 9284 9290
imp 9291 89
imp 9292 89
imp 1026 9293
imp 9294 89
imp 9295 89
imp 945 9296
imp 9297 89
imp 9298 89
all 9299
imp 9300 89
imp 9301 89
all 9302
imp 9303 89
* 528 1
= 5 9305
imp 9306 89
imp 9304 9307
imp 9308 89
imp 9309 89
all 9310
imp 9311 89
imp 9280 9312
spec 1724 117 2416
spec 9313 5 9314
mp 9245 9315 2416
= 117 17
* 528 17
= 9318 1
mp 9216 2416 2416
intro 9320
intro 9321
mp 9218 2416 9322
intro 9323
dne 9324
refl 17
law 9326
subst 408 17 536 9325 9327
= 9318 9305
= 527 9179
imp 9330 89
all 9331
imp 9332 89
+ 9184 132
= 17 9334
imp 9335 89
all 9336
imp 9337 89
imp 9338 89
imp 9333 9339
imp 9340 89
imp 9341 89
imp 9177 9342
imp 9343 89
imp 9344 89
imp 945 9345
imp 9346 89
imp 9347 89
all 9348
imp 9349 89
imp 9350 89
all 9351
imp 9352 89
= 989 1030
imp 9354 89
all 9355
imp 9356 89
+ 1035 297
= 17 9358
imp 9359 89
all 9360
imp 9361 89
imp 9362 89
imp 9357 9363
imp 9364 89
imp 9365 89
imp 1026 9366
imp 9367 89
imp 9368 89
imp 945 9369
imp 9370 89
imp 9371 89
all 9372
imp 9373 89
imp 9374 89
all 9375
imp 9376 89
imp 9304 569
imp 9377 9378
imp 5834 109
imp 5372 9380
all 9381
spec 9382 5 2416
spec 9379 1 9383
= 117 533
imp 9385 89
imp 9353 9386
mp 9353 2416 2416
intro 9388
intro 9389
mp 9387 2416 9390
intro 9391
dne 9392
mp 9353 9384 9393
mp 9204 2416 2416
intro 9395
intro 9396
mp 9218 2416 9397
intro 9398
dne 9399
mp 9204 9394 9400
refl 533
law 9402
subst 9329 5 1 9401 9403
subst 9319 536 17 9328 9404
mp 9385 2416 2416
intro 9406
intro 9407
mp 9387 2416 9408
intro 9409
dne 9410
subst 2484 533 17 9405 9411
mp 9317 2416 9412
intro 9413
gen 9414
mp 9221 9316 9415
intro 9416
dne 9417
mp 37 2416 9418
intro 9419
gen 9420
mp 9135 9215 9421
intro 9422
dne 9423
intro 9424
intro 9425
gen 9426
gen 9427
intro 9428
gen 9429
mp 9089 9129 9430
mp 1757 9024 9431
intro 9432
imp 1680 362
all 9434
imp 1727 9435
all 9436
imp 1654 362
all 9438
ind 1727
spec 368 0 2416
subst 362 51 1 9121 9441
intro 9442
gen 9443
mp 9439 9440 9444
= 5 375
imp 9446 89
imp 1090 9447
imp 9448 89
imp 9449 89
all 9450
imp 9451 89
imp 9083 9452
spec 1724 5 2416
spec 9453 1 9454
mp 1680 9455 2416
refl 5
law 9457
subst 432 5 1715 2416 9458
= 358 370
imp 9460 89
all 9461
imp 9462 89
= 358 526
imp 9464 89
all 9465
imp 9466 89
= 358 533
imp 9468 89
all 9469
imp 9470 89
imp 362 9471
imp 9467 9472
spec 1155 173 2416
spec 9473 1 9474
spec 368 17 2416
mp 9463 9475 9476
imp 1090 362
spec 9478 1 2416
mp 1714 9479 2416
mp 362 9477 9480
subst 362 1715 5 9459 9481
intro 9482
mp 1716 2416 2416
intro 9484
intro 9485
mp 1718 2416 9486
intro 9487
dne 9488
mp 1716 9483 9489
intro 9490
mp 1714 2416 2416
intro 9492
intro 9493
mp 1718 2416 9494
intro 9495
dne 9496
mp 1714 9491 9497
intro 9498
mp 1719 9499 2416
mp 437 2416 9500
intro 9501
gen 9502
mp 1721 9456 9503
intro 9504
dne 9505
intro 9506
gen 9507
intro 9508
gen 9509
mp 9437 9445 9510
mp 1728 9433 9511
intro 9512
imp 9135 89
= 117 536
imp 9515 89
imp 9204 9516
imp 9517 89
imp 9518 89
all 9519
imp 9520 89
s 9318
= 7 9522
imp 9523 89
all 9524
imp 9525 89
* 1 9522
+ 9527 5
= 117 9528
imp 9529 89
all 9530
imp 9531 89
imp 9532 89
imp 9526 9533
imp 9534 89
imp 9535 89
all 9536
= 297 958
imp 9538 89
all 9539
imp 9540 89
imp 9541 89
imp 956 9542
imp 9543 89
imp 9544 89
all 9545
imp 9546 89
all 9547
spec 1205 5 2416
spec 9548 1 9549
spec 1203 117 9550
= 132 9305
imp 9552 89
imp 9304 9553
imp 9554 89
imp 9555 89
all 9556
imp 9557 89
spec 9556 1 2416
= 132 938
imp 9560 89
all 9561
imp 9562 89
imp 9563 89
imp 936 9564
imp 9565 89
= 748 958
imp 9567 89
all 9568
imp 9569 89
imp 9570 89
imp 956 9571
imp 9572 89
= 748 977
imp 9574 89
all 9575
imp 9576 89
imp 9577 89
imp 975 9578
imp 9579 89
imp 9573 9580
imp 1059 9581
all 9582
all 9583
= 174 1065
imp 9585 89
all 9586
imp 9587 89
+ 1070 17
= 132 9589
imp 9590 89
all 9591
imp 9592 89
imp 9593 89
imp 9588 9594
imp 9595 89
imp 9596 89
imp 9584 9597
imp 9598 89
imp 9599 89
imp 9566 9600
imp 9601 89
imp 9602 89
all 9603
imp 9604 89
spec 9202 17 2416
* 51 17
s 9607
= 930 9608
imp 9609 89
all 9610
imp 9611 89
* 1 9608
+ 9613 51
= 117 9614
imp 9615 89
all 9616
imp 9617 89
imp 9618 89
imp 9612 9619
imp 9620 89
* 969 132
s 9622
= 968 9623
imp 9624 89
all 9625
imp 9626 89
* 1 9623
+ 9628 966
= 297 9629
imp 9630 89
all 9631
imp 9632 89
imp 9633 89
imp 9627 9634
imp 9635 89
imp 1560 9636
imp 1684 9637
all 9638
all 9639
imp 9640 9536
imp 9641 89
imp 9642 89
imp 9621 9643
imp 9644 89
spec 9603 5 2416
mp 9621 2416 2416
= 548 1028
imp 9648 89
all 9649
imp 9650 89
= 7 1242
imp 9652 89
all 9653
imp 9654 89
* 1 1242
+ 9656 5
= 748 9657
imp 9658 89
all 9659
imp 9660 89
imp 9661 89
imp 9655 9662
imp 9663 89
+ 8868 1
s 370
* 9666 297
s 9667
= 9665 9668
imp 9669 89
all 9670
imp 9671 89
* 1 9668
+ 9673 8867
= 748 9674
imp 9675 89
all 9676
imp 9677 89
imp 9678 89
imp 9672 9679
imp 9680 89
imp 9664 9681
imp 9651 9682
* 969 748
s 9684
= 968 9685
imp 9686 89
all 9687
imp 9688 89
* 1 9685
+ 9690 966
= 1364 9691
imp 9692 89
all 9693
imp 9694 89
imp 9695 89
imp 9689 9696
imp 9697 89
imp 1373 9698
imp 9249 9699
all 9700
spec 9701 5 2416
spec 9683 1 9702
= 2010 1758
imp 9704 89
all 9705
imp 9706 89
= 548 1027
imp 9708 89
all 9709
imp 9710 89
= 1895 5
imp 9712 89
all 9713
imp 9714 89
= 548 5
imp 9716 89
all 9717
imp 9718 89
imp 9715 9719
imp 9711 9720
= 527 17
imp 9722 89
all 9723
imp 9724 89
= 527 5
imp 9726 89
all 9727
imp 9728 89
imp 113 9729
imp 9725 9730
all 9731
spec 130 6 2416
spec 9732 748 9733
spec 9721 1063 9734
mp 1684 9735 2416
spec 107 748 2416
mp 9707 9736 9737
mp 9028 9703 9738
mp 1560 9739 2416
intro 9740
intro 9741
gen 9742
gen 9743
mp 9640 2416 9744
mp 9535 9745 2416
intro 9746
mp 9642 9647 9747
intro 9748
mp 9645 9646 9749
intro 9750
mp 9605 9606 9751
intro 9752
mp 9204 2416 9753
+ 1689 1
* 9032 17
s 9756
= 9755 9757
imp 9758 89
all 9759
imp 9760 89
* 1 9757
+ 9762 1688
= 117 9763
imp 9764 89
all 9765
imp 9766 89
imp 9767 89
imp 9761 9768
imp 9769 89
= 527 9757
imp 9771 89
all 9772
imp 9773 89
+ 9762 132
= 117 9775
imp 9776 89
all 9777
imp 9778 89
imp 9779 89
imp 9774 9780
imp 9781 89
* 9143 117
s 9783
= 989 9784
imp 9785 89
all 9786
imp 9787 89
* 1 9784
+ 9789 297
= 132 9790
imp 9791 89
all 9792
imp 9793 89
imp 9794 89
imp 9788 9795
imp 9796 89
= 7 9784
imp 9798 89
all 9799
imp 9800 89
+ 9789 5
= 132 9802
imp 9803 89
all 9804
imp 9805 89
imp 9806 89
imp 9801 9807
imp 9808 89
imp 9809 2484
imp 9797 9810
* 9253 132
s 9812
= 174 9813
imp 9814 89
all 9815
imp 9816 89
* 1 9813
+ 9818 17
= 297 9819
imp 9820 89
all 9821
imp 9822 89
imp 9823 89
imp 9817 9824
imp 9825 89
= 7 9813
imp 9827 89
all 9828
imp 9829 89
+ 9818 5
= 297 9831
imp 9832 89
all 9833
imp 9834 89
imp 9835 89
imp 9830 9836
imp 9837 89
imp 9838 109
imp 9826 9839
all 9840
= 174 1242
imp 9842 89
all 9843
imp 9844 89
+ 9656 17
= 748 9846
imp 9847 89
all 9848
imp 9849 89
imp 9850 89
imp 9845 9851
imp 9852 89
imp 9664 109
imp 9853 9854
all 9855
all 9856
= 1364 1316
imp 9858 89
all 9859
imp 9860 89
imp 9861 89
imp 1314 9862
imp 9863 89
= 1364 1437
imp 9865 89
all 9866
imp 9867 89
imp 9868 89
imp 1436 9869
imp 9870 89
imp 9871 109
imp 9864 9872
all 9873
all 9874
all 9875
spec 1450 17 2416
spec 9876 5 9877
spec 9857 526 9878
spec 9841 117 9879
spec 9811 536 9880
mp 9782 9881 2416
= 989 528
imp 9883 89
all 9884
imp 9885 89
= 5884 1063
imp 9887 89
all 9888
imp 9889 89
* 1063 117
s 9891
= 7 9892
imp 9893 89
all 9894
imp 9895 89
* 1 9892
+ 9897 5
= 132 9898
imp 9899 89
all 9900
imp 9901 89
imp 9902 89
imp 9896 9903
imp 9904 89
+ 1065 1
= 9906 9784
imp 9907 89
all 9908
imp 9909 89
+ 9789 1064
= 132 9911
imp 9912 89
all 9913
imp 9914 89
imp 9915 89
imp 9910 9916
imp 9917 89
imp 9905 9918
imp 9890 9919
imp 9028 9637
all 9921
spec 9922 132 2416
spec 9920 1 9923
spec 97 526 2416
mp 9886 9924 9925
mp 9535 9926 2416
mp 9770 9882 9927
mp 9515 9754 9928
intro 9929
mp 9518 9559 9930
intro 9931
mp 9558 2416 9932
intro 9933
gen 9934
mp 9537 9551 9935
intro 9936
dne 9937
intro 9938
mp 1668 2416 2416
intro 9940
intro 9941
mp 1670 2416 9942
intro 9943
dne 9944
mp 1668 9939 9945
intro 9946
mp 1592 2416 2416
intro 9948
intro 9949
mp 1670 2416 9950
intro 9951
dne 9952
mp 1592 9947 9953
intro 9954
mp 1671 2416 2416
intro 9956
intro 9957
mp 1673 2416 9958
intro 9959
dne 9960
mp 1671 9955 9961
intro 9962
mp 945 2416 2416
intro 9964
intro 9965
mp 1673 2416 9966
intro 9967
dne 9968
mp 945 9963 9969
intro 9970
mp 1674 9971 2416
mp 9521 2416 9972
intro 9973
gen 9974
mp 1676 2416 9975
intro 9976
dne 9977
mp 9514 2416 9978
intro 9979
gen 9980
mp 1679 2416 9981
intro 9982
dne 9983
intro 9984
gen 9985
gen 9986
mp 1725 9513 9987
intro 9988
= 5 51
= 17 51
= 527 9608
imp 9992 89
all 9993
imp 9994 89
+ 9613 132
= 117 9996
imp 9997 89
all 9998
imp 9999 89
imp 10000 89
imp 9995 10001
imp 10002 89
= 7 9608
imp 10004 89
all 10005
imp 10006 89
+ 9613 5
= 117 10008
imp 10009 89
all 10010
imp 10011 89
imp 10012 89
imp 10007 10013
imp 10014 89
= 117 1
imp 10015 10016
imp 10003 10017
* 51 117
s 10019
= 174 10020
imp 10021 89
all 10022
imp 10023 89
* 1 10020
+ 10025 17
= 132 10026
imp 10027 89
all 10028
imp 10029 89
imp 10030 89
imp 10024 10031
imp 10032 89
= 7 10020
imp 10034 89
all 10035
imp 10036 89
+ 10025 5
= 132 10038
imp 10039 89
all 10040
imp 10041 89
imp 10042 89
imp 10037 10043
imp 10044 89
imp 10045 109
imp 10033 10046
all 10047
= 748 1316
imp 10049 89
all 10050
imp 10051 89
imp 10052 89
imp 1314 10053
imp 10054 89
= 748 1437
imp 10056 89
all 10057
imp 10058 89
imp 10059 89
imp 1436 10060
imp 10061 89
imp 10062 109
imp 10055 10063
all 10064
all 10065
all 10066
spec 1450 5 2416
spec 10067 1 10068
spec 1448 0 10069
spec 10048 17 10070
spec 10018 51 10071
mp 1642 10072 2416
mp 945 10073 2416
intro 10074
mp 1642 2416 2416
intro 10076
intro 10077
mp 1644 2416 10078
intro 10079
dne 10080
mp 1642 10075 10081
intro 10082
mp 1136 2416 2416
intro 10084
intro 10085
mp 1644 2416 10086
intro 10087
dne 10088
mp 1136 10083 10089
intro 10090
mp 1645 2416 2416
intro 10092
intro 10093
mp 1647 2416 10094
intro 10095
dne 10096
mp 1645 10091 10097
intro 10098
mp 1647 2416 9966
intro 10100
dne 10101
mp 945 10099 10102
intro 10103
mp 1648 10104 2416
mp 9991 2416 10105
intro 10106
gen 10107
mp 1650 2416 10108
intro 10109
dne 10110
mp 9990 2416 10111
intro 10112
gen 10113
mp 1653 2416 10114
intro 10115
dne 10116
intro 10117
gen 10118
mp 1656 9989 10119
intro 10120
imp 1680 89
all 10122
imp 10123 89
imp 1629 10124
all 10125
imp 1654 89
all 10127
imp 10128 89
ind 1629
spec 10127 51 2416
mp 1148 10131 2416
intro 10132
mp 10129 10130 10133
imp 9083 89
all 10135
imp 10136 89
spec 10135 58 2416
* 528 117
s 10139
+ 10140 1
= 10141 9034
imp 10142 89
all 10143
imp 10144 89
+ 9039 10139
= 17 10146
imp 10147 89
all 10148
imp 10149 89
imp 10150 89
imp 10145 10151
imp 10152 89
imp 10153 89
imp 9031 10154
imp 10155 89
imp 10156 89
imp 945 10157
imp 10158 89
imp 10159 89
all 10160
imp 10161 89
imp 10162 89
all 10163
imp 10164 89
imp 1714 10165
spec 1625 5 2416
spec 10166 1 10167
mp 1585 10168 2416
mp 1623 10138 10169
intro 10170
mp 10137 2416 10171
intro 10172
gen 10173
mp 1628 2416 10174
intro 10175
dne 10176
intro 10177
gen 10178
mp 10126 10134 10179
mp 1630 10121 10180
intro 10181
* 528 132
s 10183
+ 10184 1
= 10185 9034
imp 10186 89
all 10187
imp 10188 89
+ 9039 10183
= 17 10190
imp 10191 89
all 10192
imp 10193 89
imp 10194 89
imp 10189 10195
imp 10196 89
imp 10197 89
imp 9031 10198
imp 10199 89
imp 10200 89
imp 945 10201
imp 10202 89
imp 10203 89
all 10204
imp 10205 89
imp 10206 89
all 10207
imp 10208 89
* 1063 297
s 10210
+ 10211 1
= 10212 9145
imp 10213 89
all 10214
imp 10215 89
+ 9150 10210
= 17 10217
imp 10218 89
all 10219
imp 10220 89
imp 10221 89
imp 10216 10222
imp 10223 89
imp 10224 89
imp 9142 10225
imp 10226 89
imp 10227 89
imp 945 10228
imp 10229 89
imp 10230 89
all 10231
imp 10232 89
imp 10233 89
all 10234
imp 10235 89
= 7 1239
imp 10237 89
all 10238
imp 10239 89
* 1 1239
+ 10241 5
= 748 10242
imp 10243 89
all 10244
imp 10245 89
imp 10246 89
imp 10240 10247
imp 10248 89
imp 10249 965
imp 9139 10250
all 10251
all 10252
imp 10253 89
imp 10224 10254
imp 10255 89
imp 10256 89
all 10257
imp 10258 89
imp 10259 89
all 10260
imp 1373 965
imp 9249 10262
all 10263
all 10264
imp 10265 89
imp 9268 10266
imp 10267 89
imp 10268 89
all 10269
imp 10270 89
imp 10271 89
all 10272
imp 10273 89
* 370 17
= 990 1510
imp 10276 89
all 10277
imp 10278 89
imp 10279 89
imp 1508 10280
imp 10281 89
imp 10282 965
imp 1502 10283
all 10284
all 10285
imp 10286 89
imp 1498 10287
imp 10288 89
imp 10289 89
all 10290
imp 10291 89
imp 10292 89
all 10293
imp 10294 89
all 10295
all 10296
spec 1533 5 2416
spec 10297 1 10298
spec 1531 370 10299
spec 10274 10275 10300
* 1758 748
s 10302
+ 10303 1
= 10304 9255
imp 10305 89
all 10306
imp 10307 89
+ 9260 10302
= 17 10309
imp 10310 89
all 10311
imp 10312 89
imp 10313 89
imp 10308 10314
imp 10315 89
imp 10316 89
imp 9252 10317
imp 10318 89
imp 10319 89
imp 945 10320
imp 10321 89
imp 10322 89
all 10323
imp 10324 89
imp 10325 89
all 10326
imp 10327 89
= 174 2200
imp 10329 89
all 10330
imp 10331 89
imp 10332 985
all 10333
all 10334
* 1028 1364
s 10336
+ 10337 1
s 1028
* 10339 5
s 10340
= 10338 10341
imp 10342 89
all 10343
imp 10344 89
* 1 10341
+ 10346 10336
= 17 10347
imp 10348 89
all 10349
imp 10350 89
imp 10351 89
imp 10345 10352
imp 10353 89
imp 10354 89
imp 10335 10355
imp 10356 89
imp 10357 89
imp 945 10358
imp 10359 89
imp 10360 89
all 10361
imp 10362 89
imp 10363 89
all 10364
imp 10365 89
= 117 938
imp 10367 89
all 10368
imp 10369 89
imp 10370 89
imp 936 10371
imp 10372 89
= 297 977
imp 10374 89
all 10375
imp 10376 89
imp 10377 89
imp 975 10378
imp 10379 89
imp 9544 10380
imp 9249 10381
all 10382
all 10383
= 117 10309
imp 10385 89
all 10386
imp 10387 89
imp 10388 89
imp 10308 10389
imp 10390 89
imp 10391 89
imp 10384 10392
imp 10393 89
imp 10394 89
imp 10373 10395
imp 10396 89
imp 10397 89
all 10398
imp 10399 89
spec 10364 5 2416
spec 10398 1 2416
= 930 10020
imp 10403 89
all 10404
imp 10405 89
+ 10025 51
= 132 10407
imp 10408 89
all 10409
imp 10410 89
imp 10411 89
imp 10406 10412
imp 10413 89
= 358 1063
imp 10415 89
all 10416
imp 10417 89
= 358 1758
imp 10419 89
all 10420
imp 10421 89
* 51 132
s 10423
= 7 10424
imp 10425 89
all 10426
imp 10427 89
* 1 10424
+ 10429 5
= 297 10430
imp 10431 89
all 10432
imp 10433 89
imp 10434 89
imp 10428 10435
imp 10436 89
imp 10437 10015
imp 10422 10438
spec 10252 0 2416
spec 10439 51 10440
spec 368 297 2416
mp 10418 10441 10442
mp 10414 10443 2416
mp 945 2416 10444
= 5 1364
imp 10446 89
* 969 297
s 10448
= 968 10449
imp 10450 89
all 10451
imp 10452 89
* 1 10449
+ 10454 966
= 748 10455
imp 10456 89
all 10457
imp 10458 89
imp 10459 89
imp 10453 10460
imp 10461 89
+ 969 1
= 10463 1028
imp 10464 89
all 10465
imp 10466 89
+ 9666 1
= 10468 991
imp 10469 89
all 10470
imp 10471 89
* 9666 748
s 10473
= 7 10474
imp 10475 89
all 10476
imp 10477 89
* 1 10474
+ 10479 5
= 1364 10480
imp 10481 89
all 10482
imp 10483 89
imp 10484 89
imp 10478 10485
imp 10486 89
* 9666 132
s 10488
= 7 10489
imp 10490 89
all 10491
imp 10492 89
* 1 10489
+ 10494 5
= 297 10495
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 10493 10500
imp 10501 89
imp 10487 10502
imp 10472 10503
imp 1517 10249
imp 10332 10505
all 10506
spec 10507 6 2416
spec 10504 58 10508
= 10468 6
imp 10510 89
all 10511
imp 10512 89
imp 9719 10513
spec 180 6 2416
spec 10514 1364 10515
mp 1059 10516 2416
mp 10467 10509 10517
= 548 990
imp 10519 89
all 10520
imp 10521 89
* 370 748
s 10523
= 7 10524
imp 10525 89
all 10526
imp 10527 89
* 1 10524
+ 10529 5
= 1364 10530
imp 10531 89
all 10532
imp 10533 89
imp 10534 89
imp 10528 10535
imp 10536 89
= 9665 10474
imp 10538 89
all 10539
imp 10540 89
+ 10479 8867
= 1364 10542
imp 10543 89
all 10544
imp 10545 89
imp 10546 89
imp 10541 10547
imp 10548 89
imp 10537 10549
imp 10522 10550
* 969 1364
s 10552
= 968 10553
imp 10554 89
all 10555
imp 10556 89
* 1 10553
+ 10558 966
= 1027 10559
imp 10560 89
all 10561
imp 10562 89
imp 10563 89
imp 10557 10564
imp 10565 89
imp 1517 10566
imp 1023 10567
all 10568
spec 10569 5 2416
spec 10551 1 10570
mp 1059 10571 2416
all 10507
= 174 2632
imp 10574 89
all 10575
imp 10576 89
imp 10577 1550
all 10578
all 10579
= 548 991
imp 10581 89
all 10582
imp 10583 89
imp 1444 10537
imp 10584 10585
imp 10580 10586
= 174 1818
imp 10588 89
all 10589
imp 10590 89
* 173 990
s 10592
= 7 10593
imp 10594 89
all 10595
imp 10596 89
* 1 10593
+ 10598 5
= 1019 10599
imp 10600 89
all 10601
imp 10602 89
imp 10603 89
imp 10597 10604
imp 10605 89
imp 10606 1517
imp 10591 10607
all 10608
all 10609
imp 10249 1517
imp 10332 10611
imp 10610 10612
all 10613
* 173 1019
s 10615
= 7 10616
imp 10617 89
all 10618
imp 10619 89
* 1 10616
+ 10621 5
= 946 10622
imp 10623 89
all 10624
imp 10625 89
imp 10626 89
imp 10620 10627
imp 10628 89
imp 10629 1549
imp 722 10630
all 10631
all 10632
imp 1373 1549
imp 678 10634
imp 10633 10635
all 10636
all 10637
* 173 946
s 10639
= 7 10640
imp 10641 89
all 10642
imp 10643 89
* 1 10640
+ 10645 5
= 1817 10646
imp 10647 89
all 10648
imp 10649 89
imp 10650 89
imp 10644 10651
imp 10652 89
= 1019 1366
imp 10654 89
all 10655
imp 10656 89
imp 10657 89
imp 1363 10658
imp 10659 89
imp 10653 10660
imp 722 10661
all 10662
all 10663
= 1027 1463
imp 10665 89
all 10666
imp 10667 89
imp 10668 89
imp 1461 10669
imp 10670 89
imp 10671 10606
imp 678 10672
imp 10664 10673
all 10674
all 10675
all 10676
* 173 1817
s 10678
= 7 10679
imp 10680 89
all 10681
imp 10682 89
* 1 10679
+ 10684 5
= 1780 10685
imp 10686 89
all 10687
imp 10688 89
imp 10689 89
imp 10683 10690
imp 10691 89
imp 10692 1373
imp 722 10693
all 10694
all 10695
imp 1560 10629
imp 678 10697
imp 10696 10698
all 10699
all 10700
all 10701
all 10702
= 1809 1542
imp 10704 89
all 10705
imp 10706 89
imp 10707 89
imp 1540 10708
imp 10709 89
imp 10710 1373
imp 722 10711
all 10712
all 10713
= 1817 1366
imp 10715 89
all 10716
imp 10717 89
imp 10718 89
imp 1363 10719
imp 10720 89
imp 1560 10721
imp 678 10722
imp 10714 10723
all 10724
all 10725
all 10726
all 10727
all 10728
spec 1569 297 2416
spec 10729 132 10730
spec 10703 117 10731
spec 10677 17 10732
spec 10638 1758 10733
spec 10614 5 10734
spec 10587 1 10735
mp 10573 10736 2416
mp 9139 10737 2416
mp 965 10738 2416
mp 10249 10572 10739
mp 10462 10518 10740
intro 10741
= 25 1027
imp 10743 89
all 10744
imp 10745 89
imp 570 9719
imp 126 10747
spec 215 5 2416
spec 10748 1364 10749
= 548 6
imp 10751 89
all 10752
imp 10753 89
imp 10754 126
spec 460 5 2416
spec 10755 1364 10756
mp 9139 10757 2416
mp 10746 10750 10758
mp 10447 10759 2416
mp 1059 10742 10760
mp 984 2416 10761
intro 10762
* 6 17
s 10764
+ 10765 1
s 6
* 10767 132
s 10768
= 10766 10769
imp 10770 89
all 10771
imp 10772 89
* 1 10769
+ 10774 10764
= 297 10775
imp 10776 89
all 10777
imp 10778 89
imp 10779 89
imp 10773 10780
imp 10781 89
subst 432 5 1364 2416 9458
+ 993 1
s 991
* 10785 132
s 10786
= 10784 10787
imp 10788 89
all 10789
imp 10790 89
* 1 10787
+ 10792 992
= 297 10793
imp 10794 89
all 10795
imp 10796 89
imp 10797 89
imp 10791 10798
imp 10799 89
* 1028 117
s 10801
= 7 10802
imp 10803 89
all 10804
imp 10805 89
* 1 10802
+ 10807 5
= 132 10808
imp 10809 89
all 10810
imp 10811 89
imp 10812 89
imp 10806 10813
imp 10814 89
= 1759 10802
imp 10816 89
all 10817
imp 10818 89
+ 10807 1364
= 132 10820
imp 10821 89
all 10822
imp 10823 89
imp 10824 89
imp 10819 10825
imp 10826 89
* 991 132
s 10828
= 2004 10829
imp 10830 89
all 10831
imp 10832 89
* 1 10829
+ 10834 1027
= 297 10835
imp 10836 89
all 10837
imp 10838 89
imp 10839 89
imp 10833 10840
imp 10841 89
= 7 10829
imp 10843 89
all 10844
imp 10845 89
+ 10834 5
= 297 10847
imp 10848 89
all 10849
imp 10850 89
imp 10851 89
imp 10846 10852
imp 10853 89
imp 10854 8753
imp 10842 10855
* 2200 297
s 10857
= 174 10858
imp 10859 89
all 10860
imp 10861 89
* 1 10858
+ 10863 17
= 748 10864
imp 10865 89
all 10866
imp 10867 89
imp 10868 89
imp 10862 10869
imp 10870 89
= 7 10858
imp 10872 89
all 10873
imp 10874 89
+ 10863 5
= 748 10876
imp 10877 89
all 10878
imp 10879 89
imp 10880 89
imp 10875 10881
imp 10882 89
imp 10883 109
imp 10871 10884
all 10885
= 174 10524
imp 10887 89
all 10888
imp 10889 89
+ 10529 17
= 1364 10891
imp 10892 89
all 10893
imp 10894 89
imp 10895 89
imp 10890 10896
imp 10897 89
imp 10537 109
imp 10898 10899
all 10900
all 10901
= 1027 1316
imp 10903 89
all 10904
imp 10905 89
imp 10906 89
imp 1314 10907
imp 10908 89
= 1027 1437
imp 10910 89
all 10911
imp 10912 89
imp 10913 89
imp 1436 10914
imp 10915 89
imp 10916 109
imp 10909 10917
all 10918
all 10919
all 10920
spec 1450 117 2416
spec 10921 17 10922
spec 10902 1364 10923
spec 10886 748 10924
spec 10856 1 10925
* 1028 297
s 10927
= 1759 10928
imp 10929 89
all 10930
imp 10931 89
* 1 10928
+ 10933 1364
= 748 10934
imp 10935 89
all 10936
imp 10937 89
imp 10938 89
imp 10932 10939
imp 10940 89
= 2004 1028
imp 10942 89
all 10943
imp 10944 89
= 1888 991
imp 10946 89
all 10947
imp 10948 89
* 991 748
s 10950
= 7 10951
imp 10952 89
all 10953
imp 10954 89
* 1 10951
+ 10956 5
= 1364 10957
imp 10958 89
all 10959
imp 10960 89
imp 10961 89
imp 10955 10962
imp 10963 89
imp 10964 10854
imp 10949 10965
spec 10507 1364 2416
spec 10966 748 10967
spec 97 1758 2416
mp 10945 10968 10969
mp 10941 10970 2416
mp 10827 10926 10971
= 174 1279
imp 10973 89
all 10974
imp 10975 89
* 1 1279
+ 10977 17
= 297 10978
imp 10979 89
all 10980
imp 10981 89
imp 10982 89
imp 10976 10983
imp 10984 89
subst 10985 5 1364 2416 2416
mp 10815 10972 10986
subst 10800 748 1 10987 2416
subst 10782 1364 5 10783 10988
mp 984 2416 10989
intro 10990
mp 10447 10763 10991
intro 10992
dne 10993
intro 10994
intro 10995
gen 10996
gen 10997
mp 9142 2416 10998
mp 10224 10999 2416
intro 11000
mp 10227 10445 11001
intro 11002
mp 10230 10402 11003
intro 11004
mp 10400 10401 11005
intro 11006
intro 11007
mp 10253 2416 2416
intro 11009
intro 11010
mp 10255 2416 11011
intro 11012
dne 11013
mp 10253 11008 11014
intro 11015
mp 10224 2416 2416
intro 11017
intro 11018
mp 10255 2416 11019
intro 11020
dne 11021
mp 10224 11016 11022
intro 11023
mp 10256 11024 2416
mp 10366 2416 11025
intro 11026
gen 11027
mp 10258 2416 11028
intro 11029
dne 11030
mp 10328 2416 11031
intro 11032
gen 11033
mp 10261 10301 11034
intro 11035
dne 11036
intro 11037
mp 1498 2416 2416
intro 11039
intro 11040
mp 1575 2416 11041
intro 11042
dne 11043
mp 1498 11038 11044
intro 11045
mp 1573 2416 2416
intro 11047
intro 11048
mp 1575 2416 11049
intro 11050
dne 11051
mp 1573 11046 11052
intro 11053
mp 1576 2416 2416
intro 11055
intro 11056
mp 1578 2416 11057
intro 11058
dne 11059
mp 1576 11054 11060
intro 11061
mp 1578 2416 9966
intro 11063
dne 11064
mp 945 11062 11065
intro 11066
mp 1579 11067 2416
mp 10236 2416 11068
intro 11069
gen 11070
mp 1581 2416 11071
intro 11072
dne 11073
mp 10209 2416 11074
intro 11075
gen 11076
mp 1584 2416 11077
intro 11078
dne 11079
intro 11080
gen 11081
gen 11082
mp 1626 10182 11083
intro 11084
* 370 1364
s 11086
= 7 11087
imp 11088 89
all 11089
imp 11090 89
* 1 11087
+ 11092 5
= 1027 11093
imp 11094 89
all 11095
imp 11096 89
imp 11097 89
imp 11091 11098
imp 11099 89
imp 11100 89
all 11101
imp 1549 89
all 11103
imp 11104 89
= 1019 958
imp 11106 89
all 11107
imp 11108 89
imp 11109 89
imp 956 11110
imp 11111 89
imp 11112 89
all 11113
imp 11114 89
all 11115
spec 1205 748 2416
spec 11116 297 11117
spec 11105 5 11118
= 174 11087
imp 11120 89
all 11121
imp 11122 89
+ 11092 17
= 1027 11124
imp 11125 89
all 11126
imp 11127 89
imp 11128 89
imp 11123 11129
imp 11130 89
* 526 1027
s 11132
= 7 11133
imp 11134 89
all 11135
imp 11136 89
* 1 11133
+ 11138 5
= 990 11139
imp 11140 89
all 11141
imp 11142 89
imp 11143 89
imp 11137 11144
imp 11145 89
* 526 748
s 11147
= 174 11148
imp 11149 89
all 11150
imp 11151 89
* 1 11148
+ 11153 17
= 1364 11154
imp 11155 89
all 11156
imp 11157 89
imp 11158 89
imp 11152 11159
imp 11160 89
= 7 11148
imp 11162 89
all 11163
imp 11164 89
+ 11153 5
= 1364 11166
imp 11167 89
all 11168
imp 11169 89
imp 11170 89
imp 11165 11171
imp 11172 89
imp 11173 109
imp 11161 11174
* 528 1364
s 11176
= 174 11177
imp 11178 89
all 11179
imp 11180 89
* 1 11177
+ 11182 17
= 1027 11183
imp 11184 89
all 11185
imp 11186 89
imp 11187 89
imp 11181 11188
imp 11189 89
= 7 11177
imp 11191 89
all 11192
imp 11193 89
+ 11182 5
= 1027 11195
imp 11196 89
all 11197
imp 11198 89
imp 11199 89
imp 11194 11200
imp 11201 89
imp 11202 109
imp 11190 11203
all 11204
* 370 1027
s 11206
= 174 11207
imp 11208 89
all 11209
imp 11210 89
* 1 11207
+ 11212 17
= 990 11213
imp 11214 89
all 11215
imp 11216 89
imp 11217 89
imp 11211 11218
imp 11219 89
= 7 11207
imp 11221 89
all 11222
imp 11223 89
+ 11212 5
= 990 11225
imp 11226 89
all 11227
imp 11228 89
imp 11229 89
imp 11224 11230
imp 11231 89
imp 11232 109
imp 11220 11233
all 11234
all 11235
= 1019 1316
imp 11237 89
all 11238
imp 11239 89
imp 11240 89
imp 1314 11241
imp 11242 89
= 1019 1437
imp 11244 89
all 11245
imp 11246 89
imp 11247 89
imp 1436 11248
imp 11249 89
imp 11250 109
imp 11243 11251
all 11252
all 11253
all 11254
spec 1450 297 2416
spec 11255 132 11256
spec 11236 17 11257
spec 11205 1 11258
spec 11175 5 11259
= 548 132
imp 11261 89
all 11262
imp 11263 89
= 527 297
imp 11265 89
all 11266
imp 11267 89
imp 11146 11173
imp 11268 11269
imp 1502 10607
all 11271
spec 11272 17 2416
spec 11270 1 11273
mp 11264 11274 2416
mp 11100 11275 2416
mp 9664 11260 11276
mp 9853 11277 2416
subst 11146 1 5 11278 2416
mp 11131 2416 11279
intro 11280
gen 11281
mp 11102 11119 11282
intro 11283
dne 11284
intro 11285
intro 11286
intro 11287
gen 11288
gen 11289
gen 11290
gen 11291
gen 11292
gen 11293
gen 11294
mp 1570 11085 11295
intro 11296
imp 1230 1172
imp 362 11298
all 11299
+ 297 17
+ 11301 1
= 11302 5
imp 11303 89
all 11304
imp 11305 89
imp 11306 89
imp 11300 11307
imp 11308 89
imp 11309 89
imp 362 11310
imp 11311 89
imp 11312 89
all 11313
+ 5313 1
= 11315 5
imp 11316 89
all 11317
imp 11318 89
imp 11319 89
imp 1175 11320
imp 11321 89
imp 11322 89
imp 362 11323
imp 11324 89
imp 11325 89
all 11326
imp 11327 89
spec 1185 118 2416
spec 11328 5 11329
imp 1549 965
imp 1684 11331
all 11332
all 11333
imp 11334 89
imp 1740 11335
imp 11336 89
imp 11337 89
all 11338
imp 11339 89
imp 11340 89
all 11341
imp 11342 89
imp 1517 1470
imp 1502 11344
all 11345
all 11346
imp 11347 89
all 11348
+ 297 1
= 11350 5
imp 11351 89
all 11352
imp 11353 89
= 8 297
imp 11355 89
all 11356
imp 11357 89
imp 11358 1172
imp 362 11359
all 11360
= 1765 5
imp 11362 89
all 11363
imp 11364 89
imp 1549 1470
imp 1684 11366
all 11367
all 11368
imp 11369 89
all 11370
imp 11371 89
imp 11365 11372
imp 11361 11373
imp 362 11374
= 2010 5
imp 11376 89
all 11377
imp 11378 89
imp 10606 1470
imp 722 11380
all 11381
all 11382
imp 11383 89
all 11384
imp 11385 89
imp 11379 11386
imp 1175 11387
imp 362 11388
all 11389
= 946 1366
imp 11391 89
all 11392
imp 11393 89
imp 11394 89
imp 1363 11395
imp 11396 89
imp 11397 1470
imp 722 11398
all 11399
all 11400
imp 11401 89
all 11402
imp 11403 89
imp 9715 11404
imp 1175 11405
imp 362 11406
all 11407
all 11408
spec 1483 132 2416
spec 11409 117 11410
spec 11390 17 11411
spec 11375 1 11412
mp 362 11413 2416
mp 11300 11414 2416
= 11350 11301
imp 11416 89
all 11417
imp 11418 89
= 1765 5313
imp 11420 89
all 11421
imp 11422 89
imp 11319 11365
imp 11423 11424
= 2010 17
imp 11426 89
all 11427
imp 11428 89
imp 113 11379
imp 11429 11430
all 11431
+ 132 5
spec 130 132 2416
spec 11432 11433 11434
spec 11425 1 11435
= 11433 11433
spec 11417 5 2416
refl 11433
law 11439
mp 11437 11438 11440
intro 11441
mp 11419 11436 11442
mp 11306 11443 2416
mp 11354 11415 11444
= 989 1065
imp 11446 89
all 11447
imp 11448 89
+ 1070 297
= 17 11450
imp 11451 89
all 11452
imp 11453 89
imp 11454 89
imp 11449 11455
imp 11456 89
imp 10606 965
imp 1059 11458
all 11459
all 11460
imp 11461 89
imp 11457 11462
imp 11463 89
imp 11464 89
all 11465
imp 11466 89
imp 11467 89
all 11468
imp 11469 89
= 527 10140
imp 11471 89
all 11472
imp 11473 89
* 1 10140
+ 11475 132
= 5 11476
imp 11477 89
all 11478
imp 11479 89
imp 11480 89
imp 11474 11481
imp 11482 89
= 132 10242
imp 11484 89
all 11485
imp 11486 89
imp 11487 89
imp 10240 11488
imp 11489 89
= 117 10242
imp 11491 89
all 11492
imp 11493 89
imp 11494 89
imp 10240 11495
imp 11496 89
imp 11490 11497
imp 1684 11498
all 11499
all 11500
imp 11501 89
imp 11483 11502
imp 11503 89
imp 11504 89
all 11505
imp 11358 1274
imp 362 11507
all 11508
= 8 748
imp 11510 89
all 11511
imp 11512 89
imp 11513 1347
imp 362 11514
all 11515
* 1063 132
s 11517
= 174 11518
imp 11519 89
all 11520
imp 11521 89
* 1 11518
+ 11523 17
= 5 11524
imp 11525 89
all 11526
imp 11527 89
imp 11528 89
imp 11522 11529
imp 11530 89
= 297 1366
imp 11532 89
all 11533
imp 11534 89
imp 11535 89
imp 1363 11536
imp 11537 89
imp 11538 1380
imp 1059 11539
all 11540
all 11541
imp 11542 89
imp 11531 11543
imp 11544 89
imp 11545 89
all 11546
imp 11547 89
imp 1168 11548
imp 11516 11549
imp 413 11550
imp 1168 1234
imp 362 11552
all 11553
= 5 9846
imp 11555 89
all 11556
imp 11557 89
imp 11558 89
imp 9845 11559
imp 11560 89
= 748 1510
imp 11562 89
all 11563
imp 11564 89
imp 11565 89
imp 1508 11566
imp 11567 89
= 117 1510
imp 11569 89
all 11570
imp 11571 89
imp 11572 89
imp 1508 11573
imp 11574 89
imp 11568 11575
imp 722 11576
all 11577
all 11578
imp 11579 89
imp 11561 11580
imp 11581 89
imp 11582 89
all 11583
imp 11584 89
imp 1230 11585
imp 11554 11586
imp 1226 11587
all 11588
spec 1396 1 2416
spec 1395 5 11590
spec 11589 117 11591
spec 11551 17 11592
mp 437 11593 2416
mp 11509 11594 2416
= 11315 17
imp 11596 89
all 11597
imp 11598 89
= 118 5313
imp 11600 89
all 11601
imp 11602 89
+ 1364 132
= 133 11604
imp 11605 89
all 11606
imp 11607 89
+ 11604 1
= 11609 5
imp 11610 89
all 11611
imp 11612 89
imp 11613 1455
imp 11608 11614
= 11350 17
imp 11616 89
all 11617
imp 11618 89
imp 113 11354
imp 11619 11620
all 11621
spec 130 17 2416
spec 11622 11301 11623
spec 11615 5 11624
+ 17 297
= 11626 11301
spec 11601 297 2416
+ 1 117
= 118 11629
spec 15 17 2416
spec 11630 297 11631
mp 11627 11628 11632
intro 11633
mp 11603 11625 11634
mp 11599 11635 2416
mp 122 11595 11636
= 5884 9179
imp 11638 89
all 11639
imp 11640 89
+ 9184 748
= 17 11642
imp 11643 89
all 11644
imp 11645 89
imp 11646 89
imp 11641 11647
imp 11648 89
imp 10629 965
imp 9174 11650
all 11651
all 11652
imp 11653 89
imp 11649 11654
imp 11655 89
imp 11656 89
all 11657
imp 11658 89
imp 11659 89
all 11660
imp 11661 89
spec 11660 1 2416
imp 1549 11497
imp 1684 11664
all 11665
all 11666
imp 11667 89
imp 11483 11668
imp 11669 89
spec 11465 17 2416
mp 11483 2416 2416
= 297 10530
imp 11673 89
all 11674
imp 11675 89
imp 11676 89
imp 10528 11677
imp 11678 89
= 132 10530
imp 11680 89
all 11681
imp 11682 89
imp 11683 89
imp 10528 11684
imp 11685 89
imp 11679 11686
imp 9711 11687
= 297 1510
imp 11689 89
all 11690
imp 11691 89
imp 11692 89
imp 1508 11693
imp 11694 89
imp 11568 11695
imp 9174 11696
all 11697
spec 11698 5 2416
spec 11688 1 11699
mp 1684 11700 2416
* 370 990
s 11702
= 7 11703
imp 11704 89
all 11705
imp 11706 89
* 1 11703
+ 11708 5
= 1019 11709
imp 11710 89
all 11711
imp 11712 89
imp 11713 89
imp 11707 11714
imp 11715 89
imp 11716 11679
imp 9711 11717
imp 10629 11568
imp 9174 11719
all 11720
spec 11721 5 2416
spec 11718 1 11722
mp 1684 11723 2416
mp 1549 11724 2416
mp 11490 11701 11725
intro 11726
intro 11727
gen 11728
gen 11729
mp 11667 11672 11730
intro 11731
mp 11670 11671 11732
intro 11733
mp 11467 11663 11734
intro 11735
intro 11736
mp 11501 2416 2416
intro 11738
intro 11739
mp 11503 2416 11740
intro 11741
dne 11742
mp 11501 11737 11743
intro 11744
intro 11672
intro 11746
mp 11503 2416 11747
intro 11748
dne 11749
mp 11483 11745 11750
intro 11751
mp 11504 11752 2416
mp 11662 2416 11753
intro 11754
gen 11755
mp 11506 11637 11756
intro 11757
dne 11758
mp 11470 2416 11759
intro 11760
gen 11761
mp 11349 11445 11762
intro 11763
dne 11764
intro 11765
mp 11306 2416 2416
intro 11767
intro 11768
mp 11308 2416 11769
intro 11770
dne 11771
mp 11306 11766 11772
intro 11773
mp 11300 2416 2416
intro 11775
intro 11776
mp 11308 2416 11777
intro 11778
dne 11779
mp 11300 11774 11780
intro 11781
mp 11309 2416 2416
intro 11783
intro 11784
mp 11311 2416 11785
intro 11786
dne 11787
mp 11309 11782 11788
intro 11789
mp 362 2416 2416
intro 11791
intro 11792
mp 11311 2416 11793
intro 11794
dne 11795
mp 362 11790 11796
intro 11797
mp 11312 11798 2416
mp 11343 2416 11799
intro 11800
gen 11801
mp 11314 11330 11802
intro 11803
dne 11804
gen 11805
gen 11806
gen 11807
gen 11808
mp 1534 11297 11809
intro 11810
= 174 132
imp 11812 89
all 11813
imp 11814 89
imp 1517 11497
imp 11815 11816
all 11817
all 11818
imp 11819 89
all 11820
imp 11821 89
imp 1168 11822
all 11823
= 25 17
imp 11825 89
all 11826
imp 11827 89
spec 11823 5 2416
spec 97 5 2416
mp 11828 11829 11830
intro 11831
= 174 526
imp 11833 89
all 11834
imp 11835 89
imp 11836 11816
all 11837
all 11838
imp 11839 89
all 11840
imp 11841 89
imp 392 11842
imp 11823 11843
all 11844
= 2 17
imp 11846 89
all 11847
imp 11848 89
imp 1133 1471
all 11850
all 11851
imp 11852 89
all 11853
imp 11854 89
imp 11849 11855
ind 11823
= 0 958
imp 11858 89
all 11859
imp 11860 89
imp 11861 89
imp 956 11862
imp 11863 89
imp 10249 11864
imp 1133 11865
all 11866
all 11867
spec 11853 0 2416
= 174 17
imp 11870 89
all 11871
imp 11872 89
spec 186 5 2416
= 548 0
imp 11875 89
all 11876
imp 11877 89
imp 102 9719
imp 11878 11879
spec 9732 0 9733
spec 11880 5 11881
mp 1133 11882 2416
spec 102 5 2416
mp 11849 11883 11884
mp 11873 11874 11885
intro 11886
dne 11887
intro 11888
intro 11889
gen 11890
gen 11891
mp 11868 11869 11892
intro 11893
intro 11894
mp 11856 11857 11895
mp 1168 2416 2416
= 174 528
imp 11898 89
all 11899
imp 11900 89
imp 1549 1380
imp 11901 11902
all 11903
all 11904
imp 11905 89
all 11906
imp 11907 89
imp 10537 89
all 11909
imp 1517 89
all 11911
imp 11912 89
= 990 958
imp 11914 89
all 11915
imp 11916 89
imp 11917 89
imp 956 11918
imp 11919 89
imp 11920 89
all 11921
imp 11922 89
all 11923
spec 1205 297 2416
spec 11924 132 11925
spec 11913 5 11926
imp 10606 11575
imp 1589 11928
all 11929
all 11930
imp 11931 89
all 11932
imp 11933 89
* 526 297
s 11935
= 174 11936
imp 11937 89
all 11938
imp 11939 89
* 1 11936
+ 11941 17
= 5 11942
imp 11943 89
all 11944
imp 11945 89
imp 11946 89
imp 11940 11947
imp 11948 89
imp 11695 11575
imp 1502 11950
all 11951
all 11952
imp 11953 89
imp 11949 11954
imp 11955 89
imp 11956 89
all 11957
= 59 748
imp 11959 89
all 11960
imp 11961 89
imp 11358 11962
imp 362 11963
all 11964
* 528 748
s 11966
= 174 11967
imp 11968 89
all 11969
imp 11970 89
* 1 11967
+ 11972 17
= 5 11973
imp 11974 89
all 11975
imp 11976 89
imp 11977 89
imp 11971 11978
imp 11979 89
= 748 1542
imp 11981 89
all 11982
imp 11983 89
imp 11984 89
imp 1540 11985
imp 11986 89
= 117 1542
imp 11988 89
all 11989
imp 11990 89
imp 11991 89
imp 1540 11992
imp 11993 89
imp 11987 11994
imp 1684 11995
all 11996
all 11997
imp 11998 89
imp 11980 11999
imp 12000 89
imp 12001 89
all 12002
imp 12003 89
imp 11358 12004
imp 11965 12005
imp 718 12006
= 358 748
imp 12008 89
all 12009
imp 12010 89
= 59 1364
imp 12012 89
all 12013
imp 12014 89
imp 1168 12015
imp 362 12016
all 12017
= 5 11124
imp 12019 89
all 12020
imp 12021 89
imp 12022 89
imp 11123 12023
imp 12024 89
= 1364 10599
imp 12026 89
all 12027
imp 12028 89
imp 12029 89
imp 10597 12030
imp 12031 89
= 117 10599
imp 12033 89
all 12034
imp 12035 89
imp 12036 89
imp 10597 12037
imp 12038 89
imp 12032 12039
imp 722 12040
all 12041
all 12042
imp 12043 89
imp 12025 12044
imp 12045 89
imp 12046 89
all 12047
imp 12048 89
imp 11513 12049
imp 12018 12050
imp 12011 12051
all 12052
= 1027 1366
imp 12054 89
all 12055
imp 12056 89
imp 12057 89
imp 1363 12058
imp 12059 89
imp 12060 1380
imp 722 12061
all 12062
all 12063
imp 12064 89
imp 1357 12065
imp 12066 89
imp 12067 89
all 12068
imp 12069 89
imp 1168 12070
imp 1350 12071
imp 413 12072
all 12073
all 12074
spec 1396 5 2416
spec 12075 117 12076
spec 12053 17 12077
spec 12007 1 12078
mp 1226 12079 2416
= 8 1364
imp 12081 89
all 12082
imp 12083 89
imp 12084 11962
imp 362 12085
spec 12086 1 2416
mp 362 12087 2416
= 133 748
imp 12089 89
all 12090
imp 12091 89
imp 11354 113
imp 5407 12093
spec 130 1 2416
spec 129 117 12095
spec 12094 297 12096
mp 1230 12097 2416
mp 12092 12098 2416
mp 11513 12088 12099
intro 12100
intro 12101
gen 12102
mp 1237 12080 12103
= 2010 132
imp 12105 89
all 12106
imp 12107 89
imp 9715 113
imp 10746 12109
spec 129 748 12095
spec 12110 117 12111
* 526 1364
s 12113
= 7 12114
imp 12115 89
all 12116
imp 12117 89
* 1 12114
+ 12119 5
= 1027 12120
imp 12121 89
all 12122
imp 12123 89
imp 12124 89
imp 12118 12125
imp 12126 89
= 8 1027
imp 12128 89
all 12129
imp 12130 89
imp 12127 12131
= 8 990
imp 12133 89
all 12134
imp 12135 89
imp 1549 12136
all 12137
imp 11112 5653
all 12139
all 12140
spec 1401 748 2416
spec 12141 297 12142
spec 12138 17 12143
spec 12132 1 12144
mp 10537 12145 2416
mp 12084 12112 12146
mp 12108 12147 2416
mp 1230 12104 12148
imp 10629 11994
imp 9028 12150
all 12151
all 12152
imp 12153 89
all 12154
imp 12155 89
spec 12154 1 2416
= 5 297
imp 12158 89
= 548 1364
imp 12160 89
all 12161
imp 12162 89
= 748 11225
imp 12164 89
all 12165
imp 12166 89
imp 12167 89
imp 11224 12168
imp 12169 89
= 132 11225
imp 12171 89
all 12172
imp 12173 89
imp 12174 89
imp 11224 12175
imp 12176 89
imp 12170 12177
imp 12163 12178
= 297 10599
imp 12180 89
all 12181
imp 12182 89
imp 12183 89
imp 10597 12184
imp 12185 89
imp 12032 12186
imp 1059 12187
all 12188
spec 12189 5 2416
spec 12179 1 12190
mp 1502 12191 2416
* 370 1019
s 12193
= 7 12194
imp 12195 89
all 12196
imp 12197 89
* 1 12194
+ 12199 5
= 946 12200
imp 12201 89
all 12202
imp 12203 89
imp 12204 89
imp 12198 12205
imp 12206 89
imp 12207 12170
imp 12163 12208
imp 10653 12032
imp 1059 12210
all 12211
spec 12212 5 2416
spec 12209 1 12213
mp 1502 12214 2416
mp 10606 12215 2416
mp 11695 12192 12216
intro 12217
= 25 748
imp 12219 89
all 12220
imp 12221 89
spec 10748 297 10749
spec 10755 297 10756
mp 1589 12224 2416
mp 12222 12223 12225
mp 12159 12226 2416
mp 1502 12218 12227
mp 11575 2416 12228
intro 12229
* 6 1027
s 12231
= 174 12232
imp 12233 89
all 12234
imp 12235 89
* 1 12232
+ 12237 17
= 132 12238
imp 12239 89
all 12240
imp 12241 89
imp 12242 89
imp 12236 12243
imp 12244 89
subst 432 5 297 2416 9458
* 1063 990
s 12247
= 7 12248
imp 12249 89
all 12250
imp 12251 89
* 1 12248
+ 12253 5
= 1019 12254
imp 12255 89
all 12256
imp 12257 89
imp 12258 89
imp 12252 12259
imp 12260 89
* 1758 1027
s 12262
= 7 12263
imp 12264 89
all 12265
imp 12266 89
* 1 12263
+ 12268 5
= 132 12269
imp 12270 89
all 12271
imp 12272 89
imp 12273 89
imp 12267 12274
imp 12275 89
= 527 12248
imp 12277 89
all 12278
imp 12279 89
+ 12253 132
= 1019 12281
imp 12282 89
all 12283
imp 12284 89
imp 12285 89
imp 12280 12286
imp 12287 89
* 1758 1019
s 12289
= 989 12290
imp 12291 89
all 12292
imp 12293 89
* 1 12290
+ 12295 297
= 946 12296
imp 12297 89
all 12298
imp 12299 89
imp 12300 89
imp 12294 12301
imp 12302 89
= 7 12290
imp 12304 89
all 12305
imp 12306 89
+ 12295 5
= 946 12308
imp 12309 89
all 12310
imp 12311 89
imp 12312 89
imp 12307 12313
imp 12314 89
imp 12315 2484
imp 12303 12316
* 1028 946
s 12318
= 174 12319
imp 12320 89
all 12321
imp 12322 89
* 1 12319
+ 12324 17
= 1817 12325
imp 12326 89
all 12327
imp 12328 89
imp 12329 89
imp 12323 12330
imp 12331 89
= 7 12319
imp 12333 89
all 12334
imp 12335 89
+ 12324 5
= 1817 12337
imp 12338 89
all 12339
imp 12340 89
imp 12341 89
imp 12336 12342
imp 12343 89
imp 12344 109
imp 12332 12345
all 12346
* 370 1817
s 12348
= 174 12349
imp 12350 89
all 12351
imp 12352 89
* 1 12349
+ 12354 17
= 1780 12355
imp 12356 89
all 12357
imp 12358 89
imp 12359 89
imp 12353 12360
imp 12361 89
= 7 12349
imp 12363 89
all 12364
imp 12365 89
+ 12354 5
= 1780 12367
imp 12368 89
all 12369
imp 12370 89
imp 12371 89
imp 12366 12372
imp 12373 89
imp 12374 109
imp 12362 12375
all 12376
all 12377
= 1809 1316
imp 12379 89
all 12380
imp 12381 89
imp 12382 89
imp 1314 12383
imp 12384 89
= 1809 1437
imp 12386 89
all 12387
imp 12388 89
imp 12389 89
imp 1436 12390
imp 12391 89
imp 12392 109
imp 12385 12393
all 12394
all 12395
all 12396
spec 1450 990 2416
spec 12397 1027 12398
spec 12378 297 12399
spec 12347 117 12400
spec 12317 1 12401
mp 12288 12402 2416
mp 12261 12403 2416
subst 12276 117 1 12404 2416
intro 12405
* 6 1019
s 12407
= 174 12408
imp 12409 89
all 12410
imp 12411 89
* 1 12408
+ 12413 17
= 946 12414
imp 12415 89
all 12416
imp 12417 89
imp 12418 89
imp 12412 12419
imp 12420 89
subst 5217 297 5 12246 5304
subst 12421 5 297 12422 2416
mp 12261 12406 12423
subst 12245 297 5 12246 12424
mp 11575 2416 12425
intro 12426
mp 12159 12230 12427
intro 12428
dne 12429
intro 12430
intro 12431
gen 12432
gen 12433
mp 11931 12157 12434
intro 12435
intro 12436
mp 11953 2416 2416
intro 12438
intro 12439
mp 11955 2416 12440
intro 12441
dne 12442
mp 11953 12437 12443
intro 12444
mp 11949 2416 2416
intro 12446
intro 12447
mp 11955 2416 12448
intro 12449
dne 12450
mp 11949 12445 12451
intro 12452
mp 11956 12453 2416
mp 12156 2416 12454
intro 12455
gen 12456
mp 11958 12149 12457
intro 12458
dne 12459
mp 11934 2416 12460
intro 12461
gen 12462
mp 11910 11927 12463
intro 12464
dne 12465
mp 11908 2416 12466
intro 12467
gen 12468
mp 11821 11897 12469
intro 12470
dne 12471
intro 12472
= 25 173
imp 12474 89
all 12475
imp 12476 89
imp 191 113
imp 12477 12478
spec 129 198 12095
spec 12479 17 12480
spec 107 1 2416
mp 107 12481 12482
mp 392 12483 2416
mp 1168 12473 12484
intro 12485
intro 12486
gen 12487
mp 11845 11896 12488
mp 11824 11832 12489
intro 12490
intro 12491
intro 12492
gen 12493
gen 12494
gen 12495
gen 12496
mp 1484 11811 12497
intro 12498
+ 1324 5
= 12500 297
imp 12501 89
all 12502
imp 12503 89
imp 12504 89
imp 1436 12505
imp 12506 89
+ 1324 17
= 12508 297
imp 12509 89
all 12510
imp 12511 89
imp 12512 89
imp 1314 12513
imp 12514 89
= 548 11936
imp 12516 89
all 12517
imp 12518 89
* 11936 1
+ 12520 117
= 12521 748
imp 12522 89
all 12523
imp 12524 89
imp 12525 89
imp 12519 12526
imp 12527 89
= 7 11936
imp 12529 89
all 12530
imp 12531 89
+ 12520 5
= 12533 748
imp 12534 89
all 12535
imp 12536 89
imp 12537 89
imp 12532 12538
imp 12539 89
imp 12540 569
imp 12528 12541
* 11967 1
+ 12543 17
= 12544 1364
imp 12545 89
all 12546
imp 12547 89
imp 12548 89
imp 11971 12549
imp 12550 89
= 7 11967
imp 12552 89
all 12553
imp 12554 89
+ 12543 5
= 12556 1364
imp 12557 89
all 12558
imp 12559 89
imp 12560 89
imp 12555 12561
imp 12562 89
imp 12563 109
imp 12551 12564
all 12565
= 1407 1027
imp 12567 89
all 12568
imp 12569 89
imp 12570 89
imp 1406 12571
imp 12572 89
= 376 1027
imp 12574 89
all 12575
imp 12576 89
imp 12577 89
imp 374 12578
imp 12579 89
imp 12580 109
imp 12573 12581
all 12582
all 12583
spec 1426 132 2416
spec 12584 951 12585
spec 12566 5 12586
spec 12542 1 12587
+ 11941 5
= 748 12589
imp 12590 89
all 12591
imp 12592 89
imp 12593 89
imp 12532 12594
imp 12595 89
imp 12596 12540
* 1359 1
+ 12598 5
= 12599 1364
imp 12600 89
all 12601
imp 12602 89
imp 12603 89
imp 1363 12604
imp 12605 89
imp 1373 12606
all 12607
= 1027 958
imp 12609 89
all 12610
imp 12611 89
imp 12612 89
imp 956 12613
imp 12614 89
= 1188 1027
imp 12616 89
all 12617
imp 12618 89
imp 12619 89
imp 956 12620
imp 12621 89
imp 12615 12622
all 12623
all 12624
spec 1431 132 2416
spec 12625 117 12626
spec 12608 17 12627
spec 12597 5 12628
mp 1323 12629 2416
mp 12515 12588 12630
spec 12597 1 12628
mp 1444 12632 2416
mp 12507 12631 12633
intro 12634
intro 12635
gen 12636
gen 12637
gen 12638
gen 12639
gen 12640
mp 1451 12499 12641
intro 12642
mp 956 2416 2416
intro 12644
intro 12645
mp 964 2416 12646
intro 12647
dne 12648
mp 956 2416 12649
mp 962 2416 2416
intro 12651
intro 12652
mp 964 2416 12653
intro 12654
dne 12655
spec 12510 1 2416
* 1282 5
+ 12658 17
= 12659 1
subst 2502 132 958 2416 2505
= 12659 42
= 1324 1315
spec 66 952 2416
spec 12663 1 12664
refl 1188
law 12666
subst 12662 1187 957 12665 12667
subst 12660 958 132 12661 12668
mp 1189 12657 12669
intro 12670
mp 12512 2416 12671
intro 12672
gen 12673
mp 961 12656 12674
intro 12675
dne 12676
mp 1192 12650 12677
intro 12678
intro 12679
gen 12680
gen 12681
gen 12682
gen 12683
mp 1432 12643 12684
intro 12685
imp 538 89
all 12687
+ 533 17
= 534 12689
= 8895 11629
= 132 117
imp 12691 12692
spec 8903 17 8904
spec 12693 533 12694
+ 9318 132
= 12696 1
+ 9305 117
+ 9318 117
= 12698 12699
imp 1168 569
imp 126 12701
spec 219 5 2416
spec 12702 1 12703
= 548 528
imp 12705 89
all 12706
imp 12707 89
= 527 1063
imp 12709 89
all 12710
imp 12711 89
+ 1688 117
= 12713 748
+ 9305 132
= 12715 748
imp 12716 209
imp 12714 12717
imp 12712 12718
= 989 1758
imp 12720 89
all 12721
imp 12722 89
+ 1064 132
= 12724 1364
* 1063 1
+ 12726 297
= 12727 1364
imp 12728 209
imp 12725 12729
imp 12723 12730
all 12731
= 5884 1028
imp 12733 89
all 12734
imp 12735 89
+ 9178 297
= 12737 1027
* 1758 1
+ 12739 17
= 12740 1027
imp 12741 209
imp 12738 12742
imp 12736 12743
all 12744
all 12745
= 527 991
imp 12747 89
all 12748
imp 12749 89
+ 1029 117
= 12751 990
* 1028 1
+ 12753 17
= 12754 990
imp 12755 209
imp 12752 12756
imp 12750 12757
all 12758
all 12759
all 12760
= 534 1019
= 537 1019
imp 12763 209
imp 12762 12764
imp 532 12765
all 12766
all 12767
all 12768
all 12769
spec 546 297 2416
spec 12770 132 12771
spec 12761 17 12772
spec 12746 117 12773
spec 12732 1 12774
spec 12719 5 12775
mp 12708 12776 2416
mp 538 12777 2416
mp 535 12778 2416
mp 113 12704 12779
= 989 1063
imp 12781 89
all 12782
imp 12783 89
= 12696 748
= 12698 748
imp 12786 1168
imp 12785 12787
imp 12784 12788
= 5884 1758
imp 12790 89
all 12791
imp 12792 89
+ 1064 297
= 12794 1364
+ 12726 132
= 12796 1364
imp 12797 209
imp 12795 12798
imp 12793 12799
all 12800
= 1759 1028
imp 12802 89
all 12803
imp 12804 89
+ 9178 748
= 12806 1027
imp 12807 12742
imp 12805 12808
all 12809
all 12810
spec 12761 117 12772
spec 12811 17 12812
spec 12801 5 12813
spec 12789 1 12814
mp 532 12815 2416
mp 535 12816 2416
mp 538 12817 2416
mp 209 12780 12818
subst 432 5 1 12819 9458
subst 463 1 5 12820 2593
refl 12689
law 12822
subst 12700 5 1 12821 12823
= 1 12713
refl 537
law 12826
subst 12825 537 297 2416 12827
subst 2498 537 12689 12824 12828
subst 12697 297 12689 12829 2416
mp 12690 12695 12830
mp 9317 2416 12831
intro 12832
gen 12833
mp 12688 2416 12834
intro 12835
dne 12836
mp 37 2416 12837
intro 12838
gen 12839
mp 1410 2416 12840
intro 12841
dne 12842
intro 12843
mp 1418 2416 2416
intro 12845
intro 12846
mp 1420 2416 12847
intro 12848
dne 12849
mp 1418 12844 12850
intro 12851
mp 374 2416 2416
intro 12853
intro 12854
mp 1420 2416 12855
intro 12856
dne 12857
mp 374 12852 12858
intro 12859
mp 1421 12860 2416
intro 12861
mp 1411 2416 2416
intro 12863
intro 12864
mp 1413 2416 12865
intro 12866
dne 12867
mp 1411 12862 12868
intro 12869
mp 1406 2416 2416
intro 12871
intro 12872
mp 1413 2416 12873
intro 12874
dne 12875
mp 1406 12870 12876
intro 12877
mp 1414 12878 2416
intro 12879
intro 12880
gen 12881
gen 12882
gen 12883
gen 12884
mp 1427 12686 12885
intro 12886
+ 5 957
= 12888 132
spec 5405 957 2416
* 5 1282
+ 17 12891
= 12892 1
= 25 42
spec 15 5 2416
spec 12894 957 12895
subst 12893 958 132 12661 12896
mp 12889 12890 12897
intro 12898
mp 5407 2416 12899
intro 12900
gen 12901
mp 961 12656 12902
intro 12903
dne 12904
intro 12905
gen 12906
gen 12907
gen 12908
gen 12909
mp 1402 12887 12910
intro 12911
* 6 297
s 12913
* 12914 1
* 11936 17
s 12916
= 12915 12917
imp 12918 89
all 12919
imp 12920 89
imp 494 12921
all 12922
imp 12923 89
all 12924
imp 209 1234
imp 362 12926
all 12927
* 6 748
s 12929
* 12930 1
* 10524 17
s 12932
= 12931 12933
imp 12934 89
all 12935
imp 12936 89
imp 392 12937
all 12938
imp 12939 89
all 12940
imp 12941 89
imp 12928 12942
imp 1226 12943
spec 1296 17 2416
spec 12944 5 12945
mp 413 12946 2416
mp 1350 12947 2416
+ 11941 117
= 5 12949
imp 12950 89
all 12951
imp 12952 89
imp 12953 89
imp 12519 12954
imp 12955 89
imp 1517 11575
imp 1502 12957
all 12958
all 12959
imp 12960 89
imp 12956 12961
imp 12962 89
imp 12963 89
all 12964
imp 12965 89
s 12658
* 1281 297
+ 12968 17
* 12967 12969
+ 297 12970
= 12971 1316
imp 12972 89
all 12973
imp 12974 89
imp 12975 89
imp 1314 12976
imp 12977 89
* 11967 117
s 12979
* 11966 1364
+ 12981 132
* 12980 12982
+ 1364 12983
= 12984 1366
imp 12985 89
all 12986
imp 12987 89
imp 12988 89
imp 1363 12989
imp 12990 89
imp 1373 12991
imp 722 12992
all 12993
all 12994
imp 12995 89
imp 12978 12996
imp 12997 89
s 1187
* 951 132
+ 13000 5
* 12999 13001
+ 132 13002
spec 12964 13003 2416
= 25 1281
imp 13005 89
all 13006
imp 13007 89
imp 126 10754
spec 180 5 2416
spec 13009 951 13010
= 133 1281
imp 13012 89
all 13013
imp 13014 89
= 25 132
imp 13016 89
all 13017
imp 13018 89
= 118 297
imp 13020 89
all 13021
imp 13022 89
imp 11354 126
imp 13023 13024
= 133 17
imp 13026 89
all 13027
imp 13028 89
imp 113 1455
imp 13029 13030
all 13031
spec 130 5 2416
spec 13032 117 13033
spec 13025 951 13034
mp 13019 13035 2416
+ 10423 1
= 13037 1281
imp 13038 89
all 13039
imp 13040 89
= 133 10423
imp 13042 89
all 13043
imp 13044 89
* 51 297
= 11350 13046
imp 13047 89
all 13048
imp 13049 89
+ 13046 1
= 13051 5
imp 13052 89
all 13053
imp 13054 89
imp 13055 11354
imp 13050 13056
= 1765 17
imp 13058 89
all 13059
imp 13060 89
imp 113 11365
imp 13061 13062
all 13063
spec 130 117 2416
spec 13064 10019 13065
spec 13057 951 13066
= 117 10019
imp 2484 11354
spec 115 117 2416
spec 13069 10019 13070
= 1 10423
spec 56 117 2416
refl 10019
law 13074
subst 13072 10019 117 13073 13075
mp 13068 13071 13076
mp 13045 13067 13077
= 133 132
imp 13079 89
all 13080
imp 13081 89
= 13051 533
imp 13083 89
all 13084
imp 13085 89
imp 11354 13086
imp 9467 13087
= 358 528
imp 13089 89
all 13090
imp 13091 89
+ 9607 1
= 13093 1688
imp 13094 89
all 13095
imp 13096 89
imp 113 13097
imp 13092 13098
all 13099
= 13093 153
imp 13101 89
all 13102
imp 13103 89
imp 113 13104
imp 413 13105
all 13106
all 13107
spec 162 51 2416
spec 13108 173 13109
spec 13100 117 13110
spec 13088 117 13111
mp 9463 13112 9476
spec 97 117 2416
mp 13082 13113 13114
mp 13041 13078 13115
mp 13015 13036 13116
mp 13008 13011 13117
mp 1314 2416 13118
* 1 13001
+ 13120 132
* 13121 952
+ 13122 5
= 13003 13123
spec 12973 13121 2416
s 1324
* 13126 12969
+ 297 13127
* 1 12969
+ 13129 297
* 13130 1282
+ 13131 17
= 13128 13132
s 12520
* 11935 748
+ 13135 5
* 13134 13136
+ 748 13137
* 1 13136
+ 13139 748
* 13140 11936
+ 13141 5
= 13138 13142
all 13143
s 12543
* 11966 17
+ 13146 5
* 13145 13147
+ 17 13148
* 1 13147
+ 13150 17
* 13151 11967
+ 13152 5
= 13149 13153
all 13154
all 13155
spec 1309 951 2416
spec 13156 132 13157
spec 13144 5 13158
spec 13133 1 13159
mp 13124 13125 13160
intro 13161
mp 12975 13119 13162
intro 13163
mp 12978 2416 13164
= 12598 12983
imp 13166 89
all 13167
imp 13168 89
* 11087 1
= 13170 5
imp 13171 89
all 13172
imp 13173 89
= 5596 11124
imp 13175 89
all 13176
imp 13177 89
imp 13178 89
imp 11123 13179
imp 13180 89
imp 13174 13181
imp 11131 13182
+ 13135 117
* 12917 13184
= 174 11133
imp 13186 89
all 13187
imp 13188 89
+ 11138 17
= 990 13190
imp 13191 89
all 13192
imp 13193 89
imp 13194 89
imp 13189 13195
imp 13196 89
* 11133 1
= 13198 5
imp 13199 89
all 13200
imp 13201 89
= 5609 13190
imp 13203 89
all 13204
imp 13205 89
imp 13206 89
imp 13189 13207
imp 13208 89
imp 13202 13209
imp 13197 13210
all 13211
= 174 11703
imp 13213 89
all 13214
imp 13215 89
+ 11708 17
= 1019 13217
imp 13218 89
all 13219
imp 13220 89
imp 13221 89
imp 13216 13222
imp 13223 89
* 11703 1
= 13225 5
imp 13226 89
all 13227
imp 13228 89
+ 1019 5
= 13230 13217
imp 13231 89
all 13232
imp 13233 89
imp 13234 89
imp 13216 13235
imp 13236 89
imp 13229 13237
imp 13224 13238
all 13239
all 13240
= 946 1316
imp 13242 89
all 13243
imp 13244 89
imp 13245 89
imp 1314 13246
imp 13247 89
= 2538 1316
imp 13249 89
all 13250
imp 13251 89
imp 13252 89
imp 1314 13253
imp 13254 89
imp 1328 13255
imp 13248 13256
all 13257
all 13258
all 13259
spec 1342 748 2416
spec 13260 297 13261
spec 13241 5 13262
spec 13212 1 13263
spec 13183 13185 13264
mp 1373 13265 2416
= 12598 12980
imp 13267 89
all 13268
imp 13269 89
* 1063 1364
s 13271
* 13272 132
s 13273
= 13170 13274
imp 13275 89
all 13276
imp 13277 89
* 13274 5
= 13170 13279
imp 13280 89
all 13281
imp 13282 89
imp 13278 13283
= 13198 17
imp 13285 89
all 13286
imp 13287 89
= 13198 69
imp 13289 89
all 13290
imp 13291 89
imp 13288 13292
all 13293
spec 1163 12914 2416
spec 13294 12917 13295
spec 13284 13184 13296
= 7 748
imp 13298 89
all 13299
imp 13300 89
* 6 1364
s 13302
* 13303 1
= 13304 13274
imp 13305 89
all 13306
imp 13307 89
imp 13301 13308
spec 13309 5 2416
mp 722 13310 2416
mp 13270 13297 13311
mp 13169 13266 13312
intro 13313
intro 13314
gen 13315
gen 13316
mp 12995 13165 13317
intro 13318
mp 12998 13004 13319
intro 13320
mp 12966 2416 13321
intro 13322
gen 13323
mp 12925 12948 13324
intro 13325
dne 13326
intro 13327
intro 13328
intro 13329
gen 13330
gen 13331
gen 13332
gen 13333
mp 1397 12912 13334
intro 13335
mp 1314 2416 2416
intro 13337
intro 13338
mp 1322 2416 13339
intro 13340
dne 13341
mp 1314 2416 13342
mp 1320 2416 2416
intro 13344
intro 13345
mp 1322 2416 13346
intro 13347
dne 13348
= 2130 12949
imp 13350 89
all 13351
imp 13352 89
= 12520 17
imp 13354 89
all 13355
+ 11972 132
= 5550 13357
imp 13358 89
all 13359
imp 13360 89
* 8 11936
+ 13362 117
= 2130 13363
spec 13359 8 2416
* 18 11967
+ 13366 132
= 11629 13367
* 5 11936
+ 13369 117
subst 8704 748 13370 2416 8765
* 17 11967
+ 13372 132
+ 13373 1
= 13374 13367
* 11967 5
= 1 13376
refl 12520
law 13378
subst 13377 12520 17 2416 13379
subst 408 17 12520 13380 9327
+ 13373 13376
= 13382 1
* 1 3724
* 5 3724
* 5 297
+ 13386 117
+ 13385 13387
+ 5 13388
+ 5215 13389
+ 13384 13390
+ 1 13391
= 1 13367
= 13367 1
+ 13385 13386
+ 5 13395
+ 5215 13396
+ 13384 13397
+ 1 13398
+ 13399 117
* 5 3985
* 5 748
* 17 3985
* 17 748
+ 13403 13404
+ 17 13405
+ 13402 13406
+ 13401 13407
+ 5 13408
+ 13409 132
= 13410 1
+ 13398 117
+ 1 13412
+ 13408 132
+ 5 13414
= 13415 8
= 13414 1
+ 13397 117
+ 13384 13418
+ 13407 132
+ 13401 13420
+ 13401 1
= 13421 13422
= 13420 1
+ 13396 117
+ 5215 13425
+ 13406 132
+ 13402 13427
+ 13402 1
= 13428 13429
= 13427 1
+ 13395 117
+ 5 13432
+ 13405 132
+ 17 13434
= 13435 25
+ 13405 1
+ 13404 1
+ 13403 13438
= 13437 13439
* 748 1364
* 117 13441
+ 13442 5
+ 13443 1
+ 13442 8
= 13444 13445
all 13446
spec 23 13385 2416
spec 13447 13386 13448
spec 13440 117 13449
refl 13433
law 13451
subst 13436 13432 13388 13450 13452
+ 13406 1
+ 17 13437
= 13454 13455
+ 117 8
= 164 13457
all 13458
spec 23 5 2416
spec 13459 13395 13460
spec 13456 117 13461
subst 13431 13433 13389 13453 13462
refl 13426
law 13464
subst 13430 13425 13389 13463 13465
+ 13407 1
+ 13402 13454
= 13467 13468
* 17 1364
+ 13470 5
+ 13471 1
+ 13470 8
= 13472 13473
all 13474
spec 23 5215 2416
spec 13475 13396 13476
spec 13469 117 13477
subst 13424 13426 13390 13466 13478
refl 13419
law 13480
subst 13423 13418 13390 13479 13481
+ 13408 1
+ 13401 13467
= 13483 13484
* 17 13441
+ 13486 5
+ 13487 1
+ 13486 8
= 13488 13489
all 13490
spec 23 13384 2416
spec 13491 13397 13492
spec 13485 117 13493
subst 13417 13419 13391 13482 13494
refl 13413
law 13496
subst 13416 13412 13391 13495 13497
+ 13409 1
+ 5 13483
= 13499 13500
spec 23 1 2416
spec 22 13398 13502
spec 13501 117 13503
subst 13411 13413 13392 13498 13504
= 13367 8895
= 13366 1
+ 3724 297
+ 51 13508
* 13 13509
+ 5 17
+ 3985 748
+ 51 13512
* 13511 13513
= 13514 1
+ 13384 5215
+ 1 13516
+ 13517 13396
+ 13401 13402
+ 5 13519
+ 13520 13406
= 13521 1
+ 13516 13396
+ 1 13523
+ 13519 13406
+ 5 13525
= 13526 8
+ 13519 1
+ 13401 13429
= 13528 13529
spec 13491 5215 13492
spec 13530 13396 13531
refl 13524
law 13533
subst 13527 13523 13398 13532 13534
+ 13520 1
+ 5 13528
= 13536 13537
spec 22 13516 13502
spec 13538 13396 13539
subst 13522 13524 13399 13535 13540
* 1 13509
* 5 13509
+ 13542 13543
* 5 13513
* 17 13513
+ 13545 13546
= 13547 1
+ 13517 13543
+ 13520 13546
= 13550 13536
= 13546 1
* 5 51
* 5 13508
+ 13553 13554
* 17 51
* 17 13512
+ 13556 13557
= 13558 1
+ 5 13554
+ 17 13557
= 13561 25
+ 3985 1
* 17 13563
+ 13403 70
= 13564 13565
* 117 8
+ 153 258
= 13567 13568
all 13569
spec 74 5 2416
spec 13570 3724 13571
spec 13566 297 13572
refl 13560
law 13574
subst 13562 13554 13395 13573 13575
+ 1 13557
= 13558 13577
spec 53 5 2416
refl 13555
law 13580
subst 13578 13553 5 13579 13581
subst 13559 13560 13396 13576 13582
* 17 358
+ 13556 70
= 13584 13585
spec 13570 51 13571
spec 13586 13508 13587
subst 13552 13555 13396 13583 13588
refl 13549
law 13590
subst 13551 13543 13396 13589 13591
+ 1 13546
= 13547 13593
= 13545 1
* 1 13508
+ 52 13596
* 5 13512
+ 13553 13598
= 13599 1
+ 1 13596
+ 5 13598
= 13602 8
* 5 13563
+ 13401 59
= 13604 13605
spec 74 1 2416
spec 73 3724 13607
spec 13606 297 13608
refl 13601
law 13610
subst 13603 13596 13516 13609 13611
+ 1 13598
= 13599 13613
spec 53 1 2416
refl 13597
law 13616
subst 13614 52 1 13615 13617
subst 13600 13601 13517 13612 13618
* 5 358
+ 13553 59
= 13620 13621
spec 73 51 13607
spec 13622 13508 13623
subst 13595 13597 13517 13619 13624
refl 13544
law 13626
subst 13594 13542 13517 13625 13627
subst 13548 13549 13518 13592 13628
* 13511 1
+ 59 70
= 13630 13631
spec 80 1 2416
spec 79 5 13633
spec 13632 13509 13634
subst 13515 13544 13518 13629 13635
subst 13515 13518 13399 13541 13636
* 13 11936
* 13511 11967
= 13639 13630
= 11967 1
+ 13508 51
+ 13512 51
= 13643 1
+ 51 297
+ 3724 13645
+ 3985 358
+ 51 13563
= 13647 13648
+ 13441 8
+ 13441 1
+ 5 13651
= 13650 13652
all 13653
spec 34 3724 2416
spec 13654 51 13655
spec 13649 297 13656
+ 297 51
+ 3724 13658
+ 748 51
+ 3985 13660
= 13661 13563
+ 1 748
= 1765 13663
spec 15 297 2416
spec 13664 51 13665
refl 13659
law 13667
subst 13662 13658 13645 13666 13668
+ 13512 1
+ 3985 1765
= 13670 13671
+ 13441 5
+ 13673 1
= 13674 13650
all 13675
spec 23 3724 2416
spec 13676 297 13677
spec 13672 51 13678
subst 13644 13659 13646 13669 13679
subst 13644 13646 13509 13657 13680
s 13508
= 1 13643
+ 13508 0
s 13684
+ 13512 0
s 13686
= 13687 198
add0 13508
law 13689
refl 13685
law 13691
subst 13688 13684 13508 13690 13692
addS 13508 0
law 13694
subst 13644 13685 13682 13693 13695
refl 13642
law 13697
subst 13683 13642 13682 13696 13698
= 11967 198
= 11966 1
+ 51 132
* 13702 297
* 13645 748
= 13704 1
+ 297 3724
spec 13664 3724 13665
+ 13046 3724
* 51 748
+ 13709 3985
+ 1 3985
= 13710 13711
spec 56 297 2416
refl 13708
law 13714
subst 13712 13046 297 13713 13715
* 13645 1
+ 55 300
= 13717 13718
+ 51 5
* 13720 1
+ 55 59
= 13721 13722
all 13723
spec 80 51 2416
spec 13724 132 13725
spec 13719 297 13726
subst 13705 13708 13706 13716 13727
subst 13705 13706 13508 13707 13728
* 1 748
= 11966 13730
= 528 1
+ 132 51
= 11350 8899
spec 15 132 2416
spec 13734 51 13735
= 1 13658
= 13658 1
+ 132 0
s 13739
+ 297 0
s 13741
= 13742 198
add0 132
law 13744
refl 13740
law 13746
subst 13743 13739 132 13745 13747
addS 132 0
law 13749
subst 13738 13740 526 13748 13750
refl 13733
law 13752
subst 13737 13733 526 13751 13753
subst 13732 13733 13702 13736 13754
refl 11935
law 13756
subst 13731 526 13702 13755 13757
subst 13701 13703 13508 13729 13758
refl 11936
law 13760
subst 13700 11935 13508 13759 13761
subst 13641 13682 13642 13699 13762
subst 13641 13642 13509 13681 13763
refl 13638
law 13765
subst 13640 11936 13509 13764 13766
= 13366 11972
spec 12894 1 12895
refl 13362
law 13770
subst 13768 8 13 13769 13771
subst 13507 13638 13510 13767 13772
subst 13507 13510 13399 13637 13773
refl 13363
law 13775
subst 13506 13362 13399 13774 13776
subst 13394 13400 13392 13505 13777
subst 13393 13363 13392 13778 13776
+ 13389 13517
+ 13404 132
+ 13403 13781
+ 17 13782
+ 13783 13520
= 13784 1
+ 5215 13388
+ 13384 13786
+ 1 13787
+ 5 13788
+ 13402 13782
+ 13401 13790
+ 5 13791
+ 17 13792
= 13793 1
+ 5 13787
+ 1 13795
+ 17 13791
+ 5 13797
= 13798 8
= 13797 1
+ 5 13786
+ 13384 13801
+ 17 13790
+ 13401 13803
= 13804 13422
+ 17 13429
+ 13402 25
= 13806 13807
+ 5 118
= 13457 13809
all 13810
spec 34 5 2416
spec 13811 5215 13812
spec 13808 13388 13813
refl 13802
law 13815
subst 13805 13801 13390 13814 13816
+ 17 13422
+ 13401 25
= 13818 13819
spec 13811 13384 13812
spec 13820 13786 13821
subst 13800 13802 13391 13817 13822
refl 13796
law 13824
subst 13799 13795 13391 13823 13825
spec 13811 1 13812
spec 32 13787 13827
subst 13794 13796 13392 13826 13828
+ 13388 13517
+ 5 13830
+ 13782 13520
+ 17 13832
= 13833 25
= 13832 1
+ 5215 13387
+ 13384 13836
+ 1 13837
+ 13385 13838
+ 13402 13781
+ 13401 13840
+ 5 13841
+ 13403 13842
= 13843 1
+ 13385 13837
+ 1 13845
+ 13403 13841
+ 5 13847
= 13848 8
= 13847 1
+ 13385 13836
+ 13384 13851
+ 13403 13840
+ 13401 13853
= 13854 13422
+ 13403 13429
+ 13403 1
+ 13402 13857
= 13856 13858
+ 13442 1
+ 5 13860
= 13445 13861
all 13862
spec 34 13385 2416
spec 13863 5215 13864
spec 13859 13387 13865
refl 13852
law 13867
subst 13855 13851 13786 13866 13868
+ 13403 13422
+ 13401 13857
= 13870 13871
spec 13863 13384 13864
spec 13872 13836 13873
subst 13850 13852 13787 13869 13874
refl 13846
law 13876
subst 13849 13845 13787 13875 13877
+ 13403 8
+ 5 13857
= 13879 13880
spec 13863 1 13864
spec 13881 13837 13882
subst 13844 13846 13788 13878 13883
+ 13387 13517
+ 13385 13885
+ 13781 13520
+ 13403 13887
= 13888 13857
= 13887 1
+ 5215 117
+ 13384 13891
+ 1 13892
+ 13386 13893
+ 13402 132
+ 13401 13895
+ 5 13896
+ 13404 13897
= 13898 1
+ 13386 13892
+ 1 13900
+ 13404 13896
+ 5 13902
= 13903 8
= 13902 1
+ 13386 13891
+ 13384 13906
+ 13404 13895
+ 13401 13908
= 13909 13422
+ 13404 13429
+ 13402 13438
= 13911 13912
* 117 1364
+ 13914 8
+ 13914 1
+ 5 13916
= 13915 13917
all 13918
spec 34 13386 2416
spec 13919 5215 13920
spec 13913 117 13921
refl 13907
law 13923
subst 13910 13906 13836 13922 13924
+ 13404 13422
+ 13401 13438
= 13926 13927
spec 13919 13384 13920
spec 13928 13891 13929
subst 13905 13907 13837 13925 13930
refl 13901
law 13932
subst 13904 13900 13837 13931 13933
+ 13404 8
+ 5 13438
= 13935 13936
spec 13919 1 13920
spec 13937 13892 13938
subst 13899 13901 13838 13934 13939
+ 117 13517
+ 13386 13941
+ 132 13520
+ 13404 13943
= 13944 13438
= 13943 1
+ 117 13516
+ 1 13947
+ 132 13519
+ 5 13949
= 13950 8
= 13949 1
+ 117 5215
+ 13384 13953
+ 132 13402
+ 13401 13955
= 13956 13422
= 133 8895
spec 15 117 2416
spec 13958 5215 13959
refl 13954
law 13961
subst 13957 13953 13891 13960 13962
+ 132 13422
+ 13401 133
= 13964 13965
+ 297 8
+ 5 11350
= 13967 13968
all 13969
spec 34 117 2416
spec 13970 13384 13971
spec 13966 5215 13972
subst 13952 13954 13892 13963 13973
refl 13948
law 13975
subst 13951 13947 13892 13974 13976
+ 132 8
+ 5 133
= 13978 13979
spec 13970 1 13971
spec 13980 13516 13981
subst 13946 13948 13893 13977 13982
refl 13942
law 13984
subst 13945 13941 13893 13983 13985
+ 13781 1
+ 13404 133
= 13987 13988
+ 13914 5
+ 13990 1
= 13991 13915
all 13992
spec 23 13386 2416
spec 13993 117 13994
spec 13989 13517 13995
subst 13890 13942 13894 13986 13996
subst 13890 13894 13838 13940 13997
refl 13886
law 13999
subst 13889 13885 13838 13998 14000
+ 13782 1
+ 13403 13987
= 14002 14003
spec 13447 13387 13448
spec 14004 13517 14005
subst 13835 13886 13839 14001 14006
subst 13835 13839 13788 13884 14007
refl 13831
law 14009
subst 13834 13830 13788 14008 14010
+ 13783 1
+ 17 14002
= 14012 14013
spec 13459 13388 13460
spec 14014 13517 14015
subst 13785 13831 13789 14011 14016
subst 13785 13789 13392 13829 14017
+ 13389 12520
+ 13783 13376
= 14020 14012
= 13376 1
* 13509 1
* 13513 5
= 14024 1
* 13508 1
+ 55 14026
* 13512 5
+ 931 14028
= 14029 1
+ 1 14026
+ 5 14028
= 14032 8
= 14028 1
* 3724 1
+ 14035 300
* 3985 5
+ 14037 749
= 14038 1
+ 13384 300
+ 13401 749
= 14041 13422
= 751 13730
spec 66 297 2416
spec 14043 1 14044
refl 14040
law 14046
subst 14042 300 5215 14045 14047
+ 1 749
= 14038 14049
= 14037 1
* 132 5215
* 297 13402
= 14053 1
* 1 132
* 14055 297
* 13386 1
* 5 300
= 14057 14058
spec 86 1 2416
spec 85 132 14060
spec 14059 297 14061
* 333 297
* 298 748
= 14064 13730
spec 7484 1 7485
refl 14063
law 14067
subst 14065 333 14055 14066 14068
= 1 14064
* 298 1
* 297 59
= 14071 14072
spec 7425 1 7426
spec 14073 297 14074
subst 14070 14063 14052 14075 14068
subst 14054 14063 14056 14069 14076
subst 14054 14056 13384 14062 14077
* 132 300
* 297 749
= 14080 300
refl 14079
law 14082
subst 14081 300 5215 14045 14083
* 3985 1
* 297 751
= 14085 14086
spec 7425 297 7426
spec 14087 1 14088
subst 14051 14079 14052 14084 14089
subst 14051 14052 13384 14078 14090
refl 14036
law 14092
subst 14050 14035 13384 14091 14093
subst 14039 14040 13516 14048 14094
* 13512 1
+ 14085 751
= 14096 14097
* 13673 1
* 13441 1
+ 14100 59
= 14099 14101
all 14102
spec 80 3724 2416
spec 14103 297 14104
spec 14098 1 14105
subst 14034 14036 13516 14095 14106
refl 14031
law 14108
subst 14033 14026 13516 14107 14109
+ 1 14028
= 14029 14111
spec 56 1 2416
refl 14027
law 14114
subst 14112 55 1 14113 14115
subst 14030 14031 13517 14110 14116
* 13513 1
+ 55 14096
= 14118 14119
spec 13724 13508 13725
spec 14120 1 14121
subst 14025 14027 13517 14117 14122
= 13376 64
subst 14124 11936 13509 13764 13379
subst 14022 14023 13517 14123 14125
refl 14019
law 14127
subst 14021 12520 13517 14126 14128
+ 1 13376
= 13382 14130
= 13373 1
= 13373 8895
= 13372 1
= 13372 70
refl 13369
law 14136
subst 14135 11936 13509 13764 14137
subst 14134 13543 13396 13589 14138
refl 13370
law 14140
subst 14133 13369 13396 14139 14141
subst 14132 13425 13389 13463 14142
+ 13370 12520
refl 14144
law 14145
subst 14131 13370 13389 14143 14146
subst 13383 14019 13780 14129 14147
subst 13383 13780 13392 14018 14148
subst 13383 13392 13363 13779 14149
subst 13375 12520 17 13381 14150
subst 13368 13370 748 13371 14151
mp 13364 13365 14152
intro 14153
mp 13361 2416 14154
intro 14155
gen 14156
mp 13356 2416 14157
intro 14158
dne 14159
mp 13353 2416 14160
intro 14161
gen 14162
mp 1319 13349 14163
intro 14164
dne 14165
mp 1333 13343 14166
intro 14167
intro 14168
intro 14169
gen 14170
gen 14171
gen 14172
gen 14173
gen 14174
mp 1343 13336 14175
intro 14176
* 1485 554
+ 117 14178
= 14179 1
* 5 117
* 1 14181
* 1 2586
* 117 117
* 17 14184
* 1 14185
+ 17 2586
+ 5 14187
+ 14186 14188
+ 14183 14189
+ 14182 14190
+ 64 14191
* 5 554
+ 14193 117
* 14194 526
+ 14195 17
= 1 14196
= 14196 1
+ 14186 14187
+ 14183 14199
+ 14182 14200
+ 64 14201
+ 14202 5
* 5 3457
* 132 132
* 117 14205
* 5 14206
+ 117 3457
+ 14207 14208
+ 14204 14209
+ 7551 14210
+ 2585 14211
+ 14212 17
= 14213 1
+ 14201 5
+ 64 14215
+ 14211 17
+ 2585 14217
+ 2585 1
= 14218 14219
= 14217 1
+ 14200 5
+ 14182 14222
+ 14210 17
+ 7551 14224
+ 7551 1
= 14225 14226
= 14224 1
+ 14199 5
+ 14183 14229
+ 14209 17
+ 14204 14231
+ 14204 1
= 14232 14233
= 14231 1
+ 14187 5
+ 14186 14236
+ 14208 17
+ 14207 14238
+ 14207 1
= 14239 14240
= 14238 1
+ 5 2586
+ 17 14243
+ 117 25
+ 17 118
= 14245 14246
all 13980
spec 34 17 2416
spec 14248 5 14249
spec 14247 2586 14250
+ 2586 5
+ 17 14252
+ 3457 17
+ 117 14254
= 14255 118
+ 3457 1
+ 1 3457
= 14257 14258
spec 15 2586 2416
spec 14259 5 14260
refl 14253
law 14262
subst 14256 14252 14243 14261 14263
+ 14208 1
+ 117 14257
= 14265 14266
+ 11433 1
= 14268 13978
all 14269
spec 23 17 2416
spec 14270 2586 14271
spec 14267 5 14272
subst 14242 14253 14244 14264 14273
subst 14242 14244 14188 14251 14274
refl 14237
law 14276
subst 14241 14236 14188 14275 14277
+ 14209 1
+ 14207 14265
= 14279 14280
* 297 297
* 132 14282
* 17 14283
+ 14284 5
+ 14285 1
+ 14284 8
= 14286 14287
all 14288
spec 23 14186 2416
spec 14289 14187 14290
spec 14281 5 14291
subst 14235 14237 14189 14278 14292
refl 14230
law 14294
subst 14234 14229 14189 14293 14295
+ 14210 1
+ 14204 14279
= 14297 14298
* 17 3724
+ 14300 5
+ 14301 1
+ 14300 8
= 14302 14303
all 14304
spec 23 14183 2416
spec 14305 14199 14306
spec 14299 5 14307
subst 14228 14230 14190 14296 14308
refl 14223
law 14310
subst 14227 14222 14190 14309 14311
+ 14211 1
+ 7551 14297
= 14313 14314
+ 7554 5
+ 14316 1
+ 7554 8
= 14317 14318
all 14319
spec 23 14182 2416
spec 14320 14200 14321
spec 14315 5 14322
subst 14221 14223 14191 14312 14323
refl 14216
law 14325
subst 14220 14215 14191 14324 14326
+ 14212 1
+ 2585 14313
= 14328 14329
+ 14252 1
+ 2586 8
= 14331 14332
all 14333
spec 23 64 2416
spec 14334 14201 14335
spec 14330 5 14336
subst 14214 14216 14192 14327 14337
= 14196 42
= 14195 1
+ 14183 17
+ 64 14341
+ 51 117
* 14342 14343
+ 14204 117
+ 2585 14345
* 14346 13702
= 14347 1
+ 64 14182
+ 14349 14200
+ 2585 7551
+ 14351 1
+ 2585 14226
= 14352 14353
spec 14334 14182 14335
spec 14354 14200 14355
* 64 14343
* 14341 14343
+ 14357 14358
* 2585 13702
* 14345 13702
+ 14360 14361
= 14362 1
+ 14349 14358
+ 14351 14361
= 14365 14352
= 14361 1
+ 14183 14186
+ 14368 14187
+ 14204 14207
+ 14370 1
+ 14204 14240
= 14371 14372
spec 14305 14186 14306
spec 14373 14187 14374
* 14183 14343
* 17 14343
+ 14376 14377
* 14204 13702
* 117 13702
+ 14379 14380
= 14381 1
+ 14368 14377
+ 14370 14380
= 14384 14371
= 14380 1
+ 13556 2586
* 117 51
+ 14388 3457
= 14389 14258
spec 53 17 2416
refl 14387
law 14392
subst 14390 13556 17 14391 14393
* 117 358
+ 14388 258
= 14395 14396
* 132 8
+ 331 333
= 14398 14399
all 14400
spec 74 17 2416
spec 14401 51 14402
spec 14397 117 14403
subst 14386 14387 14187 14394 14404
refl 14383
law 14406
subst 14385 14377 14187 14405 14407
+ 1 14380
= 14381 14409
= 14379 1
* 14183 51
* 14183 117
+ 14412 14413
* 14204 51
* 14204 132
+ 14415 14416
= 14417 1
+ 14183 14413
+ 14204 14416
= 14420 14233
= 14416 1
* 2586 117
* 1 14423
* 3457 132
* 5 14425
= 14426 59
* 3457 1
* 117 333
= 14428 14429
spec 7438 117 7439
spec 14430 117 14431
refl 14424
law 14433
subst 14427 14423 14185 14432 14434
* 14204 1
* 5 14428
= 14436 14437
spec 85 2586 14060
spec 14438 117 14439
subst 14422 14424 14186 14435 14440
refl 14419
law 14442
subst 14421 14413 14186 14441 14443
+ 1 14416
= 14417 14445
spec 53 14183 2416
refl 14414
law 14448
subst 14446 14412 14183 14447 14449
subst 14418 14419 14368 14444 14450
* 14204 358
+ 14415 14436
= 14452 14453
* 14300 8
* 14300 5
* 14300 1
+ 14456 14457
= 14455 14458
all 14459
spec 74 14183 2416
spec 14460 51 14461
spec 14454 117 14462
subst 14411 14414 14368 14451 14463
refl 14378
law 14465
subst 14410 14376 14368 14464 14466
subst 14382 14383 14369 14408 14467
* 14345 1
+ 14436 258
= 14469 14470
* 14301 1
+ 14457 59
= 14472 14473
all 14474
spec 80 14183 2416
spec 14475 17 14476
spec 14471 14343 14477
subst 14367 14378 14369 14468 14478
subst 14367 14369 14200 14375 14479
refl 14364
law 14481
subst 14366 14358 14200 14480 14482
+ 1 14361
= 14362 14484
= 14360 1
* 64 51
* 64 117
+ 14487 14488
* 2585 51
+ 14490 7772
= 14491 1
+ 64 14488
+ 2585 7772
= 14494 14219
* 2585 1
* 5 70
= 14496 14497
spec 85 5 14060
spec 14498 117 14499
refl 14493
law 14501
subst 14495 14488 14182 14500 14502
+ 1 7772
= 14491 14504
spec 53 64 2416
refl 14489
law 14507
subst 14505 14487 64 14506 14508
subst 14492 14493 14349 14503 14509
* 2585 358
+ 14490 14496
= 14511 14512
* 2586 8
* 2586 5
+ 14515 7531
= 14514 14516
all 14517
spec 74 64 2416
spec 14518 51 14519
spec 14513 117 14520
subst 14486 14489 14349 14510 14521
refl 14359
law 14523
subst 14485 14357 14349 14522 14524
subst 14363 14364 14350 14483 14525
* 14346 1
+ 14496 14469
= 14527 14528
* 14252 1
+ 7531 59
= 14530 14531
all 14532
spec 80 64 2416
spec 14533 14341 14534
spec 14529 14343 14535
subst 14348 14359 14350 14526 14536
subst 14348 14350 14202 14356 14537
* 14342 370
* 14346 526
= 14540 14527
= 526 1
+ 117 51
spec 13958 51 13959
= 1 13733
= 13733 1
+ 117 0
s 14547
= 13740 198
add0 117
law 14550
refl 14548
law 14552
subst 14549 14547 117 14551 14553
addS 117 0
law 14555
subst 14546 14548 370 14554 14556
refl 14543
law 14558
subst 14545 14543 370 14557 14559
subst 14542 14543 14343 14544 14560
refl 14539
law 14562
subst 14541 370 14343 14561 14563
* 1 526
= 14195 14565
= 14194 1
+ 64 14183
+ 14568 17
+ 2585 14204
+ 14570 1
+ 2585 14233
= 14571 14572
spec 14334 14183 14335
spec 14573 17 14574
= 14194 11629
= 14193 1
* 1 14243
* 5 25
+ 2585 59
= 14579 14580
spec 73 5 13607
spec 14581 2586 14582
= 14193 59
= 554 1
= 554 42
= 333 14055
spec 66 117 2416
spec 14587 17 14588
refl 1299
law 14590
subst 14586 495 2586 14589 14591
subst 14585 14252 14243 14261 14592
refl 1302
law 14594
subst 14584 1299 14243 14593 14595
subst 14577 14578 14568 14583 14596
refl 1303
law 14598
subst 14576 1302 14568 14597 14599
subst 14567 14569 14342 14575 14600
refl 1304
law 14602
subst 14566 1303 14342 14601 14603
subst 14340 14539 14344 14564 14604
subst 14340 14344 14202 14538 14605
refl 1305
law 14607
subst 14339 1304 14202 14606 14608
subst 14198 14203 14192 14338 14609
subst 14197 1305 14192 14610 14608
+ 14186 14243
+ 14183 14612
+ 14182 14613
+ 64 14614
+ 17 14615
+ 17 3457
+ 14207 14617
+ 14204 14618
+ 7551 14619
+ 2585 14620
+ 117 14621
= 14622 1
+ 17 14614
+ 64 14624
+ 117 14620
+ 2585 14626
= 14627 14219
= 14626 1
+ 17 14613
+ 14182 14630
+ 117 14619
+ 7551 14632
= 14633 14226
= 14632 1
+ 17 14612
+ 14183 14636
+ 117 14618
+ 14204 14638
= 14639 14233
= 14638 1
+ 14186 14244
+ 117 14617
+ 14207 14643
= 14644 14240
refl 14642
law 14646
subst 14645 14244 14188 14251 14647
+ 117 14240
+ 14207 118
= 14649 14650
spec 14248 14186 14249
spec 14651 14243 14652
subst 14641 14642 14189 14648 14653
refl 14637
law 14655
subst 14640 14636 14189 14654 14656
+ 117 14233
+ 14204 118
= 14658 14659
spec 14248 14183 14249
spec 14660 14612 14661
subst 14635 14637 14190 14657 14662
refl 14631
law 14664
subst 14634 14630 14190 14663 14665
+ 117 14226
+ 7551 118
= 14667 14668
spec 14248 14182 14249
spec 14669 14613 14670
subst 14629 14631 14191 14666 14671
refl 14625
law 14673
subst 14628 14624 14191 14672 14674
+ 117 14219
+ 2585 118
= 14676 14677
spec 14248 64 14249
spec 14678 14614 14679
subst 14623 14625 14192 14675 14680
= 14179 118
= 14178 1
+ 1 2516
+ 51 14684
* 14685 14243
+ 5 7502
+ 51 14687
* 14688 14617
= 14689 1
+ 14182 14368
+ 64 14691
+ 14243 14692
+ 7551 14370
+ 2585 14694
+ 14617 14695
= 14696 1
+ 14186 2586
+ 14183 14698
+ 14182 14699
+ 64 14700
+ 5 14701
+ 14207 3457
+ 14204 14703
+ 7551 14704
+ 2585 14705
+ 17 14706
= 14707 1
+ 5 14700
+ 64 14709
+ 17 14705
+ 2585 14711
= 14712 14219
= 14711 1
+ 5 14699
+ 14182 14715
+ 17 14704
+ 7551 14717
= 14718 14226
= 14717 1
+ 5 14698
+ 14183 14721
+ 17 14703
+ 14204 14723
= 14724 14233
+ 17 14240
+ 14207 25
= 14726 14727
spec 13811 14186 13812
spec 14728 2586 14729
refl 14722
law 14731
subst 14725 14721 14612 14730 14732
+ 17 14233
+ 14204 25
= 14734 14735
spec 13811 14183 13812
spec 14736 14698 14737
subst 14720 14722 14613 14733 14738
refl 14716
law 14740
subst 14719 14715 14613 14739 14741
+ 17 14226
+ 7551 25
= 14743 14744
spec 13811 14182 13812
spec 14745 14699 14746
subst 14714 14716 14614 14742 14747
refl 14710
law 14749
subst 14713 14709 14614 14748 14750
+ 17 14219
+ 2585 25
= 14752 14753
spec 13811 64 13812
spec 14754 14700 14755
subst 14708 14710 14615 14751 14756
+ 2586 14692
+ 5 14758
+ 3457 14695
+ 17 14760
= 14761 25
= 14760 1
+ 2586 14691
+ 64 14764
+ 3457 14694
+ 2585 14766
= 14767 14219
= 14766 1
+ 2586 14368
+ 14182 14770
+ 3457 14370
+ 7551 14772
= 14773 14226
= 14772 1
+ 2586 14186
+ 14183 14776
+ 3457 14207
+ 14204 14778
= 14779 14233
spec 14259 14186 14260
refl 14777
law 14782
subst 14780 14776 14698 14781 14783
+ 3457 14233
+ 14204 14257
= 14785 14786
+ 3724 8
+ 3724 1
+ 5 14789
= 14788 14790
all 14791
spec 34 2586 2416
spec 14792 14183 14793
spec 14787 14186 14794
subst 14775 14777 14699 14784 14795
refl 14771
law 14797
subst 14774 14770 14699 14796 14798
+ 3457 14226
+ 7551 14257
= 14800 14801
spec 14792 14182 14793
spec 14802 14368 14803
subst 14769 14771 14700 14799 14804
refl 14765
law 14806
subst 14768 14764 14700 14805 14807
+ 3457 14219
+ 2585 14257
= 14809 14810
spec 14792 64 14793
spec 14811 14691 14812
subst 14763 14765 14701 14808 14813
refl 14759
law 14815
subst 14762 14758 14701 14814 14816
+ 14617 1
+ 17 14257
= 14818 14819
spec 13459 2586 13460
spec 14820 14692 14821
subst 14697 14759 14702 14817 14822
subst 14697 14702 14615 14757 14823
* 51 14243
* 14684 14243
+ 14825 14826
* 51 14617
* 14687 14617
+ 14828 14829
= 14830 1
+ 14243 14826
+ 14617 14829
= 14833 14818
= 14829 1
+ 14182 14186
+ 14568 14836
+ 7551 14207
+ 14570 14838
= 14839 1
+ 14183 14836
+ 64 14841
+ 14204 14838
+ 2585 14843
= 14844 14219
+ 14204 14226
+ 7551 14233
= 14846 14847
+ 14300 1
+ 5 14849
= 14303 14850
all 14851
spec 34 14183 2416
spec 14852 14182 14853
spec 14848 14186 14854
refl 14842
law 14856
subst 14845 14841 14691 14855 14857
spec 14573 14836 14574
subst 14840 14842 14692 14858 14859
* 2516 14243
+ 14578 14861
* 5 14617
* 7502 14617
+ 14863 14864
= 14865 1
+ 14568 14861
+ 14570 14864
= 14868 14571
= 14864 1
* 2516 5
* 2516 2586
+ 14871 14872
* 7502 17
* 7502 3457
+ 14874 14875
= 14876 1
+ 14182 14872
+ 7551 14875
= 14879 14226
= 14875 1
* 117 2586
* 1 14882
* 132 3457
* 5 14884
= 14885 59
= 14884 1
* 495 117
* 553 132
= 14889 14055
refl 14888
law 14891
subst 14890 495 2586 14589 14892
= 1 14889
* 553 1
* 132 258
= 14895 14896
all 14073
spec 86 117 2416
spec 14898 17 14899
spec 14897 117 14900
subst 14894 14888 14882 14901 14892
subst 14887 14888 14423 14893 14902
subst 14887 14423 14185 14432 14903
refl 14883
law 14905
subst 14886 14882 14185 14904 14906
* 7502 1
* 5 333
= 14908 14909
spec 85 117 14060
spec 14910 2586 14911
subst 14881 14883 14186 14907 14912
refl 14878
law 14914
subst 14880 14872 14186 14913 14915
+ 1 14875
= 14876 14917
= 14874 1
* 1 153
* 5 151
= 14921 59
spec 14587 5 14588
refl 14920
law 14924
subst 14922 153 14181 14923 14925
spec 14910 5 14911
subst 14919 14920 14182 14926 14927
refl 14873
law 14929
subst 14918 14871 14182 14928 14930
subst 14877 14878 14836 14916 14931
* 7502 25
+ 14874 14908
= 14933 14934
* 7504 8
* 7504 5
+ 14937 7505
= 14936 14938
all 14939
spec 74 2516 2416
spec 14940 5 14941
spec 14935 2586 14942
subst 14870 14873 14836 14932 14943
refl 14867
law 14945
subst 14869 14861 14836 14944 14946
+ 1 14864
= 14865 14948
refl 14862
law 14950
subst 14949 14578 14568 14583 14951
subst 14866 14867 14837 14947 14952
* 14687 1
+ 59 14908
= 14954 14955
spec 79 2516 13633
spec 14956 14243 14957
subst 14835 14862 14837 14953 14958
subst 14835 14837 14692 14860 14959
refl 14832
law 14961
subst 14834 14826 14692 14960 14962
+ 1 14829
= 14830 14964
= 14828 1
* 51 2586
+ 931 14967
* 51 3457
+ 9607 14969
= 14970 1
+ 5 14967
+ 17 14969
= 14973 25
spec 56 2586 2416
refl 14972
law 14976
subst 14974 14967 2586 14975 14977
+ 1 14969
= 14970 14979
spec 56 5 2416
refl 14968
law 14982
subst 14980 931 5 14981 14983
subst 14971 14972 14243 14978 14984
* 51 25
+ 9607 55
= 14986 14987
* 51 8
+ 931 55
= 14989 14990
all 14991
spec 74 51 2416
spec 14992 5 14993
spec 14988 2586 14994
subst 14966 14968 14243 14985 14995
refl 14827
law 14997
subst 14965 14825 14243 14996 14998
subst 14831 14832 14693 14963 14999
* 14688 1
+ 55 14954
= 15001 15002
spec 13724 14684 13725
spec 15003 14243 15004
subst 14690 14827 14693 15000 15005
subst 14690 14693 14615 14824 15006
* 14685 1299
* 14688 554
= 15009 15001
refl 15008
law 15011
subst 15010 1299 14243 14593 15012
* 1 554
= 14178 15014
= 1485 1
+ 14684 51
+ 14687 51
= 15018 1
+ 51 2516
+ 1 15020
+ 5 358
+ 51 8
= 15022 15023
spec 34 1 2416
spec 33 51 15025
spec 15024 2516 15026
+ 2516 51
+ 1 15028
+ 7502 51
+ 5 15030
= 15031 8
+ 7502 1
+ 1 7502
= 15033 15034
spec 15 2516 2416
spec 15035 51 15036
refl 15029
law 15038
subst 15032 15028 15020 15037 15039
+ 14687 1
+ 5 15033
= 15041 15042
spec 22 2516 13502
spec 15043 51 15044
subst 15019 15029 15021 15040 15045
subst 15019 15021 14685 15027 15046
s 14684
= 1 15018
+ 14684 0
s 15050
+ 14687 0
s 15052
= 15053 198
add0 14684
law 15055
refl 15051
law 15057
subst 15054 15050 14684 15056 15058
addS 14684 0
law 15060
subst 15019 15051 15048 15059 15061
refl 15017
law 15063
subst 15049 15017 15048 15062 15064
= 1485 198
= 533 1
* 14343 1
* 13702 5
= 15069 1
+ 55 258
+ 931 331
= 15072 1
+ 1 258
+ 5 331
= 15075 8
spec 14587 1 14588
refl 15074
law 15078
subst 15076 258 2516 15077 15079
+ 1 331
= 15072 15081
refl 15071
law 15083
subst 15082 55 1 14113 15084
subst 15073 15074 14684 15080 15085
* 13702 1
+ 55 333
= 15087 15088
spec 13724 117 13725
spec 15089 1 15090
subst 15070 15071 14684 15086 15091
= 533 64
refl 375
law 15094
subst 15093 370 14343 14561 15095
subst 15067 15068 14684 15092 15096
refl 1298
law 15098
subst 15066 375 14684 15097 15099
subst 15016 15048 15017 15065 15100
subst 15016 15017 14685 15047 15101
refl 1300
law 15103
subst 15015 1298 14685 15102 15104
subst 14683 15008 14686 15013 15105
subst 14683 14686 14615 15007 15106
refl 1301
law 15108
subst 14682 1300 14615 15107 15109
subst 14180 14616 14192 14681 15110
subst 14180 14192 1305 14611 15111
gen 15112
gen 15113
gen 15114
gen 15115
mp 1310 14177 15116
intro 15117
imp 392 12921
all 15119
imp 15120 89
all 15121
imp 15122 89
imp 209 15123
all 15124
spec 15124 1 2416
spec 97 1 2416
mp 97 15126 15127
intro 15128
imp 374 12921
all 15130
imp 15131 89
all 15132
imp 15133 89
imp 441 15134
imp 15124 15135
all 15136
= 7 0
imp 15138 89
all 15139
imp 15140 89
imp 15141 1288
all 15142
imp 15143 89
all 15144
imp 15145 89
imp 102 15146
ind 15124
* 6 117
s 15149
* 15150 1
* 952 0
s 15152
= 15151 15153
imp 15154 89
all 15155
imp 15156 89
imp 15141 15157
all 15158
spec 15144 0 2416
spec 186 1 2416
imp 102 191
imp 1133 15162
imp 113 9719
imp 922 15164
all 15165
spec 130 198 2416
spec 15166 0 15167
spec 15163 1 15168
mp 15141 15169 2416
spec 102 1 2416
mp 102 15170 15171
mp 185 15161 15172
intro 15173
dne 15174
intro 15175
gen 15176
mp 15159 15160 15177
intro 15178
intro 15179
mp 15147 15148 15180
spec 12479 5 12480
mp 107 15182 12482
mp 441 15183 2416
mp 209 2416 15184
= 7 526
imp 15186 89
all 15187
imp 15188 89
* 11967 17
s 15190
= 12931 15191
imp 15192 89
all 15193
imp 15194 89
imp 15189 15195
all 15196
imp 15197 89
all 15198
imp 15199 89
* 1242 5
= 15201 13134
imp 15202 89
all 15203
imp 15204 89
imp 15205 89
all 15206
= 118 117
imp 15208 89
all 15209
imp 15210 89
* 1359 5
= 15212 13145
imp 15213 89
all 15214
imp 15215 89
imp 15216 89
all 15217
imp 15218 89
imp 494 15219
imp 13082 15220
imp 11965 15221
imp 718 15222
imp 11513 12015
imp 362 15224
all 15225
* 1504 5
s 13170
= 15227 15228
imp 15229 89
all 15230
imp 15231 89
imp 15232 89
all 15233
imp 15234 89
imp 441 15235
imp 5407 15236
imp 15226 15237
imp 12011 15238
all 15239
= 358 1364
imp 15241 89
all 15242
imp 15243 89
= 59 1027
imp 15245 89
all 15246
imp 15247 89
imp 1230 15248
imp 362 15249
all 15250
* 1536 5
* 11207 1
s 15253
= 15252 15254
imp 15255 89
all 15256
imp 15257 89
imp 15258 89
all 15259
imp 15260 89
imp 441 15261
imp 927 15262
imp 15251 15263
imp 15244 15264
all 15265
all 15266
spec 1258 117 2416
spec 15267 17 15268
spec 15240 17 15269
spec 15223 5 15270
mp 1226 15271 2416
mp 1237 15272 2416
spec 97 17 2416
mp 15211 15273 15274
mp 678 15275 2416
= 7 528
imp 15277 89
all 15278
imp 15279 89
* 13272 17
s 15281
= 13304 15282
imp 15283 89
all 15284
imp 15285 89
imp 15280 15286
all 15287
imp 15288 89
all 15289
imp 15290 89
= 7 1063
imp 15292 89
all 15293
imp 15294 89
* 12232 1
* 12263 17
s 15297
= 15296 15298
imp 15299 89
all 15300
imp 15301 89
imp 15295 15302
all 15303
imp 15304 89
all 15305
imp 15306 89
* 132 15282
+ 15308 17
* 13272 15309
s 15310
= 13304 15311
imp 15312 89
all 15313
imp 15314 89
imp 15280 15315
all 15316
* 17 13134
+ 15318 1
spec 15305 15319 2416
* 1536 1
= 15321 5
imp 15322 89
all 15323
imp 15324 89
s 13376
* 12980 15326
* 117 15326
+ 15328 5
* 11967 15329
s 15330
= 1 15311
* 13272 1
s 15333
* 132 15334
+ 15335 1
* 13272 15336
s 15337
* 13274 15334
= 15338 15339
* 12263 1
s 15341
* 5 15342
+ 15343 1
* 12263 15344
s 15345
* 12263 5
s 15347
* 15348 15342
= 15346 15349
all 15350
spec 1269 11967 2416
spec 15351 117 15352
spec 15340 5 15353
refl 15331
law 15355
subst 15332 15331 15327 15354 15356
imp 2518 89
* 13274 15282
= 13304 15359
imp 15360 89
all 15361
imp 15362 89
* 12263 297
s 15364
= 15321 15365
imp 15366 89
all 15367
imp 15368 89
* 15365 5
= 15321 15370
imp 15371 89
all 15372
imp 15373 89
imp 15369 15374
= 13225 17
imp 15376 89
all 15377
imp 15378 89
= 13225 69
imp 15380 89
all 15381
imp 15382 89
imp 15379 15383
all 15384
* 198 748
s 15386
spec 1163 15387 2416
spec 15385 12980 15388
spec 15375 15326 15389
= 15296 15365
imp 15391 89
all 15392
imp 15393 89
imp 13301 15394
spec 15395 1 2416
spec 215 1 2416
spec 214 132 15397
spec 460 1 2416
spec 459 132 15399
mp 15280 15400 2416
mp 11358 15398 15401
mp 15358 15402 2416
mp 562 15396 15403
mp 13308 15390 15404
mp 15363 2416 15405
intro 15406
* 12263 117
s 15408
* 15365 15409
= 15296 15410
imp 15411 89
all 15412
imp 15413 89
subst 463 1 132 2416 2593
* 1063 1027
s 15416
* 15417 1
= 15418 5
imp 15419 89
all 15420
imp 15421 89
* 15326 12980
= 1 15359
* 13274 1
* 1 13274
= 15425 15426
spec 66 12980 2416
spec 15427 15326 15428
refl 15327
law 15430
subst 15424 15327 15423 15429 15431
* 11177 1
= 15433 15282
imp 15434 89
all 15435
imp 15436 89
= 15418 15409
imp 15438 89
all 15439
imp 15440 89
* 15409 5
= 15418 15442
imp 15443 89
all 15444
imp 15445 89
imp 15441 15446
* 1758 990
s 15448
* 15449 1
= 15450 17
imp 15451 89
all 15452
imp 15453 89
= 15450 69
imp 15455 89
all 15456
imp 15457 89
imp 15454 15458
all 15459
spec 1163 11148 2416
spec 15460 15326 15461
spec 15447 12980 15462
* 11148 17
= 15464 15326
spec 15435 17 2416
mp 15465 15466 2416
intro 15467
mp 15437 15463 15468
subst 15422 15423 15327 15432 15469
subst 15414 132 1 15415 15470
mp 15363 2416 15471
intro 15472
mp 15358 15407 15473
intro 15474
dne 15475
subst 15325 15327 15331 15357 15476
intro 15477
gen 15478
mp 15317 15320 15479
intro 15480
mp 15307 2416 15481
intro 15482
gen 15483
mp 15204 2416 15484
intro 15485
dne 15486
mp 15291 2416 15487
intro 15488
gen 15489
mp 15207 15276 15490
intro 15491
dne 15492
mp 15200 2416 15493
intro 15494
gen 15495
mp 15122 15185 15496
intro 15497
dne 15498
intro 15499
intro 15500
gen 15501
mp 15137 15181 15502
mp 15125 15129 15503
intro 15504
intro 15505
gen 15506
gen 15507
mp 1297 15118 15508
intro 15509
s 153
* 17 15511
+ 15512 5
* 117 15513
s 15514
= 15515 1
* 17 17
* 5 15517
* 1 15518
+ 7798 2585
+ 15519 15520
+ 51 15521
s 495
* 15523 15511
= 1 15524
= 15524 1
+ 51 2585
+ 51 7798
* 15527 15528
+ 51 2586
+ 51 14181
* 15530 15531
= 15532 1
+ 15519 2585
+ 15528 15534
* 5 14185
+ 15536 2586
+ 15531 15537
= 15538 1
+ 7798 15534
+ 51 15540
+ 14181 15537
+ 51 15542
= 15543 358
+ 15536 1
+ 14181 15545
+ 14181 1
+ 15536 15547
= 15546 15548
+ 7472 8
+ 7472 1
+ 5 15551
= 15550 15552
all 15553
spec 34 7798 2416
spec 15554 15519 15555
spec 15549 2585 15556
refl 15541
law 15558
subst 15544 15540 15521 15557 15559
+ 15531 1
+ 51 15547
= 15561 15562
+ 13720 1
= 15564 15023
all 15565
spec 23 51 2416
spec 15566 7798 15567
spec 15563 15534 15568
subst 15539 15541 15522 15560 15569
* 51 15528
* 2585 15528
+ 15571 15572
* 51 15531
* 2586 15531
+ 15574 15575
= 15576 1
+ 15528 15572
+ 15531 15575
= 15579 15561
= 15575 1
+ 2585 15519
+ 2586 1
+ 1 2586
= 15583 15584
spec 15 2585 2416
spec 15585 15519 15586
* 2585 7798
+ 14490 15588
* 2586 51
* 2586 14181
+ 15590 15591
= 15592 1
+ 2585 15588
+ 2586 15591
= 15595 15583
= 15591 1
* 1 15517
* 5 15598
* 5 14184
* 17 15600
= 15601 1
* 64 15517
spec 14498 15517 14499
* 59 15517
* 69 14184
* 1 14184
= 15606 15607
= 70 7798
spec 66 5 2416
spec 15609 1 15610
refl 15605
law 15612
subst 15608 59 64 15611 15613
= 1 15606
spec 7451 1 7452
spec 84 15517 15616
subst 15615 15605 15599 15617 15613
subst 15602 15605 15603 15614 15618
subst 15602 15603 15519 15604 15619
* 17 7798
* 5 15621
* 117 14181
* 17 15623
= 15624 70
= 15623 1
* 7798 17
* 14181 1
* 5 258
= 15628 15629
spec 85 17 14060
spec 15630 17 15631
* 70 17
* 153 117
= 15634 2516
spec 7537 1 7538
refl 15633
law 15637
subst 15635 70 7798 15636 15638
= 1 15634
spec 7438 1 7439
spec 7450 17 15641
subst 15640 15633 15621 15642 15638
subst 15626 15633 15627 15639 15643
subst 15626 15627 15598 15632 15644
refl 15622
law 15646
subst 15625 15621 15598 15645 15647
spec 7533 7798 7534
subst 15597 15622 15599 15648 15649
subst 15597 15599 15519 15620 15650
refl 15594
law 15652
subst 15596 15588 15519 15651 15653
+ 1 15591
= 15592 15655
spec 53 2585 2416
refl 15589
law 15658
subst 15656 14490 2585 15657 15659
subst 15593 15594 15582 15654 15660
* 2586 358
+ 15590 7531
= 15662 15663
* 3457 8
* 3457 5
+ 15666 14428
= 15665 15667
all 15668
spec 74 2585 2416
spec 15669 51 15670
spec 15664 7798 15671
subst 15581 15589 15582 15661 15672
subst 15581 15582 15534 15587 15673
refl 15578
law 15675
subst 15580 15572 15534 15674 15676
+ 1 15575
= 15576 15678
= 15574 1
* 51 51
* 51 7798
+ 15681 15682
* 51 14181
+ 15681 15684
= 15685 1
+ 51 15682
+ 51 15684
= 15688 358
spec 56 7798 2416
refl 15687
law 15691
subst 15689 15682 7798 15690 15692
+ 1 15684
= 15685 15694
spec 56 51 2416
refl 15683
law 15697
subst 15695 15681 51 15696 15698
subst 15686 15687 15528 15693 15699
* 51 358
+ 15681 55
= 15701 15702
spec 14992 51 14993
spec 15703 7798 15704
subst 15680 15683 15528 15700 15705
refl 15573
law 15707
subst 15679 15571 15528 15706 15708
subst 15577 15578 15535 15677 15709
* 15530 1
+ 55 7531
= 15711 15712
spec 13724 2585 13725
spec 15713 15528 15714
subst 15533 15573 15535 15710 15715
subst 15533 15535 15522 15570 15716
* 15527 1260
* 15530 15511
= 15719 15711
= 15511 1
+ 7798 51
+ 1 14181
= 15547 15723
spec 15 7798 2416
spec 15724 51 15725
s 7798
+ 14181 51
= 1 15728
= 15728 1
+ 7798 0
s 15731
+ 14181 0
s 15733
= 15734 198
add0 7798
law 15736
refl 15732
law 15738
subst 15735 15731 7798 15737 15739
addS 7798 0
law 15741
subst 15730 15732 15727 15740 15742
refl 15722
law 15744
subst 15729 15722 15727 15743 15745
= 15511 198
refl 1260
law 15748
subst 15747 70 7798 15636 15749
subst 15721 15727 15722 15746 15750
subst 15721 15722 15528 15726 15751
refl 15718
law 15753
subst 15720 1260 15528 15752 15754
* 1 15511
= 15524 15756
= 15523 1
+ 2585 51
spec 15585 51 15586
s 2585
+ 2586 51
= 1 15762
= 15762 1
+ 2585 0
s 15765
+ 2586 0
s 15767
= 15768 198
add0 2585
law 15770
refl 15766
law 15772
subst 15769 15765 2585 15771 15773
addS 2585 0
law 15775
subst 15764 15766 15761 15774 15776
refl 15759
law 15778
subst 15763 15759 15761 15777 15779
= 15523 198
refl 1265
law 15782
subst 15781 69 2585 7539 15783
subst 15758 15761 15759 15780 15784
subst 15758 15759 15527 15760 15785
refl 1266
law 15787
subst 15757 1265 15527 15786 15788
subst 15526 15718 15529 15755 15789
subst 15526 15529 15522 15717 15790
subst 15525 1266 15522 15791 15788
+ 15521 51
+ 14181 2586
+ 15536 15794
+ 15795 51
= 15796 1
+ 51 15520
+ 15519 15798
+ 15536 358
+ 51 15545
= 15800 15801
* 17 14206
+ 15803 8
+ 15803 1
+ 5 15805
= 15804 15806
all 15807
spec 34 15519 2416
spec 15808 51 15809
spec 15802 15520 15810
+ 15520 51
+ 15519 15812
+ 15794 51
+ 15536 15814
= 15815 15545
= 15814 1
+ 7798 15527
+ 14181 358
= 15819 15562
spec 15554 51 15555
spec 15820 2585 15821
+ 7798 15759
+ 14181 15762
= 15824 15547
refl 15823
law 15826
subst 15825 15759 15527 15760 15827
+ 15794 1
+ 14181 15583
= 15829 15830
+ 7472 5
+ 15832 1
= 15833 15550
all 15834
spec 23 7798 2416
spec 15835 2585 15836
spec 15831 51 15837
subst 15817 15823 15818 15828 15838
subst 15817 15818 15798 15822 15839
refl 15813
law 15841
subst 15816 15812 15798 15840 15842
+ 15795 1
+ 15536 15829
= 15844 15845
+ 15803 5
+ 15847 1
= 15848 15804
all 15849
spec 23 15519 2416
spec 15850 15520 15851
spec 15846 51 15852
subst 15797 15813 15799 15843 15853
subst 15797 15799 15522 15811 15854
s 15521
= 1 15796
+ 15521 0
s 15858
+ 15795 0
s 15860
= 15861 198
add0 15521
law 15863
refl 15859
law 15865
subst 15862 15858 15521 15864 15866
addS 15521 0
law 15868
subst 15797 15859 15856 15867 15869
refl 15793
law 15871
subst 15857 15793 15856 15870 15872
= 15515 198
= 15514 1
* 1 2585
+ 15876 5
+ 1 15877
* 17 15878
* 5 2586
+ 15880 17
+ 5 15881
* 117 15882
= 15883 1
* 17 15877
+ 70 15885
* 117 15881
+ 153 15887
= 15888 1
+ 7798 15885
+ 14181 15887
= 15891 15547
= 15887 1
* 17 15876
+ 15894 69
* 117 15880
+ 15896 495
= 15897 1
+ 15519 69
+ 15536 495
= 15900 15545
refl 15899
law 15902
subst 15901 69 2585 7539 15903
+ 1 495
= 15897 15905
= 15896 1
* 17 2585
* 1 15908
* 5 14882
= 15910 59
= 14882 1
* 2585 17
spec 7533 17 7534
* 69 17
= 14888 2516
refl 15915
law 15917
subst 15916 69 2585 7539 15918
= 1 14888
spec 7783 17 7784
subst 15920 15915 15908 15921 15918
subst 15912 15915 15913 15919 15922
subst 15912 15913 15518 15914 15923
refl 15909
law 15925
subst 15911 15908 15518 15924 15926
* 7798 2585
spec 15630 2585 15631
* 70 2585
* 153 2586
= 15931 14183
refl 15930
law 15933
subst 15932 70 7798 15636 15934
= 1 15931
spec 7450 2585 15641
subst 15936 15930 15894 15937 15934
subst 15907 15930 15928 15935 15938
subst 15907 15928 15909 15929 15939
subst 15907 15909 15519 15927 15940
refl 15895
law 15942
subst 15906 15894 15519 15941 15943
subst 15898 15899 15534 15904 15944
+ 15880 1
* 117 15946
+ 15896 258
= 15947 15948
spec 14401 15876 14402
spec 15949 5 15950
subst 15893 15895 15534 15945 15951
refl 15890
law 15953
subst 15892 15885 15534 15952 15954
+ 1 15887
= 15888 15956
refl 15886
law 15958
subst 15957 70 7798 15636 15959
subst 15889 15890 15540 15955 15960
spec 14401 1 14402
spec 13569 15877 15962
subst 15884 15886 15540 15961 15963
subst 15884 15540 15521 15557 15964
= 15514 258
= 15513 1
+ 15877 1
+ 15881 5
= 15969 1
+ 15876 13
+ 15880 8
+ 5 15946
= 15972 15973
* 17 3457
+ 15975 8
+ 15975 1
+ 5 15977
= 15976 15978
all 15979
spec 34 15876 2416
spec 15980 1 15981
spec 15974 5 15982
+ 15876 8
+ 15880 18
= 15985 15946
refl 15984
law 15987
subst 15986 8 13 13769 15988
+ 15881 1
+ 15880 25
= 15990 15991
+ 15975 5
+ 15993 1
= 15994 15976
all 15995
spec 23 15876 2416
spec 15996 5 15997
spec 15992 1 15998
subst 15970 15984 15971 15989 15999
subst 15970 15971 15878 15983 16000
= 15513 13
= 15512 1
* 5 15528
* 17 15531
= 16005 1
+ 5 15876
spec 12894 15876 12895
* 5 7798
+ 13553 16009
* 17 14181
+ 13556 16011
= 16012 1
+ 5 16009
+ 17 16011
= 16015 25
= 16011 1
* 64 17
spec 14498 17 14499
* 59 17
* 69 117
= 16021 2516
refl 16020
law 16023
subst 16022 59 64 15611 16024
= 1 16021
spec 84 17 15616
subst 16026 16020 16009 16027 16024
subst 16017 16020 16018 16025 16028
subst 16017 16018 15876 16019 16029
refl 16014
law 16031
subst 16016 16009 15876 16030 16032
+ 1 16011
= 16012 16034
refl 16010
law 16036
subst 16035 13553 5 13579 16037
subst 16013 16014 16007 16033 16038
spec 13586 7798 13587
subst 16006 16010 16007 16039 16040
subst 16006 16007 15877 16008 16041
= 15512 70
refl 1261
law 16044
subst 16043 1260 15528 15752 16045
subst 16003 16004 15877 16042 16046
refl 1262
law 16048
subst 16002 1261 15877 16047 16049
subst 15967 15968 15878 16001 16050
refl 1263
law 16052
subst 15966 1262 15878 16051 16053
subst 15875 15879 15521 15965 16054
refl 1264
law 16056
subst 15874 1263 15521 16055 16057
subst 15516 15856 15793 15873 16058
subst 15516 15793 15522 15855 16059
subst 15516 15522 1266 15792 16060
gen 16061
gen 16062
gen 16063
mp 1270 15510 16064
intro 16065
* 10524 5
* 11148 1
s 16068
= 16067 16069
imp 16070 89
all 16071
imp 16072 89
imp 16073 89
all 16074
imp 16075 89
= 58 297
imp 16077 89
all 16078
spec 11964 198 2416
spec 368 1 2416
mp 368 16080 16081
imp 1455 191
imp 11815 16083
spec 15166 17 15167
spec 16084 117 16085
+ 198 5
= 16087 17
spec 390 5 2416
+ 6 17
= 16090 1
+ 51 13
+ 173 5
= 1 16093
= 16093 1
+ 51 17
+ 16096 5
= 16097 1
+ 51 18
= 16099 358
refl 15023
law 16101
subst 16100 8 13 13769 16102
+ 16096 1
+ 51 25
= 16104 16105
spec 15566 5 15567
spec 16106 1 16107
subst 16098 15023 16092 16103 16108
= 16093 13
= 173 1
+ 5 51
spec 12894 51 12895
+ 17 51
= 1 16114
= 16114 1
s 5186
+ 17 0
s 16118
= 16119 198
add0 5
law 16121
refl 16117
law 16123
subst 16120 5186 5 16122 16124
addS 5 0
law 16126
subst 16116 16117 6 16125 16127
refl 16112
law 16129
subst 16115 16112 6 16128 16130
subst 16111 16112 13720 16113 16131
refl 7
law 16133
subst 16110 6 13720 16132 16134
subst 16095 15564 16092 16109 16135
subst 16094 7 16092 16136 16134
+ 358 5
spec 15566 1 15567
spec 15565 5 16139
= 16090 42
= 6 1
+ 1 51
spec 15 1 2416
spec 14 51 16144
= 1 16112
= 16112 1
s 5177
= 16117 198
refl 16148
law 16150
subst 16149 5177 1 5193 16151
addS 1 0
law 16153
subst 16147 16148 198 16152 16154
refl 16143
law 16156
subst 16146 16143 198 16155 16157
subst 16142 16143 358 16145 16158
refl 16087
law 16160
subst 16141 198 358 16159 16161
subst 16091 16138 16092 16140 16162
subst 16091 16092 7 16137 16163
subst 16091 7 17 2416 16164
mp 16088 16089 16165
intro 16166
mp 392 16086 16167
mp 5150 16168 2416
mp 494 16082 16169
* 12114 5
s 15433
= 16171 16172
imp 16173 89
all 16174
imp 16175 89
imp 16176 89
all 16177
imp 16178 89
* 10524 1
* 10523 10523
* 10523 16181
s 16182
= 16180 16183
imp 16184 89
all 16185
= 358 10523
imp 16187 89
all 16188
imp 16189 89
spec 1214 1238 2416
spec 9473 297 9474
mp 9463 16192 9476
mp 12011 16193 2416
mp 16190 16191 16194
* 528 1027
s 16196
* 16197 5
s 15418
= 16198 16199
imp 16200 89
all 16201
imp 16202 89
imp 16203 89
all 16204
imp 16205 89
* 526 17
* 526 12113
* 16207 16208
+ 16209 5
* 12114 16210
= 16211 16172
imp 16212 89
all 16213
imp 16214 89
* 370 10523
* 8867 16216
+ 16217 1
spec 16204 16218 2416
* 10524 16218
* 11148 16217
s 16221
= 16220 16222
spec 16213 16217 2416
= 16211 1
* 10524 16217
+ 16226 16180
* 12114 16209
+ 16228 16171
= 16229 1
+ 16226 16183
* 12113 12113
* 12113 16232
s 16233
+ 16228 16234
= 16235 1
* 1358 16217
s 16237
+ 16226 16238
* 11086 16209
s 16240
+ 16228 16241
= 16242 1
+ 10524 1358
* 16244 16217
s 16245
+ 12114 11086
* 16247 16209
s 16248
* 1 16209
s 16250
= 16249 16251
= 1 11177
= 11177 1
+ 370 173
* 16255 748
s 16256
+ 526 370
* 16258 1364
s 16259
= 16260 1
+ 10523 1358
s 16262
= 1 16247
+ 12114 1
+ 12113 1
s 16266
= 16265 16267
spec 11 10523 2416
spec 16268 1358 16269
refl 16244
law 16271
subst 16264 16244 16263 16270 16272
= 16260 198
* 16258 1
+ 536 375
= 16275 16276
+ 528 5
* 16278 1
+ 9305 59
= 16279 16280
all 16281
spec 80 370 2416
spec 16282 173 16283
spec 16277 748 16284
refl 16257
law 16286
subst 16274 16256 16262 16285 16287
subst 16261 16263 16244 16273 16288
* 1 1364
s 16290
= 11177 16291
+ 370 17
s 16293
= 1 16258
addS 370 17
law 16296
refl 16255
law 16298
subst 16295 16255 16294 16297 16299
= 528 198
+ 526 117
= 1 16302
refl 16293
law 16304
subst 16303 16293 132 2416 16305
refl 526
law 16307
subst 16301 132 16293 16306 16308
subst 13732 16294 16255 16300 16309
refl 11148
law 16311
subst 16292 526 16255 16310 16312
subst 16254 16257 16244 16289 16313
subst 16253 11148 16244 16314 16312
refl 16246
law 16316
subst 16252 16244 11148 16315 16317
+ 16226 16237
s 16319
+ 16228 16240
s 16321
= 16322 198
= 1 16248
* 16247 1
* 12114 1
* 11086 1
+ 16326 16327
= 16325 16328
+ 16197 5
* 16330 1
* 16197 1
+ 16332 59
= 16331 16333
all 16334
spec 80 10524 2416
spec 16335 1358 16336
spec 16329 16217 16337
refl 16245
law 16339
subst 16324 16245 16319 16338 16340
refl 16320
law 16342
subst 16323 16319 16245 16341 16343
addS 16226 16237
law 16345
subst 16243 16320 16246 16344 16346
subst 16243 16246 16222 16318 16347
+ 16228 198
= 16235 16349
= 1 16240
= 16240 1
* 173 8867
* 748 16216
* 16353 16354
* 1364 16208
* 1 16356
= 16357 16233
* 370 16207
= 1 16359
= 16359 1
* 370 966
* 526 10275
= 16363 536
refl 16362
law 16365
subst 16364 966 748 2416 16366
+ 15880 14181
+ 2585 16368
+ 5 16369
= 1 16363
= 16363 1
+ 5 2585
* 14343 16373
* 13702 14187
= 16375 1
+ 16373 16368
+ 14187 1
+ 17 15583
= 16378 16379
spec 13459 2585 13460
spec 16380 16368 16381
* 51 16373
* 117 16373
+ 16383 16384
* 51 14187
* 132 14187
+ 16386 16387
= 16388 1
+ 16373 16384
+ 14187 16387
= 16391 16378
= 16387 1
+ 14181 15880
+ 1 7472
= 15551 16395
spec 15 14181 2416
spec 16396 15880 16397
* 117 2585
+ 153 16399
* 132 2586
+ 151 16401
= 16402 1
+ 14181 16399
+ 7472 16401
= 16405 15551
= 16401 1
* 5 495
* 17 553
= 16409 70
refl 16408
law 16411
subst 16410 495 2586 14589 16412
* 14181 17
* 7472 1
* 17 333
= 16415 16416
spec 7451 117 7452
spec 16417 17 16418
* 153 17
* 151 117
= 16421 2516
refl 16420
law 16423
subst 16422 153 14181 14923 16424
= 1 16421
* 151 1
* 132 70
= 16427 16428
spec 14898 5 14899
spec 16429 17 16430
subst 16426 16420 16399 16431 16424
subst 16407 16420 16414 16425 16432
subst 16407 16414 16408 16419 16433
subst 16407 16408 15880 16413 16434
refl 16404
law 16436
subst 16406 16399 15880 16435 16437
+ 1 16401
= 16402 16439
refl 16400
law 16441
subst 16440 153 14181 14923 16442
subst 16403 16404 16394 16438 16443
* 132 25
+ 151 333
= 16445 16446
* 297 8
+ 298 300
= 16448 16449
all 16450
spec 74 117 2416
spec 16451 5 16452
spec 16447 2585 16453
subst 16393 16400 16394 16444 16454
subst 16393 16394 16368 16398 16455
refl 16390
law 16457
subst 16392 16384 16368 16456 16458
+ 1 16387
= 16388 16460
= 16386 1
* 51 2585
+ 931 16463
+ 9607 14967
= 16465 1
+ 5 16463
+ 17 14967
= 16468 25
spec 56 2585 2416
refl 16467
law 16471
subst 16469 16463 2585 16470 16472
+ 1 14967
= 16465 16474
refl 16464
law 16476
subst 16475 931 5 14981 16477
subst 16466 16467 16373 16473 16478
spec 14988 2585 14994
subst 16462 16464 16373 16479 16480
refl 16385
law 16482
subst 16461 16383 16373 16481 16483
subst 16389 16390 16377 16459 16484
spec 15089 16373 15090
subst 16376 16385 16377 16485 16486
subst 16376 16377 16370 16382 16487
* 14343 966
* 13702 10275
= 16490 15087
= 10275 1
* 16096 5
* 14343 17
= 16494 1
+ 931 69
+ 9607 495
= 16497 1
+ 5 69
+ 17 495
= 16500 25
refl 16499
law 16502
subst 16501 69 2585 7539 16503
= 16497 15905
refl 16496
law 16506
subst 16505 931 5 14981 16507
subst 16498 16499 16373 16504 16508
= 15068 15071
spec 13724 17 13725
spec 16510 5 16511
subst 16495 16496 16373 16509 16512
= 10275 7798
= 370 1
spec 11630 51 11631
= 1 14543
= 14543 1
= 14548 198
add0 17
law 16520
refl 16119
law 16522
subst 16519 16118 17 16521 16523
addS 17 0
law 16525
subst 16518 16119 173 16524 16526
refl 16114
law 16528
subst 16517 16114 173 16527 16529
subst 16515 16114 16096 16516 16530
refl 966
law 16532
subst 16514 173 16096 16531 16533
subst 16492 16493 16373 16513 16534
refl 16489
law 16536
subst 16491 966 16373 16535 16537
* 1 10275
= 16363 16539
subst 16540 370 14343 14561 16366
subst 16372 16489 16374 16538 16541
subst 16372 16374 16370 16488 16542
subst 16371 16362 16370 16543 16366
+ 5 14181
* 16096 16545
+ 17 7472
* 14343 16547
= 16548 1
+ 2585 15880
+ 16545 16550
+ 2586 15975
+ 16547 16552
= 16553 1
+ 14181 16550
+ 5 16555
+ 7472 16552
+ 17 16557
= 16558 25
= 16557 1
+ 2585 16394
+ 7472 15975
+ 2586 16562
= 16563 15583
refl 16561
law 16565
subst 16564 16394 16368 16398 16566
+ 7472 15583
+ 2586 15551
= 16568 16569
+ 7474 8
+ 7474 1
+ 5 16572
= 16571 16573
all 16574
spec 34 14181 2416
spec 16575 2585 16576
spec 16570 15880 16577
subst 16560 16561 16369 16567 16578
refl 16556
law 16580
subst 16559 16555 16369 16579 16581
+ 16547 1
+ 17 15551
= 16583 16584
spec 13459 14181 13460
spec 16585 16550 16586
subst 16554 16556 16370 16582 16587
* 51 16545
* 17 16545
+ 16589 16590
* 51 16547
* 117 16547
+ 16592 16593
= 16594 1
+ 16545 16590
+ 16547 16593
= 16597 16583
= 16593 1
+ 69 16011
* 117 7472
+ 495 16601
= 16602 1
+ 2585 16011
+ 2586 16601
= 16605 15583
= 16601 1
* 2585 117
spec 7533 117 7534
* 495 132
= 16610 14055
refl 16021
law 16612
subst 16611 69 2585 7539 16613
= 1 16610
spec 7783 117 7784
subst 16615 16021 16011 16616 16613
subst 16607 16021 16608 16614 16617
subst 16607 16608 15880 16609 16618
refl 16604
law 16620
subst 16606 16011 15880 16619 16621
+ 1 16601
= 16602 16623
refl 16600
law 16625
subst 16624 69 2585 7539 16626
subst 16603 16604 16550 16622 16627
* 117 25
+ 495 258
= 16629 16630
spec 14401 5 14402
spec 16631 14181 16632
subst 16599 16600 16550 16628 16633
refl 16596
law 16635
subst 16598 16590 16550 16634 16636
+ 1 16593
= 16594 16638
= 16592 1
+ 931 15684
* 51 7472
+ 9607 16642
= 16643 1
+ 5 15684
+ 17 16642
= 16646 25
spec 56 14181 2416
refl 16645
law 16649
subst 16647 15684 14181 16648 16650
+ 1 16642
= 16643 16652
refl 16641
law 16654
subst 16653 931 5 14981 16655
subst 16644 16645 16545 16651 16656
spec 14988 14181 14994
subst 16640 16641 16545 16657 16658
refl 16591
law 16660
subst 16639 16589 16545 16659 16661
subst 16595 16596 16551 16637 16662
spec 16510 16545 16511
subst 16549 16591 16551 16663 16664
subst 16549 16551 16370 16588 16665
* 16096 8867
* 14343 16207
= 16668 15068
= 16207 1
* 14343 5
* 13702 17
= 16672 1
+ 931 153
+ 9607 151
= 16675 1
+ 5 153
+ 17 151
= 16678 25
refl 16677
law 16680
subst 16679 153 14181 14923 16681
+ 1 151
= 16675 16683
refl 16674
law 16685
subst 16684 931 5 14981 16686
subst 16676 16677 16545 16682 16687
spec 15089 5 15090
subst 16673 16674 16545 16688 16689
= 16207 7798
refl 8867
law 16692
subst 16691 370 14343 14561 16693
subst 16670 16671 16545 16690 16694
refl 16667
law 16696
subst 16669 8867 16545 16695 16697
* 1 16207
= 16359 16699
refl 16353
law 16701
subst 16700 173 16096 16531 16702
subst 16361 16667 16546 16698 16703
subst 16361 16546 16370 16666 16704
subst 16361 16370 16362 16544 16705
subst 16361 16362 10523 16367 16706
subst 16360 16353 10523 16707 16702
* 12113 1
= 16709 16233
= 1 16356
= 16356 1
* 748 370
* 16713 10523
* 1364 526
* 16715 12113
* 1 12113
= 16716 16717
= 2500 16290
spec 66 748 2416
spec 16719 370 16720
refl 16714
law 16722
subst 16718 16713 10523 16721 16723
= 1 16716
* 16715 1
* 1364 536
= 16726 16727
* 7644 1
* 1027 59
= 16729 16730
all 16731
spec 86 748 2416
spec 16732 370 16733
spec 16728 10523 16734
subst 16725 16714 16354 16735 16723
subst 16712 16714 16181 16724 16736
refl 16354
law 16738
subst 16711 16354 16181 16737 16739
refl 16182
law 16741
subst 16710 16181 16354 16740 16742
subst 16358 10523 16353 16708 16743
* 16207 1
* 11086 16745
* 16359 2500
= 16746 16747
* 11132 59
* 533 3458
= 16749 16750
all 16751
* 9318 59
* 1688 70
= 16753 16754
all 16755
all 16756
spec 1221 173 2416
spec 16757 748 16758
spec 16752 8867 16759
spec 16748 16216 16760
subst 16352 16355 16182 16744 16761
refl 16237
law 16763
subst 16351 16237 16182 16762 16764
refl 16231
law 16766
subst 16350 16182 16237 16765 16767
subst 16236 16239 16222 16348 16768
+ 16228 1
= 16229 16770
refl 16227
law 16772
subst 16771 16180 16183 2416 16773
subst 16230 16231 16222 16769 16774
+ 16209 1
* 12114 16776
+ 16228 16326
= 16777 16778
* 16197 8
+ 16198 16332
= 16780 16781
all 16782
spec 74 10524 2416
spec 16783 16217 16784
spec 16779 1 16785
subst 16225 16227 16222 16775 16786
mp 16223 16224 16787
intro 16788
mp 16215 16219 16789
intro 16790
mp 16206 2416 16791
intro 16792
gen 16793
mp 16186 16195 16794
intro 16795
dne 16796
mp 16179 2416 16797
intro 16798
gen 16799
mp 16079 16170 16800
intro 16801
dne 16802
mp 16076 2416 16803
intro 16804
gen 16805
mp 440 2416 16806
intro 16807
dne 16808
intro 16809
intro 16810
intro 16811
intro 16812
gen 16813
gen 16814
gen 16815
gen 16816
mp 1259 16066 16817
intro 16818
* 553 69
= 16820 1
* 117 83
* 117 69
* 132 16823
= 16824 1
* 117 14497
* 151 153
= 1 16827
spec 16429 70 16430
refl 1217
law 16830
subst 16828 1217 16826 16829 16831
= 16824 333
= 16823 1
* 17 153
= 1 16835
= 16835 1
= 16835 70
refl 14497
law 16839
subst 16838 70 7798 15636 16840
subst 16837 16009 15876 16030 16841
subst 16836 14497 15876 16842 16840
* 17 64
= 16399 1
* 1 69
= 16408 59
refl 16846
law 16848
subst 16847 69 2585 7539 16849
* 7798 5
spec 15630 5 15631
* 70 5
= 16420 7798
refl 16853
law 16855
subst 16854 70 7798 15636 16856
= 1 16420
spec 7450 5 15641
subst 16858 16853 16844 16859 16856
subst 16845 16853 16851 16857 16860
subst 16845 16851 16846 16852 16861
subst 16845 16846 15876 16850 16862
= 16823 258
refl 83
law 16865
subst 16864 59 64 15611 16866
subst 16834 16844 15876 16863 16867
subst 16834 15876 14497 16843 16868
refl 16822
law 16870
subst 16833 83 14497 16869 16871
subst 16825 16826 1217 16832 16872
spec 14897 59 14900
subst 16821 16822 1217 16873 16874
gen 16875
gen 16876
gen 16877
gen 16878
mp 1222 16819 16879
intro 16880
spec 363 1 2416
mp 362 16882 2416
* 17 15517
s 16884
= 1715 16885
imp 16886 89
all 16887
imp 16888 89
s 59
* 6 16890
= 16891 1209
spec 16887 16890 2416
s 64
* 198 16894
* 1 1
* 1 16896
s 16897
= 16895 16898
subst 432 5 198 2416 9458
* 6 5
s 16901
* 10767 16902
= 16903 1
+ 16896 16897
+ 16896 16905
+ 16896 16906
+ 1 16907
+ 1 16908
+ 1 16909
+ 51 16910
+ 51 16911
* 198 198
* 198 16913
s 16914
* 6 6
* 6 16916
s 16917
= 1 16918
= 16918 1
+ 16911 51
+ 1207 1208
+ 1207 16922
+ 1207 16923
+ 5 16924
+ 5 16925
+ 5 16926
+ 51 16927
+ 16928 51
= 16929 1
+ 16910 51
+ 51 16931
+ 16927 51
+ 51 16933
= 16934 358
= 16933 1
+ 51 16909
+ 1 16937
spec 15024 16909 15026
+ 16909 51
+ 1 16940
+ 16926 51
+ 5 16942
= 16943 8
= 16942 1
+ 51 16908
+ 1 16946
spec 15024 16908 15026
+ 16908 51
+ 1 16949
+ 16925 51
+ 5 16951
= 16952 8
= 16951 1
+ 51 16907
+ 1 16955
spec 15024 16907 15026
+ 16907 51
+ 1 16958
+ 16924 51
+ 5 16960
= 16961 8
= 16960 1
+ 51 16906
+ 16896 16964
+ 1207 358
+ 1207 1
+ 51 16967
= 16966 16968
+ 15517 8
+ 15517 1
+ 5 16971
= 16970 16972
all 16973
spec 34 16896 2416
spec 16974 51 16975
spec 16969 16906 16976
+ 16906 51
+ 16896 16978
+ 16923 51
+ 1207 16980
= 16981 16967
= 16980 1
+ 51 16905
+ 16896 16984
spec 16969 16905 16976
+ 16905 51
+ 16896 16987
+ 16922 51
+ 1207 16989
= 16990 16967
= 16989 1
+ 51 16897
+ 16896 16993
spec 16969 16897 16976
+ 16897 51
+ 16896 16996
+ 1208 51
+ 1207 16998
= 16999 16967
+ 1208 1
+ 1 1208
= 17001 17002
spec 15 16897 2416
spec 17003 51 17004
refl 16997
law 17006
subst 17000 16996 16993 17005 17007
+ 16922 1
+ 1207 17001
= 17009 17010
+ 15517 5
+ 17012 1
= 17013 16970
all 17014
spec 23 16896 2416
spec 17015 16897 17016
spec 17011 51 17017
subst 16992 16997 16994 17008 17018
subst 16992 16994 16984 16995 17019
refl 16988
law 17021
subst 16991 16987 16984 17020 17022
+ 16923 1
+ 1207 17009
= 17024 17025
spec 17015 16905 17016
spec 17026 51 17027
subst 16983 16988 16985 17023 17028
subst 16983 16985 16964 16986 17029
refl 16979
law 17031
subst 16982 16978 16964 17030 17032
+ 16924 1
+ 1207 17024
= 17034 17035
spec 17015 16906 17016
spec 17036 51 17037
subst 16963 16979 16965 17033 17038
subst 16963 16965 16955 16977 17039
refl 16959
law 17041
subst 16962 16958 16955 17040 17042
+ 16925 1
+ 5 17034
= 17044 17045
spec 22 16907 13502
spec 17046 51 17047
subst 16954 16959 16956 17043 17048
subst 16954 16956 16946 16957 17049
refl 16950
law 17051
subst 16953 16949 16946 17050 17052
+ 16926 1
+ 5 17044
= 17054 17055
spec 22 16908 13502
spec 17056 51 17057
subst 16945 16950 16947 17053 17058
subst 16945 16947 16937 16948 17059
refl 16941
law 17061
subst 16944 16940 16937 17060 17062
+ 16927 1
+ 5 17054
= 17064 17065
spec 22 16909 13502
spec 17066 51 17067
subst 16936 16941 16938 17063 17068
subst 16936 16938 16911 16939 17069
refl 16932
law 17071
subst 16935 16931 16911 17070 17072
+ 16928 1
+ 51 17064
= 17074 17075
spec 15566 16910 15567
spec 17076 51 17077
subst 16930 16932 16912 17073 17078
s 16911
= 1 16929
+ 16911 0
s 17082
+ 16928 0
s 17084
= 17085 198
add0 16911
law 17087
refl 17083
law 17089
subst 17086 17082 16911 17088 17090
addS 16911 0
law 17092
subst 16930 17083 17080 17091 17093
refl 16921
law 17095
subst 17081 16921 17080 17094 17096
= 16918 198
= 16917 1
+ 1 16896
+ 1 17100
+ 51 17101
* 358 17102
+ 5 1207
+ 5 17104
+ 51 17105
* 13720 17106
= 17107 1
+ 1 16906
+ 17102 17109
+ 5 16923
+ 17106 17111
= 17112 1
+ 17101 17109
+ 51 17114
+ 17105 17111
+ 51 17116
= 17117 358
= 17116 1
+ 17100 17109
+ 1 17120
+ 17104 17111
+ 5 17122
= 17123 8
= 17122 1
+ 16896 17109
+ 1 17126
+ 1207 17111
+ 5 17128
= 17129 8
+ 1207 8
+ 5 16967
= 17131 17132
spec 16974 1 16975
spec 17133 16906 17134
refl 17127
law 17136
subst 17130 17126 16908 17135 17137
+ 17104 1
= 17139 17132
spec 22 16896 13502
spec 17140 17109 17141
subst 17125 17127 16909 17138 17142
refl 17121
law 17144
subst 17124 17120 16909 17143 17145
+ 17105 1
+ 5 17139
= 17147 17148
spec 22 17100 13502
spec 17149 17109 17150
subst 17119 17121 16910 17146 17151
refl 17115
law 17153
subst 17118 17114 16910 17152 17154
+ 17106 1
+ 51 17147
= 17156 17157
spec 15566 17101 15567
spec 17158 17109 17159
subst 17113 17115 16911 17155 17160
* 51 17102
* 1 17102
+ 17162 17163
* 51 17106
* 5 17106
+ 17165 17166
= 17167 1
+ 17102 17163
+ 17106 17166
= 17170 17156
= 17166 1
* 1 17101
+ 52 17173
* 5 17105
+ 13553 17175
= 17176 1
+ 1 17173
+ 5 17175
= 17179 8
= 17175 1
* 1 17100
+ 16896 17182
* 5 17104
+ 1207 17184
= 17185 16967
* 5 8
+ 1207 59
= 17187 17188
spec 73 1 13607
spec 17189 16896 17190
refl 17183
law 17192
subst 17186 17182 16905 17191 17193
spec 17189 17100 17190
subst 17181 17183 16906 17194 17195
refl 17178
law 17197
subst 17180 17173 16906 17196 17198
+ 1 17175
= 17176 17200
refl 17174
law 17202
subst 17201 52 1 13615 17203
subst 17177 17178 17109 17199 17204
spec 13622 17101 13623
subst 17172 17174 17109 17205 17206
refl 17169
law 17208
subst 17171 17163 17109 17207 17209
+ 1 17166
= 17167 17211
= 17165 1
* 51 17101
+ 15681 17214
* 51 17105
+ 15681 17216
= 17217 1
+ 51 17214
+ 51 17216
= 17220 358
= 17216 1
* 51 17100
+ 55 17223
* 51 17104
+ 931 17225
= 17226 1
+ 1 17223
+ 5 17225
= 17229 8
= 17225 1
* 51 16896
+ 55 17232
* 51 1207
+ 931 17234
= 17235 1
+ 1 17232
+ 5 17234
= 17238 8
spec 56 16896 2416
refl 17237
law 17241
subst 17239 17232 16896 17240 17242
+ 1 17234
= 17235 17244
refl 17233
law 17246
subst 17245 55 1 14113 17247
subst 17236 17237 17100 17243 17248
spec 14992 1 14993
spec 14991 16896 17250
subst 17231 17233 17100 17249 17251
refl 17228
law 17253
subst 17230 17223 17100 17252 17254
+ 1 17225
= 17226 17256
refl 17224
law 17258
subst 17257 55 1 14113 17259
subst 17227 17228 17101 17255 17260
spec 14991 17100 17250
subst 17222 17224 17101 17261 17262
refl 17219
law 17264
subst 17221 17214 17101 17263 17265
+ 1 17216
= 17217 17267
refl 17215
law 17269
subst 17268 15681 51 15696 17270
subst 17218 17219 17102 17266 17271
spec 15703 17101 15704
subst 17213 17215 17102 17272 17273
refl 17164
law 17275
subst 17212 17162 17102 17274 17276
subst 17168 17169 17110 17210 17277
spec 13724 1 13725
spec 13723 17102 17279
subst 17108 17164 17110 17278 17280
subst 17108 17110 16911 17161 17281
* 358 16913
* 13720 16916
= 17284 13721
= 16916 1
* 358 358
* 13720 13720
= 17288 1
+ 358 17100
spec 15565 17100 16139
* 1 358
+ 15701 17292
* 51 13720
* 5 13720
+ 17294 17295
= 17296 1
+ 358 17292
+ 13720 17295
= 17299 15564
= 17295 1
+ 52 16896
+ 13553 1207
+ 1 1207
= 17303 17304
refl 17302
law 17306
subst 17305 52 1 13615 17307
spec 13622 1 13623
subst 17301 17302 17100 17308 17309
refl 17298
law 17311
subst 17300 17292 17100 17310 17312
+ 1 17295
= 17296 17314
= 17294 1
+ 15681 931
= 17317 1
+ 51 55
+ 51 931
= 17320 358
refl 17319
law 17322
subst 17321 55 1 14113 17323
+ 1 931
= 17317 17325
refl 15702
law 17327
subst 17326 15681 51 15696 17328
subst 17318 17319 358 17324 17329
spec 15703 1 15704
subst 17316 15702 358 17330 17331
refl 17293
law 17333
subst 17315 15701 358 17332 17334
subst 17297 17298 17290 17313 17335
spec 13723 358 17279
subst 17289 17293 17290 17336 17337
subst 17289 17290 17102 17291 17338
* 358 198
* 13720 6
= 17341 13721
refl 17340
law 17343
subst 17342 198 358 16159 17344
* 1 6
= 16916 17346
refl 16913
law 17348
subst 17347 198 358 16159 17349
subst 17286 17340 17287 17345 17350
subst 17286 17287 17102 17339 17351
refl 17283
law 17353
subst 17285 16913 17102 17352 17354
* 1 16916
= 16917 17356
refl 16914
law 17358
subst 17357 198 358 16159 17359
subst 17099 17283 17103 17355 17360
subst 17099 17103 16911 17282 17361
refl 16915
law 17363
subst 17098 16914 16911 17362 17364
subst 16920 17080 16921 17097 17365
subst 16920 16921 16912 17079 17366
subst 16919 16915 16912 17367 17364
+ 51 358
+ 51 17100
* 17369 17370
+ 51 13720
+ 51 17104
* 17372 17373
= 17374 1
+ 1 17109
+ 51 17376
+ 17370 17377
+ 5 17111
+ 51 17379
+ 17373 17380
= 17381 1
+ 17100 17377
+ 51 17383
+ 17104 17380
+ 51 17385
= 17386 358
= 17385 1
+ 16896 17377
+ 1 17389
+ 1207 17380
+ 5 17391
= 17392 8
= 17391 1
+ 16896 17376
+ 51 17395
+ 1207 17379
+ 51 17397
= 17398 358
= 17397 1
spec 17133 17109 17134
subst 17400 17127 16909 17138 17401
refl 17396
law 17403
subst 17399 17395 16909 17402 17404
spec 16969 17376 16976
subst 17394 17396 16937 17405 17406
refl 17390
law 17408
subst 17393 17389 16937 17407 17409
spec 17140 17377 17141
subst 17388 17390 16938 17410 17411
subst 17388 16938 16911 16939 17412
refl 17384
law 17414
subst 17387 17383 16911 17413 17415
+ 17373 1
+ 51 17139
= 17417 17418
spec 15566 17100 15567
spec 17419 17377 17420
subst 17382 17384 16912 17416 17421
* 51 17370
* 358 17370
+ 17423 17424
* 51 17373
* 13720 17373
+ 17426 17427
= 17428 1
+ 17370 17424
+ 17373 17427
= 17431 17417
= 17427 1
+ 1 16905
+ 17370 17434
+ 5 16922
+ 17373 17436
= 17437 1
+ 17100 17434
+ 51 17439
+ 17104 17436
+ 51 17441
= 17442 358
= 17441 1
+ 16896 17434
+ 1 17445
+ 1207 17436
+ 5 17447
= 17448 8
spec 17133 16905 17134
refl 17446
law 17451
subst 17449 17445 17109 17450 17452
spec 17140 17434 17141
subst 17444 17446 17376 17453 17454
refl 17440
law 17456
subst 17443 17439 17376 17455 17457
spec 17419 17434 17420
subst 17438 17440 17377 17458 17459
* 1 17370
+ 17423 17461
* 5 17373
+ 17426 17463
= 17464 1
+ 17370 17461
+ 17373 17463
= 17467 17417
= 17463 1
+ 52 17182
+ 13553 17184
= 17471 1
+ 1 17182
+ 5 17184
= 17474 8
refl 17473
law 17476
subst 17475 17182 16905 17191 17477
+ 1 17184
= 17471 17479
refl 17470
law 17481
subst 17480 52 1 13615 17482
subst 17472 17473 17434 17478 17483
spec 13622 17100 13623
subst 17469 17470 17434 17484 17485
refl 17466
law 17487
subst 17468 17461 17434 17486 17488
+ 1 17463
= 17464 17490
= 17426 1
+ 15681 17223
+ 15681 17225
= 17494 1
+ 51 17223
+ 51 17225
= 17497 358
refl 17496
law 17499
subst 17498 17223 17100 17252 17500
= 17494 17256
refl 17493
law 17503
subst 17502 15681 51 15696 17504
subst 17495 17496 17370 17501 17505
spec 15703 17100 15704
subst 17492 17493 17370 17506 17507
refl 17462
law 17509
subst 17491 17423 17370 17508 17510
subst 17465 17466 17435 17489 17511
spec 13723 17370 17279
subst 17433 17462 17435 17512 17513
subst 17433 17435 17377 17460 17514
refl 17430
law 17516
subst 17432 17424 17377 17515 17517
+ 1 17427
= 17428 17519
refl 17425
law 17521
subst 17520 17423 17370 17508 17522
subst 17429 17430 17378 17518 17523
* 17372 1
+ 55 13721
= 17525 17526
spec 13724 358 13725
spec 17527 17370 17528
subst 17375 17425 17378 17524 17529
subst 17375 17378 16912 17422 17530
* 198 1
s 17532
* 17369 17533
* 17372 16902
= 17535 17525
= 16902 1
+ 17100 51
+ 17104 51
= 17539 1
+ 51 16896
+ 1 17541
spec 15024 16896 15026
+ 16896 51
+ 1 17544
+ 1207 51
+ 5 17546
= 17547 8
= 16967 17304
spec 15 16896 2416
spec 17549 51 17550
refl 17545
law 17552
subst 17548 17544 17541 17551 17553
spec 17140 51 17141
subst 17540 17545 17542 17554 17555
subst 17540 17542 17370 17543 17556
s 17100
= 1 17539
+ 17100 0
s 17560
+ 17104 0
s 17562
= 17563 198
add0 17100
law 17565
refl 17561
law 17567
subst 17564 17560 17100 17566 17568
addS 17100 0
law 17570
subst 17540 17561 17558 17569 17571
refl 17538
law 17573
subst 17559 17538 17558 17572 17574
= 16902 198
= 16901 1
* 358 1
* 13720 5
= 17579 1
+ 55 16896
+ 931 1207
= 17582 17304
refl 17581
law 17584
subst 17583 55 1 14113 17585
spec 13723 1 17279
subst 17580 17581 17100 17586 17587
= 16901 64
refl 17532
law 17590
subst 17589 198 358 16159 17591
subst 17577 17578 17100 17588 17592
refl 17533
law 17594
subst 17576 17532 17100 17593 17595
subst 17537 17558 17538 17575 17596
subst 17537 17538 17370 17557 17597
refl 17534
law 17599
subst 17536 17533 17370 17598 17600
* 1 16902
= 16903 17602
s 198
= 10767 1
+ 358 51
+ 13720 51
= 17607 1
+ 51 16143
+ 51 16112
= 17610 358
refl 17609
law 17612
subst 17611 16143 358 16145 17613
spec 15565 51 16139
subst 17608 17609 17369 17614 17615
s 358
= 1 17607
+ 358 0
s 17619
+ 13720 0
s 17621
= 17622 198
add0 358
law 17624
refl 17620
law 17626
subst 17623 17619 358 17625 17627
addS 358 0
law 17629
subst 17608 17620 17617 17628 17630
refl 17606
law 17632
subst 17618 17606 17617 17631 17633
= 10767 198
refl 17604
law 17636
subst 17635 198 358 16159 17637
subst 17605 17617 17606 17634 17638
subst 17605 17606 17369 17616 17639
* 17604 17533
refl 17641
law 17642
subst 17603 17604 17369 17640 17643
subst 16904 17534 17371 17601 17644
subst 16904 17371 16912 17531 17645
subst 16904 16912 16915 17368 17646
subst 16899 198 5 16900 17647
mp 16892 16893 17648
intro 17649
mp 16889 2416 17650
intro 17651
gen 17652
mp 201 16883 17653
intro 17654
dne 17655
intro 17656
gen 17657
mp 1215 16881 17658
intro 17659
imp 1195 89
all 17661
= 12500 17
imp 17663 89
all 17664
imp 17665 89
imp 17666 89
imp 1436 17667
imp 17668 89
imp 17669 89
all 17670
imp 17671 89
* 198 5
spec 387 17673 2416
spec 17672 17 17674
imp 1444 89
all 17676
imp 17677 89
spec 17676 1 2416
imp 12507 1444
* 1239 1
+ 17681 5
= 17682 748
imp 17683 89
all 17684
imp 17685 89
imp 17686 89
imp 10240 17687
imp 17688 89
imp 17689 10249
all 17690
= 1188 1364
imp 17692 89
all 17693
imp 17694 89
imp 17695 89
imp 956 17696
imp 17697 89
= 1364 958
imp 17699 89
all 17700
imp 17701 89
imp 17702 89
imp 956 17703
imp 17704 89
imp 17698 17705
all 17706
all 17707
spec 1199 117 2416
spec 17708 17 17709
spec 17691 5 17710
spec 17680 1 17711
mp 1195 17712 2416
mp 965 17679 17713
intro 17714
mp 17678 2416 17715
intro 17716
gen 17717
mp 17662 17675 17718
intro 17719
dne 17720
gen 17721
gen 17722
gen 17723
mp 1206 17660 17724
intro 17725
mp 1194 2416 12646
intro 17727
dne 17728
mp 956 2416 17729
mp 1192 2416 2416
intro 17731
intro 17732
mp 1194 2416 17733
intro 17734
dne 17735
spec 1318 1 2416
= 1 12659
subst 17738 1188 132 2416 12667
subst 8854 1188 958 12668 17739
mp 959 17737 17740
intro 17741
mp 1320 2416 17742
intro 17743
gen 17744
mp 1191 17736 17745
intro 17746
dne 17747
mp 962 17730 17748
intro 17749
intro 17750
gen 17751
gen 17752
gen 17753
gen 17754
mp 1200 17726 17755
intro 17756
= 8 370
imp 17758 89
all 17759
imp 17760 89
imp 17761 1172
imp 362 17762
all 17763
imp 17764 1176
imp 17765 89
imp 17766 89
imp 362 17767
imp 17768 89
imp 17769 89
all 17770
imp 17771 89
imp 1184 17772
all 17773
imp 255 1172
imp 362 17775
all 17776
imp 17777 205
imp 17778 89
imp 17779 89
imp 362 17780
imp 17781 89
imp 17782 89
all 17783
imp 17784 89
ind 1184
= 59 173
imp 17787 89
all 17788
imp 17789 89
imp 255 17790
imp 362 17791
all 17792
imp 107 89
imp 17793 17794
imp 17795 89
imp 17796 89
imp 368 17797
imp 17798 89
spec 17783 198 2416
mp 368 2416 16081
= 358 0
imp 17802 89
all 17803
imp 17804 89
spec 186 0 2416
imp 113 362
imp 437 17807
all 17808
spec 130 51 2416
spec 17809 1 17810
spec 17808 0 17811
mp 362 17812 2416
mp 255 17813 2416
mp 17805 17806 17814
intro 17815
dne 17816
intro 17817
intro 17818
gen 17819
mp 17793 2416 17820
mp 107 17821 12482
intro 17822
mp 17796 17801 17823
intro 17824
mp 17799 17800 17825
intro 17826
mp 17785 17786 17827
= 8 526
imp 17829 89
all 17830
imp 17831 89
imp 17832 1172
imp 362 17833
all 17834
imp 1455 89
imp 17835 17836
imp 17837 89
imp 17838 89
imp 362 17839
imp 17840 89
imp 17841 89
all 17842
imp 17843 89
* 5 173
= 358 17845
imp 17846 89
all 17847
imp 17848 89
* 17 370
= 59 17850
imp 17851 89
all 17852
imp 17853 89
imp 17761 17854
imp 362 17855
all 17856
= 118 17845
imp 17858 89
all 17859
imp 17860 89
imp 17861 89
imp 17857 17862
imp 17863 89
imp 17864 89
imp 17849 17865
imp 17866 89
spec 17842 17346 2416
= 358 173
imp 17869 89
all 17870
imp 17871 89
spec 1155 1 2416
spec 1154 6 17873
mp 362 17874 2416
spec 368 5 2416
mp 17872 17875 17876
mp 17849 2416 17877
= 1 173
imp 17879 89
= 70 153
imp 17881 89
all 17882
imp 17883 89
imp 808 17884
spec 1163 1 2416
spec 1162 5 17886
spec 17885 173 17887
imp 1230 1274
imp 362 17889
spec 17890 1 2416
mp 362 17891 2416
spec 459 17 15399
spec 214 173 15397
mp 17761 17894 2416
mp 17880 17895 2416
mp 374 17893 17896
mp 1168 17892 17897
mp 1172 17888 17898
mp 17854 2416 17899
intro 17900
= 64 17845
spec 17852 5 2416
= 7798 17850
subst 463 1 173 2416 2593
* 1 370
= 375 17906
spec 66 173 2416
spec 17907 5 17908
subst 17904 173 1 17905 17909
mp 17902 17903 17910
intro 17911
mp 17854 2416 17912
intro 17913
mp 17880 17901 17914
intro 17915
dne 17916
intro 17917
intro 17918
gen 17919
mp 17857 2416 17920
= 8 17845
imp 17922 89
all 17923
imp 17924 89
spec 11622 1 11623
spec 13031 17346 17926
mp 126 17927 2416
spec 611 1 2416
spec 610 6 17929
mp 17872 17930 17876
mp 17925 17928 17931
mp 17861 17921 17932
intro 17933
mp 17864 17878 17934
intro 17935
mp 17867 17868 17936
intro 17937
intro 17938
mp 126 2416 2416
intro 17940
intro 17941
mp 1177 2416 17942
intro 17943
dne 17944
mp 126 17939 17945
intro 17946
mp 1175 2416 2416
intro 17948
intro 17949
mp 1177 2416 17950
intro 17951
dne 17952
mp 1175 17947 17953
intro 17954
mp 1178 2416 2416
intro 17956
intro 17957
mp 1180 2416 17958
intro 17959
dne 17960
mp 1178 17955 17961
intro 17962
mp 1180 2416 11793
intro 17964
dne 17965
mp 362 17963 17966
intro 17967
mp 1181 17968 2416
mp 17844 2416 17969
intro 17970
gen 17971
mp 1183 2416 17972
intro 17973
dne 17974
intro 17975
gen 17976
mp 17774 17828 17977
gen 17978
mp 1186 17757 17979
intro 17980
= 333 495
imp 17982 89
all 17983
imp 17984 89
* 117 64
= 17986 69
spec 17983 64 2416
* 132 2585
= 17989 1
* 258 5
* 331 17
= 17992 7798
refl 17991
law 17994
subst 17993 258 17 2416 17995
= 1 17992
spec 14898 1 14899
spec 7437 5 17998
subst 17997 17991 17986 17999 17995
subst 17990 17991 69 17996 18000
mp 17987 17988 18001
intro 18002
mp 17985 2416 18003
intro 18004
gen 18005
mp 261 2416 18006
intro 18007
dne 18008
intro 18009
gen 18010
gen 18011
gen 18012
mp 1164 17981 18013
intro 18014
+ 15681 1
= 18016 69
imp 18017 89
all 18018
imp 18019 89
= 358 15681
imp 18021 89
all 18022
imp 18023 89
= 18016 5
imp 18025 89
all 18026
imp 18027 89
imp 18028 362
imp 18024 18029
spec 17809 15681 17810
spec 18030 59 18031
= 51 15681
= 51 1
imp 18034 362
spec 115 51 2416
spec 18035 15681 18036
= 1 15681
refl 15681
law 18039
subst 18038 15681 51 15696 18040
mp 18033 18037 18041
mp 18024 18032 18042
= 18016 153
imp 18044 89
all 18045
imp 18046 89
imp 362 18047
imp 413 18048
= 13093 331
imp 18050 89
all 18051
imp 18052 89
imp 113 18053
imp 1226 18054
all 18055
spec 13108 5 13109
spec 18056 51 18057
spec 18049 1 18058
mp 437 18059 2416
mp 362 18060 2416
mp 18020 18043 18061
intro 18062
intro 18063
gen 18064
gen 18065
mp 1156 18015 18066
intro 18067
= 51 938
imp 18069 89
all 18070
imp 18071 89
imp 18072 89
imp 936 18073
imp 18074 89
= 51 958
imp 18076 89
all 18077
imp 18078 89
imp 18079 89
imp 956 18080
imp 18081 89
= 51 977
imp 18083 89
all 18084
imp 18085 89
imp 18086 89
imp 975 18087
imp 18088 89
imp 18082 18089
imp 1133 18090
all 18091
all 18092
imp 18075 89
imp 18093 18094
imp 18095 89
imp 18096 89
imp 18075 18097
imp 18098 89
imp 18099 89
all 18100
imp 18101 89
spec 1146 51 2416
s 15681
= 930 18104
imp 18105 89
all 18106
imp 18107 89
* 1 18104
+ 18109 51
= 51 18110
imp 18111 89
all 18112
imp 18113 89
imp 18114 89
imp 18108 18115
imp 18116 89
* 173 51
s 18118
= 7 18119
imp 18120 89
all 18121
imp 18122 89
* 1 18119
+ 18124 5
= 51 18125
imp 18126 89
all 18127
imp 18128 89
imp 18129 89
imp 18123 18130
imp 18131 89
* 969 51
s 18133
= 968 18134
imp 18135 89
all 18136
imp 18137 89
* 1 18134
+ 18139 966
= 51 18140
imp 18141 89
all 18142
imp 18143 89
imp 18144 89
imp 18138 18145
imp 18146 89
imp 18132 18147
imp 1133 18148
all 18149
all 18150
imp 18117 89
imp 18151 18152
imp 18153 89
imp 18154 89
imp 18117 18155
imp 18156 89
spec 18100 51 2416
+ 241 0
= 18159 18104
spec 18106 0 2416
= 18159 1
+ 51 51
= 1 18104
= 18104 1
= 1 18163
= 18163 1
+ 51 0
s 18168
= 18169 198
add0 51
law 18171
refl 18169
law 18173
subst 18170 18168 51 18172 18174
addS 51 0
law 18176
subst 18167 18169 241 18175 18177
refl 18163
law 18179
subst 18166 18163 241 18178 18180
= 18104 198
refl 18104
law 18183
subst 18182 15681 51 15696 18184
subst 18165 241 18163 18181 18185
subst 18164 18104 18163 18186 18184
+ 18163 0
add0 18163
law 18189
= 18159 5177
refl 18159
law 18192
subst 18191 241 18163 18181 18193
subst 18162 18188 18163 18190 18194
subst 18162 18163 18104 18187 18195
mp 18160 18161 18196
intro 18197
mp 18108 2416 18198
* 0 18104
+ 18200 51
= 51 18201
spec 18112 0 2416
= 1 18201
= 18201 1
+ 0 51
spec 3 51 2416
= 18201 16143
= 18200 1
* 0 18163
spec 49 18163 2416
= 18200 48
refl 18200
law 18213
subst 18212 18104 18163 18186 18214
subst 18209 18210 0 18211 18215
refl 18201
law 18217
subst 18208 18200 0 18216 18218
subst 18205 18206 51 18207 18219
subst 18204 18201 51 18220 18218
mp 18202 18203 18221
intro 18222
mp 18114 18199 18223
intro 18224
mp 18117 2416 18225
mp 18151 2416 11892
mp 18117 18227 18225
intro 18228
mp 18154 18226 18229
intro 18230
mp 18157 18158 18231
intro 18232
mp 18102 18103 18233
intro 18234
mp 1148 18068 18235
intro 18236
imp 209 89
spec 524 1 2416
spec 523 5 18239
mp 18238 18240 2416
mp 191 2416 18241
intro 18242
dne 18243
intro 18244
gen 18245
gen 18246
mp 1129 18237 18247
intro 18248
mp 923 2416 2416
intro 18250
intro 18251
mp 1119 2416 18252
intro 18253
dne 18254
mp 922 18255 2416
intro 18256
intro 18257
gen 18258
gen 18259
gen 18260
mp 1125 18249 18261
intro 18262
+ 132 863
= 18264 865
imp 18265 89
all 18266
imp 18267 89
imp 18268 89
all 18269
imp 18270 89
= 117 236
imp 18272 89
all 18273
imp 18274 89
imp 18275 240
imp 240 18275
imp 18277 89
imp 18276 18278
imp 18279 89
imp 18271 18280
imp 18280 18271
imp 18282 89
imp 18281 18283
imp 18284 89
spec 887 5 2416
spec 18285 1 18286
mp 882 2416 2416
intro 18288
intro 18289
mp 885 18287 18290
intro 18291
dne 18292
+ 638 863
+ 17 17
+ 18295 242
= 18294 18296
imp 18297 89
all 18298
imp 18299 89
imp 18300 89
all 18301
imp 18302 89
+ 138 863
+ 638 242
= 18304 18305
imp 18306 89
all 18307
imp 18308 89
imp 18309 89
all 18310
imp 18311 89
+ 117 242
= 18264 18313
imp 18314 89
all 18315
imp 18316 89
imp 18317 89
all 18318
imp 18319 89
imp 18312 18320
+ 11301 863
= 18322 18305
imp 18323 89
all 18324
imp 18325 89
imp 18326 89
all 18327
imp 18328 89
+ 297 863
= 18330 18313
imp 18331 89
all 18332
imp 18333 89
imp 18334 89
all 18335
imp 18336 89
imp 18329 18337
all 18338
all 18321
all 18340
spec 901 241 2416
spec 18341 5 18342
spec 18339 1 18343
spec 18321 1 18344
+ 0 863
= 18346 18296
imp 18347 89
all 18348
imp 18349 89
imp 18350 89
all 18351
imp 18352 89
+ 0 242
= 18294 18354
imp 18355 89
all 18356
imp 18357 89
imp 18358 89
all 18359
imp 18360 89
+ 132 117
+ 18362 863
= 18363 18354
imp 18364 89
all 18365
imp 18366 89
imp 18367 89
all 18368
imp 18369 89
= 18346 865
imp 18371 89
all 18372
imp 18373 89
imp 18374 89
all 18375
imp 18376 89
= 18363 865
imp 18378 89
all 18379
imp 18380 89
imp 18381 89
all 18382
imp 18383 89
imp 18377 18384
imp 18370 18385
+ 297 132
+ 18387 863
= 18388 18313
imp 18389 89
all 18390
imp 18391 89
imp 18392 89
all 18393
imp 18394 89
= 18388 865
imp 18396 89
all 18397
imp 18398 89
imp 18399 89
all 18400
imp 18401 89
imp 872 18402
imp 18395 18403
all 18404
imp 872 18271
imp 18320 18406
all 18407
all 18408
spec 329 241 2416
spec 18409 8 18410
spec 18405 0 18411
spec 18386 236 18412
= 242 18
imp 18414 89
all 18415
imp 18416 89
+ 17 863
= 18418 18354
imp 18419 89
all 18420
imp 18421 89
imp 18422 89
all 18423
imp 18424 89
imp 246 18425
spec 356 241 2416
spec 18426 8 18427
imp 911 18417
imp 18417 911
imp 18430 89
imp 18429 18431
spec 251 8 2416
mp 18429 2416 2416
intro 18434
intro 18435
mp 18432 18433 18436
intro 18437
dne 18438
mp 911 18439 2416
mp 18417 18428 18440
mp 18361 18413 18441
+ 18295 863
= 18443 18354
imp 18444 89
all 18445
imp 18446 89
imp 18447 89
all 18448
imp 18449 89
+ 117 117
+ 18451 863
= 18452 865
imp 18453 89
all 18454
imp 18455 89
imp 18456 89
all 18457
imp 18458 89
+ 18451 242
= 18418 18460
imp 18461 89
all 18462
imp 18463 89
imp 18464 89
all 18465
imp 18466 89
imp 18459 18467
= 18418 18313
imp 18469 89
all 18470
imp 18471 89
imp 18472 89
all 18473
imp 18474 89
imp 872 18475
all 18476
spec 353 241 2416
spec 18477 236 18478
spec 18468 0 18479
+ 5 5
= 242 18481
imp 18482 89
all 18483
imp 18484 89
spec 18426 236 18427
= 18481 236
imp 18487 89
all 18488
imp 18489 89
imp 18490 18485
imp 18485 18490
imp 18492 89
imp 18491 18493
spec 251 236 2416
mp 18491 2416 2416
intro 18496
intro 18497
mp 18494 18495 18498
intro 18499
dne 18500
= 236 236
spec 18488 1 2416
refl 236
law 18504
mp 18502 18503 18505
intro 18506
mp 18490 18501 18507
mp 18485 18486 18508
mp 18450 18480 18509
mp 18353 18442 18510
mp 18303 18345 18511
mp 872 18293 18512
intro 18513
mp 912 2416 18514
mp 18430 2416 2416
intro 18516
intro 18517
mp 18432 18433 18518
intro 18519
dne 18520
imp 18425 246
spec 295 241 2416
spec 18522 8 18523
= 18363 18460
imp 18525 89
all 18526
imp 18527 89
imp 18528 89
all 18529
imp 18530 89
imp 18459 18384
imp 18531 18532
spec 18405 236 18411
spec 18533 0 18534
imp 18320 18312
imp 18337 18329
all 18537
all 18536
all 18539
spec 906 241 2416
spec 18540 5 18541
spec 18538 1 18542
spec 18536 1 18543
mp 883 2416 2416
intro 18545
intro 18546
mp 885 18287 18547
intro 18548
dne 18549
mp 881 18550 2416
mp 872 18544 18551
mp 18303 18535 18552
mp 18450 18553 18509
mp 18361 18524 18554
mp 18417 18521 18555
intro 18556
mp 913 18515 18557
intro 18558
gen 18559
gen 18560
mp 918 18263 18561
intro 18562
+ 928 749
+ 18362 751
= 18564 18565
imp 18566 89
all 18567
imp 18568 89
imp 18569 89
all 18570
imp 18571 89
+ 748 132
* 1364 5
+ 18573 18574
+ 18387 2500
= 18575 18576
imp 18577 89
all 18578
imp 18579 89
imp 18580 89
all 18581
imp 18582 89
* 748 17
+ 928 18584
= 18585 18565
imp 18586 89
all 18587
imp 18588 89
spec 18581 5 2416
spec 18587 1 2416
= 18585 1
+ 299 17
+ 297 18584
+ 18594 117
= 18595 1
+ 301 17
+ 132 749
+ 18598 117
= 18599 1
+ 5215 619
+ 18362 749
= 1 18602
= 18602 1
+ 619 5215
+ 117 132
+ 18606 13402
= 18607 1
+ 17 13891
+ 117 13429
+ 13402 118
= 18610 18611
spec 14248 5215 14249
spec 18612 117 18613
+ 17 13953
+ 117 13955
= 18616 118
refl 18615
law 18618
subst 18617 13953 13891 13960 18619
+ 18606 1
+ 117 133
= 18621 18622
spec 14270 117 14271
spec 18623 5215 18624
subst 18608 18615 18609 18620 18625
subst 18608 18609 18601 18614 18626
+ 18606 749
= 18628 18621
refl 620
law 18630
subst 18629 300 5215 14045 18631
= 18602 14049
spec 13958 17 13959
refl 890
law 18635
subst 18633 638 619 18634 18636
subst 18604 620 18605 18632 18637
subst 18604 18605 18601 18627 18638
subst 18603 890 18601 18639 18636
+ 13891 17
+ 13895 117
= 18642 1
+ 5215 638
+ 13402 18362
= 18645 13429
refl 18644
law 18647
subst 18646 638 619 18634 18648
+ 13895 1
+ 13402 133
= 18650 18651
spec 13475 117 13476
spec 18652 17 18653
subst 18643 18644 18601 18649 18654
= 18599 11629
= 18598 1
= 18598 133
refl 301
law 18659
subst 18658 300 5215 14045 18660
subst 18657 13953 13891 13960 18661
refl 18597
law 18663
subst 18656 301 13891 18662 18664
subst 18600 18641 18601 18655 18665
subst 18600 18601 890 18640 18666
= 18595 11629
refl 18593
law 18669
subst 18668 299 301 2416 18670
subst 18596 18597 890 18667 18671
+ 13386 617
= 1 18595
+ 13386 132
+ 18675 17
+ 13404 297
+ 18677 117
= 18678 1
+ 13386 138
+ 13404 928
= 18681 13438
spec 13734 17 13735
refl 18680
law 18684
subst 18682 138 617 18683 18685
+ 18677 1
+ 13404 11350
= 18687 18688
spec 13993 132 13994
spec 18689 17 18690
subst 18679 18680 18673 18686 18691
= 18594 1
+ 132 13386
spec 13734 13386 13735
= 18594 11350
spec 14043 5 14044
refl 299
law 18698
subst 18696 298 13386 18697 18699
subst 18693 18694 18675 18695 18700
subst 18668 299 18675 18701 18670
subst 18596 18676 18673 18692 18702
subst 18674 18593 18673 18703 18670
+ 617 13386
+ 117 297
+ 18706 13404
= 18707 1
+ 17 18675
+ 117 13438
+ 13404 118
= 18710 18711
spec 14248 13386 14249
spec 18712 132 18713
+ 17 18694
+ 297 13404
+ 117 18716
= 18717 118
refl 18715
law 18719
subst 18718 18694 18675 18695 18720
+ 18706 1
+ 117 11350
= 18722 18723
spec 14270 132 14271
spec 18724 13386 18725
subst 18708 18715 18709 18721 18726
subst 18708 18709 18673 18714 18727
+ 18706 18584
= 18729 18722
refl 618
law 18731
subst 18730 298 13386 18697 18732
+ 1 18584
= 18585 18734
refl 889
law 18736
subst 18735 138 617 18683 18737
subst 18592 618 18705 18733 18738
subst 18592 18705 18673 18728 18739
subst 18592 18673 18593 18704 18740
subst 18592 18593 890 18672 18741
mp 891 18591 18742
intro 18743
mp 18589 18590 18744
intro 18745
mp 18583 2416 18746
intro 18747
gen 18748
mp 304 2416 18749
intro 18750
dne 18751
mp 18572 2416 18752
intro 18753
gen 18754
mp 307 2416 18755
intro 18756
dne 18757
intro 18758
gen 18759
gen 18760
gen 18761
gen 18762
mp 907 18563 18763
intro 18764
+ 748 18574
+ 297 2500
= 18766 18767
imp 18768 89
all 18769
imp 18770 89
imp 18771 89
all 18772
imp 18773 89
= 18594 752
imp 18775 89
all 18776
imp 18777 89
spec 18772 5 2416
spec 18776 1 2416
+ 17 299
+ 17 301
= 18781 18782
+ 1 18594
+ 1 18598
= 18784 18785
= 18594 18598
imp 18786 18787
* 1364 117
+ 748 18789
+ 1 18790
= 18791 13
= 18790 5
imp 18792 18793
all 18794
spec 46 299 2416
spec 18795 301 18796
spec 18788 17 18797
+ 117 18594
= 18799 1
+ 117 18598
= 1 18801
= 18801 1
= 18801 118
refl 18782
law 18805
subst 18804 301 13891 18662 18806
subst 18803 18609 18601 18614 18807
subst 18802 18782 18601 18808 18806
subst 18604 18601 18782 18809 18639
subst 18592 890 18782 18810 2416
= 1 18585
subst 18812 889 18673 18740 18737
= 18799 118
refl 18781
law 18815
subst 18814 299 18675 18701 18816
subst 18800 18709 18673 18714 18817
subst 18800 18673 889 18813 18818
subst 18800 889 18782 18811 18819
mp 18783 18798 18820
mp 302 18780 18821
intro 18822
mp 18778 18779 18823
intro 18824
mp 18774 2416 18825
intro 18826
gen 18827
mp 893 2416 18828
intro 18829
dne 18830
mp 759 2416 18831
intro 18832
gen 18833
mp 896 2416 18834
intro 18835
dne 18836
intro 18837
gen 18838
gen 18839
gen 18840
gen 18841
mp 902 18765 18842
intro 18843
spec 251 1 2416
mp 248 2416 2416
intro 18846
intro 18847
mp 250 18845 18848
intro 18849
dne 18850
spec 18522 1 18523
= 864 18354
imp 18853 89
all 18854
imp 18855 89
imp 18856 89
all 18857
imp 18858 89
+ 132 242
= 864 18860
imp 18861 89
all 18862
imp 18863 89
imp 18864 89
all 18865
imp 18866 89
imp 18271 872
imp 18867 18868
spec 18409 1 18410
spec 18408 5 18870
spec 18869 0 18871
= 18418 18860
imp 18873 89
all 18874
imp 18875 89
imp 18876 89
all 18877
imp 18878 89
imp 18271 18879
spec 18477 5 18478
spec 18880 1 18881
mp 872 18882 2416
mp 18475 18872 18883
= 242 17
imp 18885 89
all 18886
imp 18887 89
spec 18426 5 18427
imp 876 18888
imp 18888 876
imp 18891 89
imp 18890 18892
spec 251 5 2416
mp 18890 2416 2416
intro 18895
intro 18896
mp 18893 18894 18897
intro 18898
dne 18899
mp 876 18900 2416
mp 18888 18889 18901
mp 18859 18884 18902
mp 18425 18852 18903
mp 246 18851 18904
intro 18905
mp 877 2416 18906
mp 18891 2416 2416
intro 18908
intro 18909
mp 18893 18894 18910
intro 18911
dne 18912
spec 18522 5 18523
= 18330 865
imp 18915 89
all 18916
imp 18917 89
imp 18918 89
all 18919
imp 18920 89
imp 872 18921
imp 18337 18922
all 18923
spec 18409 5 18410
spec 18924 1 18925
spec 18407 0 18926
spec 18477 1 18478
spec 18476 5 18928
mp 18475 18929 18883
mp 872 18927 18930
spec 18426 1 18427
mp 247 2416 2416
intro 18933
intro 18934
mp 250 18845 18935
intro 18936
dne 18937
mp 240 18938 2416
mp 246 18932 18939
mp 18425 18931 18940
mp 18859 18914 18941
mp 18888 18913 18942
intro 18943
mp 878 18907 18944
intro 18945
intro 18946
mp 882 2416 18947
imp 876 89
+ 51 863
= 18950 865
imp 18951 89
all 18952
imp 18953 89
imp 18954 89
all 18955
imp 18956 89
+ 51 242
= 864 18958
imp 18959 89
all 18960
imp 18961 89
imp 18962 89
all 18963
imp 18964 89
= 18264 18958
imp 18966 89
all 18967
imp 18968 89
imp 18969 89
all 18970
imp 18971 89
imp 18957 18271
imp 18972 18973
spec 18924 51 18925
spec 18974 1 18975
imp 462 432
= 473 117
imp 18978 89
all 18979
imp 18980 89
imp 18981 89
imp 472 18982
imp 18983 89
imp 468 18984
imp 18985 89
imp 18977 18986
imp 18987 89
imp 18988 89
all 18989
imp 838 89
all 18991
imp 18992 89
spec 457 5 2416
spec 18993 241 18994
imp 462 408
= 473 132
imp 18997 89
all 18998
imp 18999 89
imp 19000 89
imp 472 19001
imp 19002 89
imp 468 19003
imp 19004 89
imp 18996 19005
imp 19006 89
imp 19007 485
imp 18275 89
all 19008
imp 19009 19010
imp 19010 19009
imp 19012 89
imp 19011 19013
spec 861 17 2416
mp 19011 2416 2416
intro 19016
intro 19017
mp 19014 19015 19018
intro 19019
dne 19020
mp 19009 19021 2416
spec 19008 1 19022
mp 18988 19023 2416
spec 18476 17 18928
+ 297 242
= 18418 19026
imp 19027 89
all 19028
imp 19029 89
imp 19030 89
all 19031
imp 19032 89
imp 19007 19033
imp 431 2518
= 442 297
imp 19036 89
all 19037
imp 19038 89
imp 19039 89
imp 441 19040
imp 19041 89
imp 437 19042
imp 19043 89
imp 19035 19044
imp 19045 89
+ 748 258
= 281 19047
imp 19048 89
all 19049
imp 19050 89
imp 19051 89
all 19052
imp 19053 89
imp 19046 19054
all 19055
spec 604 17 2416
spec 19056 241 19057
spec 19034 1 19058
mp 18988 19059 2416
mp 18879 19025 19060
subst 18921 1 51 19024 19061
mp 18972 2416 19062
intro 19063
gen 19064
mp 18990 18995 19065
intro 19066
dne 19067
mp 18965 18976 19068
= 18418 18958
imp 19070 89
all 19071
imp 19072 89
imp 19073 89
all 19074
imp 19075 89
spec 18476 51 18928
imp 484 89
all 19078
spec 457 1 2416
spec 456 241 19080
imp 18988 485
all 19082
imp 18949 19083
imp 19083 18949
imp 19085 89
imp 19084 19086
spec 861 5 2416
mp 19084 2416 2416
intro 19089
intro 19090
mp 19087 19088 19091
intro 19092
dne 19093
imp 18275 876
imp 876 18275
imp 19096 89
imp 19095 19097
mp 19096 2416 2416
intro 19099
intro 19100
mp 19098 2416 19101
intro 19102
dne 19103
mp 876 19104 2416
mp 18275 2416 19105
intro 19106
mp 18949 19094 19107
spec 19082 1 19108
mp 484 19109 2416
imp 18988 18879
+ 297 258
= 281 19112
imp 19113 89
all 19114
imp 19115 89
imp 19116 89
all 19117
imp 19118 89
imp 838 19119
all 19120
spec 604 5 2416
spec 19121 241 19122
spec 19111 1 19123
mp 484 19124 2416
mp 18475 18929 19125
subst 18271 1 51 19110 19126
mp 18965 2416 19127
intro 19128
gen 19129
mp 19079 19081 19130
intro 19131
dne 19132
mp 19076 19077 19133
mp 18957 19069 19134
mp 872 2416 19135
intro 19136
= 18264 18354
imp 19138 89
all 19139
imp 19140 89
imp 19141 89
all 19142
imp 19143 89
imp 18377 18271
imp 19144 19145
spec 18924 0 18925
spec 19146 1 19147
mp 18859 19148 18902
spec 18476 0 18928
mp 877 2416 2416
intro 19151
intro 19152
mp 880 2416 19153
intro 19154
dne 19155
mp 876 19156 2416
mp 240 18938 19157
mp 246 18932 19158
mp 18425 19150 19159
mp 18377 19149 19160
mp 872 2416 19161
intro 19162
mp 18949 19137 19163
intro 19164
dne 19165
intro 19166
mp 883 18948 19167
intro 19168
gen 19169
gen 19170
mp 888 18844 19171
intro 19172
imp 18988 486
spec 488 5 2416
spec 19174 1 19175
mp 484 19176 2416
imp 196 18888
imp 18888 196
imp 19179 89
imp 19178 19180
= 242 117
imp 19182 89
all 19183
imp 19184 89
imp 196 19185
imp 19185 196
imp 19187 89
imp 19186 19188
imp 19189 89
imp 18988 19190
= 70 132
imp 19192 89
all 19193
imp 19194 89
imp 196 19195
imp 19195 196
imp 19197 89
imp 19196 19198
imp 19199 89
imp 838 19200
all 19201
spec 816 5 2416
spec 19202 241 19203
spec 19191 1 19204
mp 484 19205 2416
mp 19178 2416 2416
intro 19207
intro 19208
mp 19181 19206 19209
intro 19210
dne 19211
mp 196 19212 2416
mp 18888 18913 19213
mp 876 2416 19214
intro 19215
mp 197 19177 19216
intro 19217
gen 19218
intro 19219
mp 857 2416 19220
= 0 51
= 358 51
imp 19223 89
all 19224
imp 19225 89
spec 5856 51 5857
mp 19226 19227 9441
spec 19082 1 2416
mp 484 19229 2416
imp 18988 196
all 19231
imp 876 19232
imp 19232 876
imp 19234 89
imp 19233 19235
spec 852 5 2416
mp 19233 2416 2416
intro 19238
intro 19239
mp 19236 19237 19240
intro 19241
dne 19242
mp 876 19243 2416
spec 19231 1 19244
mp 484 19245 2416
subst 463 1 0 19246 2593
subst 5854 1 51 19230 19247
mp 19222 19228 19248
mp 89 2416 19249
intro 19250
gen 19251
mp 19079 19081 19252
intro 19253
dne 19254
intro 19255
intro 19256
mp 858 19221 19257
intro 19258
gen 19259
mp 862 19173 19260
intro 19261
+ 117 69
+ 0 70
= 19263 19264
imp 19265 89
all 19266
imp 19267 89
imp 19268 89
all 19269
imp 19270 89
imp 453 196
all 19272
imp 362 19273
imp 19271 19274
spec 844 1 2416
spec 843 0 19276
spec 19275 241 19277
mp 18425 19278 18940
= 18163 241
spec 466 51 2416
= 1 241
refl 241
law 19283
subst 19282 241 18163 18181 19284
mp 19280 19281 19285
intro 19286
mp 468 19279 19287
intro 19288
mp 848 2416 19289
spec 19231 1 2416
mp 484 19291 2416
subst 18271 1 0 19292 19126
mp 18859 2416 19293
intro 19294
gen 19295
mp 19079 19081 19296
intro 19297
dne 19298
mp 18425 18852 19299
mp 246 18851 19300
intro 19301
mp 849 19290 19302
intro 19303
gen 19304
mp 853 19262 19305
intro 19306
imp 494 109
imp 11815 19308
imp 317 19309
all 19310
spec 683 5 2416
spec 19311 1 19312
spec 681 17 19313
+ 297 153
= 19315 594
imp 19316 89
all 19317
imp 19318 89
imp 19319 89
all 19320
imp 19321 89
+ 748 333
= 332 19323
imp 19324 89
all 19325
imp 19326 89
imp 19327 89
all 19328
imp 19329 89
+ 748 331
= 19331 334
imp 19332 89
all 19333
imp 19334 89
imp 19335 89
all 19336
imp 19337 89
imp 19338 341
imp 19330 19339
+ 117 751
= 18598 19341
imp 19342 89
all 19343
imp 19344 89
imp 19345 89
all 19346
imp 19347 89
+ 117 749
+ 17 751
= 19349 19350
imp 19351 89
all 19352
imp 19353 89
imp 19354 89
all 19355
imp 19356 89
= 18598 19350
imp 19358 89
all 19359
imp 19360 89
imp 19361 89
all 19362
imp 19363 89
imp 19357 19364
imp 19348 19365
all 19366
all 19367
spec 329 5 2416
spec 19368 1 19369
spec 327 117 19370
spec 19340 17 19371
imp 407 2518
= 414 297
imp 19374 89
all 19375
imp 19376 89
imp 19377 89
imp 392 19378
imp 19379 89
imp 413 19380
imp 19381 89
imp 19373 19382
imp 19383 89
= 342 19323
imp 19385 89
all 19386
imp 19387 89
imp 19388 89
all 19389
imp 19390 89
imp 19384 19391
imp 431 2502
= 442 748
imp 19394 89
all 19395
imp 19396 89
imp 19397 89
imp 441 19398
imp 19399 89
imp 437 19400
imp 19401 89
imp 19393 19402
imp 19403 89
+ 1364 258
= 281 19405
imp 19406 89
all 19407
imp 19408 89
imp 19409 89
all 19410
imp 19411 89
imp 19404 19412
all 19413
spec 604 117 2416
spec 19414 5 19415
spec 19392 1 19416
mp 838 19417 2416
mp 19119 19372 19418
mp 19322 19419 2416
mp 601 19314 19420
mp 835 2416 2416
intro 19422
intro 19423
mp 837 2416 19424
intro 19425
dne 19426
imp 9729 362
imp 9467 19428
spec 17809 173 17810
spec 19429 5 19430
= 2 117
imp 19432 89
all 19433
imp 19434 89
imp 102 368
spec 180 0 2416
spec 19436 17 19437
spec 102 17 2416
mp 19435 19438 19439
mp 9463 19431 19440
mp 922 19441 2416
mp 437 19427 19442
mp 441 2416 2416
intro 19444
intro 19445
mp 833 19443 19446
intro 19447
dne 19448
mp 441 19421 19449
mp 922 19450 2416
intro 19451
gen 19452
intro 19453
intro 19454
gen 19455
gen 19456
gen 19457
mp 845 19307 19458
intro 19459
+ 132 153
= 19461 282
imp 19462 89
all 19463
imp 19464 89
imp 19465 89
all 19466
imp 19467 89
+ 0 333
= 342 19469
imp 19470 89
all 19471
imp 19472 89
imp 19473 89
all 19474
imp 19475 89
imp 19476 270
spec 295 5 2416
spec 19477 17 19478
+ 297 331
= 19480 334
imp 19481 89
all 19482
imp 19483 89
imp 19484 89
all 19485
imp 19486 89
+ 17 298
= 19488 301
imp 19489 89
all 19490
imp 19491 89
imp 19492 89
all 19493
imp 19494 89
imp 317 19495
all 19496
spec 353 5 2416
spec 19497 1 19498
spec 351 17 19499
+ 297 333
= 342 19501
imp 19502 89
all 19503
imp 19504 89
imp 19505 89
all 19506
imp 19507 89
imp 425 19508
spec 19056 5 19057
spec 19509 1 19510
mp 453 19511 2416
mp 601 19500 19512
subst 19487 1 0 2416 19513
mp 19468 19479 19514
intro 19515
mp 809 2416 19516
imp 407 196
= 414 0
imp 19519 89
all 19520
imp 19521 89
imp 19522 89
imp 392 19523
imp 19524 89
imp 413 19525
imp 19526 89
imp 19518 19527
imp 19528 89
imp 19529 89
all 19530
imp 801 89
all 19532
imp 19533 89
spec 457 0 2416
spec 19534 5 19535
imp 2093 196
+ 333 5
= 19538 0
imp 19539 89
all 19540
imp 19541 89
imp 19542 89
imp 494 19543
imp 19544 89
imp 1226 19545
imp 19546 89
imp 19537 19547
imp 19548 89
imp 19549 196
spec 803 17 2416
spec 19550 1 19551
mp 19529 19552 2416
= 19480 19469
imp 19554 89
all 19555
imp 19556 89
imp 19557 89
all 19558
imp 19559 89
imp 19560 109
imp 109 19560
imp 19562 89
imp 19561 19563
= 17 132
imp 2093 19565
+ 333 117
= 19567 297
imp 19568 89
all 19569
imp 19570 89
imp 19571 89
imp 11264 19572
imp 19573 89
imp 1226 19574
imp 19575 89
imp 19566 19576
imp 19577 89
+ 748 298
+ 0 300
= 19579 19580
imp 19581 89
all 19582
imp 19583 89
imp 19584 89
all 19585
imp 19586 89
imp 19587 569
imp 569 19587
imp 19589 89
imp 19588 19590
imp 19591 89
imp 19549 19592
imp 19578 19593
imp 712 12158
= 723 748
imp 19596 89
all 19597
imp 19598 89
imp 19599 89
imp 722 19600
imp 19601 89
imp 718 19602
imp 19603 89
imp 19595 19604
imp 19605 89
imp 712 196
= 736 0
imp 19608 89
all 19609
imp 19610 89
imp 19611 89
imp 562 19612
imp 19613 89
imp 718 19614
imp 19615 89
imp 19607 19616
imp 19617 89
+ 1364 749
+ 0 751
= 19619 19620
imp 19621 89
all 19622
imp 19623 89
imp 19624 89
all 19625
imp 19626 89
imp 19627 109
imp 109 19627
imp 19629 89
imp 19628 19630
imp 19631 89
imp 19618 19632
imp 19606 19633
all 19634
= 5 748
imp 1893 19636
+ 751 17
= 19638 1364
imp 19639 89
all 19640
imp 19641 89
imp 19642 89
imp 1502 19643
imp 19644 89
imp 12011 19645
imp 19646 89
imp 19637 19647
imp 19648 89
imp 1893 432
+ 751 5
= 19651 117
imp 19652 89
all 19653
imp 19654 89
imp 19655 89
imp 13301 19656
imp 19657 89
imp 12011 19658
imp 19659 89
imp 19650 19660
imp 19661 89
+ 1027 18574
+ 132 2500
= 19663 19664
imp 19665 89
all 19666
imp 19667 89
imp 19668 89
all 19669
imp 19670 89
imp 19671 109
imp 109 19671
imp 19673 89
imp 19672 19674
imp 19675 89
imp 19662 19676
imp 19649 19677
all 19678
all 19679
imp 2638 713
+ 2500 17
= 19682 132
imp 19683 89
all 19684
imp 19685 89
imp 19686 89
imp 1684 19687
imp 19688 89
imp 15244 19689
imp 19690 89
imp 19681 19691
imp 19692 89
imp 2638 432
= 7 1364
imp 19695 89
all 19696
imp 19697 89
+ 2500 5
= 19699 117
imp 19700 89
all 19701
imp 19702 89
imp 19703 89
imp 19698 19704
imp 19705 89
imp 15244 19706
imp 19707 89
imp 19694 19708
imp 19709 89
+ 297 7644
+ 132 3458
= 19711 19712
imp 19713 89
all 19714
imp 19715 89
imp 19716 89
all 19717
imp 19718 89
imp 19719 109
imp 109 19719
imp 19721 89
imp 19720 19722
imp 19723 89
imp 19710 19724
imp 19693 19725
all 19726
all 19727
all 19728
spec 770 17 2416
spec 19729 117 19730
spec 19680 0 19731
spec 19635 5 19732
spec 19594 1 19733
mp 784 19734 2416
mp 19529 19735 2416
mp 19561 2416 2416
intro 19737
intro 19738
mp 19564 19736 19739
intro 19740
dne 19741
= 258 132
imp 19743 89
all 19744
imp 19745 89
= 333 5
imp 19747 89
all 19748
imp 19749 89
= 19488 19580
imp 19751 89
all 19752
imp 19753 89
imp 19754 89
all 19755
imp 19756 89
imp 19750 19757
spec 356 17 2416
spec 19758 117 19759
mp 19746 19760 2416
mp 19560 19742 19761
subst 569 1 0 19553 19762
mp 431 2416 19763
intro 19764
gen 19765
mp 19531 19536 19766
intro 19767
dne 19768
intro 19769
mp 810 19517 19770
intro 19771
intro 19772
gen 19773
gen 19774
gen 19775
mp 817 19460 19776
intro 19777
imp 431 5180
+ 70 0
= 19780 0
imp 19781 89
all 19782
imp 19783 89
imp 19784 89
imp 437 19785
imp 19786 89
imp 437 19787
imp 19788 89
imp 19779 19789
imp 19790 89
= 773 0
imp 19792 89
all 19793
imp 19794 89
imp 19795 89
imp 678 19796
imp 19797 89
imp 413 19798
imp 19799 89
imp 490 19800
imp 19801 89
imp 19529 109
imp 19802 19803
imp 2093 431
+ 333 17
= 19806 0
imp 19807 89
all 19808
imp 19809 89
imp 19810 89
imp 11815 19811
imp 19812 89
imp 1226 19813
imp 19814 89
imp 19805 19815
imp 19816 89
imp 19549 109
imp 19817 19818
all 19819
all 19804
all 19821
spec 789 0 2416
spec 19822 5 19823
spec 19820 1 19824
spec 19804 0 19825
mp 801 19826 2416
mp 19779 2416 5199
mp 437 2416 2416
* 5 0
+ 19830 0
= 19831 0
spec 19782 0 2416
* 17 0
+ 19834 0
= 19835 1
+ 0 0
add0 0
law 19838
= 19835 5177
mul0 5
law 19841
refl 19831
law 19843
subst 19840 19830 0 19842 19844
subst 19836 19837 0 19839 19845
mp 19832 19833 19846
intro 19847
mp 19784 19829 19848
intro 19849
intro 19850
mp 19788 19828 19851
intro 19852
mp 19791 19827 19853
intro 19854
gen 19855
gen 19856
mp 804 19778 19857
intro 19858
imp 407 89
imp 11264 775
imp 19861 89
= 19806 297
imp 19863 89
all 19864
imp 19865 89
imp 19866 89
imp 11815 19867
imp 19868 89
imp 552 19864
imp 19870 89
imp 9317 89
imp 109 19872
+ 331 117
= 19874 297
imp 19875 89
imp 11268 19876
imp 19877 89
= 989 748
imp 19879 89
all 19880
imp 19881 89
+ 5770 132
= 19883 748
imp 19884 89
imp 19882 19885
imp 19886 89
+ 298 1
= 19888 748
imp 19889 89
imp 13301 19890
imp 19891 89
imp 2484 89
imp 37 19893
imp 19894 89
imp 19892 19895
imp 19887 19896
= 5884 1364
imp 19898 89
all 19899
imp 19900 89
+ 5773 297
= 19902 1364
imp 19903 89
imp 19901 19904
imp 19905 89
+ 749 1
= 19907 1364
imp 19908 89
imp 19698 19909
imp 19910 89
imp 8854 89
imp 568 19912
imp 19913 89
imp 19911 19914
imp 19906 19915
all 19916
+ 5776 17
= 19918 1027
imp 19919 89
imp 9711 19920
imp 19921 89
= 7 1027
imp 19923 89
all 19924
imp 19925 89
+ 18574 1
= 19927 1027
imp 19928 89
imp 19926 19929
imp 19930 89
= 132 5
imp 19932 570
imp 19933 89
imp 19931 19934
imp 19922 19935
all 19936
all 19937
* 1027 117
+ 19939 17
= 19940 990
imp 19941 89
imp 10522 19942
imp 19943 89
+ 7644 1
= 19945 990
imp 19946 89
imp 5296 19947
imp 19948 89
imp 19949 572
imp 19944 19950
all 19951
all 19952
all 19953
= 554 1019
imp 19955 89
imp 552 19956
imp 19957 89
= 563 1019
imp 19959 89
imp 562 19960
imp 19961 89
imp 19962 572
imp 19958 19963
all 19964
all 19965
all 19966
all 19967
spec 579 297 2416
spec 19968 132 19969
spec 19954 5 19970
spec 19938 117 19971
spec 19917 1 19972
spec 19897 17 19973
mp 19878 19974 2416
mp 19871 19975 2416
mp 9317 2416 2416
intro 19977
intro 19978
mp 19873 19976 19979
intro 19980
dne 19981
intro 19982
mp 552 2416 2416
mp 19863 19984 2416
intro 19985
mp 19871 19983 19986
mp 9317 2416 19987
intro 19988
gen 19989
mp 19865 2416 19990
intro 19991
dne 19992
intro 19993
mp 19866 2416 2416
intro 19995
intro 19996
mp 19868 2416 19997
intro 19998
dne 19999
mp 19866 19994 20000
intro 20001
mp 11815 2416 2416
intro 20003
intro 20004
mp 19868 2416 20005
intro 20006
dne 20007
mp 11815 20002 20008
intro 20009
= 5 132
imp 2093 20011
imp 1226 19869
imp 20013 89
imp 20012 20014
mp 20013 2416 2416
intro 20016
intro 20017
mp 20015 2416 20018
intro 20019
dne 20020
= 0 117
imp 20022 89
= 2 132
imp 20024 89
all 20025
imp 20026 89
imp 5855 362
imp 102 20028
spec 215 0 2416
spec 20029 117 20030
spec 102 117 2416
mp 20027 20031 20032
subst 196 0 117 2416 5198
mp 2093 2416 20034
intro 20035
mp 20023 20033 20036
mp 1226 20021 20037
mp 19869 20010 20038
intro 20039
mp 11264 2416 2416
mp 774 20041 2416
intro 20042
mp 19862 20040 20043
mp 37 2416 20044
intro 20045
gen 20046
mp 776 2416 20047
intro 20048
dne 20049
intro 20050
mp 777 2416 2416
intro 20052
intro 20053
mp 779 2416 20054
intro 20055
dne 20056
mp 777 20051 20057
intro 20058
mp 678 2416 2416
intro 20060
intro 20061
mp 779 2416 20062
intro 20063
dne 20064
mp 678 20059 20065
intro 20066
mp 781 2416 2416
intro 20068
intro 20069
mp 783 2416 20070
intro 20071
dne 20072
= 0 17
imp 20074 89
spec 20029 17 20030
mp 19435 20076 19439
subst 196 0 17 2416 5198
mp 407 2416 20078
intro 20079
mp 20075 20077 20080
mp 413 20073 20081
mp 780 20067 20082
mp 109 2416 20083
intro 20084
mp 409 2416 2416
intro 20086
intro 20087
mp 424 2416 20088
intro 20089
dne 20090
mp 407 20091 2416
subst 463 1 117 20092 2593
mp 772 2416 2416
intro 20094
intro 20095
mp 783 2416 20096
intro 20097
dne 20098
mp 407 20099 2416
subst 569 117 1 20093 20100
mp 109 2416 20101
intro 20102
mp 19860 20085 20103
intro 20104
dne 20105
intro 20106
intro 20107
gen 20108
gen 20109
gen 20110
gen 20111
mp 790 19859 20112
intro 20113
imp 712 89
+ 132 18574
+ 17 2500
= 20116 20117
imp 20118 89
all 20119
imp 20120 89
imp 20121 89
all 20122
imp 20123 89
= 548 748
imp 20125 89
all 20126
imp 20127 89
imp 13301 569
imp 20128 20129
imp 20124 20130
+ 117 7644
+ 17 3458
= 20132 20133
imp 20134 89
all 20135
imp 20136 89
imp 20137 89
all 20138
imp 20139 89
imp 19698 109
imp 1684 20141
imp 20140 20142
all 20143
spec 683 132 2416
spec 20144 5 20145
spec 20131 1 20146
= 750 19350
imp 20148 89
all 20149
imp 20150 89
imp 20151 89
all 20152
imp 20153 89
+ 297 751
= 19349 20155
imp 20156 89
all 20157
imp 20158 89
imp 20159 89
all 20160
imp 20161 89
+ 748 2500
= 20116 20163
imp 20164 89
all 20165
imp 20166 89
imp 20167 89
all 20168
imp 20169 89
= 18766 20117
imp 20171 89
all 20172
imp 20173 89
imp 20174 89
all 20175
imp 20176 89
imp 20177 20124
imp 20170 20178
+ 117 3458
= 19711 20180
imp 20181 89
all 20182
imp 20183 89
imp 20184 89
all 20185
imp 20186 89
= 19711 20133
imp 20188 89
all 20189
imp 20190 89
imp 20191 89
all 20192
imp 20193 89
imp 20140 20194
imp 20187 20195
all 20196
* 990 5
+ 132 20198
+ 117 3725
= 20199 20200
imp 20201 89
all 20202
imp 20203 89
imp 20204 89
all 20205
imp 20206 89
+ 117 20198
+ 17 3725
= 20208 20209
imp 20210 89
all 20211
imp 20212 89
imp 20213 89
all 20214
imp 20215 89
= 20199 20209
imp 20217 89
all 20218
imp 20219 89
imp 20220 89
all 20221
imp 20222 89
imp 20216 20223
imp 20207 20224
all 20225
all 20226
spec 329 132 2416
spec 20227 5 20228
spec 20197 117 20229
spec 20179 1 20230
imp 1893 2518
= 19651 297
imp 20233 89
all 20234
imp 20235 89
imp 20236 89
imp 13301 20237
imp 20238 89
imp 12011 20239
imp 20240 89
imp 20232 20241
imp 20242 89
+ 17 18574
= 20244 20163
imp 20245 89
all 20246
imp 20247 89
imp 20248 89
all 20249
imp 20250 89
imp 20243 20251
spec 19414 132 19415
spec 20252 5 20253
mp 734 20254 2416
mp 20162 20231 20255
+ 297 18574
= 20257 20117
imp 20258 89
all 20259
imp 20260 89
imp 20261 89
all 20262
imp 20263 89
imp 20264 20177
imp 18774 20265
+ 1364 7644
= 20267 20180
imp 20268 89
all 20269
imp 20270 89
imp 20271 89
all 20272
imp 20273 89
= 20267 20133
imp 20275 89
all 20276
imp 20277 89
imp 20278 89
all 20279
imp 20280 89
imp 20140 20281
imp 20274 20282
all 20283
spec 20227 117 20228
spec 20284 17 20285
spec 20266 1 20286
mp 759 20287 2416
+ 17 749
= 20289 752
imp 20290 89
all 20291
imp 20292 89
imp 20293 89
all 20294
imp 20295 89
+ 117 18574
= 20297 20117
imp 20298 89
all 20299
imp 20300 89
imp 20301 89
all 20302
imp 20303 89
+ 117 2500
= 20244 20305
imp 20306 89
all 20307
imp 20308 89
imp 20309 89
all 20310
imp 20311 89
imp 20304 20312
+ 17 7644
= 20314 20180
imp 20315 89
all 20316
imp 20317 89
imp 20318 89
all 20319
imp 20320 89
imp 20140 20321
all 20322
spec 353 132 2416
spec 20323 1 20324
spec 20313 17 20325
imp 1893 408
= 19651 132
imp 20328 89
all 20329
imp 20330 89
imp 20331 89
imp 13301 20332
imp 20333 89
imp 12011 20334
imp 20335 89
imp 20327 20336
imp 20337 89
= 20244 18767
imp 20339 89
all 20340
imp 20341 89
imp 20342 89
all 20343
imp 20344 89
imp 20338 20345
spec 19056 132 19057
spec 20346 1 20347
mp 747 20348 2416
mp 20296 20326 20349
mp 19364 20288 20350
mp 20154 20256 20351
mp 19357 20147 20352
mp 731 2416 2416
intro 20354
intro 20355
mp 733 2416 20356
intro 20357
dne 20358
= 0 132
imp 20360 89
= 2 297
imp 20362 89
all 20363
imp 20364 89
spec 20029 132 20030
spec 102 132 2416
mp 20365 20366 20367
subst 196 0 132 2416 5198
mp 712 2416 20369
intro 20370
mp 20361 20368 20371
mp 718 20359 20372
mp 722 2416 2416
intro 20374
intro 20375
mp 729 20373 20376
intro 20377
dne 20378
mp 722 20353 20379
mp 744 2416 2416
intro 20381
intro 20382
mp 746 2416 20383
intro 20384
dne 20385
mp 718 20386 20372
mp 562 2416 2416
intro 20388
intro 20389
mp 742 20387 20390
intro 20391
dne 20392
mp 562 20380 20393
mp 109 2416 20394
intro 20395
mp 735 2416 2416
intro 20397
intro 20398
mp 746 2416 20399
intro 20400
dne 20401
mp 712 20402 2416
subst 463 1 17 20403 2593
+ 297 695
+ 132 48
= 20405 20406
imp 20407 89
all 20408
imp 20409 89
imp 20410 89
all 20411
imp 20412 89
imp 20413 9317
imp 9317 20413
imp 20415 89
imp 20414 20416
+ 748 695
= 20418 697
imp 20419 89
all 20420
imp 20421 89
imp 20422 89
all 20423
imp 20424 89
imp 20425 2484
imp 2484 20425
imp 20427 89
imp 20426 20428
imp 20429 89
spec 710 117 2416
spec 20430 17 20431
mp 20414 2416 2416
intro 20433
intro 20434
mp 20417 20432 20435
intro 20436
dne 20437
+ 748 69
+ 297 70
= 20439 20440
imp 20441 89
all 20442
imp 20443 89
imp 20444 89
all 20445
imp 20446 89
subst 20447 132 0 2416 2416
mp 20413 20438 20448
subst 2484 17 1 20404 20449
mp 714 2416 2416
intro 20451
intro 20452
mp 733 2416 20453
intro 20454
dne 20455
mp 712 20456 2416
subst 569 117 1 20450 20457
mp 109 2416 20458
intro 20459
mp 20115 20396 20460
intro 20461
dne 20462
intro 20463
mp 760 2416 20464
= 19349 752
imp 20466 89
all 20467
imp 20468 89
imp 20469 89
all 20470
imp 20471 89
= 750 19341
imp 20473 89
all 20474
imp 20475 89
imp 20476 89
all 20477
imp 20478 89
= 18766 19664
imp 20480 89
all 20481
imp 20482 89
imp 20483 89
all 20484
imp 20485 89
imp 20124 20177
imp 20486 20487
spec 20284 5 20285
spec 20488 17 20489
= 20244 19664
imp 20491 89
all 20492
imp 20493 89
imp 20494 89
all 20495
imp 20496 89
imp 20124 20497
spec 20323 5 20324
spec 20498 117 20499
mp 20162 20500 20255
mp 20479 20490 20501
subst 432 5 1 2416 9458
subst 20345 1 5 20503 20349
mp 20472 20502 20504
intro 20505
mp 761 20465 20506
intro 20507
intro 20508
intro 20509
gen 20510
gen 20511
gen 20512
gen 20513
gen 20514
mp 771 20114 20515
intro 20516
* 0 17
+ 132 20518
= 20519 1
= 696 1
= 696 118
refl 697
law 20523
subst 20522 48 0 5724 20524
subst 20521 16118 17 16521 20525
subst 20520 697 17 20526 2416
= 1 20519
= 20519 133
spec 49 5 2416
refl 696
law 20531
subst 20529 695 0 20530 20532
subst 20520 14547 117 14551 20533
subst 20528 696 117 20534 20532
subst 2484 696 17 20527 20535
mp 9317 2416 20536
intro 20537
gen 20538
mp 700 2416 20539
intro 20540
dne 20541
mp 37 2416 20542
intro 20543
gen 20544
mp 703 2416 20545
intro 20546
dne 20547
intro 20548
mp 705 2416 20549
+ 132 695
= 20551 697
imp 20552 89
all 20553
imp 20554 89
imp 20555 89
all 20556
imp 20557 89
+ 17 695
= 20559 697
imp 20560 89
all 20561
imp 20562 89
imp 20563 89
all 20564
imp 20565 89
spec 693 0 2416
spec 20566 5 20567
subst 20558 5 1 2416 20568
intro 20569
mp 706 20550 20570
intro 20571
gen 20572
gen 20573
mp 711 20517 20574
intro 20575
+ 5 19834
+ 5 70
= 20577 20578
imp 20579 89
all 20580
imp 20581 89
spec 690 0 2416
+ 1 19830
= 20584 20584
spec 20580 0 2416
refl 20584
law 20587
mp 20585 20586 20588
intro 20589
mp 20582 20583 20590
intro 20591
gen 20592
gen 20593
mp 694 20576 20594
intro 20595
+ 5 132
= 548 20597
imp 20598 89
all 20599
imp 20600 89
imp 20601 126
imp 324 20602
+ 5 297
= 174 20604
imp 20605 89
all 20606
imp 20607 89
imp 20608 113
imp 19357 20609
all 20610
spec 673 17 2416
spec 20611 5 20612
spec 20603 1 20613
mp 341 20614 2416
= 118 665
imp 20616 89
all 20617
imp 20618 89
imp 1455 9719
imp 11264 20620
spec 9732 17 9733
spec 20621 42 20622
mp 678 20623 2416
spec 20617 1 2416
spec 11630 1 11631
mp 12894 20625 20626
intro 20627
mp 20619 20624 20628
mp 669 20615 20629
mp 113 12704 20630
= 7 619
imp 20632 89
all 20633
imp 20634 89
= 174 20597
imp 20636 89
all 20637
imp 20638 89
imp 20639 113
imp 317 20640
spec 20611 1 20612
spec 20641 5 20642
+ 132 300
= 19488 20644
imp 20645 89
all 20646
imp 20647 89
imp 20648 89
all 20649
imp 20650 89
imp 324 20651
= 20289 19341
imp 20653 89
all 20654
imp 20655 89
imp 20656 89
all 20657
imp 20658 89
imp 19357 20659
all 20660
spec 353 17 2416
spec 20661 5 20662
spec 20652 1 20663
mp 341 20664 2416
mp 350 20643 20665
= 118 619
imp 20667 89
all 20668
imp 20669 89
spec 16084 13511 16085
mp 392 20671 2416
= 18 13511
spec 20668 5 2416
spec 11630 5 11631
mp 20673 20674 20675
intro 20676
mp 20670 20672 20677
mp 20635 20666 20678
mp 209 20631 20679
intro 20680
intro 20681
intro 20682
gen 20683
gen 20684
gen 20685
mp 684 20596 20686
intro 20687
+ 665 1
= 20689 17
imp 20690 89
all 20691
imp 20692 89
= 548 617
imp 20694 89
all 20695
imp 20696 89
+ 617 1
= 20698 5
imp 20699 89
all 20700
imp 20701 89
imp 20702 9719
imp 20697 20703
spec 9732 42 9733
spec 20704 5 20705
mp 669 20706 2416
imp 191 20702
imp 317 20708
+ 11626 1
= 20710 5
imp 20711 89
all 20712
imp 20713 89
imp 191 20714
imp 19357 20715
all 20716
spec 663 17 2416
spec 20717 1 20718
spec 20709 5 20719
mp 350 20720 20665
spec 5471 1 5472
mp 205 20722 2416
mp 441 20721 20723
mp 20693 20707 20724
mp 11873 11874 20725
intro 20726
dne 20727
intro 20728
intro 20729
gen 20730
gen 20731
gen 20732
mp 674 20688 20733
intro 20734
= 118 370
imp 20736 89
all 20737
imp 20738 89
imp 9719 126
imp 20739 20740
spec 13032 6 13033
spec 20741 1 20742
spec 107 5 2416
mp 12477 20743 20744
mp 191 20745 2416
= 18621 17
imp 20747 89
all 20748
imp 20749 89
= 164 17
imp 20751 89
all 20752
imp 20753 89
= 18621 140
imp 20755 89
all 20756
imp 20757 89
+ 132 297
+ 20759 1
= 20760 138
imp 20761 89
all 20762
imp 20763 89
= 139 5
imp 20765 89
all 20766
imp 20767 89
= 20760 5
imp 20769 89
all 20770
imp 20771 89
imp 20768 20772
imp 20764 20773
+ 297 748
+ 20775 1
= 20776 17
imp 20777 89
all 20778
imp 20779 89
= 20776 5
imp 20781 89
all 20782
imp 20783 89
imp 113 20784
imp 20780 20785
all 20786
spec 130 619 2416
spec 20787 25 20788
spec 20774 5 20789
= 20760 11433
imp 20791 89
all 20792
imp 20793 89
imp 11354 20794
imp 13082 20795
= 11350 297
imp 20797 89
all 20798
imp 20799 89
= 11302 1329
imp 20801 89
all 20802
imp 20803 89
imp 113 20804
imp 20800 20805
all 20806
= 1765 117
imp 20808 89
all 20809
imp 20810 89
+ 2130 1
= 20812 140
imp 20813 89
all 20814
imp 20815 89
imp 113 20816
imp 20811 20817
all 20818
all 20819
spec 149 17 2416
spec 20820 17 20821
spec 20807 117 20822
spec 20796 1 20823
mp 15211 20824 15274
= 300 5
imp 20826 89
all 20827
imp 20828 89
imp 197 11354
imp 20829 20830
spec 615 117 2416
spec 20831 1 20832
+ 138 300
= 299 20834
imp 20835 89
all 20836
imp 20837 89
imp 20838 89
all 20839
imp 20840 89
imp 20841 19750
imp 19750 20841
imp 20843 89
imp 20842 20844
+ 11301 751
= 750 20846
imp 20847 89
all 20848
imp 20849 89
imp 20850 89
all 20851
imp 20852 89
imp 20853 20829
imp 20829 20853
imp 20855 89
imp 20854 20856
imp 20857 89
+ 638 2500
= 20297 20859
imp 20860 89
all 20861
imp 20862 89
imp 20863 89
all 20864
imp 20865 89
= 751 5
imp 20867 89
all 20868
imp 20869 89
imp 20866 20870
imp 20870 20866
imp 20872 89
imp 20871 20873
imp 20874 89
all 20875
spec 653 117 2416
spec 20876 17 20877
spec 20858 1 20878
mp 20842 2416 2416
intro 20880
intro 20881
mp 20845 20879 20882
intro 20883
dne 20884
= 1 140
refl 25
law 20887
subst 20886 25 5 2416 20888
subst 20154 5 25 20889 2416
mp 20841 20885 20890
mp 19750 20833 20891
mp 197 20892 2416
mp 1455 20825 20893
mp 20758 20790 20894
= 140 1
imp 20896 20768
spec 115 25 2416
spec 20897 5 20898
mp 110 20899 2416
mp 20754 20895 20900
intro 20901
imp 10016 89
imp 9729 20903
spec 194 17 2416
spec 20904 5 20905
mp 922 20906 2416
= 14547 1
= 14547 118
subst 463 1 0 2416 2593
refl 16118
law 20911
subst 20909 0 1 20910 20912
subst 20908 25 5 2416 20913
= 1 14547
subst 20915 16118 17 16521 20912
subst 10016 16118 5 20914 20916
mp 37 20907 20917
intro 20918
mp 197 20902 20919
mp 20750 2416 20920
intro 20921
gen 20922
mp 112 20746 20923
intro 20924
dne 20925
intro 20926
intro 20927
gen 20928
gen 20929
gen 20930
mp 664 20735 20931
intro 20932
imp 19757 19750
spec 295 17 2416
spec 20934 1 20935
+ 638 331
+ 14547 333
= 20937 20938
imp 20939 89
all 20940
imp 20941 89
imp 20942 89
all 20943
imp 20944 89
+ 619 298
+ 16118 300
= 20946 20947
imp 20948 89
all 20949
imp 20950 89
imp 20951 89
all 20952
imp 20953 89
= 309 19580
imp 20955 89
all 20956
imp 20957 89
imp 20958 89
all 20959
imp 20960 89
imp 20954 20961
+ 617 749
+ 619 751
= 20963 20964
imp 20965 89
all 20966
imp 20967 89
imp 20968 89
all 20969
imp 20970 89
imp 20971 19348
all 20972
+ 617 18574
+ 619 2500
= 20974 20975
imp 20976 89
all 20977
imp 20978 89
imp 20979 89
all 20980
imp 20981 89
= 20116 20305
imp 20983 89
all 20984
imp 20985 89
imp 20986 89
all 20987
imp 20988 89
imp 20982 20989
all 20990
all 20991
spec 631 17 2416
spec 20992 1 20993
spec 20973 0 20994
spec 20962 5 20995
+ 18362 298
= 20997 310
imp 20998 89
all 20999
imp 21000 89
imp 21001 89
all 21002
imp 21003 89
= 1 16118
refl 5186
law 21006
subst 21005 5186 5 16122 21007
refl 8
law 21009
spec 20652 8 20663
mp 646 21011 2416
subst 20651 8 8 21010 21012
subst 21004 5 5186 21008 21013
mp 20945 20996 21014
mp 19476 20936 21015
intro 21016
mp 647 2416 21017
= 20937 343
imp 21019 89
all 21020
imp 21021 89
imp 21022 89
all 21023
imp 21024 89
+ 18362 300
= 19488 21026
imp 21027 89
all 21028
imp 21029 89
imp 21030 89
all 21031
imp 21032 89
imp 21004 21033
spec 20661 8 20662
spec 21034 5 21035
+ 13739 300
= 19488 21037
imp 21038 89
all 21039
imp 21040 89
imp 21041 89
all 21042
imp 21043 89
imp 20961 20954
imp 19348 20971
all 21046
imp 20989 20982
all 21048
all 21049
spec 636 17 2416
spec 21050 1 21051
spec 21047 0 21052
spec 21045 5 21053
spec 19758 1 19759
mp 270 21055 2416
mp 19476 21054 21056
subst 21044 8 8 21010 21057
subst 21004 5186 5 16122 21058
mp 21025 21036 21059
intro 21060
mp 648 21018 21061
intro 21062
gen 21063
gen 21064
gen 21065
mp 654 20933 21066
intro 21067
+ 18706 749
+ 18606 751
= 21069 21070
imp 21071 89
all 21072
imp 21073 89
imp 21074 89
all 21075
imp 21076 89
+ 132 748
+ 21078 18574
+ 20759 2500
= 21079 21080
imp 21081 89
all 21082
imp 21083 89
imp 21084 89
all 21085
imp 21086 89
= 18729 21070
imp 21088 89
all 21089
imp 21090 89
spec 21085 5 2416
spec 21089 1 2416
= 18729 1
= 1 18628
= 18628 1
subst 21096 18605 18601 18627 18632
subst 21095 620 18601 21097 18631
subst 18803 18601 620 21098 18808
subst 18814 299 301 2416 18816
subst 18800 18782 620 21099 21100
= 1 18799
subst 21102 18781 18673 18818 18816
subst 21094 18705 18673 18728 18733
subst 21094 18673 18781 21103 21104
subst 21094 18781 620 21101 21105
mp 621 21093 21106
intro 21107
mp 21091 21092 21108
intro 21109
mp 21087 2416 21110
intro 21111
gen 21112
mp 304 2416 21113
intro 21114
dne 21115
mp 21077 2416 21116
intro 21117
gen 21118
mp 307 2416 21119
intro 21120
dne 21121
intro 21122
gen 21123
gen 21124
gen 21125
gen 21126
mp 637 21068 21127
intro 21128
subst 21096 18601 18782 18809 21097
subst 21094 620 18782 21130 2416
= 1 18729
subst 21132 618 18673 21104 18732
subst 18800 18673 618 21133 18818
subst 18800 618 18782 21131 21134
mp 18783 18798 21135
mp 302 18780 21136
intro 21137
mp 18778 18779 21138
intro 21139
mp 18774 2416 21140
intro 21141
gen 21142
mp 623 2416 21143
intro 21144
dne 21145
mp 759 2416 21146
intro 21147
gen 21148
mp 626 2416 21149
intro 21150
dne 21151
intro 21152
gen 21153
gen 21154
gen 21155
gen 21156
mp 632 21129 21157
intro 21158
+ 153 1
= 21160 17
imp 21161 89
all 21162
imp 21163 89
= 118 153
imp 21165 89
all 21166
imp 21167 89
= 133 151
imp 21169 89
all 21170
imp 21171 89
= 152 5
imp 21173 89
all 21174
imp 21175 89
imp 21176 1455
imp 21172 21177
spec 11622 70 11623
spec 21178 5 21179
= 133 331
imp 21181 89
all 21182
imp 21183 89
imp 362 21184
spec 611 17 2416
spec 21185 1 21186
spec 20029 1 20030
mp 102 21188 15171
subst 196 0 1 2416 5198
mp 196 2416 21190
intro 21191
mp 5855 21189 21192
mp 362 21187 21193
mp 21168 21180 21194
= 153 1
imp 21196 21176
spec 115 70 2416
spec 21197 5 21198
mp 290 21199 2416
mp 21164 21195 21200
intro 21201
mul0 17
law 21203
= 153 258
refl 70
law 21206
subst 21205 1 0 2416 21207
subst 21196 19834 0 21204 21208
= 1 153
subst 21210 70 5 2416 21207
subst 569 70 0 21209 21211
mp 431 2416 21212
intro 21213
mp 197 21202 21214
mp 122 2416 21215
intro 21216
gen 21217
mp 292 2416 21218
intro 21219
dne 21220
intro 21221
intro 21222
gen 21223
gen 21224
mp 616 21159 21225
intro 21226
+ 13556 1
= 21228 69
imp 21229 89
all 21230
imp 21231 89
= 25 13556
imp 21233 89
all 21234
imp 21235 89
= 118 14388
imp 21237 89
all 21238
imp 21239 89
+ 14388 1
= 21241 5
imp 21242 89
all 21243
imp 21244 89
imp 21245 126
imp 21240 21246
spec 13032 13553 13033
spec 21247 59 21248
= 5 13553
imp 569 126
spec 115 5 2416
spec 21251 13553 21252
= 1 13556
refl 13553
law 21255
subst 21254 13553 5 13579 21256
mp 21250 21253 21257
mp 21236 21249 21258
= 21241 153
imp 21260 89
all 21261
imp 21262 89
imp 362 21263
imp 15211 21264
= 152 331
imp 21266 89
all 21267
imp 21268 89
imp 113 21269
imp 13082 21270
all 21271
= 11350 117
imp 21273 89
all 21274
imp 21275 89
+ 5770 1
= 21277 153
imp 21278 89
all 21279
imp 21280 89
imp 113 21281
imp 21276 21282
all 21283
all 21284
spec 162 5 2416
spec 21285 5 21286
spec 21272 51 21287
spec 21265 1 21288
mp 11828 21289 11830
mp 362 21290 2416
mp 21232 21259 21291
intro 21292
gen 21293
gen 21294
mp 612 21227 21295
intro 21296
= 21160 132
imp 21298 89
imp 494 21299
imp 21300 89
imp 21301 89
all 21302
imp 21303 89
imp 413 21304
imp 21305 89
imp 19518 21306
imp 21307 89
imp 21308 89
all 21309
= 393 297
imp 21311 89
imp 392 21312
imp 21313 89
imp 21314 89
all 21315
imp 21316 89
imp 437 21317
imp 21318 89
imp 513 21319
imp 21320 89
imp 21321 89
all 21322
imp 21323 89
spec 521 17 2416
spec 21324 5 21325
= 332 19501
imp 21327 89
all 21328
imp 21329 89
imp 21330 89
all 21331
imp 21332 89
spec 21331 1 2416
+ 117 19834
= 20578 21335
spec 596 0 2416
= 281 1
+ 153 17
= 21339 1
+ 132 5670
= 1 21341
= 21341 1
= 21341 133
refl 21335
law 21345
subst 21344 19834 0 21204 21346
subst 21343 14547 117 14551 21347
subst 21342 21335 117 21348 21346
= 152 297
imp 21350 89
imp 562 21351
imp 21352 89
imp 21353 89
all 21354
imp 21355 89
imp 1226 21356
imp 21357 89
imp 19805 21358
imp 21359 89
imp 2093 2518
= 19538 297
imp 21362 89
all 21363
imp 21364 89
imp 21365 89
imp 494 21366
imp 21367 89
imp 1226 21368
imp 21369 89
imp 21361 21370
imp 21371 89
imp 21372 21298
imp 21360 21373
imp 712 431
= 21277 748
imp 21376 89
imp 13301 21377
imp 21378 89
imp 21379 89
all 21380
imp 21381 89
imp 718 21382
imp 21383 89
imp 21375 21384
imp 21385 89
imp 712 2502
= 736 748
imp 21388 89
all 21389
imp 21390 89
imp 21391 89
imp 562 21392
imp 21393 89
imp 718 21394
imp 21395 89
imp 21387 21396
imp 21397 89
imp 21398 564
imp 21386 21399
all 21400
= 496 1364
imp 21402 89
imp 494 21403
imp 21404 89
imp 21405 89
all 21406
imp 21407 89
imp 413 21408
imp 21409 89
imp 490 21410
imp 21411 89
imp 407 5217
= 414 1364
imp 21414 89
all 21415
imp 21416 89
imp 21417 89
imp 392 21418
imp 21419 89
imp 413 21420
imp 21421 89
imp 21413 21422
imp 21423 89
= 393 748
imp 21424 21425
imp 21412 21426
all 21427
all 21428
spec 592 117 2416
spec 21429 17 21430
spec 21401 1 21431
spec 21374 5 21432
mp 21308 21433 2416
mp 784 21434 2416
subst 21340 117 21335 21349 21435
+ 7798 5
= 1 21339
= 21339 42
refl 442
law 21440
subst 21439 70 7798 15636 21441
subst 21438 442 21437 21442 21441
+ 5 7798
spec 12894 7798 12895
= 281 25
refl 20578
law 21447
subst 21446 70 7798 15636 21448
subst 21338 21444 21437 21445 21449
subst 21338 21437 442 21443 21450
subst 21338 442 21335 21436 21451
mp 21336 21337 21452
intro 21453
mp 598 21334 21454
intro 21455
mp 21333 2416 21456
intro 21457
gen 21458
mp 21310 21326 21459
intro 21460
dne 21461
intro 21462
gen 21463
gen 21464
gen 21465
mp 605 21297 21466
intro 21467
imp 2093 407
+ 553 1
= 21470 297
imp 21471 89
imp 562 21472
imp 21473 89
imp 21474 89
all 21475
imp 21476 89
imp 1226 21477
imp 21478 89
imp 21469 21479
imp 21480 89
imp 21372 500
imp 21481 21482
imp 1226 21483
imp 21398 567
imp 21386 21485
imp 718 21486
all 21487
imp 21425 89
imp 392 21489
imp 21490 89
imp 21424 21491
imp 21412 21492
imp 413 21493
all 21494
all 21495
spec 586 117 2416
spec 21496 17 21497
spec 21488 5 21498
spec 21484 1 21499
mp 413 21500 20081
mp 507 21501 2416
mp 425 21502 2416
mp 394 2416 2416
intro 21504
intro 21505
mp 396 21503 21506
intro 21507
dne 21508
mp 394 2416 21509
intro 21510
= 1299 1
spec 3 1 2416
= 1299 13
= 495 1
= 495 7798
refl 69
law 21517
subst 21516 17 0 2416 21518
subst 21515 695 0 20530 21519
refl 393
law 21521
subst 21514 69 0 21520 21522
subst 21512 2 1 21513 21523
subst 21512 1 117 20092 21524
mp 394 2416 21525
intro 21526
mp 19860 21511 21527
intro 21528
dne 21529
intro 21530
intro 21531
gen 21532
gen 21533
gen 21534
gen 21535
mp 593 21468 21536
intro 21537
mp 504 2416 2416
intro 21539
intro 21540
mp 506 2416 21541
intro 21542
dne 21543
mp 413 21544 2416
= 1299 132
imp 21546 89
imp 11815 21547
imp 21548 89
+ 2153 1
= 21550 748
imp 21551 89
imp 13301 21552
imp 21553 89
imp 5118 89
imp 10016 21555
+ 553 5
= 21557 297
imp 21558 89
imp 722 21559
imp 21560 89
+ 2153 17
= 21562 748
imp 21563 89
imp 20128 21564
imp 21565 89
imp 19892 19934
imp 21566 21567
= 527 1364
imp 21569 89
all 21570
imp 21571 89
+ 5740 117
= 21573 1364
imp 21574 89
imp 21572 21575
imp 21576 89
imp 8901 20903
imp 21578 89
imp 19911 21579
imp 21577 21580
all 21581
+ 5769 17
= 21583 1027
imp 21584 89
imp 9711 21585
imp 21586 89
= 748 5
imp 21588 570
imp 21589 89
imp 19931 21590
imp 21587 21591
all 21592
all 21593
spec 19954 117 19970
spec 21594 5 21595
spec 21582 1 21596
spec 21568 17 21597
mp 21561 21598 2416
mp 19871 21599 2416
mp 5118 2416 2416
intro 21601
intro 21602
mp 21556 21600 21603
intro 21604
dne 21605
subst 21554 5 17 21606 2416
intro 21607
mp 19871 21608 19986
mp 558 2416 21609
intro 21610
gen 21611
mp 19865 2416 21612
intro 21613
dne 21614
intro 21615
mp 19866 21616 20000
intro 21617
mp 11815 21618 20008
intro 21619
mp 1226 20021 2416
mp 19869 21620 21621
intro 21622
mp 497 2416 2416
intro 21624
intro 21625
mp 499 2416 21626
intro 21627
dne 21628
mp 497 21623 21629
intro 21630
mp 494 2416 2416
intro 21632
intro 21633
mp 499 2416 21634
intro 21635
dne 21636
mp 494 21631 21637
intro 21638
mp 500 21639 2416
mp 21549 2416 21640
intro 21641
gen 21642
mp 502 21545 21643
intro 21644
dne 21645
intro 21646
intro 21647
intro 21648
gen 21649
gen 21650
gen 21651
gen 21652
mp 587 21538 21653
intro 21654
= 297 198
imp 21656 89
all 21657
spec 363 132 2416
spec 19429 132 19430
mp 9463 21660 19440
intro 19984
intro 21662
mp 557 2416 21663
intro 21664
dne 21665
mp 552 21661 21666
mp 718 21659 21667
= 132 17
imp 568 89
imp 21669 21670
imp 21671 89
= 527 6
imp 21673 89
all 21674
imp 21675 89
* 198 132
+ 21677 117
= 21678 748
imp 21679 89
imp 21676 21680
imp 21681 89
* 198 17
+ 21683 5
= 21684 748
imp 21685 89
imp 178 21686
imp 21687 89
imp 11513 8854
imp 11365 21689
spec 219 132 2416
spec 21690 17 21691
= 548 173
imp 21693 89
all 21694
imp 21695 89
+ 15149 17
= 21697 1364
+ 58 132
= 21699 1364
imp 21700 1230
imp 21698 21701
imp 21696 21702
= 527 370
imp 21704 89
all 21705
imp 21706 89
+ 966 117
= 21708 1027
+ 1715 297
= 21710 1027
imp 21711 209
imp 21709 21712
imp 21707 21713
all 21714
= 989 526
imp 21716 89
all 21717
imp 21718 89
+ 8867 132
= 21720 990
= 1407 990
imp 21722 209
imp 21721 21723
imp 21719 21724
all 21725
all 21726
= 534 946
= 537 946
imp 21729 209
imp 21728 21730
imp 532 21731
all 21732
all 21733
all 21734
all 21735
spec 546 748 2416
spec 21736 1 21737
spec 12769 5 21738
spec 21727 117 21739
spec 21715 17 21740
spec 21703 132 21741
mp 178 21742 2416
mp 21685 21743 2416
mp 21679 21744 2416
mp 21276 21692 21745
= 989 173
imp 21747 89
all 21748
imp 21749 89
+ 12913 132
= 21751 1364
+ 58 17
= 21753 1364
imp 21754 11513
imp 21752 21755
imp 21750 21756
= 5884 370
imp 21758 89
all 21759
imp 21760 89
+ 966 297
= 21762 1027
+ 1715 117
= 21764 1027
imp 21765 209
imp 21763 21766
imp 21761 21767
all 21768
= 1759 526
imp 21770 89
all 21771
imp 21772 89
+ 8867 748
= 21774 990
imp 21775 21723
imp 21773 21776
all 21777
all 21778
spec 12769 117 21738
spec 21779 5 21780
spec 21769 132 21781
spec 21757 17 21782
mp 21676 21783 2416
mp 21679 21784 2416
mp 21685 21785 2416
mp 13023 21746 21786
mp 21669 2416 21787
+ 21677 5
= 21678 21789
= 8895 42
imp 21791 21669
spec 8903 5 8904
spec 21792 21677 21793
= 21751 1
= 21697 21753
subst 2502 132 17 21787 2505
refl 21684
law 21798
subst 21796 17 132 21797 21799
= 1 21697
subst 21801 21684 748 2416 21799
subst 8753 21684 21789 21800 21802
subst 21795 748 21789 21803 2416
mp 21790 21794 21804
mp 568 21788 21805
intro 21806
intro 21807
mp 21685 2416 2416
intro 21809
intro 21810
mp 21687 2416 21811
intro 21812
dne 21813
mp 21685 21808 21814
intro 21815
mp 178 2416 2416
intro 21817
intro 21818
mp 21687 2416 21819
intro 21820
dne 21821
mp 178 21816 21822
intro 21823
+ 2516 17
= 21825 1364
imp 21826 89
imp 9719 21827
imp 21828 89
subst 21829 297 198 2416 2416
mp 21688 21824 21830
intro 21831
mp 21679 2416 2416
intro 21833
intro 21834
mp 21681 2416 21835
intro 21836
dne 21837
mp 21679 21832 21838
intro 21839
mp 21676 2416 2416
intro 21841
intro 21842
mp 21681 2416 21843
intro 21844
dne 21845
mp 21676 21840 21846
intro 21847
= 989 5
imp 21849 89
all 21850
imp 21851 89
+ 5215 132
= 21853 1364
imp 21854 89
imp 21852 21855
imp 21856 89
subst 21857 297 198 2416 2416
mp 21682 21848 21858
mp 21672 2416 21859
intro 21860
gen 21861
mp 21658 21668 21862
intro 21863
dne 21864
intro 21865
intro 21866
gen 21867
gen 21868
gen 21869
gen 21870
gen 21871
gen 21872
mp 580 21655 21873
intro 21874
s 12696
+ 21876 1
= 21877 12696
imp 21878 89
all 21879
imp 21880 89
spec 186 534 2416
+ 12713 1
= 21883 12696
imp 21884 89
all 21885
imp 21886 89
= 21877 12713
imp 21888 89
all 21889
imp 21890 89
+ 9891 297
s 21892
+ 21893 1
* 1063 17
+ 21895 132
= 21894 21896
imp 21897 89
all 21898
imp 21899 89
+ 21896 1
= 21901 5
imp 21902 89
all 21903
imp 21904 89
= 21894 5
imp 21906 89
all 21907
imp 21908 89
imp 21905 21909
imp 21900 21910
* 1758 132
+ 21912 748
s 21913
+ 21914 1
= 21915 17
imp 21916 89
all 21917
imp 21918 89
= 21915 5
imp 21920 89
all 21921
imp 21922 89
imp 113 21923
imp 21919 21924
all 21925
s 534
spec 130 21927 2416
spec 21926 537 21928
spec 21911 534 21929
+ 9318 528
+ 21931 1
= 21932 12713
imp 21933 89
all 21934
imp 21935 89
= 21877 21931
imp 21937 89
all 21938
imp 21939 89
+ 9891 1063
= 21894 21941
imp 21942 89
all 21943
imp 21944 89
+ 21941 1
= 21946 5
imp 21947 89
all 21948
imp 21949 89
imp 21950 21909
imp 21945 21951
+ 533 526
spec 21926 21953 21928
spec 21952 537 21954
+ 9318 526
+ 21956 1
= 21957 21931
imp 21958 89
all 21959
imp 21960 89
= 21877 21956
imp 21962 89
all 21963
imp 21964 89
+ 9891 528
= 21894 21966
imp 21967 89
all 21968
imp 21969 89
+ 21966 1
= 21971 5
imp 21972 89
all 21973
imp 21974 89
imp 21975 21909
imp 21970 21976
+ 533 370
spec 21926 21978 21928
spec 21977 21953 21979
= 21927 21978
= 21876 1
imp 21982 21909
spec 115 21927 2416
spec 21983 21978 21984
= 1 21956
addS 533 117
law 21987
refl 21978
law 21989
subst 21986 21978 21927 21988 21990
mp 21981 21985 21991
mp 21965 21980 21992
+ 9318 1
= 21994 9318
imp 21995 89
all 21996
imp 21997 89
+ 9891 1
= 21999 9891
imp 22000 89
all 22001
imp 22002 89
+ 9891 5
= 21971 22004
imp 22005 89
all 22006
imp 22007 89
imp 21852 22008
imp 22003 22009
+ 21912 1
= 22011 21912
imp 22012 89
all 22013
imp 22014 89
+ 21912 17
+ 22016 1
+ 21912 5
= 22017 22018
imp 22019 89
all 22020
imp 22021 89
imp 113 22022
imp 22015 22023
all 22024
+ 10927 1
= 22026 117
imp 22027 89
all 22028
imp 22029 89
+ 10927 17
+ 22031 1
= 22032 140
imp 22033 89
all 22034
imp 22035 89
imp 113 22036
imp 22030 22037
all 22038
all 22039
spec 149 533 2416
spec 22040 533 22041
spec 22025 370 22042
spec 22010 526 22043
spec 97 533 2416
mp 21998 22044 22045
mp 532 22046 2416
mp 21961 21993 22047
mp 21940 21955 22048
+ 1688 1
= 22050 12713
imp 22051 89
all 22052
imp 22053 89
= 21932 1688
imp 22055 89
all 22056
imp 22057 89
= 21946 21895
imp 22059 89
all 22060
imp 22061 89
+ 21895 1
= 22063 5
imp 22064 89
all 22065
imp 22066 89
imp 22067 21950
imp 22062 22068
+ 21912 1758
+ 22070 1
= 22071 17
imp 22072 89
all 22073
imp 22074 89
= 22071 5
imp 22076 89
all 22077
imp 22078 89
imp 113 22079
imp 22075 22080
all 22081
spec 130 21953 2416
spec 22082 536 22083
spec 22069 537 22084
* 528 173
+ 22086 1
= 22087 1688
imp 22088 89
all 22089
imp 22090 89
= 21932 22086
imp 22092 89
all 22093
imp 22094 89
* 1063 370
= 21946 22096
imp 22097 89
all 22098
imp 22099 89
+ 22096 1
= 22101 5
imp 22102 89
all 22103
imp 22104 89
imp 22105 21950
imp 22100 22106
* 526 6
spec 22082 22108 22083
spec 22107 536 22109
= 21953 22108
= 21931 1
imp 22112 21950
spec 115 21953 2416
spec 22113 22108 22114
= 1 22086
mulS 526 5
law 22117
refl 22108
law 22119
subst 22116 22108 21953 22118 22120
mp 22111 22115 22121
mp 22095 22110 22122
= 22101 1064
imp 22124 89
all 22125
imp 22126 89
imp 9719 22127
imp 9890 22128
= 1759 1758
imp 22130 89
all 22131
imp 22132 89
* 1758 17
+ 22134 1
= 22135 9178
imp 22136 89
all 22137
imp 22138 89
imp 113 22139
imp 22133 22140
all 22141
= 2004 117
imp 22143 89
all 22144
imp 22145 89
* 1028 17
+ 22147 1
= 22148 153
imp 22149 89
all 22150
imp 22151 89
imp 113 22152
imp 22146 22153
all 22154
all 22155
spec 162 526 2416
spec 22156 526 22157
spec 22142 6 22158
spec 22129 1 22159
mp 9886 22160 9925
mp 191 22161 2416
mp 22091 22123 22162
mp 22058 22085 22163
= 537 537
spec 22052 17 2416
mp 22165 22166 12827
intro 22167
mp 22054 22164 22168
mp 21936 22049 22169
mp 21891 21930 22170
= 537 534
= 12713 1
imp 22173 21905
spec 115 537 2416
spec 22174 534 22175
= 1 12696
refl 534
law 22178
subst 22177 534 297 2416 22179
subst 22173 297 534 22180 2416
mp 22172 22176 22181
mp 21887 22171 22182
mp 21881 21882 22183
intro 22184
mp 191 22185 18241
intro 22186
dne 22187
intro 22188
intro 22189
intro 22190
gen 22191
gen 22192
gen 22193
gen 22194
gen 22195
gen 22196
mp 547 21875 22197
intro 22198
imp 463 89
spec 214 5 15397
mp 209 22201 5146
spec 21251 1 21252
subst 463 1 5 2416 2593
mp 109 22203 22204
mp 113 2416 22205
intro 22206
mp 22200 22202 22207
intro 22208
gen 22209
gen 22210
mp 525 22199 22211
intro 22212
= 393 132
imp 22214 89
imp 392 22215
imp 22216 89
imp 22217 89
all 22218
imp 22219 89
imp 22220 89
all 22221
imp 22222 89
imp 362 22223
spec 405 5 2416
spec 22224 1 22225
mp 362 22226 21193
imp 21310 89
imp 567 89
all 22229
imp 22230 89
imp 1226 22231
imp 22232 89
imp 19537 22233
imp 22234 89
imp 22235 89
all 22236
imp 22237 89
spec 22236 5 2416
imp 500 21481
imp 567 21386
all 22241
imp 21491 21412
all 22243
all 22244
spec 511 117 2416
spec 22245 17 22246
spec 22242 5 22247
spec 22240 1 22248
mp 397 22249 2416
mp 507 22239 22250
intro 22251
mp 22238 2416 22252
intro 22253
gen 22254
mp 399 2416 22255
intro 22256
dne 22257
mp 22228 2416 22258
intro 22259
gen 22260
mp 402 22227 22261
intro 22262
dne 22263
mp 520 2416 22264
intro 22265
imp 196 5180
+ 19830 1
= 22268 17
imp 22269 89
imp 441 22270
imp 22271 89
imp 22272 89
all 22273
imp 22274 89
imp 362 22275
imp 22276 89
imp 22267 22277
imp 22278 89
spec 518 0 2416
mp 22267 2416 5199
spec 5856 1 5857
mp 362 22282 2416
mp 5854 22283 20910
intro 22284
dne 22285
intro 22286
mp 22276 22281 22287
intro 22288
mp 22279 22280 22289
intro 22290
mp 520 2416 22291
intro 22292
mp 197 22266 22293
intro 22294
dne 22295
gen 22296
gen 22297
mp 522 22213 22298
intro 22299
spec 5856 17 5857
imp 191 362
imp 17872 22302
spec 17809 198 17810
spec 22303 17 22304
spec 19436 1 19437
mp 102 22306 15171
mp 368 22305 22307
mp 392 2416 2416
intro 22309
intro 22310
mp 396 2416 22311
intro 22312
dne 22313
mp 392 22308 22314
mp 413 22301 22315
subst 408 17 0 2416 9327
mp 20074 22316 22317
intro 22318
dne 22319
intro 22320
mp 490 2416 22321
spec 501 1 2416
mp 397 22323 2416
intro 22324
intro 22325
mp 504 22322 22326
intro 22327
intro 22328
gen 22329
gen 22330
gen 22331
gen 22332
mp 512 22300 22333
intro 22334
= 8 51
imp 22336 89
all 22337
imp 22338 89
spec 218 51 5188
spec 459 51 15399
mp 481 2416 2416
intro 22342
intro 22343
mp 483 2416 22344
intro 22345
dne 22346
spec 368 51 2416
mp 468 22347 22348
mp 472 2416 2416
intro 22350
intro 22351
mp 479 22349 22352
intro 22353
dne 22354
mp 472 22341 22355
mp 22339 22340 22356
mp 362 22357 21193
intro 22358
intro 22359
gen 22360
gen 22361
mp 489 22335 22362
intro 22363
+ 16114 1
= 22365 16112
imp 22366 89
all 22367
imp 22368 89
= 14268 18
imp 22370 89
all 22371
imp 22372 89
imp 22373 13029
all 22374
spec 171 5 2416
spec 22375 1 22376
spec 169 51 22377
= 174 16112
imp 22379 89
all 22380
imp 22381 89
= 22365 173
imp 22383 89
all 22384
imp 22385 89
+ 14543 1
= 22387 370
imp 22388 89
all 22389
imp 22390 89
= 22387 5
imp 22392 89
all 22393
imp 22394 89
imp 9719 22395
imp 22391 22396
+ 13733 1
= 22398 17
imp 22399 89
all 22400
imp 22401 89
= 22398 5
imp 22403 89
all 22404
imp 22405 89
imp 113 22406
imp 22402 22407
all 22408
spec 130 16112 2416
spec 22409 6 22410
spec 22397 16143 22411
= 16112 6
imp 16116 22395
spec 115 16112 2416
spec 22414 6 22415
refl 6
law 22417
subst 17879 6 13720 16132 22418
subst 16116 13720 6 22419 16113
mp 22413 22416 22420
mp 22386 22412 22421
= 7 16112
imp 22423 89
all 22424
imp 22425 89
imp 191 9719
imp 21696 22427
spec 9732 198 9733
spec 22428 16143 22429
mp 178 22430 2416
= 198 16143
imp 16142 191
spec 115 198 2416
spec 22433 16143 22434
subst 16146 16143 358 16145 16157
subst 16142 358 16143 22436 16159
mp 22432 22435 22437
mp 22426 22431 22438
mp 22382 22422 22439
mp 22369 22378 22440
intro 22441
gen 22442
gen 22443
mp 461 22364 22444
intro 22445
imp 425 89
all 22447
imp 22448 89
imp 21372 89
all 22450
imp 22451 89
spec 22450 1 2416
imp 500 21372
imp 567 21398
all 22455
imp 21491 21424
all 22457
all 22458
spec 429 117 2416
spec 22459 17 22460
spec 22456 5 22461
spec 22454 1 22462
mp 397 22463 2416
mp 425 22453 22464
intro 22465
mp 22452 2416 22466
intro 22467
gen 22468
mp 399 2416 22469
intro 22470
dne 22471
mp 22449 2416 22472
intro 22473
gen 22474
mp 402 22227 22475
intro 22476
dne 22477
mp 456 2416 22478
intro 22479
= 5 5
imp 196 22481
+ 59 17
= 22483 17
imp 22484 89
all 22485
imp 22486 89
imp 22487 89
imp 191 22488
imp 22489 89
imp 362 22490
imp 22491 89
imp 22482 22492
imp 22493 89
spec 454 5 2416
intro 9458
mp 22482 2416 22496
mp 22491 22497 22287
intro 22498
mp 22494 22495 22499
intro 22500
mp 456 2416 22501
intro 22502
mp 197 22480 22503
intro 22504
dne 22505
gen 22506
gen 22507
mp 458 22446 22508
intro 22509
mp 409 2416 22321
mp 392 2416 22314
spec 416 5 2416
mp 396 2416 21506
intro 22514
dne 22515
mp 394 22513 22516
intro 22517
mp 418 22512 22518
intro 22519
intro 22520
mp 422 22511 22521
intro 22522
intro 22523
gen 22524
gen 22525
gen 22526
gen 22527
mp 430 22510 22528
intro 22529
imp 21304 89
all 22531
imp 22532 89
imp 21317 89
all 22534
imp 22535 89
= 7 173
imp 22537 89
all 22538
imp 22539 89
+ 1715 5
= 22541 132
imp 22542 89
all 22543
imp 22544 89
imp 22545 89
imp 22540 22546
imp 22547 89
imp 22548 89
all 22549
spec 387 1 2416
spec 386 17 22551
+ 8867 1
= 22553 297
imp 22554 89
imp 15189 22555
imp 22556 89
imp 22557 89
all 22558
imp 22559 89
imp 22560 89
all 22561
imp 22562 89
+ 533 1
= 22564 748
imp 22565 89
imp 15280 22566
imp 22567 89
imp 22568 89
all 22569
imp 22570 89
imp 22571 89
all 22572
imp 22573 89
spec 22572 1 2416
imp 1406 22543
imp 22576 89
spec 22558 5 2416
mp 22542 12871 2416
intro 22579
mp 22577 22578 22580
intro 22581
mp 22560 22575 22582
intro 22583
mp 22574 2416 22584
intro 22585
gen 22586
mp 22544 2416 22587
intro 22588
dne 22589
intro 22590
mp 22545 2416 2416
intro 22592
intro 22593
mp 22547 2416 22594
intro 22595
dne 22596
mp 22545 22591 22597
intro 22598
mp 22540 2416 2416
intro 22600
intro 22601
mp 22547 2416 22602
intro 22603
dne 22604
mp 22540 22599 22605
intro 22606
mp 22548 22607 2416
mp 22563 2416 22608
intro 22609
gen 22610
mp 22550 22552 22611
intro 22612
dne 22613
subst 22536 198 5 16900 22614
mp 22533 2416 22615
intro 22616
gen 22617
mp 201 16883 22618
intro 22619
dne 22620
intro 22621
gen 22622
gen 22623
mp 406 22530 22624
intro 22625
= 376 173
imp 22627 89
all 22628
imp 22629 89
imp 22630 89
imp 374 22631
imp 22632 89
imp 22633 89
all 22634
imp 22635 89
imp 386 22636
all 22637
= 22541 0
imp 22639 89
all 22640
imp 22641 89
imp 22642 89
imp 22540 22643
imp 22644 89
imp 22645 89
all 22646
imp 22647 89
ind 386
+ 58 0
= 22650 0
imp 22651 89
all 22652
imp 22653 89
imp 22654 89
imp 368 22655
imp 22656 89
spec 22646 0 2416
* 198 0
+ 22659 0
= 22660 0
spec 22652 0 2416
* 6 0
+ 22663 0
= 22664 1
mul0 198
law 22666
add0 22659
law 22668
subst 22665 22659 0 22667 22669
mp 22661 22662 22670
intro 22671
mp 22654 17801 22672
intro 22673
mp 22657 22658 22674
intro 22675
mp 22648 22649 22676
+ 536 5
= 22678 370
imp 22679 89
all 22680
imp 22681 89
imp 22682 89
imp 15189 22683
imp 22684 89
imp 22685 89
all 22686
imp 22687 89
mp 380 2416 2416
intro 22689
intro 22690
mp 382 2416 22691
intro 22692
dne 22693
+ 9305 5
= 22695 526
imp 22696 89
all 22697
imp 22698 89
imp 22699 89
imp 15280 22700
imp 22701 89
imp 22702 89
all 22703
imp 22704 89
= 6 370
imp 22706 89
= 10463 526
imp 22708 89
all 22709
imp 22710 89
+ 536 173
= 22712 370
imp 22713 89
all 22714
imp 22715 89
imp 22716 89
imp 22711 22717
imp 22718 89
spec 22703 6 2416
imp 16111 89
= 10468 5
imp 22722 89
all 22723
imp 22724 89
imp 22721 22725
imp 9719 22726
spec 215 6 2416
spec 22727 370 22728
mp 11836 22729 2416
mp 22707 22730 2416
mp 22711 2416 22731
+ 375 6
= 22733 173
spec 22714 1 2416
+ 533 173
= 22736 1
s 376
s 12689
= 22739 198
refl 22738
law 22741
subst 22740 376 17 2416 22742
addS 375 5
law 22744
subst 22737 22738 173 22743 22745
mp 22734 22735 22746
intro 22747
mp 22716 22732 22748
intro 22749
mp 22719 22720 22750
intro 22751
mp 22705 2416 22752
intro 22753
+ 536 0
= 22755 370
imp 22756 89
all 22757
imp 22758 89
imp 22759 89
imp 9467 22760
imp 22761 89
spec 22703 0 2416
spec 368 117 2416
mp 9467 2416 22764
* 370 198
+ 22766 0
= 22767 173
spec 22757 198 2416
+ 22108 0
= 22770 1
+ 375 370
= 21953 1
+ 64 1
+ 64 173
= 22774 22775
= 1 526
subst 17879 6 370 2416 22418
refl 370
law 22779
subst 22777 370 6 22778 22780
+ 58 6
refl 22782
law 22783
subst 22776 6 370 22781 22784
subst 22773 22733 173 22746 22785
mulS 370 1
law 22787
add0 22766
law 22789
subst 22771 22766 22772 22788 22790
subst 22771 22772 173 22786 22791
mp 22768 22769 22792
intro 22793
mp 22759 22765 22794
intro 22795
mp 22762 22763 22796
intro 22797
mp 22705 2416 22798
intro 22799
mp 22707 22754 22800
intro 22801
dne 22802
mp 22705 2416 22803
intro 22804
gen 22805
mp 379 22694 22806
intro 22807
dne 22808
intro 22809
mp 382 2416 12855
intro 22811
dne 22812
mp 374 22810 22813
mp 22688 2416 22814
intro 22815
gen 22816
mp 385 2416 22817
intro 22818
dne 22819
intro 22820
gen 22821
mp 22638 22677 22822
gen 22823
mp 388 22626 22824
intro 22825
gen 22307
mp 369 22826 22827
intro 22828
spec 203 1 2416
mp 197 22830 22285
intro 22831
gen 22832
mp 364 22829 22833
intro 22834
= 332 19469
imp 22836 89
all 22837
imp 22838 89
imp 22839 89
all 22840
imp 22841 89
+ 17 5670
= 22843 282
imp 22844 89
all 22845
imp 22846 89
spec 22840 0 2416
= 20577 19264
spec 22845 1 2416
= 22843 1
+ 0 153
= 1 22852
= 22852 1
+ 0 7798
spec 3 7798 2416
= 22852 2
refl 19264
law 22858
subst 22857 70 7798 15636 22859
subst 22854 22855 7798 22856 22860
subst 22853 19264 7798 22861 22859
subst 21196 7798 19264 22862 15636
subst 569 70 19264 22863 21211
= 22843 25
refl 20577
law 22866
subst 22865 19834 0 21204 22867
subst 22851 5186 5 16122 22868
subst 22851 5 19264 22864 22869
mp 22849 22850 22870
intro 22871
mp 22847 22848 22872
intro 22873
mp 22842 2416 22874
intro 22875
gen 22876
mp 292 2416 22877
intro 22878
dne 22879
intro 22880
gen 22881
gen 22882
mp 357 22835 22883
intro 22884
= 309 20644
imp 22886 89
all 22887
imp 22888 89
imp 22889 89
all 22890
imp 22891 89
= 18598 20155
imp 22893 89
all 22894
imp 22895 89
imp 22896 89
all 22897
imp 22898 89
spec 22897 1 2416
= 334 332
spec 22887 5 2416
+ 132 5770
= 1 22903
refl 332
law 22905
subst 22904 332 334 2416 22906
mp 22901 22902 22907
intro 22908
mp 22889 22900 22909
intro 22910
mp 22899 2416 22911
intro 22912
gen 22913
mp 337 2416 22914
intro 22915
dne 22916
mp 22892 2416 22917
intro 22918
gen 22919
mp 340 2416 22920
intro 22921
dne 22922
intro 22923
gen 22924
gen 22925
gen 22926
mp 354 22885 22927
intro 22928
= 20257 19664
imp 22930 89
all 22931
imp 22932 89
imp 22933 89
all 22934
+ 297 3458
= 20267 22936
imp 22937 89
all 22938
imp 22939 89
imp 22940 89
all 22941
imp 22942 89
+ 1027 20198
+ 748 3725
= 22944 22945
imp 22946 89
all 22947
imp 22948 89
imp 22949 89
all 22950
imp 22951 89
* 1027 138
+ 1364 22953
= 22954 22936
imp 22955 89
all 22956
imp 22957 89
spec 22950 140 2416
* 1364 140
+ 748 22960
* 1364 25
+ 132 22962
= 22961 22963
spec 22956 25 2416
= 22954 1
+ 18790 18574
+ 1364 7578
+ 22968 7613
= 22969 1
* 1364 17
+ 297 22971
+ 22972 18574
+ 748 19939
+ 22974 7613
= 22975 1
+ 20257 22971
+ 748 7613
+ 22978 19939
= 22979 1
+ 19664 22971
+ 19711 19939
= 22982 1
+ 13470 132
+ 16290 22984
* 1027 140
+ 297 22986
= 1 22987
= 22987 1
+ 16290 13470
+ 132 22990
* 117 1027
+ 7636 22992
+ 297 22993
= 22994 1
+ 132 13470
+ 16290 22996
+ 297 22992
+ 7636 22998
+ 7636 1
= 22999 23000
spec 13734 13470 13735
refl 22997
law 23003
subst 23001 22996 22984 23002 23004
+ 297 23000
+ 7636 11350
= 23006 23007
+ 748 8
+ 5 1765
= 23009 23010
all 23011
spec 34 132 2416
spec 23012 16290 23013
spec 23008 13470 23014
subst 22995 22997 22985 23005 23015
= 22987 11350
= 22986 1
* 1364 42
* 1027 665
= 23020 1
+ 2500 22971
+ 7644 19939
= 23023 1
+ 16290 22971
+ 7636 19939
= 23026 23000
* 1 1027
= 3458 23028
spec 66 1364 2416
spec 23029 17 23030
refl 23025
law 23032
subst 23027 22971 13470 23031 23033
+ 1 19939
= 23023 23035
spec 23029 1 23030
refl 23022
law 23038
subst 23036 2500 16290 23037 23039
subst 23024 23025 22990 23034 23040
* 1027 8
+ 7644 3458
= 23042 23043
* 990 8
+ 20198 3725
= 23045 23046
all 23047
spec 74 1364 2416
spec 23048 1 23049
spec 23044 17 23050
subst 23021 23022 22990 23041 23051
= 22986 3458
refl 22962
law 23054
subst 23053 25 42 20626 23055
subst 23018 23019 22990 23052 23056
refl 22963
law 23058
subst 23017 22962 22990 23057 23059
subst 22989 22991 22985 23016 23060
subst 22988 22963 22985 23061 23059
+ 16290 132
+ 23063 13470
+ 7636 297
+ 23065 22992
= 23066 1
+ 23065 1
= 23068 23007
+ 7638 5
+ 23070 1
+ 7638 8
= 23071 23072
all 23073
spec 23 16290 2416
spec 23074 132 23075
spec 23069 13470 23076
subst 23067 22997 22985 23005 23077
+ 23063 22971
+ 23065 19939
= 23080 23068
refl 23079
law 23082
subst 23081 22971 13470 23031 23083
= 22982 23035
= 19711 1
+ 132 16290
spec 13734 16290 13735
= 19711 11350
refl 19664
law 23090
subst 23089 2500 16290 23037 23091
subst 23086 23087 23063 23088 23092
refl 22981
law 23094
subst 23085 19664 23063 23093 23095
subst 22983 23079 23064 23084 23096
subst 22983 23064 22985 23078 23097
subst 22983 22985 22963 23062 23098
= 22979 23035
refl 22977
law 23101
subst 23100 20257 19664 2416 23102
subst 22980 22981 22963 23099 23103
* 5 1364
+ 13470 297
+ 23105 23106
= 1 22979
+ 23105 297
+ 23109 13470
+ 7459 748
+ 23111 22992
= 23112 1
+ 297 13470
+ 23105 23114
+ 748 22992
+ 7459 23116
+ 7459 1
= 23117 23118
spec 13664 13470 13665
refl 23115
law 23121
subst 23119 23114 23106 23120 23122
+ 23111 1
+ 7459 1765
= 23124 23125
+ 7462 5
+ 23127 1
+ 7462 8
= 23128 23129
all 23130
spec 23 23105 2416
spec 23131 297 23132
spec 23126 13470 23133
subst 23113 23115 23107 23123 23134
+ 23109 22971
+ 23111 19939
= 23137 23124
refl 23136
law 23139
subst 23138 22971 13470 23031 23140
= 22978 1
+ 297 23105
spec 13664 23105 13665
= 22978 1765
spec 23029 5 23030
refl 20257
law 23147
subst 23145 18574 23105 23146 23148
subst 23142 23143 23109 23144 23149
subst 23100 20257 23109 23150 23102
subst 22980 23136 23110 23141 23151
subst 22980 23110 23107 23135 23152
subst 23108 22977 23107 23153 23102
+ 23106 23105
+ 22992 748
+ 23156 7459
= 23157 1
+ 13470 23109
+ 22992 23118
+ 22992 1
+ 7459 23161
= 23160 23162
* 132 990
+ 23164 8
+ 23164 1
+ 5 23166
= 23165 23167
all 23168
spec 34 13470 2416
spec 23169 23105 23170
spec 23163 297 23171
+ 13470 23143
+ 748 7459
+ 22992 23174
= 23175 23161
refl 23173
law 23177
subst 23176 23143 23109 23144 23178
+ 23156 1
+ 22992 1765
= 23180 23181
+ 23164 5
+ 23183 1
= 23184 23165
all 23185
spec 23 13470 2416
spec 23186 297 23187
spec 23182 23105 23188
subst 23158 23173 23159 23179 23189
subst 23158 23159 23107 23172 23190
+ 23106 18574
+ 23156 7613
= 23193 23180
refl 23192
law 23195
subst 23194 18574 23105 23146 23196
+ 1 7613
= 22975 23198
= 22974 1
= 22974 1765
refl 22972
law 23202
subst 23201 22971 13470 23031 23203
subst 23200 23114 23106 23120 23204
refl 22973
law 23206
subst 23199 22972 23106 23205 23207
subst 22976 23192 23155 23197 23208
subst 22976 23155 23107 23191 23209
subst 22976 23107 22977 23154 23210
subst 22976 22977 22963 23104 23211
= 22969 23198
refl 22967
law 23214
subst 23213 18790 22972 2416 23215
subst 22970 22973 22963 23212 23216
+ 13914 748
+ 23105 23218
= 1 22969
+ 23218 23105
+ 7399 1364
+ 23222 7459
= 23223 1
+ 23105 748
+ 13914 23225
+ 7399 23118
+ 7399 1
+ 7459 23228
= 23227 23229
+ 7403 8
+ 7403 1
+ 5 23232
= 23231 23233
all 23234
spec 34 13914 2416
spec 23235 23105 23236
spec 23230 748 23237
+ 748 23105
+ 13914 23239
+ 1364 7459
+ 7399 23241
= 23242 23228
+ 1 1364
= 2010 23244
spec 15 748 2416
spec 23245 23105 23246
refl 23240
law 23248
subst 23243 23239 23225 23247 23249
+ 23222 1
+ 7399 2010
= 23251 23252
+ 7403 5
+ 23254 1
= 23255 23231
all 23256
spec 23 13914 2416
spec 23257 748 23258
spec 23253 23105 23259
subst 23224 23240 23226 23250 23260
subst 23224 23226 23219 23238 23261
+ 23218 18574
+ 23222 7613
= 23264 23251
refl 23263
law 23266
subst 23265 18574 23105 23146 23267
= 22968 1
+ 748 13914
spec 23245 13914 23246
= 22968 2010
spec 23029 117 23030
refl 18790
law 23274
subst 23272 18789 13914 23273 23275
subst 23269 23270 23218 23271 23276
subst 23213 18790 23218 23277 23215
subst 22970 23263 23221 23268 23278
subst 22970 23221 23219 23262 23279
subst 23220 22967 23219 23280 23215
+ 23105 13914
+ 748 23282
+ 7459 7399
+ 1364 23284
= 23285 1
+ 23105 23270
+ 1364 7399
+ 7459 23288
= 23289 23118
refl 23287
law 23291
subst 23290 23270 23218 23271 23292
+ 1364 23118
+ 7459 2010
= 23294 23295
+ 1027 8
+ 5 1895
= 23297 23298
all 23299
spec 34 748 2416
spec 23300 23105 23301
spec 23296 13914 23302
subst 23286 23287 23219 23293 23303
= 22954 2010
= 22953 1
* 1364 665
* 1027 617
= 23308 1
+ 18574 18789
+ 7613 7578
= 23311 1
+ 23105 18789
+ 7459 7578
= 23314 23118
refl 23313
law 23316
subst 23315 18789 13914 23273 23317
+ 1 7578
= 23311 23319
refl 23310
law 23321
subst 23320 18574 23105 23146 23322
subst 23312 23313 23282 23318 23323
* 1027 25
+ 7613 3458
= 23325 23326
spec 23048 5 23049
spec 23327 117 23328
subst 23309 23310 23282 23324 23329
= 22953 3458
spec 13958 5 13959
refl 22960
law 23333
subst 23331 140 665 23332 23334
subst 23306 23307 23282 23330 23335
refl 22961
law 23337
subst 23305 22960 23282 23336 23338
subst 22966 23283 23219 23304 23339
subst 22966 23219 22967 23281 23340
subst 22966 22967 22963 23217 23341
mp 22964 22965 23342
intro 23343
mp 22958 22959 23344
intro 23345
mp 22952 2416 23346
intro 23347
gen 23348
mp 22932 2416 23349
intro 23350
dne 23351
mp 22943 2416 23352
intro 23353
gen 23354
mp 22935 2416 23355
intro 23356
dne 23357
mp 20486 2416 23358
intro 23359
gen 23360
mp 304 2416 23361
intro 23362
dne 23363
mp 20479 2416 23364
intro 23365
gen 23366
mp 307 2416 23367
intro 23368
dne 23369
intro 23370
intro 23371
gen 23372
gen 23373
gen 23374
gen 23375
mp 330 22929 23376
intro 23377
= 333 117
imp 23379 89
all 23380
imp 23381 89
+ 117 151
= 333 23383
imp 23384 89
all 23385
imp 23386 89
= 333 151
imp 23388 89
all 23389
imp 23390 89
= 300 11433
imp 23392 89
all 23393
imp 23394 89
= 300 132
imp 23396 89
all 23397
imp 23398 89
imp 23395 23399
imp 20829 23400
= 751 18
imp 23402 89
all 23403
imp 23404 89
= 751 17
imp 23406 89
all 23407
imp 23408 89
imp 23405 23409
imp 20870 23410
all 23411
spec 279 117 2416
spec 23412 17 23413
spec 23401 153 23414
= 153 153
spec 23389 5 2416
refl 153
law 23418
mp 23416 23417 23419
intro 23420
mp 23391 23415 23421
= 258 281
spec 23385 1 2416
= 331 1
= 1 23383
refl 281
law 23427
subst 23426 281 282 2416 23428
+ 0 331
= 1 23430
= 23430 1
+ 0 2516
spec 3 2516 2416
= 23430 2
refl 282
law 23436
subst 23435 258 2516 15077 23437
subst 23432 23433 2516 23434 23438
subst 23431 282 2516 23439 23437
subst 23425 2516 282 23440 15077
subst 23425 282 281 23429 23441
mp 23423 23424 23442
intro 23443
mp 23387 23422 23444
mp 23382 2416 23445
intro 23446
gen 23447
mp 285 2416 23448
intro 23449
dne 23450
mp 262 2416 23451
intro 23452
gen 23453
mp 288 2416 23454
intro 23455
dne 23456
intro 23457
gen 23458
gen 23459
mp 296 23378 23460
intro 23461
= 258 13511
imp 23463 89
all 23464
imp 23465 89
= 333 17
imp 23467 89
all 23468
imp 23469 89
= 333 18
imp 23471 89
all 23472
imp 23473 89
imp 23474 19750
imp 23470 23475
= 300 17
imp 23477 89
all 23478
imp 23479 89
= 300 18
imp 23481 89
all 23482
imp 23483 89
imp 23484 20829
imp 23480 23485
all 23486
spec 274 17 2416
spec 23487 1 23488
spec 23476 5 23489
mp 270 23490 2416
subst 19750 8 13 13769 2416
mp 23466 23491 23492
intro 23493
intro 23494
gen 23495
gen 23496
gen 23497
mp 280 23462 23498
intro 23499
= 333 638
imp 23501 89
all 23502
= 300 117
imp 23504 89
all 23505
imp 23506 89
+ 18362 1
= 23508 132
imp 23509 89
all 23510
imp 23511 89
spec 92 132 2416
subst 20870 0 17 22317 23513
intro 23514
= 118 0
imp 23516 89
all 23517
imp 23518 89
spec 256 17 2416
+ 0 132
= 18621 23521
imp 23522 89
all 23523
imp 23524 89
+ 0 5
= 14268 23526
imp 23527 89
all 23528
imp 23529 89
= 133 0
imp 23531 89
all 23532
imp 23533 89
imp 23530 23534
+ 1329 1
= 23536 18
imp 23537 89
all 23538
imp 23539 89
imp 23540 11619
all 23541
spec 171 17 2416
spec 23542 0 23543
spec 23535 117 23544
= 23508 23521
imp 23546 89
all 23547
imp 23548 89
= 18621 18362
imp 23550 89
all 23551
imp 23552 89
= 20760 18387
imp 23554 89
all 23555
imp 23556 89
+ 18387 1
= 23558 5
imp 23559 89
all 23560
imp 23561 89
imp 23562 20772
imp 23557 23563
+ 0 117
spec 20787 638 20788
spec 23564 23565 23566
= 619 638
= 18606 1
imp 23569 20772
spec 115 619 2416
spec 23570 638 23571
= 1 18362
refl 638
law 23574
subst 23573 638 619 18634 23575
mp 23568 23572 23576
mp 23553 23567 23577
= 133 23521
imp 23579 89
all 23580
imp 23581 89
= 23558 297
imp 23583 89
all 23584
imp 23585 89
imp 11354 23562
imp 23586 23587
+ 748 297
+ 23589 1
= 23590 17
imp 23591 89
all 23592
imp 23593 89
= 23590 5
imp 23595 89
all 23596
imp 23597 89
imp 113 23598
imp 23594 23599
all 23600
spec 130 638 2416
spec 23601 117 23602
spec 23588 23565 23603
mp 23512 23604 2416
= 117 23565
spec 13069 23565 13070
= 1 23521
spec 3 117 2416
refl 23565
law 23610
subst 23608 23565 117 23609 23611
mp 23606 23607 23612
mp 23582 23605 23613
mp 23549 23578 23614
mp 23525 23545 23615
mp 23519 23520 23616
mp 407 23515 23617
intro 23618
= 19888 132
imp 23620 89
all 23621
imp 23622 89
= 23508 298
imp 23624 89
all 23625
imp 23626 89
= 23558 18584
imp 23628 89
all 23629
imp 23630 89
+ 18584 1
= 23632 5
imp 23633 89
all 23634
imp 23635 89
imp 23636 23562
imp 23631 23637
spec 23601 333 23602
spec 23638 117 23639
= 638 333
= 18362 1
imp 23642 23562
spec 115 638 2416
spec 23643 333 23644
= 1 298
refl 333
law 23647
subst 23646 333 638 2416 23648
mp 23641 23645 23649
mp 23627 23640 23650
= 21277 132
imp 23652 89
all 23653
imp 23654 89
= 19888 5770
imp 23656 89
all 23657
imp 23658 89
= 23632 5773
imp 23660 89
all 23661
imp 23662 89
+ 5773 1
= 23664 5
imp 23665 89
all 23666
imp 23667 89
imp 23668 23636
imp 23663 23669
+ 18789 1
= 23671 17
imp 23672 89
all 23673
imp 23674 89
= 23671 5
imp 23676 89
all 23677
imp 23678 89
imp 113 23679
imp 23675 23680
all 23681
spec 130 333 2416
spec 23682 331 23683
spec 23670 117 23684
= 1765 748
imp 23686 89
all 23687
imp 23688 89
= 23632 749
imp 23690 89
all 23691
imp 23692 89
imp 113 23693
imp 23689 23694
+ 22971 1
= 23696 18574
imp 23697 89
all 23698
imp 23699 89
imp 113 23700
imp 5591 23701
all 23702
= 1895 117
imp 23704 89
all 23705
imp 23706 89
+ 7613 1
= 23708 153
imp 23709 89
all 23710
imp 23711 89
imp 113 23712
imp 23707 23713
all 23714
all 23715
spec 162 132 2416
spec 23716 132 23717
spec 23703 1 23718
spec 23695 5 23719
spec 97 132 2416
mp 20800 23720 23721
mp 209 23722 5146
mp 23659 23685 23723
= 331 117
= 5770 1
imp 23726 23668
spec 115 331 2416
spec 23727 117 23728
mp 23725 23729 2416
mp 23655 23724 23730
mp 23623 23651 23731
mp 23512 23619 23732
mp 23507 2416 23733
intro 23734
= 751 132
imp 23736 89
all 23737
imp 23738 89
spec 23737 1 2416
= 20644 18362
= 14049 8895
= 749 132
imp 23742 23743
+ 1 22971
= 23745 13
= 22971 5
imp 23746 23747
all 23748
spec 46 300 2416
spec 23749 117 23750
spec 23744 132 23751
= 750 1
+ 5770 300
+ 5773 749
= 23755 1
* 297 25
* 748 140
= 23758 1
= 23758 751
refl 23757
law 23761
subst 23760 25 5 2416 23762
subst 23759 298 18362 2416 23763
= 1 23758
* 748 118
+ 5773 751
= 23766 23767
* 1364 8
+ 18574 2500
= 23769 23770
all 23771
spec 74 297 2416
spec 23772 17 23773
spec 23768 1 23774
subst 23765 23757 23754 23775 23762
subst 23756 23757 18362 23764 23776
= 750 14049
= 1 5773
refl 5770
law 23780
subst 23779 5770 132 2416 23781
refl 20644
law 23783
subst 23778 132 5770 23782 23784
subst 23753 23754 18362 23777 23785
mp 23741 23752 23786
mp 23504 23740 23787
intro 23788
mp 23739 2416 23789
intro 23790
gen 23791
mp 112 2416 23792
intro 23793
dne 23794
mp 23507 2416 23795
intro 23796
mp 205 23735 23797
intro 23798
dne 23799
mp 23507 2416 23800
intro 23801
gen 23802
mp 23503 2416 23803
intro 23804
dne 23805
mp 23470 2416 23806
intro 23807
gen 23808
mp 261 2416 23809
intro 23810
dne 23811
intro 23812
intro 23813
gen 23814
gen 23815
gen 23816
mp 275 23500 23817
intro 23818
spec 218 0 5188
mp 255 23820 2416
mp 102 23821 15171
intro 23822
gen 23823
mp 257 23819 23824
intro 23825
spec 18886 1 2416
= 863 1
subst 432 5 236 2416 9458
* 18163 1
* 18163 5
= 23831 1
+ 55 55
+ 931 931
= 23834 1
+ 1 55
+ 5 931
= 23837 8
refl 23836
law 23839
subst 23838 55 1 14113 23840
= 23834 17325
refl 23833
law 23843
subst 23842 55 1 14113 23844
subst 23835 23836 236 23841 23845
= 23830 23833
spec 13724 51 13725
spec 23847 1 23848
subst 23832 23833 236 23846 23849
= 863 64
refl 242
law 23852
subst 23851 241 18163 18181 23853
subst 23828 23830 236 23850 23854
subst 23828 236 5 23829 23855
mp 243 23827 23856
intro 23857
mp 18888 2416 23858
intro 23859
gen 23860
mp 239 2416 23861
intro 23862
dne 23863
intro 23864
mp 247 2416 23865
spec 874 1 2416
= 1 863
subst 23868 242 5 2416 23853
subst 569 242 236 23855 23869
mp 237 23867 23870
intro 23871
mp 876 2416 23872
intro 23873
gen 23874
mp 245 2416 23875
intro 23876
dne 23877
intro 23878
mp 248 23866 23879
intro 23880
gen 23881
mp 252 23826 23882
intro 23883
imp 122 89
= 226 225
* 117 198
= 225 23887
= 17 117
imp 23888 23889
imp 5150 23890
= 23887 226
imp 23892 568
imp 13029 23893
all 23894
spec 231 5 2416
spec 23895 17 23896
spec 23891 1 23897
imp 17836 1230
spec 211 17 2416
spec 23899 5 23900
mp 23885 23901 2416
mp 927 23898 23902
* 117 6
= 1 23904
refl 225
law 23906
subst 23905 225 226 2416 23907
mp 23886 23903 23908
subst 432 5 17 23909 9458
mp 37 2416 23910
intro 23911
= 23887 225
imp 23913 9317
imp 137 23914
* 132 198
= 23916 226
imp 23917 19932
imp 11619 23918
all 23919
spec 231 17 2416
spec 23920 5 23921
spec 23915 1 23922
mp 122 23923 2416
mp 227 23924 2416
mp 37 2416 23925
intro 23926
mp 23885 23912 23927
intro 23928
dne 23929
intro 23930
gen 23931
gen 23932
gen 23933
mp 235 23884 23934
intro 23935
= 17346 0
= 132 133
= 1 13739
refl 14547
law 23940
subst 23939 14547 117 14551 23941
subst 23938 0 1 20910 23942
subst 2484 118 17 2416 23943
intro 23944
= 22774 0
= 14219 0
imp 23947 196
spec 223 64 2416
spec 23948 1 23949
+ 2585 5
= 23951 1
= 1 17845
mulS 1 5
law 23954
refl 17346
law 23956
subst 23953 17346 22774 23955 23957
subst 23952 17346 0 2416 23958
mp 23946 23950 23959
mp 196 23945 23960
intro 23961
+ 23904 17346
+ 23904 0
= 23963 23964
+ 1 17845
= 23966 5177
= 17845 0
imp 23967 23968
+ 1 17850
= 23970 13
= 17850 5
imp 23971 23972
all 23973
spec 46 17346 2416
spec 23974 0 23975
spec 23969 23904 23976
* 132 173
+ 23978 17845
= 23979 1
* 118 6
* 11433 173
= 23982 1
* 17 6
* 117 173
= 23985 1
+ 23978 0
= 1 23987
add0 23904
law 23989
refl 23964
law 23991
subst 23988 23964 23904 23990 23992
= 1 23978
refl 23904
law 23995
subst 23994 23904 23984 2416 23996
subst 23986 23904 23964 23993 23997
* 1 173
= 23982 23999
refl 23981
law 24001
subst 24000 118 17 2416 24002
subst 23983 23984 23964 23998 24003
+ 14181 117
+ 64 24005
+ 1 24006
= 1 23982
* 11629 13720
* 20597 16096
= 24010 1
+ 1 64
+ 24012 24005
+ 16373 1
+ 5 14219
= 24014 24015
spec 22 64 13502
spec 24016 24005 24017
* 1 13720
* 117 13720
+ 24019 24020
* 5 16096
* 132 16096
+ 24022 24023
= 24024 1
+ 24012 24020
+ 16373 24023
= 24027 24014
= 24023 1
+ 117 14181
spec 13958 14181 13959
+ 14388 153
* 132 51
+ 24033 151
= 24034 1
+ 117 153
+ 132 151
= 24037 133
refl 24036
law 24039
subst 24038 153 14181 14923 24040
= 24034 16683
spec 53 117 2416
refl 24032
law 24044
subst 24042 14388 117 24043 24045
subst 24035 24036 24030 24041 24046
* 132 358
+ 24033 333
= 24048 24049
spec 16451 51 16452
spec 24050 5 24051
subst 24029 24032 24030 24047 24052
subst 24029 24030 24005 24031 24053
refl 24026
law 24055
subst 24028 24020 24005 24054 24056
+ 1 24023
= 24024 24058
= 24022 1
+ 52 64
+ 13553 2585
+ 1 2585
= 24062 24063
refl 24061
law 24065
subst 24064 52 1 13615 24066
spec 13622 5 13623
subst 24060 24061 24012 24067 24068
refl 24021
law 24070
subst 24059 24019 24012 24069 24071
subst 24025 24026 24013 24057 24072
* 20597 1
+ 59 333
= 24074 24075
spec 79 117 13633
spec 24076 13720 24077
subst 24011 24021 24013 24073 24078
subst 24011 24013 24007 24018 24079
* 11629 6
* 20597 173
= 24082 24074
refl 24081
law 24084
subst 24083 6 13720 16132 24085
spec 13958 1 13959
subst 24000 118 11629 24087 24002
subst 23983 24081 24009 24086 24088
subst 23983 24009 24007 24080 24089
subst 24008 23981 24007 24090 24002
+ 24005 24012
+ 7472 132
+ 24093 16373
= 24094 1
+ 64 117
+ 1 24096
+ 14181 24097
+ 2585 132
+ 5 24099
+ 7472 24100
= 24101 1
+ 14181 24096
+ 1 24103
+ 7472 24099
+ 5 24105
= 24106 8
+ 7472 14219
+ 2585 15551
= 24108 24109
spec 16575 64 16576
spec 24110 117 24111
refl 24104
law 24113
subst 24107 24103 24006 24112 24114
spec 16575 1 16576
spec 15553 24096 24116
subst 24102 24104 24007 24115 24117
+ 117 24012
+ 14181 24119
+ 132 16373
+ 7472 24121
= 24122 15551
= 24121 1
+ 117 64
+ 1 24125
+ 132 2585
+ 5 24127
= 24128 8
spec 13958 64 13959
refl 24126
law 24131
subst 24129 24125 24096 24130 24132
spec 13980 64 13981
subst 24124 24126 24097 24133 24134
refl 24120
law 24136
subst 24123 24119 24097 24135 24137
+ 24093 1
+ 7472 133
= 24139 24140
+ 7474 5
+ 24142 1
= 24143 16571
all 24144
spec 23 14181 2416
spec 24145 117 24146
spec 24141 24012 24147
subst 24095 24120 24098 24138 24148
subst 24095 24098 24007 24118 24149
+ 24005 17346
+ 24093 17845
= 24152 24139
= 17845 1
= 17845 59
subst 24155 6 13720 16132 23957
subst 24154 24019 24012 24069 24156
refl 24151
law 24158
subst 24153 17346 24012 24157 24159
= 23979 23966
= 23978 1
= 23978 333
subst 24163 6 13720 16132 23996
subst 24162 24020 24005 24054 24164
refl 23963
law 24166
subst 24161 23904 24005 24165 24167
subst 23980 24151 24092 24160 24168
subst 23980 24092 24007 24150 24169
subst 23980 24007 23981 24091 24170
subst 23980 23981 23964 24004 24171
mp 23965 23977 24172
mp 23937 23962 24173
mp 9317 2416 24174
intro 24175
gen 24176
mp 121 2416 24177
intro 24178
dne 24179
intro 24180
intro 24181
gen 24182
gen 24183
gen 24184
mp 232 23936 24185
intro 24186
+ 5 198
= 24188 0
= 198 0
imp 24189 24190
imp 222 24191
all 24192
= 5177 0
imp 24194 5180
ind 222
mp 24195 24196 5199
= 9 0
nz 8
law 24199
s 18
= 24201 1
+ 17 6
= 1 24203
addS 5 1
law 24205
refl 24188
law 24207
subst 24204 24188 9 24206 24208
subst 24202 24188 0 2416 24209
mp 24198 24200 24210
intro 24211
dne 24212
intro 24213
intro 24214
gen 24215
mp 24193 24197 24216
gen 24217
mp 224 24187 24218
intro 24219
spec 9732 1 9733
spec 15165 5 24221
spec 10748 1 10749
mp 113 24223 2416
mp 192 24224 2416
mp 191 24222 24225
mp 209 24226 2416
mp 11873 11874 24227
intro 24228
dne 24229
intro 24230
intro 24231
gen 24232
gen 24233
mp 220 24220 24234
intro 24235
mp 197 22830 2416
spec 5309 1 2416
+ 526 5
= 24239 1
= 1 138
refl 140
law 24242
subst 24241 140 17 2416 24243
subst 408 17 140 24244 9327
= 24239 133
+ 51 11629
+ 117 198
+ 132 6
= 1 24249
= 24249 1
+ 117 358
+ 132 13720
= 24253 1
+ 51 118
+ 51 11433
= 24256 358
refl 24255
law 24258
subst 24257 118 11629 24087 24259
+ 132 358
+ 51 133
= 24261 24262
spec 13970 51 13971
spec 24263 1 24264
subst 24254 24255 24247 24260 24265
= 24249 133
refl 24248
law 24268
subst 24267 198 358 16159 24269
subst 24251 24252 24247 24266 24270
subst 24250 24248 24247 24271 24269
+ 14343 1
+ 13702 5
= 24274 1
+ 13702 1
= 24276 24262
spec 15566 117 15567
spec 24277 1 24278
subst 24275 24255 24247 24260 24279
= 24239 13
refl 548
law 24282
subst 24281 370 14343 14561 24283
subst 24240 24273 24247 24280 24284
subst 24240 24247 24248 24272 24285
subst 24246 198 5 16900 24286
subst 24240 140 17 24245 24287
mp 919 24238 24288
intro 24289
mp 5311 2416 24290
intro 24291
gen 24292
mp 201 24237 24293
intro 24294
dne 24295
mp 922 2416 24296
intro 24297
= 117 118
subst 24299 0 1 20910 20916
subst 10016 25 5 2416 24300
mp 37 2416 24301
intro 24302
dne 24303
mp 922 2416 24304
intro 24305
mp 197 24298 24306
intro 24307
dne 24308
mp 922 2416 24309
intro 24310
gen 24311
mp 112 2416 24312
intro 24313
dne 24314
intro 24315
intro 24316
gen 24317
gen 24318
mp 216 24236 24319
intro 24320
= 8 173
imp 24322 89
all 24323
imp 24324 89
imp 1126 24325
all 24326
imp 211 24327
all 24328
imp 102 89
imp 24330 255
all 24331
ind 211
mp 102 2416 15171
intro 24334
dne 24335
intro 24336
gen 24337
mp 24332 24333 24338
= 25 370
imp 24340 89
all 24341
imp 24342 89
spec 180 1 2416
spec 179 17 24344
spec 23899 1 2416
imp 1455 21676
spec 180 17 2416
spec 24347 1 24348
mp 126 24349 2416
subst 9729 198 5 16900 24350
mp 922 2416 24351
intro 24352
mp 1176 24346 24353
mp 1168 24345 24354
subst 17832 198 5 16900 24355
mp 24343 2416 24356
intro 24357
gen 24358
mp 201 24237 24359
intro 24360
dne 24361
mp 24325 2416 24362
intro 24363
spec 102 6 2416
subst 17761 0 1 20910 24365
mp 24325 2416 24366
intro 24367
mp 197 24364 24368
intro 24369
dne 24370
intro 24371
gen 24372
intro 24373
gen 24374
mp 24329 24339 24375
mp 212 24321 24376
intro 24377
imp 24190 89
= 6 198
imp 24380 89
all 24381
imp 24382 89
imp 24379 24383
imp 203 24384
all 24385
imp 5180 89
= 0 198
imp 24388 89
all 24389
imp 24390 89
imp 24387 24391
ind 203
mp 5180 2416 5198
intro 24394
dne 24395
intro 24396
mp 24392 24393 24397
= 198 198
spec 24381 1 2416
refl 198
law 24401
mp 24399 24400 24402
intro 24403
intro 24404
intro 24405
gen 24406
mp 24386 24398 24407
mp 204 24378 24408
intro 24409
mp 191 24222 2416
spec 115 1 2416
spec 114 5 24412
mp 463 24413 20503
mp 209 24411 24414
mp 11873 11874 24415
intro 24416
intro 24417
gen 24418
gen 24419
mp 195 24410 24420
intro 24421
nz 1
law 24423
= 24188 5186
+ 1 6
= 24426 5177
= 6 0
imp 24427 24428
+ 1 173
= 24430 13
= 173 5
imp 24431 24432
all 24433
spec 46 198 2416
spec 24434 0 24435
spec 24429 5 24436
= 24203 1
subst 16095 5 5186 21008 2416
+ 17 13720
= 24440 1
+ 17 358
= 24442 16105
spec 13811 51 13812
spec 24443 1 24444
subst 24441 15023 16092 16103 24445
= 24203 25
subst 24447 198 358 16159 24208
subst 24438 15022 16092 24446 24448
subst 24438 16092 7 16137 24449
subst 24438 7 5186 24439 24450
mp 24425 24437 24451
mp 24190 24424 24452
mp 89 2416 24453
intro 24454
gen 24455
mp 184 2416 24456
intro 24457
dne 24458
intro 24459
gen 24460
mp 187 24422 24461
intro 24462
spec 21694 1 2416
+ 370 5
= 24465 198
subst 432 5 25 20889 9458
= 24465 1
+ 51 42
s 25
s 140
= 1 24471
= 24471 1
+ 42 51
+ 665 51
= 24475 1
+ 1 16096
spec 15024 17 15026
+ 1 16114
+ 5 14543
= 24480 8
refl 24479
law 24482
subst 24481 16114 16096 16516 24483
= 20689 13809
spec 22 17 13502
spec 24485 51 24486
subst 24476 24479 24477 24484 24487
subst 24476 24477 24469 24478 24488
s 42
= 1 24475
+ 42 0
s 24492
+ 665 0
s 24494
= 24495 198
add0 42
law 24497
refl 24493
law 24499
subst 24496 24492 42 24498 24500
addS 42 0
law 24502
subst 24476 24493 24490 24501 24503
refl 24474
law 24505
subst 24491 24474 24490 24504 24506
= 24471 198
refl 24470
law 24509
subst 24508 25 42 20626 24510
subst 24473 24490 24474 24507 24511
subst 24473 24474 24469 24489 24512
subst 24472 24470 24469 24513 24510
+ 14343 5
= 24515 1
+ 51 140
= 24517 358
refl 16105
law 24519
subst 24518 25 42 20626 24520
= 24273 24255
spec 15566 17 15567
spec 24522 1 24523
subst 24516 16105 24469 24521 24524
= 24465 13
refl 174
law 24527
subst 24526 173 16096 16531 24528
subst 24468 16104 24469 24525 24529
subst 24468 24469 24470 24514 24530
subst 24466 25 5 24467 24531
mp 175 24464 24532
intro 24533
mp 21696 2416 24534
intro 24535
gen 24536
mp 112 2416 24537
intro 24538
dne 24539
intro 24540
gen 24541
gen 24542
mp 181 24463 24543
intro 24544
spec 135 1 2416
+ 118 5
= 24547 18
= 14268 118
= 11433 117
imp 24549 24550
= 11302 8
= 11301 5
imp 24552 24553
all 24554
spec 40 118 2416
spec 24555 17 24556
spec 24551 5 24557
+ 11433 17
= 24559 1
+ 1 665
+ 138 5
= 1 24562
= 24562 1
+ 617 5
= 24565 1
+ 5 11629
spec 32 117 13827
+ 17 11433
= 24569 25
refl 13809
law 24571
subst 24570 118 11629 24087 24572
+ 17 133
= 20698 24574
spec 13459 117 13460
spec 24575 1 24576
subst 24566 13809 24567 24573 24577
subst 24566 24567 24561 24568 24578
= 24562 13
refl 164
law 24581
subst 24580 140 665 23332 24582
subst 24564 20689 24561 24579 24583
subst 24563 164 24561 24584 24582
+ 11629 5
+ 20597 17
= 24587 1
+ 1 140
+ 5 138
= 24590 8
refl 24589
law 24592
subst 24591 140 665 23332 24593
+ 20597 1
= 24595 13979
spec 22 117 13502
spec 24596 5 24597
subst 24588 24589 24561 24594 24598
= 24559 42
refl 24547
law 24601
subst 24600 118 11629 24087 24602
subst 24560 24586 24561 24599 24603
subst 24560 24561 164 24585 24604
subst 24560 164 18 2416 24605
mp 24548 24558 24606
mp 119 24546 24607
intro 24608
mp 137 2416 24609
intro 24610
gen 24611
mp 167 2416 24612
intro 24613
dne 24614
intro 24615
gen 24616
gen 24617
gen 24618
mp 172 24545 24619
intro 24620
+ 2419 1
= 24622 151
imp 24623 89
all 24624
imp 24625 89
+ 2496 1
= 24627 2419
imp 24628 89
all 24629
imp 24630 89
+ 14181 333
+ 2419 24632
= 24633 151
spec 24629 24632 2416
+ 7472 64
+ 2496 24636
= 24637 2516
= 1 2130
refl 1329
law 24640
subst 24639 1329 132 2416 24641
subst 2502 132 1329 24642 2505
* 2130 5
+ 7472 24644
+ 2496 24645
* 2130 1
= 24646 24647
= 1 11433
refl 118
law 24650
subst 24649 118 17 2416 24651
subst 408 17 118 24652 9327
= 24646 1
+ 14181 7474
+ 5215 24655
+ 64 24656
* 1329 118
* 2130 11433
= 1 24659
= 24659 1
* 20604 11629
+ 17 748
* 24663 20597
= 24664 1
+ 64 14181
+ 5215 7474
+ 24666 24667
+ 2585 7472
* 132 748
+ 13402 24670
+ 24669 24671
= 24672 1
+ 14181 24667
+ 64 24674
+ 7472 24671
+ 2585 24676
= 24677 14219
+ 7472 13429
+ 13402 15551
= 24679 24680
spec 16575 5215 16576
spec 24681 7474 24682
refl 24675
law 24684
subst 24678 24674 24656 24683 24685
+ 24669 1
= 24687 24109
spec 14334 14181 14335
spec 24688 24667 24689
subst 24673 24675 24657 24686 24690
* 5 11629
* 297 11629
+ 24692 24693
* 17 20597
* 748 20597
+ 24695 24696
= 24697 1
+ 24666 24693
+ 24669 24696
= 24700 24687
= 24696 1
+ 300 2419
+ 749 2496
= 24704 1
+ 5215 2419
+ 13402 2496
= 24707 13429
spec 14043 117 14044
refl 24706
law 24710
subst 24708 2419 7474 24709 24711
+ 1 2496
= 24704 24713
refl 24703
law 24715
subst 24714 300 5215 14045 24716
subst 24705 24706 24667 24712 24717
* 748 8
+ 749 751
= 24719 24720
spec 23772 1 23773
spec 24721 117 24722
subst 24702 24703 24667 24718 24723
refl 24699
law 24725
subst 24701 24693 24667 24724 24726
+ 1 24696
= 24697 24728
= 24695 1
+ 59 14181
+ 69 7472
= 24732 16395
refl 24731
law 24734
subst 24733 59 64 15611 24735
spec 13570 1 13571
spec 72 117 24737
subst 24730 24731 24666 24736 24738
refl 24694
law 24740
subst 24729 24692 24666 24739 24741
subst 24698 24699 24668 24727 24742
* 24663 1
+ 70 751
= 24744 24745
* 140 1
+ 258 59
= 24747 24748
all 24749
spec 80 5 2416
spec 24750 297 24751
spec 24746 11629 24752
subst 24665 24694 24668 24743 24753
subst 24665 24668 24657 24691 24754
* 20604 118
* 24663 11433
= 24757 24744
refl 24756
law 24759
subst 24758 118 11629 24087 24760
* 1 11433
= 24659 24762
spec 13664 5 13665
refl 24658
law 24765
subst 24763 1329 20604 24764 24766
subst 24661 24756 24662 24761 24767
subst 24661 24662 24657 24755 24768
subst 24660 24658 24657 24769 24766
+ 5215 14181
+ 64 24771
+ 7474 24772
+ 13402 7472
+ 2585 24774
+ 24670 24775
= 24776 1
+ 7474 24771
+ 64 24778
+ 24670 24774
+ 2585 24780
= 24781 14219
= 24780 1
+ 7474 14181
+ 5215 24784
+ 24670 7472
+ 13402 24786
= 24787 13429
+ 24670 1
+ 1 24670
= 24789 24790
spec 15 7474 2416
spec 24791 14181 24792
refl 24785
law 24794
subst 24788 24784 24655 24793 24795
+ 24670 13429
+ 13402 24789
= 24797 24798
* 297 1364
+ 24800 8
+ 24800 1
+ 5 24802
= 24801 24803
all 24804
spec 34 7474 2416
spec 24805 5215 24806
spec 24799 14181 24807
subst 24783 24785 24656 24796 24808
refl 24779
law 24810
subst 24782 24778 24656 24809 24811
+ 24670 14219
+ 2585 24789
= 24813 24814
spec 24805 64 24806
spec 24815 24771 24816
subst 24777 24779 24657 24812 24817
* 1329 1
+ 14181 24819
+ 7474 24820
+ 24670 24645
= 24822 24789
= 24645 1
+ 64 5215
+ 14181 24825
+ 2585 13402
+ 7472 24827
= 24828 1
+ 14181 5215
+ 64 24830
+ 7472 13402
+ 2585 24832
= 24833 14219
spec 16396 5215 16397
refl 24831
law 24836
subst 24834 24830 24771 24835 24837
spec 24110 5215 24111
subst 24829 24831 24772 24838 24839
= 24645 15551
= 24644 1
* 20604 1
* 24663 5
= 24844 1
+ 59 300
+ 69 749
= 24847 1
+ 64 300
+ 2585 749
= 24850 14219
refl 24849
law 24852
subst 24851 300 5215 14045 24853
= 24847 14049
refl 24846
law 24856
subst 24855 59 64 15611 24857
subst 24848 24849 24825 24854 24858
spec 24746 1 24752
subst 24845 24846 24825 24859 24860
= 24644 64
refl 24819
law 24863
subst 24862 1329 20604 24764 24864
subst 24842 24843 24825 24861 24865
refl 24820
law 24867
subst 24841 24819 24825 24866 24868
subst 24824 24826 24772 24840 24869
refl 24821
law 24871
subst 24823 24820 24772 24870 24872
+ 1 24645
= 24646 24874
+ 2419 24820
refl 24876
law 24877
subst 24875 2419 7474 24709 24878
subst 24654 24821 24773 24873 24879
subst 24654 24773 24657 24818 24880
subst 24654 24657 24658 24770 24881
subst 24648 118 17 24653 24882
subst 24638 1329 132 24643 24883
mp 24634 24635 24884
intro 24885
mp 24631 2416 24886
intro 24887
gen 24888
mp 121 2416 24889
intro 24890
dne 24891
mp 24626 2416 24892
intro 24893
gen 24894
mp 136 2416 24895
intro 24896
dne 24897
intro 24898
intro 24899
gen 24900
gen 24901
gen 24902
gen 24903
mp 163 24621 24904
intro 24905
+ 928 1
= 24907 138
imp 24908 89
all 24909
imp 24910 89
+ 18573 1
= 24912 928
imp 24913 89
all 24914
imp 24915 89
+ 928 8
= 24917 138
spec 24914 8 2416
+ 18573 18
= 24920 11629
= 24920 20812
= 24920 1
+ 5 18706
+ 1 24924
+ 1329 118
+ 2130 11433
= 1 24927
= 24927 1
+ 20604 11629
+ 24663 20597
= 24931 1
+ 1 18706
+ 5 24933
spec 32 18706 13827
+ 297 11629
+ 5 24936
+ 748 20597
+ 17 24938
= 24939 25
= 24938 1
+ 1 928
+ 5 18573
= 24943 8
spec 13664 117 13665
refl 24942
law 24946
subst 24944 928 18706 24945 24947
+ 1364 8
+ 5 2010
= 24949 24950
all 24951
spec 34 297 2416
spec 24952 1 24953
spec 23011 117 24954
subst 24941 24942 24933 24948 24955
refl 24937
law 24957
subst 24940 24936 24933 24956 24958
+ 24663 1
+ 17 1765
= 24960 24961
spec 13459 297 13460
spec 24962 11629 24963
subst 24932 24937 24934 24959 24964
subst 24932 24934 24925 24935 24965
+ 20604 118
+ 24663 11433
= 24968 24960
refl 24967
law 24970
subst 24969 118 11629 24087 24971
+ 1 11433
= 24927 24973
refl 24926
law 24975
subst 24974 1329 20604 24764 24976
subst 24929 24967 24930 24972 24977
subst 24929 24930 24925 24966 24978
subst 24928 24926 24925 24979 24976
+ 18706 13
+ 21078 13511
= 24982 1
+ 1 20604
+ 117 24984
+ 5 24663
+ 132 24986
= 24987 1
+ 117 20604
+ 1 24989
+ 132 24663
+ 5 24991
= 24992 8
+ 132 25
= 24994 24574
spec 13970 5 13971
spec 24995 297 24996
refl 24990
law 24998
subst 24993 24989 24924 24997 24999
spec 13980 20604 13981
subst 24988 24990 24925 25000 25001
+ 297 13
+ 117 25003
+ 748 13511
+ 132 25005
= 25006 133
= 25005 1
+ 1 1329
+ 5 2130
= 25010 8
refl 25009
law 25012
subst 25011 1329 20604 24764 25013
spec 23011 5 24954
subst 25008 25009 24984 25014 25015
refl 25004
law 25017
subst 25007 25003 24984 25016 25018
+ 21078 1
+ 132 1765
= 25020 25021
= 23536 13967
all 25023
spec 23 117 2416
spec 25024 297 25025
spec 25022 13 25026
subst 24983 25004 24985 25019 25027
subst 24983 24985 24925 25002 25028
+ 18706 8
+ 21078 18
= 25031 25020
refl 25030
law 25033
subst 25032 8 13 13769 25034
+ 1 18
= 24920 25036
refl 24917
law 25038
subst 25037 928 18706 24945 25039
subst 24923 25030 24981 25035 25040
subst 24923 24981 24925 25029 25041
subst 24923 24925 24926 24980 25042
subst 24922 118 17 24653 25043
subst 24921 1329 132 24643 25044
mp 24918 24919 25045
intro 25046
mp 24916 2416 25047
intro 25048
gen 25049
mp 121 2416 25050
intro 25051
dne 25052
mp 24911 2416 25053
intro 25054
gen 25055
mp 136 2416 25056
intro 25057
dne 25058
intro 25059
intro 25060
gen 25061
gen 25062
gen 25063
gen 25064
mp 150 24906 25065
intro 25066
= 13978 17
spec 21274 8 2416
+ 297 18
= 25070 1
= 25070 13
= 1 11301
subst 25073 11433 117 2416 11440
subst 2518 117 11433 25074 2577
+ 1 20597
+ 11301 5
= 1 25077
= 25077 1
+ 11626 5
= 25080 1
+ 5 8895
spec 32 132 13827
+ 17 1329
= 25084 25
spec 13734 1 13735
refl 13979
law 25087
subst 25085 133 8895 25086 25088
+ 17 11350
= 20710 25090
spec 13459 132 13460
spec 25091 1 25092
subst 25081 13979 25082 25089 25093
subst 25081 25082 25076 25083 25094
= 25077 13
spec 13734 5 13735
refl 14268
law 25098
subst 25096 11433 20597 25097 25099
subst 25079 24595 25076 25095 25100
subst 25078 14268 25076 25101 25099
+ 132 13
+ 297 13511
= 25104 1
+ 5 11301
= 25106 8
refl 24973
law 25108
subst 25107 11433 20597 25097 25109
spec 23012 1 23013
spec 13969 5 25111
subst 25105 24973 25076 25110 25112
= 25070 11350
refl 13978
law 25115
subst 25114 8 13 13769 25116
subst 25071 25103 25076 25113 25117
subst 25071 25076 14268 25102 25118
subst 25072 11433 117 25075 25119
subst 25071 118 17 24653 25120
mp 25068 25069 25121
intro 25122
mp 21276 2416 25123
intro 25124
gen 25125
mp 121 2416 25126
intro 25127
dne 25128
mp 13029 2416 25129
intro 25130
gen 25131
mp 121 2416 25132
intro 25133
dne 25134
intro 25135
intro 25136
gen 25137
gen 25138
gen 25139
mp 131 25067 25140
intro 25141
spec 111 0 2416
= 16118 1
subst 25144 5 1 2416 16122
mp 5187 25143 25145
intro 25146
intro 25147
gen 25148
gen 25149
mp 116 25142 25150
intro 25151
= 16143 198
spec 105 51 2416
= 1 6
subst 25155 198 358 16159 24402
subst 16147 358 198 25156 16145
mp 25153 25154 25157
intro 25158
gen 25159
mp 108 25152 25160
intro 25161
spec 100 1 2416
mp 3 25163 21513
intro 25164
gen 25165
mp 103 25162 25166
intro 25167
= 5177 1
spec 95 0 2416
mp 25169 25170 5193
intro 25171
gen 25172
mp 98 25168 25173
intro 25174
* 1 0
= 25176 0
spec 90 0 2416
mul0 1
law 25179
mp 25177 25178 25180
intro 25181
gen 25182
mp 93 25175 25183
intro 25184
* 69 198
* 17 226
= 25186 25187
imp 84 25188
all 25189
* 59 0
* 5 25176
= 25191 25192
ind 84
* 69 0
= 25195 1
= 19834 70
= 1 19830
refl 25176
law 25199
subst 25198 25176 0 25180 25200
refl 19830
law 25202
subst 25197 0 25176 25201 25203
= 1 19834
subst 25205 19830 0 19842 25203
subst 5854 19830 25192 25204 25206
mul0 59
law 25208
subst 25196 0 25192 25207 25209
mp 25193 25194 25210
* 495 6
= 25212 1
+ 82 69
* 495 5
+ 25215 495
= 25216 1
+ 83 69
+ 16823 495
= 25219 1
+ 59 5
* 17 25221
+ 69 17
* 117 25223
= 25224 258
= 1 23984
mulS 5 1
law 25227
refl 226
law 25229
subst 25226 226 25221 25228 25230
refl 25222
law 25232
subst 25225 25221 226 25231 25233
= 1 25224
* 117 393
+ 16823 258
= 25236 25237
spec 14401 59 14402
spec 25238 5 25239
subst 25235 25222 25218 25240 25233
subst 25220 25222 25187 25234 25241
= 25216 15905
refl 25214
law 25244
subst 25243 82 83 2416 25245
subst 25217 25218 25187 25242 25246
mulS 69 1
law 25248
subst 25213 25214 25187 25247 25249
intro 25250
gen 25251
mp 25190 25211 25252
gen 25253
gen 25254
mp 87 25185 25255
intro 25256
* 638 5
= 25258 1
* 1 18
* 5 638
= 25261 1
+ 7798 64
+ 14181 2585
= 25264 1
+ 70 64
+ 153 2585
= 25267 21160
spec 66 1 2416
spec 65 5 25269
refl 25266
law 25271
subst 25268 64 59 25270 25272
= 25264 24063
spec 65 17 25269
refl 25263
law 25276
subst 25274 7798 70 25275 25277
subst 25265 25266 77 25273 25278
* 5 118
+ 14181 59
= 25280 25281
spec 73 17 13607
spec 25282 5 25283
subst 25262 25263 77 25279 25284
* 638 1
* 1 638
= 25286 25287
spec 66 18 2416
spec 25288 1 25289
subst 25259 25260 77 25285 25290
gen 25291
gen 25292
gen 25293
mp 81 25257 25294
intro 25295
* 17 24188
+ 69 225
= 25297 25298
imp 72 25299
all 25300
* 5 5177
+ 59 19830
= 25302 25303
ind 72
* 17 5186
= 25306 1
= 69 1
+ 59 0
+ 69 0
= 25310 393
refl 25309
law 25312
subst 25311 0 19830 25206 25313
= 1 25310
add0 59
law 25316
subst 25315 25309 59 25317 25313
subst 25308 25309 25303 25314 25318
= 25306 70
refl 25302
law 25321
subst 25320 5177 1 5193 25322
subst 25307 59 25303 25319 25323
mp 25304 25305 25324
* 117 24203
= 25326 1
* 17 9
* 117 24201
= 25329 1
+ 68 17
* 117 18
+ 25332 117
= 25333 1
+ 71 17
+ 495 153
+ 25336 117
= 25337 1
+ 70 17
+ 69 25339
+ 153 117
+ 495 25341
= 25342 496
mulS 17 1
law 25344
subst 23905 225 25339 25345 23907
refl 25340
law 25347
subst 25343 25339 225 25346 25348
+ 25336 1
+ 495 21160
= 25350 25351
+ 21557 1
+ 553 8
= 25353 25354
all 25355
spec 23 69 2416
spec 25356 70 25357
spec 25352 17 25358
subst 25338 25340 25298 25349 25359
= 25333 11629
refl 25331
law 25362
subst 25361 68 71 2416 25363
subst 25334 25335 25298 25360 25364
mulS 17 8
law 25366
subst 25330 25331 25298 25365 25367
= 25326 258
refl 25297
law 25370
subst 25369 24188 9 24206 25371
subst 25327 25328 25298 25368 25372
intro 25373
gen 25374
mp 25301 25325 25375
gen 25376
gen 25377
mp 75 25296 25378
intro 25379
= 226 17673
imp 65 25381
all 25382
= 25176 48
ind 65
= 19830 1
subst 25386 0 48 5727 25180
mp 25384 25385 25387
= 23984 1
= 25223 1
+ 64 5
= 1 10764
spec 62 1 2416
spec 61 5 25393
refl 17673
law 25395
subst 25392 17673 25391 25394 25396
= 25223 42
refl 25221
law 25399
subst 25398 59 64 2416 25400
subst 25390 25391 17673 25397 25401
subst 25389 25221 17673 25402 25228
intro 25403
gen 25404
mp 25383 25388 25405
gen 25406
mp 67 25380 25407
intro 25408
* 6 198
+ 226 198
= 25410 25411
imp 61 25412
all 25413
+ 25176 0
= 22659 25415
ind 61
= 22663 1
= 1 19831
add0 25176
law 25420
refl 25415
law 25422
subst 25419 25415 25176 25421 25423
subst 5854 25176 25415 25424 25201
subst 25418 0 25415 25425 22667
mp 25416 25417 25426
* 173 6
= 25428 1
+ 966 173
= 25430 1
+ 60 6
+ 69 5
+ 25433 173
= 25434 1
+ 60 5
s 25436
+ 25433 17
s 25438
= 25439 1
+ 25221 1
s 25441
+ 25223 5
s 25443
= 25444 1
+ 25221 198
+ 25223 6
= 25447 24426
refl 25446
law 25449
subst 25448 25221 226 25231 25450
= 1 25447
addS 25221 1
law 25453
subst 25452 25446 25442 25454 25450
subst 25445 25446 25411 25451 25455
= 25439 198
+ 25433 1
+ 393 5
= 25458 25459
+ 1299 1
+ 496 5
= 25461 25462
all 25463
spec 29 59 2416
spec 25464 1 25465
spec 25460 5 25466
refl 25437
law 25468
subst 25457 25436 25441 25467 25469
subst 25440 25442 25411 25456 25470
addS 60 5
law 25472
subst 25435 25437 25411 25471 25473
= 25430 24430
subst 25475 58 60 2416 22784
subst 25431 25432 25411 25474 25476
mulS 6 1
law 25478
subst 25429 22782 25411 25477 25479
intro 25480
gen 25481
mp 25414 25427 25482
gen 25483
mp 63 25409 25484
intro 25485
* 51 198
= 25487 198
imp 56 25488
all 25489
* 51 0
= 25491 0
ind 56
mul0 51
law 25494
mp 25492 25493 25495
* 51 6
= 25497 1
+ 55 51
+ 931 51
= 25500 1
+ 55 0
s 25502
+ 931 0
s 25504
= 25505 1
s 55
= 932 198
refl 25507
law 25509
subst 25508 55 1 2416 25510
= 25505 198
add0 55
law 25513
refl 25503
law 25515
subst 25512 25502 55 25514 25516
subst 25506 25507 198 25511 25517
addS 55 0
law 25519
subst 25501 25503 198 25518 25520
mulS 51 1
law 25522
subst 25498 25499 198 25521 25523
intro 25524
gen 25525
mp 25490 25496 25526
mp 57 25486 25527
intro 25528
= 13553 1
+ 25176 1
+ 19830 5
= 25532 1
= 25532 13
refl 25531
law 25535
subst 25534 25176 0 25180 25536
subst 25533 2 1 21513 25537
mulS 1 0
law 25539
subst 25530 25531 1 25538 25540
gen 25541
mp 54 25529 25542
intro 25543
* 0 198
= 25545 0
imp 49 25546
all 25547
* 0 0
= 25549 0
ind 49
mul0 0
law 25552
mp 25550 25551 25553
* 0 6
= 25555 1
+ 48 0
+ 695 0
= 25558 1
add0 48
law 25560
subst 25559 48 0 2416 25561
mulS 0 1
law 25563
subst 25556 25557 0 25562 25564
intro 25565
gen 25566
mp 25548 25554 25567
mp 50 25544 25568
intro 25569
= 118 25
imp 25571 9317
= 133 8
imp 25573 19932
all 25574
spec 40 17 2416
spec 25575 5 25576
spec 25572 1 25577
= 665 1
spec 14 5 16144
subst 25579 13 8 25580 2416
subst 20896 42 8 25581 20626
mp 36 25578 25582
intro 25583
gen 25584
gen 25585
gen 25586
mp 47 25570 25587
intro 25588
+ 17 198
= 25590 24188
imp 25591 37
imp 38 25592
all 25593
= 5186 5177
imp 25595 109
ind 38
subst 25144 5177 1 5193 2416
subst 569 5186 1 25598 21008
intro 25599
mp 25596 25597 25600
= 24470 9
inj 25 8
law 25603
+ 117 6
= 25605 1
subst 25606 24188 9 24206 2416
= 1 25605
addS 17 1
law 25609
refl 25590
law 25611
subst 25608 25590 24470 25610 25612
subst 24473 25590 9 25607 25613
mp 25602 25604 25614
mp 36 2416 25615
intro 25616
intro 25617
gen 25618
mp 25594 25601 25619
gen 25620
gen 25621
mp 41 25589 25622
intro 25623
+ 117 18
= 25625 1
+ 638 5
= 25627 1
+ 13511 1
= 655 14246
spec 13459 17 13460
spec 25630 1 25631
= 25627 13
refl 19
law 25634
subst 25633 18 13511 20675 25635
subst 25628 25629 31 25632 25636
= 1 25627
= 2187 14245
spec 14270 5 14271
spec 25639 1 25640
subst 25638 19 20 25641 25635
subst 25626 19 31 25637 25642
gen 25643
gen 25644
gen 25645
mp 35 25624 25646
intro 25647
+ 17 13
+ 140 17
= 1 25650
spec 14270 1 14271
spec 13458 5 25652
refl 26
law 25654
subst 25651 26 25649 25653 25655
= 25625 118
refl 20
law 25658
subst 25657 8 13 13769 25659
subst 25626 25649 26 25656 25660
subst 25628 20 26 25661 25641
gen 25662
gen 25663
gen 25664
mp 30 25648 25665
intro 25666
+ 18 198
+ 17 24188
= 25668 25669
imp 21 25670
all 25671
+ 8 0
+ 5 5177
= 25673 25674
ind 21
+ 18 0
= 25677 1
= 18 25
= 1 5186
refl 5177
law 25681
subst 25680 5177 1 5193 25682
subst 25679 1 5177 25683 21010
add0 8
law 25685
subst 25678 8 25674 25684 25686
mp 25675 25676 25687
+ 638 6
= 25689 1
s 19
s 25627
= 25692 1
s 20
s 25625
= 25695 1
+ 17 9
+ 117 24201
= 25698 118
refl 25697
law 25700
subst 25699 9 24188 24209 25701
= 1 25698
addS 17 8
law 25704
subst 25703 25697 25694 25705 25701
subst 25696 25697 25669 25702 25706
= 25692 198
refl 25691
law 25709
subst 25708 19 20 2416 25710
subst 25693 25694 25669 25707 25711
addS 18 1
law 25713
subst 25690 25691 25669 25712 25714
intro 25715
gen 25716
mp 25672 25688 25717
gen 25718
gen 25719
mp 24 25667 25720
intro 25721
= 24188 16087
imp 14 25723
all 25724
= 5177 2
ind 14
= 1 23526
refl 2
law 25729
subst 25728 2 1 21513 25730
subst 5187 1 2 25731 5193
mp 25726 25727 25732
s 13
= 1 16090
spec 11 1 2416
spec 10 5 25736
subst 25735 16087 25734 25737 16161
= 24201 198
refl 9
law 25740
subst 25739 8 13 2416 25741
subst 24202 25734 16087 25738 25742
subst 24438 9 16087 25743 24206
intro 25744
gen 25745
mp 25725 25733 25746
gen 25747
mp 16 25722 25748
intro 25749
+ 6 198
s 24188
= 25751 25752
imp 10 25753
all 25754
+ 198 0
= 25756 16148
ind 10
+ 6 0
= 25759 1
subst 24380 1 5177 25683 24402
add0 198
law 25762
subst 25760 198 16148 25761 25763
mp 25757 25758 25764
+ 173 6
= 25766 1
s 7
s 16093
= 25769 1
s 9
s 24201
= 25772 198
refl 25771
law 25774
subst 25773 9 24188 24209 25775
= 25769 198
refl 25768
law 25778
subst 25777 7 9 2416 25779
subst 25770 25771 25752 25776 25780
addS 6 1
law 25782
subst 25767 25768 25752 25781 25783
intro 25784
gen 25785
mp 25755 25765 25786
gen 25787
mp 12 25750 25788
intro 25789
+ 0 198
= 25791 198
imp 3 25792
all 25793
= 19837 0
ind 3
mp 25795 25796 19839
+ 0 6
= 25798 1
s 2
s 23526
= 25801 198
refl 25800
law 25803
subst 25802 2 1 2416 25804
addS 0 1
law 25806
subst 25799 25800 198 25805 25807
intro 25808
gen 25809
mp 25794 25797 25810
mp 4 25790 25811"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, ((n1 = (n7 + n7)) → False)) → False) → ((((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((n1 + n3) = n0)) → ((((∀ n7 : Nat, (((n0 + n7) = n1) → False)) → False) → (n3 = 0)) → False)) → False) → ((((((∀ n7 : Nat, ((((Nat.succ n0) + n7) = n1) → False)) → False) → (n4 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n0) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n0) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n0) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n4) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((∀ n9 : Nat, ((((((((∀ n10 : Nat, ((((Nat.succ n0) + n10) = (n1 + n2)) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, ((((n1 + n2) + n10) = n0) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, ((((((n1 + n2) + n10) = n0) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n0) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (n1 + n2)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → (n7 = n9)) → (((((∀ n10 : Nat, (((n1 + n2) = (n10 + n10)) → False)) → False) → False) → (n7 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n9 : Nat, ((((Nat.succ (n1 + n2)) + n9) = n1) → False)) → False) → (n8 = 0)) → ((((∀ n9 : Nat, (((n1 + n9) = (n1 + n2)) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((((n1 + n9) = (n1 + n2)) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (n1 + n2)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n1) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, (∀ n16 : Nat, (((∀ n17 : Nat, ((((Nat.succ n15) + n17) = n9) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, ((((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n17 : Nat, ((n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))) → False)) → False) → False)) → False))))) → (((((∀ n15 : Nat, ((((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n11 * n12) * n8) = n10) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n5 = (n7 * n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n3) + n8) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n3) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n3) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n3) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → (n6 = n7)) → (((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → False) → (n6 = 0)) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n4 * n6)))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (n1 = (n7 + n7))) → ((((∃ n7 : Nat, ((n1 + n7) = n0)) → ((n1 + n3) = n0)) ∧ ((∃ n7 : Nat, ((n0 + n7) = n1)) → (n3 = 0))) → ((((∃ n7 : Nat, (((Nat.succ n0) + n7) = n1)) → (n4 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n0)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n0) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n0)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n0) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n4) = n8))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, ((∃ n9 : Nat, ((((∃ n10 : Nat, (((Nat.succ n0) + n10) = (n1 + n2))) → (n9 = 0)) ∧ ((∃ n10 : Nat, (((n1 + n2) + n10) = n0)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, ((((n1 + n2) + n10) = n0) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n0)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n0) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = (n1 + n2))) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ (n1 + n2)) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ (n1 + n2)) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → (n7 = n9)) ∧ (((∃ n10 : Nat, ((n1 + n2) = (n10 + n10))) → False) → (n7 = 0))))) ∧ ((((∃ n9 : Nat, (((Nat.succ (n1 + n2)) + n9) = n1)) → (n8 = 0)) ∧ ((∃ n9 : Nat, ((n1 + n9) = (n1 + n2))) → (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (((n1 + n9) = (n1 + n2)) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = (n1 + n2))) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (n1 + n2)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (n1 + n2)) * n14))) + n10)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n1)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ n1) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n1) * n14))) + n11)))))))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ (Nat.succ 0)) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + (Nat.succ 0))))) ∧ ((∀ n15 : Nat, (∀ n16 : Nat, ((∃ n17 : Nat, (((Nat.succ n15) + n17) = n9)) → (((∃ n17 : Nat, (((Nat.succ n16) + n17) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) → ((∃ n17 : Nat, (((Nat.succ ((Nat.succ n15) * n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n17 : Nat, (n13 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + ((Nat.succ n15) * n16))))))))) ∧ ((∃ n15 : Nat, (((Nat.succ n12) + n15) = (Nat.succ ((Nat.succ n9) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ n9) * n14))) + n12)))))))) ∧ (((n11 * n12) * n8) = n10))))))))))) ∧ (n5 = (n7 * n8)))))) → ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n3) + n8) = n2)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n3)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n3) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n3)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n3) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n3) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → (n6 = n7)) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → False) → (n6 = 0))))) → (n5 = (n4 * n6)))))))))))))) :=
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
