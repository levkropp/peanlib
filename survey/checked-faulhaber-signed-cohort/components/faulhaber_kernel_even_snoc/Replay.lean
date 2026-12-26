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
v n4
s 22
+ 23 2
v n5
s 25
* 26 4
s 27
= 24 28
imp 29 8
all 30
imp 31 8
* 2 28
+ 33 22
= 12 34
imp 35 8
all 36
imp 37 8
imp 38 8
imp 32 39
imp 40 8
s 4
+ 42 2
v n6
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
v n3
s 51
* 52 22
s 53
= 50 54
imp 55 8
all 56
imp 57 8
* 2 54
+ 59 12
= 25 60
imp 61 8
all 62
imp 63 8
imp 64 8
imp 58 65
imp 66 8
v n13
s 68
+ 69 2
= 70 44
imp 71 8
all 72
imp 73 8
= 2 0
imp 74 75
+ 44 2
= 77 68
imp 78 8
all 79
imp 80 8
v n9
+ 82 51
v n16
= 83 84
s 1
+ 86 2
= 87 6
imp 88 8
all 89
imp 90 8
+ 13 1
= 12 92
imp 93 8
all 94
imp 95 8
imp 96 8
imp 91 97
imp 98 8
v n21
= 50 100
imp 101 8
all 102
imp 103 8
* 49 51
s 105
= 43 106
imp 107 8
all 108
imp 109 8
* 2 106
+ 111 4
= 22 112
imp 113 8
all 114
imp 115 8
imp 116 8
imp 110 117
imp 118 8
* 49 4
s 120
+ 121 2
s 49
* 123 51
s 124
= 122 125
imp 126 8
all 127
imp 128 8
* 2 125
+ 130 120
= 22 131
imp 132 8
all 133
imp 134 8
imp 135 8
imp 129 136
imp 137 8
imp 119 138
imp 104 139
all 140
all 141
+ 26 2
v n19
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 25
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 142 161
imp 162 8
imp 163 8
imp 99 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
v n14
= 50 173
imp 174 8
all 175
imp 176 8
imp 177 139
all 178
all 179
v n12
s 181
* 182 4
s 183
= 24 184
imp 185 8
all 186
imp 187 8
* 2 184
+ 189 22
= 12 190
imp 191 8
all 192
imp 193 8
imp 194 8
imp 188 195
imp 196 8
imp 197 8
imp 180 198
imp 199 8
imp 200 8
imp 99 201
imp 202 8
imp 203 8
all 204
imp 205 8
imp 206 8
all 207
imp 208 8
v n8
= 50 210
imp 211 8
all 212
imp 213 8
imp 214 139
all 215
all 216
+ 52 2
s 44
* 219 4
s 220
= 218 221
imp 222 8
all 223
imp 224 8
* 2 221
+ 226 51
= 12 227
imp 228 8
all 229
imp 230 8
imp 231 8
imp 225 232
imp 233 8
imp 234 8
imp 217 235
imp 236 8
imp 237 8
imp 99 238
imp 239 8
imp 240 8
all 241
imp 242 8
imp 243 8
all 244
imp 245 8
* 4 2
* 247 22
= 248 12
imp 249 8
imp 246 250
imp 251 8
imp 252 8
imp 209 253
imp 254 8
imp 255 8
imp 172 256
imp 257 8
imp 258 8
imp 85 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
imp 267 8
all 268
imp 269 8
imp 270 8
all 271
imp 272 8
imp 81 273
imp 274 8
imp 76 275
imp 276 8
+ 2 2
= 44 278
imp 279 8
all 280
imp 281 8
= 12 2
imp 282 283
imp 282 8
= 12 0
imp 285 286
imp 287 8
imp 284 288
imp 289 8
imp 290 8
imp 277 291
imp 292 8
imp 293 8
all 294
imp 295 8
v n11
= 143 297
imp 298 8
all 299
imp 300 8
imp 301 75
+ 297 2
= 303 25
imp 304 8
all 305
imp 306 8
+ 173 51
= 308 210
= 50 68
imp 310 8
all 311
imp 312 8
imp 313 139
all 314
all 315
s 297
* 317 4
s 318
= 143 319
imp 320 8
all 321
imp 322 8
* 2 319
+ 324 25
= 12 325
imp 326 8
all 327
imp 328 8
imp 329 8
imp 323 330
imp 331 8
imp 332 8
imp 316 333
imp 334 8
imp 335 8
imp 99 336
imp 337 8
imp 338 8
all 339
imp 340 8
imp 341 8
all 342
imp 343 8
= 50 144
imp 345 8
all 346
imp 347 8
imp 348 139
all 349
all 350
v n17
s 352
* 353 4
s 354
= 24 355
imp 356 8
all 357
imp 358 8
* 2 355
+ 360 22
= 12 361
imp 362 8
all 363
imp 364 8
imp 365 8
imp 359 366
imp 367 8
imp 368 8
imp 351 369
imp 370 8
imp 371 8
imp 99 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 377 8
all 378
imp 379 8
imp 380 253
imp 381 8
imp 382 8
imp 344 383
imp 384 8
imp 385 8
imp 309 386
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
imp 397 8
all 398
imp 399 8
imp 307 400
imp 401 8
imp 302 402
imp 403 8
= 12 247
imp 405 8
imp 404 406
imp 407 8
imp 408 8
imp 296 409
imp 410 8
imp 411 8
all 412
imp 413 8
imp 414 8
all 415
imp 416 8
+ 12 4
s 418
+ 419 2
s 52
* 421 22
s 422
= 420 423
imp 424 8
all 425
imp 426 8
* 2 423
+ 428 418
= 25 429
imp 430 8
all 431
imp 432 8
imp 433 8
imp 427 434
imp 435 8
imp 436 8
imp 417 437
imp 438 8
imp 439 8
imp 67 440
imp 441 8
imp 442 8
all 443
imp 444 8
imp 445 8
all 446
imp 447 8
imp 48 448
all 449
imp 450 8
imp 41 451
imp 452 8
imp 453 8
imp 21 454
imp 455 8
imp 456 8
all 457
imp 458 8
imp 459 8
all 460
imp 461 8
s 210
+ 463 2
= 464 44
imp 465 8
all 466
imp 467 8
imp 468 75
= 77 210
imp 470 8
all 471
imp 472 8
= 83 297
= 50 84
imp 475 8
all 476
imp 477 8
imp 478 139
all 479
all 480
s 173
* 482 4
s 483
= 143 484
imp 485 8
all 486
imp 487 8
* 2 484
+ 489 25
= 12 490
imp 491 8
all 492
imp 493 8
imp 494 8
imp 488 495
imp 496 8
imp 497 8
imp 481 498
imp 499 8
imp 500 8
imp 99 501
imp 502 8
imp 503 8
all 504
imp 505 8
imp 506 8
all 507
imp 508 8
imp 509 256
imp 510 8
imp 511 8
imp 474 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 8
all 518
imp 519 8
imp 520 8
all 521
imp 522 8
imp 523 8
all 524
imp 525 8
imp 473 526
imp 527 8
imp 469 528
imp 529 8
imp 530 291
imp 531 8
imp 532 8
all 533
imp 534 8
= 143 44
imp 536 8
all 537
imp 538 8
imp 539 75
= 77 25
imp 541 8
all 542
imp 543 8
= 83 210
imp 344 256
imp 546 8
imp 547 8
imp 545 548
imp 549 8
imp 550 8
all 551
imp 552 8
imp 553 8
all 554
imp 555 8
imp 556 8
all 557
imp 558 8
imp 559 8
all 560
imp 561 8
imp 544 562
imp 563 8
imp 540 564
imp 565 8
imp 566 406
imp 567 8
imp 568 8
imp 535 569
imp 570 8
imp 571 8
all 572
imp 573 8
imp 574 8
all 575
imp 576 8
+ 22 51
s 578
+ 579 2
s 26
* 581 4
s 582
= 580 583
imp 584 8
all 585
imp 586 8
* 2 583
+ 588 578
= 12 589
imp 590 8
all 591
imp 592 8
imp 593 8
imp 587 594
imp 595 8
= 43 219
imp 597 8
all 598
imp 599 8
imp 600 448
all 601
imp 602 8
imp 596 603
imp 604 8
imp 605 8
imp 21 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 577 614
imp 462 615
all 616
all 617
all 618
all 619
all 620"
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
+ 51 1
= 216 6
imp 217 89
all 218
imp 219 89
all 220
= 216 17
imp 222 89
all 223
imp 224 89
= 216 5
imp 226 89
all 227
imp 228 89
= 216 69
imp 230 89
all 231
imp 232 89
imp 229 233
imp 225 234
all 235
all 236
* 112 1
= 238 17
imp 239 89
all 240
imp 241 89
= 238 69
imp 243 89
all 244
imp 245 89
imp 242 246
all 247
all 248
all 249
imp 173 108
all 251
all 252
= 25 69
imp 254 89
all 255
imp 256 89
imp 229 257
all 258
all 259
= 8 112
imp 261 89
all 262
imp 263 89
= 59 17
imp 265 89
all 266
imp 267 89
imp 264 268
imp 229 269
all 270
imp 121 89
imp 271 272
imp 273 89
imp 274 89
imp 229 275
imp 276 89
imp 277 89
all 278
imp 279 89
all 280
all 281
s 112
= 7 283
imp 284 89
all 285
imp 286 89
* 283 1
+ 288 5
= 289 17
imp 290 89
all 291
imp 292 89
imp 293 89
imp 287 294
imp 295 89
imp 296 89
all 297
imp 298 89
all 299
all 300
* 168 112
s 302
= 7 303
imp 304 89
all 305
imp 306 89
* 303 1
+ 308 5
= 309 127
imp 310 89
all 311
imp 312 89
imp 313 89
imp 307 314
imp 315 89
* 1 303
+ 317 5
= 127 318
imp 319 89
all 320
imp 321 89
imp 322 89
imp 307 323
imp 324 89
imp 316 325
all 326
all 327
all 328
all 329
imp 325 89
all 331
imp 332 89
all 333
all 334
all 335
imp 229 197
all 337
* 5 5
* 5 339
s 340
= 58 341
imp 342 89
all 343
imp 344 89
imp 229 345
all 346
* 112 17
* 348 59
* 148 70
= 349 350
all 351
all 352
all 353
all 354
= 216 127
imp 356 89
all 357
imp 358 89
= 8 127
imp 360 89
all 361
imp 362 89
v n5
= 59 364
imp 365 89
all 366
imp 367 89
imp 363 368
imp 229 369
all 370
= 25 112
imp 372 89
all 373
imp 374 89
= 7 17
imp 376 89
all 377
imp 378 89
* 168 364
s 380
* 381 5
* 283 364
s 383
* 384 1
s 385
= 382 386
imp 387 89
all 388
imp 389 89
imp 390 89
all 391
imp 392 89
imp 379 393
imp 375 394
imp 371 395
imp 359 396
all 397
all 398
all 399
all 400
s 70
* 5 402
+ 403 1
* 17 404
s 405
s 69
* 407 402
= 406 408
all 409
all 410
all 411
= 59 112
imp 413 89
all 414
imp 415 89
imp 204 416
imp 229 417
all 418
= 7 112
imp 420 89
all 421
imp 422 89
* 6 127
s 424
* 425 1
* 283 127
s 427
* 428 17
s 429
= 426 430
imp 431 89
all 432
imp 433 89
imp 423 434
all 435
imp 436 89
all 437
imp 438 89
imp 419 439
imp 225 440
all 441
all 442
s 288
+ 348 5
* 444 445
+ 17 446
* 1 445
+ 448 17
* 449 283
+ 450 5
= 447 451
all 452
all 453
all 454
all 455
= 169 428
imp 457 89
all 458
imp 459 89
* 1 428
+ 461 17
= 364 462
imp 463 89
all 464
imp 465 89
imp 466 89
imp 460 467
imp 468 89
* 428 1
= 470 5
imp 471 89
all 472
imp 473 89
+ 364 5
= 475 462
imp 476 89
all 477
imp 478 89
imp 479 89
imp 460 480
imp 481 89
imp 474 482
imp 469 483
all 484
all 485
all 486
all 487
all 488
= 216 112
imp 490 89
all 491
imp 492 89
= 59 127
imp 494 89
all 495
imp 496 89
imp 264 497
imp 229 498
all 499
= 5 462
imp 501 89
all 502
imp 503 89
imp 504 89
imp 460 505
imp 506 89
= 169 364
imp 508 89
all 509
imp 510 89
v n6
* 168 512
s 513
= 7 514
imp 515 89
all 516
imp 517 89
v n7
* 1 514
+ 520 5
= 519 521
imp 522 89
all 523
imp 524 89
imp 525 89
imp 518 526
imp 527 89
= 112 521
imp 529 89
all 530
imp 531 89
imp 532 89
imp 518 533
imp 534 89
imp 528 535
imp 511 536
all 537
all 538
imp 539 89
imp 507 540
imp 541 89
imp 542 89
all 543
imp 544 89
imp 264 545
imp 500 546
imp 493 547
all 548
all 549
all 550
all 551
imp 325 363
all 553
all 554
all 555
all 556
imp 200 379
all 558
all 559
s 127
+ 561 1
s 364
= 562 563
imp 564 89
all 565
imp 566 89
* 561 5
+ 568 112
= 569 364
* 561 1
+ 571 17
= 572 364
imp 573 204
imp 570 574
imp 567 575
all 576
all 577
all 578
all 579
all 580
all 581
= 169 283
imp 583 89
all 584
imp 585 89
+ 288 17
= 587 127
imp 588 89
all 589
imp 590 89
imp 591 89
imp 586 592
imp 593 89
= 289 127
imp 595 89
all 596
imp 597 89
imp 598 89
imp 287 599
imp 600 89
imp 601 104
imp 594 602
all 603
all 604
all 605
all 606
imp 325 316
all 608
all 609
all 610
all 611
= 7 428
imp 613 89
all 614
imp 615 89
+ 461 5
= 364 617
imp 618 89
all 619
imp 620 89
imp 621 89
imp 616 622
imp 623 89
imp 624 104
imp 469 625
all 626
all 627
all 628
all 629
all 630
= 128 5
imp 632 89
all 633
imp 634 89
* 168 127
s 636
= 7 637
imp 638 89
all 639
imp 640 89
* 1 637
+ 642 5
= 112 643
imp 644 89
all 645
imp 646 89
imp 647 89
imp 641 648
imp 649 89
imp 528 650
imp 511 651
all 652
all 653
imp 654 89
all 655
imp 656 89
imp 635 657
imp 271 658
imp 229 659
all 660
all 661
all 662
all 663
+ 283 1
s 568
= 665 666
imp 667 89
all 668
imp 669 89
* 1 666
+ 671 112
= 17 672
imp 673 89
all 674
imp 675 89
imp 676 89
imp 670 677
imp 678 89
= 169 512
imp 680 89
all 681
imp 682 89
* 168 519
s 684
= 7 685
imp 686 89
all 687
imp 688 89
v n8
* 1 685
+ 691 5
= 690 692
imp 693 89
all 694
imp 695 89
imp 696 89
imp 689 697
imp 698 89
imp 699 325
imp 683 700
all 701
all 702
imp 703 89
imp 679 704
imp 705 89
imp 706 89
all 707
imp 708 89
imp 709 89
all 710
imp 711 89
all 712
all 713
all 714
all 715
* 51 5
s 717
= 216 718
imp 719 89
all 720
imp 721 89
* 1 718
+ 723 0
= 17 724
imp 725 89
all 726
imp 727 89
imp 728 89
imp 722 729
imp 730 89
* 563 5
s 732
= 562 733
imp 734 89
all 735
imp 736 89
* 1 733
+ 738 127
= 17 739
imp 740 89
all 741
imp 742 89
imp 743 89
imp 737 744
imp 745 89
= 7 512
imp 747 89
all 748
imp 749 89
v n13
s 751
+ 752 1
= 753 512
imp 754 89
all 755
imp 756 89
imp 757 191
+ 512 1
= 759 751
imp 760 89
all 761
imp 762 89
v n9
+ 764 112
v n16
= 765 766
s 51
+ 768 1
= 769 718
imp 770 89
all 771
imp 772 89
+ 723 51
= 17 774
imp 775 89
all 776
imp 777 89
imp 778 89
imp 773 779
imp 780 89
v n21
= 169 782
imp 783 89
all 784
imp 785 89
* 168 5
s 787
+ 788 1
s 168
* 790 112
s 791
= 789 792
imp 793 89
all 794
imp 795 89
* 1 792
+ 797 787
= 127 798
imp 799 89
all 800
imp 801 89
imp 802 89
imp 796 803
imp 804 89
imp 325 805
imp 786 806
all 807
all 808
+ 563 1
v n19
s 811
* 812 5
s 813
= 810 814
imp 815 89
all 816
imp 817 89
* 1 814
+ 819 364
= 17 820
imp 821 89
all 822
imp 823 89
imp 824 89
imp 818 825
imp 826 89
imp 827 89
imp 809 828
imp 829 89
imp 830 89
imp 781 831
imp 832 89
imp 833 89
all 834
imp 835 89
imp 836 89
all 837
imp 838 89
v n14
= 169 840
imp 841 89
all 842
imp 843 89
imp 844 806
all 845
all 846
v n12
s 848
* 849 5
s 850
= 562 851
imp 852 89
all 853
imp 854 89
* 1 851
+ 856 127
= 17 857
imp 858 89
all 859
imp 860 89
imp 861 89
imp 855 862
imp 863 89
imp 864 89
imp 847 865
imp 866 89
imp 867 89
imp 781 868
imp 869 89
imp 870 89
all 871
imp 872 89
imp 873 89
all 874
imp 875 89
= 169 690
imp 877 89
all 878
imp 879 89
imp 880 806
all 881
all 882
s 512
* 884 5
s 885
= 665 886
imp 887 89
all 888
imp 889 89
* 1 886
+ 891 112
= 17 892
imp 893 89
all 894
imp 895 89
imp 896 89
imp 890 897
imp 898 89
imp 899 89
imp 883 900
imp 901 89
imp 902 89
imp 781 903
imp 904 89
imp 905 89
all 906
imp 907 89
imp 908 89
all 909
imp 910 89
* 59 127
= 912 17
imp 913 89
imp 911 914
imp 915 89
imp 916 89
imp 876 917
imp 918 89
imp 919 89
imp 839 920
imp 921 89
imp 922 89
imp 767 923
imp 924 89
imp 925 89
all 926
imp 927 89
imp 928 89
all 929
imp 930 89
imp 931 89
all 932
imp 933 89
imp 934 89
all 935
imp 936 89
imp 763 937
imp 938 89
imp 758 939
imp 940 89
+ 1 1
= 512 942
imp 943 89
all 944
imp 945 89
= 17 1
imp 946 947
imp 946 89
= 17 0
imp 949 950
imp 951 89
imp 948 952
imp 953 89
imp 954 89
imp 941 955
imp 956 89
imp 957 89
all 958
imp 959 89
v n11
= 810 961
imp 962 89
all 963
imp 964 89
imp 965 191
+ 961 1
= 967 364
imp 968 89
all 969
imp 970 89
+ 840 112
= 972 690
= 169 751
imp 974 89
all 975
imp 976 89
imp 977 806
all 978
all 979
s 961
* 981 5
s 982
= 810 983
imp 984 89
all 985
imp 986 89
* 1 983
+ 988 364
= 17 989
imp 990 89
all 991
imp 992 89
imp 993 89
imp 987 994
imp 995 89
imp 996 89
imp 980 997
imp 998 89
imp 999 89
imp 781 1000
imp 1001 89
imp 1002 89
all 1003
imp 1004 89
imp 1005 89
all 1006
imp 1007 89
= 169 811
imp 1009 89
all 1010
imp 1011 89
imp 1012 806
all 1013
all 1014
v n17
s 1016
* 1017 5
s 1018
= 562 1019
imp 1020 89
all 1021
imp 1022 89
* 1 1019
+ 1024 127
= 17 1025
imp 1026 89
all 1027
imp 1028 89
imp 1029 89
imp 1023 1030
imp 1031 89
imp 1032 89
imp 1015 1033
imp 1034 89
imp 1035 89
imp 781 1036
imp 1037 89
imp 1038 89
all 1039
imp 1040 89
imp 1041 89
all 1042
imp 1043 89
imp 1044 917
imp 1045 89
imp 1046 89
imp 1008 1047
imp 1048 89
imp 1049 89
imp 973 1050
imp 1051 89
imp 1052 89
all 1053
imp 1054 89
imp 1055 89
all 1056
imp 1057 89
imp 1058 89
all 1059
imp 1060 89
imp 1061 89
all 1062
imp 1063 89
imp 971 1064
imp 1065 89
imp 966 1066
imp 1067 89
= 17 59
imp 1069 89
imp 1068 1070
imp 1071 89
imp 1072 89
imp 960 1073
imp 1074 89
imp 1075 89
all 1076
imp 1077 89
imp 1078 89
all 1079
imp 1080 89
s 18
+ 1082 1
s 283
* 1084 127
s 1085
= 1083 1086
imp 1087 89
all 1088
imp 1089 89
* 1 1086
+ 1091 18
= 364 1092
imp 1093 89
all 1094
imp 1095 89
imp 1096 89
imp 1090 1097
imp 1098 89
imp 1099 89
imp 1081 1100
imp 1101 89
imp 1102 89
imp 469 1103
imp 1104 89
imp 1105 89
all 1106
imp 1107 89
imp 1108 89
all 1109
imp 1110 89
imp 750 1111
all 1112
imp 1113 89
imp 746 1114
imp 1115 89
imp 1116 89
imp 731 1117
imp 1118 89
imp 1119 89
all 1120
imp 1121 89
imp 1122 89
all 1123
hyp
+ 364 127
s 1126
+ 1127 1
s 884
* 1129 5
s 1130
= 1128 1131
imp 1132 89
all 1133
imp 1134 89
* 1 1131
+ 1136 1126
= 17 1137
imp 1138 89
all 1139
imp 1140 89
imp 1141 89
imp 1135 1142
imp 1143 89
s 519
= 7 1145
imp 1146 89
all 1147
imp 1148 89
s 840
+ 1150 1
= 1151 512
imp 1152 89
all 1153
imp 1154 89
imp 1155 191
= 759 840
imp 1157 89
all 1158
imp 1159 89
= 765 1016
v n22
= 169 1162
imp 1163 89
all 1164
imp 1165 89
imp 1166 806
all 1167
all 1168
v n20
s 1170
* 1171 5
s 1172
= 810 1173
imp 1174 89
all 1175
imp 1176 89
* 1 1173
+ 1178 364
= 17 1179
imp 1180 89
all 1181
imp 1182 89
imp 1183 89
imp 1177 1184
imp 1185 89
imp 1186 89
imp 1169 1187
imp 1188 89
imp 1189 89
imp 781 1190
imp 1191 89
imp 1192 89
all 1193
imp 1194 89
imp 1195 89
all 1196
imp 1197 89
imp 1198 920
imp 1199 89
imp 1200 89
imp 1161 1201
imp 1202 89
imp 1203 89
all 1204
imp 1205 89
imp 1206 89
all 1207
imp 1208 89
imp 1209 89
all 1210
imp 1211 89
imp 1212 89
all 1213
imp 1214 89
imp 1160 1215
imp 1216 89
imp 1156 1217
imp 1218 89
imp 1219 955
imp 1220 89
imp 1221 89
all 1222
imp 1223 89
= 810 848
imp 1225 89
all 1226
imp 1227 89
imp 1228 191
+ 848 1
= 1230 364
imp 1231 89
all 1232
imp 1233 89
v n15
+ 1235 112
= 1236 690
= 169 1170
imp 1238 89
all 1239
imp 1240 89
imp 1241 806
all 1242
all 1243
v n18
s 1245
* 1246 5
s 1247
= 562 1248
imp 1249 89
all 1250
imp 1251 89
* 1 1248
+ 1253 127
= 17 1254
imp 1255 89
all 1256
imp 1257 89
imp 1258 89
imp 1252 1259
imp 1260 89
imp 1261 89
imp 1244 1262
imp 1263 89
imp 1264 89
imp 781 1265
imp 1266 89
imp 1267 89
all 1268
imp 1269 89
imp 1270 89
all 1271
imp 1272 89
imp 1273 917
imp 1274 89
imp 1275 89
imp 1008 1276
imp 1277 89
imp 1278 89
imp 1237 1279
imp 1280 89
imp 1281 89
all 1282
imp 1283 89
imp 1284 89
all 1285
imp 1286 89
imp 1287 89
all 1288
imp 1289 89
imp 1290 89
all 1291
imp 1292 89
imp 1234 1293
imp 1294 89
imp 1229 1295
imp 1296 89
imp 1297 1070
imp 1298 89
imp 1299 89
imp 1224 1300
imp 1301 89
imp 1302 89
all 1303
imp 1304 89
imp 1305 89
all 1306
imp 1307 89
imp 1308 1100
imp 1309 89
imp 1310 89
imp 469 1311
imp 1312 89
imp 1313 89
all 1314
imp 1315 89
imp 1316 89
all 1317
imp 1318 89
imp 1149 1319
all 1320
imp 1321 89
imp 1144 1322
imp 1323 89
imp 1324 89
imp 731 1325
imp 1326 89
imp 1327 89
all 1328
imp 1329 89
imp 1330 89
all 1331
imp 1332 89
+ 512 364
s 1334
+ 1335 1
s 1145
* 1337 5
s 1338
= 1336 1339
imp 1340 89
all 1341
imp 1342 89
* 1 1339
+ 1344 1334
= 17 1345
imp 1346 89
all 1347
imp 1348 89
imp 1349 89
imp 1343 1350
imp 1351 89
s 690
= 7 1353
imp 1354 89
all 1355
imp 1356 89
s 1235
+ 1358 1
= 1359 512
imp 1360 89
all 1361
imp 1362 89
imp 1363 191
= 759 1235
imp 1365 89
all 1366
imp 1367 89
= 765 1245
v n23
= 169 1370
imp 1371 89
all 1372
imp 1373 89
imp 1374 806
all 1375
all 1376
s 782
* 1378 5
s 1379
= 810 1380
imp 1381 89
all 1382
imp 1383 89
* 1 1380
+ 1385 364
= 17 1386
imp 1387 89
all 1388
imp 1389 89
imp 1390 89
imp 1384 1391
imp 1392 89
imp 1393 89
imp 1377 1394
imp 1395 89
imp 1396 89
imp 781 1397
imp 1398 89
imp 1399 89
all 1400
imp 1401 89
imp 1402 89
all 1403
imp 1404 89
imp 1405 920
imp 1406 89
imp 1407 89
imp 1369 1408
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
imp 1419 89
all 1420
imp 1421 89
imp 1368 1422
imp 1423 89
imp 1364 1424
imp 1425 89
imp 1426 955
imp 1427 89
imp 1428 89
all 1429
imp 1430 89
= 810 751
imp 1432 89
all 1433
imp 1434 89
imp 1435 191
+ 751 1
= 1437 364
imp 1438 89
all 1439
imp 1440 89
+ 766 112
= 1442 690
= 562 814
imp 1444 89
all 1445
imp 1446 89
+ 819 127
= 17 1448
imp 1449 89
all 1450
imp 1451 89
imp 1452 89
imp 1447 1453
imp 1454 89
imp 1455 89
imp 809 1456
imp 1457 89
imp 1458 89
imp 781 1459
imp 1460 89
imp 1461 89
all 1462
imp 1463 89
imp 1464 89
all 1465
imp 1466 89
imp 1467 917
imp 1468 89
imp 1469 89
imp 1008 1470
imp 1471 89
imp 1472 89
imp 1443 1473
imp 1474 89
imp 1475 89
all 1476
imp 1477 89
imp 1478 89
all 1479
imp 1480 89
imp 1481 89
all 1482
imp 1483 89
imp 1484 89
all 1485
imp 1486 89
imp 1441 1487
imp 1488 89
imp 1436 1489
imp 1490 89
imp 1491 1070
imp 1492 89
imp 1493 89
imp 1431 1494
imp 1495 89
imp 1496 89
all 1497
imp 1498 89
imp 1499 89
all 1500
imp 1501 89
imp 1502 1100
imp 1503 89
imp 1504 89
imp 469 1505
imp 1506 89
imp 1507 89
all 1508
imp 1509 89
imp 1510 89
all 1511
imp 1512 89
imp 1357 1513
all 1514
imp 1515 89
imp 1352 1516
imp 1517 89
imp 1518 89
imp 731 1519
imp 1520 89
imp 1521 89
all 1522
imp 1523 89
imp 1524 89
all 1525
imp 1526 89
s 764
= 169 1528
imp 1529 89
all 1530
imp 1531 89
= 7 381
imp 1533 89
all 1534
imp 1535 89
* 1 381
+ 1537 5
= 512 1538
imp 1539 89
all 1540
imp 1541 89
imp 1542 89
imp 1536 1543
imp 1544 89
imp 1545 325
imp 1532 1546
all 1547
all 1548
imp 1549 89
imp 1352 1550
imp 1551 89
imp 1552 89
all 1553
imp 1554 89
imp 1555 89
all 1556
s 1353
* 1558 5
s 1559
= 665 1560
imp 1561 89
all 1562
imp 1563 89
* 1 1560
+ 1565 112
= 17 1566
imp 1567 89
all 1568
imp 1569 89
imp 1570 89
imp 1564 1571
imp 1572 89
v n10
s 1574
= 169 1575
imp 1576 89
all 1577
imp 1578 89
imp 528 325
imp 1579 1580
all 1581
all 1582
imp 1583 89
imp 1573 1584
imp 1585 89
imp 1586 89
all 1587
imp 1588 89
imp 1589 89
all 1590
imp 1591 89
+ 112 17
= 764 692
imp 1594 89
all 1595
imp 1596 89
imp 1597 89
imp 689 1598
imp 1599 89
imp 1600 325
imp 683 1601
all 1602
all 1603
imp 1604 89
imp 679 1605
imp 1606 89
imp 1607 89
all 1608
imp 1609 89
imp 1610 89
all 1611
imp 1612 89
all 1613
all 1614
spec 715 5 1125
spec 1615 1 1616
spec 713 561 1617
spec 1592 1593 1618
+ 519 512
s 1620
+ 1621 1
= 1622 1560
imp 1623 89
all 1624
imp 1625 89
+ 1565 1620
= 17 1627
imp 1628 89
all 1629
imp 1630 89
imp 1631 89
imp 1626 1632
imp 1633 89
= 7 1528
imp 1635 89
all 1636
imp 1637 89
s 766
+ 1639 1
= 1640 512
imp 1641 89
all 1642
imp 1643 89
imp 1644 191
= 759 766
imp 1646 89
all 1647
imp 1648 89
= 765 811
v n24
= 169 1651
imp 1652 89
all 1653
imp 1654 89
imp 1655 806
all 1656
all 1657
s 1162
* 1659 5
s 1660
= 810 1661
imp 1662 89
all 1663
imp 1664 89
* 1 1661
+ 1666 364
= 17 1667
imp 1668 89
all 1669
imp 1670 89
imp 1671 89
imp 1665 1672
imp 1673 89
imp 1674 89
imp 1658 1675
imp 1676 89
imp 1677 89
imp 781 1678
imp 1679 89
imp 1680 89
all 1681
imp 1682 89
imp 1683 89
all 1684
imp 1685 89
imp 1686 920
imp 1687 89
imp 1688 89
imp 1650 1689
imp 1690 89
imp 1691 89
all 1692
imp 1693 89
imp 1694 89
all 1695
imp 1696 89
imp 1697 89
all 1698
imp 1699 89
imp 1700 89
all 1701
imp 1702 89
imp 1649 1703
imp 1704 89
imp 1645 1705
imp 1706 89
imp 1707 955
imp 1708 89
imp 1709 89
all 1710
imp 1711 89
= 810 840
imp 1713 89
all 1714
imp 1715 89
imp 1716 191
+ 840 1
= 1718 364
imp 1719 89
all 1720
imp 1721 89
+ 1016 112
= 1723 690
= 562 1173
imp 1725 89
all 1726
imp 1727 89
+ 1178 127
= 17 1729
imp 1730 89
all 1731
imp 1732 89
imp 1733 89
imp 1728 1734
imp 1735 89
imp 1736 89
imp 1169 1737
imp 1738 89
imp 1739 89
imp 781 1740
imp 1741 89
imp 1742 89
all 1743
imp 1744 89
imp 1745 89
all 1746
imp 1747 89
imp 1748 917
imp 1749 89
imp 1750 89
imp 1008 1751
imp 1752 89
imp 1753 89
imp 1724 1754
imp 1755 89
imp 1756 89
all 1757
imp 1758 89
imp 1759 89
all 1760
imp 1761 89
imp 1762 89
all 1763
imp 1764 89
imp 1765 89
all 1766
imp 1767 89
imp 1722 1768
imp 1769 89
imp 1717 1770
imp 1771 89
imp 1772 1070
imp 1773 89
imp 1774 89
imp 1712 1775
imp 1776 89
imp 1777 89
all 1778
imp 1779 89
imp 1780 89
all 1781
imp 1782 89
imp 1783 1100
imp 1784 89
imp 1785 89
imp 469 1786
imp 1787 89
imp 1788 89
all 1789
imp 1790 89
imp 1791 89
all 1792
imp 1793 89
imp 1638 1794
all 1795
imp 1796 89
imp 1634 1797
imp 1798 89
imp 1799 89
imp 731 1800
imp 1801 89
imp 1802 89
all 1803
imp 1804 89
imp 1805 89
all 1806
imp 1807 89
+ 690 519
s 1809
+ 1810 1
s 1528
* 1812 5
s 1813
= 1811 1814
imp 1815 89
all 1816
imp 1817 89
* 1 1814
+ 1819 1809
= 17 1820
imp 1821 89
all 1822
imp 1823 89
imp 1824 89
imp 1818 1825
imp 1826 89
= 7 1575
imp 1828 89
all 1829
imp 1830 89
+ 1017 1
= 1832 512
imp 1833 89
all 1834
imp 1835 89
imp 1836 191
= 759 1016
imp 1838 89
all 1839
imp 1840 89
= 765 1170
v n25
= 169 1843
imp 1844 89
all 1845
imp 1846 89
imp 1847 806
all 1848
all 1849
s 1370
* 1851 5
s 1852
= 810 1853
imp 1854 89
all 1855
imp 1856 89
* 1 1853
+ 1858 364
= 17 1859
imp 1860 89
all 1861
imp 1862 89
imp 1863 89
imp 1857 1864
imp 1865 89
imp 1866 89
imp 1850 1867
imp 1868 89
imp 1869 89
imp 781 1870
imp 1871 89
imp 1872 89
all 1873
imp 1874 89
imp 1875 89
all 1876
imp 1877 89
imp 1878 920
imp 1879 89
imp 1880 89
imp 1842 1881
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
imp 1841 1895
imp 1896 89
imp 1837 1897
imp 1898 89
imp 1899 955
imp 1900 89
imp 1901 89
all 1902
imp 1903 89
= 810 1235
imp 1905 89
all 1906
imp 1907 89
imp 1908 191
+ 1235 1
= 1910 364
imp 1911 89
all 1912
imp 1913 89
+ 1245 112
= 1915 690
= 562 1380
imp 1917 89
all 1918
imp 1919 89
+ 1385 127
= 17 1921
imp 1922 89
all 1923
imp 1924 89
imp 1925 89
imp 1920 1926
imp 1927 89
imp 1928 89
imp 1377 1929
imp 1930 89
imp 1931 89
imp 781 1932
imp 1933 89
imp 1934 89
all 1935
imp 1936 89
imp 1937 89
all 1938
imp 1939 89
imp 1940 917
imp 1941 89
imp 1942 89
imp 1008 1943
imp 1944 89
imp 1945 89
imp 1916 1946
imp 1947 89
imp 1948 89
all 1949
imp 1950 89
imp 1951 89
all 1952
imp 1953 89
imp 1954 89
all 1955
imp 1956 89
imp 1957 89
all 1958
imp 1959 89
imp 1914 1960
imp 1961 89
imp 1909 1962
imp 1963 89
imp 1964 1070
imp 1965 89
imp 1966 89
imp 1904 1967
imp 1968 89
imp 1969 89
all 1970
imp 1971 89
imp 1972 89
all 1973
imp 1974 89
imp 1975 1100
imp 1976 89
imp 1977 89
imp 469 1978
imp 1979 89
imp 1980 89
all 1981
imp 1982 89
imp 1983 89
all 1984
imp 1985 89
imp 1831 1986
all 1987
imp 1988 89
imp 1827 1989
imp 1990 89
imp 1991 89
imp 731 1992
imp 1993 89
imp 1994 89
all 1995
imp 1996 89
imp 1997 89
all 1998
imp 1999 89
= 112 724
imp 2001 89
all 2002
imp 2003 89
imp 2004 89
imp 722 2005
imp 2006 89
= 112 1627
imp 2008 89
all 2009
imp 2010 89
imp 2011 89
imp 1626 2012
imp 2013 89
= 512 462
imp 2015 89
all 2016
imp 2017 89
imp 2018 89
imp 460 2019
imp 2020 89
= 512 1092
imp 2022 89
all 2023
imp 2024 89
imp 2025 89
imp 1090 2026
imp 2027 89
imp 2028 89
imp 1783 2029
imp 2030 89
imp 2031 89
imp 2021 2032
imp 2033 89
imp 2034 89
all 2035
imp 2036 89
imp 2037 89
all 2038
imp 2039 89
imp 1638 2040
all 2041
imp 2042 89
imp 2014 2043
imp 2044 89
imp 2045 89
imp 2007 2046
imp 2047 89
imp 2048 89
all 2049
imp 2050 89
spec 1998 5 1125
spec 2049 1 1125
* 51 112
s 2054
= 216 2055
imp 2056 89
all 2057
imp 2058 89
* 1 2055
+ 2060 0
= 127 2061
imp 2062 89
all 2063
imp 2064 89
imp 2065 89
imp 2059 2066
imp 2067 89
= 216 1145
imp 2069 89
all 2070
imp 2071 89
= 216 1353
imp 2073 89
all 2074
imp 2075 89
* 51 127
s 2077
= 7 2078
imp 2079 89
all 2080
imp 2081 89
* 1 2078
+ 2083 5
= 364 2084
imp 2085 89
all 2086
imp 2087 89
imp 2088 89
imp 2082 2089
imp 2090 89
* 51 17
s 2092
= 7 2093
imp 2094 89
all 2095
imp 2096 89
* 1 2093
+ 2098 5
= 112 2099
imp 2100 89
all 2101
imp 2102 89
imp 2103 89
imp 2097 2104
imp 2105 89
imp 2091 2106
imp 2076 2107
spec 1548 0 1125
spec 2108 0 2109
spec 220 512 1125
mp 2072 2110 2111
mp 2068 2112 1125
mp 731 1125 2113
mp 1352 1125 1125
= 1 519
imp 2116 89
= 7 690
imp 2118 89
all 2119
imp 2120 89
* 283 512
s 2122
= 169 2123
imp 2124 89
all 2125
imp 2126 89
* 1 2123
+ 2128 17
= 519 2129
imp 2130 89
all 2131
imp 2132 89
imp 2133 89
imp 2127 2134
imp 2135 89
* 1084 512
s 2137
= 1083 2138
imp 2139 89
all 2140
imp 2141 89
* 1 2138
+ 2143 18
= 519 2144
imp 2145 89
all 2146
imp 2147 89
imp 2148 89
imp 2142 2149
imp 2150 89
imp 2151 89
imp 1502 2152
imp 2153 89
imp 2154 89
imp 2136 2155
imp 2156 89
imp 2157 89
all 2158
imp 2159 89
imp 2160 89
all 2161
= 7 764
imp 2163 89
all 2164
imp 2165 89
* 283 519
s 2167
= 169 2168
imp 2169 89
all 2170
imp 2171 89
* 1 2168
+ 2173 17
= 690 2174
imp 2175 89
all 2176
imp 2177 89
imp 2178 89
imp 2172 2179
imp 2180 89
* 1084 519
s 2182
= 1083 2183
imp 2184 89
all 2185
imp 2186 89
* 1 2183
+ 2188 18
= 690 2189
imp 2190 89
all 2191
imp 2192 89
imp 2193 89
imp 2187 2194
imp 2195 89
imp 2196 89
imp 1783 2197
imp 2198 89
imp 2199 89
imp 2181 2200
imp 2201 89
imp 2202 89
all 2203
imp 2204 89
imp 2205 89
all 2206
imp 2207 89
imp 2166 2208
spec 2209 1 1125
mp 2121 2210 1125
* 561 364
s 2212
= 169 2213
imp 2214 89
all 2215
imp 2216 89
* 1 2213
+ 2218 17
= 512 2219
imp 2220 89
all 2221
imp 2222 89
imp 2223 89
imp 2217 2224
imp 2225 89
= 1640 519
imp 2227 89
all 2228
imp 2229 89
imp 2230 191
+ 519 1
= 2232 766
imp 2233 89
all 2234
imp 2235 89
+ 1574 112
= 2237 811
= 169 1235
imp 2239 89
all 2240
imp 2241 89
imp 2242 806
all 2243
all 2244
* 752 5
s 2246
= 562 2247
imp 2248 89
all 2249
imp 2250 89
* 1 2247
+ 2252 127
= 17 2253
imp 2254 89
all 2255
imp 2256 89
imp 2257 89
imp 2251 2258
imp 2259 89
imp 2260 89
imp 2245 2261
imp 2262 89
imp 2263 89
imp 781 2264
imp 2265 89
imp 2266 89
all 2267
imp 2268 89
imp 2269 89
all 2270
imp 2271 89
imp 2272 917
imp 2273 89
imp 2274 89
imp 1686 2275
imp 2276 89
imp 2277 89
imp 2238 2278
imp 2279 89
imp 2280 89
all 2281
imp 2282 89
imp 2283 89
all 2284
imp 2285 89
imp 2286 89
all 2287
imp 2288 89
imp 2289 89
all 2290
imp 2291 89
imp 2236 2292
imp 2293 89
imp 2231 2294
imp 2295 89
= 519 942
imp 2297 89
all 2298
imp 2299 89
imp 2300 947
imp 2300 89
imp 2302 950
imp 2303 89
imp 2301 2304
imp 2305 89
imp 2306 89
imp 2296 2307
imp 2308 89
imp 2309 89
all 2310
imp 2311 89
+ 884 1
= 2313 840
imp 2314 89
all 2315
imp 2316 89
imp 2317 191
= 1718 512
imp 2319 89
all 2320
imp 2321 89
= 1723 764
= 810 851
imp 2324 89
all 2325
imp 2326 89
+ 856 364
= 17 2328
imp 2329 89
all 2330
imp 2331 89
imp 2332 89
imp 2327 2333
imp 2334 89
imp 2335 89
imp 847 2336
imp 2337 89
imp 2338 89
imp 781 2339
imp 2340 89
imp 2341 89
all 2342
imp 2343 89
imp 2344 89
all 2345
imp 2346 89
imp 2347 1751
imp 2348 89
imp 2349 89
imp 2323 2350
imp 2351 89
imp 2352 89
all 2353
imp 2354 89
imp 2355 89
all 2356
imp 2357 89
imp 2358 89
all 2359
imp 2360 89
imp 2361 89
all 2362
imp 2363 89
imp 2322 2364
imp 2365 89
imp 2318 2366
imp 2367 89
imp 2368 1070
imp 2369 89
imp 2370 89
imp 2312 2371
imp 2372 89
imp 2373 89
all 2374
imp 2375 89
imp 2376 89
all 2377
imp 2378 89
s 561
* 2380 364
s 2381
= 1083 2382
imp 2383 89
all 2384
imp 2385 89
* 1 2382
+ 2387 18
= 512 2388
imp 2389 89
all 2390
imp 2391 89
imp 2392 89
imp 2386 2393
imp 2394 89
imp 2395 89
imp 2379 2396
imp 2397 89
imp 2398 89
imp 2226 2399
imp 2400 89
imp 2401 89
all 2402
imp 2403 89
imp 2404 89
all 2405
imp 2406 89
* 563 512
s 2408
= 169 2409
imp 2410 89
all 2411
imp 2412 89
* 1 2409
+ 2414 17
= 519 2415
imp 2416 89
all 2417
imp 2418 89
imp 2419 89
imp 2413 2420
imp 2421 89
= 1832 690
imp 2423 89
all 2424
imp 2425 89
imp 2426 191
+ 690 1
= 2428 1016
imp 2429 89
all 2430
imp 2431 89
+ 961 112
= 2433 1170
= 169 766
imp 2435 89
all 2436
imp 2437 89
imp 2438 806
all 2439
all 2440
* 1150 5
s 2442
= 562 2443
imp 2444 89
all 2445
imp 2446 89
* 1 2443
+ 2448 127
= 17 2449
imp 2450 89
all 2451
imp 2452 89
imp 2453 89
imp 2447 2454
imp 2455 89
imp 2456 89
imp 2441 2457
imp 2458 89
imp 2459 89
imp 781 2460
imp 2461 89
imp 2462 89
all 2463
imp 2464 89
imp 2465 89
all 2466
imp 2467 89
imp 2468 917
imp 2469 89
imp 2470 89
imp 1878 2471
imp 2472 89
imp 2473 89
imp 2434 2474
imp 2475 89
imp 2476 89
all 2477
imp 2478 89
imp 2479 89
all 2480
imp 2481 89
imp 2482 89
all 2483
imp 2484 89
imp 2485 89
all 2486
imp 2487 89
imp 2432 2488
imp 2489 89
imp 2427 2490
imp 2491 89
= 690 942
imp 2493 89
all 2494
imp 2495 89
imp 2496 947
imp 2496 89
imp 2498 950
imp 2499 89
imp 2497 2500
imp 2501 89
imp 2502 89
imp 2492 2503
imp 2504 89
imp 2505 89
all 2506
imp 2507 89
+ 1145 1
= 2509 1235
imp 2510 89
all 2511
imp 2512 89
imp 2513 191
= 1910 519
imp 2515 89
all 2516
imp 2517 89
= 1915 1574
= 810 2247
imp 2520 89
all 2521
imp 2522 89
+ 2252 364
= 17 2524
imp 2525 89
all 2526
imp 2527 89
imp 2528 89
imp 2523 2529
imp 2530 89
imp 2531 89
imp 2245 2532
imp 2533 89
imp 2534 89
imp 781 2535
imp 2536 89
imp 2537 89
all 2538
imp 2539 89
imp 2540 89
all 2541
imp 2542 89
imp 2543 1943
imp 2544 89
imp 2545 89
imp 2519 2546
imp 2547 89
imp 2548 89
all 2549
imp 2550 89
imp 2551 89
all 2552
imp 2553 89
imp 2554 89
all 2555
imp 2556 89
imp 2557 89
all 2558
imp 2559 89
imp 2518 2560
imp 2561 89
imp 2514 2562
imp 2563 89
imp 2564 1070
imp 2565 89
imp 2566 89
imp 2508 2567
imp 2568 89
imp 2569 89
all 2570
imp 2571 89
imp 2572 89
all 2573
imp 2574 89
s 563
* 2576 512
s 2577
= 1083 2578
imp 2579 89
all 2580
imp 2581 89
* 1 2578
+ 2583 18
= 519 2584
imp 2585 89
all 2586
imp 2587 89
imp 2588 89
imp 2582 2589
imp 2590 89
imp 2591 89
imp 2575 2592
imp 2593 89
imp 2594 89
imp 2422 2595
imp 2596 89
imp 2597 89
all 2598
imp 2599 89
imp 2600 89
all 2601
imp 2602 89
= 665 2213
imp 2604 89
all 2605
imp 2606 89
+ 2218 112
= 512 2608
imp 2609 89
all 2610
imp 2611 89
imp 2612 89
imp 2607 2613
imp 2614 89
s 135
+ 2616 1
= 2617 2382
imp 2618 89
all 2619
imp 2620 89
+ 2387 135
= 512 2622
imp 2623 89
all 2624
imp 2625 89
imp 2626 89
imp 2621 2627
imp 2628 89
imp 2629 89
imp 2379 2630
imp 2631 89
imp 2632 89
imp 2615 2633
imp 2634 89
imp 2635 89
all 2636
imp 2637 89
spec 2601 5 1125
spec 2636 1 1125
= 665 1575
imp 2641 89
all 2642
imp 2643 89
= 562 981
imp 2645 89
all 2646
imp 2647 89
* 561 519
s 2649
= 7 2650
imp 2651 89
all 2652
imp 2653 89
* 1 2650
+ 2655 5
= 690 2656
imp 2657 89
all 2658
imp 2659 89
imp 2660 89
imp 2654 2661
imp 2662 89
= 7 2213
imp 2664 89
all 2665
imp 2666 89
+ 2218 5
= 512 2668
imp 2669 89
all 2670
imp 2671 89
imp 2672 89
imp 2667 2673
imp 2674 89
imp 2663 2675
imp 2648 2676
= 169 849
imp 2678 89
all 2679
imp 2680 89
* 168 690
s 2682
= 7 2683
imp 2684 89
all 2685
imp 2686 89
* 1 2683
+ 2688 5
= 764 2689
imp 2690 89
all 2691
imp 2692 89
imp 2693 89
imp 2687 2694
imp 2695 89
imp 2696 528
imp 2681 2697
all 2698
spec 2699 17 1125
spec 2677 5 2700
mp 2644 2701 1125
mp 2136 2702 1125
mp 469 1125 2703
mp 1502 1125 1125
+ 1084 1
= 2706 1575
imp 2707 89
all 2708
imp 2709 89
+ 2380 1
= 2711 981
imp 2712 89
all 2713
imp 2714 89
* 2380 519
s 2716
= 7 2717
imp 2718 89
all 2719
imp 2720 89
* 1 2717
+ 2722 5
= 690 2723
imp 2724 89
all 2725
imp 2726 89
imp 2727 89
imp 2721 2728
imp 2729 89
= 7 2382
imp 2731 89
all 2732
imp 2733 89
+ 2387 5
= 512 2735
imp 2736 89
all 2737
imp 2738 89
imp 2739 89
imp 2734 2740
imp 2741 89
imp 2730 2742
imp 2715 2743
spec 2699 168 1125
spec 2744 8 2745
= 665 1574
imp 2747 89
all 2748
imp 2749 89
= 562 5
imp 2751 89
all 2752
imp 2753 89
= 2711 6
imp 2755 89
all 2756
imp 2757 89
imp 2754 2758
spec 175 168 1125
spec 2759 764 2760
mp 2750 2761 1125
mp 2710 2746 2762
mp 2151 2763 1125
mp 1099 2705 2764
intro 2765
mp 1504 2704 2766
intro 2767
mp 1507 2640 2768
intro 2769
mp 2638 2639 2770
intro 2771
intro 2772
mp 2151 1125 1125
intro 2774
intro 2775
mp 2153 1125 2776
intro 2777
dne 2778
mp 2151 2773 2779
intro 2780
intro 2705
intro 2782
mp 2153 1125 2783
intro 2784
dne 2785
mp 1502 2781 2786
intro 2787
mp 2154 1125 1125
intro 2789
intro 2790
mp 2156 1125 2791
intro 2792
dne 2793
mp 2154 2788 2794
intro 2795
mp 2136 1125 1125
intro 2797
intro 2798
mp 2156 1125 2799
intro 2800
dne 2801
mp 2136 2796 2802
intro 2803
mp 2157 2804 1125
mp 2603 1125 2805
intro 2806
gen 2807
mp 2159 1125 2808
intro 2809
dne 2810
mp 2407 1125 2811
intro 2812
gen 2813
mp 2162 2211 2814
intro 2815
dne 2816
intro 2817
= 8 690
imp 2819 89
all 2820
imp 2821 89
spec 210 1 1125
spec 209 519 2823
spec 252 1 1125
spec 251 519 2825
mp 1357 2826 1125
mp 2822 2824 2827
mp 2117 2828 1125
mp 2121 2818 2829
mp 1513 1125 2830
intro 2831
= 169 384
imp 2833 89
all 2834
imp 2835 89
* 1 384
+ 2837 17
= 512 2838
imp 2839 89
all 2840
imp 2841 89
imp 2842 89
imp 2836 2843
imp 2844 89
* 1084 364
s 2846
= 1083 2847
imp 2848 89
all 2849
imp 2850 89
* 1 2847
+ 2852 18
= 512 2853
imp 2854 89
all 2855
imp 2856 89
imp 2857 89
imp 2851 2858
imp 2859 89
imp 2860 89
imp 1783 2861
imp 2862 89
imp 2863 89
imp 2845 2864
imp 2865 89
imp 2866 89
all 2867
imp 2868 89
imp 2869 89
all 2870
imp 2871 89
= 1 5
refl 1
law 2874
subst 2873 1 519 1125 2875
+ 1353 1
* 1528 112
s 2878
= 2877 2879
imp 2880 89
all 2881
imp 2882 89
* 1 2879
+ 2884 690
= 127 2885
imp 2886 89
all 2887
imp 2888 89
imp 2889 89
imp 2883 2890
imp 2891 89
= 1151 848
imp 2893 89
all 2894
imp 2895 89
imp 2896 191
= 1230 840
imp 2898 89
all 2899
imp 2900 89
= 1236 1016
imp 1198 1276
imp 2903 89
imp 2904 89
imp 2902 2905
imp 2906 89
imp 2907 89
all 2908
imp 2909 89
imp 2910 89
all 2911
imp 2912 89
imp 2913 89
all 2914
imp 2915 89
imp 2916 89
all 2917
imp 2918 89
imp 2901 2919
imp 2920 89
imp 2897 2921
imp 2922 89
= 848 942
imp 2924 89
all 2925
imp 2926 89
imp 2927 947
imp 2927 89
imp 2929 950
imp 2930 89
imp 2928 2931
imp 2932 89
imp 2933 89
imp 2923 2934
imp 2935 89
imp 2936 89
all 2937
imp 2938 89
+ 981 1
= 2940 848
imp 2941 89
all 2942
imp 2943 89
imp 2944 191
= 1230 961
imp 2946 89
all 2947
imp 2948 89
= 1236 840
= 810 1019
imp 2951 89
all 2952
imp 2953 89
+ 1024 364
= 17 2955
imp 2956 89
all 2957
imp 2958 89
imp 2959 89
imp 2954 2960
imp 2961 89
imp 2962 89
imp 1015 2963
imp 2964 89
imp 2965 89
imp 781 2966
imp 2967 89
imp 2968 89
all 2969
imp 2970 89
imp 2971 89
all 2972
imp 2973 89
imp 2974 1276
imp 2975 89
imp 2976 89
imp 2950 2977
imp 2978 89
imp 2979 89
all 2980
imp 2981 89
imp 2982 89
all 2983
imp 2984 89
imp 2985 89
all 2986
imp 2987 89
imp 2988 89
all 2989
imp 2990 89
imp 2949 2991
imp 2992 89
imp 2945 2993
imp 2994 89
imp 2995 1070
imp 2996 89
imp 2997 89
imp 2939 2998
imp 2999 89
imp 3000 89
all 3001
imp 3002 89
imp 3003 89
all 3004
imp 3005 89
+ 690 5
s 3007
+ 3008 1
* 1812 112
s 3010
= 3009 3011
imp 3012 89
all 3013
imp 3014 89
* 1 3011
+ 3016 3007
= 127 3017
imp 3018 89
all 3019
imp 3020 89
imp 3021 89
imp 3015 3022
imp 3023 89
imp 3024 89
imp 3006 3025
imp 3026 89
imp 3027 89
imp 2892 3028
imp 3029 89
imp 3030 89
all 3031
imp 3032 89
* 1575 127
s 3034
= 169 3035
imp 3036 89
all 3037
imp 3038 89
* 1 3035
+ 3040 17
= 364 3041
imp 3042 89
all 3043
imp 3044 89
imp 3045 89
imp 3039 3046
imp 3047 89
= 1359 751
imp 3049 89
all 3050
imp 3051 89
imp 3052 191
= 1437 1235
imp 3054 89
all 3055
imp 3056 89
= 1442 1245
imp 1405 1470
imp 3059 89
imp 3060 89
imp 3058 3061
imp 3062 89
imp 3063 89
all 3064
imp 3065 89
imp 3066 89
all 3067
imp 3068 89
imp 3069 89
all 3070
imp 3071 89
imp 3072 89
all 3073
imp 3074 89
imp 3057 3075
imp 3076 89
imp 3053 3077
imp 3078 89
= 751 942
imp 3080 89
all 3081
imp 3082 89
imp 3083 947
imp 3083 89
imp 3085 950
imp 3086 89
imp 3084 3087
imp 3088 89
imp 3089 89
imp 3079 3090
imp 3091 89
imp 3092 89
all 3093
imp 3094 89
+ 849 1
= 3096 751
imp 3097 89
all 3098
imp 3099 89
imp 3100 191
= 1437 848
imp 3102 89
all 3103
imp 3104 89
= 1442 1235
= 810 1248
imp 3107 89
all 3108
imp 3109 89
+ 1253 364
= 17 3111
imp 3112 89
all 3113
imp 3114 89
imp 3115 89
imp 3110 3116
imp 3117 89
imp 3118 89
imp 1244 3119
imp 3120 89
imp 3121 89
imp 781 3122
imp 3123 89
imp 3124 89
all 3125
imp 3126 89
imp 3127 89
all 3128
imp 3129 89
imp 3130 1470
imp 3131 89
imp 3132 89
imp 3106 3133
imp 3134 89
imp 3135 89
all 3136
imp 3137 89
imp 3138 89
all 3139
imp 3140 89
imp 3141 89
all 3142
imp 3143 89
imp 3144 89
all 3145
imp 3146 89
imp 3105 3147
imp 3148 89
imp 3101 3149
imp 3150 89
imp 3151 1070
imp 3152 89
imp 3153 89
imp 3095 3154
imp 3155 89
imp 3156 89
all 3157
imp 3158 89
imp 3159 89
all 3160
imp 3161 89
s 1575
* 3163 127
s 3164
= 1083 3165
imp 3166 89
all 3167
imp 3168 89
* 1 3165
+ 3170 18
= 364 3171
imp 3172 89
all 3173
imp 3174 89
imp 3175 89
imp 3169 3176
imp 3177 89
imp 3178 89
imp 3162 3179
imp 3180 89
imp 3181 89
imp 3048 3182
imp 3183 89
imp 3184 89
all 3185
imp 3186 89
imp 3187 89
spec 3188 512 1125
* 1353 17
s 3190
= 2509 3191
imp 3192 89
all 3193
imp 3194 89
* 1 3191
+ 3196 519
= 112 3197
imp 3198 89
all 3199
imp 3200 89
imp 3201 89
imp 3195 3202
imp 3203 89
= 753 961
imp 3205 89
all 3206
imp 3207 89
imp 3208 191
= 967 751
imp 3210 89
all 3211
imp 3212 89
= 972 766
imp 839 1047
imp 3215 89
imp 3216 89
imp 3214 3217
imp 3218 89
imp 3219 89
all 3220
imp 3221 89
imp 3222 89
all 3223
imp 3224 89
imp 3225 89
all 3226
imp 3227 89
imp 3228 89
all 3229
imp 3230 89
imp 3213 3231
imp 3232 89
imp 3209 3233
imp 3234 89
= 961 942
imp 3236 89
all 3237
imp 3238 89
imp 3239 947
imp 3239 89
imp 3241 950
imp 3242 89
imp 3240 3243
imp 3244 89
imp 3245 89
imp 3235 3246
imp 3247 89
imp 3248 89
all 3249
imp 3250 89
+ 1575 1
= 3252 961
imp 3253 89
all 3254
imp 3255 89
imp 3256 191
= 967 1574
imp 3258 89
all 3259
imp 3260 89
= 972 751
= 169 1245
imp 3263 89
all 3264
imp 3265 89
imp 3266 806
all 3267
all 3268
* 1639 5
s 3270
= 810 3271
imp 3272 89
all 3273
imp 3274 89
* 1 3271
+ 3276 364
= 17 3277
imp 3278 89
all 3279
imp 3280 89
imp 3281 89
imp 3275 3282
imp 3283 89
imp 3284 89
imp 3269 3285
imp 3286 89
imp 3287 89
imp 781 3288
imp 3289 89
imp 3290 89
all 3291
imp 3292 89
imp 3293 89
all 3294
imp 3295 89
imp 3296 1047
imp 3297 89
imp 3298 89
imp 3262 3299
imp 3300 89
imp 3301 89
all 3302
imp 3303 89
imp 3304 89
all 3305
imp 3306 89
imp 3307 89
all 3308
imp 3309 89
imp 3310 89
all 3311
imp 3312 89
imp 3261 3313
imp 3314 89
imp 3257 3315
imp 3316 89
= 519 59
imp 3318 89
imp 3317 3319
imp 3320 89
imp 3321 89
imp 3251 3322
imp 3323 89
imp 3324 89
all 3325
imp 3326 89
imp 3327 89
all 3328
imp 3329 89
* 1558 17
s 3331
= 1622 3332
imp 3333 89
all 3334
imp 3335 89
* 1 3332
+ 3337 1620
= 112 3338
imp 3339 89
all 3340
imp 3341 89
imp 3342 89
imp 3336 3343
imp 3344 89
imp 3345 89
imp 3330 3346
imp 3347 89
imp 3348 89
imp 3204 3349
imp 3350 89
spec 3031 364 1125
* 1353 127
s 3353
= 2509 3354
imp 3355 89
all 3356
imp 3357 89
* 1 3354
+ 3359 519
= 364 3360
imp 3361 89
all 3362
imp 3363 89
imp 3364 89
imp 3358 3365
imp 3366 89
= 2877 1353
imp 3368 89
all 3369
imp 3370 89
+ 1528 1
= 3372 1528
imp 3373 89
all 3374
imp 3375 89
* 1528 364
s 3377
= 7 3378
imp 3379 89
all 3380
imp 3381 89
* 1 3378
+ 3383 5
= 512 3384
imp 3385 89
all 3386
imp 3387 89
imp 3388 89
imp 3382 3389
imp 3390 89
= 7 2879
imp 3392 89
all 3393
imp 3394 89
+ 2884 5
= 127 3396
imp 3397 89
all 3398
imp 3399 89
imp 3400 89
imp 3395 3401
imp 3402 89
imp 3391 3403
imp 3376 3404
= 364 643
imp 3406 89
all 3407
imp 3408 89
imp 3409 89
imp 641 3410
imp 3411 89
imp 528 3412
imp 1579 3413
all 3414
spec 3415 519 1125
spec 3405 512 3416
spec 92 1145 1125
mp 3371 3417 3418
mp 3367 3419 1125
mp 3204 1125 3420
mp 3330 1125 1125
mp 3345 3422 1125
intro 3423
mp 3348 3421 3424
intro 3425
mp 3351 3352 3426
intro 3427
mp 3033 3189 3428
intro 3429
subst 2872 519 1 2876 3430
mp 1513 1125 3431
intro 3432
mp 2117 2832 3433
intro 3434
dne 3435
intro 3436
gen 3437
mp 1515 2115 3438
intro 3439
mp 1518 2114 3440
intro 3441
mp 1521 2053 3442
intro 3443
mp 2051 2052 3444
intro 3445
intro 3446
mp 1549 1125 1125
intro 3448
intro 3449
mp 1551 1125 3450
intro 3451
dne 3452
mp 1549 3447 3453
intro 3454
intro 2115
intro 3456
mp 1551 1125 3457
intro 3458
dne 3459
mp 1352 3455 3460
intro 3461
mp 1552 3462 1125
mp 2000 1125 3463
intro 3464
gen 3465
mp 1554 1125 3466
intro 3467
dne 3468
mp 1808 1125 3469
intro 3470
gen 3471
mp 1557 1619 3472
intro 3473
dne 3474
intro 3475
mp 1113 1125 1125
intro 3477
intro 3478
mp 1115 1125 3479
intro 3480
dne 3481
mp 1113 3476 3482
intro 3483
mp 746 1125 1125
intro 3485
intro 3486
mp 1115 1125 3487
intro 3488
dne 3489
mp 746 3484 3490
intro 3491
mp 1116 1125 1125
intro 3493
intro 3494
mp 1118 1125 3495
intro 3496
dne 3497
mp 1116 3492 3498
intro 3499
mp 731 1125 1125
intro 3501
intro 3502
mp 1118 1125 3503
intro 3504
dne 3505
mp 731 3500 3506
intro 3507
mp 1119 3508 1125
mp 1527 1125 3509
intro 3510
gen 3511
mp 1121 1125 3512
intro 3513
dne 3514
mp 1333 1125 3515
intro 3516
gen 3517
mp 1124 1125 3518
intro 3519
dne 3520
intro 3521
intro 3522
gen 3523
gen 3524
gen 3525
gen 3526
gen 3527
intro 3528
imp 363 268
imp 229 3530
all 3531
+ 364 17
+ 3533 1
= 3534 5
imp 3535 89
all 3536
imp 3537 89
imp 3538 89
imp 3532 3539
imp 3540 89
imp 3541 89
imp 229 3542
imp 3543 89
imp 3544 89
all 3545
+ 512 112
+ 3547 1
= 3548 5
imp 3549 89
all 3550
imp 3551 89
imp 3552 89
imp 271 3553
imp 3554 89
imp 3555 89
imp 229 3556
imp 3557 89
imp 3558 89
all 3559
imp 3560 89
spec 281 113 1125
spec 3561 5 3562
= 169 519
imp 3564 89
all 3565
imp 3566 89
imp 2696 325
imp 3567 3568
all 3569
all 3570
imp 3571 89
imp 746 3572
imp 3573 89
imp 3574 89
all 3575
imp 3576 89
imp 3577 89
all 3578
imp 3579 89
imp 699 650
imp 683 3581
all 3582
all 3583
imp 3584 89
all 3585
+ 364 1
= 3587 5
imp 3588 89
all 3589
imp 3590 89
= 8 364
imp 3592 89
all 3593
imp 3594 89
imp 3595 268
imp 229 3596
all 3597
= 759 5
imp 3599 89
all 3600
imp 3601 89
imp 2696 650
imp 3567 3603
all 3604
all 3605
imp 3606 89
all 3607
imp 3608 89
imp 3602 3609
imp 3598 3610
imp 229 3611
= 2232 5
imp 3613 89
all 3614
imp 3615 89
* 168 764
s 3617
= 7 3618
imp 3619 89
all 3620
imp 3621 89
* 1 3618
+ 3623 5
= 1574 3624
imp 3625 89
all 3626
imp 3627 89
imp 3628 89
imp 3622 3629
imp 3630 89
imp 3631 650
imp 511 3632
all 3633
all 3634
imp 3635 89
all 3636
imp 3637 89
imp 3616 3638
imp 271 3639
imp 229 3640
all 3641
= 2428 5
imp 3643 89
all 3644
imp 3645 89
= 961 521
imp 3647 89
all 3648
imp 3649 89
imp 3650 89
imp 518 3651
imp 3652 89
imp 3653 650
imp 511 3654
all 3655
all 3656
imp 3657 89
all 3658
imp 3659 89
imp 3646 3660
imp 271 3661
imp 229 3662
all 3663
all 3664
spec 663 127 1125
spec 3665 112 3666
spec 3642 17 3667
spec 3612 1 3668
mp 229 3669 1125
mp 3532 3670 1125
= 3587 3533
imp 3672 89
all 3673
imp 3674 89
= 759 3547
imp 3676 89
all 3677
imp 3678 89
imp 3552 3602
imp 3679 3680
= 2232 17
imp 3682 89
all 3683
imp 3684 89
imp 108 3616
imp 3685 3686
all 3687
+ 127 5
spec 125 127 1125
spec 3688 3689 3690
spec 3681 1 3691
= 3689 3689
spec 3673 5 1125
refl 3689
law 3695
mp 3693 3694 3696
intro 3697
mp 3675 3692 3698
mp 3538 3699 1125
mp 3591 3671 3700
= 810 886
imp 3702 89
all 3703
imp 3704 89
+ 891 364
= 17 3706
imp 3707 89
all 3708
imp 3709 89
imp 3710 89
imp 3705 3711
imp 3712 89
imp 3631 325
imp 880 3714
all 3715
all 3716
imp 3717 89
imp 3713 3718
imp 3719 89
imp 3720 89
all 3721
imp 3722 89
imp 3723 89
all 3724
imp 3725 89
* 563 112
s 3727
= 562 3728
imp 3729 89
all 3730
imp 3731 89
* 1 3728
+ 3733 127
= 5 3734
imp 3735 89
all 3736
imp 3737 89
imp 3738 89
imp 3732 3739
imp 3740 89
= 127 1538
imp 3742 89
all 3743
imp 3744 89
imp 3745 89
imp 1536 3746
imp 3747 89
= 112 1538
imp 3749 89
all 3750
imp 3751 89
imp 3752 89
imp 1536 3753
imp 3754 89
imp 3748 3755
imp 3567 3756
all 3757
all 3758
imp 3759 89
imp 3741 3760
imp 3761 89
imp 3762 89
all 3763
imp 3595 416
imp 229 3765
all 3766
= 8 512
imp 3768 89
all 3769
imp 3770 89
imp 3771 497
imp 229 3772
all 3773
* 884 127
s 3775
= 169 3776
imp 3777 89
all 3778
imp 3779 89
* 1 3776
+ 3781 17
= 5 3782
imp 3783 89
all 3784
imp 3785 89
imp 3786 89
imp 3780 3787
imp 3788 89
= 364 521
imp 3790 89
all 3791
imp 3792 89
imp 3793 89
imp 518 3794
imp 3795 89
imp 3796 535
imp 880 3797
all 3798
all 3799
imp 3800 89
imp 3789 3801
imp 3802 89
imp 3803 89
all 3804
imp 3805 89
imp 264 3806
imp 3774 3807
imp 493 3808
imp 264 368
imp 229 3810
all 3811
= 5 2838
imp 3813 89
all 3814
imp 3815 89
imp 3816 89
imp 2836 3817
imp 3818 89
= 512 692
imp 3820 89
all 3821
imp 3822 89
imp 3823 89
imp 689 3824
imp 3825 89
= 112 692
imp 3827 89
all 3828
imp 3829 89
imp 3830 89
imp 689 3831
imp 3832 89
imp 3826 3833
imp 511 3834
all 3835
all 3836
imp 3837 89
imp 3819 3838
imp 3839 89
imp 3840 89
all 3841
imp 3842 89
imp 363 3843
imp 3812 3844
imp 359 3845
all 3846
spec 551 1 1125
spec 550 5 3848
spec 3847 112 3849
spec 3809 17 3850
mp 225 3851 1125
mp 3767 3852 1125
= 3548 17
imp 3854 89
all 3855
imp 3856 89
= 113 3547
imp 3858 89
all 3859
imp 3860 89
+ 519 127
= 128 3862
imp 3863 89
all 3864
imp 3865 89
+ 3862 1
= 3867 5
imp 3868 89
all 3869
imp 3870 89
imp 3871 635
imp 3866 3872
= 3587 17
imp 3874 89
all 3875
imp 3876 89
imp 108 3591
imp 3877 3878
all 3879
spec 125 17 1125
spec 3880 3533 3881
spec 3873 5 3882
+ 17 364
= 3884 3533
spec 3859 364 1125
+ 1 112
= 113 3887
spec 15 17 1125
spec 3888 364 3889
mp 3885 3886 3890
intro 3891
mp 3861 3883 3892
mp 3857 3893 1125
mp 117 3853 3894
* 1145 5
s 3896
= 2313 3897
imp 3898 89
all 3899
imp 3900 89
* 1 3897
+ 3902 512
= 17 3903
imp 3904 89
all 3905
imp 3906 89
imp 3907 89
imp 3901 3908
imp 3909 89
= 169 764
imp 3911 89
all 3912
imp 3913 89
* 168 1574
s 3915
= 7 3916
imp 3917 89
all 3918
imp 3919 89
* 1 3916
+ 3921 5
= 961 3922
imp 3923 89
all 3924
imp 3925 89
imp 3926 89
imp 3920 3927
imp 3928 89
imp 3929 325
imp 3914 3930
all 3931
all 3932
imp 3933 89
imp 3910 3934
imp 3935 89
imp 3936 89
all 3937
imp 3938 89
imp 3939 89
all 3940
imp 3941 89
spec 3940 1 1125
imp 2696 3755
imp 3567 3944
all 3945
all 3946
imp 3947 89
imp 3741 3948
imp 3949 89
spec 3721 17 1125
mp 3741 1125 1125
= 665 690
imp 3953 89
all 3954
imp 3955 89
= 7 2123
imp 3957 89
all 3958
imp 3959 89
+ 2128 5
= 364 3961
imp 3962 89
all 3963
imp 3964 89
imp 3965 89
imp 3960 3966
imp 3967 89
= 127 3961
imp 3969 89
all 3970
imp 3971 89
imp 3972 89
imp 3960 3973
imp 3974 89
imp 3968 3975
imp 3956 3976
= 364 692
imp 3978 89
all 3979
imp 3980 89
imp 3981 89
imp 689 3982
imp 3983 89
imp 3826 3984
imp 3914 3985
all 3986
spec 3987 5 1125
spec 3977 1 3988
mp 3567 3989 1125
* 283 764
s 3991
= 7 3992
imp 3993 89
all 3994
imp 3995 89
* 1 3992
+ 3997 5
= 1574 3998
imp 3999 89
all 4000
imp 4001 89
imp 4002 89
imp 3996 4003
imp 4004 89
imp 4005 3968
imp 3956 4006
imp 3929 3826
imp 3914 4008
all 4009
spec 4010 5 1125
spec 4007 1 4011
mp 3567 4012 1125
mp 2696 4013 1125
mp 3748 3990 4014
intro 4015
intro 4016
gen 4017
gen 4018
mp 3947 3952 4019
intro 4020
mp 3950 3951 4021
intro 4022
mp 3723 3943 4023
intro 4024
intro 4025
mp 3759 1125 1125
intro 4027
intro 4028
mp 3761 1125 4029
intro 4030
dne 4031
mp 3759 4026 4032
intro 4033
intro 3952
intro 4035
mp 3761 1125 4036
intro 4037
dne 4038
mp 3741 4034 4039
intro 4040
mp 3762 4041 1125
mp 3942 1125 4042
intro 4043
gen 4044
mp 3764 3895 4045
intro 4046
dne 4047
mp 3726 1125 4048
intro 4049
gen 4050
mp 3586 3701 4051
intro 4052
dne 4053
intro 4054
mp 3538 1125 1125
intro 4056
intro 4057
mp 3540 1125 4058
intro 4059
dne 4060
mp 3538 4055 4061
intro 4062
mp 3532 1125 1125
intro 4064
intro 4065
mp 3540 1125 4066
intro 4067
dne 4068
mp 3532 4063 4069
intro 4070
mp 3541 1125 1125
intro 4072
intro 4073
mp 3543 1125 4074
intro 4075
dne 4076
mp 3541 4071 4077
intro 4078
mp 229 1125 1125
intro 4080
intro 4081
mp 3543 1125 4082
intro 4083
dne 4084
mp 229 4079 4085
intro 4086
mp 3544 4087 1125
mp 3580 1125 4088
intro 4089
gen 4090
mp 3546 3563 4091
intro 4092
dne 4093
gen 4094
gen 4095
gen 4096
gen 4097
mp 716 3529 4098
intro 4099
= 169 127
imp 4101 89
all 4102
imp 4103 89
imp 699 3755
imp 4104 4105
all 4106
all 4107
imp 4108 89
all 4109
imp 4110 89
imp 264 4111
all 4112
= 25 17
imp 4114 89
all 4115
imp 4116 89
spec 4112 5 1125
spec 92 5 1125
mp 4117 4118 4119
intro 4120
= 169 561
imp 4122 89
all 4123
imp 4124 89
imp 4125 4105
all 4126
all 4127
imp 4128 89
all 4129
imp 4130 89
imp 423 4131
imp 4112 4132
all 4133
= 2 17
imp 4135 89
all 4136
imp 4137 89
= 169 0
imp 4139 89
all 4140
imp 4141 89
imp 4142 651
all 4143
all 4144
imp 4145 89
all 4146
imp 4147 89
imp 4138 4148
ind 4112
= 0 318
imp 4151 89
all 4152
imp 4153 89
imp 4154 89
imp 307 4155
imp 4156 89
imp 1545 4157
imp 4142 4158
all 4159
all 4160
spec 4146 0 1125
= 169 17
imp 4163 89
all 4164
imp 4165 89
spec 181 5 1125
= 665 0
imp 4168 89
all 4169
imp 4170 89
= 665 5
imp 4172 89
all 4173
imp 4174 89
imp 97 4175
imp 4171 4176
= 562 17
imp 4178 89
all 4179
imp 4180 89
imp 108 2754
imp 4181 4182
all 4183
spec 125 6 1125
spec 4184 0 4185
spec 4177 5 4186
mp 4142 4187 1125
spec 97 5 1125
mp 4138 4188 4189
mp 4166 4167 4190
intro 4191
dne 4192
intro 4193
intro 4194
gen 4195
gen 4196
mp 4161 4162 4197
intro 4198
intro 4199
mp 4149 4150 4200
mp 264 1125 1125
= 169 563
imp 4203 89
all 4204
imp 4205 89
imp 2696 535
imp 4206 4207
all 4208
all 4209
imp 4210 89
all 4211
imp 4212 89
= 519 3961
imp 4214 89
all 4215
imp 4216 89
imp 4217 89
imp 3960 4218
imp 4219 89
imp 4220 89
all 4221
imp 699 89
all 4223
imp 4224 89
= 764 318
imp 4226 89
all 4227
imp 4228 89
imp 4229 89
imp 307 4230
imp 4231 89
imp 4232 89
all 4233
imp 4234 89
all 4235
spec 335 364 1125
spec 4236 127 4237
spec 4225 5 4238
= 169 884
imp 4240 89
all 4241
imp 4242 89
imp 3631 3833
imp 4243 4244
all 4245
all 4246
imp 4247 89
all 4248
imp 4249 89
= 5 2219
imp 4251 89
all 4252
imp 4253 89
imp 4254 89
imp 2217 4255
imp 4256 89
imp 3984 3833
imp 683 4258
all 4259
all 4260
imp 4261 89
imp 4257 4262
imp 4263 89
imp 4264 89
all 4265
= 216 364
imp 4267 89
all 4268
imp 4269 89
= 59 512
imp 4271 89
all 4272
imp 4273 89
imp 3595 4274
imp 229 4275
all 4276
= 5 2415
imp 4278 89
all 4279
imp 4280 89
imp 4281 89
imp 2413 4282
imp 4283 89
= 512 2689
imp 4285 89
all 4286
imp 4287 89
imp 4288 89
imp 2687 4289
imp 4290 89
= 112 2689
imp 4292 89
all 4293
imp 4294 89
imp 4295 89
imp 2687 4296
imp 4297 89
imp 4291 4298
imp 3567 4299
all 4300
all 4301
imp 4302 89
imp 4284 4303
imp 4304 89
imp 4305 89
all 4306
imp 4307 89
imp 3595 4308
imp 4277 4309
imp 4270 4310
= 216 512
imp 4312 89
all 4313
imp 4314 89
= 59 519
imp 4316 89
all 4317
imp 4318 89
imp 264 4319
imp 229 4320
all 4321
= 5 2174
imp 4323 89
all 4324
imp 4325 89
imp 4326 89
imp 2172 4327
imp 4328 89
= 519 3624
imp 4330 89
all 4331
imp 4332 89
imp 4333 89
imp 3622 4334
imp 4335 89
= 112 3624
imp 4337 89
all 4338
imp 4339 89
imp 4340 89
imp 3622 4341
imp 4342 89
imp 4336 4343
imp 511 4344
all 4345
all 4346
imp 4347 89
imp 4329 4348
imp 4349 89
imp 4350 89
all 4351
imp 4352 89
imp 3771 4353
imp 4322 4354
imp 4315 4355
all 4356
= 690 521
imp 4358 89
all 4359
imp 4360 89
imp 4361 89
imp 518 4362
imp 4363 89
imp 4364 535
imp 511 4365
all 4366
all 4367
imp 4368 89
imp 507 4369
imp 4370 89
imp 4371 89
all 4372
imp 4373 89
imp 264 4374
imp 500 4375
imp 493 4376
all 4377
all 4378
spec 551 5 1125
spec 4379 112 4380
spec 4357 17 4381
spec 4311 1 4382
mp 359 4383 1125
= 8 519
imp 4385 89
all 4386
imp 4387 89
imp 4388 4274
imp 229 4389
spec 4390 1 1125
mp 229 4391 1125
= 128 512
imp 4393 89
all 4394
imp 4395 89
= 25 364
imp 4397 89
all 4398
imp 4399 89
imp 3591 108
imp 4400 4401
spec 125 1 1125
spec 124 112 4403
spec 4402 364 4404
mp 363 4405 1125
mp 4396 4406 1125
mp 3771 4392 4407
intro 4408
intro 4409
gen 4410
mp 371 4384 4411
= 2232 127
imp 4413 89
all 4414
imp 4415 89
= 25 690
imp 4417 89
all 4418
imp 4419 89
imp 3646 108
imp 4420 4421
spec 124 512 4403
spec 4422 112 4423
imp 2663 2822
= 8 764
imp 4426 89
all 4427
imp 4428 89
imp 2696 4429
all 4430
= 1574 318
imp 4432 89
all 4433
imp 4434 89
imp 4435 89
imp 307 4436
imp 4437 89
= 8 1574
imp 4439 89
all 4440
imp 4441 89
imp 4438 4442
all 4443
all 4444
spec 556 512 1125
spec 4445 364 4446
spec 4431 17 4447
spec 4425 1 4448
mp 4220 4449 1125
mp 4388 4424 4450
mp 4416 4451 1125
mp 363 4412 4452
= 169 1145
imp 4454 89
all 4455
imp 4456 89
imp 3929 4298
imp 4457 4458
all 4459
all 4460
imp 4461 89
all 4462
imp 4463 89
spec 4462 1 1125
= 5 364
imp 4466 89
= 665 519
imp 4468 89
all 4469
imp 4470 89
* 283 690
s 4472
= 7 4473
imp 4474 89
all 4475
imp 4476 89
* 1 4473
+ 4478 5
= 512 4479
imp 4480 89
all 4481
imp 4482 89
imp 4483 89
imp 4477 4484
imp 4485 89
= 127 4479
imp 4487 89
all 4488
imp 4489 89
imp 4490 89
imp 4477 4491
imp 4492 89
imp 4486 4493
imp 4471 4494
= 364 3624
imp 4496 89
all 4497
imp 4498 89
imp 4499 89
imp 3622 4500
imp 4501 89
imp 4336 4502
imp 880 4503
all 4504
spec 4505 5 1125
spec 4495 1 4506
mp 683 4507 1125
* 283 1574
s 4509
= 7 4510
imp 4511 89
all 4512
imp 4513 89
* 1 4510
+ 4515 5
= 961 4516
imp 4517 89
all 4518
imp 4519 89
imp 4520 89
imp 4514 4521
imp 4522 89
imp 4523 4486
imp 4471 4524
* 168 961
s 4526
= 7 4527
imp 4528 89
all 4529
imp 4530 89
* 1 4527
+ 4532 5
= 848 4533
imp 4534 89
all 4535
imp 4536 89
imp 4537 89
imp 4531 4538
imp 4539 89
imp 4540 4336
imp 880 4541
all 4542
spec 4543 5 1125
spec 4525 1 4544
mp 683 4545 1125
mp 3631 4546 1125
mp 3984 4508 4547
intro 4548
= 25 512
imp 4550 89
all 4551
imp 4552 89
imp 947 89
imp 4554 4175
imp 121 4555
spec 210 5 1125
spec 4556 364 4557
= 665 6
imp 4559 89
all 4560
imp 4561 89
imp 4562 121
spec 252 5 1125
spec 4563 364 4564
mp 4243 4565 1125
mp 4553 4558 4566
mp 4467 4567 1125
mp 683 4549 4568
mp 3833 1125 4569
intro 4570
* 6 690
s 4572
= 169 4573
imp 4574 89
all 4575
imp 4576 89
* 1 4573
+ 4578 17
= 127 4579
imp 4580 89
all 4581
imp 4582 89
imp 4583 89
imp 4577 4584
imp 4585 89
= 1 17
refl 5
law 4588
subst 4587 5 364 1125 4589
* 884 764
s 4591
= 7 4592
imp 4593 89
all 4594
imp 4595 89
* 1 4592
+ 4597 5
= 1574 4598
imp 4599 89
all 4600
imp 4601 89
imp 4602 89
imp 4596 4603
imp 4604 89
* 1145 690
s 4606
= 7 4607
imp 4608 89
all 4609
imp 4610 89
* 1 4607
+ 4612 5
= 127 4613
imp 4614 89
all 4615
imp 4616 89
imp 4617 89
imp 4611 4618
imp 4619 89
= 562 4592
imp 4621 89
all 4622
imp 4623 89
+ 4597 127
= 1574 4625
imp 4626 89
all 4627
imp 4628 89
imp 4629 89
imp 4624 4630
imp 4631 89
* 1145 1574
s 4633
= 810 4634
imp 4635 89
all 4636
imp 4637 89
* 1 4634
+ 4639 364
= 961 4640
imp 4641 89
all 4642
imp 4643 89
imp 4644 89
imp 4638 4645
imp 4646 89
= 7 4634
imp 4648 89
all 4649
imp 4650 89
+ 4639 5
= 961 4652
imp 4653 89
all 4654
imp 4655 89
imp 4656 89
imp 4651 4657
imp 4658 89
= 127 1
imp 4659 4660
imp 4647 4661
* 1353 961
s 4663
= 169 4664
imp 4665 89
all 4666
imp 4667 89
* 1 4664
+ 4669 17
= 848 4670
imp 4671 89
all 4672
imp 4673 89
imp 4674 89
imp 4668 4675
imp 4676 89
= 7 4664
imp 4678 89
all 4679
imp 4680 89
+ 4669 5
= 848 4682
imp 4683 89
all 4684
imp 4685 89
imp 4686 89
imp 4681 4687
imp 4688 89
imp 4689 104
imp 4677 4690
all 4691
* 283 848
s 4693
= 169 4694
imp 4695 89
all 4696
imp 4697 89
* 1 4694
+ 4699 17
= 751 4700
imp 4701 89
all 4702
imp 4703 89
imp 4704 89
imp 4698 4705
imp 4706 89
= 7 4694
imp 4708 89
all 4709
imp 4710 89
+ 4699 5
= 751 4712
imp 4713 89
all 4714
imp 4715 89
imp 4716 89
imp 4711 4717
imp 4718 89
imp 4719 104
imp 4707 4720
all 4721
all 4722
= 840 462
imp 4724 89
all 4725
imp 4726 89
imp 4727 89
imp 460 4728
imp 4729 89
= 840 617
imp 4731 89
all 4732
imp 4733 89
imp 4734 89
imp 616 4735
imp 4736 89
imp 4737 104
imp 4730 4738
all 4739
all 4740
all 4741
spec 630 764 1125
spec 4742 690 4743
spec 4723 364 4744
spec 4692 112 4745
spec 4662 1 4746
mp 4632 4747 1125
mp 4605 4748 1125
subst 4620 112 1 4749 1125
intro 4750
* 6 1574
s 4752
= 169 4753
imp 4754 89
all 4755
imp 4756 89
* 1 4753
+ 4758 17
= 961 4759
imp 4760 89
all 4761
imp 4762 89
imp 4763 89
imp 4757 4764
imp 4765 89
= 1 512
refl 364
law 4768
subst 4767 364 5 4590 4769
subst 4766 5 364 4770 1125
mp 4605 4751 4771
subst 4586 364 5 4590 4772
mp 3833 1125 4773
intro 4774
mp 4467 4571 4775
intro 4776
dne 4777
intro 4778
intro 4779
gen 4780
gen 4781
mp 4247 4465 4782
intro 4783
intro 4784
mp 4261 1125 1125
intro 4786
intro 4787
mp 4263 1125 4788
intro 4789
dne 4790
mp 4261 4785 4791
intro 4792
mp 4257 1125 1125
intro 4794
intro 4795
mp 4263 1125 4796
intro 4797
dne 4798
mp 4257 4793 4799
intro 4800
mp 4264 4801 1125
mp 4464 1125 4802
intro 4803
gen 4804
mp 4266 4453 4805
intro 4806
dne 4807
mp 4250 1125 4808
intro 4809
gen 4810
mp 4222 4239 4811
intro 4812
dne 4813
mp 4213 1125 4814
intro 4815
gen 4816
mp 4110 4202 4817
intro 4818
dne 4819
intro 4820
= 25 168
imp 4822 89
all 4823
imp 4824 89
imp 186 108
imp 4825 4826
spec 124 193 4403
spec 4827 17 4828
spec 102 1 1125
mp 102 4829 4830
mp 423 4831 1125
mp 264 4821 4832
intro 4833
intro 4834
gen 4835
mp 4134 4201 4836
mp 4113 4121 4837
intro 4838
intro 4839
intro 4840
gen 4841
gen 4842
gen 4843
gen 4844
mp 664 4100 4845
intro 4846
+ 470 5
= 4848 364
imp 4849 89
all 4850
imp 4851 89
imp 4852 89
imp 616 4853
imp 4854 89
+ 470 17
= 4856 364
imp 4857 89
all 4858
imp 4859 89
imp 4860 89
imp 460 4861
imp 4862 89
* 2213 1
+ 4864 112
= 4865 512
imp 4866 89
all 4867
imp 4868 89
imp 4869 89
imp 2607 4870
imp 4871 89
+ 4864 5
= 4873 512
imp 4874 89
all 4875
imp 4876 89
imp 4877 89
imp 2667 4878
imp 4879 89
imp 4880 947
imp 4872 4881
* 2409 1
+ 4883 17
= 4884 519
imp 4885 89
all 4886
imp 4887 89
imp 4888 89
imp 2413 4889
imp 4890 89
= 7 2409
imp 4892 89
all 4893
imp 4894 89
+ 4883 5
= 4896 519
imp 4897 89
all 4898
imp 4899 89
imp 4900 89
imp 4895 4901
imp 4902 89
imp 4903 104
imp 4891 4904
all 4905
= 587 690
imp 4907 89
all 4908
imp 4909 89
imp 4910 89
imp 586 4911
imp 4912 89
= 289 690
imp 4914 89
all 4915
imp 4916 89
imp 4917 89
imp 287 4918
imp 4919 89
imp 4920 104
imp 4913 4921
all 4922
all 4923
spec 606 127 1125
spec 4924 302 4925
spec 4906 5 4926
spec 4882 1 4927
imp 2675 4880
* 514 1
+ 4930 5
= 4931 519
imp 4932 89
all 4933
imp 4934 89
imp 4935 89
imp 518 4936
imp 4937 89
imp 528 4938
all 4939
= 690 318
imp 4941 89
all 4942
imp 4943 89
imp 4944 89
imp 307 4945
imp 4946 89
= 309 690
imp 4948 89
all 4949
imp 4950 89
imp 4951 89
imp 307 4952
imp 4953 89
imp 4947 4954
all 4955
all 4956
spec 611 127 1125
spec 4957 112 4958
spec 4940 17 4959
spec 4929 5 4960
mp 469 4961 1125
mp 4863 4928 4962
spec 4929 1 4960
mp 624 4964 1125
mp 4855 4963 4965
intro 4966
intro 4967
gen 4968
gen 4969
gen 4970
gen 4971
gen 4972
mp 631 4847 4973
intro 4974
mp 307 1125 1125
intro 4976
intro 4977
mp 324 1125 4978
intro 4979
dne 4980
mp 307 1125 4981
mp 322 1125 1125
intro 4983
intro 4984
mp 324 1125 4985
intro 4986
dne 4987
spec 4858 1 1125
* 428 5
+ 4990 17
= 4991 1
= 1 364
refl 127
law 4994
subst 4993 127 318 1125 4995
= 4991 42
= 470 461
spec 66 303 1125
spec 4998 1 4999
refl 309
law 5001
subst 4997 308 317 5000 5002
subst 4992 318 127 4996 5003
mp 310 4989 5004
intro 5005
mp 4860 1125 5006
intro 5007
gen 5008
mp 321 4988 5009
intro 5010
dne 5011
mp 313 4982 5012
intro 5013
intro 5014
gen 5015
gen 5016
gen 5017
gen 5018
mp 612 4975 5019
intro 5020
imp 573 89
all 5022
= 112 17
+ 568 17
= 569 5025
+ 1 127
= 5027 3887
= 127 112
imp 5028 5029
+ 1 364
= 5031 13
= 364 5
imp 5032 5033
all 5034
spec 46 112 1125
spec 5035 17 5036
spec 5030 568 5037
* 563 17
+ 5039 127
= 5040 1
= 512 1
* 563 1
+ 5043 112
+ 5039 112
= 5044 5045
imp 264 947
imp 121 5047
spec 214 5 1125
spec 5048 1 5049
= 665 563
imp 5051 89
all 5052
imp 5053 89
= 562 884
imp 5055 89
all 5056
imp 5057 89
+ 732 112
= 5059 512
+ 5043 127
= 5061 512
imp 5062 204
imp 5060 5063
imp 5058 5064
= 810 1145
imp 5066 89
all 5067
imp 5068 89
+ 885 127
= 5070 519
* 884 1
+ 5072 364
= 5073 519
imp 5074 204
imp 5071 5075
imp 5069 5076
all 5077
= 2313 1353
imp 5079 89
all 5080
imp 5081 89
+ 3896 364
= 5083 690
* 1145 1
+ 5085 17
= 5086 690
imp 5087 204
imp 5084 5088
imp 5082 5089
all 5090
all 5091
= 562 1528
imp 5093 89
all 5094
imp 5095 89
* 1353 5
+ 5097 112
= 5098 764
* 1353 1
+ 5100 17
= 5101 764
imp 5102 204
imp 5099 5103
imp 5096 5104
all 5105
all 5106
all 5107
= 569 1574
= 572 1574
imp 5110 204
imp 5109 5111
imp 567 5112
all 5113
all 5114
all 5115
all 5116
spec 581 364 1125
spec 5117 127 5118
spec 5108 17 5119
spec 5092 112 5120
spec 5078 1 5121
spec 5065 5 5122
mp 5054 5123 1125
mp 573 5124 1125
mp 570 5125 1125
mp 108 5050 5126
= 810 884
imp 5128 89
all 5129
imp 5130 89
= 5040 512
= 5044 512
imp 5133 264
imp 5132 5134
imp 5131 5135
= 2313 1145
imp 5137 89
all 5138
imp 5139 89
+ 885 364
= 5141 519
+ 5072 127
= 5143 519
imp 5144 204
imp 5142 5145
imp 5140 5146
all 5147
= 2509 1353
imp 5149 89
all 5150
imp 5151 89
+ 3896 512
= 5153 690
imp 5154 5088
imp 5152 5155
all 5156
all 5157
spec 5108 112 5119
spec 5158 17 5159
spec 5148 5 5160
spec 5136 1 5161
mp 567 5162 1125
mp 570 5163 1125
mp 573 5164 1125
mp 204 5127 5165
subst 4587 5 1 5166 4589
subst 2873 1 5 5167 2875
refl 5025
law 5169
subst 5046 5 1 5168 5170
= 1 5059
refl 572
law 5173
subst 5172 572 364 1125 5174
subst 5042 572 5025 5171 5175
subst 5041 364 5025 5176 1125
mp 5026 5038 5177
mp 5024 1125 5178
intro 5179
gen 5180
mp 5023 1125 5181
intro 5182
dne 5183
mp 37 1125 5184
intro 5185
gen 5186
mp 590 1125 5187
intro 5188
dne 5189
intro 5190
mp 598 1125 1125
intro 5192
intro 5193
mp 600 1125 5194
intro 5195
dne 5196
mp 598 5191 5197
intro 5198
mp 287 1125 1125
intro 5200
intro 5201
mp 600 1125 5202
intro 5203
dne 5204
mp 287 5199 5205
intro 5206
mp 601 5207 1125
intro 5208
mp 591 1125 1125
intro 5210
intro 5211
mp 593 1125 5212
intro 5213
dne 5214
mp 591 5209 5215
intro 5216
mp 586 1125 1125
intro 5218
intro 5219
mp 593 1125 5220
intro 5221
dne 5222
mp 586 5217 5223
intro 5224
mp 594 5225 1125
intro 5226
intro 5227
gen 5228
gen 5229
gen 5230
gen 5231
mp 607 5021 5232
intro 5233
s 5040
+ 5235 1
= 5236 5040
imp 5237 89
all 5238
imp 5239 89
spec 181 569 1125
+ 5059 1
= 5242 5040
imp 5243 89
all 5244
imp 5245 89
= 5236 5059
imp 5247 89
all 5248
imp 5249 89
* 884 112
+ 5251 364
s 5252
+ 5253 1
* 884 17
+ 5255 127
= 5254 5256
imp 5257 89
all 5258
imp 5259 89
+ 5256 1
= 5261 5
imp 5262 89
all 5263
imp 5264 89
= 5254 5
imp 5266 89
all 5267
imp 5268 89
imp 5265 5269
imp 5260 5270
* 1145 127
+ 5272 512
s 5273
+ 5274 1
= 5275 17
imp 5276 89
all 5277
imp 5278 89
= 5275 5
imp 5280 89
all 5281
imp 5282 89
imp 108 5283
imp 5279 5284
all 5285
s 569
spec 125 5287 1125
spec 5286 572 5288
spec 5271 569 5289
+ 5039 563
+ 5291 1
= 5292 5059
imp 5293 89
all 5294
imp 5295 89
= 5236 5291
imp 5297 89
all 5298
imp 5299 89
+ 5251 884
= 5254 5301
imp 5302 89
all 5303
imp 5304 89
+ 5301 1
= 5306 5
imp 5307 89
all 5308
imp 5309 89
imp 5310 5269
imp 5305 5311
+ 568 561
spec 5286 5313 5288
spec 5312 572 5314
+ 5039 561
+ 5316 1
= 5317 5291
imp 5318 89
all 5319
imp 5320 89
= 5236 5316
imp 5322 89
all 5323
imp 5324 89
+ 5251 563
= 5254 5326
imp 5327 89
all 5328
imp 5329 89
+ 5326 1
= 5331 5
imp 5332 89
all 5333
imp 5334 89
imp 5335 5269
imp 5330 5336
+ 568 283
spec 5286 5338 5288
spec 5337 5313 5339
= 5287 5338
= 5235 1
imp 5342 5269
spec 110 5287 1125
spec 5343 5338 5344
= 1 5316
addS 568 112
law 5347
refl 5338
law 5349
subst 5346 5338 5287 5348 5350
mp 5341 5345 5351
mp 5325 5340 5352
+ 5039 1
= 5354 5039
imp 5355 89
all 5356
imp 5357 89
+ 5251 1
= 5359 5251
imp 5360 89
all 5361
imp 5362 89
= 810 5
imp 5364 89
all 5365
imp 5366 89
+ 5251 5
= 5331 5368
imp 5369 89
all 5370
imp 5371 89
imp 5367 5372
imp 5363 5373
+ 5272 1
= 5375 5272
imp 5376 89
all 5377
imp 5378 89
+ 5272 17
+ 5380 1
+ 5272 5
= 5381 5382
imp 5383 89
all 5384
imp 5385 89
imp 108 5386
imp 5379 5387
all 5388
* 1353 364
+ 5390 1
= 5391 112
imp 5392 89
all 5393
imp 5394 89
+ 5390 17
+ 5396 1
= 5397 135
imp 5398 89
all 5399
imp 5400 89
imp 108 5401
imp 5395 5402
all 5403
all 5404
spec 144 568 1125
spec 5405 568 5406
spec 5389 283 5407
spec 5374 561 5408
spec 92 568 1125
mp 5358 5409 5410
mp 567 5411 1125
mp 5321 5353 5412
mp 5300 5315 5413
+ 732 1
= 5415 5059
imp 5416 89
all 5417
imp 5418 89
= 5292 732
imp 5420 89
all 5421
imp 5422 89
= 5306 5255
imp 5424 89
all 5425
imp 5426 89
+ 5255 1
= 5428 5
imp 5429 89
all 5430
imp 5431 89
imp 5432 5310
imp 5427 5433
+ 5272 1145
+ 5435 1
= 5436 17
imp 5437 89
all 5438
imp 5439 89
= 5436 5
imp 5441 89
all 5442
imp 5443 89
imp 108 5444
imp 5440 5445
all 5446
spec 125 5313 1125
spec 5447 571 5448
spec 5434 572 5449
* 563 168
+ 5451 1
= 5452 732
imp 5453 89
all 5454
imp 5455 89
= 5292 5451
imp 5457 89
all 5458
imp 5459 89
* 884 283
= 5306 5461
imp 5462 89
all 5463
imp 5464 89
+ 5461 1
= 5466 5
imp 5467 89
all 5468
imp 5469 89
imp 5470 5310
imp 5465 5471
* 561 6
spec 5447 5473 5448
spec 5472 571 5474
= 5313 5473
= 5291 1
imp 5477 5310
spec 110 5313 1125
spec 5478 5473 5479
= 1 5451
mulS 561 5
law 5482
refl 5473
law 5484
subst 5481 5473 5313 5483 5485
mp 5476 5480 5486
mp 5460 5475 5487
= 810 563
imp 5489 89
all 5490
imp 5491 89
= 2313 884
imp 5493 89
all 5494
imp 5495 89
= 5466 885
imp 5497 89
all 5498
imp 5499 89
imp 4175 5500
imp 5496 5501
= 2509 1145
imp 5503 89
all 5504
imp 5505 89
* 1145 17
+ 5507 1
= 5508 3896
imp 5509 89
all 5510
imp 5511 89
imp 108 5512
imp 5506 5513
all 5514
= 2877 112
imp 5516 89
all 5517
imp 5518 89
+ 3190 1
= 5520 148
imp 5521 89
all 5522
imp 5523 89
imp 108 5524
imp 5519 5525
all 5526
all 5527
spec 157 561 1125
spec 5528 561 5529
spec 5515 6 5530
spec 5502 1 5531
spec 92 561 1125
mp 5492 5532 5533
mp 186 5534 1125
mp 5456 5488 5535
mp 5423 5450 5536
= 572 572
spec 5417 17 1125
mp 5538 5539 5174
intro 5540
mp 5419 5537 5541
mp 5296 5414 5542
mp 5250 5290 5543
= 572 569
= 5059 1
imp 5546 5265
spec 110 572 1125
spec 5547 569 5548
= 1 5040
refl 569
law 5551
subst 5550 569 364 1125 5552
subst 5546 364 569 5553 1125
mp 5545 5549 5554
mp 5246 5544 5555
mp 5240 5241 5556
intro 5557
imp 204 89
spec 559 1 1125
spec 558 5 5560
mp 5559 5561 1125
mp 186 5558 5562
intro 5563
dne 5564
intro 5565
intro 5566
intro 5567
gen 5568
gen 5569
gen 5570
gen 5571
gen 5572
gen 5573
mp 582 5234 5574
intro 5575
imp 2873 89
spec 209 5 2823
imp 272 264
spec 206 5 1125
spec 5579 1 5580
mp 200 5581 1125
mp 204 5578 5582
imp 947 121
spec 110 5 1125
spec 5584 1 5585
subst 2873 1 5 1125 2875
mp 104 5586 5587
mp 108 1125 5588
intro 5589
mp 5577 5583 5590
intro 5591
gen 5592
gen 5593
mp 560 5576 5594
intro 5595
+ 5 317
= 5597 127
spec 4398 317 1125
* 5 428
+ 17 5600
= 5601 1
= 25 42
spec 15 5 1125
spec 5603 317 5604
subst 5602 318 127 4996 5605
mp 5598 5599 5606
intro 5607
mp 4400 1125 5608
intro 5609
gen 5610
mp 321 4988 5611
intro 5612
dne 5613
intro 5614
gen 5615
gen 5616
gen 5617
gen 5618
mp 557 5596 5619
intro 5620
= 7 127
imp 5622 89
all 5623
imp 5624 89
* 6 364
s 5626
* 5627 1
* 2213 17
s 5629
= 5628 5630
imp 5631 89
all 5632
imp 5633 89
imp 5625 5634
all 5635
imp 5636 89
all 5637
imp 204 368
imp 229 5639
all 5640
* 6 512
s 5642
* 5643 1
* 2123 17
s 5645
= 5644 5646
imp 5647 89
all 5648
imp 5649 89
imp 423 5650
all 5651
imp 5652 89
all 5653
imp 5654 89
imp 5641 5655
imp 359 5656
spec 442 17 1125
spec 5657 5 5658
mp 493 5659 1125
mp 500 5660 1125
= 5 2608
imp 5662 89
all 5663
imp 5664 89
imp 5665 89
imp 2607 5666
imp 5667 89
imp 699 3833
imp 683 5669
all 5670
all 5671
imp 5672 89
imp 5668 5673
imp 5674 89
imp 5675 89
all 5676
imp 5677 89
s 4990
* 427 364
+ 5680 17
* 5679 5681
+ 364 5682
= 5683 462
imp 5684 89
all 5685
imp 5686 89
imp 5687 89
imp 460 5688
imp 5689 89
* 2409 112
s 5691
* 2408 519
+ 5693 127
* 5692 5694
+ 519 5695
= 5696 521
imp 5697 89
all 5698
imp 5699 89
imp 5700 89
imp 518 5701
imp 5702 89
imp 528 5703
imp 511 5704
all 5705
all 5706
imp 5707 89
imp 5690 5708
imp 5709 89
s 308
* 302 127
+ 5712 5
* 5711 5713
+ 127 5714
spec 5676 5715 1125
= 25 427
imp 5717 89
all 5718
imp 5719 89
imp 121 4562
spec 175 5 1125
spec 5721 302 5722
= 128 427
imp 5724 89
all 5725
imp 5726 89
= 25 127
imp 5728 89
all 5729
imp 5730 89
= 113 364
imp 5732 89
all 5733
imp 5734 89
imp 3591 121
imp 5735 5736
= 128 17
imp 5738 89
all 5739
imp 5740 89
imp 108 635
imp 5741 5742
all 5743
spec 125 5 1125
spec 5744 112 5745
spec 5737 302 5746
mp 5731 5747 1125
+ 2077 1
= 5749 427
imp 5750 89
all 5751
imp 5752 89
= 128 2077
imp 5754 89
all 5755
imp 5756 89
* 51 364
= 3587 5758
imp 5759 89
all 5760
imp 5761 89
+ 5758 1
= 5763 5
imp 5764 89
all 5765
imp 5766 89
imp 5767 3591
imp 5762 5768
= 759 17
imp 5770 89
all 5771
imp 5772 89
imp 108 3602
imp 5773 5774
all 5775
spec 125 112 1125
spec 5776 2054 5777
spec 5769 302 5778
= 112 2054
imp 4660 3591
spec 110 112 1125
spec 5781 2054 5782
= 1 2077
spec 56 112 1125
refl 2054
law 5786
subst 5784 2054 112 5785 5787
mp 5780 5783 5788
mp 5757 5779 5789
= 128 127
imp 5791 89
all 5792
imp 5793 89
= 216 283
imp 5795 89
all 5796
imp 5797 89
= 216 561
imp 5799 89
all 5800
imp 5801 89
= 5763 568
imp 5803 89
all 5804
imp 5805 89
imp 3591 5806
imp 5802 5807
= 216 563
imp 5809 89
all 5810
imp 5811 89
+ 2092 1
= 5813 732
imp 5814 89
all 5815
imp 5816 89
imp 108 5817
imp 5812 5818
all 5819
= 5813 148
imp 5821 89
all 5822
imp 5823 89
imp 108 5824
imp 493 5825
all 5826
all 5827
spec 157 51 1125
spec 5828 168 5829
spec 5820 112 5830
spec 5808 112 5831
spec 220 17 1125
mp 5798 5832 5833
spec 92 112 1125
mp 5794 5834 5835
mp 5753 5790 5836
mp 5727 5748 5837
mp 5720 5723 5838
mp 460 1125 5839
* 1 5713
+ 5841 127
* 5842 303
+ 5843 5
= 5715 5844
spec 5685 5842 1125
s 470
* 5847 5681
+ 364 5848
* 1 5681
+ 5850 364
* 5851 428
+ 5852 17
= 5849 5853
s 4864
* 2212 512
+ 5856 5
* 5855 5857
+ 512 5858
* 1 5857
+ 5860 512
* 5861 2213
+ 5862 5
= 5859 5863
all 5864
s 4883
* 2408 17
+ 5867 5
* 5866 5868
+ 17 5869
* 1 5868
+ 5871 17
* 5872 2409
+ 5873 5
= 5870 5874
all 5875
all 5876
spec 455 302 1125
spec 5877 127 5878
spec 5865 5 5879
spec 5854 1 5880
mp 5845 5846 5881
intro 5882
mp 5687 5840 5883
intro 5884
mp 5690 1125 5885
= 4930 5695
imp 5887 89
all 5888
imp 5889 89
* 2168 1
= 5891 5
imp 5892 89
all 5893
imp 5894 89
= 3007 2174
imp 5896 89
all 5897
imp 5898 89
imp 5899 89
imp 2172 5900
imp 5901 89
imp 5895 5902
imp 2181 5903
+ 5856 112
* 5630 5905
* 561 690
s 5907
= 169 5908
imp 5909 89
all 5910
imp 5911 89
* 1 5908
+ 5913 17
= 764 5914
imp 5915 89
all 5916
imp 5917 89
imp 5918 89
imp 5912 5919
imp 5920 89
* 5908 1
= 5922 5
imp 5923 89
all 5924
imp 5925 89
+ 764 5
= 5927 5914
imp 5928 89
all 5929
imp 5930 89
imp 5931 89
imp 5912 5932
imp 5933 89
imp 5926 5934
imp 5921 5935
all 5936
= 169 3992
imp 5938 89
all 5939
imp 5940 89
+ 3997 17
= 1574 5942
imp 5943 89
all 5944
imp 5945 89
imp 5946 89
imp 5941 5947
imp 5948 89
* 3992 1
= 5950 5
imp 5951 89
all 5952
imp 5953 89
+ 1574 5
= 5955 5942
imp 5956 89
all 5957
imp 5958 89
imp 5959 89
imp 5941 5960
imp 5961 89
imp 5954 5962
imp 5949 5963
all 5964
all 5965
= 961 462
imp 5967 89
all 5968
imp 5969 89
imp 5970 89
imp 460 5971
imp 5972 89
+ 961 5
= 5974 462
imp 5975 89
all 5976
imp 5977 89
imp 5978 89
imp 460 5979
imp 5980 89
imp 474 5981
imp 5973 5982
all 5983
all 5984
all 5985
spec 488 512 1125
spec 5986 364 5987
spec 5966 5 5988
spec 5937 1 5989
spec 5904 5906 5990
mp 528 5991 1125
= 4930 5692
imp 5993 89
all 5994
imp 5995 89
* 884 519
s 5997
* 5998 127
s 5999
= 5891 6000
imp 6001 89
all 6002
imp 6003 89
* 6000 5
= 5891 6005
imp 6006 89
all 6007
imp 6008 89
imp 6004 6009
= 5922 17
imp 6011 89
all 6012
imp 6013 89
= 5922 69
imp 6015 89
all 6016
imp 6017 89
imp 6014 6018
all 6019
spec 249 5627 1125
spec 6020 5630 6021
spec 6010 5905 6022
* 6 519
s 6024
* 6025 1
= 6026 6000
imp 6027 89
all 6028
imp 6029 89
imp 750 6030
spec 6031 5 1125
mp 511 6032 1125
mp 5996 6023 6033
mp 5890 5992 6034
intro 6035
intro 6036
gen 6037
gen 6038
mp 5707 5886 6039
intro 6040
mp 5710 5716 6041
intro 6042
mp 5678 1125 6043
intro 6044
gen 6045
mp 5638 5661 6046
intro 6047
dne 6048
intro 6049
intro 6050
intro 6051
gen 6052
gen 6053
gen 6054
gen 6055
mp 552 5621 6056
intro 6057
mp 460 1125 1125
intro 6059
intro 6060
mp 468 1125 6061
intro 6062
dne 6063
mp 460 1125 6064
mp 466 1125 1125
intro 6066
intro 6067
mp 468 1125 6068
intro 6069
dne 6070
+ 512 17
= 6072 2608
imp 6073 89
all 6074
imp 6075 89
= 4864 17
imp 6077 89
all 6078
+ 519 112
+ 2414 127
= 6080 6081
imp 6082 89
all 6083
imp 6084 89
* 8 2213
+ 6086 112
= 6072 6087
spec 6083 8 1125
* 18 2409
+ 6090 127
= 3887 6091
* 5 2213
+ 6093 112
refl 512
law 6095
subst 2116 512 6094 1125 6096
* 17 2409
+ 6098 127
+ 6099 1
= 6100 6091
= 1 112
* 2409 5
= 1 6103
refl 4864
law 6105
subst 6104 4864 17 1125 6106
refl 17
law 6108
subst 6102 17 4864 6107 6109
+ 6099 6103
= 6111 1
* 127 364
* 1 6113
* 1 364
* 5 6113
* 5 364
+ 6117 112
+ 6116 6118
+ 5 6119
+ 6115 6120
+ 6114 6121
+ 1 6122
= 1 6091
= 6091 1
+ 6116 6117
+ 5 6126
+ 6115 6127
+ 6114 6128
+ 1 6129
+ 6130 112
* 364 512
* 5 6132
* 5 512
* 17 6132
* 17 512
+ 6135 6136
+ 17 6137
+ 6134 6138
+ 6133 6139
+ 5 6140
+ 6141 127
= 6142 1
+ 6129 112
+ 1 6144
+ 6140 127
+ 5 6146
= 6147 8
= 6146 1
+ 6128 112
+ 6114 6150
+ 6139 127
+ 6133 6152
+ 6133 1
= 6153 6154
= 6152 1
+ 6127 112
+ 6115 6157
+ 6138 127
+ 6134 6159
+ 6134 1
= 6160 6161
= 6159 1
+ 6126 112
+ 5 6164
+ 6137 127
+ 17 6166
= 6167 25
+ 6137 1
+ 6136 1
+ 6135 6170
= 6169 6171
* 512 519
* 112 6173
+ 6174 5
+ 6175 1
+ 6174 8
= 6176 6177
all 6178
spec 23 6116 1125
spec 6179 6117 6180
spec 6172 112 6181
refl 6165
law 6183
subst 6168 6164 6119 6182 6184
+ 6138 1
+ 17 6169
= 6186 6187
+ 112 8
= 159 6189
all 6190
spec 23 5 1125
spec 6191 6126 6192
spec 6188 112 6193
subst 6163 6165 6120 6185 6194
refl 6158
law 6196
subst 6162 6157 6120 6195 6197
+ 6139 1
+ 6134 6186
= 6199 6200
* 17 519
+ 6202 5
+ 6203 1
+ 6202 8
= 6204 6205
all 6206
spec 23 6115 1125
spec 6207 6127 6208
spec 6201 112 6209
subst 6156 6158 6121 6198 6210
refl 6151
law 6212
subst 6155 6150 6121 6211 6213
+ 6140 1
+ 6133 6199
= 6215 6216
* 17 6173
+ 6218 5
+ 6219 1
+ 6218 8
= 6220 6221
all 6222
spec 23 6114 1125
spec 6223 6128 6224
spec 6217 112 6225
subst 6149 6151 6122 6214 6226
refl 6145
law 6228
subst 6148 6144 6122 6227 6229
+ 6141 1
+ 5 6215
= 6231 6232
spec 23 1 1125
spec 22 6129 6234
spec 6233 112 6235
subst 6143 6145 6123 6230 6236
= 6091 5027
= 6090 1
+ 6113 364
+ 51 6240
* 13 6241
+ 5 17
+ 6132 512
+ 51 6244
* 6243 6245
= 6246 1
+ 6114 6115
+ 1 6248
+ 6249 6127
+ 6133 6134
+ 5 6251
+ 6252 6138
= 6253 1
+ 6248 6127
+ 1 6255
+ 6251 6138
+ 5 6257
= 6258 8
+ 6251 1
+ 6133 6161
= 6260 6261
spec 6223 6115 6224
spec 6262 6127 6263
refl 6256
law 6265
subst 6259 6255 6129 6264 6266
+ 6252 1
+ 5 6260
= 6268 6269
spec 22 6248 6234
spec 6270 6127 6271
subst 6254 6256 6130 6267 6272
* 1 6241
* 5 6241
+ 6274 6275
* 5 6245
* 17 6245
+ 6277 6278
= 6279 1
+ 6249 6275
+ 6252 6278
= 6282 6268
= 6278 1
* 5 51
* 5 6240
+ 6285 6286
* 17 51
* 17 6244
+ 6288 6289
= 6290 1
+ 5 6286
+ 17 6289
= 6293 25
+ 6132 1
* 17 6295
+ 6135 70
= 6296 6297
* 112 8
+ 148 238
= 6299 6300
all 6301
spec 74 5 1125
spec 6302 6113 6303
spec 6298 364 6304
refl 6292
law 6306
subst 6294 6286 6126 6305 6307
+ 1 6289
= 6290 6309
spec 53 5 1125
refl 6287
law 6312
subst 6310 6285 5 6311 6313
subst 6291 6292 6127 6308 6314
* 17 216
+ 6288 70
= 6316 6317
spec 6302 51 6303
spec 6318 6240 6319
subst 6284 6287 6127 6315 6320
refl 6281
law 6322
subst 6283 6275 6127 6321 6323
+ 1 6278
= 6279 6325
= 6277 1
* 1 6240
+ 52 6328
* 5 6244
+ 6285 6330
= 6331 1
+ 1 6328
+ 5 6330
= 6334 8
* 5 6295
+ 6133 59
= 6336 6337
spec 74 1 1125
spec 73 6113 6339
spec 6338 364 6340
refl 6333
law 6342
subst 6335 6328 6248 6341 6343
+ 1 6330
= 6331 6345
spec 53 1 1125
refl 6329
law 6348
subst 6346 52 1 6347 6349
subst 6332 6333 6249 6344 6350
* 5 216
+ 6285 59
= 6352 6353
spec 73 51 6339
spec 6354 6240 6355
subst 6327 6329 6249 6351 6356
refl 6276
law 6358
subst 6326 6274 6249 6357 6359
subst 6280 6281 6250 6324 6360
* 6243 1
+ 59 70
= 6362 6363
spec 80 1 1125
spec 79 5 6365
spec 6364 6241 6366
subst 6247 6276 6250 6361 6367
subst 6247 6250 6130 6273 6368
* 13 2213
* 6243 2409
= 6371 6362
= 2409 1
+ 6240 51
+ 6244 51
= 6375 1
+ 51 364
+ 6113 6377
+ 6132 216
+ 51 6295
= 6379 6380
+ 6173 8
+ 6173 1
+ 5 6383
= 6382 6384
all 6385
spec 34 6113 1125
spec 6386 51 6387
spec 6381 364 6388
+ 364 51
+ 6113 6390
+ 512 51
+ 6132 6392
= 6393 6295
+ 1 512
= 759 6395
spec 15 364 1125
spec 6396 51 6397
refl 6391
law 6399
subst 6394 6390 6377 6398 6400
+ 6244 1
+ 6132 759
= 6402 6403
+ 6173 5
+ 6405 1
= 6406 6382
all 6407
spec 23 6113 1125
spec 6408 364 6409
spec 6404 51 6410
subst 6376 6391 6378 6401 6411
subst 6376 6378 6241 6389 6412
s 6240
= 1 6375
+ 6240 0
s 6416
+ 6244 0
s 6418
= 6419 193
add0 6240
law 6421
refl 6417
law 6423
subst 6420 6416 6240 6422 6424
addS 6240 0
law 6426
subst 6376 6417 6414 6425 6427
refl 6374
law 6429
subst 6415 6374 6414 6428 6430
= 2409 193
= 2408 1
+ 51 127
* 6434 364
* 6377 512
= 6436 1
+ 364 6113
spec 6396 6113 6397
+ 5758 6113
* 51 512
+ 6441 6132
+ 1 6132
= 6442 6443
spec 56 364 1125
refl 6440
law 6446
subst 6444 5758 364 6445 6447
* 6377 1
* 364 1
+ 55 6450
= 6449 6451
+ 51 5
* 6453 1
+ 55 59
= 6454 6455
all 6456
spec 80 51 1125
spec 6457 127 6458
spec 6452 364 6459
subst 6437 6440 6438 6448 6460
subst 6437 6438 6240 6439 6461
* 1 512
= 2408 6463
= 563 1
+ 127 51
= 3587 5031
spec 15 127 1125
spec 6467 51 6468
= 1 6390
= 6390 1
+ 127 0
s 6472
+ 364 0
s 6474
= 6475 193
add0 127
law 6477
refl 6473
law 6479
subst 6476 6472 127 6478 6480
addS 127 0
law 6482
subst 6471 6473 561 6481 6483
refl 6466
law 6485
subst 6470 6466 561 6484 6486
subst 6465 6466 6434 6469 6487
refl 2212
law 6489
subst 6464 561 6434 6488 6490
subst 6433 6435 6240 6462 6491
refl 2213
law 6493
subst 6432 2212 6240 6492 6494
subst 6373 6414 6374 6431 6495
subst 6373 6374 6241 6413 6496
refl 6370
law 6498
subst 6372 2213 6241 6497 6499
= 6090 2414
spec 5603 1 5604
refl 6086
law 6503
subst 6501 8 13 6502 6504
subst 6239 6370 6242 6500 6505
subst 6239 6242 6130 6369 6506
refl 6087
law 6508
subst 6238 6086 6130 6507 6509
subst 6125 6131 6123 6237 6510
subst 6124 6087 6123 6511 6509
+ 6120 6249
+ 6136 127
+ 6135 6514
+ 17 6515
+ 6516 6252
= 6517 1
+ 6115 6119
+ 6114 6519
+ 1 6520
+ 5 6521
+ 6134 6515
+ 6133 6523
+ 5 6524
+ 17 6525
= 6526 1
+ 5 6520
+ 1 6528
+ 17 6524
+ 5 6530
= 6531 8
= 6530 1
+ 5 6519
+ 6114 6534
+ 17 6523
+ 6133 6536
= 6537 6154
+ 17 6161
+ 6134 25
= 6539 6540
+ 5 113
= 6189 6542
all 6543
spec 34 5 1125
spec 6544 6115 6545
spec 6541 6119 6546
refl 6535
law 6548
subst 6538 6534 6121 6547 6549
+ 17 6154
+ 6133 25
= 6551 6552
spec 6544 6114 6545
spec 6553 6519 6554
subst 6533 6535 6122 6550 6555
refl 6529
law 6557
subst 6532 6528 6122 6556 6558
spec 6544 1 6545
spec 32 6520 6560
subst 6527 6529 6123 6559 6561
+ 6119 6249
+ 5 6563
+ 6515 6252
+ 17 6565
= 6566 25
= 6565 1
+ 6115 6118
+ 6114 6569
+ 1 6570
+ 6116 6571
+ 6134 6514
+ 6133 6573
+ 5 6574
+ 6135 6575
= 6576 1
+ 6116 6570
+ 1 6578
+ 6135 6574
+ 5 6580
= 6581 8
= 6580 1
+ 6116 6569
+ 6114 6584
+ 6135 6573
+ 6133 6586
= 6587 6154
+ 6135 6161
+ 6135 1
+ 6134 6590
= 6589 6591
+ 6174 1
+ 5 6593
= 6177 6594
all 6595
spec 34 6116 1125
spec 6596 6115 6597
spec 6592 6118 6598
refl 6585
law 6600
subst 6588 6584 6519 6599 6601
+ 6135 6154
+ 6133 6590
= 6603 6604
spec 6596 6114 6597
spec 6605 6569 6606
subst 6583 6585 6520 6602 6607
refl 6579
law 6609
subst 6582 6578 6520 6608 6610
+ 6135 8
+ 5 6590
= 6612 6613
spec 6596 1 6597
spec 6614 6570 6615
subst 6577 6579 6521 6611 6616
+ 6118 6249
+ 6116 6618
+ 6514 6252
+ 6135 6620
= 6621 6590
= 6620 1
+ 6115 112
+ 6114 6624
+ 1 6625
+ 6117 6626
+ 6134 127
+ 6133 6628
+ 5 6629
+ 6136 6630
= 6631 1
+ 6117 6625
+ 1 6633
+ 6136 6629
+ 5 6635
= 6636 8
= 6635 1
+ 6117 6624
+ 6114 6639
+ 6136 6628
+ 6133 6641
= 6642 6154
+ 6136 6161
+ 6134 6170
= 6644 6645
* 112 519
+ 6647 8
+ 6647 1
+ 5 6649
= 6648 6650
all 6651
spec 34 6117 1125
spec 6652 6115 6653
spec 6646 112 6654
refl 6640
law 6656
subst 6643 6639 6569 6655 6657
+ 6136 6154
+ 6133 6170
= 6659 6660
spec 6652 6114 6653
spec 6661 6624 6662
subst 6638 6640 6570 6658 6663
refl 6634
law 6665
subst 6637 6633 6570 6664 6666
+ 6136 8
+ 5 6170
= 6668 6669
spec 6652 1 6653
spec 6670 6625 6671
subst 6632 6634 6571 6667 6672
+ 112 6249
+ 6117 6674
+ 127 6252
+ 6136 6676
= 6677 6170
= 6676 1
+ 112 6248
+ 1 6680
+ 127 6251
+ 5 6682
= 6683 8
= 6682 1
+ 112 6115
+ 6114 6686
+ 127 6134
+ 6133 6688
= 6689 6154
= 128 5027
spec 15 112 1125
spec 6691 6115 6692
refl 6687
law 6694
subst 6690 6686 6624 6693 6695
+ 127 6154
+ 6133 128
= 6697 6698
+ 364 8
+ 5 3587
= 6700 6701
all 6702
spec 34 112 1125
spec 6703 6114 6704
spec 6699 6115 6705
subst 6685 6687 6625 6696 6706
refl 6681
law 6708
subst 6684 6680 6625 6707 6709
+ 127 8
+ 5 128
= 6711 6712
spec 6703 1 6704
spec 6713 6248 6714
subst 6679 6681 6626 6710 6715
refl 6675
law 6717
subst 6678 6674 6626 6716 6718
+ 6514 1
+ 6136 128
= 6720 6721
+ 6647 5
+ 6723 1
= 6724 6648
all 6725
spec 23 6117 1125
spec 6726 112 6727
spec 6722 6249 6728
subst 6623 6675 6627 6719 6729
subst 6623 6627 6571 6673 6730
refl 6619
law 6732
subst 6622 6618 6571 6731 6733
+ 6515 1
+ 6135 6720
= 6735 6736
spec 6179 6118 6180
spec 6737 6249 6738
subst 6568 6619 6572 6734 6739
subst 6568 6572 6521 6617 6740
refl 6564
law 6742
subst 6567 6563 6521 6741 6743
+ 6516 1
+ 17 6735
= 6745 6746
spec 6191 6119 6192
spec 6747 6249 6748
subst 6518 6564 6522 6744 6749
subst 6518 6522 6123 6562 6750
+ 6120 4864
+ 6516 6103
= 6753 6745
= 6103 1
* 6241 1
* 6245 5
= 6757 1
* 6240 1
+ 55 6759
* 6244 5
+ 717 6761
= 6762 1
+ 1 6759
+ 5 6761
= 6765 8
= 6761 1
* 6113 1
+ 6768 6450
* 6132 5
* 512 5
+ 6770 6771
= 6772 1
+ 6114 6450
+ 6133 6771
= 6775 6154
* 512 1
= 6777 6463
spec 66 364 1125
spec 6778 1 6779
refl 6774
law 6781
subst 6776 6450 6115 6780 6782
+ 1 6771
= 6772 6784
= 6770 1
* 127 6115
* 364 6134
= 6788 1
* 1 127
* 6790 364
* 6117 1
* 5 6450
= 6792 6793
spec 86 1 1125
spec 85 127 6795
spec 6794 364 6796
* 127 1
* 6798 364
* 364 5
* 6800 512
= 6801 6463
= 6450 6115
spec 66 127 1125
spec 6803 1 6804
refl 6799
law 6806
subst 6802 6798 6790 6805 6807
= 1 6801
* 6800 1
* 364 59
= 6810 6811
* 6771 1
* 512 59
= 6813 6814
all 6815
spec 86 127 1125
spec 6816 1 6817
spec 6812 364 6818
subst 6809 6799 6787 6819 6807
subst 6789 6799 6791 6808 6820
subst 6789 6791 6114 6797 6821
* 127 6450
* 364 6771
= 6824 6450
refl 6823
law 6826
subst 6825 6450 6115 6780 6827
* 6132 1
* 364 6777
= 6829 6830
spec 6816 364 6817
spec 6831 1 6832
subst 6786 6823 6787 6828 6833
subst 6786 6787 6114 6822 6834
refl 6769
law 6836
subst 6785 6768 6114 6835 6837
subst 6773 6774 6248 6783 6838
* 6244 1
+ 6829 6777
= 6840 6841
* 6405 1
* 6173 1
+ 6844 59
= 6843 6845
all 6846
spec 80 6113 1125
spec 6847 364 6848
spec 6842 1 6849
subst 6767 6769 6248 6839 6850
refl 6764
law 6852
subst 6766 6759 6248 6851 6853
+ 1 6761
= 6762 6855
spec 56 1 1125
refl 6760
law 6858
subst 6856 55 1 6857 6859
subst 6763 6764 6249 6854 6860
* 6245 1
+ 55 6840
= 6862 6863
spec 6457 6240 6458
spec 6864 1 6865
subst 6758 6760 6249 6861 6866
= 6103 64
subst 6868 2213 6241 6497 6106
subst 6755 6756 6249 6867 6869
refl 6752
law 6871
subst 6754 4864 6249 6870 6872
+ 1 6103
= 6111 6874
= 6099 1
= 6099 5027
= 6098 1
= 6098 70
refl 6093
law 6880
subst 6879 2213 6241 6497 6881
subst 6878 6275 6127 6321 6882
refl 6094
law 6884
subst 6877 6093 6127 6883 6885
subst 6876 6157 6120 6195 6886
+ 6094 4864
refl 6888
law 6889
subst 6875 6094 6120 6887 6890
subst 6112 6752 6513 6873 6891
subst 6112 6513 6123 6751 6892
subst 6112 6123 6087 6512 6893
subst 6101 4864 17 6110 6894
subst 6092 6094 512 6097 6895
mp 6088 6089 6896
intro 6897
mp 6085 1125 6898
intro 6899
gen 6900
mp 6079 1125 6901
intro 6902
dne 6903
mp 6076 1125 6904
intro 6905
gen 6906
mp 465 6071 6907
intro 6908
dne 6909
mp 479 6065 6910
intro 6911
intro 6912
intro 6913
gen 6914
gen 6915
gen 6916
gen 6917
gen 6918
mp 489 6058 6919
intro 6920
* 127 112
+ 6922 17
* 666 6923
+ 112 6924
= 6925 1
* 5 112
* 1 6927
* 17 112
* 1 6929
* 112 112
* 17 6931
* 1 6932
+ 17 6929
+ 5 6934
+ 6933 6935
+ 6930 6936
+ 6928 6937
+ 64 6938
* 5 6923
+ 6940 112
* 6941 561
+ 6942 17
= 1 6943
= 6943 1
+ 6933 6934
+ 6930 6946
+ 6928 6947
+ 64 6948
+ 6949 5
* 5 17
* 17 127
* 5 6952
* 112 127
* 5 6954
* 127 127
* 112 6956
* 5 6957
+ 112 6954
+ 6958 6959
+ 6955 6960
+ 6953 6961
+ 6951 6962
+ 6963 17
= 6964 1
+ 6948 5
+ 64 6966
+ 6962 17
+ 6951 6968
+ 6951 1
= 6969 6970
= 6968 1
+ 6947 5
+ 6928 6973
+ 6961 17
+ 6953 6975
+ 6953 1
= 6976 6977
= 6975 1
+ 6946 5
+ 6930 6980
+ 6960 17
+ 6955 6982
+ 6955 1
= 6983 6984
= 6982 1
+ 6934 5
+ 6933 6987
+ 6959 17
+ 6958 6989
+ 6958 1
= 6990 6991
= 6989 1
+ 5 6929
+ 17 6994
+ 112 25
+ 17 113
= 6996 6997
all 6713
spec 34 17 1125
spec 6999 5 7000
spec 6998 6929 7001
+ 6929 5
+ 17 7003
+ 6954 17
+ 112 7005
= 7006 113
+ 6954 1
+ 1 6954
= 7008 7009
spec 15 6929 1125
spec 7010 5 7011
refl 7004
law 7013
subst 7007 7003 6994 7012 7014
+ 6959 1
+ 112 7008
= 7016 7017
+ 3689 1
= 7019 6711
all 7020
spec 23 17 1125
spec 7021 6929 7022
spec 7018 5 7023
subst 6993 7004 6995 7015 7024
subst 6993 6995 6935 7002 7025
refl 6988
law 7027
subst 6992 6987 6935 7026 7028
+ 6960 1
+ 6958 7016
= 7030 7031
* 364 364
* 127 7033
* 17 7034
+ 7035 5
+ 7036 1
+ 7035 8
= 7037 7038
all 7039
spec 23 6933 1125
spec 7040 6934 7041
spec 7032 5 7042
subst 6986 6988 6936 7029 7043
refl 6981
law 7045
subst 6985 6980 6936 7044 7046
+ 6961 1
+ 6955 7030
= 7048 7049
* 17 6113
+ 7051 5
+ 7052 1
+ 7051 8
= 7053 7054
all 7055
spec 23 6930 1125
spec 7056 6946 7057
spec 7050 5 7058
subst 6979 6981 6937 7047 7059
refl 6974
law 7061
subst 6978 6973 6937 7060 7062
+ 6962 1
+ 6953 7048
= 7064 7065
* 112 364
* 17 7067
+ 7068 5
+ 7069 1
+ 7068 8
= 7070 7071
all 7072
spec 23 6928 1125
spec 7073 6947 7074
spec 7066 5 7075
subst 6972 6974 6938 7063 7076
refl 6967
law 7078
subst 6971 6966 6938 7077 7079
+ 6963 1
+ 6951 7064
= 7081 7082
+ 7003 1
+ 6929 8
= 7084 7085
all 7086
spec 23 64 1125
spec 7087 6948 7088
spec 7083 5 7089
subst 6965 6967 6939 7080 7090
= 6943 42
= 6942 1
+ 6930 17
+ 64 7094
+ 51 112
* 7095 7096
+ 6955 112
+ 6951 7098
* 7099 6434
= 7100 1
+ 64 6928
+ 7102 6947
+ 6951 6953
+ 7104 1
+ 6951 6977
= 7105 7106
spec 7087 6928 7088
spec 7107 6947 7108
* 64 7096
* 7094 7096
+ 7110 7111
* 6951 6434
* 7098 6434
+ 7113 7114
= 7115 1
+ 7102 7111
+ 7104 7114
= 7118 7105
= 7114 1
+ 6930 6933
+ 7121 6934
+ 6955 6958
+ 7123 1
+ 6955 6991
= 7124 7125
spec 7056 6933 7057
spec 7126 6934 7127
* 6930 7096
* 17 7096
+ 7129 7130
* 6955 6434
* 112 6434
+ 7132 7133
= 7134 1
+ 7121 7130
+ 7123 7133
= 7137 7124
= 7133 1
+ 6288 6929
* 112 51
+ 7141 6954
= 7142 7009
spec 53 17 1125
refl 7140
law 7145
subst 7143 6288 17 7144 7146
* 112 216
+ 7141 238
= 7148 7149
* 127 8
* 127 5
+ 7152 6798
= 7151 7153
all 7154
spec 74 17 1125
spec 7155 51 7156
spec 7150 112 7157
subst 7139 7140 6934 7147 7158
refl 7136
law 7160
subst 7138 7130 6934 7159 7161
+ 1 7133
= 7134 7163
= 7132 1
* 6930 51
* 6930 112
+ 7166 7167
* 6955 51
* 6955 127
+ 7169 7170
= 7171 1
+ 6930 7167
+ 6955 7170
= 7174 6984
= 7170 1
* 6929 112
* 1 7177
* 6954 127
* 5 7179
= 7180 59
* 6954 1
* 112 6798
= 7182 7183
* 7152 1
* 127 59
= 7185 7186
all 7187
spec 86 17 1125
spec 7188 112 7189
spec 7184 112 7190
refl 7178
law 7192
subst 7181 7177 6932 7191 7193
* 6955 1
* 5 7182
= 7195 7196
spec 85 6929 6795
spec 7197 112 7198
subst 7176 7178 6933 7194 7199
refl 7173
law 7201
subst 7175 7167 6933 7200 7202
+ 1 7170
= 7171 7204
spec 53 6930 1125
refl 7168
law 7207
subst 7205 7166 6930 7206 7208
subst 7172 7173 7121 7203 7209
* 6955 216
+ 7169 7195
= 7211 7212
* 7051 8
* 7051 5
* 7051 1
+ 7215 7216
= 7214 7217
all 7218
spec 74 6930 1125
spec 7219 51 7220
spec 7213 112 7221
subst 7165 7168 7121 7210 7222
refl 7131
law 7224
subst 7164 7129 7121 7223 7225
subst 7135 7136 7122 7162 7226
* 7098 1
+ 7195 238
= 7228 7229
* 7052 1
+ 7216 59
= 7231 7232
all 7233
spec 80 6930 1125
spec 7234 17 7235
spec 7230 7096 7236
subst 7120 7131 7122 7227 7237
subst 7120 7122 6947 7128 7238
refl 7117
law 7240
subst 7119 7111 6947 7239 7241
+ 1 7114
= 7115 7243
= 7113 1
* 64 51
* 64 112
+ 7246 7247
* 6951 51
* 6951 127
+ 7249 7250
= 7251 1
+ 64 7247
+ 6951 7250
= 7254 6970
* 6951 1
* 5 70
= 7256 7257
spec 85 5 6795
spec 7258 112 7259
refl 7253
law 7261
subst 7255 7247 6928 7260 7262
+ 1 7250
= 7251 7264
spec 53 64 1125
refl 7248
law 7267
subst 7265 7246 64 7266 7268
subst 7252 7253 7102 7263 7269
* 6951 216
+ 7249 7256
= 7271 7272
* 6929 8
* 6929 5
* 6929 1
+ 7275 7276
= 7274 7277
all 7278
spec 74 64 1125
spec 7279 51 7280
spec 7273 112 7281
subst 7245 7248 7102 7270 7282
refl 7112
law 7284
subst 7244 7110 7102 7283 7285
subst 7116 7117 7103 7242 7286
* 7099 1
+ 7256 7228
= 7288 7289
* 7003 1
+ 7276 59
= 7291 7292
all 7293
spec 80 64 1125
spec 7294 7094 7295
spec 7290 7096 7296
subst 7101 7112 7103 7287 7297
subst 7101 7103 6949 7109 7298
* 7095 283
* 7099 561
= 7301 7288
= 561 1
+ 112 51
spec 6691 51 6692
= 1 6466
= 6466 1
+ 112 0
s 7308
= 6473 193
add0 112
law 7311
refl 7309
law 7313
subst 7310 7308 112 7312 7314
addS 112 0
law 7316
subst 7307 7309 283 7315 7317
refl 7304
law 7319
subst 7306 7304 283 7318 7320
subst 7303 7304 7096 7305 7321
refl 7300
law 7323
subst 7302 283 7096 7322 7324
* 1 561
= 6942 7326
= 6941 1
+ 64 6930
+ 7329 17
+ 6951 6955
+ 7331 1
+ 6951 6984
= 7332 7333
spec 7087 6930 7088
spec 7334 17 7335
= 6941 3887
= 6940 1
* 1 6994
* 5 25
+ 6951 59
= 7340 7341
spec 73 5 6339
spec 7342 6929 7343
= 6940 59
= 6923 1
= 6923 42
= 6798 6790
spec 66 112 1125
spec 7348 17 7349
refl 445
law 7351
subst 7347 348 6929 7350 7352
subst 7346 7003 6994 7012 7353
refl 448
law 7355
subst 7345 445 6994 7354 7356
subst 7338 7339 7329 7344 7357
refl 449
law 7359
subst 7337 448 7329 7358 7360
subst 7328 7330 7095 7336 7361
refl 450
law 7363
subst 7327 449 7095 7362 7364
subst 7093 7300 7097 7325 7365
subst 7093 7097 6949 7299 7366
refl 451
law 7368
subst 7092 450 6949 7367 7369
subst 6945 6950 6939 7091 7370
subst 6944 451 6939 7371 7369
+ 6933 6994
+ 6930 7373
+ 6928 7374
+ 64 7375
+ 17 7376
+ 17 6954
+ 6958 7378
+ 6955 7379
+ 6953 7380
+ 6951 7381
+ 112 7382
= 7383 1
+ 17 7375
+ 64 7385
+ 112 7381
+ 6951 7387
= 7388 6970
= 7387 1
+ 17 7374
+ 6928 7391
+ 112 7380
+ 6953 7393
= 7394 6977
= 7393 1
+ 17 7373
+ 6930 7397
+ 112 7379
+ 6955 7399
= 7400 6984
= 7399 1
+ 6933 6995
+ 112 7378
+ 6958 7404
= 7405 6991
refl 7403
law 7407
subst 7406 6995 6935 7002 7408
+ 112 6991
+ 6958 113
= 7410 7411
spec 6999 6933 7000
spec 7412 6994 7413
subst 7402 7403 6936 7409 7414
refl 7398
law 7416
subst 7401 7397 6936 7415 7417
+ 112 6984
+ 6955 113
= 7419 7420
spec 6999 6930 7000
spec 7421 7373 7422
subst 7396 7398 6937 7418 7423
refl 7392
law 7425
subst 7395 7391 6937 7424 7426
+ 112 6977
+ 6953 113
= 7428 7429
spec 6999 6928 7000
spec 7430 7374 7431
subst 7390 7392 6938 7427 7432
refl 7386
law 7434
subst 7389 7385 6938 7433 7435
+ 112 6970
+ 6951 113
= 7437 7438
spec 6999 64 7000
spec 7439 7375 7440
subst 7384 7386 6939 7436 7441
= 6925 113
= 6924 1
* 1 112
+ 1 7445
+ 51 7446
* 7447 6994
* 5 127
+ 5 7449
+ 51 7450
* 7451 7378
= 7452 1
+ 6928 7121
+ 64 7454
+ 6994 7455
+ 6953 7123
+ 6951 7457
+ 7378 7458
= 7459 1
+ 6933 6929
+ 6930 7461
+ 6928 7462
+ 64 7463
+ 5 7464
+ 6958 6954
+ 6955 7466
+ 6953 7467
+ 6951 7468
+ 17 7469
= 7470 1
+ 5 7463
+ 64 7472
+ 17 7468
+ 6951 7474
= 7475 6970
= 7474 1
+ 5 7462
+ 6928 7478
+ 17 7467
+ 6953 7480
= 7481 6977
= 7480 1
+ 5 7461
+ 6930 7484
+ 17 7466
+ 6955 7486
= 7487 6984
+ 17 6991
+ 6958 25
= 7489 7490
spec 6544 6933 6545
spec 7491 6929 7492
refl 7485
law 7494
subst 7488 7484 7373 7493 7495
+ 17 6984
+ 6955 25
= 7497 7498
spec 6544 6930 6545
spec 7499 7461 7500
subst 7483 7485 7374 7496 7501
refl 7479
law 7503
subst 7482 7478 7374 7502 7504
+ 17 6977
+ 6953 25
= 7506 7507
spec 6544 6928 6545
spec 7508 7462 7509
subst 7477 7479 7375 7505 7510
refl 7473
law 7512
subst 7476 7472 7375 7511 7513
+ 17 6970
+ 6951 25
= 7515 7516
spec 6544 64 6545
spec 7517 7463 7518
subst 7471 7473 7376 7514 7519
+ 6929 7455
+ 5 7521
+ 6954 7458
+ 17 7523
= 7524 25
= 7523 1
+ 6929 7454
+ 64 7527
+ 6954 7457
+ 6951 7529
= 7530 6970
= 7529 1
+ 6929 7121
+ 6928 7533
+ 6954 7123
+ 6953 7535
= 7536 6977
= 7535 1
+ 6929 6933
+ 6930 7539
+ 6954 6958
+ 6955 7541
= 7542 6984
spec 7010 6933 7011
refl 7540
law 7545
subst 7543 7539 7461 7544 7546
+ 6954 6984
+ 6955 7008
= 7548 7549
+ 6113 8
+ 6113 1
+ 5 7552
= 7551 7553
all 7554
spec 34 6929 1125
spec 7555 6930 7556
spec 7550 6933 7557
subst 7538 7540 7462 7547 7558
refl 7534
law 7560
subst 7537 7533 7462 7559 7561
+ 6954 6977
+ 6953 7008
= 7563 7564
spec 7555 6928 7556
spec 7565 7121 7566
subst 7532 7534 7463 7562 7567
refl 7528
law 7569
subst 7531 7527 7463 7568 7570
+ 6954 6970
+ 6951 7008
= 7572 7573
spec 7555 64 7556
spec 7574 7454 7575
subst 7526 7528 7464 7571 7576
refl 7522
law 7578
subst 7525 7521 7464 7577 7579
+ 7378 1
+ 17 7008
= 7581 7582
spec 6191 6929 6192
spec 7583 7455 7584
subst 7460 7522 7465 7580 7585
subst 7460 7465 7376 7520 7586
* 51 6994
* 7446 6994
+ 7588 7589
* 51 7378
* 7450 7378
+ 7591 7592
= 7593 1
+ 6994 7589
+ 7378 7592
= 7596 7581
= 7592 1
+ 6928 6933
+ 7329 7599
+ 6953 6958
+ 7331 7601
= 7602 1
+ 6930 7599
+ 64 7604
+ 6955 7601
+ 6951 7606
= 7607 6970
+ 6955 6977
+ 6953 6984
= 7609 7610
+ 7051 1
+ 5 7612
= 7054 7613
all 7614
spec 34 6930 1125
spec 7615 6928 7616
spec 7611 6933 7617
refl 7605
law 7619
subst 7608 7604 7454 7618 7620
spec 7334 7599 7335
subst 7603 7605 7455 7621 7622
* 7445 6994
+ 7339 7624
* 5 7378
* 7449 7378
+ 7626 7627
= 7628 1
+ 7329 7624
+ 7331 7627
= 7631 7332
= 7627 1
* 7445 5
* 7445 6929
+ 7634 7635
* 7449 17
* 7449 6954
+ 7637 7638
= 7639 1
+ 6928 7635
+ 6953 7638
= 7642 6977
= 7638 1
* 112 6929
* 1 7645
* 127 6954
* 5 7647
= 7648 59
= 7647 1
* 348 112
* 6922 127
= 7652 6790
refl 7651
law 7654
subst 7653 348 6929 7350 7655
= 1 7652
* 6922 1
* 127 238
= 7658 7659
all 6812
spec 86 112 1125
spec 7661 17 7662
spec 7660 112 7663
subst 7657 7651 7645 7664 7655
subst 7650 7651 7177 7656 7665
subst 7650 7177 6932 7191 7666
refl 7646
law 7668
subst 7649 7645 6932 7667 7669
* 7449 1
* 5 6798
= 7671 7672
spec 85 112 6795
spec 7673 6929 7674
subst 7644 7646 6933 7670 7675
refl 7641
law 7677
subst 7643 7635 6933 7676 7678
+ 1 7638
= 7639 7680
= 7637 1
* 1 148
* 5 146
= 7684 59
spec 7348 5 7349
refl 7683
law 7687
subst 7685 148 6927 7686 7688
spec 7673 5 7674
subst 7682 7683 6928 7689 7690
refl 7636
law 7692
subst 7681 7634 6928 7691 7693
subst 7640 7641 7599 7679 7694
* 7449 25
+ 7637 7671
= 7696 7697
* 17 364
* 7699 8
* 7699 5
* 7699 1
+ 7701 7702
= 7700 7703
all 7704
spec 74 7445 1125
spec 7705 5 7706
spec 7698 6929 7707
subst 7633 7636 7599 7695 7708
refl 7630
law 7710
subst 7632 7624 7599 7709 7711
+ 1 7627
= 7628 7713
refl 7625
law 7715
subst 7714 7339 7329 7344 7716
subst 7629 7630 7600 7712 7717
* 7450 1
+ 59 7671
= 7719 7720
spec 79 7445 6365
spec 7721 6994 7722
subst 7598 7625 7600 7718 7723
subst 7598 7600 7455 7623 7724
refl 7595
law 7726
subst 7597 7589 7455 7725 7727
+ 1 7592
= 7593 7729
= 7591 1
* 51 6929
+ 717 7732
* 51 6954
+ 2092 7734
= 7735 1
+ 5 7732
+ 17 7734
= 7738 25
spec 56 6929 1125
refl 7737
law 7741
subst 7739 7732 6929 7740 7742
+ 1 7734
= 7735 7744
spec 56 5 1125
refl 7733
law 7747
subst 7745 717 5 7746 7748
subst 7736 7737 6994 7743 7749
* 51 25
+ 2092 55
= 7751 7752
* 51 8
+ 717 55
= 7754 7755
all 7756
spec 74 51 1125
spec 7757 5 7758
spec 7753 6929 7759
subst 7731 7733 6994 7750 7760
refl 7590
law 7762
subst 7730 7588 6994 7761 7763
subst 7594 7595 7456 7728 7764
* 7451 1
+ 55 7719
= 7766 7767
spec 6457 7446 6458
spec 7768 6994 7769
subst 7453 7590 7456 7765 7770
subst 7453 7456 7376 7587 7771
* 7447 445
* 7451 6923
= 7774 7766
refl 7773
law 7776
subst 7775 445 6994 7354 7777
* 1 6923
= 6924 7779
= 666 1
+ 7446 51
+ 7450 51
= 7783 1
+ 51 7445
+ 1 7785
+ 5 216
+ 51 8
= 7787 7788
spec 34 1 1125
spec 33 51 7790
spec 7789 7445 7791
+ 7445 51
+ 1 7793
+ 7449 51
+ 5 7795
= 7796 8
+ 7449 1
+ 1 7449
= 7798 7799
spec 15 7445 1125
spec 7800 51 7801
refl 7794
law 7803
subst 7797 7793 7785 7802 7804
+ 7450 1
+ 5 7798
= 7806 7807
spec 22 7445 6234
spec 7808 51 7809
subst 7784 7794 7786 7805 7810
subst 7784 7786 7447 7792 7811
s 7446
= 1 7783
+ 7446 0
s 7815
+ 7450 0
s 7817
= 7818 193
add0 7446
law 7820
refl 7816
law 7822
subst 7819 7815 7446 7821 7823
addS 7446 0
law 7825
subst 7784 7816 7813 7824 7826
refl 7782
law 7828
subst 7814 7782 7813 7827 7829
= 666 193
= 568 1
* 7096 1
* 6434 5
= 7834 1
+ 55 238
+ 717 7152
= 7837 1
+ 1 238
+ 5 7152
= 7840 8
spec 7348 1 7349
refl 7839
law 7843
subst 7841 238 7445 7842 7844
+ 1 7152
= 7837 7846
refl 7836
law 7848
subst 7847 55 1 6857 7849
subst 7838 7839 7446 7845 7850
* 6434 1
+ 55 6798
= 7852 7853
spec 6457 112 6458
spec 7854 1 7855
subst 7835 7836 7446 7851 7856
= 568 64
refl 288
law 7859
subst 7858 283 7096 7322 7860
subst 7832 7833 7446 7857 7861
refl 444
law 7863
subst 7831 288 7446 7862 7864
subst 7781 7813 7782 7830 7865
subst 7781 7782 7447 7812 7866
refl 446
law 7868
subst 7780 444 7447 7867 7869
subst 7444 7773 7448 7778 7870
subst 7444 7448 7376 7772 7871
refl 447
law 7873
subst 7443 446 7376 7872 7874
subst 6926 7377 6939 7442 7875
subst 6926 6939 451 7372 7876
gen 7877
gen 7878
gen 7879
gen 7880
mp 456 6921 7881
intro 7882
imp 423 5634
all 7884
imp 7885 89
all 7886
imp 7887 89
imp 204 7888
all 7889
spec 7889 1 1125
spec 92 1 1125
mp 92 7891 7892
intro 7893
imp 287 5634
all 7895
imp 7896 89
all 7897
imp 7898 89
imp 379 7899
imp 7889 7900
all 7901
= 7 0
imp 7903 89
all 7904
imp 7905 89
imp 7906 434
all 7907
imp 7908 89
all 7909
imp 7910 89
imp 97 7911
ind 7889
* 6 112
s 7914
* 7915 1
* 303 0
s 7917
= 7916 7918
imp 7919 89
all 7920
imp 7921 89
imp 7906 7922
all 7923
spec 7909 0 1125
spec 181 1 1125
imp 97 186
imp 4142 7927
= 665 17
imp 7929 89
all 7930
imp 7931 89
imp 108 4175
imp 7932 7933
all 7934
spec 125 193 1125
spec 7935 0 7936
spec 7928 1 7937
mp 7906 7938 1125
spec 97 1 1125
mp 97 7939 7940
mp 180 7926 7941
intro 7942
dne 7943
intro 7944
gen 7945
mp 7924 7925 7946
intro 7947
intro 7948
mp 7912 7913 7949
spec 4827 5 4828
mp 102 7951 4830
mp 379 7952 1125
mp 204 1125 7953
= 7 561
imp 7955 89
all 7956
imp 7957 89
* 2409 17
s 7959
= 5644 7960
imp 7961 89
all 7962
imp 7963 89
imp 7958 7964
all 7965
imp 7966 89
all 7967
imp 7968 89
* 384 5
= 7970 5855
imp 7971 89
all 7972
imp 7973 89
imp 7974 89
all 7975
= 169 112
imp 7977 89
all 7978
imp 7979 89
= 113 112
imp 7981 89
all 7982
imp 7983 89
* 514 5
= 7985 5866
imp 7986 89
all 7987
imp 7988 89
imp 7989 89
all 7990
imp 7991 89
imp 5625 7992
imp 5794 7993
imp 4277 7994
imp 4270 7995
imp 3771 4319
imp 229 7997
all 7998
* 685 5
s 5891
= 8000 8001
imp 8002 89
all 8003
imp 8004 89
imp 8005 89
all 8006
imp 8007 89
imp 379 8008
imp 4400 8009
imp 7999 8010
imp 4315 8011
all 8012
= 216 519
imp 8014 89
all 8015
imp 8016 89
= 59 690
imp 8018 89
all 8019
imp 8020 89
imp 363 8021
imp 229 8022
all 8023
* 2683 5
* 4473 1
s 8026
= 8025 8027
imp 8028 89
all 8029
imp 8030 89
imp 8031 89
all 8032
imp 8033 89
imp 379 8034
imp 375 8035
imp 8024 8036
imp 8017 8037
all 8038
all 8039
spec 400 112 1125
spec 8040 17 8041
spec 8013 17 8042
spec 7996 5 8043
mp 359 8044 1125
mp 371 8045 1125
spec 92 17 1125
mp 7984 8046 8047
mp 7980 8048 1125
= 7 563
imp 8050 89
all 8051
imp 8052 89
* 5998 17
s 8054
= 6026 8055
imp 8056 89
all 8057
imp 8058 89
imp 8053 8059
all 8060
imp 8061 89
all 8062
imp 8063 89
= 7 884
imp 8065 89
all 8066
imp 8067 89
* 4573 1
* 4607 17
s 8070
= 8069 8071
imp 8072 89
all 8073
imp 8074 89
imp 8068 8075
all 8076
imp 8077 89
all 8078
imp 8079 89
* 127 8055
+ 8081 17
* 5998 8082
s 8083
= 6026 8084
imp 8085 89
all 8086
imp 8087 89
imp 8053 8088
all 8089
* 17 5855
+ 8091 1
spec 8078 8092 1125
* 2683 1
= 8094 5
imp 8095 89
all 8096
imp 8097 89
s 6103
* 5692 8099
* 112 8099
+ 8101 5
* 2409 8102
s 8103
= 1 8084
* 5998 1
s 8106
* 127 8107
+ 8108 1
* 5998 8109
s 8110
* 6000 8107
= 8111 8112
* 4607 1
s 8114
* 5 8115
+ 8116 1
* 4607 8117
s 8118
* 4607 5
s 8120
* 8121 8115
= 8119 8122
all 8123
spec 411 2409 1125
spec 8124 112 8125
spec 8113 5 8126
refl 8104
law 8128
subst 8105 8104 8100 8127 8129
= 1 127
imp 8131 89
* 6000 8055
= 6026 8133
imp 8134 89
all 8135
imp 8136 89
* 4607 364
s 8138
= 8094 8139
imp 8140 89
all 8141
imp 8142 89
* 8139 5
= 8094 8144
imp 8145 89
all 8146
imp 8147 89
imp 8143 8148
= 5950 17
imp 8150 89
all 8151
imp 8152 89
= 5950 69
imp 8154 89
all 8155
imp 8156 89
imp 8153 8157
all 8158
* 193 512
s 8160
spec 249 8161 1125
spec 8159 5692 8162
spec 8149 8099 8163
= 7 364
imp 8165 89
all 8166
imp 8167 89
= 8069 8139
imp 8169 89
all 8170
imp 8171 89
imp 750 8172
spec 8173 1 1125
spec 209 127 2823
spec 251 127 2825
mp 8053 8176 1125
mp 3595 8175 8177
mp 8132 8178 1125
mp 8168 8174 8179
mp 6030 8164 8180
mp 8137 1125 8181
intro 8182
* 4607 112
s 8184
* 8139 8185
= 8069 8186
imp 8187 89
all 8188
imp 8189 89
subst 2873 1 127 1125 2875
* 884 690
s 8192
* 8193 1
= 8194 5
imp 8195 89
all 8196
imp 8197 89
* 8099 5692
= 1 8133
* 6000 1
* 1 6000
= 8201 8202
spec 66 5692 1125
spec 8203 8099 8204
refl 8100
law 8206
subst 8200 8100 8199 8205 8207
* 563 519
s 8209
* 8210 1
= 8211 8055
imp 8212 89
all 8213
imp 8214 89
= 8194 8185
imp 8216 89
all 8217
imp 8218 89
* 8185 5
= 8194 8220
imp 8221 89
all 8222
imp 8223 89
imp 8219 8224
* 1145 764
s 8226
* 8227 1
= 8228 17
imp 8229 89
all 8230
imp 8231 89
= 8228 69
imp 8233 89
all 8234
imp 8235 89
imp 8232 8236
all 8237
* 561 512
s 8239
spec 249 8240 1125
spec 8238 8099 8241
spec 8225 5692 8242
* 8240 17
= 8244 8099
spec 8213 17 1125
mp 8245 8246 1125
intro 8247
mp 8215 8243 8248
subst 8198 8199 8100 8208 8249
subst 8190 127 1 8191 8250
mp 8137 1125 8251
intro 8252
mp 8132 8183 8253
intro 8254
dne 8255
subst 8098 8100 8104 8130 8256
intro 8257
gen 8258
mp 8090 8093 8259
intro 8260
mp 8080 1125 8261
intro 8262
gen 8263
mp 7973 1125 8264
intro 8265
dne 8266
mp 8064 1125 8267
intro 8268
gen 8269
mp 7976 8049 8270
intro 8271
dne 8272
mp 7969 1125 8273
intro 8274
gen 8275
mp 7887 7954 8276
intro 8277
dne 8278
intro 8279
intro 8280
gen 8281
mp 7902 7950 8282
mp 7890 7894 8283
intro 8284
intro 8285
gen 8286
gen 8287
mp 443 7883 8288
intro 8289
s 148
* 17 8291
+ 8292 5
* 112 8293
s 8294
= 8295 1
* 17 17
* 5 8297
* 1 8298
* 1 17
+ 8300 6951
+ 8299 8301
+ 51 8302
s 348
* 8304 8291
= 1 8305
= 8305 1
+ 51 6951
+ 51 8300
* 8308 8309
+ 51 6929
+ 51 6927
* 8311 8312
= 8313 1
+ 8299 6951
+ 8309 8315
* 5 6932
+ 8317 6929
+ 8312 8318
= 8319 1
+ 8300 8315
+ 51 8321
+ 6927 8318
+ 51 8323
= 8324 216
+ 8317 1
+ 6927 8326
+ 6927 1
+ 8317 8328
= 8327 8329
+ 6952 8
+ 6952 1
+ 5 8332
= 8331 8333
all 8334
spec 34 8300 1125
spec 8335 8299 8336
spec 8330 6951 8337
refl 8322
law 8339
subst 8325 8321 8302 8338 8340
+ 8312 1
+ 51 8328
= 8342 8343
+ 6453 1
= 8345 7788
all 8346
spec 23 51 1125
spec 8347 8300 8348
spec 8344 8315 8349
subst 8320 8322 8303 8341 8350
* 51 8309
* 6951 8309
+ 8352 8353
* 51 8312
* 6929 8312
+ 8355 8356
= 8357 1
+ 8309 8353
+ 8312 8356
= 8360 8342
= 8356 1
+ 6951 8299
+ 6929 1
+ 1 6929
= 8364 8365
spec 15 6951 1125
spec 8366 8299 8367
* 6951 8300
+ 7249 8369
* 6929 51
* 6929 6927
+ 8371 8372
= 8373 1
+ 6951 8369
+ 6929 8372
= 8376 8364
= 8372 1
* 1 8297
* 5 8379
* 5 6931
* 17 8381
= 8382 1
* 64 8297
spec 7258 8297 7259
* 59 8297
* 69 6931
* 1 6931
= 8387 8388
= 70 8300
spec 66 5 1125
spec 8390 1 8391
refl 8386
law 8393
subst 8389 59 64 8392 8394
= 1 8387
* 148 1
* 112 59
= 8397 8398
all 8399
spec 86 5 1125
spec 8400 1 8401
spec 84 8297 8402
subst 8396 8386 8380 8403 8394
subst 8383 8386 8384 8395 8404
subst 8383 8384 8299 8385 8405
* 17 8300
* 5 8407
* 112 6927
* 17 8409
= 8410 70
= 8409 1
* 8300 17
* 6927 1
* 5 238
= 8414 8415
spec 85 17 6795
spec 8416 17 8417
* 70 17
* 148 112
= 8420 7445
= 238 7445
spec 66 17 1125
spec 8422 1 8423
refl 8419
law 8425
subst 8421 70 8300 8424 8426
= 1 8420
spec 7188 1 7189
spec 8399 17 8429
subst 8428 8419 8407 8430 8426
subst 8412 8419 8413 8427 8431
subst 8412 8413 8379 8418 8432
refl 8408
law 8434
subst 8411 8407 8379 8433 8435
* 17 238
= 7276 8437
spec 8400 17 8401
spec 8438 8300 8439
subst 8378 8408 8380 8436 8440
subst 8378 8380 8299 8406 8441
refl 8375
law 8443
subst 8377 8369 8299 8442 8444
+ 1 8372
= 8373 8446
spec 53 6951 1125
refl 8370
law 8449
subst 8447 7249 6951 8448 8450
subst 8374 8375 8363 8445 8451
* 6929 216
+ 8371 7276
= 8453 8454
* 6954 8
* 6954 5
+ 8457 7182
= 8456 8458
all 8459
spec 74 6951 1125
spec 8460 51 8461
spec 8455 8300 8462
subst 8362 8370 8363 8452 8463
subst 8362 8363 8315 8368 8464
refl 8359
law 8466
subst 8361 8353 8315 8465 8467
+ 1 8356
= 8357 8469
= 8355 1
* 51 51
* 51 8300
+ 8472 8473
* 51 6927
+ 8472 8475
= 8476 1
+ 51 8473
+ 51 8475
= 8479 216
spec 56 8300 1125
refl 8478
law 8482
subst 8480 8473 8300 8481 8483
+ 1 8475
= 8476 8485
spec 56 51 1125
refl 8474
law 8488
subst 8486 8472 51 8487 8489
subst 8477 8478 8309 8484 8490
* 51 216
+ 8472 55
= 8492 8493
spec 7757 51 7758
spec 8494 8300 8495
subst 8471 8474 8309 8491 8496
refl 8354
law 8498
subst 8470 8352 8309 8497 8499
subst 8358 8359 8316 8468 8500
* 8311 1
+ 55 7276
= 8502 8503
spec 6457 6951 6458
spec 8504 8309 8505
subst 8314 8354 8316 8501 8506
subst 8314 8316 8303 8351 8507
* 8308 402
* 8311 8291
= 8510 8502
= 8291 1
+ 8300 51
+ 1 6927
= 8328 8514
spec 15 8300 1125
spec 8515 51 8516
s 8300
+ 6927 51
= 1 8519
= 8519 1
+ 8300 0
s 8522
+ 6927 0
s 8524
= 8525 193
add0 8300
law 8527
refl 8523
law 8529
subst 8526 8522 8300 8528 8530
addS 8300 0
law 8532
subst 8521 8523 8518 8531 8533
refl 8513
law 8535
subst 8520 8513 8518 8534 8536
= 8291 193
refl 402
law 8539
subst 8538 70 8300 8424 8540
subst 8512 8518 8513 8537 8541
subst 8512 8513 8309 8517 8542
refl 8509
law 8544
subst 8511 402 8309 8543 8545
* 1 8291
= 8305 8547
= 8304 1
+ 6951 51
spec 8366 51 8367
s 6951
+ 6929 51
= 1 8553
= 8553 1
+ 6951 0
s 8556
+ 6929 0
s 8558
= 8559 193
add0 6951
law 8561
refl 8557
law 8563
subst 8560 8556 6951 8562 8564
addS 6951 0
law 8566
subst 8555 8557 8552 8565 8567
refl 8550
law 8569
subst 8554 8550 8552 8568 8570
= 8304 193
spec 8422 5 8423
refl 407
law 8574
subst 8572 69 6951 8573 8575
subst 8549 8552 8550 8571 8576
subst 8549 8550 8308 8551 8577
refl 408
law 8579
subst 8548 407 8308 8578 8580
subst 8307 8509 8310 8546 8581
subst 8307 8310 8303 8508 8582
subst 8306 408 8303 8583 8580
+ 8302 51
+ 6927 6929
+ 8317 8586
+ 8587 51
= 8588 1
+ 51 8301
+ 8299 8590
+ 8317 216
+ 51 8326
= 8592 8593
* 17 6957
+ 8595 8
+ 8595 1
+ 5 8597
= 8596 8598
all 8599
spec 34 8299 1125
spec 8600 51 8601
spec 8594 8301 8602
+ 8301 51
+ 8299 8604
+ 8586 51
+ 8317 8606
= 8607 8326
= 8606 1
+ 8300 8308
+ 6927 216
= 8611 8343
spec 8335 51 8336
spec 8612 6951 8613
+ 8300 8550
+ 6927 8553
= 8616 8328
refl 8615
law 8618
subst 8617 8550 8308 8551 8619
+ 8586 1
+ 6927 8364
= 8621 8622
+ 6952 5
+ 8624 1
= 8625 8331
all 8626
spec 23 8300 1125
spec 8627 6951 8628
spec 8623 51 8629
subst 8609 8615 8610 8620 8630
subst 8609 8610 8590 8614 8631
refl 8605
law 8633
subst 8608 8604 8590 8632 8634
+ 8587 1
+ 8317 8621
= 8636 8637
+ 8595 5
+ 8639 1
= 8640 8596
all 8641
spec 23 8299 1125
spec 8642 8301 8643
spec 8638 51 8644
subst 8589 8605 8591 8635 8645
subst 8589 8591 8303 8603 8646
s 8302
= 1 8588
+ 8302 0
s 8650
+ 8587 0
s 8652
= 8653 193
add0 8302
law 8655
refl 8651
law 8657
subst 8654 8650 8302 8656 8658
addS 8302 0
law 8660
subst 8589 8651 8648 8659 8661
refl 8585
law 8663
subst 8649 8585 8648 8662 8664
= 8295 193
= 8294 1
* 1 6951
+ 8668 5
+ 1 8669
* 17 8670
* 5 6929
+ 8672 17
+ 5 8673
* 112 8674
= 8675 1
* 17 8669
+ 70 8677
* 112 8673
+ 148 8679
= 8680 1
+ 8300 8677
+ 6927 8679
= 8683 8328
= 8679 1
* 17 8668
+ 8686 69
* 112 8672
+ 8688 348
= 8689 1
+ 8299 69
+ 8317 348
= 8692 8326
refl 8691
law 8694
subst 8693 69 6951 8573 8695
+ 1 348
= 8689 8697
= 8688 1
* 17 6951
* 1 8700
* 5 7645
= 8702 59
= 7645 1
* 6951 17
spec 8438 17 8439
* 69 17
= 7651 7445
refl 8707
law 8709
subst 8708 69 6951 8573 8710
= 1 7651
* 348 1
* 112 70
= 8713 8714
spec 7188 5 7189
spec 8715 17 8716
subst 8712 8707 8700 8717 8710
subst 8704 8707 8705 8711 8718
subst 8704 8705 8298 8706 8719
refl 8701
law 8721
subst 8703 8700 8298 8720 8722
* 8300 6951
spec 8416 6951 8417
* 70 6951
* 148 6929
= 8727 6930
refl 8726
law 8729
subst 8728 70 8300 8424 8730
= 1 8727
spec 8399 6951 8429
subst 8732 8726 8686 8733 8730
subst 8699 8726 8724 8731 8734
subst 8699 8724 8701 8725 8735
subst 8699 8701 8299 8723 8736
refl 8687
law 8738
subst 8698 8686 8299 8737 8739
subst 8690 8691 8315 8696 8740
+ 8672 1
* 112 8742
+ 8688 238
= 8743 8744
spec 7155 8668 7156
spec 8745 5 8746
subst 8685 8687 8315 8741 8747
refl 8682
law 8749
subst 8684 8677 8315 8748 8750
+ 1 8679
= 8680 8752
refl 8678
law 8754
subst 8753 70 8300 8424 8755
subst 8681 8682 8321 8751 8756
spec 7155 1 7156
spec 6301 8669 8758
subst 8676 8678 8321 8757 8759
subst 8676 8321 8302 8338 8760
= 8294 238
= 8293 1
+ 8669 1
+ 8673 5
= 8765 1
+ 8668 13
+ 8672 8
+ 5 8742
= 8768 8769
* 17 6954
+ 8771 8
+ 8771 1
+ 5 8773
= 8772 8774
all 8775
spec 34 8668 1125
spec 8776 1 8777
spec 8770 5 8778
+ 8668 8
+ 8672 18
= 8781 8742
refl 8780
law 8783
subst 8782 8 13 6502 8784
+ 8673 1
+ 8672 25
= 8786 8787
+ 8771 5
+ 8789 1
= 8790 8772
all 8791
spec 23 8668 1125
spec 8792 5 8793
spec 8788 1 8794
subst 8766 8780 8767 8785 8795
subst 8766 8767 8670 8779 8796
= 8293 13
= 8292 1
* 5 8309
* 17 8312
= 8801 1
+ 5 8668
spec 5603 8668 5604
* 5 8300
+ 6285 8805
* 17 6927
+ 6288 8807
= 8808 1
+ 5 8805
+ 17 8807
= 8811 25
= 8807 1
* 64 17
spec 7258 17 7259
* 59 17
* 69 112
= 8817 7445
refl 8816
law 8819
subst 8818 59 64 8392 8820
= 1 8817
spec 84 17 8402
subst 8822 8816 8805 8823 8820
subst 8813 8816 8814 8821 8824
subst 8813 8814 8668 8815 8825
refl 8810
law 8827
subst 8812 8805 8668 8826 8828
+ 1 8807
= 8808 8830
refl 8806
law 8832
subst 8831 6285 5 6311 8833
subst 8809 8810 8803 8829 8834
spec 6318 8300 6319
subst 8802 8806 8803 8835 8836
subst 8802 8803 8669 8804 8837
= 8292 70
refl 403
law 8840
subst 8839 402 8309 8543 8841
subst 8799 8800 8669 8838 8842
refl 404
law 8844
subst 8798 403 8669 8843 8845
subst 8763 8764 8670 8797 8846
refl 405
law 8848
subst 8762 404 8670 8847 8849
subst 8667 8671 8302 8761 8850
refl 406
law 8852
subst 8666 405 8302 8851 8853
subst 8296 8648 8585 8665 8854
subst 8296 8585 8303 8647 8855
subst 8296 8303 408 8584 8856
gen 8857
gen 8858
gen 8859
mp 412 8290 8860
intro 8861
* 2123 5
* 8240 1
s 8864
= 8863 8865
imp 8866 89
all 8867
imp 8868 89
imp 8869 89
all 8870
imp 8871 89
= 58 364
imp 8873 89
all 8874
spec 4276 193 1125
spec 220 1 1125
mp 220 8876 8877
= 113 127
imp 8879 89
all 8880
imp 8881 89
imp 635 186
imp 4104 8883
spec 7935 17 7936
spec 8884 112 8885
+ 193 5
= 8887 17
spec 421 5 1125
+ 6 17
= 8890 1
+ 51 13
+ 168 5
= 1 8893
= 8893 1
+ 51 17
+ 8896 5
= 8897 1
+ 51 18
= 8899 216
refl 7788
law 8901
subst 8900 8 13 6502 8902
+ 8896 1
+ 51 25
= 8904 8905
spec 8347 5 8348
spec 8906 1 8907
subst 8898 7788 8892 8903 8908
= 8893 13
= 168 1
+ 5 51
spec 5603 51 5604
+ 17 51
= 1 8914
= 8914 1
+ 5 0
s 8917
+ 17 0
s 8919
= 8920 193
add0 5
law 8922
refl 8918
law 8924
subst 8921 8917 5 8923 8925
addS 5 0
law 8927
subst 8916 8918 6 8926 8928
refl 8912
law 8930
subst 8915 8912 6 8929 8931
subst 8911 8912 6453 8913 8932
refl 7
law 8934
subst 8910 6 6453 8933 8935
subst 8895 8345 8892 8909 8936
subst 8894 7 8892 8937 8935
+ 216 5
spec 8347 1 8348
spec 8346 5 8940
= 8890 42
= 6 1
+ 1 51
spec 15 1 1125
spec 14 51 8945
= 1 8912
= 8912 1
+ 1 0
s 8949
= 8918 193
add0 1
law 8952
refl 8950
law 8954
subst 8951 8949 1 8953 8955
addS 1 0
law 8957
subst 8948 8950 193 8956 8958
refl 8944
law 8960
subst 8947 8944 193 8959 8961
subst 8943 8944 216 8946 8962
refl 8887
law 8964
subst 8942 193 216 8963 8965
subst 8891 8939 8892 8941 8966
subst 8891 8892 7 8938 8967
subst 8891 7 17 1125 8968
mp 8888 8889 8969
intro 8970
mp 423 8886 8971
mp 8882 8972 1125
mp 5625 8878 8973
* 2650 5
s 8211
= 8975 8976
imp 8977 89
all 8978
imp 8979 89
imp 8980 89
all 8981
imp 8982 89
* 2123 1
* 2122 2122
* 2122 8985
s 8986
= 8984 8987
imp 8988 89
all 8989
= 216 2122
imp 8991 89
all 8992
imp 8993 89
spec 346 380 1125
= 216 568
imp 8996 89
all 8997
imp 8998 89
imp 229 8999
imp 5802 9000
spec 236 168 1125
spec 9001 364 9002
mp 5798 9003 5833
mp 4315 9004 1125
mp 8994 8995 9005
* 563 690
s 9007
* 9008 5
s 8194
= 9009 9010
imp 9011 89
all 9012
imp 9013 89
imp 9014 89
all 9015
imp 9016 89
* 561 17
* 561 2649
* 9018 9019
+ 9020 5
* 2650 9021
= 9022 8976
imp 9023 89
all 9024
imp 9025 89
* 283 5
* 283 2122
* 9027 9028
+ 9029 1
spec 9015 9030 1125
* 2123 9030
* 8240 9029
s 9033
= 9032 9034
spec 9024 9029 1125
= 9022 1
* 2123 9029
+ 9038 8984
* 2650 9020
+ 9040 8975
= 9041 1
+ 9038 8987
* 2649 2649
* 2649 9044
s 9045
+ 9040 9046
= 9047 1
* 513 9029
s 9049
+ 9038 9050
* 2167 9020
s 9052
+ 9040 9053
= 9054 1
+ 2123 513
* 9056 9029
s 9057
+ 2650 2167
* 9059 9020
s 9060
* 1 9020
s 9062
= 9061 9063
= 1 8210
= 8210 1
+ 283 168
* 9067 512
s 9068
+ 561 283
* 9070 519
s 9071
= 9072 1
+ 2122 513
s 9074
= 1 9059
+ 2650 1
+ 2649 1
s 9078
= 9077 9079
spec 11 2122 1125
spec 9080 513 9081
refl 9056
law 9083
subst 9076 9056 9075 9082 9084
= 9072 193
* 9070 1
+ 571 288
= 9087 9088
+ 563 5
* 9090 1
+ 5043 59
= 9091 9092
all 9093
spec 80 283 1125
spec 9094 168 9095
spec 9089 512 9096
refl 9069
law 9098
subst 9086 9068 9074 9097 9099
subst 9073 9075 9056 9085 9100
* 1 519
s 9102
= 8210 9103
+ 283 17
s 9105
= 1 9070
addS 283 17
law 9108
refl 9067
law 9110
subst 9107 9067 9106 9109 9111
= 563 193
+ 561 112
= 1 9114
refl 9105
law 9116
subst 9115 9105 127 1125 9117
refl 561
law 9119
subst 9113 127 9105 9118 9120
subst 6465 9106 9067 9112 9121
refl 8240
law 9123
subst 9104 561 9067 9122 9124
subst 9066 9069 9056 9101 9125
subst 9065 8240 9056 9126 9124
refl 9058
law 9128
subst 9064 9056 8240 9127 9129
+ 9038 9049
s 9131
+ 9040 9052
s 9133
= 9134 193
= 1 9060
* 9059 1
* 2650 1
* 2167 1
+ 9138 9139
= 9137 9140
+ 9008 5
* 9142 1
* 9008 1
+ 9144 59
= 9143 9145
all 9146
spec 80 2123 1125
spec 9147 513 9148
spec 9141 9029 9149
refl 9057
law 9151
subst 9136 9057 9131 9150 9152
refl 9132
law 9154
subst 9135 9131 9057 9153 9155
addS 9038 9049
law 9157
subst 9055 9132 9058 9156 9158
subst 9055 9058 9034 9130 9159
+ 9040 193
= 9047 9161
= 1 9052
= 9052 1
* 168 9027
* 512 9028
* 9165 9166
* 519 9019
* 1 9168
= 9169 9045
* 283 9018
= 1 9171
= 9171 1
* 283 787
* 283 17
* 561 9175
= 9176 571
refl 9174
law 9178
subst 9177 787 512 1125 9179
+ 8672 6927
+ 6951 9181
+ 5 9182
= 1 9176
= 9176 1
+ 5 6951
* 7096 9186
* 6434 6934
= 9188 1
+ 9186 9181
+ 6934 1
+ 17 8364
= 9191 9192
spec 6191 6951 6192
spec 9193 9181 9194
* 51 9186
* 112 9186
+ 9196 9197
* 51 6934
* 127 6934
+ 9199 9200
= 9201 1
+ 9186 9197
+ 6934 9200
= 9204 9191
= 9200 1
+ 6927 8672
+ 1 6952
= 8332 9208
spec 15 6927 1125
spec 9209 8672 9210
* 112 6951
+ 148 9212
* 127 6929
+ 146 9214
= 9215 1
+ 6927 9212
+ 6952 9214
= 9218 8332
= 9214 1
* 5 348
* 17 6922
= 9222 70
refl 9221
law 9224
subst 9223 348 6929 7350 9225
* 6927 17
* 6952 1
* 17 6798
= 9228 9229
spec 8400 112 8401
spec 9230 17 9231
* 148 17
* 146 112
= 9234 7445
refl 9233
law 9236
subst 9235 148 6927 7686 9237
= 1 9234
* 146 1
* 127 70
= 9240 9241
spec 7661 5 7662
spec 9242 17 9243
subst 9239 9233 9212 9244 9237
subst 9220 9233 9227 9238 9245
subst 9220 9227 9221 9232 9246
subst 9220 9221 8672 9226 9247
refl 9217
law 9249
subst 9219 9212 8672 9248 9250
+ 1 9214
= 9215 9252
refl 9213
law 9254
subst 9253 148 6927 7686 9255
subst 9216 9217 9207 9251 9256
* 127 25
+ 146 6798
= 9258 9259
* 364 8
+ 6800 6450
= 9261 9262
all 9263
spec 74 112 1125
spec 9264 5 9265
spec 9260 6951 9266
subst 9206 9213 9207 9257 9267
subst 9206 9207 9181 9211 9268
refl 9203
law 9270
subst 9205 9197 9181 9269 9271
+ 1 9200
= 9201 9273
= 9199 1
* 51 6951
+ 717 9276
+ 2092 7732
= 9278 1
+ 5 9276
+ 17 7732
= 9281 25
spec 56 6951 1125
refl 9280
law 9284
subst 9282 9276 6951 9283 9285
+ 1 7732
= 9278 9287
refl 9277
law 9289
subst 9288 717 5 7746 9290
subst 9279 9280 9186 9286 9291
spec 7753 6951 7759
subst 9275 9277 9186 9292 9293
refl 9198
law 9295
subst 9274 9196 9186 9294 9296
subst 9202 9203 9190 9272 9297
spec 7854 9186 7855
subst 9189 9198 9190 9298 9299
subst 9189 9190 9183 9195 9300
* 7096 787
* 6434 9175
= 9303 7852
= 9175 1
* 8896 5
* 7096 17
= 9307 1
+ 717 69
+ 2092 348
= 9310 1
+ 5 69
+ 17 348
= 9313 25
refl 9312
law 9315
subst 9314 69 6951 8573 9316
= 9310 8697
refl 9309
law 9319
subst 9318 717 5 7746 9320
subst 9311 9312 9186 9317 9321
= 7833 7836
spec 6457 17 6458
spec 9323 5 9324
subst 9308 9309 9186 9322 9325
= 9175 8300
= 283 1
spec 3888 51 3889
= 1 7304
= 7304 1
= 7309 193
add0 17
law 9333
refl 8920
law 9335
subst 9332 8919 17 9334 9336
addS 17 0
law 9338
subst 9331 8920 168 9337 9339
refl 8914
law 9341
subst 9330 8914 168 9340 9342
subst 9328 8914 8896 9329 9343
refl 787
law 9345
subst 9327 168 8896 9344 9346
subst 9305 9306 9186 9326 9347
refl 9302
law 9349
subst 9304 787 9186 9348 9350
* 1 9175
= 9176 9352
subst 9353 283 7096 7322 9179
subst 9185 9302 9187 9351 9354
subst 9185 9187 9183 9301 9355
subst 9184 9174 9183 9356 9179
+ 5 6927
* 8896 9358
+ 17 6952
* 7096 9360
= 9361 1
+ 6951 8672
+ 9358 9363
+ 6929 8771
+ 9360 9365
= 9366 1
+ 6927 9363
+ 5 9368
+ 6952 9365
+ 17 9370
= 9371 25
= 9370 1
+ 6951 9207
+ 6952 8771
+ 6929 9375
= 9376 8364
refl 9374
law 9378
subst 9377 9207 9181 9211 9379
+ 6952 8364
+ 6929 8332
= 9381 9382
+ 7067 8
+ 7067 1
+ 5 9385
= 9384 9386
all 9387
spec 34 6927 1125
spec 9388 6951 9389
spec 9383 8672 9390
subst 9373 9374 9182 9380 9391
refl 9369
law 9393
subst 9372 9368 9182 9392 9394
+ 9360 1
+ 17 8332
= 9396 9397
spec 6191 6927 6192
spec 9398 9363 9399
subst 9367 9369 9183 9395 9400
* 51 9358
* 17 9358
+ 9402 9403
* 51 9360
* 112 9360
+ 9405 9406
= 9407 1
+ 9358 9403
+ 9360 9406
= 9410 9396
= 9406 1
+ 69 8807
* 112 6952
+ 348 9414
= 9415 1
+ 6951 8807
+ 6929 9414
= 9418 8364
= 9414 1
* 6951 112
spec 8438 112 8439
* 348 127
= 9423 6790
refl 8817
law 9425
subst 9424 69 6951 8573 9426
= 1 9423
spec 8715 112 8716
subst 9428 8817 8807 9429 9426
subst 9420 8817 9421 9427 9430
subst 9420 9421 8672 9422 9431
refl 9417
law 9433
subst 9419 8807 8672 9432 9434
+ 1 9414
= 9415 9436
refl 9413
law 9438
subst 9437 69 6951 8573 9439
subst 9416 9417 9363 9435 9440
* 112 25
+ 348 238
= 9442 9443
spec 7155 5 7156
spec 9444 6927 9445
subst 9412 9413 9363 9441 9446
refl 9409
law 9448
subst 9411 9403 9363 9447 9449
+ 1 9406
= 9407 9451
= 9405 1
+ 717 8475
* 51 6952
+ 2092 9455
= 9456 1
+ 5 8475
+ 17 9455
= 9459 25
spec 56 6927 1125
refl 9458
law 9462
subst 9460 8475 6927 9461 9463
+ 1 9455
= 9456 9465
refl 9454
law 9467
subst 9466 717 5 7746 9468
subst 9457 9458 9358 9464 9469
spec 7753 6927 7759
subst 9453 9454 9358 9470 9471
refl 9404
law 9473
subst 9452 9402 9358 9472 9474
subst 9408 9409 9364 9450 9475
spec 9323 9358 9324
subst 9362 9404 9364 9476 9477
subst 9362 9364 9183 9401 9478
* 8896 9027
* 7096 9018
= 9481 7833
= 9018 1
* 7096 5
* 6434 17
= 9485 1
+ 717 148
+ 2092 146
= 9488 1
+ 5 148
+ 17 146
= 9491 25
refl 9490
law 9493
subst 9492 148 6927 7686 9494
+ 1 146
= 9488 9496
refl 9487
law 9498
subst 9497 717 5 7746 9499
subst 9489 9490 9358 9495 9500
spec 7854 5 7855
subst 9486 9487 9358 9501 9502
= 9018 8300
refl 9027
law 9505
subst 9504 283 7096 7322 9506
subst 9483 9484 9358 9503 9507
refl 9480
law 9509
subst 9482 9027 9358 9508 9510
* 1 9018
= 9171 9512
refl 9165
law 9514
subst 9513 168 8896 9344 9515
subst 9173 9480 9359 9511 9516
subst 9173 9359 9183 9479 9517
subst 9173 9183 9174 9357 9518
subst 9173 9174 2122 9180 9519
subst 9172 9165 2122 9520 9515
* 2649 1
= 9522 9045
= 1 9168
= 9168 1
* 512 283
* 9526 2122
* 519 561
* 9528 2649
* 1 2649
= 9529 9530
* 519 1
= 9532 9102
spec 66 512 1125
spec 9533 283 9534
refl 9527
law 9536
subst 9531 9526 2122 9535 9537
= 1 9529
* 9528 1
* 519 571
= 9540 9541
* 690 5
* 9543 1
* 690 59
= 9544 9545
all 9546
spec 86 512 1125
spec 9547 283 9548
spec 9542 2122 9549
subst 9539 9527 9166 9550 9537
subst 9525 9527 8985 9538 9551
refl 9166
law 9553
subst 9524 9166 8985 9552 9554
refl 8986
law 9556
subst 9523 8985 9166 9555 9557
subst 9170 2122 9165 9521 9558
* 9018 1
* 2167 9560
* 9171 9532
= 9561 9562
* 5907 59
* 690 1
* 568 9565
= 9564 9566
all 9567
* 5039 59
* 732 70
= 9569 9570
all 9571
all 9572
spec 354 168 1125
spec 9573 512 9574
spec 9568 9027 9575
spec 9563 9028 9576
subst 9164 9167 8986 9559 9577
refl 9049
law 9579
subst 9163 9049 8986 9578 9580
refl 9043
law 9582
subst 9162 8986 9049 9581 9583
subst 9048 9051 9034 9160 9584
+ 9040 1
= 9041 9586
refl 9039
law 9588
subst 9587 8984 8987 1125 9589
subst 9042 9043 9034 9585 9590
+ 9020 1
* 2650 9592
+ 9040 9138
= 9593 9594
* 9008 8
+ 9009 9144
= 9596 9597
all 9598
spec 74 2123 1125
spec 9599 9029 9600
spec 9595 1 9601
subst 9037 9039 9034 9591 9602
mp 9035 9036 9603
intro 9604
mp 9026 9031 9605
intro 9606
mp 9017 1125 9607
intro 9608
gen 9609
mp 8990 9006 9610
intro 9611
dne 9612
mp 8983 1125 9613
intro 9614
gen 9615
mp 8875 8974 9616
intro 9617
dne 9618
mp 8872 1125 9619
intro 9620
gen 9621
mp 378 1125 9622
intro 9623
dne 9624
intro 9625
intro 9626
intro 9627
intro 9628
gen 9629
gen 9630
gen 9631
gen 9632
mp 401 8862 9633
intro 9634
* 6922 69
= 9636 1
* 112 83
* 112 69
* 127 9639
= 9640 1
* 112 7257
* 146 148
= 1 9643
spec 9242 70 9243
refl 350
law 9646
subst 9644 350 9642 9645 9647
= 9640 6798
= 9639 1
* 17 148
= 1 9651
= 9651 1
= 9651 70
refl 7257
law 9655
subst 9654 70 8300 8424 9656
subst 9653 8805 8668 8826 9657
subst 9652 7257 8668 9658 9656
* 17 64
= 9212 1
* 1 69
= 9221 59
refl 9662
law 9664
subst 9663 69 6951 8573 9665
* 8300 5
spec 8416 5 8417
* 70 5
= 9233 8300
refl 9669
law 9671
subst 9670 70 8300 8424 9672
= 1 9233
spec 8399 5 8429
subst 9674 9669 9660 9675 9672
subst 9661 9669 9667 9673 9676
subst 9661 9667 9662 9668 9677
subst 9661 9662 8668 9666 9678
= 9639 238
refl 83
law 9681
subst 9680 59 64 8392 9682
subst 9650 9660 8668 9679 9683
subst 9650 8668 7257 9659 9684
refl 9638
law 9686
subst 9649 83 7257 9685 9687
subst 9641 9642 350 9648 9688
spec 7660 59 7663
subst 9637 9638 350 9689 9690
gen 9691
gen 9692
gen 9693
gen 9694
mp 355 9635 9695
intro 9696
spec 337 1 1125
mp 229 9698 1125
* 168 1
* 17 8297
s 9701
= 9700 9702
imp 9703 89
all 9704
imp 9705 89
s 59
* 6 9707
= 9708 341
spec 9704 9707 1125
s 64
* 193 9711
* 1 1
* 1 9713
s 9714
= 9712 9715
subst 4587 5 193 1125 4589
s 6
* 6 5
s 9719
* 9718 9720
= 9721 1
+ 9713 9714
+ 9713 9723
+ 9713 9724
+ 1 9725
+ 1 9726
+ 1 9727
+ 51 9728
+ 51 9729
* 193 193
* 193 9731
s 9732
* 6 6
* 6 9734
s 9735
= 1 9736
= 9736 1
+ 9729 51
+ 339 340
+ 339 9740
+ 339 9741
+ 5 9742
+ 5 9743
+ 5 9744
+ 51 9745
+ 9746 51
= 9747 1
+ 9728 51
+ 51 9749
+ 9745 51
+ 51 9751
= 9752 216
= 9751 1
+ 51 9727
+ 1 9755
spec 7789 9727 7791
+ 9727 51
+ 1 9758
+ 9744 51
+ 5 9760
= 9761 8
= 9760 1
+ 51 9726
+ 1 9764
spec 7789 9726 7791
+ 9726 51
+ 1 9767
+ 9743 51
+ 5 9769
= 9770 8
= 9769 1
+ 51 9725
+ 1 9773
spec 7789 9725 7791
+ 9725 51
+ 1 9776
+ 9742 51
+ 5 9778
= 9779 8
= 9778 1
+ 51 9724
+ 9713 9782
+ 339 216
+ 339 1
+ 51 9785
= 9784 9786
+ 8297 8
+ 8297 1
+ 5 9789
= 9788 9790
all 9791
spec 34 9713 1125
spec 9792 51 9793
spec 9787 9724 9794
+ 9724 51
+ 9713 9796
+ 9741 51
+ 339 9798
= 9799 9785
= 9798 1
+ 51 9723
+ 9713 9802
spec 9787 9723 9794
+ 9723 51
+ 9713 9805
+ 9740 51
+ 339 9807
= 9808 9785
= 9807 1
+ 51 9714
+ 9713 9811
spec 9787 9714 9794
+ 9714 51
+ 9713 9814
+ 340 51
+ 339 9816
= 9817 9785
+ 340 1
+ 1 340
= 9819 9820
spec 15 9714 1125
spec 9821 51 9822
refl 9815
law 9824
subst 9818 9814 9811 9823 9825
+ 9740 1
+ 339 9819
= 9827 9828
+ 8297 5
+ 9830 1
= 9831 9788
all 9832
spec 23 9713 1125
spec 9833 9714 9834
spec 9829 51 9835
subst 9810 9815 9812 9826 9836
subst 9810 9812 9802 9813 9837
refl 9806
law 9839
subst 9809 9805 9802 9838 9840
+ 9741 1
+ 339 9827
= 9842 9843
spec 9833 9723 9834
spec 9844 51 9845
subst 9801 9806 9803 9841 9846
subst 9801 9803 9782 9804 9847
refl 9797
law 9849
subst 9800 9796 9782 9848 9850
+ 9742 1
+ 339 9842
= 9852 9853
spec 9833 9724 9834
spec 9854 51 9855
subst 9781 9797 9783 9851 9856
subst 9781 9783 9773 9795 9857
refl 9777
law 9859
subst 9780 9776 9773 9858 9860
+ 9743 1
+ 5 9852
= 9862 9863
spec 22 9725 6234
spec 9864 51 9865
subst 9772 9777 9774 9861 9866
subst 9772 9774 9764 9775 9867
refl 9768
law 9869
subst 9771 9767 9764 9868 9870
+ 9744 1
+ 5 9862
= 9872 9873
spec 22 9726 6234
spec 9874 51 9875
subst 9763 9768 9765 9871 9876
subst 9763 9765 9755 9766 9877
refl 9759
law 9879
subst 9762 9758 9755 9878 9880
+ 9745 1
+ 5 9872
= 9882 9883
spec 22 9727 6234
spec 9884 51 9885
subst 9754 9759 9756 9881 9886
subst 9754 9756 9729 9757 9887
refl 9750
law 9889
subst 9753 9749 9729 9888 9890
+ 9746 1
+ 51 9882
= 9892 9893
spec 8347 9728 8348
spec 9894 51 9895
subst 9748 9750 9730 9891 9896
s 9729
= 1 9747
+ 9729 0
s 9900
+ 9746 0
s 9902
= 9903 193
add0 9729
law 9905
refl 9901
law 9907
subst 9904 9900 9729 9906 9908
addS 9729 0
law 9910
subst 9748 9901 9898 9909 9911
refl 9739
law 9913
subst 9899 9739 9898 9912 9914
= 9736 193
= 9735 1
+ 1 9713
+ 1 9918
+ 51 9919
* 216 9920
+ 5 339
+ 5 9922
+ 51 9923
* 6453 9924
= 9925 1
+ 1 9724
+ 9920 9927
+ 5 9741
+ 9924 9929
= 9930 1
+ 9919 9927
+ 51 9932
+ 9923 9929
+ 51 9934
= 9935 216
= 9934 1
+ 9918 9927
+ 1 9938
+ 9922 9929
+ 5 9940
= 9941 8
= 9940 1
+ 9713 9927
+ 1 9944
+ 339 9929
+ 5 9946
= 9947 8
+ 339 8
+ 5 9785
= 9949 9950
spec 9792 1 9793
spec 9951 9724 9952
refl 9945
law 9954
subst 9948 9944 9726 9953 9955
+ 9922 1
= 9957 9950
spec 22 9713 6234
spec 9958 9927 9959
subst 9943 9945 9727 9956 9960
refl 9939
law 9962
subst 9942 9938 9727 9961 9963
+ 9923 1
+ 5 9957
= 9965 9966
spec 22 9918 6234
spec 9967 9927 9968
subst 9937 9939 9728 9964 9969
refl 9933
law 9971
subst 9936 9932 9728 9970 9972
+ 9924 1
+ 51 9965
= 9974 9975
spec 8347 9919 8348
spec 9976 9927 9977
subst 9931 9933 9729 9973 9978
* 51 9920
* 1 9920
+ 9980 9981
* 51 9924
* 5 9924
+ 9983 9984
= 9985 1
+ 9920 9981
+ 9924 9984
= 9988 9974
= 9984 1
* 1 9919
+ 52 9991
* 5 9923
+ 6285 9993
= 9994 1
+ 1 9991
+ 5 9993
= 9997 8
= 9993 1
* 1 9918
+ 9713 10000
* 5 9922
+ 339 10002
= 10003 9785
* 5 8
+ 339 59
= 10005 10006
spec 73 1 6339
spec 10007 9713 10008
refl 10001
law 10010
subst 10004 10000 9723 10009 10011
spec 10007 9918 10008
subst 9999 10001 9724 10012 10013
refl 9996
law 10015
subst 9998 9991 9724 10014 10016
+ 1 9993
= 9994 10018
refl 9992
law 10020
subst 10019 52 1 6347 10021
subst 9995 9996 9927 10017 10022
spec 6354 9919 6355
subst 9990 9992 9927 10023 10024
refl 9987
law 10026
subst 9989 9981 9927 10025 10027
+ 1 9984
= 9985 10029
= 9983 1
* 51 9919
+ 8472 10032
* 51 9923
+ 8472 10034
= 10035 1
+ 51 10032
+ 51 10034
= 10038 216
= 10034 1
* 51 9918
+ 55 10041
* 51 9922
+ 717 10043
= 10044 1
+ 1 10041
+ 5 10043
= 10047 8
= 10043 1
* 51 9713
+ 55 10050
* 51 339
+ 717 10052
= 10053 1
+ 1 10050
+ 5 10052
= 10056 8
spec 56 9713 1125
refl 10055
law 10059
subst 10057 10050 9713 10058 10060
+ 1 10052
= 10053 10062
refl 10051
law 10064
subst 10063 55 1 6857 10065
subst 10054 10055 9918 10061 10066
spec 7757 1 7758
spec 7756 9713 10068
subst 10049 10051 9918 10067 10069
refl 10046
law 10071
subst 10048 10041 9918 10070 10072
+ 1 10043
= 10044 10074
refl 10042
law 10076
subst 10075 55 1 6857 10077
subst 10045 10046 9919 10073 10078
spec 7756 9918 10068
subst 10040 10042 9919 10079 10080
refl 10037
law 10082
subst 10039 10032 9919 10081 10083
+ 1 10034
= 10035 10085
refl 10033
law 10087
subst 10086 8472 51 8487 10088
subst 10036 10037 9920 10084 10089
spec 8494 9919 8495
subst 10031 10033 9920 10090 10091
refl 9982
law 10093
subst 10030 9980 9920 10092 10094
subst 9986 9987 9928 10028 10095
spec 6457 1 6458
spec 6456 9920 10097
subst 9926 9982 9928 10096 10098
subst 9926 9928 9729 9979 10099
* 216 9731
* 6453 9734
= 10102 6454
= 9734 1
* 216 216
* 6453 6453
= 10106 1
+ 216 9918
spec 8346 9918 8940
* 1 216
+ 8492 10110
* 51 6453
* 5 6453
+ 10112 10113
= 10114 1
+ 216 10110
+ 6453 10113
= 10117 8345
= 10113 1
+ 52 9713
+ 6285 339
+ 1 339
= 10121 10122
refl 10120
law 10124
subst 10123 52 1 6347 10125
spec 6354 1 6355
subst 10119 10120 9918 10126 10127
refl 10116
law 10129
subst 10118 10110 9918 10128 10130
+ 1 10113
= 10114 10132
= 10112 1
+ 8472 717
= 10135 1
+ 51 55
+ 51 717
= 10138 216
refl 10137
law 10140
subst 10139 55 1 6857 10141
+ 1 717
= 10135 10143
refl 8493
law 10145
subst 10144 8472 51 8487 10146
subst 10136 10137 216 10142 10147
spec 8494 1 8495
subst 10134 8493 216 10148 10149
refl 10111
law 10151
subst 10133 8492 216 10150 10152
subst 10115 10116 10108 10131 10153
spec 6456 216 10097
subst 10107 10111 10108 10154 10155
subst 10107 10108 9920 10109 10156
* 216 193
* 6453 6
= 10159 6454
refl 10158
law 10161
subst 10160 193 216 8963 10162
* 1 6
= 9734 10164
refl 9731
law 10166
subst 10165 193 216 8963 10167
subst 10104 10158 10105 10163 10168
subst 10104 10105 9920 10157 10169
refl 10101
law 10171
subst 10103 9731 9920 10170 10172
* 1 9734
= 9735 10174
refl 9732
law 10176
subst 10175 193 216 8963 10177
subst 9917 10101 9921 10173 10178
subst 9917 9921 9729 10100 10179
refl 9733
law 10181
subst 9916 9732 9729 10180 10182
subst 9738 9898 9739 9915 10183
subst 9738 9739 9730 9897 10184
subst 9737 9733 9730 10185 10182
+ 51 216
+ 51 9918
* 10187 10188
+ 51 6453
+ 51 9922
* 10190 10191
= 10192 1
+ 1 9927
+ 51 10194
+ 10188 10195
+ 5 9929
+ 51 10197
+ 10191 10198
= 10199 1
+ 9918 10195
+ 51 10201
+ 9922 10198
+ 51 10203
= 10204 216
= 10203 1
+ 9713 10195
+ 1 10207
+ 339 10198
+ 5 10209
= 10210 8
= 10209 1
+ 9713 10194
+ 51 10213
+ 339 10197
+ 51 10215
= 10216 216
= 10215 1
spec 9951 9927 9952
subst 10218 9945 9727 9956 10219
refl 10214
law 10221
subst 10217 10213 9727 10220 10222
spec 9787 10194 9794
subst 10212 10214 9755 10223 10224
refl 10208
law 10226
subst 10211 10207 9755 10225 10227
spec 9958 10195 9959
subst 10206 10208 9756 10228 10229
subst 10206 9756 9729 9757 10230
refl 10202
law 10232
subst 10205 10201 9729 10231 10233
+ 10191 1
+ 51 9957
= 10235 10236
spec 8347 9918 8348
spec 10237 10195 10238
subst 10200 10202 9730 10234 10239
* 51 10188
* 216 10188
+ 10241 10242
* 51 10191
* 6453 10191
+ 10244 10245
= 10246 1
+ 10188 10242
+ 10191 10245
= 10249 10235
= 10245 1
+ 1 9723
+ 10188 10252
+ 5 9740
+ 10191 10254
= 10255 1
+ 9918 10252
+ 51 10257
+ 9922 10254
+ 51 10259
= 10260 216
= 10259 1
+ 9713 10252
+ 1 10263
+ 339 10254
+ 5 10265
= 10266 8
spec 9951 9723 9952
refl 10264
law 10269
subst 10267 10263 9927 10268 10270
spec 9958 10252 9959
subst 10262 10264 10194 10271 10272
refl 10258
law 10274
subst 10261 10257 10194 10273 10275
spec 10237 10252 10238
subst 10256 10258 10195 10276 10277
* 1 10188
+ 10241 10279
* 5 10191
+ 10244 10281
= 10282 1
+ 10188 10279
+ 10191 10281
= 10285 10235
= 10281 1
+ 52 10000
+ 6285 10002
= 10289 1
+ 1 10000
+ 5 10002
= 10292 8
refl 10291
law 10294
subst 10293 10000 9723 10009 10295
+ 1 10002
= 10289 10297
refl 10288
law 10299
subst 10298 52 1 6347 10300
subst 10290 10291 10252 10296 10301
spec 6354 9918 6355
subst 10287 10288 10252 10302 10303
refl 10284
law 10305
subst 10286 10279 10252 10304 10306
+ 1 10281
= 10282 10308
= 10244 1
+ 8472 10041
+ 8472 10043
= 10312 1
+ 51 10041
+ 51 10043
= 10315 216
refl 10314
law 10317
subst 10316 10041 9918 10070 10318
= 10312 10074
refl 10311
law 10321
subst 10320 8472 51 8487 10322
subst 10313 10314 10188 10319 10323
spec 8494 9918 8495
subst 10310 10311 10188 10324 10325
refl 10280
law 10327
subst 10309 10241 10188 10326 10328
subst 10283 10284 10253 10307 10329
spec 6456 10188 10097
subst 10251 10280 10253 10330 10331
subst 10251 10253 10195 10278 10332
refl 10248
law 10334
subst 10250 10242 10195 10333 10335
+ 1 10245
= 10246 10337
refl 10243
law 10339
subst 10338 10241 10188 10326 10340
subst 10247 10248 10196 10336 10341
* 10190 1
+ 55 6454
= 10343 10344
spec 6457 216 6458
spec 10345 10188 10346
subst 10193 10243 10196 10342 10347
subst 10193 10196 9730 10240 10348
* 193 1
s 10350
* 10187 10351
* 10190 9720
= 10353 10343
= 9720 1
+ 9918 51
+ 9922 51
= 10357 1
+ 51 9713
+ 1 10359
spec 7789 9713 7791
+ 9713 51
+ 1 10362
+ 339 51
+ 5 10364
= 10365 8
= 9785 10122
spec 15 9713 1125
spec 10367 51 10368
refl 10363
law 10370
subst 10366 10362 10359 10369 10371
spec 9958 51 9959
subst 10358 10363 10360 10372 10373
subst 10358 10360 10188 10361 10374
s 9918
= 1 10357
+ 9918 0
s 10378
+ 9922 0
s 10380
= 10381 193
add0 9918
law 10383
refl 10379
law 10385
subst 10382 10378 9918 10384 10386
addS 9918 0
law 10388
subst 10358 10379 10376 10387 10389
refl 10356
law 10391
subst 10377 10356 10376 10390 10392
= 9720 193
= 9719 1
* 216 1
* 6453 5
= 10397 1
+ 55 9713
+ 717 339
= 10400 10122
refl 10399
law 10402
subst 10401 55 1 6857 10403
spec 6456 1 10097
subst 10398 10399 9918 10404 10405
= 9719 64
refl 10350
law 10408
subst 10407 193 216 8963 10409
subst 10395 10396 9918 10406 10410
refl 10351
law 10412
subst 10394 10350 9918 10411 10413
subst 10355 10376 10356 10393 10414
subst 10355 10356 10188 10375 10415
refl 10352
law 10417
subst 10354 10351 10188 10416 10418
* 1 9720
= 9721 10420
s 193
= 9718 1
+ 216 51
+ 6453 51
= 10425 1
+ 51 8944
+ 51 8912
= 10428 216
refl 10427
law 10430
subst 10429 8944 216 8946 10431
spec 8346 51 8940
subst 10426 10427 10187 10432 10433
s 216
= 1 10425
+ 216 0
s 10437
+ 6453 0
s 10439
= 10440 193
add0 216
law 10442
refl 10438
law 10444
subst 10441 10437 216 10443 10445
addS 216 0
law 10447
subst 10426 10438 10435 10446 10448
refl 10424
law 10450
subst 10436 10424 10435 10449 10451
= 9718 193
refl 10422
law 10454
subst 10453 193 216 8963 10455
subst 10423 10435 10424 10452 10456
subst 10423 10424 10187 10434 10457
* 10422 10351
refl 10459
law 10460
subst 10421 10422 10187 10458 10461
subst 9722 10352 10189 10419 10462
subst 9722 10189 9730 10349 10463
subst 9722 9730 9733 10186 10464
subst 9716 193 5 9717 10465
mp 9709 9710 10466
intro 10467
mp 9706 1125 10468
intro 10469
gen 10470
mp 196 9699 10471
intro 10472
dne 10473
intro 10474
gen 10475
mp 347 9697 10476
intro 10477
spec 198 1 1125
= 0 1
imp 10480 89
imp 229 10481
spec 189 0 1125
spec 10482 1 10483
mp 229 10484 1125
subst 2873 1 0 1125 2875
mp 10480 10485 10486
intro 10487
mp 192 10479 10488
intro 10489
gen 10490
mp 338 10478 10491
intro 10492
imp 316 89
all 10494
= 4848 17
imp 10496 89
all 10497
imp 10498 89
imp 10499 89
imp 616 10500
imp 10501 89
imp 10502 89
all 10503
imp 10504 89
* 193 5
spec 300 10506 1125
spec 10505 17 10507
imp 624 89
all 10509
imp 10510 89
spec 10509 1 1125
imp 4855 624
* 381 1
+ 10514 5
= 10515 512
imp 10516 89
all 10517
imp 10518 89
imp 10519 89
imp 1536 10520
imp 10521 89
imp 10522 1545
all 10523
= 309 519
imp 10525 89
all 10526
imp 10527 89
imp 10528 89
imp 307 10529
imp 10530 89
= 519 318
imp 10532 89
all 10533
imp 10534 89
imp 10535 89
imp 307 10536
imp 10537 89
imp 10531 10538
all 10539
all 10540
spec 329 112 1125
spec 10541 17 10542
spec 10524 5 10543
spec 10513 1 10544
mp 316 10545 1125
mp 325 10512 10546
intro 10547
mp 10511 1125 10548
intro 10549
gen 10550
mp 10495 10508 10551
intro 10552
dne 10553
gen 10554
gen 10555
gen 10556
mp 336 10493 10557
intro 10558
mp 315 1125 4978
intro 10560
dne 10561
mp 307 1125 10562
mp 313 1125 1125
intro 10564
intro 10565
mp 315 1125 10566
intro 10567
dne 10568
spec 464 1 1125
= 364 1
= 1 4991
subst 10572 309 127 1125 5002
subst 10571 309 318 5003 10573
mp 319 10570 10574
intro 10575
mp 466 1125 10576
intro 10577
gen 10578
mp 312 10569 10579
intro 10580
dne 10581
mp 322 10563 10582
intro 10583
intro 10584
gen 10585
gen 10586
gen 10587
gen 10588
mp 330 10559 10589
intro 10590
= 289 168
imp 10592 89
all 10593
imp 10594 89
imp 10595 89
imp 287 10596
imp 10597 89
imp 10598 89
all 10599
imp 10600 89
imp 299 10601
all 10602
= 7 168
imp 10604 89
all 10605
imp 10606 89
+ 9700 5
= 10608 0
imp 10609 89
all 10610
imp 10611 89
imp 10612 89
imp 10607 10613
imp 10614 89
imp 10615 89
all 10616
imp 10617 89
ind 299
+ 58 0
= 10620 0
imp 10621 89
all 10622
imp 10623 89
imp 10624 89
imp 220 10625
imp 10626 89
spec 10616 0 1125
mp 220 1125 8877
* 193 0
+ 10630 0
= 10631 0
spec 10622 0 1125
* 6 0
+ 10634 0
= 10635 1
mul0 193
law 10637
add0 10630
law 10639
subst 10636 10630 0 10638 10640
mp 10632 10633 10641
intro 10642
mp 10624 10629 10643
intro 10644
mp 10627 10628 10645
intro 10646
mp 10618 10619 10647
+ 571 5
= 10649 283
imp 10650 89
all 10651
imp 10652 89
imp 10653 89
imp 7958 10654
imp 10655 89
imp 10656 89
all 10657
imp 10658 89
mp 293 1125 1125
intro 10660
intro 10661
mp 295 1125 10662
intro 10663
dne 10664
+ 5043 5
= 10666 561
imp 10667 89
all 10668
imp 10669 89
imp 10670 89
imp 8053 10671
imp 10672 89
imp 10673 89
all 10674
imp 10675 89
= 6 283
imp 10677 89
+ 790 1
= 10679 561
imp 10680 89
all 10681
imp 10682 89
+ 571 168
= 10684 283
imp 10685 89
all 10686
imp 10687 89
imp 10688 89
imp 10683 10689
imp 10690 89
spec 10674 6 1125
imp 8911 89
= 2706 5
imp 10694 89
all 10695
imp 10696 89
imp 10693 10697
imp 4175 10698
spec 210 6 1125
spec 10699 283 10700
mp 4125 10701 1125
mp 10678 10702 1125
mp 10683 1125 10703
+ 288 6
= 10705 168
spec 10686 1 1125
+ 568 168
= 10708 1
s 289
s 5025
= 10711 193
refl 10710
law 10713
subst 10712 289 17 1125 10714
addS 288 5
law 10716
subst 10709 10710 168 10715 10717
mp 10706 10707 10718
intro 10719
mp 10688 10704 10720
intro 10721
mp 10691 10692 10722
intro 10723
mp 10676 1125 10724
intro 10725
+ 571 0
= 10727 283
imp 10728 89
all 10729
imp 10730 89
imp 10731 89
imp 5802 10732
imp 10733 89
spec 10674 0 1125
spec 220 112 1125
mp 5802 1125 10736
* 283 193
+ 10738 0
= 10739 168
spec 10729 193 1125
+ 5473 0
= 10742 1
+ 288 283
= 5313 1
+ 64 1
+ 64 168
= 10746 10747
= 1 561
= 1 168
refl 6
law 10751
subst 10750 6 283 1125 10752
refl 283
law 10754
subst 10749 283 6 10753 10755
+ 58 6
refl 10757
law 10758
subst 10748 6 283 10756 10759
subst 10745 10705 168 10718 10760
mulS 283 1
law 10762
add0 10738
law 10764
subst 10743 10738 10744 10763 10765
subst 10743 10744 168 10761 10766
mp 10740 10741 10767
intro 10768
mp 10731 10737 10769
intro 10770
mp 10734 10735 10771
intro 10772
mp 10676 1125 10773
intro 10774
mp 10678 10726 10775
intro 10776
dne 10777
mp 10676 1125 10778
intro 10779
gen 10780
mp 292 10665 10781
intro 10782
dne 10783
intro 10784
mp 295 1125 5202
intro 10786
dne 10787
mp 287 10785 10788
mp 10659 1125 10789
intro 10790
gen 10791
mp 298 1125 10792
intro 10793
dne 10794
intro 10795
gen 10796
mp 10603 10648 10797
gen 10798
mp 301 10591 10799
intro 10800
= 8 283
imp 10802 89
all 10803
imp 10804 89
imp 10805 268
imp 229 10806
all 10807
imp 10808 272
imp 10809 89
imp 10810 89
imp 229 10811
imp 10812 89
imp 10813 89
all 10814
imp 10815 89
imp 280 10816
all 10817
= 8 0
imp 10819 89
all 10820
imp 10821 89
imp 10822 268
imp 229 10823
all 10824
imp 10825 200
imp 10826 89
imp 10827 89
imp 229 10828
imp 10829 89
imp 10830 89
all 10831
imp 10832 89
ind 280
= 59 168
imp 10835 89
all 10836
imp 10837 89
imp 10822 10838
imp 229 10839
all 10840
imp 102 89
imp 10841 10842
imp 10843 89
imp 10844 89
imp 220 10845
imp 10846 89
spec 10831 193 1125
= 216 0
imp 10849 89
all 10850
imp 10851 89
spec 181 0 1125
imp 108 229
imp 225 10854
all 10855
spec 125 51 1125
spec 10856 1 10857
spec 10855 0 10858
mp 229 10859 1125
mp 10822 10860 1125
mp 10852 10853 10861
intro 10862
dne 10863
intro 10864
intro 10865
gen 10866
mp 10841 1125 10867
mp 102 10868 4830
intro 10869
mp 10844 10629 10870
intro 10871
mp 10847 10848 10872
intro 10873
mp 10833 10834 10874
= 8 561
imp 10876 89
all 10877
imp 10878 89
imp 10879 268
imp 229 10880
all 10881
imp 635 89
imp 10882 10883
imp 10884 89
imp 10885 89
imp 229 10886
imp 10887 89
imp 10888 89
all 10889
imp 10890 89
* 5 168
= 216 10892
imp 10893 89
all 10894
imp 10895 89
* 17 283
= 59 10897
imp 10898 89
all 10899
imp 10900 89
imp 10805 10901
imp 229 10902
all 10903
= 113 10892
imp 10905 89
all 10906
imp 10907 89
imp 10908 89
imp 10904 10909
imp 10910 89
imp 10911 89
imp 10896 10912
imp 10913 89
spec 10889 10164 1125
= 216 168
imp 10916 89
all 10917
imp 10918 89
spec 236 1 1125
spec 235 6 10920
mp 229 10921 1125
spec 220 5 1125
mp 10919 10922 10923
mp 10896 1125 10924
imp 10750 89
= 70 112
imp 10927 89
all 10928
imp 10929 89
= 70 148
imp 10931 89
all 10932
imp 10933 89
imp 10930 10934
spec 249 1 1125
spec 248 5 10936
spec 10935 168 10937
imp 363 416
imp 229 10939
spec 10940 1 1125
mp 229 10941 1125
spec 251 17 2825
spec 209 168 2823
mp 10805 10944 1125
mp 10926 10945 1125
mp 287 10943 10946
mp 264 10942 10947
mp 268 10938 10948
mp 10901 1125 10949
intro 10950
= 64 10892
spec 10899 5 1125
= 8300 10897
subst 2873 1 168 1125 2875
* 1 283
= 288 10956
spec 66 168 1125
spec 10957 5 10958
subst 10954 168 1 10955 10959
mp 10952 10953 10960
intro 10961
mp 10901 1125 10962
intro 10963
mp 10926 10951 10964
intro 10965
dne 10966
intro 10967
intro 10968
gen 10969
mp 10904 1125 10970
= 8 10892
imp 10972 89
all 10973
imp 10974 89
spec 3880 1 3881
spec 5743 10164 10976
mp 121 10977 1125
spec 259 1 1125
spec 258 6 10979
mp 10919 10980 10923
mp 10975 10978 10981
mp 10908 10971 10982
intro 10983
mp 10911 10925 10984
intro 10985
mp 10914 10915 10986
intro 10987
intro 10988
mp 121 1125 1125
intro 10990
intro 10991
mp 273 1125 10992
intro 10993
dne 10994
mp 121 10989 10995
intro 10996
mp 271 1125 1125
intro 10998
intro 10999
mp 273 1125 11000
intro 11001
dne 11002
mp 271 10997 11003
intro 11004
mp 274 1125 1125
intro 11006
intro 11007
mp 276 1125 11008
intro 11009
dne 11010
mp 274 11005 11011
intro 11012
mp 276 1125 4082
intro 11014
dne 11015
mp 229 11013 11016
intro 11017
mp 277 11018 1125
mp 10891 1125 11019
intro 11020
gen 11021
mp 279 1125 11022
intro 11023
dne 11024
intro 11025
gen 11026
mp 10818 10875 11027
gen 11028
mp 282 10801 11029
intro 11030
+ 6288 1
= 11032 69
imp 11033 89
all 11034
imp 11035 89
= 25 6288
imp 11037 89
all 11038
imp 11039 89
= 113 7141
imp 11041 89
all 11042
imp 11043 89
+ 7141 1
= 11045 5
imp 11046 89
all 11047
imp 11048 89
imp 11049 121
imp 11044 11050
spec 5744 6285 5745
spec 11051 59 11052
= 5 6285
spec 5584 6285 5585
= 1 6288
refl 6285
law 11057
subst 11056 6285 5 6311 11058
mp 11054 11055 11059
mp 11040 11053 11060
= 11045 148
imp 11062 89
all 11063
imp 11064 89
imp 229 11065
imp 7984 11066
= 147 7152
imp 11068 89
all 11069
imp 11070 89
imp 108 11071
imp 5794 11072
all 11073
= 3587 112
imp 11075 89
all 11076
imp 11077 89
* 364 17
+ 11079 1
= 11080 148
imp 11081 89
all 11082
imp 11083 89
imp 108 11084
imp 11078 11085
all 11086
all 11087
spec 157 5 1125
spec 11088 5 11089
spec 11074 51 11090
spec 11067 1 11091
mp 4117 11092 4119
mp 229 11093 1125
mp 11036 11061 11094
intro 11095
gen 11096
gen 11097
mp 260 11031 11098
intro 11099
+ 8914 1
= 11101 8912
imp 11102 89
all 11103
imp 11104 89
= 7019 18
imp 11106 89
all 11107
imp 11108 89
imp 11109 5741
all 11110
spec 166 5 1125
spec 11111 1 11112
spec 164 51 11113
= 169 8912
imp 11115 89
all 11116
imp 11117 89
= 11101 168
imp 11119 89
all 11120
imp 11121 89
+ 7304 1
= 11123 283
imp 11124 89
all 11125
imp 11126 89
= 11123 5
imp 11128 89
all 11129
imp 11130 89
imp 4175 11131
imp 11127 11132
+ 6466 1
= 11134 17
imp 11135 89
all 11136
imp 11137 89
= 11134 5
imp 11139 89
all 11140
imp 11141 89
imp 108 11142
imp 11138 11143
all 11144
spec 125 8912 1125
spec 11145 6 11146
spec 11133 8944 11147
= 8912 6
imp 8916 11131
spec 110 8912 1125
spec 11150 6 11151
subst 10750 6 6453 8933 10752
subst 8916 6453 6 11153 8913
mp 11149 11152 11154
mp 11122 11148 11155
= 7 8912
imp 11157 89
all 11158
imp 11159 89
= 665 168
imp 11161 89
all 11162
imp 11163 89
imp 186 4175
imp 11164 11165
spec 4184 193 4185
spec 11166 8944 11167
mp 173 11168 1125
= 193 8944
imp 8943 186
spec 110 193 1125
spec 11171 8944 11172
subst 8947 8944 216 8946 8961
subst 8943 216 8944 11174 8963
mp 11170 11173 11175
mp 11160 11169 11176
mp 11118 11156 11177
mp 11105 11114 11178
intro 11179
gen 11180
gen 11181
mp 253 11100 11182
intro 11183
= 6798 348
imp 11185 89
all 11186
imp 11187 89
* 112 64
= 11189 69
spec 11186 64 1125
* 127 6951
= 11192 1
* 238 5
* 7152 17
= 11195 8300
refl 11194
law 11197
subst 11196 238 17 1125 11198
= 1 11195
spec 7661 1 7662
spec 7187 5 11201
subst 11200 11194 11189 11202 11198
subst 11193 11194 69 11199 11203
mp 11190 11191 11204
intro 11205
mp 11188 1125 11206
intro 11207
gen 11208
mp 241 1125 11209
intro 11210
dne 11211
intro 11212
gen 11213
gen 11214
gen 11215
mp 250 11184 11216
intro 11217
+ 8472 1
= 11219 69
imp 11220 89
all 11221
imp 11222 89
= 216 8472
imp 11224 89
all 11225
imp 11226 89
= 11219 5
imp 11228 89
all 11229
imp 11230 89
imp 11231 229
imp 11227 11232
spec 10856 8472 10857
spec 11233 59 11234
= 51 8472
= 51 1
imp 11237 229
spec 110 51 1125
spec 11238 8472 11239
= 1 8472
refl 8472
law 11242
subst 11241 8472 51 8487 11243
mp 11236 11240 11244
mp 11227 11235 11245
= 11219 148
imp 11247 89
all 11248
imp 11249 89
imp 229 11250
imp 493 11251
= 5813 7152
imp 11253 89
all 11254
imp 11255 89
imp 108 11256
imp 359 11257
all 11258
spec 5828 5 5829
spec 11259 51 11260
spec 11252 1 11261
mp 225 11262 1125
mp 229 11263 1125
mp 11223 11246 11264
intro 11265
intro 11266
gen 11267
gen 11268
mp 237 11218 11269
intro 11270
imp 97 220
spec 175 0 1125
spec 11272 1 11273
mp 97 11274 7940
gen 11275
mp 221 11271 11276
intro 11277
spec 4184 1 4185
spec 7934 5 11279
spec 4556 1 4557
mp 108 11281 1125
mp 187 11282 1125
mp 186 11280 11283
mp 204 11284 1125
mp 4166 4167 11285
intro 11286
dne 11287
intro 11288
intro 11289
gen 11290
gen 11291
mp 215 11278 11292
intro 11293
mp 192 10479 1125
= 562 112
imp 11296 89
all 11297
imp 11298 89
spec 11297 1 1125
+ 561 5
= 11301 1
= 1 133
refl 135
law 11304
subst 11303 135 17 1125 11305
subst 6102 17 135 11306 6109
= 11301 128
+ 51 3887
+ 112 193
+ 127 6
= 1 11311
= 11311 1
+ 112 216
+ 127 6453
= 11315 1
+ 51 113
+ 51 3689
= 11318 216
spec 6691 1 6692
refl 11317
law 11321
subst 11319 113 3887 11320 11322
+ 127 216
+ 51 128
= 11324 11325
spec 6703 51 6704
spec 11326 1 11327
subst 11316 11317 11309 11323 11328
= 11311 128
refl 11310
law 11331
subst 11330 193 216 8963 11332
subst 11313 11314 11309 11329 11333
subst 11312 11310 11309 11334 11332
+ 7096 1
+ 6434 5
= 11337 1
+ 6434 1
= 11339 11325
spec 8347 112 8348
spec 11340 1 11341
subst 11338 11317 11309 11323 11342
= 11301 13
refl 665
law 11345
subst 11344 283 7096 7322 11346
subst 11302 11336 11309 11343 11347
subst 11302 11309 11310 11335 11348
subst 11308 193 5 9717 11349
subst 11302 135 17 11307 11350
mp 7929 11300 11351
intro 11352
mp 11299 1125 11353
intro 11354
gen 11355
mp 196 11295 11356
intro 11357
dne 11358
mp 7932 1125 11359
intro 11360
= 112 1
= 112 113
= 1 7308
refl 8919
law 11365
subst 11364 8919 17 9334 11366
subst 11363 0 1 10486 11367
subst 11362 25 5 1125 11368
mp 37 1125 11369
intro 11370
dne 11371
mp 7932 1125 11372
intro 11373
mp 192 11361 11374
intro 11375
dne 11376
mp 7932 1125 11377
intro 11378
gen 11379
mp 107 1125 11380
intro 11381
dne 11382
intro 11383
intro 11384
gen 11385
gen 11386
mp 211 11294 11387
intro 11388
imp 186 89
= 8 168
imp 11391 89
all 11392
imp 11393 89
imp 11390 11394
all 11395
imp 206 11396
all 11397
imp 97 89
imp 11399 10822
all 11400
ind 206
mp 97 1125 7940
intro 11403
dne 11404
intro 11405
gen 11406
mp 11401 11402 11407
= 25 283
imp 11409 89
all 11410
imp 11411 89
spec 175 1 1125
spec 174 17 11413
imp 10883 363
spec 11415 1 1125
= 562 6
imp 11417 89
all 11418
imp 11419 89
imp 635 11420
spec 175 17 1125
spec 11421 1 11422
mp 121 11423 1125
subst 2754 193 5 9717 11424
mp 7932 1125 11425
intro 11426
mp 272 11416 11427
mp 264 11414 11428
subst 10879 193 5 9717 11429
mp 11412 1125 11430
intro 11431
gen 11432
mp 196 11295 11433
intro 11434
dne 11435
mp 11394 1125 11436
intro 11437
spec 97 6 1125
subst 10805 0 1 10486 11439
mp 11394 1125 11440
intro 11441
mp 192 11438 11442
intro 11443
dne 11444
intro 11445
gen 11446
intro 11447
gen 11448
mp 11398 11408 11449
mp 207 11389 11450
intro 11451
= 193 0
imp 11453 89
= 6 193
imp 11455 89
all 11456
imp 11457 89
imp 11454 11458
imp 198 11459
all 11460
= 0 0
imp 11462 89
= 0 193
imp 11464 89
all 11465
imp 11466 89
imp 11463 11467
ind 198
refl 0
law 11470
mp 11462 1125 11471
intro 11472
dne 11473
intro 11474
mp 11468 11469 11475
= 193 193
spec 11456 1 1125
refl 193
law 11479
mp 11477 11478 11480
intro 11481
intro 11482
intro 11483
gen 11484
mp 11461 11476 11485
mp 199 11452 11486
intro 11487
mp 186 11280 1125
spec 110 1 1125
spec 109 5 11490
subst 4587 5 1 1125 4589
mp 2873 11491 11492
mp 204 11489 11493
mp 4166 4167 11494
intro 11495
intro 11496
gen 11497
gen 11498
mp 190 11488 11499
intro 11500
nz 1
law 11502
+ 5 193
= 11504 8917
+ 1 6
= 11506 8949
= 6 0
imp 11507 11508
+ 1 168
= 11510 13
= 168 5
imp 11511 11512
all 11513
spec 46 193 1125
spec 11514 0 11515
spec 11509 5 11516
+ 17 6
= 11518 1
= 1 8919
refl 8917
law 11521
subst 11520 8917 5 8923 11522
subst 8895 5 8917 11523 1125
+ 17 6453
= 11525 1
+ 17 216
= 11527 8905
spec 6544 51 6545
spec 11528 1 11529
subst 11526 7788 8892 8903 11530
= 11518 25
refl 11504
law 11533
subst 11532 193 216 8963 11534
subst 11519 7787 8892 11531 11535
subst 11519 8892 7 8938 11536
subst 11519 7 8917 11524 11537
mp 11505 11517 11538
mp 11453 11503 11539
mp 89 1125 11540
intro 11541
gen 11542
mp 179 1125 11543
intro 11544
dne 11545
intro 11546
gen 11547
mp 182 11501 11548
intro 11549
spec 11162 1 1125
+ 283 5
= 11552 193
= 1 135
refl 25
law 11555
subst 11554 25 5 1125 11556
subst 4587 5 25 11557 4589
= 11552 1
+ 51 42
s 25
= 1 2616
= 2616 1
+ 42 51
+ 5 112
+ 11565 51
= 11566 1
+ 1 8896
spec 7789 17 7791
+ 1 8914
+ 5 7304
= 11571 8
refl 11570
law 11573
subst 11572 8914 8896 9329 11574
+ 11565 1
= 11576 6542
spec 22 17 6234
spec 11577 51 11578
subst 11567 11570 11568 11575 11579
subst 11567 11568 11560 11569 11580
s 42
= 1 11566
+ 42 0
s 11584
+ 11565 0
s 11586
= 11587 193
add0 42
law 11589
refl 11585
law 11591
subst 11588 11584 42 11590 11592
addS 42 0
law 11594
subst 11567 11585 11582 11593 11595
refl 11564
law 11597
subst 11583 11564 11582 11596 11598
= 2616 193
spec 3888 1 3889
refl 11561
law 11602
subst 11600 25 42 11601 11603
subst 11563 11582 11564 11599 11604
subst 11563 11564 11560 11581 11605
subst 11562 11561 11560 11606 11603
+ 7096 5
= 11608 1
+ 51 135
= 11610 216
refl 8905
law 11612
subst 11611 25 42 11601 11613
= 11336 11317
spec 8347 17 8348
spec 11615 1 11616
subst 11609 8905 11560 11614 11617
= 11552 13
refl 169
law 11620
subst 11619 168 8896 9344 11621
subst 11559 8904 11560 11618 11622
subst 11559 11560 11561 11607 11623
subst 11553 25 5 11558 11624
mp 170 11551 11625
intro 11626
mp 11164 1125 11627
intro 11628
gen 11629
mp 107 1125 11630
intro 11631
dne 11632
intro 11633
gen 11634
gen 11635
mp 176 11550 11636
intro 11637
spec 130 1 1125
+ 113 5
= 11640 18
= 7019 113
= 3689 112
imp 11642 11643
= 3534 8
= 3533 5
imp 11645 11646
all 11647
spec 40 113 1125
spec 11648 17 11649
spec 11644 5 11650
+ 3689 17
= 11652 1
+ 1 11565
+ 133 5
= 1 11655
= 11655 1
+ 17 127
+ 11658 5
= 11659 1
+ 5 3887
spec 32 112 6560
+ 17 3689
= 11663 25
refl 6542
law 11665
subst 11664 113 3887 11320 11666
+ 11658 1
+ 17 128
= 11668 11669
spec 6191 112 6192
spec 11670 1 11671
subst 11660 6542 11661 11667 11672
subst 11660 11661 11654 11662 11673
= 11655 13
spec 6691 5 6692
refl 159
law 11677
subst 11675 135 11565 11676 11678
subst 11657 11576 11654 11674 11679
subst 11656 159 11654 11680 11678
+ 3887 5
+ 5 127
+ 11683 17
= 11684 1
+ 1 135
+ 5 133
= 11687 8
refl 11686
law 11689
subst 11688 135 11565 11676 11690
+ 11683 1
= 11692 6712
spec 22 112 6234
spec 11693 5 11694
subst 11685 11686 11654 11691 11695
= 11652 42
refl 11640
law 11698
subst 11697 113 3887 11320 11699
subst 11653 11682 11654 11696 11700
subst 11653 11654 159 11681 11701
subst 11653 159 18 1125 11702
mp 11641 11651 11703
mp 114 11639 11704
intro 11705
mp 132 1125 11706
intro 11707
gen 11708
mp 162 1125 11709
intro 11710
dne 11711
intro 11712
gen 11713
gen 11714
gen 11715
mp 167 11638 11716
intro 11717
* 364 112
+ 11719 1
= 11720 146
imp 11721 89
all 11722
imp 11723 89
* 512 127
+ 11725 1
= 11726 11719
imp 11727 89
all 11728
imp 11729 89
+ 6927 6798
+ 11719 11731
= 11732 146
spec 11728 11731 1125
+ 6952 64
+ 11725 11735
= 11736 7445
= 1 6072
refl 475
law 11739
subst 11738 475 127 1125 11740
subst 4993 127 475 11741 4995
* 6072 5
+ 6952 11743
+ 11725 11744
* 6072 1
= 11745 11746
= 1 3689
refl 113
law 11749
subst 11748 113 17 1125 11750
subst 6102 17 113 11751 6109
= 11745 1
+ 6927 7067
+ 6115 11754
+ 64 11755
* 475 113
* 6072 3689
= 1 11758
= 11758 1
+ 5 364
* 11761 3887
+ 17 512
* 11763 11683
= 11764 1
+ 64 6927
+ 6115 7067
+ 11766 11767
+ 6951 6952
* 127 512
+ 6134 11770
+ 11769 11771
= 11772 1
+ 6927 11767
+ 64 11774
+ 6952 11771
+ 6951 11776
= 11777 6970
+ 6952 6161
+ 6134 8332
= 11779 11780
spec 9388 6115 9389
spec 11781 7067 11782
refl 11775
law 11784
subst 11778 11774 11755 11783 11785
+ 11769 1
+ 6951 8332
= 11787 11788
spec 7087 6927 7088
spec 11789 11767 11790
subst 11773 11775 11756 11786 11791
* 5 3887
* 364 3887
+ 11793 11794
* 17 11683
* 512 11683
+ 11796 11797
= 11798 1
+ 11766 11794
+ 11769 11797
= 11801 11787
= 11797 1
+ 6450 11719
+ 6771 11725
= 11805 1
+ 6115 11719
+ 6134 11725
= 11808 6161
spec 6778 112 6779
refl 11807
law 11811
subst 11809 11719 7067 11810 11812
+ 1 11725
= 11805 11814
refl 11804
law 11816
subst 11815 6450 6115 6780 11817
subst 11806 11807 11767 11813 11818
* 512 8
+ 6771 6777
= 11820 11821
* 519 8
* 519 5
+ 11824 9532
= 11823 11825
all 11826
spec 74 364 1125
spec 11827 1 11828
spec 11822 112 11829
subst 11803 11804 11767 11819 11830
refl 11800
law 11832
subst 11802 11794 11767 11831 11833
+ 1 11797
= 11798 11835
= 11796 1
+ 59 6927
+ 69 6952
= 11839 9208
refl 11838
law 11841
subst 11840 59 64 8392 11842
spec 6302 1 6303
spec 72 112 11844
subst 11837 11838 11766 11843 11845
refl 11795
law 11847
subst 11836 11793 11766 11846 11848
subst 11799 11800 11768 11834 11849
* 11763 1
+ 70 6777
= 11851 11852
* 135 1
+ 238 59
= 11854 11855
all 11856
spec 80 5 1125
spec 11857 364 11858
spec 11853 3887 11859
subst 11765 11795 11768 11850 11860
subst 11765 11768 11756 11792 11861
* 11761 113
* 11763 3689
= 11864 11851
refl 11863
law 11866
subst 11865 113 3887 11320 11867
* 1 3689
= 11758 11869
spec 6396 5 6397
refl 11757
law 11872
subst 11870 475 11761 11871 11873
subst 11760 11863 11762 11868 11874
subst 11760 11762 11756 11862 11875
subst 11759 11757 11756 11876 11873
+ 6115 6927
+ 64 11878
+ 7067 11879
+ 6134 6952
+ 6951 11881
+ 11770 11882
= 11883 1
+ 7067 11878
+ 64 11885
+ 11770 11881
+ 6951 11887
= 11888 6970
= 11887 1
+ 7067 6927
+ 6115 11891
+ 11770 6952
+ 6134 11893
= 11894 6161
+ 11770 1
+ 1 11770
= 11896 11897
spec 15 7067 1125
spec 11898 6927 11899
refl 11892
law 11901
subst 11895 11891 11754 11900 11902
+ 11770 6161
+ 6134 11896
= 11904 11905
* 364 519
+ 11907 8
+ 11907 1
+ 5 11909
= 11908 11910
all 11911
spec 34 7067 1125
spec 11912 6115 11913
spec 11906 6927 11914
subst 11890 11892 11755 11903 11915
refl 11886
law 11917
subst 11889 11885 11755 11916 11918
+ 11770 6970
+ 6951 11896
= 11920 11921
spec 11912 64 11913
spec 11922 11878 11923
subst 11884 11886 11756 11919 11924
* 475 1
+ 6927 11926
+ 7067 11927
+ 11770 11744
= 11929 11896
= 11744 1
+ 64 6115
+ 6927 11932
+ 6951 6134
+ 6952 11934
= 11935 1
+ 6927 6115
+ 64 11937
+ 6952 6134
+ 6951 11939
= 11940 6970
spec 9209 6115 9210
refl 11938
law 11943
subst 11941 11937 11878 11942 11944
+ 6952 6970
= 11946 11788
spec 9388 64 9389
spec 11947 6115 11948
subst 11936 11938 11879 11945 11949
= 11744 8332
= 11743 1
* 11761 1
* 11763 5
= 11954 1
+ 59 6450
+ 69 6771
= 11957 1
+ 64 6450
+ 6951 6771
= 11960 6970
refl 11959
law 11962
subst 11961 6450 6115 6780 11963
= 11957 6784
refl 11956
law 11966
subst 11965 59 64 8392 11967
subst 11958 11959 11932 11964 11968
spec 11853 1 11859
subst 11955 11956 11932 11969 11970
= 11743 64
refl 11926
law 11973
subst 11972 475 11761 11871 11974
subst 11952 11953 11932 11971 11975
refl 11927
law 11977
subst 11951 11926 11932 11976 11978
subst 11931 11933 11879 11950 11979
refl 11928
law 11981
subst 11930 11927 11879 11980 11982
+ 1 11744
= 11745 11984
+ 11719 11927
refl 11986
law 11987
subst 11985 11719 7067 11810 11988
subst 11753 11928 11880 11983 11989
subst 11753 11880 11756 11925 11990
subst 11753 11756 11757 11877 11991
subst 11747 113 17 11752 11992
subst 11737 475 127 11742 11993
mp 11733 11734 11994
intro 11995
mp 11730 1125 11996
intro 11997
gen 11998
mp 116 1125 11999
intro 12000
dne 12001
mp 11724 1125 12002
intro 12003
gen 12004
mp 131 1125 12005
intro 12006
dne 12007
intro 12008
intro 12009
gen 12010
gen 12011
gen 12012
gen 12013
mp 158 11718 12014
intro 12015
+ 364 112
+ 12017 1
= 12018 133
imp 12019 89
all 12020
imp 12021 89
+ 512 127
+ 12023 1
= 12024 12017
imp 12025 89
all 12026
imp 12027 89
+ 12017 8
= 12029 133
spec 12026 8 1125
+ 12023 18
= 12032 3887
+ 6072 1
= 12032 12034
= 12032 1
+ 112 364
+ 5 12037
+ 1 12038
+ 475 113
+ 6072 3689
= 1 12041
= 12041 1
+ 11761 3887
+ 11763 11683
= 12045 1
+ 1 12037
+ 5 12047
spec 32 12037 6560
+ 364 3887
+ 5 12050
+ 512 11683
+ 17 12052
= 12053 25
= 12052 1
+ 1 12017
+ 5 12023
= 12057 8
spec 6396 112 6397
refl 12056
law 12060
subst 12058 12017 12037 12059 12061
+ 512 8
+ 5 759
= 12063 12064
+ 519 8
+ 5 2232
= 12066 12067
all 12068
spec 34 364 1125
spec 12069 1 12070
spec 12065 112 12071
subst 12055 12056 12047 12062 12072
refl 12051
law 12074
subst 12054 12050 12047 12073 12075
+ 11763 1
+ 17 759
= 12077 12078
spec 6191 364 6192
spec 12079 3887 12080
subst 12046 12051 12048 12076 12081
subst 12046 12048 12039 12049 12082
+ 11761 113
+ 11763 3689
= 12085 12077
refl 12084
law 12087
subst 12086 113 3887 11320 12088
+ 1 3689
= 12041 12090
refl 12040
law 12092
subst 12091 475 11761 11871 12093
subst 12043 12084 12044 12089 12094
subst 12043 12044 12039 12083 12095
subst 12042 12040 12039 12096 12093
+ 12037 13
+ 127 512
+ 12099 6243
= 12100 1
+ 1 11761
+ 112 12102
+ 5 11763
+ 127 12104
= 12105 1
+ 112 11761
+ 1 12107
+ 127 11763
+ 5 12109
= 12110 8
+ 127 25
= 12112 11669
spec 6703 5 6704
spec 12113 364 12114
refl 12108
law 12116
subst 12111 12107 12038 12115 12117
spec 6713 11761 6714
subst 12106 12108 12039 12118 12119
+ 364 13
+ 112 12121
+ 512 6243
+ 127 12123
= 12124 128
= 12123 1
+ 1 475
+ 5 6072
= 12128 8
refl 12127
law 12130
subst 12129 475 11761 11871 12131
spec 12065 5 12071
subst 12126 12127 12102 12132 12133
refl 12122
law 12135
subst 12125 12121 12102 12134 12136
+ 12099 1
+ 127 759
= 12138 12139
+ 475 1
= 12141 6700
all 12142
spec 23 112 1125
spec 12143 364 12144
spec 12140 13 12145
subst 12101 12122 12103 12137 12146
subst 12101 12103 12039 12120 12147
+ 12037 8
+ 12099 18
= 12150 12138
refl 12149
law 12152
subst 12151 8 13 6502 12153
+ 1 18
= 12032 12155
refl 12029
law 12157
subst 12156 12017 12037 12059 12158
subst 12036 12149 12098 12154 12159
subst 12036 12098 12039 12148 12160
subst 12036 12039 12040 12097 12161
subst 12035 113 17 11752 12162
subst 12033 475 127 11742 12163
mp 12030 12031 12164
intro 12165
mp 12028 1125 12166
intro 12167
gen 12168
mp 116 1125 12169
intro 12170
dne 12171
mp 12022 1125 12172
intro 12173
gen 12174
mp 131 1125 12175
intro 12176
dne 12177
intro 12178
intro 12179
gen 12180
gen 12181
gen 12182
gen 12183
mp 145 12016 12184
intro 12185
= 6711 17
spec 11076 8 1125
+ 364 18
= 12189 1
= 12189 13
= 1 3533
subst 12192 3689 112 1125 3696
refl 112
law 12194
subst 8131 112 3689 12193 12195
+ 1 11683
+ 3533 5
= 1 12198
= 12198 1
+ 3884 5
= 12201 1
+ 5 5027
spec 32 127 6560
+ 17 475
= 12205 25
spec 6467 1 6468
refl 6712
law 12208
subst 12206 128 5027 12207 12209
+ 3884 1
+ 17 3587
= 12211 12212
spec 6191 127 6192
spec 12213 1 12214
subst 12202 6712 12203 12210 12215
subst 12202 12203 12197 12204 12216
= 12198 13
spec 6467 5 6468
refl 7019
law 12220
subst 12218 3689 11683 12219 12221
subst 12200 11692 12197 12217 12222
subst 12199 7019 12197 12223 12221
+ 127 13
+ 364 6243
= 12226 1
+ 5 3533
= 12228 8
refl 12090
law 12230
subst 12229 3689 11683 12219 12231
all 12065
spec 34 127 1125
spec 12233 1 12234
spec 6702 5 12235
subst 12227 12090 12197 12232 12236
= 12189 3587
refl 6711
law 12239
subst 12238 8 13 6502 12240
subst 12190 12225 12197 12237 12241
subst 12190 12197 7019 12224 12242
subst 12191 3689 112 12196 12243
subst 12190 113 17 11752 12244
mp 12187 12188 12245
intro 12246
mp 11078 1125 12247
intro 12248
gen 12249
mp 116 1125 12250
intro 12251
dne 12252
mp 5741 1125 12253
intro 12254
gen 12255
mp 116 1125 12256
intro 12257
dne 12258
intro 12259
intro 12260
gen 12261
gen 12262
gen 12263
mp 126 12186 12264
intro 12265
= 8917 1
spec 106 0 1125
= 8919 1
subst 12269 5 1 1125 8923
mp 12267 12268 12270
intro 12271
intro 12272
gen 12273
gen 12274
mp 111 12266 12275
intro 12276
= 8944 193
spec 100 51 1125
= 1 6
subst 12280 193 216 8963 11480
subst 8948 216 193 12281 8946
mp 12278 12279 12282
intro 12283
gen 12284
mp 103 12277 12285
intro 12286
spec 95 1 1125
spec 3 1 1125
mp 3 12288 12289
intro 12290
gen 12291
mp 98 12287 12292
intro 12293
= 8949 1
spec 90 0 1125
mp 12295 12296 8953
intro 12297
gen 12298
mp 93 12294 12299
intro 12300
* 69 193
* 5 193
* 17 12303
= 12302 12304
imp 84 12305
all 12306
* 59 0
* 1 0
* 5 12309
= 12308 12310
ind 84
* 69 0
= 12313 1
* 5 0
* 17 0
= 12316 70
= 1 12315
mul0 1
law 12319
refl 12309
law 12321
subst 12318 12309 0 12320 12322
refl 12315
law 12324
subst 12317 0 12309 12323 12325
= 1 12316
mul0 5
law 12328
subst 12327 12315 0 12329 12325
subst 10480 12315 12310 12326 12330
mul0 59
law 12332
subst 12314 0 12310 12331 12333
mp 12311 12312 12334
* 348 6
= 12336 1
+ 82 69
* 348 5
+ 12339 348
= 12340 1
+ 83 69
+ 9639 348
= 12343 1
+ 59 5
* 17 12345
+ 69 17
* 112 12347
= 12348 238
* 17 6
= 1 12350
mulS 5 1
law 12352
refl 12303
law 12354
subst 12351 12303 12345 12353 12355
refl 12346
law 12357
subst 12349 12345 12303 12356 12358
= 1 12348
+ 69 1
* 112 12361
+ 9639 238
= 12362 12363
spec 7155 59 7156
spec 12364 5 12365
subst 12360 12346 12342 12366 12358
subst 12344 12346 12304 12359 12367
= 12340 8697
refl 12338
law 12370
subst 12369 82 83 1125 12371
subst 12341 12342 12304 12368 12372
mulS 69 1
law 12374
subst 12337 12338 12304 12373 12375
intro 12376
gen 12377
mp 12307 12335 12378
gen 12379
gen 12380
mp 87 12301 12381
intro 12382
* 1593 5
= 12384 1
* 1 18
* 5 1593
= 12387 1
+ 8300 64
+ 6927 6951
= 12390 1
+ 70 64
+ 148 6951
+ 148 1
= 12393 12394
spec 66 1 1125
spec 65 5 12396
refl 12392
law 12398
subst 12395 64 59 12397 12399
+ 1 6951
= 12390 12401
spec 65 17 12396
refl 12389
law 12404
subst 12402 8300 70 12403 12405
subst 12391 12392 77 12400 12406
* 5 113
+ 6927 59
= 12408 12409
spec 73 17 6339
spec 12410 5 12411
subst 12388 12389 77 12407 12412
* 1593 1
* 1 1593
= 12414 12415
spec 66 18 1125
spec 12416 1 12417
subst 12385 12386 77 12413 12418
gen 12419
gen 12420
gen 12421
mp 81 12383 12422
intro 12423
* 17 11504
* 17 193
+ 69 12426
= 12425 12427
imp 72 12428
all 12429
* 5 8949
+ 59 12315
= 12431 12432
ind 72
* 17 8917
= 12435 1
= 69 1
+ 59 0
+ 69 0
= 12439 12361
refl 12438
law 12441
subst 12440 0 12315 12330 12442
= 1 12439
add0 59
law 12445
subst 12444 12438 59 12446 12442
subst 12437 12438 12432 12443 12447
= 12435 70
refl 12431
law 12450
subst 12449 8949 1 8953 12451
subst 12436 59 12432 12448 12452
mp 12433 12434 12453
* 112 11518
= 12455 1
* 17 9
* 112 1082
= 12458 1
+ 68 17
* 112 18
+ 12461 112
= 12462 1
+ 71 17
+ 348 148
+ 12465 112
= 12466 1
+ 70 17
+ 69 12468
+ 148 112
+ 348 12470
+ 348 1
= 12471 12472
* 112 6
= 1 12474
mulS 17 1
law 12476
refl 12426
law 12478
subst 12475 12426 12468 12477 12479
refl 12469
law 12481
subst 12473 12468 12426 12480 12482
+ 12465 1
+ 348 12394
= 12484 12485
+ 6922 5
+ 12487 1
+ 6922 8
= 12488 12489
all 12490
spec 23 69 1125
spec 12491 70 12492
spec 12486 17 12493
subst 12467 12469 12427 12483 12494
= 12462 3887
refl 12460
law 12497
subst 12496 68 71 1125 12498
subst 12463 12464 12427 12495 12499
mulS 17 8
law 12501
subst 12459 12460 12427 12500 12502
= 12455 238
addS 5 1
law 12505
refl 12425
law 12507
subst 12504 11504 9 12506 12508
subst 12456 12457 12427 12503 12509
intro 12510
gen 12511
mp 12430 12454 12512
gen 12513
gen 12514
mp 75 12424 12515
intro 12516
= 12303 10506
imp 65 12518
all 12519
= 12309 48
ind 65
= 12315 1
* 0 5
= 1 12524
spec 49 1 1125
refl 48
law 12527
subst 12525 48 0 12526 12528
subst 12523 0 48 12529 12320
mp 12521 12522 12530
= 12350 1
= 12347 1
+ 64 5
* 6 17
= 1 12535
spec 62 1 1125
spec 61 5 12537
refl 10506
law 12539
subst 12536 10506 12534 12538 12540
= 12347 42
refl 12345
law 12543
subst 12542 59 64 1125 12544
subst 12533 12534 10506 12541 12545
subst 12532 12345 10506 12546 12353
intro 12547
gen 12548
mp 12520 12531 12549
gen 12550
mp 67 12517 12551
intro 12552
* 6 193
+ 12303 193
= 12554 12555
imp 61 12556
all 12557
+ 12309 0
= 10630 12559
ind 61
= 10634 1
+ 12315 0
= 1 12563
add0 12309
law 12565
refl 12559
law 12567
subst 12564 12559 12309 12566 12568
subst 10480 12309 12559 12569 12323
subst 12562 0 12559 12570 10638
mp 12560 12561 12571
* 168 6
= 12573 1
+ 787 168
= 12575 1
+ 60 6
+ 69 5
+ 12578 168
= 12579 1
+ 60 5
s 12581
+ 12578 17
s 12583
= 12584 1
+ 12345 1
s 12586
+ 12347 5
s 12588
= 12589 1
+ 12345 193
+ 12347 6
= 12592 11506
refl 12591
law 12594
subst 12593 12345 12303 12356 12595
= 1 12592
addS 12345 1
law 12598
subst 12597 12591 12587 12599 12595
subst 12590 12591 12555 12596 12600
= 12584 193
+ 12578 1
+ 12361 5
= 12603 12604
+ 445 1
+ 12472 5
= 12606 12607
all 12608
spec 29 59 1125
spec 12609 1 12610
spec 12605 5 12611
refl 12582
law 12613
subst 12602 12581 12586 12612 12614
subst 12585 12587 12555 12601 12615
addS 60 5
law 12617
subst 12580 12582 12555 12616 12618
= 12575 11510
subst 12620 58 60 1125 10759
subst 12576 12577 12555 12619 12621
mulS 6 1
law 12623
subst 12574 10757 12555 12622 12624
intro 12625
gen 12626
mp 12558 12572 12627
gen 12628
mp 63 12553 12629
intro 12630
* 51 193
= 12632 193
imp 56 12633
all 12634
* 51 0
= 12636 0
ind 56
mul0 51
law 12639
mp 12637 12638 12640
* 51 6
= 12642 1
+ 55 51
+ 717 51
= 12645 1
+ 55 0
s 12647
+ 717 0
s 12649
= 12650 1
s 55
= 718 193
refl 12652
law 12654
subst 12653 55 1 1125 12655
= 12650 193
add0 55
law 12658
refl 12648
law 12660
subst 12657 12647 55 12659 12661
subst 12651 12652 193 12656 12662
addS 55 0
law 12664
subst 12646 12648 193 12663 12665
mulS 51 1
law 12667
subst 12643 12644 193 12666 12668
intro 12669
gen 12670
mp 12635 12641 12671
mp 57 12631 12672
intro 12673
= 6285 1
+ 12309 1
+ 12315 5
= 12677 1
= 12677 13
refl 12676
law 12680
subst 12679 12309 0 12320 12681
subst 12678 2 1 12289 12682
mulS 1 0
law 12684
subst 12675 12676 1 12683 12685
gen 12686
mp 54 12674 12687
intro 12688
* 0 193
= 12690 0
imp 49 12691
all 12692
* 0 0
= 12694 0
ind 49
mul0 0
law 12697
mp 12695 12696 12698
* 0 6
= 12700 1
+ 48 0
+ 12524 0
= 12703 1
add0 48
law 12705
subst 12704 48 0 1125 12706
mulS 0 1
law 12708
subst 12701 12702 0 12707 12709
intro 12710
gen 12711
mp 12693 12699 12712
mp 50 12689 12713
intro 12714
= 113 25
imp 12716 5024
= 128 8
= 127 5
imp 12718 12719
all 12720
spec 40 17 1125
spec 12721 5 12722
spec 12717 1 12723
= 135 1
= 11565 1
spec 14 5 8945
subst 12726 13 8 12727 1125
subst 12725 42 8 12728 11601
mp 36 12724 12729
intro 12730
gen 12731
gen 12732
gen 12733
mp 47 12715 12734
intro 12735
+ 17 193
= 12737 11504
imp 12738 37
imp 38 12739
all 12740
= 8917 8949
imp 12742 104
ind 38
subst 12269 8949 1 8953 1125
subst 947 8917 1 12745 11523
intro 12746
mp 12743 12744 12747
= 11561 9
inj 25 8
law 12750
+ 112 6
= 12752 1
subst 12753 11504 9 12506 1125
= 1 12752
addS 17 1
law 12756
refl 12737
law 12758
subst 12755 12737 11561 12757 12759
subst 11563 12737 9 12754 12760
mp 12749 12751 12761
mp 36 1125 12762
intro 12763
intro 12764
gen 12765
mp 12741 12748 12766
gen 12767
gen 12768
mp 41 12736 12769
intro 12770
+ 112 18
= 12772 1
+ 1593 5
= 12774 1
+ 6243 1
+ 17 112
+ 12777 1
= 12778 6997
spec 6191 17 6192
spec 12779 1 12780
= 12774 13
spec 3888 5 3889
refl 19
law 12784
subst 12782 18 6243 12783 12785
subst 12775 12776 31 12781 12786
= 1 12774
+ 1593 1
= 12789 6996
spec 7021 5 7022
spec 12790 1 12791
subst 12788 19 20 12792 12785
subst 12773 19 31 12787 12793
gen 12794
gen 12795
gen 12796
mp 35 12771 12797
intro 12798
+ 17 13
+ 135 17
= 1 12801
spec 7021 1 7022
spec 6190 5 12803
refl 26
law 12805
subst 12802 26 12800 12804 12806
= 12772 113
refl 20
law 12809
subst 12808 8 13 6502 12810
subst 12773 12800 26 12807 12811
subst 12775 20 26 12812 12792
gen 12813
gen 12814
gen 12815
mp 30 12799 12816
intro 12817
+ 18 193
+ 17 11504
= 12819 12820
imp 21 12821
all 12822
+ 8 0
+ 5 8949
= 12824 12825
ind 21
+ 18 0
= 12828 1
= 18 25
= 1 8917
refl 8949
law 12832
subst 12831 8949 1 8953 12833
refl 8
law 12835
subst 12830 1 8949 12834 12836
add0 8
law 12838
subst 12829 8 12825 12837 12839
mp 12826 12827 12840
+ 1593 6
= 12842 1
s 19
s 12774
= 12845 1
s 20
s 12772
= 12848 1
+ 17 9
+ 112 1082
= 12851 113
= 1 11518
subst 12853 11504 9 12506 11534
refl 12850
law 12855
subst 12852 9 11504 12854 12856
= 1 12851
addS 17 8
law 12859
subst 12858 12850 12847 12860 12856
subst 12849 12850 12820 12857 12861
= 12845 193
refl 12844
law 12864
subst 12863 19 20 1125 12865
subst 12846 12847 12820 12862 12866
addS 18 1
law 12868
subst 12843 12844 12820 12867 12869
intro 12870
gen 12871
mp 12823 12841 12872
gen 12873
gen 12874
mp 24 12818 12875
intro 12876
= 11504 8887
imp 14 12878
all 12879
= 8949 2
ind 14
+ 0 5
= 1 12883
refl 2
law 12885
subst 12884 2 1 12289 12886
subst 12267 1 2 12887 8953
mp 12881 12882 12888
= 1082 1
s 13
= 1 8890
spec 11 1 1125
spec 10 5 12893
subst 12892 8887 12891 12894 8965
= 1082 193
refl 9
law 12897
subst 12896 8 13 1125 12898
subst 12890 12891 8887 12895 12899
subst 11519 9 8887 12900 12506
intro 12901
gen 12902
mp 12880 12889 12903
gen 12904
mp 16 12877 12905
intro 12906
+ 6 193
s 11504
= 12908 12909
imp 10 12910
all 12911
+ 193 0
= 12913 8950
ind 10
+ 6 0
= 12916 1
subst 11455 1 8949 12834 11480
add0 193
law 12919
subst 12917 193 8950 12918 12920
mp 12914 12915 12921
+ 168 6
= 12923 1
s 7
s 8893
= 12926 1
s 9
s 1082
= 12929 193
refl 12928
law 12931
subst 12930 9 11504 12854 12932
= 12926 193
refl 12925
law 12935
subst 12934 7 9 1125 12936
subst 12927 12928 12909 12933 12937
addS 6 1
law 12939
subst 12924 12925 12909 12938 12940
intro 12941
gen 12942
mp 12912 12922 12943
gen 12944
mp 12 12907 12945
intro 12946
+ 0 193
= 12948 193
imp 3 12949
all 12950
+ 0 0
= 12952 0
ind 3
add0 0
law 12955
mp 12953 12954 12956
+ 0 6
= 12958 1
s 2
s 12883
= 12961 193
refl 12960
law 12963
subst 12962 2 1 1125 12964
addS 0 1
law 12966
subst 12959 12960 193 12965 12967
intro 12968
gen 12969
mp 12951 12957 12970
mp 4 12947 12971"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n2) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n7) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n7 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n7 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((n7 = (n13 + n13)) → False)) → False) → (n10 = n12)) → (((((∀ n13 : Nat, ((n7 = (n13 + n13)) → False)) → False) → False) → (n10 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n1) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n1 + n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n1 + n12) = n7) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n1) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n1) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((∀ n7 : Nat, ((((((((∀ n8 : Nat, ((((Nat.succ n0) + n8) = n2) → False)) → False) → (n7 = 0)) → ((((∀ n8 : Nat, (((n2 + n8) = n0) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((∀ n11 : Nat, (((((n2 + n8) = n0) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n0) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n2) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, (∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n14) + n16) = n8) → False)) → False) → (((((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, ((((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n16 : Nat, ((n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))) → False)) → False) → False)) → False))))) → (((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n10 * n11) * n7) = n9) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → (n5 = n7)) → (((((∀ n8 : Nat, ((n2 = (n8 + n8)) → False)) → False) → False) → (n5 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = n1) → False)) → False) → (n6 = 0)) → ((((∀ n7 : Nat, (((n1 + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((∀ n10 : Nat, (((((n1 + n7) = n2) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n2) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n1) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n13 : Nat, (∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n13) + n15) = n7) → False)) → False) → (((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)) → False)) → False) → False)) → False) → ((((∀ n15 : Nat, ((((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) → False)) → False) → (((∀ n15 : Nat, ((n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))) → False)) → False) → False)) → False))))) → (((((∀ n13 : Nat, ((((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12))) → False)) → False) → (((∀ n13 : Nat, ((n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n9 * n10) * n6) = n8) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n4 = (n5 * n6)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + (n3 + n4))) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n2)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((∀ n12 : Nat, ((((((((∀ n13 : Nat, ((((Nat.succ n0) + n13) = n7) → False)) → False) → (n12 = 0)) → ((((∀ n13 : Nat, (((n7 + n13) = n0) → False)) → False) → ((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((((n7 + n13) = n0) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n0) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n7) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, (∀ n20 : Nat, (((∀ n21 : Nat, ((((Nat.succ n19) + n21) = n13) → False)) → False) → (((((∀ n21 : Nat, ((((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((∀ n21 : Nat, ((((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n21 : Nat, ((n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))) → False)) → False) → False)) → False))))) → (((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n15 * n16) * n12) = n14) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n13 : Nat, ((n7 = (n13 + n13)) → False)) → False) → (n10 = n12)) → (((((∀ n13 : Nat, ((n7 = (n13 + n13)) → False)) → False) → False) → (n10 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = n1) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n1 + n12) = n7) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n1 + n12) = n7) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n7) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n7) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n1) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n1) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n9 = (n10 * n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False)))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ n2) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n2) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n2)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n7)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n7 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n7 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (((∃ n13 : Nat, (n7 = (n13 + n13))) → (n10 = n12)) ∧ (((∃ n13 : Nat, (n7 = (n13 + n13))) → False) → (n10 = 0))))) ∧ ((((∃ n12 : Nat, (((Nat.succ n7) + n12) = n1)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n1 + n12) = n7)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n1 + n12) = n7) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n1)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n1) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, ((∃ n7 : Nat, ((((∃ n8 : Nat, (((Nat.succ n0) + n8) = n2)) → (n7 = 0)) ∧ ((∃ n8 : Nat, ((n2 + n8) = n0)) → (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (∃ n11 : Nat, (((n2 + n8) = n0) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n0)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n0) * n13))) + n9)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n2)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n10)))))))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ (Nat.succ 0)) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + (Nat.succ 0))))) ∧ ((∀ n14 : Nat, (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n14) + n16) = n8)) → (((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) → ((∃ n16 : Nat, (((Nat.succ ((Nat.succ n14) * n15)) + n16) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n16 : Nat, (n12 = ((n16 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + ((Nat.succ n14) * n15))))))))) ∧ ((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))))))) ∧ (((n10 * n11) * n7) = n9))))))))))) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → (n5 = n7)) ∧ (((∃ n8 : Nat, (n2 = (n8 + n8))) → False) → (n5 = 0))))) ∧ ((((∃ n7 : Nat, (((Nat.succ n2) + n7) = n1)) → (n6 = 0)) ∧ ((∃ n7 : Nat, ((n1 + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (∃ n10 : Nat, (((n1 + n7) = n2) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n2)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n8) + n13) = (Nat.succ ((Nat.succ n2) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n2) * n12))) + n8)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n1)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n9) + n13) = (Nat.succ ((Nat.succ n1) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n1) * n12))) + n9)))))))) ∧ ((∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ (Nat.succ 0)) + n13) = (Nat.succ ((Nat.succ 0) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ 0) * n12))) + (Nat.succ 0))))) ∧ ((∀ n13 : Nat, (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n13) + n15) = n7)) → (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n13) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ n13) * n12))) + n14)))) → ((∃ n15 : Nat, (((Nat.succ ((Nat.succ n13) * n14)) + n15) = (Nat.succ ((Nat.succ (Nat.succ n13)) * n12)))) ∧ (∃ n15 : Nat, (n11 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n13)) * n12))) + ((Nat.succ n13) * n14))))))))) ∧ ((∃ n13 : Nat, (((Nat.succ n10) + n13) = (Nat.succ ((Nat.succ n7) * n12)))) ∧ (∃ n13 : Nat, (n11 = ((n13 * (Nat.succ ((Nat.succ n7) * n12))) + n10)))))))) ∧ (((n9 * n10) * n6) = n8))))))))))) ∧ (n4 = (n5 * n6)))))) → (∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ (n3 + n4)) + n7) = (Nat.succ ((Nat.succ (Nat.succ n2)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n2)) * n6))) + (n3 + n4))))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n2))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, ((∃ n12 : Nat, ((((∃ n13 : Nat, (((Nat.succ n0) + n13) = n7)) → (n12 = 0)) ∧ ((∃ n13 : Nat, ((n7 + n13) = n0)) → (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (((n7 + n13) = n0) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n0)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n14) + n19) = (Nat.succ ((Nat.succ n0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n0) * n18))) + n14)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n7)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n15) + n19) = (Nat.succ ((Nat.succ n7) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n7) * n18))) + n15)))))))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ (Nat.succ 0)) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + (Nat.succ 0))))) ∧ ((∀ n19 : Nat, (∀ n20 : Nat, ((∃ n21 : Nat, (((Nat.succ n19) + n21) = n13)) → (((∃ n21 : Nat, (((Nat.succ n20) + n21) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) → ((∃ n21 : Nat, (((Nat.succ ((Nat.succ n19) * n20)) + n21) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n21 : Nat, (n17 = ((n21 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + ((Nat.succ n19) * n20))))))))) ∧ ((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ n13) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ n13) * n18))) + n16)))))))) ∧ (((n15 * n16) * n12) = n14))))))))))) ∧ (((∃ n13 : Nat, (n7 = (n13 + n13))) → (n10 = n12)) ∧ (((∃ n13 : Nat, (n7 = (n13 + n13))) → False) → (n10 = 0))))) ∧ ((((∃ n12 : Nat, (((Nat.succ n7) + n12) = n1)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n1 + n12) = n7)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n1 + n12) = n7) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n7)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n7) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n7) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n1)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n1) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n1) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ (n9 = (n10 * n11)))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9)))))))))))))))))))))) :=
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
