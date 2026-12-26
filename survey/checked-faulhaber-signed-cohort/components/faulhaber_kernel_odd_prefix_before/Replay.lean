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
  peanis_table% "v n1
v n0
+ 0 1
v n2
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
* 10 0
s 12
= 11 13
imp 14 5
all 15
imp 16 5
* 1 13
+ 18 9
= 3 19
imp 20 5
all 21
imp 22 5
imp 23 5
imp 17 24
imp 25 5
v n3
s 27
+ 28 1
v n4
s 30
* 31 0
s 32
= 29 33
imp 34 5
all 35
imp 36 5
* 1 33
+ 38 27
= 3 39
imp 40 5
all 41
imp 42 5
imp 43 5
imp 37 44
imp 45 5
s 0
+ 47 1
v n5
= 48 49
imp 50 5
all 51
imp 52 5
s 3
+ 54 1
* 28 30
s 56
= 55 57
imp 58 5
all 59
imp 60 5
* 1 57
+ 62 3
= 49 63
imp 64 5
all 65
imp 66 5
imp 67 5
imp 61 68
imp 69 5
v n12
s 71
+ 72 1
v n6
= 73 74
imp 75 5
all 76
imp 77 5
= 1 9
imp 78 79
+ 74 1
= 81 71
imp 82 5
all 83
imp 84 5
v n9
+ 86 27
v n15
= 87 88
s 10
+ 90 1
= 91 13
imp 92 5
all 93
imp 94 5
+ 18 10
= 3 96
imp 97 5
all 98
imp 99 5
imp 100 5
imp 95 101
imp 102 5
v n20
= 55 104
imp 105 5
all 106
imp 107 5
* 54 27
s 109
= 48 110
imp 111 5
all 112
imp 113 5
* 1 110
+ 115 0
= 30 116
imp 117 5
all 118
imp 119 5
imp 120 5
imp 114 121
imp 122 5
* 54 0
s 124
+ 125 1
s 54
* 127 27
s 128
= 126 129
imp 130 5
all 131
imp 132 5
* 1 129
+ 134 124
= 30 135
imp 136 5
all 137
imp 138 5
imp 139 5
imp 133 140
imp 141 5
imp 123 142
imp 108 143
all 144
all 145
s 49
+ 147 1
v n18
s 149
* 150 0
s 151
= 148 152
imp 153 5
all 154
imp 155 5
* 1 152
+ 157 49
= 3 158
imp 159 5
all 160
imp 161 5
imp 162 5
imp 156 163
imp 164 5
imp 165 5
imp 146 166
imp 167 5
imp 168 5
imp 103 169
imp 170 5
imp 171 5
all 172
imp 173 5
imp 174 5
all 175
imp 176 5
v n14
= 55 178
imp 179 5
all 180
imp 181 5
imp 182 143
all 183
all 184
+ 31 1
* 72 0
s 187
= 186 188
imp 189 5
all 190
imp 191 5
* 1 188
+ 193 30
= 3 194
imp 195 5
all 196
imp 197 5
imp 198 5
imp 192 199
imp 200 5
imp 201 5
imp 185 202
imp 203 5
imp 204 5
imp 103 205
imp 206 5
imp 207 5
all 208
imp 209 5
imp 210 5
all 211
imp 212 5
v n8
= 55 214
imp 215 5
all 216
imp 217 5
imp 218 143
all 219
all 220
s 74
* 222 0
s 223
= 29 224
imp 225 5
all 226
imp 227 5
* 1 224
+ 229 27
= 3 230
imp 231 5
all 232
imp 233 5
imp 234 5
imp 228 235
imp 236 5
imp 237 5
imp 221 238
imp 239 5
imp 240 5
imp 103 241
imp 242 5
imp 243 5
all 244
imp 245 5
imp 246 5
all 247
imp 248 5
* 0 1
* 250 30
= 251 3
imp 252 5
imp 249 253
imp 254 5
imp 255 5
imp 213 256
imp 257 5
imp 258 5
imp 177 259
imp 260 5
imp 261 5
imp 89 262
imp 263 5
imp 264 5
all 265
imp 266 5
imp 267 5
all 268
imp 269 5
imp 270 5
all 271
imp 272 5
imp 273 5
all 274
imp 275 5
imp 85 276
imp 277 5
imp 80 278
imp 279 5
+ 1 1
= 74 281
imp 282 5
all 283
imp 284 5
imp 285 5
= 3 1
imp 286 287
= 3 9
imp 285 289
imp 290 5
imp 288 291
imp 292 5
imp 293 5
imp 280 294
imp 295 5
imp 296 5
all 297
imp 298 5
v n10
= 148 300
imp 301 5
all 302
imp 303 5
imp 304 79
+ 300 1
= 306 49
imp 307 5
all 308
imp 309 5
v n13
+ 311 27
= 312 214
= 55 311
imp 314 5
all 315
imp 316 5
imp 317 143
all 318
all 319
v n11
s 321
* 322 0
s 323
= 148 324
imp 325 5
all 326
imp 327 5
* 1 324
+ 329 49
= 3 330
imp 331 5
all 332
imp 333 5
imp 334 5
imp 328 335
imp 336 5
imp 337 5
imp 320 338
imp 339 5
imp 340 5
imp 103 341
imp 342 5
imp 343 5
all 344
imp 345 5
imp 346 5
all 347
imp 348 5
= 55 149
imp 350 5
all 351
imp 352 5
imp 353 143
all 354
all 355
v n16
s 357
* 358 0
s 359
= 186 360
imp 361 5
all 362
imp 363 5
* 1 360
+ 365 30
= 3 366
imp 367 5
all 368
imp 369 5
imp 370 5
imp 364 371
imp 372 5
imp 373 5
imp 356 374
imp 375 5
imp 376 5
imp 103 377
imp 378 5
imp 379 5
all 380
imp 381 5
imp 382 5
all 383
imp 384 5
imp 385 256
imp 386 5
imp 387 5
imp 349 388
imp 389 5
imp 390 5
imp 313 391
imp 392 5
imp 393 5
all 394
imp 395 5
imp 396 5
all 397
imp 398 5
imp 399 5
all 400
imp 401 5
imp 402 5
all 403
imp 404 5
imp 310 405
imp 406 5
imp 305 407
imp 408 5
= 3 250
imp 410 5
imp 409 411
imp 412 5
imp 413 5
imp 299 414
imp 415 5
imp 416 5
all 417
imp 418 5
imp 419 5
all 420
imp 421 5
+ 3 0
s 423
+ 424 1
s 28
* 426 30
s 427
= 425 428
imp 429 5
all 430
imp 431 5
* 1 428
+ 433 423
= 49 434
imp 435 5
all 436
imp 437 5
imp 438 5
imp 432 439
imp 440 5
imp 441 5
imp 422 442
imp 443 5
imp 444 5
imp 70 445
imp 446 5
imp 447 5
all 448
imp 449 5
imp 450 5
all 451
imp 452 5
imp 53 453
all 454
imp 455 5
imp 46 456
imp 457 5
imp 458 5
imp 26 459
imp 460 5
imp 461 5
all 462
imp 463 5
imp 464 5
all 465
imp 466 5
imp 467 79
all 468
imp 8 469
all 470
all 471
all 472"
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
v n11
s 350
+ 351 1
v n6
= 352 353
imp 354 76
all 355
imp 356 76
imp 357 161
+ 353 1
= 359 350
imp 360 76
all 361
imp 362 76
v n9
+ 364 99
v n14
= 365 366
s 316
+ 368 1
= 369 319
imp 370 76
all 371
imp 372 76
+ 324 316
= 17 374
imp 375 76
all 376
imp 377 76
imp 378 76
imp 373 379
imp 380 76
v n19
= 147 382
imp 383 76
all 384
imp 385 76
* 146 5
s 387
+ 388 1
s 146
* 390 99
s 391
= 389 392
imp 393 76
all 394
imp 395 76
* 1 392
+ 397 387
= 114 398
imp 399 76
all 400
imp 401 76
imp 402 76
imp 396 403
imp 404 76
imp 267 405
imp 386 406
all 407
all 408
+ 201 1
v n17
s 411
* 412 5
s 413
= 410 414
imp 415 76
all 416
imp 417 76
* 1 414
+ 419 200
= 17 420
imp 421 76
all 422
imp 423 76
imp 424 76
imp 418 425
imp 426 76
imp 427 76
imp 409 428
imp 429 76
imp 430 76
imp 381 431
imp 432 76
imp 433 76
all 434
imp 435 76
imp 436 76
all 437
imp 438 76
= 147 366
imp 440 76
all 441
imp 442 76
imp 443 406
all 444
all 445
v n12
s 447
* 448 5
s 449
= 199 450
imp 451 76
all 452
imp 453 76
* 1 450
+ 455 114
= 17 456
imp 457 76
all 458
imp 459 76
imp 460 76
imp 454 461
imp 462 76
imp 463 76
imp 446 464
imp 465 76
imp 466 76
imp 381 467
imp 468 76
imp 469 76
all 470
imp 471 76
imp 472 76
all 473
imp 474 76
v n8
= 147 476
imp 477 76
all 478
imp 479 76
imp 480 406
all 481
all 482
s 353
* 484 5
s 485
= 333 486
imp 487 76
all 488
imp 489 76
* 1 486
+ 491 99
= 17 492
imp 493 76
all 494
imp 495 76
imp 496 76
imp 490 497
imp 498 76
imp 499 76
imp 483 500
imp 501 76
imp 502 76
imp 381 503
imp 504 76
imp 505 76
all 506
imp 507 76
imp 508 76
all 509
imp 510 76
* 52 114
= 512 17
imp 513 76
imp 511 514
imp 515 76
imp 516 76
imp 475 517
imp 518 76
imp 519 76
imp 439 520
imp 521 76
imp 522 76
imp 367 523
imp 524 76
imp 525 76
all 526
imp 527 76
imp 528 76
all 529
imp 530 76
imp 531 76
all 532
imp 533 76
imp 534 76
all 535
imp 536 76
imp 363 537
imp 538 76
imp 358 539
imp 540 76
+ 1 1
= 353 542
imp 543 76
all 544
imp 545 76
imp 546 76
= 17 1
imp 547 548
= 17 0
imp 546 550
imp 551 76
imp 549 552
imp 553 76
imp 554 76
imp 541 555
imp 556 76
imp 557 76
all 558
imp 559 76
= 410 364
imp 561 76
all 562
imp 563 76
imp 564 161
+ 364 1
= 566 200
imp 567 76
all 568
imp 569 76
+ 447 99
= 571 476
v n13
= 147 573
imp 574 76
all 575
imp 576 76
imp 577 406
all 578
all 579
* 351 5
s 581
= 410 582
imp 583 76
all 584
imp 585 76
* 1 582
+ 587 200
= 17 588
imp 589 76
all 590
imp 591 76
imp 592 76
imp 586 593
imp 594 76
imp 595 76
imp 580 596
imp 597 76
imp 598 76
imp 381 599
imp 600 76
imp 601 76
all 602
imp 603 76
imp 604 76
all 605
imp 606 76
= 147 411
imp 608 76
all 609
imp 610 76
imp 611 406
all 612
all 613
v n15
s 615
* 616 5
s 617
= 199 618
imp 619 76
all 620
imp 621 76
* 1 618
+ 623 114
= 17 624
imp 625 76
all 626
imp 627 76
imp 628 76
imp 622 629
imp 630 76
imp 631 76
imp 614 632
imp 633 76
imp 634 76
imp 381 635
imp 636 76
imp 637 76
all 638
imp 639 76
imp 640 76
all 641
imp 642 76
imp 643 517
imp 644 76
imp 645 76
imp 607 646
imp 647 76
imp 648 76
imp 572 649
imp 650 76
imp 651 76
all 652
imp 653 76
imp 654 76
all 655
imp 656 76
imp 657 76
all 658
imp 659 76
imp 660 76
all 661
imp 662 76
imp 570 663
imp 664 76
imp 565 665
imp 666 76
= 17 52
imp 668 76
imp 667 669
imp 670 76
imp 671 76
imp 560 672
imp 673 76
imp 674 76
all 675
imp 676 76
imp 677 76
all 678
imp 679 76
s 18
+ 681 1
s 221
* 683 114
s 684
= 682 685
imp 686 76
all 687
imp 688 76
* 1 685
+ 690 18
= 200 691
imp 692 76
all 693
imp 694 76
imp 695 76
imp 689 696
imp 697 76
imp 698 76
imp 680 699
imp 700 76
imp 701 76
imp 296 702
imp 703 76
imp 704 76
all 705
imp 706 76
imp 707 76
all 708
imp 709 76
imp 349 710
all 711
imp 712 76
imp 345 713
imp 714 76
imp 715 76
imp 332 716
imp 717 76
imp 718 76
all 719
imp 720 76
imp 721 76
all 722
imp 723 76
imp 724 161
all 725
all 726
all 727
s 198
* 729 5
s 730
= 333 731
imp 732 76
all 733
imp 734 76
* 1 731
+ 736 99
= 17 737
imp 738 76
all 739
imp 740 76
imp 741 76
imp 735 742
imp 743 76
= 7 201
imp 745 76
all 746
imp 747 76
+ 448 1
= 749 353
imp 750 76
all 751
imp 752 76
imp 753 161
= 359 447
imp 755 76
all 756
imp 757 76
= 365 615
v n20
= 147 760
imp 761 76
all 762
imp 763 76
imp 764 406
all 765
all 766
v n18
s 768
* 769 5
s 770
= 410 771
imp 772 76
all 773
imp 774 76
* 1 771
+ 776 200
= 17 777
imp 778 76
all 779
imp 780 76
imp 781 76
imp 775 782
imp 783 76
imp 784 76
imp 767 785
imp 786 76
imp 787 76
imp 381 788
imp 789 76
imp 790 76
all 791
imp 792 76
imp 793 76
all 794
imp 795 76
imp 796 520
imp 797 76
imp 798 76
imp 759 799
imp 800 76
imp 801 76
all 802
imp 803 76
imp 804 76
all 805
imp 806 76
imp 807 76
all 808
imp 809 76
imp 810 76
all 811
imp 812 76
imp 758 813
imp 814 76
imp 754 815
imp 816 76
imp 817 555
imp 818 76
imp 819 76
all 820
imp 821 76
v n10
= 410 823
imp 824 76
all 825
imp 826 76
imp 827 161
+ 823 1
= 829 200
imp 830 76
all 831
imp 832 76
+ 573 99
= 834 476
= 147 768
imp 836 76
all 837
imp 838 76
imp 839 406
all 840
all 841
v n16
s 843
* 844 5
s 845
= 199 846
imp 847 76
all 848
imp 849 76
* 1 846
+ 851 114
= 17 852
imp 853 76
all 854
imp 855 76
imp 856 76
imp 850 857
imp 858 76
imp 859 76
imp 842 860
imp 861 76
imp 862 76
imp 381 863
imp 864 76
imp 865 76
all 866
imp 867 76
imp 868 76
all 869
imp 870 76
imp 871 517
imp 872 76
imp 873 76
imp 607 874
imp 875 76
imp 876 76
imp 835 877
imp 878 76
imp 879 76
all 880
imp 881 76
imp 882 76
all 883
imp 884 76
imp 885 76
all 886
imp 887 76
imp 888 76
all 889
imp 890 76
imp 833 891
imp 892 76
imp 828 893
imp 894 76
imp 895 669
imp 896 76
imp 897 76
imp 822 898
imp 899 76
imp 900 76
all 901
imp 902 76
imp 903 76
all 904
imp 905 76
imp 906 699
imp 907 76
imp 908 76
imp 296 909
imp 910 76
imp 911 76
all 912
imp 913 76
imp 914 76
all 915
imp 916 76
imp 748 917
all 918
imp 919 76
imp 744 920
imp 921 76
imp 922 76
imp 332 923
imp 924 76
imp 925 76
all 926
imp 927 76
imp 928 76
all 929
imp 930 76
= 199 486
imp 932 76
all 933
imp 934 76
+ 491 114
= 17 936
imp 937 76
all 938
imp 939 76
imp 940 76
imp 935 941
imp 942 76
v n7
= 7 944
imp 945 76
all 946
imp 947 76
s 366
+ 949 1
= 950 353
imp 951 76
all 952
imp 953 76
imp 954 161
= 359 366
imp 956 76
all 957
imp 958 76
= 365 411
v n22
= 147 961
imp 962 76
all 963
imp 964 76
imp 965 406
all 966
all 967
s 760
* 969 5
s 970
= 410 971
imp 972 76
all 973
imp 974 76
* 1 971
+ 976 200
= 17 977
imp 978 76
all 979
imp 980 76
imp 981 76
imp 975 982
imp 983 76
imp 984 76
imp 968 985
imp 986 76
imp 987 76
imp 381 988
imp 989 76
imp 990 76
all 991
imp 992 76
imp 993 76
all 994
imp 995 76
imp 996 520
imp 997 76
imp 998 76
imp 960 999
imp 1000 76
imp 1001 76
all 1002
imp 1003 76
imp 1004 76
all 1005
imp 1006 76
imp 1007 76
all 1008
imp 1009 76
imp 1010 76
all 1011
imp 1012 76
imp 959 1013
imp 1014 76
imp 955 1015
imp 1016 76
imp 1017 555
imp 1018 76
imp 1019 76
all 1020
imp 1021 76
= 410 447
imp 1023 76
all 1024
imp 1025 76
imp 1026 161
+ 447 1
= 1028 200
imp 1029 76
all 1030
imp 1031 76
+ 615 99
= 1033 476
= 199 771
imp 1035 76
all 1036
imp 1037 76
+ 776 114
= 17 1039
imp 1040 76
all 1041
imp 1042 76
imp 1043 76
imp 1038 1044
imp 1045 76
imp 1046 76
imp 767 1047
imp 1048 76
imp 1049 76
imp 381 1050
imp 1051 76
imp 1052 76
all 1053
imp 1054 76
imp 1055 76
all 1056
imp 1057 76
imp 1058 517
imp 1059 76
imp 1060 76
imp 607 1061
imp 1062 76
imp 1063 76
imp 1034 1064
imp 1065 76
imp 1066 76
all 1067
imp 1068 76
imp 1069 76
all 1070
imp 1071 76
imp 1072 76
all 1073
imp 1074 76
imp 1075 76
all 1076
imp 1077 76
imp 1032 1078
imp 1079 76
imp 1027 1080
imp 1081 76
imp 1082 669
imp 1083 76
imp 1084 76
imp 1022 1085
imp 1086 76
imp 1087 76
all 1088
imp 1089 76
imp 1090 76
all 1091
imp 1092 76
imp 1093 699
imp 1094 76
imp 1095 76
imp 296 1096
imp 1097 76
imp 1098 76
all 1099
imp 1100 76
imp 1101 76
all 1102
imp 1103 76
imp 948 1104
all 1105
imp 1106 76
imp 943 1107
imp 1108 76
imp 1109 76
imp 332 1110
imp 1111 76
imp 1112 76
all 1113
imp 1114 76
imp 1115 76
all 1116
imp 1117 76
s 364
+ 1119 1
= 1120 944
imp 1121 76
all 1122
imp 1123 76
imp 1124 161
+ 944 1
= 1126 364
imp 1127 76
all 1128
imp 1129 76
+ 823 99
= 1131 447
= 410 618
imp 1133 76
all 1134
imp 1135 76
+ 623 200
= 17 1137
imp 1138 76
all 1139
imp 1140 76
imp 1141 76
imp 1136 1142
imp 1143 76
imp 1144 76
imp 614 1145
imp 1146 76
imp 1147 76
imp 381 1148
imp 1149 76
imp 1150 76
all 1151
imp 1152 76
imp 1153 76
all 1154
imp 1155 76
= 147 615
imp 1157 76
all 1158
imp 1159 76
imp 1160 406
all 1161
all 1162
s 573
* 1164 5
s 1165
= 199 1166
imp 1167 76
all 1168
imp 1169 76
* 1 1166
+ 1171 114
= 17 1172
imp 1173 76
all 1174
imp 1175 76
imp 1176 76
imp 1170 1177
imp 1178 76
imp 1179 76
imp 1163 1180
imp 1181 76
imp 1182 76
imp 381 1183
imp 1184 76
imp 1185 76
all 1186
imp 1187 76
imp 1188 76
all 1189
imp 1190 76
imp 1191 517
imp 1192 76
imp 1193 76
imp 1156 1194
imp 1195 76
imp 1196 76
imp 1132 1197
imp 1198 76
imp 1199 76
all 1200
imp 1201 76
imp 1202 76
all 1203
imp 1204 76
imp 1205 76
all 1206
imp 1207 76
imp 1208 76
all 1209
imp 1210 76
imp 1130 1211
imp 1212 76
imp 1125 1213
imp 1214 76
= 944 542
imp 1216 76
all 1217
imp 1218 76
imp 1219 76
imp 1220 548
imp 1219 550
imp 1222 76
imp 1221 1223
imp 1224 76
imp 1225 76
imp 1215 1226
imp 1227 76
imp 1228 76
all 1229
imp 1230 76
+ 484 1
= 1232 944
imp 1233 76
all 1234
imp 1235 76
imp 1236 161
= 1126 353
imp 1238 76
all 1239
imp 1240 76
= 1131 364
= 410 450
imp 1243 76
all 1244
imp 1245 76
+ 455 200
= 17 1247
imp 1248 76
all 1249
imp 1250 76
imp 1251 76
imp 1246 1252
imp 1253 76
imp 1254 76
imp 446 1255
imp 1256 76
imp 1257 76
imp 381 1258
imp 1259 76
imp 1260 76
all 1261
imp 1262 76
imp 1263 76
all 1264
imp 1265 76
imp 1266 1194
imp 1267 76
imp 1268 76
imp 1242 1269
imp 1270 76
imp 1271 76
all 1272
imp 1273 76
imp 1274 76
all 1275
imp 1276 76
imp 1277 76
all 1278
imp 1279 76
imp 1280 76
all 1281
imp 1282 76
imp 1241 1283
imp 1284 76
imp 1237 1285
imp 1286 76
imp 1287 669
imp 1288 76
imp 1289 76
imp 1231 1290
imp 1291 76
imp 1292 76
all 1293
imp 1294 76
imp 1295 76
all 1296
imp 1297 76
= 17 8
imp 1299 76
imp 1298 1300
imp 1301 76
imp 1302 76
imp 1118 1303
imp 1304 76
imp 1305 76
all 1306
imp 1307 76
imp 1308 76
all 1309
imp 1310 76
imp 931 1311
all 1312
all 1313
all 1314
all 1315
= 333 17
imp 1317 76
all 1318
imp 1319 76
imp 1320 161
= 25 99
imp 1322 76
all 1323
imp 1324 76
+ 200 99
= 1326 353
= 147 350
imp 1328 76
all 1329
imp 1330 76
imp 1331 406
all 1332
all 1333
* 1119 5
s 1335
= 410 1336
imp 1337 76
all 1338
imp 1339 76
* 1 1336
+ 1341 200
= 17 1342
imp 1343 76
all 1344
imp 1345 76
imp 1346 76
imp 1340 1347
imp 1348 76
imp 1349 76
imp 1334 1350
imp 1351 76
imp 1352 76
imp 381 1353
imp 1354 76
imp 1355 76
all 1356
imp 1357 76
imp 1358 76
all 1359
imp 1360 76
= 147 823
imp 1362 76
all 1363
imp 1364 76
imp 1365 406
all 1366
all 1367
s 476
* 1369 5
s 1370
= 199 1371
imp 1372 76
all 1373
imp 1374 76
* 1 1371
+ 1376 114
= 17 1377
imp 1378 76
all 1379
imp 1380 76
imp 1381 76
imp 1375 1382
imp 1383 76
imp 1384 76
imp 1368 1385
imp 1386 76
imp 1387 76
imp 381 1388
imp 1389 76
imp 1390 76
all 1391
imp 1392 76
imp 1393 76
all 1394
imp 1395 76
imp 1396 517
imp 1397 76
imp 1398 76
imp 1361 1399
imp 1400 76
imp 1401 76
imp 1327 1402
imp 1403 76
imp 1404 76
all 1405
imp 1406 76
imp 1407 76
all 1408
imp 1409 76
imp 1410 76
all 1411
imp 1412 76
imp 1413 76
all 1414
imp 1415 76
imp 1325 1416
imp 1417 76
imp 1321 1418
imp 1419 76
imp 1420 161
imp 1320 1421
all 1422
all 1423
all 1424
= 147 99
imp 1426 76
all 1427
imp 1428 76
s 944
+ 1430 1
= 1431 200
imp 1432 76
all 1433
imp 1434 76
imp 1435 161
+ 200 1
= 1437 944
imp 1438 76
all 1439
imp 1440 76
+ 476 99
= 1442 823
= 410 1166
imp 1444 76
all 1445
imp 1446 76
+ 1171 200
= 17 1448
imp 1449 76
all 1450
imp 1451 76
imp 1452 76
imp 1447 1453
imp 1454 76
imp 1455 76
imp 1163 1456
imp 1457 76
imp 1458 76
imp 381 1459
imp 1460 76
imp 1461 76
all 1462
imp 1463 76
imp 1464 76
all 1465
imp 1466 76
= 199 582
imp 1468 76
all 1469
imp 1470 76
+ 587 114
= 17 1472
imp 1473 76
all 1474
imp 1475 76
imp 1476 76
imp 1471 1477
imp 1478 76
imp 1479 76
imp 580 1480
imp 1481 76
imp 1482 76
imp 381 1483
imp 1484 76
imp 1485 76
all 1486
imp 1487 76
imp 1488 76
all 1489
imp 1490 76
imp 1491 517
imp 1492 76
imp 1493 76
imp 1467 1494
imp 1495 76
imp 1496 76
imp 1443 1497
imp 1498 76
imp 1499 76
all 1500
imp 1501 76
imp 1502 76
all 1503
imp 1504 76
imp 1505 76
all 1506
imp 1507 76
imp 1508 76
all 1509
imp 1510 76
imp 1441 1511
imp 1512 76
imp 1436 1513
imp 1514 76
= 200 542
imp 1516 76
all 1517
imp 1518 76
imp 1519 76
imp 1520 548
imp 1519 550
imp 1522 76
imp 1521 1523
imp 1524 76
imp 1525 76
imp 1515 1526
imp 1527 76
imp 1528 76
all 1529
imp 1530 76
= 199 200
imp 1532 76
all 1533
imp 1534 76
imp 1535 161
= 1437 114
imp 1537 76
all 1538
imp 1539 76
= 1442 944
= 147 447
imp 1542 76
all 1543
imp 1544 76
imp 1545 406
all 1546
all 1547
s 823
* 1549 5
s 1550
= 410 1551
imp 1552 76
all 1553
imp 1554 76
* 1 1551
+ 1556 200
= 17 1557
imp 1558 76
all 1559
imp 1560 76
imp 1561 76
imp 1555 1562
imp 1563 76
imp 1564 76
imp 1548 1565
imp 1566 76
imp 1567 76
imp 381 1568
imp 1569 76
imp 1570 76
all 1571
imp 1572 76
imp 1573 76
all 1574
imp 1575 76
imp 1576 1494
imp 1577 76
imp 1578 76
imp 1541 1579
imp 1580 76
imp 1581 76
all 1582
imp 1583 76
imp 1584 76
all 1585
imp 1586 76
imp 1587 76
all 1588
imp 1589 76
imp 1590 76
all 1591
imp 1592 76
imp 1540 1593
imp 1594 76
imp 1536 1595
imp 1596 76
imp 1597 669
imp 1598 76
imp 1599 76
imp 1531 1600
imp 1601 76
imp 1602 76
all 1603
imp 1604 76
imp 1605 76
all 1606
imp 1607 76
imp 1608 161
imp 1429 1609
all 1610
all 1611
all 1612
all 1613
s 206
= 333 1615
imp 1616 76
all 1617
imp 1618 76
* 1 1615
+ 1620 99
= 17 1621
imp 1622 76
all 1623
imp 1624 76
imp 1625 76
imp 1619 1626
imp 1627 76
= 7 200
imp 1629 76
all 1630
imp 1631 76
imp 1632 917
all 1633
imp 1634 76
imp 1628 1635
imp 1636 76
imp 1637 76
imp 332 1638
imp 1639 76
imp 1640 76
all 1641
imp 1642 76
imp 1643 76
all 1644
imp 1645 76
imp 1646 161
all 1647
imp 174 1648
imp 931 161
all 1650
imp 194 1651
imp 1649 1652
all 1653
imp 84 726
ind 1649
imp 349 917
all 1657
imp 1658 76
imp 345 1659
imp 1660 76
imp 1661 76
imp 332 1662
imp 1663 76
imp 1664 76
all 1665
imp 1666 76
imp 1667 76
all 1668
imp 1669 76
imp 1670 161
+ 1164 1
= 1672 353
imp 1673 76
all 1674
imp 1675 76
imp 1676 161
= 359 573
imp 1678 76
all 1679
imp 1680 76
= 365 843
v n21
= 147 1683
imp 1684 76
all 1685
imp 1686 76
imp 1687 406
all 1688
all 1689
s 382
* 1691 5
s 1692
= 410 1693
imp 1694 76
all 1695
imp 1696 76
* 1 1693
+ 1698 200
= 17 1699
imp 1700 76
all 1701
imp 1702 76
imp 1703 76
imp 1697 1704
imp 1705 76
imp 1706 76
imp 1690 1707
imp 1708 76
imp 1709 76
imp 381 1710
imp 1711 76
imp 1712 76
all 1713
imp 1714 76
imp 1715 76
all 1716
imp 1717 76
imp 1718 520
imp 1719 76
imp 1720 76
imp 1682 1721
imp 1722 76
imp 1723 76
all 1724
imp 1725 76
imp 1726 76
all 1727
imp 1728 76
imp 1729 76
all 1730
imp 1731 76
imp 1732 76
all 1733
imp 1734 76
imp 1681 1735
imp 1736 76
imp 1677 1737
imp 1738 76
imp 1739 555
imp 1740 76
imp 1741 76
all 1742
imp 1743 76
imp 1744 672
imp 1745 76
imp 1746 76
all 1747
imp 1748 76
imp 1749 76
all 1750
imp 1751 76
imp 1752 699
imp 1753 76
imp 1754 76
imp 296 1755
imp 1756 76
imp 1757 76
all 1758
imp 1759 76
imp 1760 76
all 1761
imp 1762 76
imp 349 1763
all 1764
imp 1765 76
imp 345 1766
imp 1767 76
imp 1768 76
imp 332 1769
imp 1770 76
imp 1771 76
all 1772
imp 1773 76
imp 1774 76
all 1775
imp 1776 76
imp 1777 161
all 1778
hyp
spec 727 17 1780
spec 1779 5 1781
spec 1671 1 1782
mp 724 1783 1780
intro 1784
gen 1785
intro 1786
mp 1655 1656 1787
s 201
* 1789 5
s 1790
= 333 1791
imp 1792 76
all 1793
imp 1794 76
* 1 1791
+ 1796 99
= 17 1797
imp 1798 76
all 1799
imp 1800 76
imp 1801 76
imp 1795 1802
imp 1803 76
= 7 484
imp 1805 76
all 1806
imp 1807 76
= 410 350
imp 1809 76
all 1810
imp 1811 76
imp 1812 161
+ 350 1
= 1814 200
imp 1815 76
all 1816
imp 1817 76
+ 366 99
= 1819 476
= 199 414
imp 1821 76
all 1822
imp 1823 76
+ 419 114
= 17 1825
imp 1826 76
all 1827
imp 1828 76
imp 1829 76
imp 1824 1830
imp 1831 76
imp 1832 76
imp 409 1833
imp 1834 76
imp 1835 76
imp 381 1836
imp 1837 76
imp 1838 76
all 1839
imp 1840 76
imp 1841 76
all 1842
imp 1843 76
imp 1844 517
imp 1845 76
imp 1846 76
imp 607 1847
imp 1848 76
imp 1849 76
imp 1820 1850
imp 1851 76
imp 1852 76
all 1853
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
imp 1818 1864
imp 1865 76
imp 1813 1866
imp 1867 76
imp 1868 669
imp 1869 76
imp 1870 76
imp 1744 1871
imp 1872 76
imp 1873 76
all 1874
imp 1875 76
imp 1876 76
all 1877
imp 1878 76
imp 1879 699
imp 1880 76
imp 1881 76
imp 296 1882
imp 1883 76
imp 1884 76
all 1885
imp 1886 76
imp 1887 76
all 1888
imp 1889 76
imp 1808 1890
all 1891
imp 1892 76
imp 1804 1893
imp 1894 76
imp 1895 76
imp 332 1896
imp 1897 76
imp 1898 76
all 1899
imp 1900 76
imp 1901 76
all 1902
imp 1903 76
* 1430 5
s 1905
= 199 1906
imp 1907 76
all 1908
imp 1909 76
* 1 1906
+ 1911 114
= 17 1912
imp 1913 76
all 1914
imp 1915 76
imp 1916 76
imp 1910 1917
imp 1918 76
= 7 476
imp 1920 76
all 1921
imp 1922 76
+ 616 1
= 1924 353
imp 1925 76
all 1926
imp 1927 76
imp 1928 161
= 359 615
imp 1930 76
all 1931
imp 1932 76
= 365 768
v n23
= 147 1935
imp 1936 76
all 1937
imp 1938 76
imp 1939 406
all 1940
all 1941
s 1683
* 1943 5
s 1944
= 410 1945
imp 1946 76
all 1947
imp 1948 76
* 1 1945
+ 1950 200
= 17 1951
imp 1952 76
all 1953
imp 1954 76
imp 1955 76
imp 1949 1956
imp 1957 76
imp 1958 76
imp 1942 1959
imp 1960 76
imp 1961 76
imp 381 1962
imp 1963 76
imp 1964 76
all 1965
imp 1966 76
imp 1967 76
all 1968
imp 1969 76
imp 1970 520
imp 1971 76
imp 1972 76
imp 1934 1973
imp 1974 76
imp 1975 76
all 1976
imp 1977 76
imp 1978 76
all 1979
imp 1980 76
imp 1981 76
all 1982
imp 1983 76
imp 1984 76
all 1985
imp 1986 76
imp 1933 1987
imp 1988 76
imp 1929 1989
imp 1990 76
imp 1991 555
imp 1992 76
imp 1993 76
all 1994
imp 1995 76
= 410 573
imp 1997 76
all 1998
imp 1999 76
imp 2000 161
+ 573 1
= 2002 200
imp 2003 76
all 2004
imp 2005 76
+ 843 99
= 2007 476
= 199 1693
imp 2009 76
all 2010
imp 2011 76
+ 1698 114
= 17 2013
imp 2014 76
all 2015
imp 2016 76
imp 2017 76
imp 2012 2018
imp 2019 76
imp 2020 76
imp 1690 2021
imp 2022 76
imp 2023 76
imp 381 2024
imp 2025 76
imp 2026 76
all 2027
imp 2028 76
imp 2029 76
all 2030
imp 2031 76
imp 2032 517
imp 2033 76
imp 2034 76
imp 607 2035
imp 2036 76
imp 2037 76
imp 2008 2038
imp 2039 76
imp 2040 76
all 2041
imp 2042 76
imp 2043 76
all 2044
imp 2045 76
imp 2046 76
all 2047
imp 2048 76
imp 2049 76
all 2050
imp 2051 76
imp 2006 2052
imp 2053 76
imp 2001 2054
imp 2055 76
imp 2056 669
imp 2057 76
imp 2058 76
imp 1996 2059
imp 2060 76
imp 2061 76
all 2062
imp 2063 76
imp 2064 76
all 2065
imp 2066 76
imp 2067 699
imp 2068 76
imp 2069 76
imp 296 2070
imp 2071 76
imp 2072 76
all 2073
imp 2074 76
imp 2075 76
all 2076
imp 2077 76
imp 1923 2078
all 2079
imp 2080 76
imp 1919 2081
imp 2082 76
imp 2083 76
imp 332 2084
imp 2085 76
imp 2086 76
all 2087
imp 2088 76
imp 2089 76
all 2090
imp 2091 76
+ 1549 1
= 2093 476
imp 2094 76
all 2095
imp 2096 76
imp 2097 161
+ 476 1
= 2099 823
imp 2100 76
all 2101
imp 2102 76
+ 350 99
= 2104 573
= 410 846
imp 2106 76
all 2107
imp 2108 76
+ 851 200
= 17 2110
imp 2111 76
all 2112
imp 2113 76
imp 2114 76
imp 2109 2115
imp 2116 76
imp 2117 76
imp 842 2118
imp 2119 76
imp 2120 76
imp 381 2121
imp 2122 76
imp 2123 76
all 2124
imp 2125 76
imp 2126 76
all 2127
imp 2128 76
= 147 843
imp 2130 76
all 2131
imp 2132 76
imp 2133 406
all 2134
all 2135
* 949 5
s 2137
= 199 2138
imp 2139 76
all 2140
imp 2141 76
* 1 2138
+ 2143 114
= 17 2144
imp 2145 76
all 2146
imp 2147 76
imp 2148 76
imp 2142 2149
imp 2150 76
imp 2151 76
imp 2136 2152
imp 2153 76
imp 2154 76
imp 381 2155
imp 2156 76
imp 2157 76
all 2158
imp 2159 76
imp 2160 76
all 2161
imp 2162 76
imp 2163 517
imp 2164 76
imp 2165 76
imp 2129 2166
imp 2167 76
imp 2168 76
imp 2105 2169
imp 2170 76
imp 2171 76
all 2172
imp 2173 76
imp 2174 76
all 2175
imp 2176 76
imp 2177 76
all 2178
imp 2179 76
imp 2180 76
all 2181
imp 2182 76
imp 2103 2183
imp 2184 76
imp 2098 2185
imp 2186 76
= 476 542
imp 2188 76
all 2189
imp 2190 76
imp 2191 76
imp 2192 548
imp 2191 550
imp 2194 76
imp 2193 2195
imp 2196 76
imp 2197 76
imp 2187 2198
imp 2199 76
imp 2200 76
all 2201
imp 2202 76
= 1431 476
imp 2204 76
all 2205
imp 2206 76
imp 2207 161
= 2099 944
imp 2209 76
all 2210
imp 2211 76
= 2104 823
imp 1467 2166
imp 2214 76
imp 2215 76
imp 2213 2216
imp 2217 76
imp 2218 76
all 2219
imp 2220 76
imp 2221 76
all 2222
imp 2223 76
imp 2224 76
all 2225
imp 2226 76
imp 2227 76
all 2228
imp 2229 76
imp 2212 2230
imp 2231 76
imp 2208 2232
imp 2233 76
imp 2234 669
imp 2235 76
imp 2236 76
imp 2203 2237
imp 2238 76
imp 2239 76
all 2240
imp 2241 76
imp 2242 76
all 2243
imp 2244 76
imp 2245 1300
imp 2246 76
imp 2247 76
imp 2092 2248
imp 2249 76
imp 2250 76
all 2251
imp 2252 76
imp 2253 76
all 2254
imp 2255 76
imp 1904 2256
imp 748 1104
all 2258
imp 2259 76
imp 744 2260
imp 2261 76
imp 2262 76
imp 332 2263
imp 2264 76
imp 2265 76
all 2266
imp 2267 76
imp 2268 76
all 2269
imp 2270 76
+ 844 1
= 2272 353
imp 2273 76
all 2274
imp 2275 76
imp 2276 161
= 359 843
imp 2278 76
all 2279
imp 2280 76
= 365 382
v n24
= 147 2283
imp 2284 76
all 2285
imp 2286 76
imp 2287 406
all 2288
all 2289
s 961
* 2291 5
s 2292
= 410 2293
imp 2294 76
all 2295
imp 2296 76
* 1 2293
+ 2298 200
= 17 2299
imp 2300 76
all 2301
imp 2302 76
imp 2303 76
imp 2297 2304
imp 2305 76
imp 2306 76
imp 2290 2307
imp 2308 76
imp 2309 76
imp 381 2310
imp 2311 76
imp 2312 76
all 2313
imp 2314 76
imp 2315 76
all 2316
imp 2317 76
imp 2318 520
imp 2319 76
imp 2320 76
imp 2282 2321
imp 2322 76
imp 2323 76
all 2324
imp 2325 76
imp 2326 76
all 2327
imp 2328 76
imp 2329 76
all 2330
imp 2331 76
imp 2332 76
all 2333
imp 2334 76
imp 2281 2335
imp 2336 76
imp 2277 2337
imp 2338 76
imp 2339 555
imp 2340 76
imp 2341 76
all 2342
imp 2343 76
= 410 366
imp 2345 76
all 2346
imp 2347 76
imp 2348 161
+ 366 1
= 2350 200
imp 2351 76
all 2352
imp 2353 76
+ 411 99
= 2355 476
= 199 971
imp 2357 76
all 2358
imp 2359 76
+ 976 114
= 17 2361
imp 2362 76
all 2363
imp 2364 76
imp 2365 76
imp 2360 2366
imp 2367 76
imp 2368 76
imp 968 2369
imp 2370 76
imp 2371 76
imp 381 2372
imp 2373 76
imp 2374 76
all 2375
imp 2376 76
imp 2377 76
all 2378
imp 2379 76
imp 2380 517
imp 2381 76
imp 2382 76
imp 607 2383
imp 2384 76
imp 2385 76
imp 2356 2386
imp 2387 76
imp 2388 76
all 2389
imp 2390 76
imp 2391 76
all 2392
imp 2393 76
imp 2394 76
all 2395
imp 2396 76
imp 2397 76
all 2398
imp 2399 76
imp 2354 2400
imp 2401 76
imp 2349 2402
imp 2403 76
imp 2404 669
imp 2405 76
imp 2406 76
imp 2344 2407
imp 2408 76
imp 2409 76
all 2410
imp 2411 76
imp 2412 76
all 2413
imp 2414 76
imp 2415 699
imp 2416 76
imp 2417 76
imp 296 2418
imp 2419 76
imp 2420 76
all 2421
imp 2422 76
imp 2423 76
all 2424
imp 2425 76
imp 948 2426
all 2427
imp 2428 76
imp 943 2429
imp 2430 76
imp 2431 76
imp 332 2432
imp 2433 76
imp 2434 76
all 2435
imp 2436 76
imp 2437 76
all 2438
imp 2439 76
= 352 944
imp 2441 76
all 2442
imp 2443 76
imp 2444 161
= 1126 350
imp 2446 76
all 2447
imp 2448 76
= 1131 366
imp 439 1194
imp 2451 76
imp 2452 76
imp 2450 2453
imp 2454 76
imp 2455 76
all 2456
imp 2457 76
imp 2458 76
all 2459
imp 2460 76
imp 2461 76
all 2462
imp 2463 76
imp 2464 76
all 2465
imp 2466 76
imp 2449 2467
imp 2468 76
imp 2445 2469
imp 2470 76
imp 2471 1226
imp 2472 76
imp 2473 76
all 2474
imp 2475 76
= 1232 364
imp 2477 76
all 2478
imp 2479 76
imp 2480 161
= 566 353
imp 2482 76
all 2483
imp 2484 76
= 571 364
imp 1266 646
imp 2487 76
imp 2488 76
imp 2486 2489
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
imp 2485 2503
imp 2504 76
imp 2481 2505
imp 2506 76
imp 2507 669
imp 2508 76
imp 2509 76
imp 2476 2510
imp 2511 76
imp 2512 76
all 2513
imp 2514 76
imp 2515 76
all 2516
imp 2517 76
imp 2518 1300
imp 2519 76
imp 2520 76
imp 2440 2521
imp 2522 76
imp 2523 76
all 2524
imp 2525 76
imp 2526 76
all 2527
imp 2528 76
imp 2271 2529
all 2530
imp 1996 898
imp 2532 76
imp 2533 76
all 2534
imp 2535 76
imp 2536 76
all 2537
imp 2538 76
imp 2539 699
imp 2540 76
imp 2541 76
imp 296 2542
imp 2543 76
imp 2544 76
all 2545
imp 2546 76
imp 2547 76
all 2548
imp 2549 76
imp 748 2550
all 2551
imp 2552 76
imp 744 2553
imp 2554 76
imp 2555 76
imp 332 2556
imp 2557 76
imp 2558 76
all 2559
imp 2560 76
imp 2561 76
all 2562
imp 2563 76
+ 412 1
= 2565 353
imp 2566 76
all 2567
imp 2568 76
imp 2569 161
= 359 411
imp 2571 76
all 2572
imp 2573 76
= 365 760
v n25
= 147 2576
imp 2577 76
all 2578
imp 2579 76
imp 2580 406
all 2581
all 2582
s 1935
* 2584 5
s 2585
= 410 2586
imp 2587 76
all 2588
imp 2589 76
* 1 2586
+ 2591 200
= 17 2592
imp 2593 76
all 2594
imp 2595 76
imp 2596 76
imp 2590 2597
imp 2598 76
imp 2599 76
imp 2583 2600
imp 2601 76
imp 2602 76
imp 381 2603
imp 2604 76
imp 2605 76
all 2606
imp 2607 76
imp 2608 76
all 2609
imp 2610 76
imp 2611 520
imp 2612 76
imp 2613 76
imp 2575 2614
imp 2615 76
imp 2616 76
all 2617
imp 2618 76
imp 2619 76
all 2620
imp 2621 76
imp 2622 76
all 2623
imp 2624 76
imp 2625 76
all 2626
imp 2627 76
imp 2574 2628
imp 2629 76
imp 2570 2630
imp 2631 76
imp 2632 555
imp 2633 76
imp 2634 76
all 2635
imp 2636 76
imp 2637 1085
imp 2638 76
imp 2639 76
all 2640
imp 2641 76
imp 2642 76
all 2643
imp 2644 76
imp 2645 699
imp 2646 76
imp 2647 76
imp 296 2648
imp 2649 76
imp 2650 76
all 2651
imp 2652 76
imp 2653 76
all 2654
imp 2655 76
imp 948 2656
all 2657
imp 2658 76
imp 943 2659
imp 2660 76
imp 2661 76
imp 332 2662
imp 2663 76
imp 2664 76
all 2665
imp 2666 76
imp 2667 76
all 2668
imp 2669 76
= 749 944
imp 2671 76
all 2672
imp 2673 76
imp 2674 161
= 1126 447
imp 2676 76
all 2677
imp 2678 76
= 1131 615
imp 796 1194
imp 2681 76
imp 2682 76
imp 2680 2683
imp 2684 76
imp 2685 76
all 2686
imp 2687 76
imp 2688 76
all 2689
imp 2690 76
imp 2691 76
all 2692
imp 2693 76
imp 2694 76
all 2695
imp 2696 76
imp 2679 2697
imp 2698 76
imp 2675 2699
imp 2700 76
imp 2701 1226
imp 2702 76
imp 2703 76
all 2704
imp 2705 76
imp 2706 1290
imp 2707 76
imp 2708 76
all 2709
imp 2710 76
imp 2711 76
all 2712
imp 2713 76
imp 2714 1300
imp 2715 76
imp 2716 76
imp 2670 2717
imp 2718 76
imp 2719 76
all 2720
imp 2721 76
imp 2722 76
all 2723
imp 2724 76
imp 2564 2725
all 2726
all 2727
spec 1315 99 1780
spec 2728 17 2729
spec 2531 5 2730
spec 2257 1 2731
mp 931 2732 1780
= 5 0
= 99 1
= 13 0
= 1 17
= 333 1906
imp 2738 76
all 2739
imp 2740 76
+ 1911 99
= 17 2742
imp 2743 76
all 2744
imp 2745 76
imp 2746 76
imp 2741 2747
imp 2748 76
imp 2749 2081
imp 2750 76
imp 2751 76
imp 332 2752
imp 2753 76
imp 2754 76
all 2755
imp 2756 76
imp 2757 76
all 2758
imp 2759 76
imp 2760 161
= 115 200
imp 2762 76
all 2763
imp 2764 76
= 115 198
imp 2766 76
all 2767
imp 2768 76
= 1437 201
imp 2770 76
all 2771
imp 2772 76
= 410 5
imp 2774 76
all 2775
imp 2776 76
= 1437 5
imp 2778 76
all 2779
imp 2780 76
imp 2777 2781
imp 2773 2782
= 359 17
imp 2784 76
all 2785
imp 2786 76
= 359 5
imp 2788 76
all 2789
imp 2790 76
imp 95 2791
imp 2787 2792
all 2793
spec 112 99 1780
spec 2794 221 2795
spec 2783 114 2796
spec 89 99 1780
mp 2769 2797 2798
mp 1535 2799 1780
mp 2765 1780 2800
spec 2761 5 2801
mp 1118 2802 1780
refl 5
law 2804
subst 2737 5 0 2803 2805
= 2 0
= 1 5
= 410 353
imp 2809 76
all 2810
imp 2811 76
imp 2245 161
imp 2812 2813
= 147 944
imp 2815 76
all 2816
imp 2817 76
= 352 200
imp 2819 76
all 2820
imp 2821 76
imp 2822 161
= 1437 350
imp 2824 76
all 2825
imp 2826 76
= 1442 366
imp 439 1494
imp 2829 76
imp 2830 76
imp 2828 2831
imp 2832 76
imp 2833 76
all 2834
imp 2835 76
imp 2836 76
all 2837
imp 2838 76
imp 2839 76
all 2840
imp 2841 76
imp 2842 76
all 2843
imp 2844 76
imp 2827 2845
imp 2846 76
imp 2823 2847
imp 2848 76
imp 2849 1526
imp 2850 76
imp 2851 76
all 2852
imp 2853 76
= 199 364
imp 2855 76
all 2856
imp 2857 76
imp 2858 161
= 566 114
imp 2860 76
all 2861
imp 2862 76
= 571 944
imp 1576 646
imp 2865 76
imp 2866 76
imp 2864 2867
imp 2868 76
imp 2869 76
all 2870
imp 2871 76
imp 2872 76
all 2873
imp 2874 76
imp 2875 76
all 2876
imp 2877 76
imp 2878 76
all 2879
imp 2880 76
imp 2863 2881
imp 2882 76
imp 2859 2883
imp 2884 76
imp 2885 669
imp 2886 76
imp 2887 76
imp 2854 2888
imp 2889 76
imp 2890 76
all 2891
imp 2892 76
imp 2893 76
all 2894
imp 2895 76
imp 2896 161
imp 2818 2897
all 2898
= 749 200
imp 2900 76
all 2901
imp 2902 76
imp 2903 161
= 1437 447
imp 2905 76
all 2906
imp 2907 76
= 1442 615
imp 796 1494
imp 2910 76
imp 2911 76
imp 2909 2912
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
imp 2923 76
all 2924
imp 2925 76
imp 2908 2926
imp 2927 76
imp 2904 2928
imp 2929 76
imp 2930 1526
imp 2931 76
imp 2932 76
all 2933
imp 2934 76
imp 2935 1600
imp 2936 76
imp 2937 76
all 2938
imp 2939 76
imp 2940 76
all 2941
imp 2942 76
imp 2943 161
imp 1429 2944
all 2945
all 2946
spec 1613 200 1780
spec 2947 114 2948
spec 2899 99 2949
spec 2814 1 2950
mp 1535 2951 1780
mp 1298 2952 1780
refl 1
law 2954
subst 2808 1 0 2953 2955
add0 0
law 2957
subst 2807 0 1 2956 2958
subst 2736 0 5 2806 2959
subst 2735 8 0 2960 1780
intro 2961
mp 1299 1780 1780
intro 2963
intro 2964
mp 1301 1780 2965
intro 2966
dne 2967
mp 1299 2962 2968
intro 2969
mp 1298 1780 1780
intro 2971
intro 2972
mp 1301 1780 2973
intro 2974
dne 2975
mp 1298 2970 2976
intro 2977
mp 1302 1780 1780
intro 2979
intro 2980
mp 1304 1780 2981
intro 2982
dne 2983
mp 1302 2978 2984
intro 2985
mp 1118 1780 1780
intro 2987
intro 2988
mp 1304 1780 2989
intro 2990
dne 2991
mp 1118 2986 2992
intro 2993
mp 1305 2994 1780
mp 550 1780 2995
intro 2996
gen 2997
mp 1307 1780 2998
intro 2999
dne 3000
mp 2734 1780 3001
intro 3002
gen 3003
mp 1310 2733 3004
intro 3005
dne 3006
intro 3007
gen 3008
intro 3009
intro 3010
gen 3011
mp 1654 1788 3012
gen 3013
gen 3014
intro 3015
= 63 0
imp 2812 161
= 359 200
imp 3019 76
all 3020
imp 3021 76
= 365 476
imp 607 520
imp 3024 76
imp 3025 76
imp 3023 3026
imp 3027 76
imp 3028 76
all 3029
imp 3030 76
imp 3031 76
all 3032
imp 3033 76
imp 3034 76
all 3035
imp 3036 76
imp 3037 76
all 3038
imp 3039 76
imp 3022 3040
imp 3041 76
imp 3018 3042
imp 3043 76
imp 3044 161
imp 2812 3045
= 1232 17
imp 3047 76
all 3048
imp 3049 76
imp 3050 161
= 25 353
imp 3052 76
all 3053
imp 3054 76
= 1326 364
imp 1266 1399
imp 3057 76
imp 3058 76
imp 3056 3059
imp 3060 76
imp 3061 76
all 3062
imp 3063 76
imp 3064 76
all 3065
imp 3066 76
imp 3067 76
all 3068
imp 3069 76
imp 3070 76
all 3071
imp 3072 76
imp 3055 3073
imp 3074 76
imp 3051 3075
imp 3076 76
imp 3077 161
imp 3050 3078
all 3079
spec 1424 99 1780
spec 3080 114 3081
spec 3046 1 3082
mp 1535 3083 1780
mp 1597 3084 1780
subst 2808 1 0 3085 2955
mul0 5
law 3087
subst 3017 0 1 3086 3088
subst 2735 52 0 3089 1780
intro 3090
mp 668 1780 1780
intro 3092
intro 3093
mp 1598 1780 3094
intro 3095
dne 3096
mp 668 3091 3097
intro 3098
mp 1597 1780 1780
intro 3100
intro 3101
mp 1598 1780 3102
intro 3103
dne 3104
mp 1597 3099 3105
intro 3106
mp 1599 1780 1780
intro 3108
intro 3109
mp 1601 1780 3110
intro 3111
dne 3112
mp 1599 3107 3113
intro 3114
mp 1531 1780 1780
intro 3116
intro 3117
mp 1601 1780 3118
intro 3119
dne 3120
mp 1531 3115 3121
intro 3122
mp 1602 3123 1780
mp 550 1780 3124
intro 3125
gen 3126
mp 1604 1780 3127
intro 3128
dne 3129
mp 2734 1780 3130
intro 3131
gen 3132
mp 1607 1780 3133
intro 3134
dne 3135
intro 3136
intro 3137
gen 3138
gen 3139
gen 3140
gen 3141
mp 1614 3016 3142
intro 3143
mp 1321 1780 1780
intro 3145
intro 3146
mp 1419 1780 3147
intro 3148
dne 3149
mp 1320 3150 1780
intro 3151
intro 3152
gen 3153
gen 3154
gen 3155
mp 1425 3144 3156
intro 3157
= 99 8
imp 3159 76
imp 2245 3160
imp 3161 76
imp 3162 76
imp 2092 3163
imp 3164 76
imp 3165 76
all 3166
imp 3167 76
imp 3168 76
all 3169
imp 3170 76
= 7 364
imp 3172 76
all 3173
imp 3174 76
imp 3175 2426
all 3176
imp 3177 76
imp 1384 3178
imp 3179 76
imp 3180 76
imp 332 3181
imp 3182 76
imp 3183 76
all 3184
imp 3185 76
imp 3186 76
all 3187
imp 3188 76
= 352 364
imp 3190 76
all 3191
imp 3192 76
imp 3193 161
= 566 350
imp 3195 76
all 3196
imp 3197 76
= 571 366
imp 439 646
imp 3200 76
imp 3201 76
imp 3199 3202
imp 3203 76
imp 3204 76
all 3205
imp 3206 76
imp 3207 76
all 3208
imp 3209 76
imp 3210 76
all 3211
imp 3212 76
imp 3213 76
all 3214
imp 3215 76
imp 3198 3216
imp 3217 76
imp 3194 3218
imp 3219 76
= 364 542
imp 3221 76
all 3222
imp 3223 76
imp 3224 76
imp 3225 548
imp 3224 550
imp 3227 76
imp 3226 3228
imp 3229 76
imp 3230 76
imp 3220 3231
imp 3232 76
imp 3233 76
all 3234
imp 3235 76
+ 1369 1
= 3237 364
imp 3238 76
all 3239
imp 3240 76
imp 3241 161
= 566 476
imp 3243 76
all 3244
imp 3245 76
= 571 350
= 410 2138
imp 3248 76
all 3249
imp 3250 76
+ 2143 200
= 17 3252
imp 3253 76
all 3254
imp 3255 76
imp 3256 76
imp 3251 3257
imp 3258 76
imp 3259 76
imp 2136 3260
imp 3261 76
imp 3262 76
imp 381 3263
imp 3264 76
imp 3265 76
all 3266
imp 3267 76
imp 3268 76
all 3269
imp 3270 76
imp 3271 646
imp 3272 76
imp 3273 76
imp 3247 3274
imp 3275 76
imp 3276 76
all 3277
imp 3278 76
imp 3279 76
all 3280
imp 3281 76
imp 3282 76
all 3283
imp 3284 76
imp 3285 76
all 3286
imp 3287 76
imp 3246 3288
imp 3289 76
imp 3242 3290
imp 3291 76
imp 3292 669
imp 3293 76
imp 3294 76
imp 3236 3295
imp 3296 76
imp 3297 76
all 3298
imp 3299 76
imp 3300 76
all 3301
imp 3302 76
= 114 8
imp 3304 76
imp 3303 3305
imp 3306 76
imp 3307 76
imp 3189 3308
imp 3309 76
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
all 3314
imp 3315 76
* 484 99
s 3317
= 147 3318
imp 3319 76
all 3320
imp 3321 76
* 1 3318
+ 3323 17
= 114 3324
imp 3325 76
all 3326
imp 3327 76
imp 3328 76
imp 3322 3329
imp 3330 76
s 484
* 3332 99
s 3333
= 682 3334
imp 3335 76
all 3336
imp 3337 76
* 1 3334
+ 3339 18
= 114 3340
imp 3341 76
all 3342
imp 3343 76
imp 3344 76
imp 3338 3345
imp 3346 76
imp 3347 76
imp 3303 3348
imp 3349 76
imp 3350 76
imp 3331 3351
imp 3352 76
imp 3353 76
all 3354
imp 3355 76
imp 3356 76
all 3357
= 199 198
imp 3359 76
all 3360
imp 3361 76
spec 918 99 1780
spec 79 221 1780
mp 3362 3363 3364
= 199 1336
imp 3366 76
all 3367
imp 3368 76
+ 1341 114
= 17 3370
imp 3371 76
all 3372
imp 3373 76
imp 3374 76
imp 3369 3375
imp 3376 76
= 7 823
imp 3378 76
all 3379
imp 3380 76
= 410 615
imp 3382 76
all 3383
imp 3384 76
imp 3385 161
+ 615 1
= 3387 200
imp 3388 76
all 3389
imp 3390 76
+ 768 99
= 3392 476
= 199 1945
imp 3394 76
all 3395
imp 3396 76
+ 1950 114
= 17 3398
imp 3399 76
all 3400
imp 3401 76
imp 3402 76
imp 3397 3403
imp 3404 76
imp 3405 76
imp 1942 3406
imp 3407 76
imp 3408 76
imp 381 3409
imp 3410 76
imp 3411 76
all 3412
imp 3413 76
imp 3414 76
all 3415
imp 3416 76
imp 3417 517
imp 3418 76
imp 3419 76
imp 607 3420
imp 3421 76
imp 3422 76
imp 3393 3423
imp 3424 76
imp 3425 76
all 3426
imp 3427 76
imp 3428 76
all 3429
imp 3430 76
imp 3431 76
all 3432
imp 3433 76
imp 3434 76
all 3435
imp 3436 76
imp 3391 3437
imp 3438 76
imp 3386 3439
imp 3440 76
imp 3441 669
imp 3442 76
imp 3443 76
imp 2637 3444
imp 3445 76
imp 3446 76
all 3447
imp 3448 76
imp 3449 76
all 3450
imp 3451 76
imp 3452 699
imp 3453 76
imp 3454 76
imp 296 3455
imp 3456 76
imp 3457 76
all 3458
imp 3459 76
imp 3460 76
all 3461
imp 3462 76
imp 3381 3463
all 3464
imp 3465 76
imp 3377 3466
imp 3467 76
imp 3468 76
imp 332 3469
imp 3470 76
imp 3471 76
all 3472
imp 3473 76
imp 3474 76
all 3475
imp 3476 76
= 749 823
imp 3478 76
all 3479
imp 3480 76
imp 3481 161
= 829 447
imp 3483 76
all 3484
imp 3485 76
= 834 615
imp 796 874
imp 3488 76
imp 3489 76
imp 3487 3490
imp 3491 76
imp 3492 76
all 3493
imp 3494 76
imp 3495 76
all 3496
imp 3497 76
imp 3498 76
all 3499
imp 3500 76
imp 3501 76
all 3502
imp 3503 76
imp 3486 3504
imp 3505 76
imp 3482 3506
imp 3507 76
= 823 542
imp 3509 76
all 3510
imp 3511 76
imp 3512 76
imp 3513 548
imp 3512 550
imp 3515 76
imp 3514 3516
imp 3517 76
imp 3518 76
imp 3508 3519
imp 3520 76
imp 3521 76
all 3522
imp 3523 76
= 1120 823
imp 3525 76
all 3526
imp 3527 76
imp 3528 161
= 829 364
imp 3530 76
all 3531
imp 3532 76
= 834 447
imp 1156 874
imp 3535 76
imp 3536 76
imp 3534 3537
imp 3538 76
imp 3539 76
all 3540
imp 3541 76
imp 3542 76
all 3543
imp 3544 76
imp 3545 76
all 3546
imp 3547 76
imp 3548 76
all 3549
imp 3550 76
imp 3533 3551
imp 3552 76
imp 3529 3553
imp 3554 76
imp 3555 669
imp 3556 76
imp 3557 76
imp 3524 3558
imp 3559 76
imp 3560 76
all 3561
imp 3562 76
imp 3563 76
all 3564
imp 3565 76
= 200 8
imp 3567 76
imp 3566 3568
imp 3569 76
imp 3570 76
imp 3477 3571
imp 3572 76
imp 3573 76
all 3574
imp 3575 76
imp 3576 76
all 3577
imp 3578 76
= 199 1551
imp 3580 76
all 3581
imp 3582 76
+ 1556 114
= 17 3584
imp 3585 76
all 3586
imp 3587 76
imp 3588 76
imp 3583 3589
imp 3590 76
= 7 350
imp 3592 76
all 3593
imp 3594 76
+ 769 1
= 3596 353
imp 3597 76
all 3598
imp 3599 76
imp 3600 161
= 359 768
imp 3602 76
all 3603
imp 3604 76
= 365 1683
v n26
= 147 3607
imp 3608 76
all 3609
imp 3610 76
imp 3611 406
all 3612
all 3613
s 2283
* 3615 5
s 3616
= 410 3617
imp 3618 76
all 3619
imp 3620 76
* 1 3617
+ 3622 200
= 17 3623
imp 3624 76
all 3625
imp 3626 76
imp 3627 76
imp 3621 3628
imp 3629 76
imp 3630 76
imp 3614 3631
imp 3632 76
imp 3633 76
imp 381 3634
imp 3635 76
imp 3636 76
all 3637
imp 3638 76
imp 3639 76
all 3640
imp 3641 76
imp 3642 520
imp 3643 76
imp 3644 76
imp 3606 3645
imp 3646 76
imp 3647 76
all 3648
imp 3649 76
imp 3650 76
all 3651
imp 3652 76
imp 3653 76
all 3654
imp 3655 76
imp 3656 76
all 3657
imp 3658 76
imp 3605 3659
imp 3660 76
imp 3601 3661
imp 3662 76
imp 3663 555
imp 3664 76
imp 3665 76
all 3666
imp 3667 76
= 410 843
imp 3669 76
all 3670
imp 3671 76
imp 3672 161
+ 843 1
= 3674 200
imp 3675 76
all 3676
imp 3677 76
+ 382 99
= 3679 476
= 199 2293
imp 3681 76
all 3682
imp 3683 76
+ 2298 114
= 17 3685
imp 3686 76
all 3687
imp 3688 76
imp 3689 76
imp 3684 3690
imp 3691 76
imp 3692 76
imp 2290 3693
imp 3694 76
imp 3695 76
imp 381 3696
imp 3697 76
imp 3698 76
all 3699
imp 3700 76
imp 3701 76
all 3702
imp 3703 76
imp 3704 517
imp 3705 76
imp 3706 76
imp 607 3707
imp 3708 76
imp 3709 76
imp 3680 3710
imp 3711 76
imp 3712 76
all 3713
imp 3714 76
imp 3715 76
all 3716
imp 3717 76
imp 3718 76
all 3719
imp 3720 76
imp 3721 76
all 3722
imp 3723 76
imp 3678 3724
imp 3725 76
imp 3673 3726
imp 3727 76
imp 3728 669
imp 3729 76
imp 3730 76
imp 3668 3731
imp 3732 76
imp 3733 76
all 3734
imp 3735 76
imp 3736 76
all 3737
imp 3738 76
imp 3739 699
imp 3740 76
imp 3741 76
imp 296 3742
imp 3743 76
imp 3744 76
all 3745
imp 3746 76
imp 3747 76
all 3748
imp 3749 76
imp 3595 3750
all 3751
imp 3752 76
imp 3591 3753
imp 3754 76
imp 3755 76
imp 332 3756
imp 3757 76
imp 3758 76
all 3759
imp 3760 76
imp 3761 76
all 3762
imp 3763 76
= 1672 350
imp 3765 76
all 3766
imp 3767 76
imp 3768 161
= 1814 573
imp 3770 76
all 3771
imp 3772 76
= 1819 843
imp 1718 1847
imp 3775 76
imp 3776 76
imp 3774 3777
imp 3778 76
imp 3779 76
all 3780
imp 3781 76
imp 3782 76
all 3783
imp 3784 76
imp 3785 76
all 3786
imp 3787 76
imp 3788 76
all 3789
imp 3790 76
imp 3773 3791
imp 3792 76
imp 3769 3793
imp 3794 76
= 350 542
imp 3796 76
all 3797
imp 3798 76
imp 3799 76
imp 3800 548
imp 3799 550
imp 3802 76
imp 3801 3803
imp 3804 76
imp 3805 76
imp 3795 3806
imp 3807 76
imp 3808 76
all 3809
imp 3810 76
= 2093 350
imp 3812 76
all 3813
imp 3814 76
imp 3815 161
= 1814 823
imp 3817 76
all 3818
imp 3819 76
= 1819 573
imp 2129 1847
imp 3822 76
imp 3823 76
imp 3821 3824
imp 3825 76
imp 3826 76
all 3827
imp 3828 76
imp 3829 76
all 3830
imp 3831 76
imp 3832 76
all 3833
imp 3834 76
imp 3835 76
all 3836
imp 3837 76
imp 3820 3838
imp 3839 76
imp 3816 3840
imp 3841 76
imp 3842 669
imp 3843 76
imp 3844 76
imp 3811 3845
imp 3846 76
imp 3847 76
all 3848
imp 3849 76
imp 3850 76
all 3851
imp 3852 76
= 353 8
imp 3854 76
imp 3853 3855
imp 3856 76
imp 3857 76
imp 3764 3858
imp 3859 76
imp 3860 76
all 3861
imp 3862 76
imp 3863 76
all 3864
imp 3865 76
imp 1349 3466
imp 3867 76
imp 3868 76
imp 332 3869
imp 3870 76
imp 3871 76
all 3872
imp 3873 76
imp 3874 76
all 3875
imp 3876 76
= 200 25
imp 3878 76
imp 3566 3879
imp 3880 76
imp 3881 76
imp 3877 3882
imp 3883 76
imp 3884 76
all 3885
imp 3886 76
spec 3864 5 1780
spec 3885 1 1780
= 200 325
imp 3890 76
all 3891
imp 3892 76
imp 3893 76
imp 323 3894
imp 3895 76
= 200 2742
imp 3897 76
all 3898
imp 3899 76
imp 3900 76
imp 2741 3901
imp 3902 76
= 476 289
imp 3904 76
all 3905
imp 3906 76
imp 3907 76
imp 287 3908
imp 3909 76
= 476 691
imp 3911 76
all 3912
imp 3913 76
imp 3914 76
imp 689 3915
imp 3916 76
imp 3917 76
imp 2067 3918
imp 3919 76
imp 3920 76
imp 3910 3921
imp 3922 76
imp 3923 76
all 3924
imp 3925 76
imp 3926 76
all 3927
imp 3928 76
imp 1923 3929
all 3930
imp 3931 76
imp 3903 3932
imp 3933 76
imp 3934 76
imp 3896 3935
imp 3936 76
imp 3937 76
all 3938
imp 3939 76
spec 3187 99 1780
* 316 99
s 3942
= 317 3943
imp 3944 76
all 3945
imp 3946 76
* 1 3943
+ 3948 0
= 114 3949
imp 3950 76
all 3951
imp 3952 76
imp 3953 76
imp 3947 3954
imp 3955 76
* 221 353
s 3957
= 147 3958
imp 3959 76
all 3960
imp 3961 76
* 1 3958
+ 3963 17
= 944 3964
imp 3965 76
all 3966
imp 3967 76
imp 3968 76
imp 3962 3969
imp 3970 76
* 683 353
s 3972
= 682 3973
imp 3974 76
all 3975
imp 3976 76
* 1 3973
+ 3978 18
= 944 3979
imp 3980 76
all 3981
imp 3982 76
imp 3983 76
imp 3977 3984
imp 3985 76
imp 3986 76
imp 1093 3987
imp 3988 76
imp 3989 76
imp 3971 3990
imp 3991 76
imp 3992 76
all 3993
imp 3994 76
imp 3995 76
all 3996
imp 3997 76
imp 948 3998
all 3999
imp 4000 76
imp 3331 4001
imp 4002 76
imp 4003 76
imp 3956 4004
imp 4005 76
spec 3938 17 1780
mp 3956 1780 1780
mp 3331 1780 1780
= 7 1430
imp 4010 76
all 4011
imp 4012 76
= 7 1369
imp 4014 76
all 4015
imp 4016 76
* 221 944
s 4018
= 147 4019
imp 4020 76
all 4021
imp 4022 76
* 1 4019
+ 4024 17
= 476 4025
imp 4026 76
all 4027
imp 4028 76
imp 4029 76
imp 4023 4030
imp 4031 76
* 683 944
s 4033
= 682 4034
imp 4035 76
all 4036
imp 4037 76
* 1 4034
+ 4039 18
= 476 4040
imp 4041 76
all 4042
imp 4043 76
imp 4044 76
imp 4038 4045
imp 4046 76
imp 4047 76
imp 2067 4048
imp 4049 76
imp 4050 76
imp 4032 4051
imp 4052 76
imp 4053 76
all 4054
imp 4055 76
imp 4056 76
all 4057
imp 4058 76
imp 4017 4059
spec 4060 1 1780
= 1126 1430
imp 4062 76
all 4063
imp 4064 76
= 2099 5
imp 4066 76
all 4067
imp 4068 76
imp 4069 182
imp 480 4070
= 333 5
imp 4072 76
all 4073
imp 4074 76
imp 95 4075
imp 1320 4076
all 4077
spec 112 163 1780
spec 4078 353 4079
spec 4071 484 4080
mp 948 4081 1780
spec 89 353 1780
mp 4065 4082 4083
mp 4013 4061 4084
intro 4085
gen 4086
mp 4000 4009 4087
intro 4088
mp 4003 4008 4089
intro 4090
mp 4006 4007 4091
intro 4092
mp 3940 3941 4093
intro 4094
mp 3189 1780 4095
mp 3303 1780 1780
= 410 3334
imp 4098 76
all 4099
imp 4100 76
+ 3339 200
= 114 4102
imp 4103 76
all 4104
imp 4105 76
imp 4106 76
imp 4101 4107
imp 4108 76
s 1430
* 4110 114
s 4111
= 1232 4112
imp 4113 76
all 4114
imp 4115 76
* 1 4112
+ 4117 353
= 200 4118
imp 4119 76
all 4120
imp 4121 76
imp 4122 76
imp 4116 4123
imp 4124 76
= 7 4112
imp 4126 76
all 4127
imp 4128 76
+ 4117 5
= 200 4130
imp 4131 76
all 4132
imp 4133 76
imp 4134 76
imp 4129 4135
imp 4136 76
= 200 1
imp 4137 4138
imp 4125 4139
s 1369
* 4141 200
s 4142
= 147 4143
imp 4144 76
all 4145
imp 4146 76
* 1 4143
+ 4148 17
= 353 4149
imp 4150 76
all 4151
imp 4152 76
imp 4153 76
imp 4147 4154
imp 4155 76
= 7 4143
imp 4157 76
all 4158
imp 4159 76
+ 4148 5
= 353 4161
imp 4162 76
all 4163
imp 4164 76
imp 4165 76
imp 4160 4166
imp 4167 76
imp 4168 91
imp 4156 4169
all 4170
= 7 3958
imp 4172 76
all 4173
imp 4174 76
+ 3963 5
= 944 4176
imp 4177 76
all 4178
imp 4179 76
imp 4180 76
imp 4175 4181
imp 4182 76
imp 4183 91
imp 3971 4184
all 4185
all 4186
= 476 301
imp 4188 76
all 4189
imp 4190 76
imp 4191 76
imp 300 4192
imp 4193 76
imp 4194 91
imp 3910 4195
all 4196
all 4197
all 4198
spec 314 99 1780
spec 4199 17 4200
spec 4187 201 4201
spec 4171 114 4202
spec 4140 8 4203
mp 4109 4204 1780
mp 3347 4205 1780
mp 3304 4097 4206
intro 4207
mp 3307 4096 4208
intro 4209
mp 3310 3889 4210
intro 4211
mp 3887 3888 4212
intro 4213
intro 4214
mp 3347 1780 1780
intro 4216
intro 4217
mp 3349 1780 4218
intro 4219
dne 4220
mp 3347 4215 4221
intro 4222
intro 4097
intro 4224
mp 3349 1780 4225
intro 4226
dne 4227
mp 3303 4223 4228
intro 4229
mp 3350 1780 1780
intro 4231
intro 4232
mp 3352 1780 4233
intro 4234
dne 4235
mp 3350 4230 4236
intro 4237
intro 4009
intro 4239
mp 3352 1780 4240
intro 4241
dne 4242
mp 3331 4238 4243
intro 4244
mp 3353 4245 1780
mp 3866 1780 4246
intro 4247
gen 4248
mp 3355 1780 4249
intro 4250
dne 4251
mp 3579 1780 4252
intro 4253
gen 4254
mp 3358 3365 4255
intro 4256
dne 4257
intro 4258
mp 919 1780 1780
intro 4260
intro 4261
mp 921 1780 4262
intro 4263
dne 4264
mp 919 4259 4265
intro 4266
mp 744 1780 1780
intro 4268
intro 4269
mp 921 1780 4270
intro 4271
dne 4272
mp 744 4267 4273
intro 4274
mp 922 1780 1780
intro 4276
intro 4277
mp 924 1780 4278
intro 4279
dne 4280
mp 922 4275 4281
intro 4282
mp 332 1780 1780
intro 4284
intro 4285
mp 924 1780 4286
intro 4287
dne 4288
mp 332 4283 4289
intro 4290
mp 925 4291 1780
mp 3316 1780 4292
intro 4293
gen 4294
mp 927 1780 4295
intro 4296
dne 4297
mp 3171 1780 4298
intro 4299
gen 4300
mp 930 1780 4301
intro 4302
dne 4303
intro 4304
gen 4305
gen 4306
gen 4307
gen 4308
mp 1316 3158 4309
intro 4310
* 316 17
s 4312
= 199 4313
imp 4314 76
all 4315
imp 4316 76
* 1 4313
+ 4318 114
= 99 4319
imp 4320 76
all 4321
imp 4322 76
imp 4323 76
imp 4317 4324
imp 4325 76
= 7 4313
imp 4327 76
all 4328
imp 4329 76
+ 4318 5
= 99 4331
imp 4332 76
all 4333
imp 4334 76
imp 4335 76
imp 4330 4336
imp 4337 76
imp 4338 2735
imp 4326 4339
= 147 3943
imp 4341 76
all 4342
imp 4343 76
+ 3948 17
= 114 4345
imp 4346 76
all 4347
imp 4348 76
imp 4349 76
imp 4344 4350
imp 4351 76
= 7 3943
imp 4353 76
all 4354
imp 4355 76
+ 3948 5
= 114 4357
imp 4358 76
all 4359
imp 4360 76
imp 4361 76
imp 4356 4362
imp 4363 76
imp 4364 91
imp 4352 4365
all 4366
= 353 289
imp 4368 76
all 4369
imp 4370 76
imp 4371 76
imp 287 4372
imp 4373 76
= 353 301
imp 4375 76
all 4376
imp 4377 76
imp 4378 76
imp 300 4379
imp 4380 76
imp 4381 91
imp 4374 4382
all 4383
all 4384
all 4385
spec 314 5 1780
spec 4386 1 4387
spec 312 0 4388
spec 4367 17 4389
spec 4340 0 4390
mp 345 4391 1780
mp 332 4392 1780
intro 4393
mp 712 1780 1780
intro 4395
intro 4396
mp 714 1780 4397
intro 4398
dne 4399
mp 712 4394 4400
intro 4401
mp 345 1780 1780
intro 4403
intro 4404
mp 714 1780 4405
intro 4406
dne 4407
mp 345 4402 4408
intro 4409
mp 715 1780 1780
intro 4411
intro 4412
mp 717 1780 4413
intro 4414
dne 4415
mp 715 4410 4416
intro 4417
mp 717 1780 4286
intro 4419
dne 4420
mp 332 4418 4421
intro 4422
mp 718 4423 1780
mp 550 1780 4424
intro 4425
gen 4426
mp 720 1780 4427
intro 4428
dne 4429
mp 2734 1780 4430
intro 4431
gen 4432
mp 723 1780 4433
intro 4434
dne 4435
intro 4436
gen 4437
gen 4438
gen 4439
mp 728 4311 4440
intro 4441
* 283 1
+ 4443 5
= 4444 200
imp 4445 76
all 4446
imp 4447 76
imp 4448 76
imp 300 4449
imp 4450 76
+ 4443 17
= 4452 200
imp 4453 76
all 4454
imp 4455 76
imp 4456 76
imp 287 4457
imp 4458 76
* 198 200
s 4460
= 333 4461
imp 4462 76
all 4463
imp 4464 76
* 4461 1
+ 4466 99
= 4467 353
imp 4468 76
all 4469
imp 4470 76
imp 4471 76
imp 4465 4472
imp 4473 76
= 7 4461
imp 4475 76
all 4476
imp 4477 76
+ 4466 5
= 4479 353
imp 4480 76
all 4481
imp 4482 76
imp 4483 76
imp 4478 4484
imp 4485 76
imp 4486 548
imp 4474 4487
* 201 353
s 4489
= 147 4490
imp 4491 76
all 4492
imp 4493 76
* 4490 1
+ 4495 17
= 4496 944
imp 4497 76
all 4498
imp 4499 76
imp 4500 76
imp 4494 4501
imp 4502 76
= 7 4490
imp 4504 76
all 4505
imp 4506 76
+ 4495 5
= 4508 944
imp 4509 76
all 4510
imp 4511 76
imp 4512 76
imp 4507 4513
imp 4514 76
imp 4515 91
imp 4503 4516
all 4517
= 227 476
imp 4519 76
all 4520
imp 4521 76
imp 4522 76
imp 225 4523
imp 4524 76
= 239 476
imp 4526 76
all 4527
imp 4528 76
imp 4529 76
imp 238 4530
imp 4531 76
imp 4532 91
imp 4525 4533
all 4534
all 4535
spec 251 114 1780
spec 4536 253 4537
spec 4518 5 4538
spec 4488 1 4539
* 1 4461
+ 4541 5
= 353 4542
imp 4543 76
all 4544
imp 4545 76
imp 4546 76
imp 4478 4547
imp 4548 76
imp 4549 4486
* 146 353
s 4551
= 7 4552
imp 4553 76
all 4554
imp 4555 76
* 1 4552
+ 4557 5
= 944 4558
imp 4559 76
all 4560
imp 4561 76
imp 4562 76
imp 4556 4563
imp 4564 76
* 4552 1
+ 4566 5
= 4567 944
imp 4568 76
all 4569
imp 4570 76
imp 4571 76
imp 4556 4572
imp 4573 76
imp 4565 4574
all 4575
= 476 260
imp 4577 76
all 4578
imp 4579 76
imp 4580 76
imp 258 4581
imp 4582 76
= 269 476
imp 4584 76
all 4585
imp 4586 76
imp 4587 76
imp 258 4588
imp 4589 76
imp 4583 4590
all 4591
all 4592
spec 280 114 1780
spec 4593 99 4594
spec 4576 17 4595
spec 4550 5 4596
mp 296 4597 1780
mp 4459 4540 4598
spec 4550 1 4596
mp 308 4600 1780
mp 4451 4599 4601
intro 4602
intro 4603
gen 4604
gen 4605
gen 4606
gen 4607
gen 4608
mp 315 4442 4609
intro 4610
mp 258 1780 1780
intro 4612
intro 4613
mp 266 1780 4614
intro 4615
dne 4616
mp 258 1780 4617
mp 264 1780 1780
intro 4619
intro 4620
mp 266 1780 4621
intro 4622
dne 4623
spec 4454 1 1780
* 283 5
+ 4626 17
= 4627 1
= 1 200
refl 114
law 4630
subst 4629 114 260 1780 4631
= 4627 42
= 4443 288
spec 59 254 1780
spec 4634 1 4635
refl 269
law 4637
subst 4633 268 259 4636 4638
subst 4628 260 114 4632 4639
mp 270 4625 4640
intro 4641
mp 4456 1780 4642
intro 4643
gen 4644
mp 263 4624 4645
intro 4646
dne 4647
mp 273 4618 4648
intro 4649
intro 4650
gen 4651
gen 4652
gen 4653
gen 4654
mp 281 4611 4655
intro 4656
imp 211 76
all 4658
= 99 17
+ 206 17
= 207 4661
+ 1 114
+ 1 99
= 4663 4664
= 114 99
imp 4665 4666
+ 1 200
= 4668 13
= 200 5
imp 4669 4670
all 4671
spec 46 99 1780
spec 4672 17 4673
spec 4667 206 4674
* 201 17
+ 4676 114
= 4677 1
= 353 1
* 201 1
+ 4680 99
+ 4676 99
= 4681 4682
= 8 99
imp 4684 76
all 4685
imp 4686 76
imp 4687 548
imp 108 4688
spec 189 5 1780
spec 4689 1 4690
= 333 201
imp 4692 76
all 4693
imp 4694 76
= 199 484
imp 4696 76
all 4697
imp 4698 76
* 201 5
+ 4700 99
= 4701 353
+ 4680 114
= 4703 353
imp 4704 174
imp 4702 4705
imp 4699 4706
= 410 1430
imp 4708 76
all 4709
imp 4710 76
+ 485 114
= 4712 944
* 484 1
+ 4714 200
= 4715 944
imp 4716 174
imp 4713 4717
imp 4711 4718
all 4719
= 1232 1369
imp 4721 76
all 4722
imp 4723 76
+ 1905 200
= 4725 476
* 1430 1
+ 4727 17
= 4728 476
imp 4729 174
imp 4726 4730
imp 4724 4731
all 4732
all 4733
= 199 1119
imp 4735 76
all 4736
imp 4737 76
+ 1370 99
= 4739 364
* 1369 1
+ 4741 17
= 4742 364
imp 4743 174
imp 4740 4744
imp 4738 4745
all 4746
all 4747
all 4748
= 207 823
= 210 823
imp 4751 174
imp 4750 4752
imp 205 4753
all 4754
all 4755
all 4756
all 4757
spec 219 200 1780
spec 4758 114 4759
spec 4749 17 4760
spec 4734 99 4761
spec 4720 1 4762
spec 4707 5 4763
mp 4695 4764 1780
mp 211 4765 1780
mp 208 4766 1780
mp 95 4691 4767
= 410 484
imp 4769 76
all 4770
imp 4771 76
= 4677 353
= 4681 353
imp 4774 4687
imp 4773 4775
imp 4772 4776
= 1232 1430
imp 4778 76
all 4779
imp 4780 76
+ 485 200
= 4782 944
+ 4714 114
= 4784 944
imp 4785 174
imp 4783 4786
imp 4781 4787
all 4788
= 1431 1369
imp 4790 76
all 4791
imp 4792 76
+ 1905 353
= 4794 476
imp 4795 4730
imp 4793 4796
all 4797
all 4798
spec 4749 99 4760
spec 4799 17 4800
spec 4789 5 4801
spec 4777 1 4802
mp 205 4803 1780
mp 208 4804 1780
mp 211 4805 1780
mp 174 4768 4806
subst 2737 5 1 4807 2805
subst 2808 1 5 4808 2955
refl 4661
law 4810
subst 4683 5 1 4809 4811
= 1 4701
refl 210
law 4814
subst 4813 210 200 1780 4815
subst 4679 210 4661 4812 4816
subst 4678 200 4661 4817 1780
mp 4662 4675 4818
mp 4660 1780 4819
intro 4820
gen 4821
mp 4659 1780 4822
intro 4823
dne 4824
mp 37 1780 4825
intro 4826
gen 4827
mp 230 1780 4828
intro 4829
dne 4830
intro 4831
mp 243 1780 1780
intro 4833
intro 4834
mp 245 1780 4835
intro 4836
dne 4837
mp 243 4832 4838
intro 4839
mp 238 1780 1780
intro 4841
intro 4842
mp 245 1780 4843
intro 4844
dne 4845
mp 238 4840 4846
intro 4847
mp 246 4848 1780
intro 4849
mp 231 1780 1780
intro 4851
intro 4852
mp 233 1780 4853
intro 4854
dne 4855
mp 231 4850 4856
intro 4857
mp 225 1780 1780
intro 4859
intro 4860
mp 233 1780 4861
intro 4862
dne 4863
mp 225 4858 4864
intro 4865
mp 234 4866 1780
intro 4867
intro 4868
gen 4869
gen 4870
gen 4871
gen 4872
mp 252 4657 4873
intro 4874
s 4677
+ 4876 1
= 4877 4677
imp 4878 76
all 4879
imp 4880 76
spec 159 207 1780
+ 4701 1
= 4883 4677
imp 4884 76
all 4885
imp 4886 76
= 4877 4701
imp 4888 76
all 4889
imp 4890 76
+ 3317 200
s 4892
+ 4893 1
* 484 17
+ 4895 114
= 4894 4896
imp 4897 76
all 4898
imp 4899 76
+ 4896 1
= 4901 5
imp 4902 76
all 4903
imp 4904 76
= 4894 5
imp 4906 76
all 4907
imp 4908 76
imp 4905 4909
imp 4900 4910
* 1430 114
+ 4912 353
s 4913
+ 4914 1
= 4915 17
imp 4916 76
all 4917
imp 4918 76
= 4915 5
imp 4920 76
all 4921
imp 4922 76
imp 95 4923
imp 4919 4924
all 4925
s 207
spec 112 4927 1780
spec 4926 210 4928
spec 4911 207 4929
+ 4676 201
+ 4931 1
= 4932 4701
imp 4933 76
all 4934
imp 4935 76
= 4877 4931
imp 4937 76
all 4938
imp 4939 76
+ 3317 484
= 4894 4941
imp 4942 76
all 4943
imp 4944 76
+ 4941 1
= 4946 5
imp 4947 76
all 4948
imp 4949 76
imp 4950 4909
imp 4945 4951
+ 206 198
spec 4926 4953 4928
spec 4952 210 4954
+ 4676 198
+ 4956 1
= 4957 4931
imp 4958 76
all 4959
imp 4960 76
= 4877 4956
imp 4962 76
all 4963
imp 4964 76
+ 3317 201
= 4894 4966
imp 4967 76
all 4968
imp 4969 76
+ 4966 1
= 4971 5
imp 4972 76
all 4973
imp 4974 76
imp 4975 4909
imp 4970 4976
+ 206 221
spec 4926 4978 4928
spec 4977 4953 4979
= 4927 4978
= 4876 1
imp 4982 4909
spec 97 4927 1780
spec 4983 4978 4984
= 1 4956
addS 206 99
law 4987
refl 4978
law 4989
subst 4986 4978 4927 4988 4990
mp 4981 4985 4991
mp 4965 4980 4992
+ 4676 1
= 4994 4676
imp 4995 76
all 4996
imp 4997 76
+ 3317 1
= 4999 3317
imp 5000 76
all 5001
imp 5002 76
+ 3317 5
= 4971 5004
imp 5005 76
all 5006
imp 5007 76
imp 2777 5008
imp 5003 5009
+ 4912 1
= 5011 4912
imp 5012 76
all 5013
imp 5014 76
+ 4912 17
+ 5016 1
+ 4912 5
= 5017 5018
imp 5019 76
all 5020
imp 5021 76
imp 95 5022
imp 5015 5023
all 5024
* 1369 200
+ 5026 1
= 5027 99
imp 5028 76
all 5029
imp 5030 76
+ 5026 17
+ 5032 1
= 5033 122
imp 5034 76
all 5035
imp 5036 76
imp 95 5037
imp 5031 5038
all 5039
all 5040
spec 131 206 1780
spec 5041 206 5042
spec 5025 221 5043
spec 5010 198 5044
spec 79 206 1780
mp 4998 5045 5046
mp 205 5047 1780
mp 4961 4993 5048
mp 4940 4955 5049
+ 4700 1
= 5051 4701
imp 5052 76
all 5053
imp 5054 76
= 4932 4700
imp 5056 76
all 5057
imp 5058 76
= 4946 4895
imp 5060 76
all 5061
imp 5062 76
+ 4895 1
= 5064 5
imp 5065 76
all 5066
imp 5067 76
imp 5068 4950
imp 5063 5069
+ 4912 1430
+ 5071 1
= 5072 17
imp 5073 76
all 5074
imp 5075 76
= 5072 5
imp 5077 76
all 5078
imp 5079 76
imp 95 5080
imp 5076 5081
all 5082
spec 112 4953 1780
spec 5083 209 5084
spec 5070 210 5085
* 201 146
+ 5087 1
= 5088 4700
imp 5089 76
all 5090
imp 5091 76
= 4932 5087
imp 5093 76
all 5094
imp 5095 76
* 484 221
= 4946 5097
imp 5098 76
all 5099
imp 5100 76
+ 5097 1
= 5102 5
imp 5103 76
all 5104
imp 5105 76
imp 5106 4950
imp 5101 5107
* 198 6
spec 5083 5109 5084
spec 5108 209 5110
= 4953 5109
= 4931 1
imp 5113 4950
spec 97 4953 1780
spec 5114 5109 5115
= 1 5087
mulS 198 5
law 5118
refl 5109
law 5120
subst 5117 5109 4953 5119 5121
mp 5112 5116 5122
mp 5096 5111 5123
= 410 201
imp 5125 76
all 5126
imp 5127 76
= 1232 484
imp 5129 76
all 5130
imp 5131 76
= 5102 485
imp 5133 76
all 5134
imp 5135 76
imp 4075 5136
imp 5132 5137
= 1431 1430
imp 5139 76
all 5140
imp 5141 76
* 1430 17
+ 5143 1
= 5144 1905
imp 5145 76
all 5146
imp 5147 76
imp 95 5148
imp 5142 5149
all 5150
= 3237 99
imp 5152 76
all 5153
imp 5154 76
* 1369 17
+ 5156 1
= 5157 135
imp 5158 76
all 5159
imp 5160 76
imp 95 5161
imp 5155 5162
all 5163
all 5164
spec 144 198 1780
spec 5165 198 5166
spec 5151 6 5167
spec 5138 1 5168
spec 79 198 1780
mp 5128 5169 5170
mp 182 5171 1780
mp 5092 5124 5172
mp 5059 5086 5173
= 210 210
spec 5053 17 1780
mp 5175 5176 4815
intro 5177
mp 5055 5174 5178
mp 4936 5050 5179
mp 4891 4930 5180
= 210 207
= 4701 1
imp 5183 4905
spec 97 210 1780
spec 5184 207 5185
= 1 4677
refl 207
law 5188
subst 5187 207 200 1780 5189
subst 5183 200 207 5190 1780
mp 5182 5186 5191
mp 4887 5181 5192
mp 4881 4882 5193
intro 5194
imp 174 76
spec 196 1 1780
spec 195 5 5197
mp 5196 5198 1780
mp 182 5195 5199
intro 5200
dne 5201
intro 5202
intro 5203
intro 5204
gen 5205
gen 5206
gen 5207
gen 5208
gen 5209
gen 5210
mp 220 4875 5211
intro 5212
imp 2808 76
spec 185 1 1780
spec 184 5 5215
imp 108 76
imp 5217 4687
spec 176 5 1780
spec 5218 1 5219
mp 170 5220 1780
mp 174 5216 5221
imp 548 108
spec 97 5 1780
spec 5223 1 5224
subst 2808 1 5 1780 2955
mp 91 5225 5226
mp 95 1780 5227
intro 5228
mp 5214 5222 5229
intro 5230
gen 5231
gen 5232
mp 197 5213 5233
intro 5234
= 147 17
imp 5236 76
all 5237
imp 5238 76
spec 159 5 1780
= 199 17
imp 5241 76
all 5242
imp 5243 76
= 199 5
imp 5245 76
all 5246
imp 5247 76
imp 95 5248
imp 5244 5249
all 5250
spec 112 6 1780
spec 5251 1 5252
spec 4077 5 5253
imp 548 76
imp 5255 4075
imp 108 5256
spec 185 5 1780
spec 5257 1 5258
mp 95 5259 1780
mp 178 5260 1780
mp 182 5254 5261
mp 174 5262 1780
mp 5239 5240 5263
intro 5264
dne 5265
intro 5266
intro 5267
gen 5268
gen 5269
mp 190 5235 5270
intro 5271
spec 168 1 1780
mp 162 5273 1780
= 199 99
imp 5275 76
all 5276
imp 5277 76
spec 5276 1 1780
+ 198 5
= 5280 1
= 1 99
= 1 120
refl 122
law 5284
subst 5283 122 17 1780 5285
refl 17
law 5287
subst 5282 17 122 5286 5288
= 5280 115
subst 2737 5 163 1780 2805
+ 316 4664
+ 99 163
+ 114 6
= 1 5294
= 5294 1
+ 99 317
+ 316 5
+ 114 5298
= 5299 1
+ 316 100
+ 114 5
+ 316 5302
= 5303 317
= 115 4663
spec 15 99 1780
spec 5305 1 5306
refl 5301
law 5308
subst 5304 100 4664 5307 5309
+ 114 317
+ 316 115
= 5311 5312
+ 200 8
+ 5 1437
= 5314 5315
all 5316
spec 34 99 1780
spec 5317 316 5318
spec 5313 1 5319
subst 5300 5301 5292 5310 5320
= 5294 115
= 6 1
+ 1 316
spec 15 1 1780
spec 14 316 5325
+ 5 316
= 1 5327
= 5327 1
+ 1 0
s 5330
+ 5 0
s 5332
= 5333 163
add0 1
law 5335
refl 5331
law 5337
subst 5334 5330 1 5336 5338
addS 1 0
law 5340
subst 5329 5331 163 5339 5341
refl 5324
law 5343
subst 5328 5324 163 5342 5344
subst 5323 5324 317 5326 5345
refl 5293
law 5347
subst 5322 163 317 5346 5348
subst 5296 5297 5292 5321 5349
subst 5295 5293 5292 5350 5348
+ 316 99
+ 5352 1
+ 316 114
+ 5354 5
= 5355 1
+ 5354 1
= 5357 5312
+ 5298 1
+ 316 8
= 5359 5360
all 5361
spec 23 316 1780
spec 5362 99 5363
spec 5358 1 5364
subst 5356 5301 5292 5310 5365
= 5280 13
= 198 1
+ 99 316
spec 5305 316 5306
+ 114 316
= 1 5371
= 5371 1
+ 99 0
s 5374
+ 114 0
s 5376
= 5377 163
add0 99
law 5379
refl 5375
law 5381
subst 5378 5374 99 5380 5382
addS 99 0
law 5384
subst 5373 5375 221 5383 5385
refl 5369
law 5387
subst 5372 5369 221 5386 5388
subst 5368 5369 5352 5370 5389
refl 333
law 5391
subst 5367 221 5352 5390 5392
subst 5281 5353 5292 5366 5393
subst 5281 5292 5293 5351 5394
subst 5290 163 5 5291 5395
subst 5281 122 17 5289 5396
mp 1317 5279 5397
intro 5398
mp 5278 1780 5399
intro 5400
gen 5401
mp 166 5274 5402
intro 5403
dne 5404
mp 1320 1780 5405
intro 5406
= 99 100
subst 2808 1 0 1780 2955
= 1 5374
+ 17 0
add0 17
law 5412
refl 5411
law 5414
subst 5410 5411 17 5413 5415
subst 5408 0 1 5409 5416
subst 2735 25 5 1780 5417
mp 37 1780 5418
intro 5419
dne 5420
mp 1320 1780 5421
intro 5422
mp 162 5407 5423
intro 5424
dne 5425
mp 1320 1780 5426
intro 5427
gen 5428
mp 94 1780 5429
intro 5430
dne 5431
intro 5432
intro 5433
gen 5434
gen 5435
mp 186 5272 5436
intro 5437
imp 182 76
= 8 146
imp 5440 76
all 5441
imp 5442 76
imp 5439 5443
all 5444
imp 176 5445
all 5446
imp 84 76
= 8 0
imp 5449 76
all 5450
imp 5451 76
imp 5448 5452
all 5453
ind 176
spec 84 1 1780
mp 84 1780 5456
intro 5457
dne 5458
intro 5459
gen 5460
mp 5454 5455 5461
= 25 221
imp 5463 76
all 5464
imp 5465 76
= 8 198
imp 5467 76
all 5468
imp 5469 76
spec 153 1 1780
spec 152 17 5471
= 115 5
imp 5473 76
all 5474
imp 5475 76
imp 5476 76
= 8 114
imp 5478 76
all 5479
imp 5480 76
imp 5477 5481
spec 5482 1 1780
= 199 6
imp 5484 76
all 5485
imp 5486 76
imp 5476 5487
spec 153 17 1780
spec 5488 1 5489
mp 108 5490 1780
subst 5248 163 5 5291 5491
mp 1320 1780 5492
intro 5493
mp 5217 5483 5494
mp 4687 5472 5495
subst 5470 163 5 5291 5496
mp 5466 1780 5497
intro 5498
gen 5499
mp 166 5274 5500
intro 5501
dne 5502
mp 5443 1780 5503
intro 5504
= 8 221
imp 5506 76
all 5507
imp 5508 76
spec 84 6 1780
subst 5509 0 1 5409 5510
mp 5443 1780 5511
intro 5512
mp 162 5505 5513
intro 5514
dne 5515
intro 5516
gen 5517
intro 5518
gen 5519
mp 5447 5462 5520
mp 177 5438 5521
intro 5522
= 163 0
imp 5524 76
= 6 163
imp 5526 76
all 5527
imp 5528 76
imp 5525 5529
imp 168 5530
all 5531
= 0 0
imp 5533 76
= 0 163
imp 5535 76
all 5536
imp 5537 76
imp 5534 5538
ind 168
refl 0
law 5541
mp 5533 1780 5542
intro 5543
dne 5544
intro 5545
mp 5539 5540 5546
= 163 163
spec 5527 1 1780
refl 163
law 5550
mp 5548 5549 5551
intro 5552
intro 5553
intro 5554
gen 5555
mp 5532 5547 5556
mp 169 5523 5557
intro 5558
nz 1
law 5560
+ 5 163
= 5562 5332
+ 1 6
= 5564 5330
= 6 0
imp 5565 5566
+ 1 146
= 5568 13
= 146 5
imp 5569 5570
all 5571
spec 46 163 1780
spec 5572 0 5573
spec 5567 5 5574
+ 17 6
= 5576 1
+ 146 5
= 5578 1
= 1 5411
add0 5
law 5581
refl 5332
law 5583
subst 5580 5332 5 5582 5584
subst 5579 5 5332 5585 1780
+ 316 13
= 1 5578
+ 316 17
+ 5589 5
= 5590 1
+ 316 18
= 5592 317
= 25 42
spec 15 5 1780
spec 5594 1 5595
refl 5360
law 5597
subst 5593 8 13 5596 5598
+ 5589 1
+ 316 25
= 5600 5601
spec 5362 5 5363
spec 5602 1 5603
subst 5591 5360 5587 5599 5604
= 5578 13
= 146 1
spec 5594 316 5595
+ 17 316
= 1 5609
= 5609 1
s 5411
= 5612 163
refl 5333
law 5614
subst 5613 5332 5 5582 5615
addS 5 0
law 5617
subst 5611 5333 6 5616 5618
refl 5327
law 5620
subst 5610 5327 6 5619 5621
subst 5607 5327 5298 5608 5622
refl 7
law 5624
subst 5606 6 5298 5623 5625
subst 5579 5359 5587 5605 5626
subst 5588 7 5587 5627 5625
+ 5 317
+ 17 5298
= 5630 1
+ 17 317
= 5632 5601
+ 99 8
+ 5 100
= 5634 5635
all 5636
spec 34 5 1780
spec 5637 316 5638
spec 5633 1 5639
subst 5631 5360 5587 5599 5640
= 5576 25
refl 5562
law 5643
subst 5642 163 317 5346 5644
subst 5577 5629 5587 5641 5645
subst 5577 5587 7 5628 5646
subst 5577 7 5332 5586 5647
mp 5563 5575 5648
mp 5524 5561 5649
mp 76 1780 5650
intro 5651
gen 5652
mp 157 1780 5653
intro 5654
dne 5655
intro 5656
gen 5657
mp 160 5559 5658
intro 5659
= 333 146
imp 5661 76
all 5662
imp 5663 76
spec 5662 1 1780
+ 221 5
= 5666 163
= 1 122
refl 25
law 5669
subst 5668 25 5 1780 5670
subst 2737 5 25 5671 2805
= 5666 1
+ 316 42
s 25
s 122
= 1 5676
= 5676 1
+ 42 316
+ 5 99
+ 5680 316
= 5681 1
+ 1 5589
= 5629 5360
spec 34 1 1780
spec 33 316 5685
spec 5684 17 5686
+ 1 5609
+ 5 5369
= 5689 8
= 100 4664
spec 15 17 1780
spec 5691 316 5692
refl 5688
law 5694
subst 5690 5609 5589 5693 5695
+ 5680 1
= 5697 5635
spec 23 1 1780
spec 22 17 5699
spec 5698 316 5700
subst 5682 5688 5683 5696 5701
subst 5682 5683 5674 5687 5702
s 42
= 1 5681
+ 42 0
s 5706
+ 5680 0
s 5708
= 5709 163
add0 42
law 5711
refl 5707
law 5713
subst 5710 5706 42 5712 5714
addS 42 0
law 5716
subst 5682 5707 5704 5715 5717
refl 5679
law 5719
subst 5705 5679 5704 5718 5720
= 5676 163
spec 5691 1 5692
refl 5675
law 5724
subst 5722 25 42 5723 5725
subst 5678 5704 5679 5721 5726
subst 5678 5679 5674 5703 5727
subst 5677 5675 5674 5728 5725
+ 5352 5
= 5730 1
+ 316 122
= 5732 317
refl 5601
law 5734
subst 5733 25 42 5723 5735
= 5353 5301
spec 5362 17 5363
spec 5737 1 5738
subst 5731 5601 5674 5736 5739
= 5666 13
= 221 1
= 1 5369
= 5369 1
= 5375 163
refl 5612
law 5746
subst 5745 5411 17 5413 5747
addS 17 0
law 5749
subst 5744 5612 146 5748 5750
refl 5609
law 5752
subst 5743 5609 146 5751 5753
subst 5742 5609 5589 5693 5754
refl 147
law 5756
subst 5741 146 5589 5755 5757
subst 5673 5600 5674 5740 5758
subst 5673 5674 5675 5729 5759
subst 5667 25 5 5672 5760
mp 148 5665 5761
intro 5762
mp 5664 1780 5763
intro 5764
gen 5765
mp 94 1780 5766
intro 5767
dne 5768
intro 5769
gen 5770
gen 5771
mp 154 5660 5772
intro 5773
* 200 99
+ 5775 1
= 5776 133
imp 5777 76
all 5778
imp 5779 76
* 353 114
+ 5781 1
= 5782 5775
imp 5783 76
all 5784
imp 5785 76
* 5 99
* 114 1
+ 5787 5788
+ 5775 5789
= 5790 133
spec 5784 5789 1780
* 17 114
+ 5793 57
+ 5781 5794
* 1 99
= 5795 5796
+ 200 5
+ 353 17
= 1 5799
refl 5798
law 5801
subst 5800 5798 114 1780 5802
subst 4629 114 5798 5803 4631
* 5799 5
+ 5793 5805
+ 5781 5806
* 5799 1
= 5807 5808
= 1 5302
refl 100
law 5811
subst 5810 100 17 1780 5812
subst 5282 17 100 5813 5288
= 5807 1
* 1 200
* 99 200
+ 5787 5817
+ 5816 5818
+ 57 5819
* 5798 100
* 5799 5302
= 1 5822
= 5822 1
+ 5 200
* 5825 4664
+ 17 353
+ 5 114
* 5827 5828
= 5829 1
+ 57 5787
+ 5816 5817
+ 5831 5832
* 5 17
+ 5834 5793
* 5 353
* 114 353
+ 5836 5837
+ 5835 5838
= 5839 1
+ 5787 5832
+ 57 5841
+ 5793 5838
+ 5834 5843
+ 5834 1
= 5844 5845
+ 5836 1
+ 5793 5847
+ 5793 1
+ 5836 5849
= 5848 5850
+ 5817 8
+ 5817 1
+ 5 5853
= 5852 5854
all 5855
spec 34 5787 1780
spec 5856 5816 5857
spec 5851 5817 5858
refl 5842
law 5860
subst 5846 5841 5819 5859 5861
+ 5835 1
+ 5834 5849
= 5863 5864
* 17 99
+ 5866 5
+ 5867 1
+ 5866 8
= 5868 5869
all 5870
spec 23 57 1780
spec 5871 5787 5872
spec 5865 5832 5873
subst 5840 5842 5820 5862 5874
* 5 4664
* 200 4664
+ 5876 5877
* 17 5828
* 353 5828
+ 5879 5880
= 5881 1
+ 5831 5877
+ 5835 5880
= 5884 5863
= 5880 1
* 200 1
+ 5887 5775
* 353 5
+ 5889 5781
= 5890 1
+ 5816 5775
+ 5836 5781
= 5893 5847
* 353 1
* 1 353
= 5895 5896
spec 59 200 1780
spec 5897 99 5898
refl 5892
law 5900
subst 5894 5775 5817 5899 5901
+ 1 5781
= 5890 5903
spec 5897 1 5898
refl 5888
law 5906
subst 5904 5887 5816 5905 5907
subst 5891 5892 5832 5902 5908
* 353 8
+ 5889 5895
= 5910 5911
* 944 8
* 944 5
* 944 1
+ 5914 5915
= 5913 5916
all 5917
spec 67 200 1780
spec 5918 1 5919
spec 5912 99 5920
subst 5886 5888 5832 5909 5921
refl 5883
law 5923
subst 5885 5877 5832 5922 5924
+ 1 5880
= 5881 5926
= 5879 1
+ 52 5787
+ 62 5793
+ 1 5793
= 5930 5931
* 1 17
= 63 5933
spec 59 5 1780
spec 5934 1 5935
refl 5929
law 5937
subst 5932 52 57 5936 5938
* 99 8
* 99 1
+ 135 5941
= 5940 5942
all 5943
spec 67 5 1780
spec 5944 1 5945
spec 65 99 5946
subst 5928 5929 5831 5939 5947
refl 5878
law 5949
subst 5927 5876 5831 5948 5950
subst 5882 5883 5833 5925 5951
* 5827 1
+ 63 5895
= 5953 5954
* 122 1
+ 5941 52
= 5956 5957
all 5958
spec 73 5 1780
spec 5959 200 5960
spec 5955 4664 5961
subst 5830 5878 5833 5952 5962
subst 5830 5833 5820 5875 5963
* 5825 100
* 5827 5302
= 5966 5953
refl 5965
law 5968
subst 5967 100 4664 5307 5969
* 1 5302
= 5822 5971
+ 1 353
= 359 5973
spec 15 200 1780
spec 5974 5 5975
refl 5821
law 5977
subst 5972 5798 5825 5976 5978
subst 5824 5965 5826 5970 5979
subst 5824 5826 5820 5964 5980
subst 5823 5821 5820 5981 5978
+ 5816 5787
+ 57 5983
+ 5817 5984
+ 5836 5793
+ 5834 5986
+ 5837 5987
= 5988 1
+ 5817 5983
+ 57 5990
+ 5837 5986
+ 5834 5992
= 5993 5845
= 5992 1
+ 5817 5787
+ 5816 5996
+ 5837 5793
+ 5836 5998
= 5999 5847
+ 5837 1
+ 1 5837
= 6001 6002
spec 15 5817 1780
spec 6003 5787 6004
refl 5997
law 6006
subst 6000 5996 5818 6005 6007
+ 5837 5847
+ 5836 6001
= 6009 6010
* 200 944
+ 6012 8
+ 6012 1
+ 5 6014
= 6013 6015
all 6016
spec 34 5817 1780
spec 6017 5816 6018
spec 6011 5787 6019
subst 5995 5997 5819 6008 6020
refl 5991
law 6022
subst 5994 5990 5819 6021 6023
+ 5837 5845
+ 5834 6001
= 6025 6026
spec 6017 57 6018
spec 6027 5983 6028
subst 5989 5991 5820 6024 6029
* 5798 1
+ 5787 6031
+ 5817 6032
+ 5837 5806
= 6034 6001
= 5806 1
+ 57 5816
+ 5787 6037
+ 5834 5836
+ 5793 6039
= 6040 1
+ 5787 5816
+ 57 6042
+ 5793 5836
+ 5834 6044
= 6045 5845
= 5849 5931
spec 15 5787 1780
spec 6047 5816 6048
refl 6043
law 6050
subst 6046 6042 5983 6049 6051
+ 5793 5845
= 6053 5864
spec 5856 57 5857
spec 6054 5816 6055
subst 6041 6043 5984 6052 6056
= 5806 5849
= 5805 1
* 5825 1
* 5827 5
= 6061 1
+ 52 5887
+ 62 5889
= 6064 1
+ 57 5887
+ 5834 5889
= 6067 5845
refl 6066
law 6069
subst 6068 5887 5816 5905 6070
+ 1 5889
= 6064 6072
refl 6063
law 6074
subst 6073 52 57 5936 6075
subst 6065 6066 6037 6071 6076
spec 5955 1 5961
subst 6062 6063 6037 6077 6078
= 5805 57
refl 6031
law 6081
subst 6080 5798 5825 5976 6082
subst 6059 6060 6037 6079 6083
refl 6032
law 6085
subst 6058 6031 6037 6084 6086
subst 6036 6038 5984 6057 6087
refl 6033
law 6089
subst 6035 6032 5984 6088 6090
+ 1 5806
= 5807 6092
+ 5775 6032
refl 6094
law 6095
subst 6093 5775 5817 5899 6096
subst 5815 6033 5985 6091 6097
subst 5815 5985 5820 6030 6098
subst 5815 5820 5821 5982 6099
subst 5809 100 17 5814 6100
subst 5797 5798 114 5804 6101
mp 5791 5792 6102
intro 6103
mp 5786 1780 6104
intro 6105
gen 6106
mp 103 1780 6107
intro 6108
dne 6109
mp 5780 1780 6110
intro 6111
gen 6112
mp 118 1780 6113
intro 6114
dne 6115
intro 6116
intro 6117
gen 6118
gen 6119
gen 6120
gen 6121
mp 145 5774 6122
intro 6123
+ 1326 1
= 6125 120
imp 6126 76
all 6127
imp 6128 76
+ 353 114
+ 6130 1
= 6131 1326
imp 6132 76
all 6133
imp 6134 76
+ 1326 8
= 6136 120
spec 6133 8 1780
+ 6130 18
= 6139 4664
+ 5799 1
= 6139 6141
= 6139 1
+ 99 200
+ 5 6144
+ 1 6145
+ 5798 100
+ 5799 5302
= 1 6148
= 6148 1
+ 5825 4664
+ 5827 5828
= 6152 1
+ 1 6144
+ 5 6154
spec 5637 1 5638
spec 32 6144 6156
+ 200 4664
+ 5 6158
+ 353 5828
+ 17 6160
= 6161 25
= 6160 1
+ 1 1326
+ 5 6130
= 6165 8
spec 5974 99 5975
refl 6164
law 6168
subst 6166 1326 6144 6167 6169
+ 353 8
+ 5 359
= 6171 6172
+ 944 8
+ 5 1126
= 6174 6175
all 6176
spec 34 200 1780
spec 6177 1 6178
spec 6173 99 6179
subst 6163 6164 6154 6170 6180
refl 6159
law 6182
subst 6162 6158 6154 6181 6183
+ 5827 1
+ 17 359
= 6185 6186
+ 122 1
= 6188 5634
all 6189
spec 23 5 1780
spec 6190 200 6191
spec 6187 4664 6192
subst 6153 6159 6155 6184 6193
subst 6153 6155 6146 6157 6194
+ 5825 100
+ 5827 5302
= 6197 6185
refl 6196
law 6199
subst 6198 100 4664 5307 6200
+ 1 5302
= 6148 6202
refl 6147
law 6204
subst 6203 5798 5825 5976 6205
subst 6150 6196 6151 6201 6206
subst 6150 6151 6146 6195 6207
subst 6149 6147 6146 6208 6205
+ 6144 13
+ 114 353
+ 5 17
+ 6211 6212
= 6213 1
+ 1 5825
+ 99 6215
+ 5 5827
+ 114 6217
= 6218 1
+ 99 5825
+ 1 6220
+ 114 5827
+ 5 6222
= 6223 8
+ 114 25
+ 17 115
= 6225 6226
spec 5317 5 5318
spec 6227 200 6228
refl 6221
law 6230
subst 6224 6220 6145 6229 6231
+ 114 8
+ 5 115
= 6233 6234
spec 5317 1 5318
spec 6235 5825 6236
subst 6219 6221 6146 6232 6237
+ 200 13
+ 99 6239
+ 353 6212
+ 114 6241
= 6242 115
= 6241 1
+ 1 5798
+ 5 5799
= 6246 8
refl 6245
law 6248
subst 6247 5798 5825 5976 6249
spec 6173 5 6179
subst 6244 6245 6215 6250 6251
refl 6240
law 6253
subst 6243 6239 6215 6252 6254
+ 6211 1
+ 114 359
= 6256 6257
+ 5798 1
= 6259 5314
all 6260
spec 23 99 1780
spec 6261 200 6262
spec 6258 13 6263
subst 6214 6240 6216 6255 6264
subst 6214 6216 6146 6238 6265
+ 6144 8
+ 6211 18
= 6268 6256
refl 6267
law 6270
subst 6269 8 13 5596 6271
+ 1 18
= 6139 6273
refl 6136
law 6275
subst 6274 1326 6144 6167 6276
subst 6143 6267 6210 6272 6277
subst 6143 6210 6146 6266 6278
subst 6143 6146 6147 6209 6279
subst 6142 100 17 5814 6280
subst 6140 5798 114 5804 6281
mp 6137 6138 6282
intro 6283
mp 6135 1780 6284
intro 6285
gen 6286
mp 103 1780 6287
intro 6288
dne 6289
mp 6129 1780 6290
intro 6291
gen 6292
mp 118 1780 6293
intro 6294
dne 6295
intro 6296
intro 6297
gen 6298
gen 6299
gen 6300
gen 6301
mp 132 6124 6302
intro 6303
= 115 17
imp 6305 76
all 6306
imp 6307 76
= 1437 99
imp 6309 76
all 6310
imp 6311 76
= 6233 17
spec 6310 8 1780
+ 200 18
= 6315 1
= 6315 13
= 1 114
+ 200 17
= 1 6319
refl 5302
law 6321
subst 6320 5302 99 1780 6322
refl 99
law 6324
subst 6318 99 5302 6323 6325
+ 1 5828
+ 5302 1
+ 6319 5
= 1 6329
= 6329 1
+ 5828 1
+ 17 200
+ 6333 5
= 6334 1
+ 5 4663
spec 32 114 6156
+ 17 5798
= 6338 25
= 1437 4668
spec 15 114 1780
spec 6340 1 6341
refl 6234
law 6343
subst 6339 115 4663 6342 6344
+ 6333 1
+ 17 1437
= 6346 6347
spec 6190 114 6191
spec 6348 1 6349
subst 6335 6234 6336 6345 6350
subst 6335 6336 6327 6337 6351
= 6329 13
spec 6340 5 6341
refl 6328
law 6355
subst 6353 5302 5828 6354 6356
subst 6331 6332 6327 6352 6357
subst 6330 6328 6327 6358 6356
+ 114 13
+ 200 6212
= 6361 1
+ 5 6319
= 6363 8
refl 6202
law 6365
subst 6364 5302 5828 6354 6366
all 6173
spec 34 114 1780
spec 6368 1 6369
spec 5316 5 6370
subst 6362 6202 6327 6367 6371
= 6315 1437
refl 6233
law 6374
subst 6373 8 13 5596 6375
subst 6316 6360 6327 6372 6376
subst 6316 6327 6328 6359 6377
subst 6317 5302 99 6326 6378
subst 6316 100 17 5814 6379
mp 6313 6314 6380
intro 6381
mp 6312 1780 6382
intro 6383
gen 6384
mp 103 1780 6385
intro 6386
dne 6387
mp 6308 1780 6388
intro 6389
gen 6390
mp 103 1780 6391
intro 6392
dne 6393
intro 6394
intro 6395
gen 6396
gen 6397
gen 6398
mp 113 6304 6399
intro 6400
= 5332 1
spec 93 0 1780
= 5411 1
subst 6404 5 1 1780 5582
mp 6402 6403 6405
intro 6406
intro 6407
gen 6408
gen 6409
mp 98 6401 6410
intro 6411
= 5324 163
spec 87 316 1780
= 1 6
subst 6415 163 317 5346 5551
subst 5329 317 163 6416 5326
mp 6413 6414 6417
intro 6418
gen 6419
mp 90 6412 6420
intro 6421
spec 82 1 1780
spec 3 1 1780
mp 3 6423 6424
intro 6425
gen 6426
mp 85 6422 6427
intro 6428
= 5330 1
spec 77 0 1780
mp 6430 6431 5336
intro 6432
gen 6433
mp 80 6429 6434
intro 6435
+ 99 17
* 6437 5
= 6438 1
* 1 18
* 5 6437
= 6441 1
+ 5933 57
+ 5787 5834
= 6444 1
+ 63 57
+ 135 5834
+ 135 1
= 6447 6448
spec 59 1 1780
spec 58 5 6450
refl 6446
law 6452
subst 6449 57 52 6451 6453
+ 1 5834
= 6444 6455
spec 58 17 6450
refl 6443
law 6458
subst 6456 5933 63 6457 6459
subst 6445 6446 70 6454 6460
* 5 100
+ 5787 52
= 6462 6463
spec 67 1 1780
spec 66 17 6465
spec 6464 5 6466
subst 6442 6443 70 6461 6467
* 6437 1
* 1 6437
= 6469 6470
spec 59 18 1780
spec 6471 1 6472
subst 6439 6440 70 6468 6473
gen 6474
gen 6475
gen 6476
mp 74 6436 6477
intro 6478
* 17 5562
* 17 163
+ 62 6481
= 6480 6482
imp 65 6483
all 6484
* 5 5330
* 5 0
+ 52 6487
= 6486 6488
ind 65
* 17 5332
= 6491 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 6495 6496
* 17 0
= 1 6498
refl 6487
law 6500
subst 6499 6487 0 3088 6501
refl 6494
law 6503
subst 6497 0 6487 6502 6504
= 1 6495
add0 52
law 6507
subst 6506 6494 52 6508 6504
subst 6493 6494 6488 6505 6509
= 6491 63
refl 6486
law 6512
subst 6511 5330 1 5336 6513
subst 6492 52 6488 6510 6514
mp 6489 6490 6515
* 99 5576
= 6517 1
* 17 9
* 99 681
= 6520 1
+ 61 17
* 99 18
+ 6523 99
= 6524 1
+ 64 17
* 99 17
+ 6527 135
+ 6528 99
= 6529 1
+ 63 17
+ 62 6531
+ 135 99
+ 6527 6533
+ 6527 1
= 6534 6535
* 99 6
= 1 6537
mulS 17 1
law 6539
refl 6481
law 6541
subst 6538 6481 6531 6540 6542
refl 6532
law 6544
subst 6536 6531 6481 6543 6545
+ 6528 1
+ 6527 6448
= 6547 6548
* 114 99
+ 6550 5
+ 6551 1
+ 6550 8
= 6552 6553
all 6554
spec 23 62 1780
spec 6555 63 6556
spec 6549 17 6557
subst 6530 6532 6482 6546 6558
= 6524 4664
refl 6522
law 6561
subst 6560 61 64 1780 6562
subst 6525 6526 6482 6559 6563
mulS 17 8
law 6565
subst 6521 6522 6482 6564 6566
= 6517 5941
addS 5 1
law 6569
refl 6480
law 6571
subst 6568 5562 9 6570 6572
subst 6518 6519 6482 6567 6573
intro 6574
gen 6575
mp 6485 6516 6576
gen 6577
gen 6578
mp 68 6479 6579
intro 6580
* 5 163
* 163 5
= 6582 6583
imp 58 6584
all 6585
* 1 0
= 6587 48
ind 58
= 6487 1
* 0 5
= 1 6591
spec 49 1 1780
refl 48
law 6594
subst 6592 48 0 6593 6595
mul0 1
law 6597
subst 6590 0 48 6596 6598
mp 6588 6589 6599
* 17 6
= 6601 1
+ 52 5
+ 62 17
= 6604 1
+ 57 5
* 6 17
= 1 6607
spec 55 1 1780
spec 54 5 6609
refl 6583
law 6611
subst 6608 6583 6606 6610 6612
= 6604 42
refl 6603
law 6615
subst 6614 52 57 1780 6616
subst 6605 6606 6583 6613 6617
mulS 5 1
law 6619
subst 6602 6603 6583 6618 6620
intro 6621
gen 6622
mp 6586 6600 6623
gen 6624
mp 60 6581 6625
intro 6626
* 6 163
+ 6582 163
= 6628 6629
imp 54 6630
all 6631
* 163 0
+ 6587 0
= 6633 6634
ind 54
* 6 0
= 6637 1
= 0 1
+ 6487 0
= 1 6640
add0 6587
law 6642
refl 6634
law 6644
subst 6641 6634 6587 6643 6645
= 1 6487
refl 6587
law 6648
subst 6647 6587 0 6598 6649
subst 6639 6587 6634 6646 6650
mul0 163
law 6652
subst 6638 0 6634 6651 6653
mp 6635 6636 6654
* 146 6
= 6656 1
+ 51 6
+ 387 146
= 6659 1
+ 53 6
+ 62 5
+ 6662 146
= 6663 1
+ 53 5
s 6665
+ 6662 17
s 6667
= 6668 1
+ 6603 1
s 6670
+ 6604 5
s 6672
= 6673 1
+ 6603 163
+ 6604 6
= 6676 5564
= 1 6601
refl 6582
law 6679
subst 6678 6582 6603 6620 6680
refl 6675
law 6682
subst 6677 6603 6582 6681 6683
= 1 6676
addS 6603 1
law 6686
subst 6685 6675 6671 6687 6683
subst 6674 6675 6629 6684 6688
= 6668 163
+ 6662 1
+ 6496 5
= 6691 6692
+ 6527 5
+ 6694 1
+ 6535 5
= 6695 6696
all 6697
spec 29 52 1780
spec 6698 1 6699
spec 6693 5 6700
refl 6666
law 6702
subst 6690 6665 6670 6701 6703
subst 6669 6671 6629 6689 6704
addS 53 5
law 6706
subst 6664 6666 6629 6705 6707
= 6659 5568
refl 6658
law 6710
subst 6709 51 53 1780 6711
subst 6660 6661 6629 6708 6712
mulS 6 1
law 6714
subst 6657 6658 6629 6713 6715
intro 6716
gen 6717
mp 6632 6655 6718
gen 6719
mp 56 6627 6720
intro 6721
* 0 163
= 6723 0
imp 49 6724
all 6725
* 0 0
= 6727 0
ind 49
mul0 0
law 6730
mp 6728 6729 6731
* 0 6
= 6733 1
+ 48 0
+ 6591 0
= 6736 1
add0 48
law 6738
subst 6737 48 0 1780 6739
mulS 0 1
law 6741
subst 6734 6735 0 6740 6742
intro 6743
gen 6744
mp 6726 6732 6745
mp 50 6722 6746
intro 6747
= 100 25
imp 6749 4660
= 115 8
= 114 5
imp 6751 6752
all 6753
spec 40 17 1780
spec 6754 5 6755
spec 6750 1 6756
= 122 1
= 5680 1
spec 14 5 5325
subst 6759 13 8 6760 1780
subst 6758 42 8 6761 5723
mp 36 6757 6762
intro 6763
gen 6764
gen 6765
gen 6766
mp 47 6748 6767
intro 6768
+ 17 163
= 6770 5562
imp 6771 37
imp 38 6772
all 6773
= 5332 5330
imp 6775 91
ind 38
subst 6404 5330 1 5336 1780
subst 548 5332 1 6778 5585
intro 6779
mp 6776 6777 6780
= 5675 9
inj 25 8
law 6783
+ 99 6
= 6785 1
subst 6786 5562 9 6570 1780
= 1 6785
addS 17 1
law 6789
refl 6770
law 6791
subst 6788 6770 5675 6790 6792
subst 5678 6770 9 6787 6793
mp 6782 6784 6794
mp 36 1780 6795
intro 6796
intro 6797
gen 6798
mp 6774 6781 6799
gen 6800
gen 6801
mp 41 6769 6802
intro 6803
+ 99 18
= 6805 1
+ 6437 5
= 6807 1
+ 6212 1
+ 17 99
+ 6810 1
+ 17 100
= 6811 6812
spec 6190 17 6191
spec 6813 1 6814
= 6807 13
spec 5691 5 5692
refl 19
law 6818
subst 6816 18 6212 6817 6819
subst 6808 6809 31 6815 6820
= 1 6807
+ 6437 1
+ 99 25
= 6823 6824
= 6328 6233
all 6826
spec 23 17 1780
spec 6827 5 6828
spec 6825 1 6829
subst 6822 19 20 6830 6819
subst 6806 19 31 6821 6831
gen 6832
gen 6833
gen 6834
mp 35 6804 6835
intro 6836
+ 17 13
+ 122 17
= 1 6839
spec 6827 1 6828
spec 6189 5 6841
refl 26
law 6843
subst 6840 26 6838 6842 6844
= 6805 100
refl 20
law 6847
subst 6846 8 13 5596 6848
subst 6806 6838 26 6845 6849
subst 6808 20 26 6850 6830
gen 6851
gen 6852
gen 6853
mp 30 6837 6854
intro 6855
+ 18 163
+ 17 5562
= 6857 6858
imp 21 6859
all 6860
+ 8 0
+ 5 5330
= 6862 6863
ind 21
+ 18 0
= 6866 1
= 18 25
= 1 5332
refl 5330
law 6870
subst 6869 5330 1 5336 6871
refl 8
law 6873
subst 6868 1 5330 6872 6874
add0 8
law 6876
subst 6867 8 6863 6875 6877
mp 6864 6865 6878
+ 6437 6
= 6880 1
s 19
s 6807
= 6883 1
s 20
s 6805
= 6886 1
+ 17 9
+ 99 681
= 6889 100
= 1 5576
subst 6891 5562 9 6570 5644
refl 6888
law 6893
subst 6890 9 5562 6892 6894
= 1 6889
addS 17 8
law 6897
subst 6896 6888 6885 6898 6894
subst 6887 6888 6858 6895 6899
= 6883 163
refl 6882
law 6902
subst 6901 19 20 1780 6903
subst 6884 6885 6858 6900 6904
addS 18 1
law 6906
subst 6881 6882 6858 6905 6907
intro 6908
gen 6909
mp 6861 6879 6910
gen 6911
gen 6912
mp 24 6856 6913
intro 6914
+ 163 5
= 5562 6916
imp 14 6917
all 6918
= 5330 2
ind 14
+ 0 5
= 1 6922
refl 2
law 6924
subst 6923 2 1 6424 6925
subst 6402 1 2 6926 5336
mp 6920 6921 6927
= 681 1
s 13
+ 6 17
= 1 6931
spec 11 1 1780
spec 10 5 6933
refl 6916
law 6935
subst 6932 6916 6930 6934 6936
= 681 163
refl 9
law 6939
subst 6938 8 13 1780 6940
subst 6929 6930 6916 6937 6941
subst 5577 9 6916 6942 6570
intro 6943
gen 6944
mp 6919 6928 6945
gen 6946
mp 16 6915 6947
intro 6948
+ 6 163
s 5562
= 6950 6951
imp 10 6952
all 6953
+ 163 0
= 6955 5331
ind 10
+ 6 0
= 6958 1
subst 5526 1 5330 6872 5551
add0 163
law 6961
subst 6959 163 5331 6960 6962
mp 6956 6957 6963
+ 146 6
= 6965 1
s 7
s 5578
= 6968 1
s 9
s 681
= 6971 163
refl 6970
law 6973
subst 6972 9 5562 6892 6974
= 6968 163
refl 6967
law 6977
subst 6976 7 9 1780 6978
subst 6969 6970 6951 6975 6979
addS 6 1
law 6981
subst 6966 6967 6951 6980 6982
intro 6983
gen 6984
mp 6954 6964 6985
gen 6986
mp 12 6949 6987
intro 6988
+ 0 163
= 6990 163
imp 3 6991
all 6992
+ 0 0
= 6994 0
ind 3
mp 6995 6996 2958
+ 0 6
= 6998 1
s 2
s 6922
= 7001 163
refl 7000
law 7003
subst 7002 2 1 1780 7004
addS 0 1
law 7006
subst 6999 7000 163 7005 7007
intro 7008
gen 7009
mp 6993 6997 7010
mp 4 6989 7011"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (((∀ n3 : Nat, (((n2 + n3) = n1) → False)) → False) → (∀ n3 : Nat, (((∀ n4 : Nat, (((∀ n5 : Nat, (((((((∀ n6 : Nat, ((((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n6 : Nat, ((((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5))) → False)) → False) → (((∀ n6 : Nat, ((n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)) → False)) → False) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, ((((Nat.succ n6) + n7) = n2) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, (((∀ n10 : Nat, (((((∀ n11 : Nat, ((((((((∀ n12 : Nat, ((((Nat.succ n0) + n12) = n6) → False)) → False) → (n11 = 0)) → ((((∀ n12 : Nat, (((n6 + n12) = n0) → False)) → False) → ((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((∀ n15 : Nat, (((((n6 + n12) = n0) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n0) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n6) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, (∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n18) + n20) = n12) → False)) → False) → (((((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, ((((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) → False)) → False) → (((∀ n20 : Nat, ((n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))) → False)) → False) → False)) → False))))) → (((((∀ n18 : Nat, ((((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17))) → False)) → False) → (((∀ n18 : Nat, ((n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n14 * n15) * n11) = n13) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → False) → (n9 = n11)) → ((((∀ n12 : Nat, ((n6 = (n12 + n12)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n11 : Nat, ((((Nat.succ n6) + n11) = n1) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n1 + n11) = n6) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n1 + n11) = n6) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n6) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n1) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n8 = (n9 * n10)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n9 : Nat, ((((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) → False)) → False) → (((∀ n9 : Nat, ((n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n3 = 0))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, ((∃ n3 : Nat, ((n2 + n3) = n1)) → (∀ n3 : Nat, ((∃ n4 : Nat, (∃ n5 : Nat, (((∃ n6 : Nat, (((Nat.succ 0) + n6) = (Nat.succ ((Nat.succ 0) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ 0) * n5))) + 0)))) ∧ (((∃ n6 : Nat, (((Nat.succ n3) + n6) = (Nat.succ ((Nat.succ n2) * n5)))) ∧ (∃ n6 : Nat, (n4 = ((n6 * (Nat.succ ((Nat.succ n2) * n5))) + n3)))) ∧ (∀ n6 : Nat, ((∃ n7 : Nat, (((Nat.succ n6) + n7) = n2)) → (∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ n7) + n9) = (Nat.succ ((Nat.succ n6) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ n6) * n5))) + n7)))) ∧ ((∃ n9 : Nat, (∃ n10 : Nat, ((∃ n11 : Nat, ((((∃ n12 : Nat, (((Nat.succ n0) + n12) = n6)) → (n11 = 0)) ∧ ((∃ n12 : Nat, ((n6 + n12) = n0)) → (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (∃ n15 : Nat, (((n6 + n12) = n0) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n0)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n13) + n18) = (Nat.succ ((Nat.succ n0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n0) * n17))) + n13)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n6)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n14) + n18) = (Nat.succ ((Nat.succ n6) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n6) * n17))) + n14)))))))) ∧ ((∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ (Nat.succ 0)) + n18) = (Nat.succ ((Nat.succ 0) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ 0) * n17))) + (Nat.succ 0))))) ∧ ((∀ n18 : Nat, (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n18) + n20) = n12)) → (((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ ((Nat.succ n18) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ n18) * n17))) + n19)))) → ((∃ n20 : Nat, (((Nat.succ ((Nat.succ n18) * n19)) + n20) = (Nat.succ ((Nat.succ (Nat.succ n18)) * n17)))) ∧ (∃ n20 : Nat, (n16 = ((n20 * (Nat.succ ((Nat.succ (Nat.succ n18)) * n17))) + ((Nat.succ n18) * n19))))))))) ∧ ((∃ n18 : Nat, (((Nat.succ n15) + n18) = (Nat.succ ((Nat.succ n12) * n17)))) ∧ (∃ n18 : Nat, (n16 = ((n18 * (Nat.succ ((Nat.succ n12) * n17))) + n15)))))))) ∧ (((n14 * n15) * n11) = n13))))))))))) ∧ ((((∃ n12 : Nat, (n6 = (n12 + n12))) → False) → (n9 = n11)) ∧ ((∃ n12 : Nat, (n6 = (n12 + n12))) → (n9 = 0))))) ∧ ((((∃ n11 : Nat, (((Nat.succ n6) + n11) = n1)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n1 + n11) = n6)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n1 + n11) = n6) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n6)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n6) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n6) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n1)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n1) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n1) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (n8 = (n9 * n10)))))) ∧ ((∃ n9 : Nat, (((Nat.succ (n7 + n8)) + n9) = (Nat.succ ((Nat.succ (Nat.succ n6)) * n5)))) ∧ (∃ n9 : Nat, (n4 = ((n9 * (Nat.succ ((Nat.succ (Nat.succ n6)) * n5))) + (n7 + n8))))))))))))))) → (n3 = 0))))))) :=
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
