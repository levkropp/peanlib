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
  peanis_table% "v n7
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
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n8
v n3
+ 18 19
v n10
= 20 21
s 10
s 23
+ 24 2
v n1
* 23 26
s 27
= 25 28
imp 29 6
all 30
imp 31 6
v n2
* 2 28
+ 34 23
= 33 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 32 40
imp 41 6
s 33
+ 43 2
v n15
= 44 45
imp 46 6
all 47
imp 48 6
s 26
+ 50 2
* 43 19
s 52
= 51 53
imp 54 6
all 55
imp 56 6
v n4
* 2 53
+ 59 26
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
* 43 26
s 68
+ 69 2
s 43
* 71 19
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 58 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 67 86
imp 49 87
all 88
all 89
s 4
+ 91 2
v n13
s 93
* 94 26
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 4
= 33 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 44 93
imp 122 6
all 123
imp 124 6
imp 125 87
all 126
all 127
s 58
+ 129 2
v n11
s 131
* 132 26
s 133
= 130 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 58
= 33 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 147 6
imp 128 148
imp 149 6
imp 150 6
imp 42 151
imp 152 6
imp 153 6
all 154
imp 155 6
imp 156 6
all 157
imp 158 6
= 44 18
imp 160 6
all 161
imp 162 6
imp 163 87
all 164
all 165
s 19
+ 167 2
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 6
all 174
imp 175 6
* 2 172
+ 177 19
= 33 178
imp 179 6
all 180
imp 181 6
imp 182 6
imp 176 183
imp 184 6
imp 185 6
imp 166 186
imp 187 6
imp 188 6
imp 42 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 194 6
all 195
imp 196 6
* 26 2
* 198 58
= 199 33
imp 200 6
imp 197 201
imp 202 6
imp 203 6
imp 159 204
imp 205 6
imp 206 6
imp 121 207
imp 208 6
imp 209 6
imp 22 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 17 224
imp 225 6
imp 12 226
imp 227 6
+ 2 2
= 4 229
imp 230 6
all 231
imp 232 6
= 33 2
imp 233 234
imp 233 6
= 33 10
imp 236 237
imp 238 6
imp 235 239
imp 240 6
imp 241 6
imp 228 242
imp 243 6
imp 244 6
all 245
imp 246 6
= 130 4
imp 248 6
all 249
imp 250 6
imp 251 11
= 13 58
imp 253 6
all 254
imp 255 6
= 20 0
v n12
= 44 258
imp 259 6
all 260
imp 261 6
imp 262 87
all 263
all 264
s 21
* 266 26
s 267
= 92 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 4
= 33 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
imp 281 6
imp 265 282
imp 283 6
imp 284 6
imp 42 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 207
imp 294 6
imp 295 6
imp 257 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 256 310
imp 311 6
imp 252 312
imp 313 6
= 33 198
imp 315 6
imp 314 316
imp 317 6
imp 318 6
imp 247 319
imp 320 6
imp 321 6
all 322
imp 323 6
imp 324 6
all 325
imp 326 6
imp 327 6
all 328
imp 329 6
all 330
all 331
all 332
imp 236 234
imp 233 237
imp 335 6
imp 334 336
imp 337 6
imp 338 6
imp 228 339
imp 340 6
imp 341 6
all 342
imp 343 6
imp 344 319
imp 345 6
imp 346 6
all 347
imp 348 6
imp 349 6
all 350
imp 351 6
imp 352 6
all 353
imp 354 6
all 355
all 356
all 357
= 58 229
imp 359 6
all 360
imp 361 6
= 130 19
imp 363 6
all 364
imp 365 6
imp 366 11
+ 19 2
= 368 58
imp 369 6
all 370
imp 371 6
+ 169 19
= 373 0
= 44 131
imp 375 6
all 376
imp 377 6
imp 378 87
all 379
all 380
v n9
s 382
* 383 26
s 384
= 130 385
imp 386 6
all 387
imp 388 6
* 2 385
+ 390 58
= 33 391
imp 392 6
all 393
imp 394 6
imp 395 6
imp 389 396
imp 397 6
imp 398 6
imp 381 399
imp 400 6
imp 401 6
imp 42 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 204
imp 411 6
imp 412 6
imp 293 413
imp 414 6
imp 415 6
imp 374 416
imp 417 6
imp 418 6
all 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
imp 427 6
all 428
imp 429 6
imp 372 430
imp 431 6
imp 367 432
imp 433 6
= 3 0
imp 435 6
all 436
imp 437 6
imp 438 11
+ 0 2
= 440 0
imp 441 6
all 442
imp 443 6
+ 21 19
= 445 21
= 130 96
imp 447 6
all 448
imp 449 6
+ 101 58
= 33 451
imp 452 6
all 453
imp 454 6
imp 455 6
imp 450 456
imp 457 6
imp 458 6
imp 90 459
imp 460 6
imp 461 6
imp 42 462
imp 463 6
imp 464 6
all 465
imp 466 6
imp 467 6
all 468
imp 469 6
imp 470 204
imp 471 6
imp 472 6
imp 121 473
imp 474 6
imp 475 6
imp 446 476
imp 477 6
imp 478 6
all 479
imp 480 6
imp 481 6
all 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 444 490
imp 491 6
imp 439 492
imp 493 6
= 0 229
imp 495 6
all 496
imp 497 6
imp 498 234
imp 498 6
imp 500 237
imp 501 6
imp 499 502
imp 503 6
imp 504 6
imp 494 505
imp 506 6
imp 507 6
all 508
imp 509 6
+ 170 2
= 511 4
imp 512 6
all 513
imp 514 6
imp 515 11
= 13 169
imp 517 6
all 518
imp 519 6
= 20 382
v n14
= 44 522
imp 523 6
all 524
imp 525 6
imp 526 87
all 527
all 528
s 258
* 530 26
s 531
= 92 532
imp 533 6
all 534
imp 535 6
* 2 532
+ 537 4
= 33 538
imp 539 6
all 540
imp 541 6
imp 542 6
imp 536 543
imp 544 6
imp 545 6
imp 529 546
imp 547 6
imp 548 6
imp 42 549
imp 550 6
imp 551 6
all 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 557 207
imp 558 6
imp 559 6
imp 521 560
imp 561 6
imp 562 6
all 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 568 6
all 569
imp 570 6
imp 571 6
all 572
imp 573 6
imp 520 574
imp 575 6
imp 516 576
imp 577 6
= 19 198
imp 579 6
imp 578 580
imp 581 6
imp 582 6
imp 510 583
imp 584 6
imp 585 6
all 586
imp 587 6
imp 588 6
all 589
imp 590 6
= 26 2
imp 591 592
imp 434 593
imp 362 594
all 595
all 596
all 597
all 598
= 168 58
imp 600 6
all 601
imp 602 6
+ 23 2
= 604 28
imp 605 6
all 606
imp 607 6
+ 34 10
= 33 609
imp 610 6
all 611
imp 612 6
imp 613 6
imp 608 614
imp 615 6
s 170
* 617 26
s 618
= 130 619
imp 620 6
all 621
imp 622 6
* 2 619
+ 624 58
= 33 625
imp 626 6
all 627
imp 628 6
imp 629 6
imp 623 630
imp 631 6
= 51 1
imp 633 6
all 634
imp 635 6
* 167 58
s 637
= 44 638
imp 639 6
all 640
imp 641 6
* 2 638
+ 643 33
= 4 644
imp 645 6
all 646
imp 647 6
imp 648 6
imp 642 649
imp 650 6
+ 530 2
= 652 169
imp 653 6
all 654
imp 655 6
imp 656 11
+ 169 2
= 658 258
imp 659 6
all 660
imp 661 6
+ 382 19
= 663 45
v n20
= 44 665
imp 666 6
all 667
imp 668 6
imp 669 87
all 670
all 671
v n18
s 673
* 674 26
s 675
= 92 676
imp 677 6
all 678
imp 679 6
* 2 676
+ 681 4
= 33 682
imp 683 6
all 684
imp 685 6
imp 686 6
imp 680 687
imp 688 6
imp 689 6
imp 672 690
imp 691 6
imp 692 6
imp 42 693
imp 694 6
imp 695 6
all 696
imp 697 6
imp 698 6
all 699
imp 700 6
= 130 532
imp 702 6
all 703
imp 704 6
+ 537 58
= 33 706
imp 707 6
all 708
imp 709 6
imp 710 6
imp 705 711
imp 712 6
imp 713 6
imp 529 714
imp 715 6
imp 716 6
imp 42 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 6
all 723
imp 724 6
imp 725 204
imp 726 6
imp 727 6
imp 701 728
imp 729 6
imp 730 6
imp 664 731
imp 732 6
imp 733 6
all 734
imp 735 6
imp 736 6
all 737
imp 738 6
imp 739 6
all 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 662 745
imp 746 6
imp 657 747
imp 748 6
= 169 229
imp 750 6
all 751
imp 752 6
imp 753 234
imp 753 6
imp 755 237
imp 756 6
imp 754 757
imp 758 6
imp 759 6
imp 749 760
imp 761 6
imp 762 6
all 763
imp 764 6
= 92 21
imp 766 6
all 767
imp 768 6
imp 769 11
+ 21 2
= 771 4
imp 772 6
all 773
imp 774 6
+ 93 19
= 776 18
= 92 134
imp 778 6
all 779
imp 780 6
+ 139 4
= 33 782
imp 783 6
all 784
imp 785 6
imp 786 6
imp 781 787
imp 788 6
imp 789 6
imp 128 790
imp 791 6
imp 792 6
imp 42 793
imp 794 6
imp 795 6
all 796
imp 797 6
imp 798 6
all 799
imp 800 6
= 44 673
imp 802 6
all 803
imp 804 6
imp 805 87
all 806
all 807
v n16
s 809
* 810 26
s 811
= 130 812
imp 813 6
all 814
imp 815 6
* 2 812
+ 817 58
= 33 818
imp 819 6
all 820
imp 821 6
imp 822 6
imp 816 823
imp 824 6
imp 825 6
imp 808 826
imp 827 6
imp 828 6
imp 42 829
imp 830 6
imp 831 6
all 832
imp 833 6
imp 834 6
all 835
imp 836 6
imp 837 204
imp 838 6
imp 839 6
imp 801 840
imp 841 6
imp 842 6
imp 777 843
imp 844 6
imp 845 6
all 846
imp 847 6
imp 848 6
all 849
imp 850 6
imp 851 6
all 852
imp 853 6
imp 854 6
all 855
imp 856 6
imp 775 857
imp 858 6
imp 770 859
imp 860 6
imp 861 316
imp 862 6
imp 863 6
imp 765 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 6
all 870
imp 871 6
+ 33 26
s 873
+ 874 2
s 167
* 876 58
s 877
= 875 878
imp 879 6
all 880
imp 881 6
* 2 878
+ 883 873
= 4 884
imp 885 6
all 886
imp 887 6
imp 888 6
imp 882 889
imp 890 6
imp 891 6
imp 872 892
imp 893 6
imp 894 6
imp 651 895
imp 896 6
imp 897 6
all 898
imp 899 6
imp 900 6
all 901
imp 902 6
imp 636 903
all 904
imp 905 6
imp 632 906
imp 907 6
imp 908 6
imp 616 909
imp 910 6
imp 911 6
all 912
imp 913 6
imp 914 6
all 915
imp 916 6
= 168 619
imp 918 6
all 919
imp 920 6
+ 624 19
= 33 922
imp 923 6
all 924
imp 925 6
imp 926 6
imp 921 927
imp 928 6
imp 755 234
imp 753 237
imp 931 6
imp 930 932
imp 933 6
imp 934 6
imp 749 935
imp 936 6
imp 937 6
all 938
imp 939 6
imp 940 864
imp 941 6
imp 942 6
all 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 892
imp 949 6
imp 950 6
imp 651 951
imp 952 6
imp 953 6
all 954
imp 955 6
imp 956 6
all 957
imp 958 6
imp 636 959
all 960
imp 961 6
imp 929 962
imp 963 6
imp 964 6
imp 616 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 970 6
all 971
imp 972 6
imp 973 592
imp 917 974
imp 603 975
all 976
all 977
all 978
all 979
* 91 26
s 981
= 130 982
imp 983 6
all 984
imp 985 6
* 2 982
+ 987 58
= 33 988
imp 989 6
all 990
imp 991 6
imp 992 6
imp 986 993
imp 994 6
= 51 169
imp 996 6
all 997
imp 998 6
+ 94 2
= 1000 169
imp 1001 6
all 1002
imp 1003 6
imp 1004 11
= 658 93
imp 1006 6
all 1007
imp 1008 6
= 663 809
v n21
= 44 1011
imp 1012 6
all 1013
imp 1014 6
imp 1015 87
all 1016
all 1017
v n19
s 1019
* 1020 26
s 1021
= 92 1022
imp 1023 6
all 1024
imp 1025 6
* 2 1022
+ 1027 4
= 33 1028
imp 1029 6
all 1030
imp 1031 6
imp 1032 6
imp 1026 1033
imp 1034 6
imp 1035 6
imp 1018 1036
imp 1037 6
imp 1038 6
imp 42 1039
imp 1040 6
imp 1041 6
all 1042
imp 1043 6
imp 1044 6
all 1045
imp 1046 6
imp 1047 728
imp 1048 6
imp 1049 6
imp 1010 1050
imp 1051 6
imp 1052 6
all 1053
imp 1054 6
imp 1055 6
all 1056
imp 1057 6
imp 1058 6
all 1059
imp 1060 6
imp 1061 6
all 1062
imp 1063 6
imp 1009 1064
imp 1065 6
imp 1005 1066
imp 1067 6
imp 1068 760
imp 1069 6
imp 1070 6
all 1071
imp 1072 6
= 92 131
imp 1074 6
all 1075
imp 1076 6
imp 1077 11
+ 131 2
= 1079 4
imp 1080 6
all 1081
imp 1082 6
+ 522 19
= 1084 18
= 44 1019
imp 1086 6
all 1087
imp 1088 6
imp 1089 87
all 1090
all 1091
v n17
s 1093
* 1094 26
s 1095
= 130 1096
imp 1097 6
all 1098
imp 1099 6
* 2 1096
+ 1101 58
= 33 1102
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
imp 1100 1107
imp 1108 6
imp 1109 6
imp 1092 1110
imp 1111 6
imp 1112 6
imp 42 1113
imp 1114 6
imp 1115 6
all 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 204
imp 1122 6
imp 1123 6
imp 801 1124
imp 1125 6
imp 1126 6
imp 1085 1127
imp 1128 6
imp 1129 6
all 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 6
all 1139
imp 1140 6
imp 1083 1141
imp 1142 6
imp 1078 1143
imp 1144 6
imp 1145 316
imp 1146 6
imp 1147 6
imp 1073 1148
imp 1149 6
imp 1150 6
all 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 892
imp 1157 6
imp 1158 6
imp 651 1159
imp 1160 6
imp 1161 6
all 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 999 1167
all 1168
imp 1169 6
imp 995 1170
imp 1171 6
imp 1172 6
imp 616 1173
imp 1174 6
imp 1175 6
all 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
s 18
+ 1182 2
= 1183 169
imp 1184 6
all 1185
imp 1186 6
imp 1187 11
= 658 18
imp 1189 6
all 1190
imp 1191 6
= 663 131
= 44 809
imp 1194 6
all 1195
imp 1196 6
imp 1197 87
all 1198
all 1199
s 522
* 1201 26
s 1202
= 92 1203
imp 1204 6
all 1205
imp 1206 6
* 2 1203
+ 1208 4
= 33 1209
imp 1210 6
all 1211
imp 1212 6
imp 1213 6
imp 1207 1214
imp 1215 6
imp 1216 6
imp 1200 1217
imp 1218 6
imp 1219 6
imp 42 1220
imp 1221 6
imp 1222 6
all 1223
imp 1224 6
imp 1225 6
all 1226
imp 1227 6
imp 1228 728
imp 1229 6
imp 1230 6
imp 1193 1231
imp 1232 6
imp 1233 6
all 1234
imp 1235 6
imp 1236 6
all 1237
imp 1238 6
imp 1239 6
all 1240
imp 1241 6
imp 1242 6
all 1243
imp 1244 6
imp 1192 1245
imp 1246 6
imp 1188 1247
imp 1248 6
imp 1249 760
imp 1250 6
imp 1251 6
all 1252
imp 1253 6
= 92 169
imp 1255 6
all 1256
imp 1257 6
imp 1258 11
= 658 4
imp 1260 6
all 1261
imp 1262 6
= 663 18
imp 801 728
imp 1265 6
imp 1266 6
imp 1264 1267
imp 1268 6
imp 1269 6
all 1270
imp 1271 6
imp 1272 6
all 1273
imp 1274 6
imp 1275 6
all 1276
imp 1277 6
imp 1278 6
all 1279
imp 1280 6
imp 1263 1281
imp 1282 6
imp 1259 1283
imp 1284 6
imp 1285 316
imp 1286 6
imp 1287 6
imp 1254 1288
imp 1289 6
imp 1290 6
all 1291
imp 1292 6
imp 1293 6
all 1294
imp 1295 6
+ 58 19
s 1297
+ 1298 2
s 91
* 1300 26
s 1301
= 1299 1302
imp 1303 6
all 1304
imp 1305 6
* 2 1302
+ 1307 1297
= 33 1308
imp 1309 6
all 1310
imp 1311 6
imp 1312 6
imp 1306 1313
imp 1314 6
= 51 170
imp 1316 6
all 1317
imp 1318 6
imp 1319 1167
all 1320
imp 1321 6
imp 1315 1322
imp 1323 6
imp 1324 6
imp 616 1325
imp 1326 6
imp 1327 6
all 1328
imp 1329 6
imp 1330 6
all 1331
imp 1332 6
imp 1296 1333
imp 1181 1334
all 1335
all 1336
all 1337
all 1338
all 1339
imp 1068 935
imp 1341 6
imp 1342 6
all 1343
imp 1344 6
imp 1345 1148
imp 1346 6
imp 1347 6
all 1348
imp 1349 6
imp 1350 6
all 1351
imp 1352 6
imp 1353 892
imp 1354 6
imp 1355 6
imp 651 1356
imp 1357 6
imp 1358 6
all 1359
imp 1360 6
imp 1361 6
all 1362
imp 1363 6
imp 999 1364
all 1365
imp 1366 6
imp 995 1367
imp 1368 6
imp 1369 6
imp 616 1370
imp 1371 6
imp 1372 6
all 1373
imp 1374 6
imp 1375 6
all 1376
imp 1377 6
imp 1249 935
imp 1379 6
imp 1380 6
all 1381
imp 1382 6
imp 1383 1288
imp 1384 6
imp 1385 6
all 1386
imp 1387 6
imp 1388 6
all 1389
imp 1390 6
imp 1319 1364
all 1392
imp 1393 6
imp 1315 1394
imp 1395 6
imp 1396 6
imp 616 1397
imp 1398 6
imp 1399 6
all 1400
imp 1401 6
imp 1402 6
all 1403
imp 1404 6
imp 1391 1405
imp 1378 1406
all 1407
all 1408
all 1409
all 1410
all 1411
imp 500 234
imp 498 237
imp 1414 6
imp 1413 1415
imp 1416 6
imp 1417 6
imp 494 1418
imp 1419 6
imp 1420 6
all 1421
imp 1422 6
imp 1423 583
imp 1424 6
imp 1425 6
all 1426
imp 1427 6
imp 1428 6
all 1429
imp 1430 6
= 26 10
imp 1431 1432
imp 434 1433
imp 362 1434
all 1435
all 1436
all 1437
all 1438
= 92 58
imp 1440 6
all 1441
imp 1442 6
imp 1443 237
+ 58 2
= 1445 4
imp 1446 6
all 1447
imp 1448 6
+ 0 19
= 1450 18
= 130 268
imp 1452 6
all 1453
imp 1454 6
+ 273 58
= 33 1456
imp 1457 6
all 1458
imp 1459 6
imp 1460 6
imp 1455 1461
imp 1462 6
imp 1463 6
imp 265 1464
imp 1465 6
imp 1466 6
imp 42 1467
imp 1468 6
imp 1469 6
all 1470
imp 1471 6
imp 1472 6
all 1473
imp 1474 6
* 198 169
= 1476 33
imp 1477 6
imp 197 1478
imp 1479 6
imp 1480 6
imp 1475 1481
imp 1482 6
imp 1483 6
imp 801 1484
imp 1485 6
imp 1486 6
imp 1451 1487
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
imp 1498 6
all 1499
imp 1500 6
imp 1449 1501
imp 1502 6
imp 1444 1503
imp 1504 6
* 1 26
s 1506
= 130 1507
imp 1508 6
all 1509
imp 1510 6
* 2 1507
+ 1512 58
= 33 1513
imp 1514 6
all 1515
imp 1516 6
imp 1517 6
imp 1511 1518
imp 1519 6
= 51 18
imp 1521 6
all 1522
imp 1523 6
imp 1524 1167
all 1525
imp 1526 6
imp 1520 1527
imp 1528 6
imp 1529 6
imp 616 1530
imp 1531 6
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
= 168 1507
imp 1539 6
all 1540
imp 1541 6
+ 1512 19
= 33 1543
imp 1544 6
all 1545
imp 1546 6
imp 1547 6
imp 1542 1548
imp 1549 6
imp 1524 1364
all 1551
imp 1552 6
imp 1550 1553
imp 1554 6
imp 1555 6
imp 616 1556
imp 1557 6
imp 1558 6
all 1559
imp 1560 6
imp 1561 6
all 1562
imp 1563 6
+ 26 33
= 1565 2
imp 1564 1566
imp 1538 1567
imp 1505 1568
imp 233 1569
imp 251 1570
all 1571
all 1572
all 1573
all 1574
all 1575
imp 1439 1576
imp 1412 1577
imp 1340 1578
imp 980 1579
imp 599 1580
imp 358 1581
imp 333 1582"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n7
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
= 2 10
imp 9 11
+ 4 2
= 13 0
imp 14 6
all 15
imp 16 6
v n8
v n3
+ 18 19
v n10
= 20 21
s 10
s 23
+ 24 2
v n1
* 23 26
s 27
= 25 28
imp 29 6
all 30
imp 31 6
v n2
* 2 28
+ 34 23
= 33 35
imp 36 6
all 37
imp 38 6
imp 39 6
imp 32 40
imp 41 6
s 33
+ 43 2
v n15
= 44 45
imp 46 6
all 47
imp 48 6
s 26
+ 50 2
* 43 19
s 52
= 51 53
imp 54 6
all 55
imp 56 6
v n4
* 2 53
+ 59 26
= 58 60
imp 61 6
all 62
imp 63 6
imp 64 6
imp 57 65
imp 66 6
* 43 26
s 68
+ 69 2
s 43
* 71 19
s 72
= 70 73
imp 74 6
all 75
imp 76 6
* 2 73
+ 78 68
= 58 79
imp 80 6
all 81
imp 82 6
imp 83 6
imp 77 84
imp 85 6
imp 67 86
imp 49 87
all 88
all 89
s 4
+ 91 2
v n13
s 93
* 94 26
s 95
= 92 96
imp 97 6
all 98
imp 99 6
* 2 96
+ 101 4
= 33 102
imp 103 6
all 104
imp 105 6
imp 106 6
imp 100 107
imp 108 6
imp 109 6
imp 90 110
imp 111 6
imp 112 6
imp 42 113
imp 114 6
imp 115 6
all 116
imp 117 6
imp 118 6
all 119
imp 120 6
= 44 93
imp 122 6
all 123
imp 124 6
imp 125 87
all 126
all 127
s 58
+ 129 2
v n11
s 131
* 132 26
s 133
= 130 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 58
= 33 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 147 6
imp 128 148
imp 149 6
imp 150 6
imp 42 151
imp 152 6
imp 153 6
all 154
imp 155 6
imp 156 6
all 157
imp 158 6
= 44 18
imp 160 6
all 161
imp 162 6
imp 163 87
all 164
all 165
s 19
+ 167 2
v n6
s 169
* 170 26
s 171
= 168 172
imp 173 6
all 174
imp 175 6
* 2 172
+ 177 19
= 33 178
imp 179 6
all 180
imp 181 6
imp 182 6
imp 176 183
imp 184 6
imp 185 6
imp 166 186
imp 187 6
imp 188 6
imp 42 189
imp 190 6
imp 191 6
all 192
imp 193 6
imp 194 6
all 195
imp 196 6
* 26 2
* 198 58
= 199 33
imp 200 6
imp 197 201
imp 202 6
imp 203 6
imp 159 204
imp 205 6
imp 206 6
imp 121 207
imp 208 6
imp 209 6
imp 22 210
imp 211 6
imp 212 6
all 213
imp 214 6
imp 215 6
all 216
imp 217 6
imp 218 6
all 219
imp 220 6
imp 221 6
all 222
imp 223 6
imp 17 224
imp 225 6
imp 12 226
imp 227 6
+ 2 2
= 4 229
imp 230 6
all 231
imp 232 6
= 33 2
imp 233 234
imp 233 6
= 33 10
imp 236 237
imp 238 6
imp 235 239
imp 240 6
imp 241 6
imp 228 242
imp 243 6
imp 244 6
all 245
imp 246 6
= 130 4
imp 248 6
all 249
imp 250 6
imp 251 11
= 13 58
imp 253 6
all 254
imp 255 6
= 20 0
v n12
= 44 258
imp 259 6
all 260
imp 261 6
imp 262 87
all 263
all 264
s 21
* 266 26
s 267
= 92 268
imp 269 6
all 270
imp 271 6
* 2 268
+ 273 4
= 33 274
imp 275 6
all 276
imp 277 6
imp 278 6
imp 272 279
imp 280 6
imp 281 6
imp 265 282
imp 283 6
imp 284 6
imp 42 285
imp 286 6
imp 287 6
all 288
imp 289 6
imp 290 6
all 291
imp 292 6
imp 293 207
imp 294 6
imp 295 6
imp 257 296
imp 297 6
imp 298 6
all 299
imp 300 6
imp 301 6
all 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 307 6
all 308
imp 309 6
imp 256 310
imp 311 6
imp 252 312
imp 313 6
= 33 198
imp 315 6
imp 314 316
imp 317 6
imp 318 6
imp 247 319
imp 320 6
imp 321 6
all 322
imp 323 6
imp 324 6
all 325
imp 326 6
imp 327 6
all 328
imp 329 6
all 330
all 331
all 332
imp 333 333
imp 236 234
imp 233 237
imp 336 6
imp 335 337
imp 338 6
imp 339 6
imp 228 340
imp 341 6
imp 342 6
all 343
imp 344 6
imp 345 319
imp 346 6
imp 347 6
all 348
imp 349 6
imp 350 6
all 351
imp 352 6
imp 353 6
all 354
imp 355 6
all 356
all 357
all 358
imp 359 359
= 58 229
imp 361 6
all 362
imp 363 6
= 130 19
imp 365 6
all 366
imp 367 6
imp 368 11
+ 19 2
= 370 58
imp 371 6
all 372
imp 373 6
+ 169 19
= 375 0
= 44 131
imp 377 6
all 378
imp 379 6
imp 380 87
all 381
all 382
v n9
s 384
* 385 26
s 386
= 130 387
imp 388 6
all 389
imp 390 6
* 2 387
+ 392 58
= 33 393
imp 394 6
all 395
imp 396 6
imp 397 6
imp 391 398
imp 399 6
imp 400 6
imp 383 401
imp 402 6
imp 403 6
imp 42 404
imp 405 6
imp 406 6
all 407
imp 408 6
imp 409 6
all 410
imp 411 6
imp 412 204
imp 413 6
imp 414 6
imp 293 415
imp 416 6
imp 417 6
imp 376 418
imp 419 6
imp 420 6
all 421
imp 422 6
imp 423 6
all 424
imp 425 6
imp 426 6
all 427
imp 428 6
imp 429 6
all 430
imp 431 6
imp 374 432
imp 433 6
imp 369 434
imp 435 6
= 3 0
imp 437 6
all 438
imp 439 6
imp 440 11
+ 0 2
= 442 0
imp 443 6
all 444
imp 445 6
+ 21 19
= 447 21
= 130 96
imp 449 6
all 450
imp 451 6
+ 101 58
= 33 453
imp 454 6
all 455
imp 456 6
imp 457 6
imp 452 458
imp 459 6
imp 460 6
imp 90 461
imp 462 6
imp 463 6
imp 42 464
imp 465 6
imp 466 6
all 467
imp 468 6
imp 469 6
all 470
imp 471 6
imp 472 204
imp 473 6
imp 474 6
imp 121 475
imp 476 6
imp 477 6
imp 448 478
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
imp 446 492
imp 493 6
imp 441 494
imp 495 6
= 0 229
imp 497 6
all 498
imp 499 6
imp 500 234
imp 500 6
imp 502 237
imp 503 6
imp 501 504
imp 505 6
imp 506 6
imp 496 507
imp 508 6
imp 509 6
all 510
imp 511 6
+ 170 2
= 513 4
imp 514 6
all 515
imp 516 6
imp 517 11
= 13 169
imp 519 6
all 520
imp 521 6
= 20 384
v n14
= 44 524
imp 525 6
all 526
imp 527 6
imp 528 87
all 529
all 530
s 258
* 532 26
s 533
= 92 534
imp 535 6
all 536
imp 537 6
* 2 534
+ 539 4
= 33 540
imp 541 6
all 542
imp 543 6
imp 544 6
imp 538 545
imp 546 6
imp 547 6
imp 531 548
imp 549 6
imp 550 6
imp 42 551
imp 552 6
imp 553 6
all 554
imp 555 6
imp 556 6
all 557
imp 558 6
imp 559 207
imp 560 6
imp 561 6
imp 523 562
imp 563 6
imp 564 6
all 565
imp 566 6
imp 567 6
all 568
imp 569 6
imp 570 6
all 571
imp 572 6
imp 573 6
all 574
imp 575 6
imp 522 576
imp 577 6
imp 518 578
imp 579 6
= 19 198
imp 581 6
imp 580 582
imp 583 6
imp 584 6
imp 512 585
imp 586 6
imp 587 6
all 588
imp 589 6
imp 590 6
all 591
imp 592 6
= 26 2
imp 593 594
imp 436 595
imp 364 596
all 597
all 598
all 599
all 600
imp 601 601
= 168 58
imp 603 6
all 604
imp 605 6
+ 23 2
= 607 28
imp 608 6
all 609
imp 610 6
+ 34 10
= 33 612
imp 613 6
all 614
imp 615 6
imp 616 6
imp 611 617
imp 618 6
s 170
* 620 26
s 621
= 130 622
imp 623 6
all 624
imp 625 6
* 2 622
+ 627 58
= 33 628
imp 629 6
all 630
imp 631 6
imp 632 6
imp 626 633
imp 634 6
= 51 1
imp 636 6
all 637
imp 638 6
* 167 58
s 640
= 44 641
imp 642 6
all 643
imp 644 6
* 2 641
+ 646 33
= 4 647
imp 648 6
all 649
imp 650 6
imp 651 6
imp 645 652
imp 653 6
+ 532 2
= 655 169
imp 656 6
all 657
imp 658 6
imp 659 11
+ 169 2
= 661 258
imp 662 6
all 663
imp 664 6
+ 384 19
= 666 45
v n20
= 44 668
imp 669 6
all 670
imp 671 6
imp 672 87
all 673
all 674
v n18
s 676
* 677 26
s 678
= 92 679
imp 680 6
all 681
imp 682 6
* 2 679
+ 684 4
= 33 685
imp 686 6
all 687
imp 688 6
imp 689 6
imp 683 690
imp 691 6
imp 692 6
imp 675 693
imp 694 6
imp 695 6
imp 42 696
imp 697 6
imp 698 6
all 699
imp 700 6
imp 701 6
all 702
imp 703 6
= 130 534
imp 705 6
all 706
imp 707 6
+ 539 58
= 33 709
imp 710 6
all 711
imp 712 6
imp 713 6
imp 708 714
imp 715 6
imp 716 6
imp 531 717
imp 718 6
imp 719 6
imp 42 720
imp 721 6
imp 722 6
all 723
imp 724 6
imp 725 6
all 726
imp 727 6
imp 728 204
imp 729 6
imp 730 6
imp 704 731
imp 732 6
imp 733 6
imp 667 734
imp 735 6
imp 736 6
all 737
imp 738 6
imp 739 6
all 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 745 6
all 746
imp 747 6
imp 665 748
imp 749 6
imp 660 750
imp 751 6
= 169 229
imp 753 6
all 754
imp 755 6
imp 756 234
imp 756 6
imp 758 237
imp 759 6
imp 757 760
imp 761 6
imp 762 6
imp 752 763
imp 764 6
imp 765 6
all 766
imp 767 6
= 92 21
imp 769 6
all 770
imp 771 6
imp 772 11
+ 21 2
= 774 4
imp 775 6
all 776
imp 777 6
+ 93 19
= 779 18
= 92 134
imp 781 6
all 782
imp 783 6
+ 139 4
= 33 785
imp 786 6
all 787
imp 788 6
imp 789 6
imp 784 790
imp 791 6
imp 792 6
imp 128 793
imp 794 6
imp 795 6
imp 42 796
imp 797 6
imp 798 6
all 799
imp 800 6
imp 801 6
all 802
imp 803 6
= 44 676
imp 805 6
all 806
imp 807 6
imp 808 87
all 809
all 810
v n16
s 812
* 813 26
s 814
= 130 815
imp 816 6
all 817
imp 818 6
* 2 815
+ 820 58
= 33 821
imp 822 6
all 823
imp 824 6
imp 825 6
imp 819 826
imp 827 6
imp 828 6
imp 811 829
imp 830 6
imp 831 6
imp 42 832
imp 833 6
imp 834 6
all 835
imp 836 6
imp 837 6
all 838
imp 839 6
imp 840 204
imp 841 6
imp 842 6
imp 804 843
imp 844 6
imp 845 6
imp 780 846
imp 847 6
imp 848 6
all 849
imp 850 6
imp 851 6
all 852
imp 853 6
imp 854 6
all 855
imp 856 6
imp 857 6
all 858
imp 859 6
imp 778 860
imp 861 6
imp 773 862
imp 863 6
imp 864 316
imp 865 6
imp 866 6
imp 768 867
imp 868 6
imp 869 6
all 870
imp 871 6
imp 872 6
all 873
imp 874 6
+ 33 26
s 876
+ 877 2
s 167
* 879 58
s 880
= 878 881
imp 882 6
all 883
imp 884 6
* 2 881
+ 886 876
= 4 887
imp 888 6
all 889
imp 890 6
imp 891 6
imp 885 892
imp 893 6
imp 894 6
imp 875 895
imp 896 6
imp 897 6
imp 654 898
imp 899 6
imp 900 6
all 901
imp 902 6
imp 903 6
all 904
imp 905 6
imp 639 906
all 907
imp 908 6
imp 635 909
imp 910 6
imp 911 6
imp 619 912
imp 913 6
imp 914 6
all 915
imp 916 6
imp 917 6
all 918
imp 919 6
= 168 622
imp 921 6
all 922
imp 923 6
+ 627 19
= 33 925
imp 926 6
all 927
imp 928 6
imp 929 6
imp 924 930
imp 931 6
imp 758 234
imp 756 237
imp 934 6
imp 933 935
imp 936 6
imp 937 6
imp 752 938
imp 939 6
imp 940 6
all 941
imp 942 6
imp 943 867
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 895
imp 952 6
imp 953 6
imp 654 954
imp 955 6
imp 956 6
all 957
imp 958 6
imp 959 6
all 960
imp 961 6
imp 639 962
all 963
imp 964 6
imp 932 965
imp 966 6
imp 967 6
imp 619 968
imp 969 6
imp 970 6
all 971
imp 972 6
imp 973 6
all 974
imp 975 6
imp 976 594
imp 920 977
imp 606 978
all 979
all 980
all 981
all 982
imp 983 983
* 91 26
s 985
= 130 986
imp 987 6
all 988
imp 989 6
* 2 986
+ 991 58
= 33 992
imp 993 6
all 994
imp 995 6
imp 996 6
imp 990 997
imp 998 6
= 51 169
imp 1000 6
all 1001
imp 1002 6
+ 94 2
= 1004 169
imp 1005 6
all 1006
imp 1007 6
imp 1008 11
= 661 93
imp 1010 6
all 1011
imp 1012 6
= 666 812
v n21
= 44 1015
imp 1016 6
all 1017
imp 1018 6
imp 1019 87
all 1020
all 1021
v n19
s 1023
* 1024 26
s 1025
= 92 1026
imp 1027 6
all 1028
imp 1029 6
* 2 1026
+ 1031 4
= 33 1032
imp 1033 6
all 1034
imp 1035 6
imp 1036 6
imp 1030 1037
imp 1038 6
imp 1039 6
imp 1022 1040
imp 1041 6
imp 1042 6
imp 42 1043
imp 1044 6
imp 1045 6
all 1046
imp 1047 6
imp 1048 6
all 1049
imp 1050 6
imp 1051 731
imp 1052 6
imp 1053 6
imp 1014 1054
imp 1055 6
imp 1056 6
all 1057
imp 1058 6
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
all 1063
imp 1064 6
imp 1065 6
all 1066
imp 1067 6
imp 1013 1068
imp 1069 6
imp 1009 1070
imp 1071 6
imp 1072 763
imp 1073 6
imp 1074 6
all 1075
imp 1076 6
= 92 131
imp 1078 6
all 1079
imp 1080 6
imp 1081 11
+ 131 2
= 1083 4
imp 1084 6
all 1085
imp 1086 6
+ 524 19
= 1088 18
= 44 1023
imp 1090 6
all 1091
imp 1092 6
imp 1093 87
all 1094
all 1095
v n17
s 1097
* 1098 26
s 1099
= 130 1100
imp 1101 6
all 1102
imp 1103 6
* 2 1100
+ 1105 58
= 33 1106
imp 1107 6
all 1108
imp 1109 6
imp 1110 6
imp 1104 1111
imp 1112 6
imp 1113 6
imp 1096 1114
imp 1115 6
imp 1116 6
imp 42 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 6
all 1123
imp 1124 6
imp 1125 204
imp 1126 6
imp 1127 6
imp 804 1128
imp 1129 6
imp 1130 6
imp 1089 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 6
all 1137
imp 1138 6
imp 1139 6
all 1140
imp 1141 6
imp 1142 6
all 1143
imp 1144 6
imp 1087 1145
imp 1146 6
imp 1082 1147
imp 1148 6
imp 1149 316
imp 1150 6
imp 1151 6
imp 1077 1152
imp 1153 6
imp 1154 6
all 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 895
imp 1161 6
imp 1162 6
imp 654 1163
imp 1164 6
imp 1165 6
all 1166
imp 1167 6
imp 1168 6
all 1169
imp 1170 6
imp 1003 1171
all 1172
imp 1173 6
imp 999 1174
imp 1175 6
imp 1176 6
imp 619 1177
imp 1178 6
imp 1179 6
all 1180
imp 1181 6
imp 1182 6
all 1183
imp 1184 6
s 18
+ 1186 2
= 1187 169
imp 1188 6
all 1189
imp 1190 6
imp 1191 11
= 661 18
imp 1193 6
all 1194
imp 1195 6
= 666 131
= 44 812
imp 1198 6
all 1199
imp 1200 6
imp 1201 87
all 1202
all 1203
s 524
* 1205 26
s 1206
= 92 1207
imp 1208 6
all 1209
imp 1210 6
* 2 1207
+ 1212 4
= 33 1213
imp 1214 6
all 1215
imp 1216 6
imp 1217 6
imp 1211 1218
imp 1219 6
imp 1220 6
imp 1204 1221
imp 1222 6
imp 1223 6
imp 42 1224
imp 1225 6
imp 1226 6
all 1227
imp 1228 6
imp 1229 6
all 1230
imp 1231 6
imp 1232 731
imp 1233 6
imp 1234 6
imp 1197 1235
imp 1236 6
imp 1237 6
all 1238
imp 1239 6
imp 1240 6
all 1241
imp 1242 6
imp 1243 6
all 1244
imp 1245 6
imp 1246 6
all 1247
imp 1248 6
imp 1196 1249
imp 1250 6
imp 1192 1251
imp 1252 6
imp 1253 763
imp 1254 6
imp 1255 6
all 1256
imp 1257 6
= 92 169
imp 1259 6
all 1260
imp 1261 6
imp 1262 11
= 661 4
imp 1264 6
all 1265
imp 1266 6
= 666 18
imp 804 731
imp 1269 6
imp 1270 6
imp 1268 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
imp 1276 6
all 1277
imp 1278 6
imp 1279 6
all 1280
imp 1281 6
imp 1282 6
all 1283
imp 1284 6
imp 1267 1285
imp 1286 6
imp 1263 1287
imp 1288 6
imp 1289 316
imp 1290 6
imp 1291 6
imp 1258 1292
imp 1293 6
imp 1294 6
all 1295
imp 1296 6
imp 1297 6
all 1298
imp 1299 6
+ 58 19
s 1301
+ 1302 2
s 91
* 1304 26
s 1305
= 1303 1306
imp 1307 6
all 1308
imp 1309 6
* 2 1306
+ 1311 1301
= 33 1312
imp 1313 6
all 1314
imp 1315 6
imp 1316 6
imp 1310 1317
imp 1318 6
= 51 170
imp 1320 6
all 1321
imp 1322 6
imp 1323 1171
all 1324
imp 1325 6
imp 1319 1326
imp 1327 6
imp 1328 6
imp 619 1329
imp 1330 6
imp 1331 6
all 1332
imp 1333 6
imp 1334 6
all 1335
imp 1336 6
imp 1300 1337
imp 1185 1338
all 1339
all 1340
all 1341
all 1342
all 1343
imp 1344 1344
imp 1072 938
imp 1346 6
imp 1347 6
all 1348
imp 1349 6
imp 1350 1152
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
imp 1355 6
all 1356
imp 1357 6
imp 1358 895
imp 1359 6
imp 1360 6
imp 654 1361
imp 1362 6
imp 1363 6
all 1364
imp 1365 6
imp 1366 6
all 1367
imp 1368 6
imp 1003 1369
all 1370
imp 1371 6
imp 999 1372
imp 1373 6
imp 1374 6
imp 619 1375
imp 1376 6
imp 1377 6
all 1378
imp 1379 6
imp 1380 6
all 1381
imp 1382 6
imp 1253 938
imp 1384 6
imp 1385 6
all 1386
imp 1387 6
imp 1388 1292
imp 1389 6
imp 1390 6
all 1391
imp 1392 6
imp 1393 6
all 1394
imp 1395 6
imp 1323 1369
all 1397
imp 1398 6
imp 1319 1399
imp 1400 6
imp 1401 6
imp 619 1402
imp 1403 6
imp 1404 6
all 1405
imp 1406 6
imp 1407 6
all 1408
imp 1409 6
imp 1396 1410
imp 1383 1411
all 1412
all 1413
all 1414
all 1415
all 1416
imp 1417 1417
imp 502 234
imp 500 237
imp 1420 6
imp 1419 1421
imp 1422 6
imp 1423 6
imp 496 1424
imp 1425 6
imp 1426 6
all 1427
imp 1428 6
imp 1429 585
imp 1430 6
imp 1431 6
all 1432
imp 1433 6
imp 1434 6
all 1435
imp 1436 6
= 26 10
imp 1437 1438
imp 436 1439
imp 364 1440
all 1441
all 1442
all 1443
all 1444
imp 1445 1445
+ 385 2
= 1447 384
imp 1448 6
all 1449
imp 1450 6
imp 1451 11
+ 384 2
= 1453 384
imp 1454 6
all 1455
imp 1456 6
+ 258 19
= 1458 258
= 44 1097
imp 1460 6
all 1461
imp 1462 6
imp 1463 87
all 1464
all 1465
s 45
* 1467 26
s 1468
= 92 1469
imp 1470 6
all 1471
imp 1472 6
* 2 1469
+ 1474 4
= 33 1475
imp 1476 6
all 1477
imp 1478 6
imp 1479 6
imp 1473 1480
imp 1481 6
imp 1482 6
imp 1466 1483
imp 1484 6
imp 1485 6
imp 42 1486
imp 1487 6
imp 1488 6
all 1489
imp 1490 6
imp 1491 6
all 1492
imp 1493 6
= 130 1469
imp 1495 6
all 1496
imp 1497 6
+ 1474 58
= 33 1499
imp 1500 6
all 1501
imp 1502 6
imp 1503 6
imp 1498 1504
imp 1505 6
imp 1506 6
imp 1466 1507
imp 1508 6
imp 1509 6
imp 42 1510
imp 1511 6
imp 1512 6
all 1513
imp 1514 6
imp 1515 6
all 1516
imp 1517 6
imp 1518 204
imp 1519 6
imp 1520 6
imp 1494 1521
imp 1522 6
imp 1523 6
imp 1459 1524
imp 1525 6
imp 1526 6
all 1527
imp 1528 6
imp 1529 6
all 1530
imp 1531 6
imp 1532 6
all 1533
imp 1534 6
imp 1535 6
all 1536
imp 1537 6
imp 1457 1538
imp 1539 6
imp 1452 1540
imp 1541 6
= 384 229
imp 1543 6
all 1544
imp 1545 6
imp 1546 234
imp 1546 6
imp 1548 237
imp 1549 6
imp 1547 1550
imp 1551 6
imp 1552 6
imp 1542 1553
imp 1554 6
imp 1555 6
all 1556
imp 1557 6
= 1187 0
imp 1559 6
all 1560
imp 1561 6
imp 1562 11
= 442 18
imp 1564 6
all 1565
imp 1566 6
= 447 131
imp 1232 475
imp 1569 6
imp 1570 6
imp 1568 1571
imp 1572 6
imp 1573 6
all 1574
imp 1575 6
imp 1576 6
all 1577
imp 1578 6
imp 1579 6
all 1580
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 1567 1585
imp 1586 6
imp 1563 1587
imp 1588 6
imp 1589 316
imp 1590 6
imp 1591 6
imp 1558 1592
imp 1593 6
imp 1594 6
all 1595
imp 1596 6
imp 1597 6
all 1598
imp 1599 6
imp 1600 6
all 1601
+ 266 2
= 1603 4
imp 1604 6
all 1605
imp 1606 6
imp 1607 11
= 13 21
imp 1609 6
all 1610
imp 1611 6
= 20 93
= 92 815
imp 1614 6
all 1615
imp 1616 6
+ 820 4
= 33 1618
imp 1619 6
all 1620
imp 1621 6
imp 1622 6
imp 1617 1623
imp 1624 6
imp 1625 6
imp 811 1626
imp 1627 6
imp 1628 6
imp 42 1629
imp 1630 6
imp 1631 6
all 1632
imp 1633 6
imp 1634 6
all 1635
imp 1636 6
imp 1637 207
imp 1638 6
imp 1639 6
imp 1613 1640
imp 1641 6
imp 1642 6
all 1643
imp 1644 6
imp 1645 6
all 1646
imp 1647 6
imp 1648 6
all 1649
imp 1650 6
imp 1651 6
all 1652
imp 1653 6
imp 1612 1654
imp 1655 6
imp 1608 1656
imp 1657 6
imp 1658 242
imp 1659 6
imp 1660 6
all 1661
imp 1662 6
= 130 18
imp 1664 6
all 1665
imp 1666 6
imp 1667 11
+ 18 2
= 1669 58
imp 1670 6
all 1671
imp 1672 6
+ 131 19
= 1674 0
= 130 1207
imp 1676 6
all 1677
imp 1678 6
+ 1212 58
= 33 1680
imp 1681 6
all 1682
imp 1683 6
imp 1684 6
imp 1679 1685
imp 1686 6
imp 1687 6
imp 1204 1688
imp 1689 6
imp 1690 6
imp 42 1691
imp 1692 6
imp 1693 6
all 1694
imp 1695 6
imp 1696 6
all 1697
imp 1698 6
imp 1699 204
imp 1700 6
imp 1701 6
imp 293 1702
imp 1703 6
imp 1704 6
imp 1675 1705
imp 1706 6
imp 1707 6
all 1708
imp 1709 6
imp 1710 6
all 1711
imp 1712 6
imp 1713 6
all 1714
imp 1715 6
imp 1716 6
all 1717
imp 1718 6
imp 1673 1719
imp 1720 6
imp 1668 1721
imp 1722 6
imp 1723 316
imp 1724 6
imp 1725 6
imp 1663 1726
imp 1727 6
imp 1728 6
all 1729
imp 1730 6
imp 1731 6
all 1732
imp 1733 6
imp 1734 6
all 1735
imp 1736 6
+ 132 2
= 1738 4
imp 1739 6
all 1740
imp 1741 6
imp 1742 11
= 13 131
imp 1744 6
all 1745
imp 1746 6
= 20 524
= 92 1100
imp 1749 6
all 1750
imp 1751 6
+ 1105 4
= 33 1753
imp 1754 6
all 1755
imp 1756 6
imp 1757 6
imp 1752 1758
imp 1759 6
imp 1760 6
imp 1096 1761
imp 1762 6
imp 1763 6
imp 42 1764
imp 1765 6
imp 1766 6
all 1767
imp 1768 6
imp 1769 6
all 1770
imp 1771 6
imp 1772 207
imp 1773 6
imp 1774 6
imp 1748 1775
imp 1776 6
imp 1777 6
all 1778
imp 1779 6
imp 1780 6
all 1781
imp 1782 6
imp 1783 6
all 1784
imp 1785 6
imp 1786 6
all 1787
imp 1788 6
imp 1747 1789
imp 1790 6
imp 1743 1791
imp 1792 6
imp 1793 242
imp 1794 6
imp 1795 6
all 1796
imp 1797 6
imp 1798 319
imp 1799 6
imp 1800 6
all 1801
imp 1802 6
imp 1803 6
all 1804
imp 1805 6
imp 1806 6
all 1807
imp 1808 6
all 1809
hyp
mp 333 1811 1811
spec 332 58 1812
spec 1810 19 1813
spec 1737 58 1814
+ 33 19
= 1816 26
= 1603 21
imp 1818 6
all 1819
imp 1820 6
imp 1821 11
= 774 21
imp 1823 6
all 1824
imp 1825 6
= 779 93
imp 1637 843
imp 1828 6
imp 1829 6
imp 1827 1830
imp 1831 6
imp 1832 6
all 1833
imp 1834 6
imp 1835 6
all 1836
imp 1837 6
imp 1838 6
all 1839
imp 1840 6
imp 1841 6
all 1842
imp 1843 6
imp 1826 1844
imp 1845 6
imp 1822 1846
imp 1847 6
= 21 229
imp 1849 6
all 1850
imp 1851 6
imp 1852 6
imp 1853 234
imp 1852 237
imp 1855 6
imp 1854 1856
imp 1857 6
imp 1858 6
imp 1848 1859
imp 1860 6
imp 1861 6
all 1862
imp 1863 6
= 1447 18
imp 1865 6
all 1866
imp 1867 6
imp 1868 11
= 1669 384
imp 1870 6
all 1871
imp 1872 6
= 1674 258
imp 1494 1702
imp 1875 6
imp 1876 6
imp 1874 1877
imp 1878 6
imp 1879 6
all 1880
imp 1881 6
imp 1882 6
all 1883
imp 1884 6
imp 1885 6
all 1886
imp 1887 6
imp 1888 6
all 1889
imp 1890 6
imp 1873 1891
imp 1892 6
imp 1869 1893
imp 1894 6
imp 1895 316
imp 1896 6
imp 1897 6
imp 1864 1898
imp 1899 6
imp 1900 6
all 1901
imp 1902 6
imp 1903 6
all 1904
imp 1905 6
imp 1906 6
all 1907
imp 1793 340
imp 1909 6
imp 1910 6
all 1911
imp 1912 6
= 130 384
imp 1914 6
all 1915
imp 1916 6
imp 1917 11
= 1453 58
imp 1919 6
all 1920
imp 1921 6
= 1458 0
imp 293 1521
imp 1924 6
imp 1925 6
imp 1923 1926
imp 1927 6
imp 1928 6
all 1929
imp 1930 6
imp 1931 6
all 1932
imp 1933 6
imp 1934 6
all 1935
imp 1936 6
imp 1937 6
all 1938
imp 1939 6
imp 1922 1940
imp 1941 6
imp 1918 1942
imp 1943 6
imp 1944 316
imp 1945 6
imp 1946 6
imp 1913 1947
imp 1948 6
imp 1949 6
all 1950
imp 1951 6
imp 1952 6
all 1953
imp 1954 6
imp 1955 6
all 1956
imp 1957 6
= 655 4
imp 1959 6
all 1960
imp 1961 6
imp 1962 11
= 13 258
imp 1964 6
all 1965
imp 1966 6
= 20 45
imp 704 207
imp 1969 6
imp 1970 6
imp 1968 1971
imp 1972 6
imp 1973 6
all 1974
imp 1975 6
imp 1976 6
all 1977
imp 1978 6
imp 1979 6
all 1980
imp 1981 6
imp 1982 6
all 1983
imp 1984 6
imp 1967 1985
imp 1986 6
imp 1963 1987
imp 1988 6
imp 1989 340
imp 1990 6
imp 1991 6
all 1992
imp 1993 6
imp 1994 319
imp 1995 6
imp 1996 6
all 1997
imp 1998 6
imp 1999 6
all 2000
imp 2001 6
imp 2002 6
all 2003
imp 2004 6
all 2005
mp 359 1811 1811
spec 358 4 2007
spec 2006 58 2008
spec 1958 4 2009
+ 19 58
= 2011 33
+ 58 4
= 2013 2
+ 19 26
+ 58 33
= 2016 2
+ 33 2
= 370 19
= 2 26
= 3 169
imp 2021 6
all 2022
imp 2023 6
= 58 10
imp 2024 2025
= 661 0
imp 2027 6
all 2028
imp 2029 6
= 666 21
* 198 18
= 2032 33
imp 2033 6
imp 197 2034
imp 2035 6
imp 2036 6
imp 728 2037
imp 2038 6
imp 2039 6
imp 121 2040
imp 2041 6
imp 2042 6
imp 2031 2043
imp 2044 6
imp 2045 6
all 2046
imp 2047 6
imp 2048 6
all 2049
imp 2050 6
imp 2051 6
all 2052
imp 2053 6
imp 2054 6
all 2055
imp 2056 6
imp 2030 2057
imp 2058 6
imp 2026 2059
imp 2060 6
= 18 229
imp 2062 6
all 2063
imp 2064 6
= 1738 131
imp 2066 6
all 2067
imp 2068 6
imp 2069 11
= 1083 131
imp 2071 6
all 2072
imp 2073 6
= 1088 524
imp 1772 1128
imp 2076 6
imp 2077 6
imp 2075 2078
imp 2079 6
imp 2080 6
all 2081
imp 2082 6
imp 2083 6
all 2084
imp 2085 6
imp 2086 6
all 2087
imp 2088 6
imp 2089 6
all 2090
imp 2091 6
imp 2074 2092
imp 2093 6
imp 2070 2094
imp 2095 6
= 131 229
imp 2097 6
all 2098
imp 2099 6
imp 2100 6
imp 2101 234
imp 2100 237
imp 2103 6
imp 2102 2104
imp 2105 6
imp 2106 6
imp 2096 2107
imp 2108 6
imp 2109 6
all 2110
imp 2111 6
= 1603 384
imp 2113 6
all 2114
imp 2115 6
imp 2116 11
= 1453 21
imp 2118 6
all 2119
imp 2120 6
= 1458 93
imp 1637 1521
imp 2123 6
imp 2124 6
imp 2122 2125
imp 2126 6
imp 2127 6
all 2128
imp 2129 6
imp 2130 6
all 2131
imp 2132 6
imp 2133 6
all 2134
imp 2135 6
imp 2136 6
all 2137
imp 2138 6
imp 2121 2139
imp 2140 6
imp 2117 2141
imp 2142 6
imp 2143 582
imp 2144 6
imp 2145 6
imp 2112 2146
imp 2147 6
imp 2148 6
all 2149
imp 2150 6
imp 2151 6
all 2152
imp 2153 6
imp 2154 1438
imp 1589 2155
imp 2065 2156
= 655 258
imp 2158 6
all 2159
imp 2160 6
imp 2161 11
+ 258 2
= 2163 258
imp 2164 6
all 2165
imp 2166 6
+ 45 19
= 2168 45
= 130 679
imp 2170 6
all 2171
imp 2172 6
+ 684 58
= 33 2174
imp 2175 6
all 2176
imp 2177 6
imp 2178 6
imp 2173 2179
imp 2180 6
imp 2181 6
imp 675 2182
imp 2183 6
imp 2184 6
imp 42 2185
imp 2186 6
imp 2187 6
all 2188
imp 2189 6
imp 2190 6
all 2191
imp 2192 6
imp 2193 204
imp 2194 6
imp 2195 6
imp 704 2196
imp 2197 6
imp 2198 6
imp 2169 2199
imp 2200 6
imp 2201 6
all 2202
imp 2203 6
imp 2204 6
all 2205
imp 2206 6
imp 2207 6
all 2208
imp 2209 6
imp 2210 6
all 2211
imp 2212 6
imp 2167 2213
imp 2214 6
imp 2162 2215
imp 2216 6
= 258 229
imp 2218 6
all 2219
imp 2220 6
imp 2221 6
imp 2222 234
imp 2221 237
imp 2224 6
imp 2223 2225
imp 2226 6
imp 2227 6
imp 2217 2228
imp 2229 6
imp 2230 6
all 2231
imp 2232 6
= 1738 21
imp 2234 6
all 2235
imp 2236 6
imp 2237 11
= 774 131
imp 2239 6
all 2240
imp 2241 6
= 779 524
imp 1772 843
imp 2244 6
imp 2245 6
imp 2243 2246
imp 2247 6
imp 2248 6
all 2249
imp 2250 6
imp 2251 6
all 2252
imp 2253 6
imp 2254 6
all 2255
imp 2256 6
imp 2257 6
all 2258
imp 2259 6
imp 2242 2260
imp 2261 6
imp 2238 2262
imp 2263 6
imp 2264 582
imp 2265 6
imp 2266 6
imp 2233 2267
imp 2268 6
imp 2269 6
all 2270
imp 2271 6
imp 2272 6
all 2273
imp 2274 6
imp 2275 1438
imp 1895 2276
imp 1546 2277
all 2278
= 1603 19
imp 2280 6
all 2281
imp 2282 6
imp 2283 11
= 370 21
imp 2285 6
all 2286
imp 2287 6
= 375 93
imp 1637 415
imp 2290 6
imp 2291 6
imp 2289 2292
imp 2293 6
imp 2294 6
all 2295
imp 2296 6
imp 2297 6
all 2298
imp 2299 6
imp 2300 6
all 2301
imp 2302 6
imp 2303 6
all 2304
imp 2305 6
imp 2288 2306
imp 2307 6
imp 2284 2308
imp 2309 6
= 1004 93
imp 2311 6
all 2312
imp 2313 6
imp 2314 11
+ 93 2
= 2316 93
imp 2317 6
all 2318
imp 2319 6
+ 812 19
= 2321 812
= 130 1026
imp 2323 6
all 2324
imp 2325 6
+ 1031 58
= 33 2327
imp 2328 6
all 2329
imp 2330 6
imp 2331 6
imp 2326 2332
imp 2333 6
imp 2334 6
imp 1022 2335
imp 2336 6
imp 2337 6
imp 42 2338
imp 2339 6
imp 2340 6
all 2341
imp 2342 6
imp 2343 6
all 2344
imp 2345 6
imp 2346 204
imp 2347 6
imp 2348 6
imp 1051 2349
imp 2350 6
imp 2351 6
imp 2322 2352
imp 2353 6
imp 2354 6
all 2355
imp 2356 6
imp 2357 6
all 2358
imp 2359 6
imp 2360 6
all 2361
imp 2362 6
imp 2363 6
all 2364
imp 2365 6
imp 2320 2366
imp 2367 6
imp 2315 2368
imp 2369 6
= 93 229
imp 2371 6
all 2372
imp 2373 6
imp 2374 6
imp 2375 234
imp 2374 237
imp 2377 6
imp 2376 2378
imp 2379 6
imp 2380 6
imp 2370 2381
imp 2382 6
imp 2383 6
all 2384
imp 2385 6
imp 1989 582
imp 2387 6
imp 2388 6
imp 2386 2389
imp 2390 6
imp 2391 6
all 2392
imp 2393 6
imp 2394 6
all 2395
imp 2396 6
imp 2397 1438
imp 2310 2398
imp 1852 2399
all 2400
all 2401
mp 1445 1811 1811
spec 1444 169 2403
spec 2402 4 2404
spec 2279 2 2405
spec 2157 58 2406
mp 500 2407 1811
mp 2061 2408 1811
mp 1906 2409 1811
refl 2
law 2411
subst 2020 2 10 2410 2412
add0 33
law 2414
subst 2019 10 2 2413 2415
+ 4 19
s 2417
+ 2418 2
s 385
* 2420 26
s 2421
= 2419 2422
imp 2423 6
all 2424
imp 2425 6
* 2 2422
+ 2427 2417
= 33 2428
imp 2429 6
all 2430
imp 2431 6
imp 2432 6
imp 2426 2433
imp 2434 6
= 51 266
imp 2436 6
all 2437
imp 2438 6
+ 1467 2
= 2440 169
imp 2441 6
all 2442
imp 2443 6
imp 2444 11
= 661 45
imp 2446 6
all 2447
imp 2448 6
= 666 676
v n23
= 44 2451
imp 2452 6
all 2453
imp 2454 6
imp 2455 87
all 2456
all 2457
s 1015
* 2459 26
s 2460
= 92 2461
imp 2462 6
all 2463
imp 2464 6
* 2 2461
+ 2466 4
= 33 2467
imp 2468 6
all 2469
imp 2470 6
imp 2471 6
imp 2465 2472
imp 2473 6
imp 2474 6
imp 2458 2475
imp 2476 6
imp 2477 6
imp 42 2478
imp 2479 6
imp 2480 6
all 2481
imp 2482 6
imp 2483 6
all 2484
imp 2485 6
imp 2486 731
imp 2487 6
imp 2488 6
imp 2450 2489
imp 2490 6
imp 2491 6
all 2492
imp 2493 6
imp 2494 6
all 2495
imp 2496 6
imp 2497 6
all 2498
imp 2499 6
imp 2500 6
all 2501
imp 2502 6
imp 2449 2503
imp 2504 6
imp 2445 2505
imp 2506 6
imp 2507 938
imp 2508 6
imp 2509 6
all 2510
imp 2511 6
= 92 93
imp 2513 6
all 2514
imp 2515 6
imp 2516 11
= 2316 4
imp 2518 6
all 2519
imp 2520 6
= 2321 18
imp 804 2349
imp 2523 6
imp 2524 6
imp 2522 2525
imp 2526 6
imp 2527 6
all 2528
imp 2529 6
imp 2530 6
all 2531
imp 2532 6
imp 2533 6
all 2534
imp 2535 6
imp 2536 6
all 2537
imp 2538 6
imp 2521 2539
imp 2540 6
imp 2517 2541
imp 2542 6
imp 2543 316
imp 2544 6
imp 2545 6
imp 2512 2546
imp 2547 6
imp 2548 6
all 2549
imp 2550 6
imp 2551 6
all 2552
imp 2553 6
imp 2554 895
imp 2555 6
imp 2556 6
imp 654 2557
imp 2558 6
imp 2559 6
all 2560
imp 2561 6
imp 2562 6
all 2563
imp 2564 6
imp 2439 2565
all 2566
imp 2567 6
imp 2435 2568
imp 2569 6
imp 2570 6
imp 619 2571
imp 2572 6
imp 2573 6
all 2574
imp 2575 6
imp 2576 6
all 2577
imp 2578 6
+ 169 58
s 2580
+ 2581 2
= 2582 2422
imp 2583 6
all 2584
imp 2585 6
+ 2427 2580
= 33 2587
imp 2588 6
all 2589
imp 2590 6
imp 2591 6
imp 2586 2592
imp 2593 6
imp 2507 763
imp 2595 6
imp 2596 6
all 2597
imp 2598 6
imp 2599 2546
imp 2600 6
imp 2601 6
all 2602
imp 2603 6
imp 2604 6
all 2605
imp 2606 6
imp 2607 895
imp 2608 6
imp 2609 6
imp 654 2610
imp 2611 6
imp 2612 6
all 2613
imp 2614 6
imp 2615 6
all 2616
imp 2617 6
imp 2439 2618
all 2619
imp 2620 6
imp 2594 2621
imp 2622 6
imp 2623 6
imp 619 2624
imp 2625 6
imp 2626 6
all 2627
imp 2628 6
imp 2629 6
all 2630
imp 2631 6
= 513 0
imp 2633 6
all 2634
imp 2635 6
= 3 18
imp 2637 6
all 2638
imp 2639 6
+ 0 4
s 2641
+ 2642 2
s 266
* 2644 26
s 2645
= 2643 2646
imp 2647 6
all 2648
imp 2649 6
* 2 2646
+ 2651 2641
= 33 2652
imp 2653 6
all 2654
imp 2655 6
imp 2656 6
imp 2650 2657
imp 2658 6
= 51 132
imp 2660 6
all 2661
imp 2662 6
+ 813 2
= 2664 169
imp 2665 6
all 2666
imp 2667 6
imp 2668 11
= 661 812
imp 2670 6
all 2671
imp 2672 6
= 666 1023
v n24
= 44 2675
imp 2676 6
all 2677
imp 2678 6
imp 2679 87
all 2680
all 2681
v n22
s 2683
* 2684 26
s 2685
= 92 2686
imp 2687 6
all 2688
imp 2689 6
* 2 2686
+ 2691 4
= 33 2692
imp 2693 6
all 2694
imp 2695 6
imp 2696 6
imp 2690 2697
imp 2698 6
imp 2699 6
imp 2682 2700
imp 2701 6
imp 2702 6
imp 42 2703
imp 2704 6
imp 2705 6
all 2706
imp 2707 6
imp 2708 6
all 2709
imp 2710 6
imp 2711 731
imp 2712 6
imp 2713 6
imp 2674 2714
imp 2715 6
imp 2716 6
all 2717
imp 2718 6
imp 2719 6
all 2720
imp 2721 6
imp 2722 6
all 2723
imp 2724 6
imp 2725 6
all 2726
imp 2727 6
imp 2673 2728
imp 2729 6
imp 2669 2730
imp 2731 6
imp 2732 763
imp 2733 6
imp 2734 6
all 2735
imp 2736 6
= 92 524
imp 2738 6
all 2739
imp 2740 6
imp 2741 11
+ 524 2
= 2743 4
imp 2744 6
all 2745
imp 2746 6
+ 1097 19
= 2748 18
= 44 2683
imp 2750 6
all 2751
imp 2752 6
imp 2753 87
all 2754
all 2755
s 668
* 2757 26
s 2758
= 130 2759
imp 2760 6
all 2761
imp 2762 6
* 2 2759
+ 2764 58
= 33 2765
imp 2766 6
all 2767
imp 2768 6
imp 2769 6
imp 2763 2770
imp 2771 6
imp 2772 6
imp 2756 2773
imp 2774 6
imp 2775 6
imp 42 2776
imp 2777 6
imp 2778 6
all 2779
imp 2780 6
imp 2781 6
all 2782
imp 2783 6
imp 2784 204
imp 2785 6
imp 2786 6
imp 804 2787
imp 2788 6
imp 2789 6
imp 2749 2790
imp 2791 6
imp 2792 6
all 2793
imp 2794 6
imp 2795 6
all 2796
imp 2797 6
imp 2798 6
all 2799
imp 2800 6
imp 2801 6
all 2802
imp 2803 6
imp 2747 2804
imp 2805 6
imp 2742 2806
imp 2807 6
imp 2808 316
imp 2809 6
imp 2810 6
imp 2737 2811
imp 2812 6
imp 2813 6
all 2814
imp 2815 6
imp 2816 6
all 2817
imp 2818 6
imp 2819 895
imp 2820 6
imp 2821 6
imp 654 2822
imp 2823 6
imp 2824 6
all 2825
imp 2826 6
imp 2827 6
all 2828
imp 2829 6
imp 2663 2830
all 2831
imp 2832 6
imp 2659 2833
imp 2834 6
imp 2835 6
imp 619 2836
imp 2837 6
imp 2838 6
all 2839
imp 2840 6
imp 2841 6
all 2842
imp 2843 6
= 168 2646
imp 2845 6
all 2846
imp 2847 6
+ 2651 19
= 33 2849
imp 2850 6
all 2851
imp 2852 6
imp 2853 6
imp 2848 2854
imp 2855 6
imp 2732 938
imp 2857 6
imp 2858 6
all 2859
imp 2860 6
imp 2861 2811
imp 2862 6
imp 2863 6
all 2864
imp 2865 6
imp 2866 6
all 2867
imp 2868 6
imp 2869 895
imp 2870 6
imp 2871 6
imp 654 2872
imp 2873 6
imp 2874 6
all 2875
imp 2876 6
imp 2877 6
all 2878
imp 2879 6
imp 2663 2880
all 2881
imp 2882 6
imp 2856 2883
imp 2884 6
imp 2885 6
imp 619 2886
imp 2887 6
imp 2888 6
all 2889
imp 2890 6
imp 2891 6
all 2892
imp 2893 6
imp 2894 2017
imp 2844 2895
imp 2640 2896
= 1187 384
imp 2898 6
all 2899
imp 2900 6
s 132
* 2902 26
s 2903
= 130 2904
imp 2905 6
all 2906
imp 2907 6
* 2 2904
+ 2909 58
= 33 2910
imp 2911 6
all 2912
imp 2913 6
imp 2914 6
imp 2908 2915
imp 2916 6
= 51 532
imp 2918 6
all 2919
imp 2920 6
+ 1098 2
= 2922 169
imp 2923 6
all 2924
imp 2925 6
imp 2926 11
= 661 1097
imp 2928 6
all 2929
imp 2930 6
= 666 668
v n25
= 44 2933
imp 2934 6
all 2935
imp 2936 6
imp 2937 87
all 2938
all 2939
s 2451
* 2941 26
s 2942
= 92 2943
imp 2944 6
all 2945
imp 2946 6
* 2 2943
+ 2948 4
= 33 2949
imp 2950 6
all 2951
imp 2952 6
imp 2953 6
imp 2947 2954
imp 2955 6
imp 2956 6
imp 2940 2957
imp 2958 6
imp 2959 6
imp 42 2960
imp 2961 6
imp 2962 6
all 2963
imp 2964 6
imp 2965 6
all 2966
imp 2967 6
imp 2968 731
imp 2969 6
imp 2970 6
imp 2932 2971
imp 2972 6
imp 2973 6
all 2974
imp 2975 6
imp 2976 6
all 2977
imp 2978 6
imp 2979 6
all 2980
imp 2981 6
imp 2982 6
all 2983
imp 2984 6
imp 2931 2985
imp 2986 6
imp 2927 2987
imp 2988 6
imp 2989 763
imp 2990 6
imp 2991 6
all 2992
imp 2993 6
= 92 45
imp 2995 6
all 2996
imp 2997 6
imp 2998 11
+ 45 2
= 3000 4
imp 3001 6
all 3002
imp 3003 6
+ 676 19
= 3005 18
= 130 2461
imp 3007 6
all 3008
imp 3009 6
+ 2466 58
= 33 3011
imp 3012 6
all 3013
imp 3014 6
imp 3015 6
imp 3010 3016
imp 3017 6
imp 3018 6
imp 2458 3019
imp 3020 6
imp 3021 6
imp 42 3022
imp 3023 6
imp 3024 6
all 3025
imp 3026 6
imp 3027 6
all 3028
imp 3029 6
imp 3030 204
imp 3031 6
imp 3032 6
imp 804 3033
imp 3034 6
imp 3035 6
imp 3006 3036
imp 3037 6
imp 3038 6
all 3039
imp 3040 6
imp 3041 6
all 3042
imp 3043 6
imp 3044 6
all 3045
imp 3046 6
imp 3047 6
all 3048
imp 3049 6
imp 3004 3050
imp 3051 6
imp 2999 3052
imp 3053 6
imp 3054 316
imp 3055 6
imp 3056 6
imp 2994 3057
imp 3058 6
imp 3059 6
all 3060
imp 3061 6
imp 3062 6
all 3063
imp 3064 6
imp 3065 895
imp 3066 6
imp 3067 6
imp 654 3068
imp 3069 6
imp 3070 6
all 3071
imp 3072 6
imp 3073 6
all 3074
imp 3075 6
imp 2921 3076
all 3077
imp 3078 6
imp 2917 3079
imp 3080 6
imp 3081 6
imp 619 3082
imp 3083 6
imp 3084 6
all 3085
imp 3086 6
imp 3087 6
all 3088
imp 3089 6
= 168 2904
imp 3091 6
all 3092
imp 3093 6
+ 2909 19
= 33 3095
imp 3096 6
all 3097
imp 3098 6
imp 3099 6
imp 3094 3100
imp 3101 6
imp 2989 938
imp 3103 6
imp 3104 6
all 3105
imp 3106 6
imp 3107 3057
imp 3108 6
imp 3109 6
all 3110
imp 3111 6
imp 3112 6
all 3113
imp 3114 6
imp 3115 895
imp 3116 6
imp 3117 6
imp 654 3118
imp 3119 6
imp 3120 6
all 3121
imp 3122 6
imp 3123 6
all 3124
imp 3125 6
imp 2921 3126
all 3127
imp 3128 6
imp 3102 3129
imp 3130 6
imp 3131 6
imp 619 3132
imp 3133 6
imp 3134 6
all 3135
imp 3136 6
imp 3137 6
all 3138
imp 3139 6
imp 3140 594
imp 3090 3141
imp 2901 3142
all 3143
= 168 21
imp 3145 6
all 3146
imp 3147 6
s 532
* 3149 26
s 3150
= 130 3151
imp 3152 6
all 3153
imp 3154 6
* 2 3151
+ 3156 58
= 33 3157
imp 3158 6
all 3159
imp 3160 6
imp 3161 6
imp 3155 3162
imp 3163 6
= 51 94
imp 3165 6
all 3166
imp 3167 6
+ 677 2
= 3169 169
imp 3170 6
all 3171
imp 3172 6
imp 3173 11
= 661 676
imp 3175 6
all 3176
imp 3177 6
= 666 1015
v n26
= 44 3180
imp 3181 6
all 3182
imp 3183 6
imp 3184 87
all 3185
all 3186
s 2675
* 3188 26
s 3189
= 92 3190
imp 3191 6
all 3192
imp 3193 6
* 2 3190
+ 3195 4
= 33 3196
imp 3197 6
all 3198
imp 3199 6
imp 3200 6
imp 3194 3201
imp 3202 6
imp 3203 6
imp 3187 3204
imp 3205 6
imp 3206 6
imp 42 3207
imp 3208 6
imp 3209 6
all 3210
imp 3211 6
imp 3212 6
all 3213
imp 3214 6
imp 3215 731
imp 3216 6
imp 3217 6
imp 3179 3218
imp 3219 6
imp 3220 6
all 3221
imp 3222 6
imp 3223 6
all 3224
imp 3225 6
imp 3226 6
all 3227
imp 3228 6
imp 3229 6
all 3230
imp 3231 6
imp 3178 3232
imp 3233 6
imp 3174 3234
imp 3235 6
imp 3236 763
imp 3237 6
imp 3238 6
all 3239
imp 3240 6
imp 3241 867
imp 3242 6
imp 3243 6
all 3244
imp 3245 6
imp 3246 6
all 3247
imp 3248 6
imp 3249 895
imp 3250 6
imp 3251 6
imp 654 3252
imp 3253 6
imp 3254 6
all 3255
imp 3256 6
imp 3257 6
all 3258
imp 3259 6
imp 3168 3260
all 3261
imp 3262 6
imp 3164 3263
imp 3264 6
imp 3265 6
imp 619 3266
imp 3267 6
imp 3268 6
all 3269
imp 3270 6
imp 3271 6
all 3272
imp 3273 6
= 168 3151
imp 3275 6
all 3276
imp 3277 6
+ 3156 19
= 33 3279
imp 3280 6
all 3281
imp 3282 6
imp 3283 6
imp 3278 3284
imp 3285 6
imp 3236 938
imp 3287 6
imp 3288 6
all 3289
imp 3290 6
imp 3291 867
imp 3292 6
imp 3293 6
all 3294
imp 3295 6
imp 3296 6
all 3297
imp 3298 6
imp 3299 895
imp 3300 6
imp 3301 6
imp 654 3302
imp 3303 6
imp 3304 6
all 3305
imp 3306 6
imp 3307 6
all 3308
imp 3309 6
imp 3168 3310
all 3311
imp 3312 6
imp 3286 3313
imp 3314 6
imp 3315 6
imp 619 3316
imp 3317 6
imp 3318 6
all 3319
imp 3320 6
imp 3321 6
all 3322
imp 3323 6
imp 3324 594
imp 3274 3325
imp 3148 3326
all 3327
all 3328
mp 983 1811 1811
spec 982 169 3330
spec 3329 4 3331
spec 3144 2015 3332
spec 2897 2018 3333
mp 2636 3334 1811
imp 1852 234
imp 1853 237
imp 3337 6
imp 3336 3338
imp 3339 6
imp 3340 6
imp 1848 3341
imp 3342 6
imp 3343 6
all 3344
imp 3345 6
imp 1895 582
imp 3347 6
imp 3348 6
imp 3346 3349
imp 3350 6
imp 3351 6
all 3352
imp 3353 6
imp 3354 6
all 3355
imp 3356 6
= 513 387
imp 3358 6
all 3359
imp 3360 6
+ 392 169
= 33 3362
imp 3363 6
all 3364
imp 3365 6
imp 3366 6
imp 3361 3367
imp 3368 6
= 51 21
imp 3370 6
all 3371
imp 3372 6
imp 3373 2618
all 3374
imp 3375 6
imp 3369 3376
imp 3377 6
imp 3378 6
imp 619 3379
imp 3380 6
imp 3381 6
all 3382
imp 3383 6
imp 3384 6
all 3385
imp 3386 6
= 3 268
imp 3388 6
all 3389
imp 3390 6
+ 273 0
= 33 3392
imp 3393 6
all 3394
imp 3395 6
imp 3396 6
imp 3391 3397
imp 3398 6
= 51 131
imp 3400 6
all 3401
imp 3402 6
imp 3403 2830
all 3404
imp 3405 6
imp 3399 3406
imp 3407 6
imp 3408 6
imp 619 3409
imp 3410 6
imp 3411 6
all 3412
imp 3413 6
imp 3414 6
all 3415
imp 3416 6
imp 2100 234
imp 2101 237
imp 3419 6
imp 3418 3420
imp 3421 6
imp 3422 6
imp 2096 3423
imp 3424 6
imp 3425 6
all 3426
imp 3427 6
imp 2143 316
imp 3429 6
imp 3430 6
imp 3428 3431
imp 3432 6
imp 3433 6
all 3434
imp 3435 6
imp 3436 6
all 3437
imp 3438 6
+ 0 19
s 3440
+ 3441 2
= 3442 2646
imp 3443 6
all 3444
imp 3445 6
+ 2651 3440
= 33 3447
imp 3448 6
all 3449
imp 3450 6
imp 3451 6
imp 3446 3452
imp 3453 6
imp 3454 2833
imp 3455 6
imp 3456 6
imp 619 3457
imp 3458 6
imp 3459 6
all 3460
imp 3461 6
imp 3462 6
all 3463
imp 3464 6
imp 3439 3465
imp 3417 3466
= 51 258
imp 3468 6
all 3469
imp 3470 6
imp 3471 3076
all 3472
imp 3473 6
imp 147 3474
imp 3475 6
imp 3476 6
imp 619 3477
imp 3478 6
imp 3479 6
all 3480
imp 3481 6
imp 3482 6
all 3483
imp 3484 6
imp 2221 234
imp 2222 237
imp 3487 6
imp 3486 3488
imp 3489 6
imp 3490 6
imp 2217 3491
imp 3492 6
imp 3493 6
all 3494
imp 3495 6
imp 2264 316
imp 3497 6
imp 3498 6
imp 3496 3499
imp 3500 6
imp 3501 6
all 3502
imp 3503 6
imp 3504 6
all 3505
imp 3506 6
= 1303 2904
imp 3508 6
all 3509
imp 3510 6
+ 2909 1301
= 33 3512
imp 3513 6
all 3514
imp 3515 6
imp 3516 6
imp 3511 3517
imp 3518 6
imp 3519 3079
imp 3520 6
imp 3521 6
imp 619 3522
imp 3523 6
imp 3524 6
all 3525
imp 3526 6
imp 3527 6
all 3528
imp 3529 6
imp 3507 3530
imp 3485 3531
all 3532
= 92 812
imp 3534 6
all 3535
imp 3536 6
imp 3537 11
+ 812 2
= 3539 4
imp 3540 6
all 3541
imp 3542 6
+ 1023 19
= 3544 18
= 130 2686
imp 3546 6
all 3547
imp 3548 6
+ 2691 58
= 33 3550
imp 3551 6
all 3552
imp 3553 6
imp 3554 6
imp 3549 3555
imp 3556 6
imp 3557 6
imp 2682 3558
imp 3559 6
imp 3560 6
imp 42 3561
imp 3562 6
imp 3563 6
all 3564
imp 3565 6
imp 3566 6
all 3567
imp 3568 6
imp 3569 204
imp 3570 6
imp 3571 6
imp 804 3572
imp 3573 6
imp 3574 6
imp 3545 3575
imp 3576 6
imp 3577 6
all 3578
imp 3579 6
imp 3580 6
all 3581
imp 3582 6
imp 3583 6
all 3584
imp 3585 6
imp 3586 6
all 3587
imp 3588 6
imp 3543 3589
imp 3590 6
imp 3538 3591
imp 3592 6
imp 3593 316
imp 3594 6
imp 3595 6
imp 3241 3596
imp 3597 6
imp 3598 6
all 3599
imp 3600 6
imp 3601 6
all 3602
imp 3603 6
imp 3604 895
imp 3605 6
imp 3606 6
imp 654 3607
imp 3608 6
imp 3609 6
all 3610
imp 3611 6
imp 3612 6
all 3613
imp 3614 6
imp 1003 3615
all 3616
imp 3617 6
imp 999 3618
imp 3619 6
imp 3620 6
imp 619 3621
imp 3622 6
imp 3623 6
all 3624
imp 3625 6
imp 3626 6
all 3627
imp 3628 6
imp 1323 3615
all 3630
imp 3631 6
imp 1319 3632
imp 3633 6
imp 3634 6
imp 619 3635
imp 3636 6
imp 3637 6
all 3638
imp 3639 6
imp 3640 6
all 3641
imp 3642 6
imp 1160 3643
imp 3629 3644
all 3645
all 3646
+ 1024 2
= 3648 169
imp 3649 6
all 3650
imp 3651 6
imp 3652 11
= 661 1023
imp 3654 6
all 3655
imp 3656 6
= 666 2683
v n27
= 44 3659
imp 3660 6
all 3661
imp 3662 6
imp 3663 87
all 3664
all 3665
s 2933
* 3667 26
s 3668
= 92 3669
imp 3670 6
all 3671
imp 3672 6
* 2 3669
+ 3674 4
= 33 3675
imp 3676 6
all 3677
imp 3678 6
imp 3679 6
imp 3673 3680
imp 3681 6
imp 3682 6
imp 3666 3683
imp 3684 6
imp 3685 6
imp 42 3686
imp 3687 6
imp 3688 6
all 3689
imp 3690 6
imp 3691 6
all 3692
imp 3693 6
imp 3694 731
imp 3695 6
imp 3696 6
imp 3658 3697
imp 3698 6
imp 3699 6
all 3700
imp 3701 6
imp 3702 6
all 3703
imp 3704 6
imp 3705 6
all 3706
imp 3707 6
imp 3708 6
all 3709
imp 3710 6
imp 3657 3711
imp 3712 6
imp 3653 3713
imp 3714 6
imp 3715 763
imp 3716 6
imp 3717 6
all 3718
imp 3719 6
imp 3720 1152
imp 3721 6
imp 3722 6
all 3723
imp 3724 6
imp 3725 6
all 3726
imp 3727 6
imp 3728 895
imp 3729 6
imp 3730 6
imp 654 3731
imp 3732 6
imp 3733 6
all 3734
imp 3735 6
imp 3736 6
all 3737
imp 3738 6
imp 1003 3739
all 3740
imp 3741 6
imp 999 3742
imp 3743 6
imp 3744 6
imp 619 3745
imp 3746 6
imp 3747 6
all 3748
imp 3749 6
imp 3750 6
all 3751
imp 3752 6
+ 1205 2
= 3754 169
imp 3755 6
all 3756
imp 3757 6
imp 3758 11
= 661 524
imp 3760 6
all 3761
imp 3762 6
= 666 1097
= 92 2759
imp 3765 6
all 3766
imp 3767 6
+ 2764 4
= 33 3769
imp 3770 6
all 3771
imp 3772 6
imp 3773 6
imp 3768 3774
imp 3775 6
imp 3776 6
imp 2756 3777
imp 3778 6
imp 3779 6
imp 42 3780
imp 3781 6
imp 3782 6
all 3783
imp 3784 6
imp 3785 6
all 3786
imp 3787 6
imp 3788 731
imp 3789 6
imp 3790 6
imp 3764 3791
imp 3792 6
imp 3793 6
all 3794
imp 3795 6
imp 3796 6
all 3797
imp 3798 6
imp 3799 6
all 3800
imp 3801 6
imp 3802 6
all 3803
imp 3804 6
imp 3763 3805
imp 3806 6
imp 3759 3807
imp 3808 6
imp 3809 763
imp 3810 6
imp 3811 6
all 3812
imp 3813 6
imp 3814 1292
imp 3815 6
imp 3816 6
all 3817
imp 3818 6
imp 3819 6
all 3820
imp 3821 6
imp 1323 3739
all 3823
imp 3824 6
imp 1319 3825
imp 3826 6
imp 3827 6
imp 619 3828
imp 3829 6
imp 3830 6
all 3831
imp 3832 6
imp 3833 6
all 3834
imp 3835 6
imp 3822 3836
imp 3753 3837
all 3838
all 3839
all 3840
mp 1344 1811 1811
spec 1343 169 3842
spec 3841 4 3843
spec 3647 169 3844
spec 3533 19 3845
spec 3467 26 3846
mp 3387 3847 1811
mp 3357 3848 1811
mp 2632 3335 3849
= 92 387
imp 3851 6
all 3852
imp 3853 6
+ 392 4
= 33 3855
imp 3856 6
all 3857
imp 3858 6
imp 3859 6
imp 3854 3860
imp 3861 6
imp 3373 2565
all 3863
imp 3864 6
imp 3862 3865
imp 3866 6
imp 3867 6
imp 619 3868
imp 3869 6
imp 3870 6
all 3871
imp 3872 6
imp 3873 6
all 3874
imp 3875 6
= 513 268
imp 3877 6
all 3878
imp 3879 6
+ 273 169
= 33 3881
imp 3882 6
all 3883
imp 3884 6
imp 3885 6
imp 3880 3886
imp 3887 6
imp 3403 2880
all 3889
imp 3890 6
imp 3888 3891
imp 3892 6
imp 3893 6
imp 619 3894
imp 3895 6
imp 3896 6
all 3897
imp 3898 6
imp 3899 6
all 3900
imp 3901 6
imp 2112 3431
imp 3903 6
imp 3904 6
all 3905
imp 3906 6
imp 3907 6
all 3908
imp 3909 6
s 375
+ 3911 2
= 3912 2646
imp 3913 6
all 3914
imp 3915 6
+ 2651 375
= 33 3917
imp 3918 6
all 3919
imp 3920 6
imp 3921 6
imp 3916 3922
imp 3923 6
imp 3924 2883
imp 3925 6
imp 3926 6
imp 619 3927
imp 3928 6
imp 3929 6
all 3930
imp 3931 6
imp 3932 6
all 3933
imp 3934 6
imp 3910 3935
imp 3902 3936
imp 3471 3126
all 3938
imp 3939 6
imp 147 3940
imp 3941 6
imp 3942 6
imp 619 3943
imp 3944 6
imp 3945 6
all 3946
imp 3947 6
imp 3948 6
all 3949
imp 3950 6
imp 2233 3499
imp 3952 6
imp 3953 6
all 3954
imp 3955 6
imp 3956 6
all 3957
imp 3958 6
imp 3519 3129
imp 3960 6
imp 3961 6
imp 619 3962
imp 3963 6
imp 3964 6
all 3965
imp 3966 6
imp 3967 6
all 3968
imp 3969 6
imp 3959 3970
imp 3951 3971
all 3972
imp 3291 3596
imp 3974 6
imp 3975 6
all 3976
imp 3977 6
imp 3978 6
all 3979
imp 3980 6
imp 3981 895
imp 3982 6
imp 3983 6
imp 654 3984
imp 3985 6
imp 3986 6
all 3987
imp 3988 6
imp 3989 6
all 3990
imp 3991 6
imp 1003 3992
all 3993
imp 3994 6
imp 999 3995
imp 3996 6
imp 3997 6
imp 619 3998
imp 3999 6
imp 4000 6
all 4001
imp 4002 6
imp 4003 6
all 4004
imp 4005 6
imp 1323 3992
all 4007
imp 4008 6
imp 1319 4009
imp 4010 6
imp 4011 6
imp 619 4012
imp 4013 6
imp 4014 6
all 4015
imp 4016 6
imp 4017 6
all 4018
imp 4019 6
imp 1358 4020
imp 4006 4021
all 4022
all 4023
imp 3715 938
imp 4025 6
imp 4026 6
all 4027
imp 4028 6
imp 4029 1152
imp 4030 6
imp 4031 6
all 4032
imp 4033 6
imp 4034 6
all 4035
imp 4036 6
imp 4037 895
imp 4038 6
imp 4039 6
imp 654 4040
imp 4041 6
imp 4042 6
all 4043
imp 4044 6
imp 4045 6
all 4046
imp 4047 6
imp 1003 4048
all 4049
imp 4050 6
imp 999 4051
imp 4052 6
imp 4053 6
imp 619 4054
imp 4055 6
imp 4056 6
all 4057
imp 4058 6
imp 4059 6
all 4060
imp 4061 6
imp 3809 938
imp 4063 6
imp 4064 6
all 4065
imp 4066 6
imp 4067 1292
imp 4068 6
imp 4069 6
all 4070
imp 4071 6
imp 4072 6
all 4073
imp 4074 6
imp 1323 4048
all 4076
imp 4077 6
imp 1319 4078
imp 4079 6
imp 4080 6
imp 619 4081
imp 4082 6
imp 4083 6
all 4084
imp 4085 6
imp 4086 6
all 4087
imp 4088 6
imp 4075 4089
imp 4062 4090
all 4091
all 4092
all 4093
mp 1417 1811 1811
spec 1416 169 4095
spec 4094 4 4096
spec 4024 169 4097
spec 3973 33 4098
spec 3937 2 4099
mp 3876 4100 1811
mp 1906 4101 1811
mp 2579 3850 4102
subst 2017 2018 33 2416 4103
+ 58 2
= 4105 2016
= 2 4
= 2 33
= 58 198
imp 4109 6
imp 2143 4110
imp 4111 6
imp 4112 6
imp 3428 4113
imp 4114 6
imp 4115 6
all 4116
imp 4117 6
imp 4118 6
all 4119
imp 4120 6
imp 4121 234
imp 1589 4122
imp 2065 4123
imp 3496 2267
imp 4125 6
imp 4126 6
all 4127
imp 4128 6
imp 4129 6
all 4130
imp 4131 6
imp 4132 594
imp 1895 4133
imp 1546 4134
all 4135
imp 2374 234
imp 2375 237
imp 4138 6
imp 4137 4139
imp 4140 6
imp 4141 6
imp 2370 4142
imp 4143 6
imp 4144 6
all 4145
imp 4146 6
imp 4147 2389
imp 4148 6
imp 4149 6
all 4150
imp 4151 6
imp 4152 6
all 4153
imp 4154 6
imp 4155 594
imp 2310 4156
imp 1852 4157
all 4158
all 4159
mp 601 1811 1811
spec 600 169 4161
spec 4160 4 4162
spec 4136 26 4163
spec 4124 58 4164
mp 500 4165 1811
mp 2061 4166 1811
mp 3357 4167 1811
refl 26
law 4169
subst 4108 26 58 4168 4170
refl 58
law 4172
subst 4107 58 26 4171 4173
refl 2015
law 4175
subst 4106 26 58 4174 4176
subst 2014 2015 33 4104 4177
mp 2012 1811 4178
intro 4179
gen 4180
mp 1908 2010 4181
intro 4182
dne 4183
mp 1817 1811 4184
intro 4185
gen 4186
mp 1602 1815 4187
intro 4188
dne 4189
intro 4190
intro 4191
intro 4192
intro 4193
intro 4194
gen 4195
gen 4196
gen 4197
gen 4198
gen 4199
intro 4200
intro 4201
intro 4202
intro 4203
intro 4204
intro 4205
intro 4206
intro 4207
intro 1811
mp 1446 4208 4209
intro 4210
mp 1418 4211 4209
intro 4212
mp 1345 4213 4209
intro 4214
mp 984 4215 4209
intro 4216
mp 602 4217 4209
intro 4218
mp 360 4219 4209
intro 4220
mp 334 4221 4209"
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
