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
imp 238 8
= 22 3
imp 239 240
= 22 12
imp 238 242
imp 243 8
imp 241 244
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
imp 239 319
= 37 12
imp 238 321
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
= 30 3
imp 405 406
imp 405 8
= 30 12
imp 408 409
imp 410 8
imp 407 411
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
imp 594 8
imp 595 406
imp 594 409
imp 597 8
imp 596 598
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
imp 594 406
imp 595 409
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
s 198
* 334 5
s 335
= 333 336
imp 337 76
all 338
imp 339 76
* 1 336
+ 341 99
= 17 342
imp 343 76
all 344
imp 345 76
imp 346 76
imp 340 347
imp 348 76
= 7 201
imp 350 76
all 351
imp 352 76
v n9
s 354
+ 355 1
= 356 114
imp 357 76
all 358
imp 359 76
imp 360 161
= 115 354
imp 362 76
all 363
imp 364 76
v n7
+ 366 99
v n12
= 367 368
s 316
+ 370 1
= 371 319
imp 372 76
all 373
imp 374 76
+ 324 316
= 17 376
imp 377 76
all 378
imp 379 76
imp 380 76
imp 375 381
imp 382 76
v n17
= 147 384
imp 385 76
all 386
imp 387 76
* 146 5
s 389
+ 390 1
s 146
* 392 99
s 393
= 391 394
imp 395 76
all 396
imp 397 76
* 1 394
+ 399 389
= 114 400
imp 401 76
all 402
imp 403 76
imp 404 76
imp 398 405
imp 406 76
imp 267 407
imp 388 408
all 409
all 410
+ 201 1
v n15
s 413
* 414 5
s 415
= 412 416
imp 417 76
all 418
imp 419 76
* 1 416
+ 421 200
= 17 422
imp 423 76
all 424
imp 425 76
imp 426 76
imp 420 427
imp 428 76
imp 429 76
imp 411 430
imp 431 76
imp 432 76
imp 383 433
imp 434 76
imp 435 76
all 436
imp 437 76
imp 438 76
all 439
imp 440 76
= 147 368
imp 442 76
all 443
imp 444 76
imp 445 408
all 446
all 447
v n10
s 449
* 450 5
s 451
= 199 452
imp 453 76
all 454
imp 455 76
* 1 452
+ 457 114
= 17 458
imp 459 76
all 460
imp 461 76
imp 462 76
imp 456 463
imp 464 76
imp 465 76
imp 448 466
imp 467 76
imp 468 76
imp 383 469
imp 470 76
imp 471 76
all 472
imp 473 76
imp 474 76
all 475
imp 476 76
v n8
= 147 478
imp 479 76
all 480
imp 481 76
imp 482 408
all 483
all 484
v n6
s 486
* 487 5
s 488
= 333 489
imp 490 76
all 491
imp 492 76
* 1 489
+ 494 99
= 17 495
imp 496 76
all 497
imp 498 76
imp 499 76
imp 493 500
imp 501 76
imp 502 76
imp 485 503
imp 504 76
imp 505 76
imp 383 506
imp 507 76
imp 508 76
all 509
imp 510 76
imp 511 76
all 512
imp 513 76
* 52 114
= 515 17
imp 516 76
imp 514 517
imp 518 76
imp 519 76
imp 477 520
imp 521 76
imp 522 76
imp 441 523
imp 524 76
imp 525 76
imp 369 526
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
imp 537 76
all 538
imp 539 76
imp 365 540
imp 541 76
imp 361 542
imp 543 76
+ 1 1
= 114 545
imp 546 76
all 547
imp 548 76
imp 549 76
imp 550 91
= 5 0
imp 549 552
imp 553 76
imp 551 554
imp 555 76
imp 556 76
imp 544 557
imp 558 76
imp 559 76
all 560
imp 561 76
s 18
+ 563 1
s 221
* 565 114
s 566
= 564 567
imp 568 76
all 569
imp 570 76
* 1 567
+ 572 18
= 200 573
imp 574 76
all 575
imp 576 76
imp 577 76
imp 571 578
imp 579 76
imp 580 76
imp 562 581
imp 582 76
imp 583 76
imp 296 584
imp 585 76
imp 586 76
all 587
imp 588 76
imp 589 76
all 590
imp 591 76
imp 353 592
all 593
imp 594 76
imp 349 595
imp 596 76
imp 597 76
imp 332 598
imp 599 76
imp 600 76
all 601
imp 602 76
imp 603 76
all 604
imp 605 76
= 199 489
imp 607 76
all 608
imp 609 76
+ 494 114
= 17 611
imp 612 76
all 613
imp 614 76
imp 615 76
imp 610 616
imp 617 76
= 7 366
imp 619 76
all 620
imp 621 76
v n11
s 623
+ 624 1
= 625 114
imp 626 76
all 627
imp 628 76
imp 629 161
= 115 623
imp 631 76
all 632
imp 633 76
v n14
= 367 635
v n19
= 147 637
imp 638 76
all 639
imp 640 76
imp 641 408
all 642
all 643
s 384
* 645 5
s 646
= 412 647
imp 648 76
all 649
imp 650 76
* 1 647
+ 652 200
= 17 653
imp 654 76
all 655
imp 656 76
imp 657 76
imp 651 658
imp 659 76
imp 660 76
imp 644 661
imp 662 76
imp 663 76
imp 383 664
imp 665 76
imp 666 76
all 667
imp 668 76
imp 669 76
all 670
imp 671 76
imp 672 523
imp 673 76
imp 674 76
imp 636 675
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
imp 634 689
imp 690 76
imp 630 691
imp 692 76
imp 693 557
imp 694 76
imp 695 76
all 696
imp 697 76
imp 698 581
imp 699 76
imp 700 76
imp 296 701
imp 702 76
imp 703 76
all 704
imp 705 76
imp 706 76
all 707
imp 708 76
imp 622 709
all 710
imp 711 76
imp 618 712
imp 713 76
imp 714 76
imp 332 715
imp 716 76
imp 717 76
all 718
imp 719 76
imp 720 76
all 721
imp 722 76
+ 487 1
= 724 200
imp 725 76
all 726
imp 727 76
imp 728 161
+ 200 1
= 730 486
imp 731 76
all 732
imp 733 76
+ 478 99
= 735 354
= 147 635
imp 737 76
all 738
imp 739 76
imp 740 408
all 741
all 742
s 368
* 744 5
s 745
= 412 746
imp 747 76
all 748
imp 749 76
* 1 746
+ 751 200
= 17 752
imp 753 76
all 754
imp 755 76
imp 756 76
imp 750 757
imp 758 76
imp 759 76
imp 743 760
imp 761 76
imp 762 76
imp 383 763
imp 764 76
imp 765 76
all 766
imp 767 76
imp 768 76
all 769
imp 770 76
v n13
= 147 772
imp 773 76
all 774
imp 775 76
imp 776 408
all 777
all 778
* 624 5
s 780
= 199 781
imp 782 76
all 783
imp 784 76
* 1 781
+ 786 114
= 17 787
imp 788 76
all 789
imp 790 76
imp 791 76
imp 785 792
imp 793 76
imp 794 76
imp 779 795
imp 796 76
imp 797 76
imp 383 798
imp 799 76
imp 800 76
all 801
imp 802 76
imp 803 76
all 804
imp 805 76
imp 806 520
imp 807 76
imp 808 76
imp 771 809
imp 810 76
imp 811 76
imp 736 812
imp 813 76
imp 814 76
all 815
imp 816 76
imp 817 76
all 818
imp 819 76
imp 820 76
all 821
imp 822 76
imp 823 76
all 824
imp 825 76
imp 734 826
imp 827 76
imp 729 828
imp 829 76
= 200 545
imp 831 76
all 832
imp 833 76
imp 834 76
imp 835 91
imp 834 552
imp 837 76
imp 836 838
imp 839 76
imp 840 76
imp 830 841
imp 842 76
imp 843 76
all 844
imp 845 76
= 17 8
imp 847 76
imp 846 848
imp 849 76
imp 850 76
imp 723 851
imp 852 76
imp 853 76
all 854
imp 855 76
imp 856 76
all 857
imp 858 76
imp 606 859
all 860
all 861
all 862
= 333 319
imp 864 76
all 865
imp 866 76
+ 324 99
= 17 868
imp 869 76
all 870
imp 871 76
imp 872 76
imp 867 873
imp 874 76
= 7 0
imp 876 76
all 877
imp 878 76
s 478
+ 880 1
= 881 114
imp 882 76
all 883
imp 884 76
imp 885 161
= 115 478
imp 887 76
all 888
imp 889 76
= 367 623
v n16
= 147 892
imp 893 76
all 894
imp 895 76
imp 896 408
all 897
all 898
s 635
* 900 5
s 901
= 412 902
imp 903 76
all 904
imp 905 76
* 1 902
+ 907 200
= 17 908
imp 909 76
all 910
imp 911 76
imp 912 76
imp 906 913
imp 914 76
imp 915 76
imp 899 916
imp 917 76
imp 918 76
imp 383 919
imp 920 76
imp 921 76
all 922
imp 923 76
imp 924 76
all 925
imp 926 76
imp 927 523
imp 928 76
imp 929 76
imp 891 930
imp 931 76
imp 932 76
all 933
imp 934 76
imp 935 76
all 936
imp 937 76
imp 938 76
all 939
imp 940 76
imp 941 76
all 942
imp 943 76
imp 890 944
imp 945 76
imp 886 946
imp 947 76
imp 948 557
imp 949 76
imp 950 76
all 951
imp 952 76
imp 953 581
imp 954 76
imp 955 76
imp 296 956
imp 957 76
imp 958 76
all 959
imp 960 76
imp 961 76
all 962
imp 963 76
imp 879 964
all 965
imp 966 76
imp 875 967
imp 968 76
imp 969 76
imp 332 970
imp 971 76
imp 972 76
all 973
imp 974 76
imp 975 76
all 976
imp 977 76
imp 978 161
all 979
all 980
= 333 0
imp 982 76
all 983
imp 984 76
imp 985 161
= 2 99
imp 987 76
all 988
imp 989 76
+ 0 99
= 991 486
= 147 623
imp 993 76
all 994
imp 995 76
imp 996 408
all 997
all 998
* 355 5
s 1000
= 412 1001
imp 1002 76
all 1003
imp 1004 76
* 1 1001
+ 1006 200
= 17 1007
imp 1008 76
all 1009
imp 1010 76
imp 1011 76
imp 1005 1012
imp 1013 76
imp 1014 76
imp 999 1015
imp 1016 76
imp 1017 76
imp 383 1018
imp 1019 76
imp 1020 76
all 1021
imp 1022 76
imp 1023 76
all 1024
imp 1025 76
= 147 0
imp 1027 76
all 1028
imp 1029 76
imp 1030 408
all 1031
all 1032
= 199 319
imp 1034 76
all 1035
imp 1036 76
+ 324 114
= 17 1038
imp 1039 76
all 1040
imp 1041 76
imp 1042 76
imp 1037 1043
imp 1044 76
imp 1045 76
imp 1033 1046
imp 1047 76
imp 1048 76
imp 383 1049
imp 1050 76
imp 1051 76
all 1052
imp 1053 76
imp 1054 76
all 1055
imp 1056 76
imp 1057 520
imp 1058 76
imp 1059 76
imp 1026 1060
imp 1061 76
imp 1062 76
imp 992 1063
imp 1064 76
imp 1065 76
all 1066
imp 1067 76
imp 1068 76
all 1069
imp 1070 76
imp 1071 76
all 1072
imp 1073 76
imp 1074 76
all 1075
imp 1076 76
imp 990 1077
imp 1078 76
imp 986 1079
imp 1080 76
= 0 545
imp 1082 76
all 1083
imp 1084 76
imp 1085 76
imp 1086 91
imp 1085 552
imp 1088 76
imp 1087 1089
imp 1090 76
imp 1091 76
imp 1081 1092
imp 1093 76
imp 1094 76
all 1095
imp 1096 76
imp 1097 161
all 1098
all 1099
* 370 5
s 1101
= 333 1102
imp 1103 76
all 1104
imp 1105 76
* 1 1102
+ 1107 99
= 17 1108
imp 1109 76
all 1110
imp 1111 76
imp 1112 76
imp 1106 1113
imp 1114 76
= 7 316
imp 1116 76
all 1117
imp 1118 76
imp 1119 964
all 1120
imp 1121 76
imp 1115 1122
imp 1123 76
imp 1124 76
imp 332 1125
imp 1126 76
imp 1127 76
all 1128
imp 1129 76
imp 1130 76
all 1131
imp 1132 76
imp 1133 161
all 1134
all 1135
imp 549 91
imp 550 552
imp 1138 76
imp 1137 1139
imp 1140 76
imp 1141 76
imp 948 1142
imp 1143 76
imp 1144 76
all 1145
imp 1146 76
imp 1147 581
imp 1148 76
imp 1149 76
imp 296 1150
imp 1151 76
imp 1152 76
all 1153
imp 1154 76
imp 1155 76
all 1156
imp 1157 76
imp 879 1158
all 1159
imp 1160 76
imp 875 1161
imp 1162 76
imp 1163 76
imp 332 1164
imp 1165 76
imp 1166 76
all 1167
imp 1168 76
imp 1169 76
all 1170
imp 1171 76
imp 1172 161
all 1173
all 1174
imp 544 1142
imp 1176 76
imp 1177 76
all 1178
imp 1179 76
imp 1180 581
imp 1181 76
imp 1182 76
imp 296 1183
imp 1184 76
imp 1185 76
all 1186
imp 1187 76
imp 1188 76
all 1189
imp 1190 76
imp 353 1191
all 1192
imp 1193 76
imp 349 1194
imp 1195 76
imp 1196 76
imp 332 1197
imp 1198 76
imp 1199 76
all 1200
imp 1201 76
imp 1202 76
all 1203
imp 1204 76
imp 693 1142
imp 1206 76
imp 1207 76
all 1208
imp 1209 76
imp 1210 581
imp 1211 76
imp 1212 76
imp 296 1213
imp 1214 76
imp 1215 76
all 1216
imp 1217 76
imp 1218 76
all 1219
imp 1220 76
imp 622 1221
all 1222
imp 1223 76
imp 618 1224
imp 1225 76
imp 1226 76
imp 332 1227
imp 1228 76
imp 1229 76
all 1230
imp 1231 76
imp 1232 76
all 1233
imp 1234 76
imp 834 91
imp 835 552
imp 1237 76
imp 1236 1238
imp 1239 76
imp 1240 76
imp 830 1241
imp 1242 76
imp 1243 76
all 1244
imp 1245 76
imp 1246 848
imp 1247 76
imp 1248 76
imp 1235 1249
imp 1250 76
imp 1251 76
all 1252
imp 1253 76
imp 1254 76
all 1255
imp 1256 76
imp 1205 1257
all 1258
all 1259
all 1260
s 487
+ 1262 1
= 1263 201
imp 1264 76
all 1265
imp 1266 76
imp 1267 161
= 412 487
imp 1269 76
all 1270
imp 1271 76
+ 880 99
= 1273 355
= 147 900
imp 1275 76
all 1276
imp 1277 76
imp 1278 408
all 1279
all 1280
s 744
* 1282 5
s 1283
= 412 1284
imp 1285 76
all 1286
imp 1287 76
* 1 1284
+ 1289 200
= 17 1290
imp 1291 76
all 1292
imp 1293 76
imp 1294 76
imp 1288 1295
imp 1296 76
imp 1297 76
imp 1281 1298
imp 1299 76
imp 1300 76
imp 383 1301
imp 1302 76
imp 1303 76
all 1304
imp 1305 76
imp 1306 76
all 1307
imp 1308 76
s 772
= 147 1310
imp 1311 76
all 1312
imp 1313 76
imp 1314 408
all 1315
all 1316
s 624
* 1318 5
s 1319
= 199 1320
imp 1321 76
all 1322
imp 1323 76
* 1 1320
+ 1325 114
= 17 1326
imp 1327 76
all 1328
imp 1329 76
imp 1330 76
imp 1324 1331
imp 1332 76
imp 1333 76
imp 1317 1334
imp 1335 76
imp 1336 76
imp 383 1337
imp 1338 76
imp 1339 76
all 1340
imp 1341 76
imp 1342 76
all 1343
imp 1344 76
imp 1345 520
imp 1346 76
imp 1347 76
imp 1309 1348
imp 1349 76
imp 1350 76
imp 1274 1351
imp 1352 76
imp 1353 76
all 1354
imp 1355 76
imp 1356 76
all 1357
imp 1358 76
imp 1359 76
all 1360
imp 1361 76
imp 1362 76
all 1363
imp 1364 76
imp 1272 1365
imp 1366 76
imp 1268 1367
imp 1368 76
= 201 545
imp 1370 76
all 1371
imp 1372 76
imp 1373 76
= 99 1
imp 1374 1375
= 99 0
imp 1373 1377
imp 1378 76
imp 1376 1379
imp 1380 76
imp 1381 76
imp 1369 1382
imp 1383 76
imp 1384 76
all 1385
imp 1386 76
= 724 201
imp 1388 76
all 1389
imp 1390 76
imp 1391 161
= 412 486
imp 1393 76
all 1394
imp 1395 76
= 1273 354
imp 771 1348
imp 1398 76
imp 1399 76
imp 1397 1400
imp 1401 76
imp 1402 76
all 1403
imp 1404 76
imp 1405 76
all 1406
imp 1407 76
imp 1408 76
all 1409
imp 1410 76
imp 1411 76
all 1412
imp 1413 76
imp 1396 1414
imp 1415 76
imp 1392 1416
imp 1417 76
= 17 1
imp 1374 1419
= 17 0
imp 1373 1421
imp 1422 76
imp 1420 1423
imp 1424 76
imp 1425 76
imp 1418 1426
imp 1427 76
imp 1428 76
all 1429
imp 1430 76
imp 1246 847
imp 1431 1432
imp 1387 1433
all 1434
all 1435
all 1436
all 1437
all 1438
imp 1439 1439
* 1262 5
s 1441
= 412 1442
imp 1443 76
all 1444
imp 1445 76
* 1 1442
+ 1447 200
= 17 1448
imp 1449 76
all 1450
imp 1451 76
imp 1452 76
imp 1446 1453
imp 1454 76
s 366
= 7 1456
imp 1457 76
all 1458
imp 1459 76
+ 1318 1
= 1461 114
imp 1462 76
all 1463
imp 1464 76
imp 1465 161
= 115 624
imp 1467 76
all 1468
imp 1469 76
= 367 900
s 637
= 147 1472
imp 1473 76
all 1474
imp 1475 76
imp 1476 408
all 1477
all 1478
s 645
* 1480 5
s 1481
= 412 1482
imp 1483 76
all 1484
imp 1485 76
* 1 1482
+ 1487 200
= 17 1488
imp 1489 76
all 1490
imp 1491 76
imp 1492 76
imp 1486 1493
imp 1494 76
imp 1495 76
imp 1479 1496
imp 1497 76
imp 1498 76
imp 383 1499
imp 1500 76
imp 1501 76
all 1502
imp 1503 76
imp 1504 76
all 1505
imp 1506 76
imp 1507 523
imp 1508 76
imp 1509 76
imp 1471 1510
imp 1511 76
imp 1512 76
all 1513
imp 1514 76
imp 1515 76
all 1516
imp 1517 76
imp 1518 76
all 1519
imp 1520 76
imp 1521 76
all 1522
imp 1523 76
imp 1470 1524
imp 1525 76
imp 1466 1526
imp 1527 76
imp 1528 557
imp 1529 76
imp 1530 76
all 1531
imp 1532 76
imp 1533 581
imp 1534 76
imp 1535 76
imp 296 1536
imp 1537 76
imp 1538 76
all 1539
imp 1540 76
imp 1541 76
all 1542
imp 1543 76
imp 1460 1544
all 1545
imp 1546 76
imp 1455 1547
imp 1548 76
imp 1549 76
imp 332 1550
imp 1551 76
imp 1552 76
all 1553
imp 1554 76
imp 1555 76
all 1556
imp 1557 76
= 199 1442
imp 1559 76
all 1560
imp 1561 76
+ 1447 114
= 17 1563
imp 1564 76
all 1565
imp 1566 76
imp 1567 76
imp 1562 1568
imp 1569 76
imp 1460 709
all 1571
imp 1572 76
imp 1570 1573
imp 1574 76
imp 1575 76
imp 332 1576
imp 1577 76
imp 1578 76
all 1579
imp 1580 76
imp 1581 76
all 1582
imp 1583 76
imp 502 1224
imp 1585 76
imp 1586 76
imp 332 1587
imp 1588 76
imp 1589 76
all 1590
imp 1591 76
imp 1592 76
all 1593
imp 1594 76
imp 1595 847
imp 1584 1596
imp 1558 1597
all 1598
all 1599
all 1600
s 1262
* 1602 5
s 1603
= 412 1604
imp 1605 76
all 1606
imp 1607 76
* 1 1604
+ 1609 200
= 17 1610
imp 1611 76
all 1612
imp 1613 76
imp 1614 76
imp 1608 1615
imp 1616 76
s 1456
= 7 1618
imp 1619 76
all 1620
imp 1621 76
imp 1622 1544
all 1623
imp 1624 76
imp 1617 1625
imp 1626 76
imp 1627 76
imp 332 1628
imp 1629 76
imp 1630 76
all 1631
imp 1632 76
imp 1633 76
all 1634
imp 1635 76
= 199 1604
imp 1637 76
all 1638
imp 1639 76
+ 1609 114
= 17 1641
imp 1642 76
all 1643
imp 1644 76
imp 1645 76
imp 1640 1646
imp 1647 76
imp 1622 709
all 1649
imp 1650 76
imp 1648 1651
imp 1652 76
imp 1653 76
imp 332 1654
imp 1655 76
imp 1656 76
all 1657
imp 1658 76
imp 1659 76
all 1660
imp 1661 76
= 333 1442
imp 1663 76
all 1664
imp 1665 76
+ 1447 99
= 17 1667
imp 1668 76
all 1669
imp 1670 76
imp 1671 76
imp 1666 1672
imp 1673 76
imp 1460 1221
all 1675
imp 1676 76
imp 1674 1677
imp 1678 76
imp 1679 76
imp 332 1680
imp 1681 76
imp 1682 76
all 1683
imp 1684 76
imp 1685 76
all 1686
imp 1687 76
imp 1688 847
imp 1662 1689
imp 1636 1690
all 1691
all 1692
all 1693
imp 1601 1694
all 1695
= 412 1102
imp 1697 76
all 1698
imp 1699 76
+ 1107 200
= 17 1701
imp 1702 76
all 1703
imp 1704 76
imp 1705 76
imp 1700 1706
imp 1707 76
s 450
+ 1709 1
= 1710 114
imp 1711 76
all 1712
imp 1713 76
imp 1714 161
= 115 450
imp 1716 76
all 1717
imp 1718 76
= 367 1310
v n18
s 1721
= 147 1722
imp 1723 76
all 1724
imp 1725 76
imp 1726 408
all 1727
all 1728
s 892
s 1730
* 1731 5
s 1732
= 412 1733
imp 1734 76
all 1735
imp 1736 76
* 1 1733
+ 1738 200
= 17 1739
imp 1740 76
all 1741
imp 1742 76
imp 1743 76
imp 1737 1744
imp 1745 76
imp 1746 76
imp 1729 1747
imp 1748 76
imp 1749 76
imp 383 1750
imp 1751 76
imp 1752 76
all 1753
imp 1754 76
imp 1755 76
all 1756
imp 1757 76
imp 1758 523
imp 1759 76
imp 1760 76
imp 1720 1761
imp 1762 76
imp 1763 76
all 1764
imp 1765 76
imp 1766 76
all 1767
imp 1768 76
imp 1769 76
all 1770
imp 1771 76
imp 1772 76
all 1773
imp 1774 76
imp 1719 1775
imp 1776 76
imp 1715 1777
imp 1778 76
imp 1779 557
imp 1780 76
imp 1781 76
all 1782
imp 1783 76
imp 1784 581
imp 1785 76
imp 1786 76
imp 296 1787
imp 1788 76
imp 1789 76
all 1790
imp 1791 76
imp 1792 76
all 1793
imp 1794 76
imp 1119 1795
all 1796
imp 1797 76
imp 1708 1798
imp 1799 76
imp 1800 76
imp 332 1801
imp 1802 76
imp 1803 76
all 1804
imp 1805 76
imp 1806 76
all 1807
imp 1808 76
= 199 1102
imp 1810 76
all 1811
imp 1812 76
+ 1107 114
= 17 1814
imp 1815 76
all 1816
imp 1817 76
imp 1818 76
imp 1813 1819
imp 1820 76
+ 450 1
= 1822 114
imp 1823 76
all 1824
imp 1825 76
imp 1826 161
= 115 449
imp 1828 76
all 1829
imp 1830 76
= 367 772
= 147 1721
imp 1833 76
all 1834
imp 1835 76
imp 1836 408
all 1837
all 1838
* 1730 5
s 1840
= 412 1841
imp 1842 76
all 1843
imp 1844 76
* 1 1841
+ 1846 200
= 17 1847
imp 1848 76
all 1849
imp 1850 76
imp 1851 76
imp 1845 1852
imp 1853 76
imp 1854 76
imp 1839 1855
imp 1856 76
imp 1857 76
imp 383 1858
imp 1859 76
imp 1860 76
all 1861
imp 1862 76
imp 1863 76
all 1864
imp 1865 76
imp 1866 523
imp 1867 76
imp 1868 76
imp 1832 1869
imp 1870 76
imp 1871 76
all 1872
imp 1873 76
imp 1874 76
all 1875
imp 1876 76
imp 1877 76
all 1878
imp 1879 76
imp 1880 76
all 1881
imp 1882 76
imp 1831 1883
imp 1884 76
imp 1827 1885
imp 1886 76
imp 1887 557
imp 1888 76
imp 1889 76
all 1890
imp 1891 76
imp 1892 581
imp 1893 76
imp 1894 76
imp 296 1895
imp 1896 76
imp 1897 76
all 1898
imp 1899 76
imp 1900 76
all 1901
imp 1902 76
imp 1119 1903
all 1904
imp 1905 76
imp 1821 1906
imp 1907 76
imp 1908 76
imp 332 1909
imp 1910 76
imp 1911 76
all 1912
imp 1913 76
imp 1914 76
all 1915
imp 1916 76
imp 1887 1142
imp 1918 76
imp 1919 76
all 1920
imp 1921 76
imp 1922 581
imp 1923 76
imp 1924 76
imp 296 1925
imp 1926 76
imp 1927 76
all 1928
imp 1929 76
imp 1930 76
all 1931
imp 1932 76
imp 879 1933
all 1934
imp 1935 76
imp 875 1936
imp 1937 76
imp 1938 76
imp 332 1939
imp 1940 76
imp 1941 76
all 1942
imp 1943 76
imp 1944 76
all 1945
imp 1946 76
imp 1947 847
imp 1917 1948
imp 1809 1949
all 1950
all 1951
all 1952
ind 1601
= 0 13
= 1 17
imp 1119 709
all 1957
imp 1958 76
imp 1115 1959
imp 1960 76
imp 1961 76
imp 332 1962
imp 1963 76
imp 1964 76
all 1965
imp 1966 76
imp 1967 76
all 1968
imp 1969 76
imp 1970 161
hyp
spec 1135 99 1972
spec 1971 5 1973
mp 1917 1974 1972
refl 5
law 1976
subst 1956 5 0 1975 1977
= 0 2
= 1 5
imp 879 1221
all 1981
imp 1982 76
imp 875 1983
imp 1984 76
imp 1985 76
imp 332 1986
imp 1987 76
imp 1988 76
all 1989
imp 1990 76
imp 1991 76
all 1992
imp 1993 76
imp 1994 161
spec 1174 99 1972
spec 1995 1 1996
mp 1947 1997 1972
refl 1
law 1999
subst 1980 1 0 1998 2000
+ 0 0
= 1 2002
add0 0
law 2004
refl 2002
law 2006
subst 2003 2002 0 2005 2007
subst 1979 0 1 2001 2008
subst 1955 0 5 1978 2009
imp 1119 1544
all 2011
imp 2012 76
imp 1115 2013
imp 2014 76
imp 2015 76
imp 332 2016
imp 2017 76
imp 2018 76
all 2019
imp 2020 76
imp 2021 76
all 2022
imp 2023 76
imp 2024 161
spec 1135 221 1972
spec 2025 17 2026
mp 1809 2027 1972
subst 1375 0 8 2010 2028
intro 2029
intro 2030
intro 2031
gen 2032
gen 2033
gen 2034
mp 1953 1954 2035
s 880
* 2037 5
s 2038
= 199 2039
imp 2040 76
all 2041
imp 2042 76
* 1 2039
+ 2044 114
= 17 2045
imp 2046 76
all 2047
imp 2048 76
imp 2049 76
imp 2043 2050
imp 2051 76
= 7 355
imp 2053 76
all 2054
imp 2055 76
s 1310
+ 2057 1
= 2058 114
imp 2059 76
all 2060
imp 2061 76
imp 2062 161
= 115 1310
imp 2064 76
all 2065
imp 2066 76
= 367 1730
v n21
s 2069
= 147 2070
imp 2071 76
all 2072
imp 2073 76
imp 2074 408
all 2075
all 2076
s 1472
* 2078 5
s 2079
= 412 2080
imp 2081 76
all 2082
imp 2083 76
* 1 2080
+ 2085 200
= 17 2086
imp 2087 76
all 2088
imp 2089 76
imp 2090 76
imp 2084 2091
imp 2092 76
imp 2093 76
imp 2077 2094
imp 2095 76
imp 2096 76
imp 383 2097
imp 2098 76
imp 2099 76
all 2100
imp 2101 76
imp 2102 76
all 2103
imp 2104 76
imp 2105 523
imp 2106 76
imp 2107 76
imp 2068 2108
imp 2109 76
imp 2110 76
all 2111
imp 2112 76
imp 2113 76
all 2114
imp 2115 76
imp 2116 76
all 2117
imp 2118 76
imp 2119 76
all 2120
imp 2121 76
imp 2067 2122
imp 2123 76
imp 2063 2124
imp 2125 76
imp 2126 557
imp 2127 76
imp 2128 76
all 2129
imp 2130 76
imp 2131 581
imp 2132 76
imp 2133 76
imp 296 2134
imp 2135 76
imp 2136 76
all 2137
imp 2138 76
imp 2139 76
all 2140
imp 2141 76
imp 2056 2142
all 2143
imp 2144 76
imp 2052 2145
imp 2146 76
imp 2147 76
imp 332 2148
imp 2149 76
imp 2150 76
all 2151
imp 2152 76
imp 2153 76
all 2154
imp 2155 76
+ 2037 1
= 2157 1456
imp 2158 76
all 2159
imp 2160 76
imp 2161 161
+ 1456 1
= 2163 880
imp 2164 76
all 2165
imp 2166 76
+ 450 99
= 2168 624
= 147 1730
imp 2170 76
all 2171
imp 2172 76
imp 2173 408
all 2174
all 2175
s 900
* 2177 5
s 2178
= 412 2179
imp 2180 76
all 2181
imp 2182 76
* 1 2179
+ 2184 200
= 17 2185
imp 2186 76
all 2187
imp 2188 76
imp 2189 76
imp 2183 2190
imp 2191 76
imp 2192 76
imp 2176 2193
imp 2194 76
imp 2195 76
imp 383 2196
imp 2197 76
imp 2198 76
all 2199
imp 2200 76
imp 2201 76
all 2202
imp 2203 76
= 147 414
imp 2205 76
all 2206
imp 2207 76
imp 2208 408
all 2209
all 2210
* 2057 5
s 2212
= 199 2213
imp 2214 76
all 2215
imp 2216 76
* 1 2213
+ 2218 114
= 17 2219
imp 2220 76
all 2221
imp 2222 76
imp 2223 76
imp 2217 2224
imp 2225 76
imp 2226 76
imp 2211 2227
imp 2228 76
imp 2229 76
imp 383 2230
imp 2231 76
imp 2232 76
all 2233
imp 2234 76
imp 2235 76
all 2236
imp 2237 76
imp 2238 520
imp 2239 76
imp 2240 76
imp 2204 2241
imp 2242 76
imp 2243 76
imp 2169 2244
imp 2245 76
imp 2246 76
all 2247
imp 2248 76
imp 2249 76
all 2250
imp 2251 76
imp 2252 76
all 2253
imp 2254 76
imp 2255 76
all 2256
imp 2257 76
imp 2167 2258
imp 2259 76
imp 2162 2260
imp 2261 76
= 1456 545
imp 2263 76
all 2264
imp 2265 76
imp 2266 76
imp 2267 91
imp 2266 552
imp 2269 76
imp 2268 2270
imp 2271 76
imp 2272 76
imp 2262 2273
imp 2274 76
imp 2275 76
all 2276
imp 2277 76
= 114 8
imp 2279 76
imp 2278 2280
imp 2281 76
imp 2282 76
imp 2156 2283
imp 2284 76
imp 2285 76
all 2286
imp 2287 76
imp 2288 76
all 2289
s 1618
* 2291 5
s 2292
= 333 2293
imp 2294 76
all 2295
imp 2296 76
* 1 2293
+ 2298 99
= 17 2299
imp 2300 76
all 2301
imp 2302 76
imp 2303 76
imp 2297 2304
imp 2305 76
= 7 2037
imp 2307 76
all 2308
imp 2309 76
+ 1282 1
= 2311 114
imp 2312 76
all 2313
imp 2314 76
imp 2315 161
= 115 744
imp 2317 76
all 2318
imp 2319 76
= 367 414
v n20
s 2322
= 147 2323
imp 2324 76
all 2325
imp 2326 76
imp 2327 408
all 2328
all 2329
s 1722
* 2331 5
s 2332
= 412 2333
imp 2334 76
all 2335
imp 2336 76
* 1 2333
+ 2338 200
= 17 2339
imp 2340 76
all 2341
imp 2342 76
imp 2343 76
imp 2337 2344
imp 2345 76
imp 2346 76
imp 2330 2347
imp 2348 76
imp 2349 76
imp 383 2350
imp 2351 76
imp 2352 76
all 2353
imp 2354 76
imp 2355 76
all 2356
imp 2357 76
imp 2358 523
imp 2359 76
imp 2360 76
imp 2321 2361
imp 2362 76
imp 2363 76
all 2364
imp 2365 76
imp 2366 76
all 2367
imp 2368 76
imp 2369 76
all 2370
imp 2371 76
imp 2372 76
all 2373
imp 2374 76
imp 2320 2375
imp 2376 76
imp 2316 2377
imp 2378 76
imp 2379 557
imp 2380 76
imp 2381 76
all 2382
imp 2383 76
imp 2384 581
imp 2385 76
imp 2386 76
imp 296 2387
imp 2388 76
imp 2389 76
all 2390
imp 2391 76
imp 2392 76
all 2393
imp 2394 76
imp 2310 2395
all 2396
imp 2397 76
imp 2306 2398
imp 2399 76
imp 2400 76
imp 332 2401
imp 2402 76
imp 2403 76
all 2404
imp 2405 76
imp 2406 76
all 2407
imp 2408 76
s 355
* 2410 5
s 2411
= 199 2412
imp 2413 76
all 2414
imp 2415 76
* 1 2412
+ 2417 114
= 17 2418
imp 2419 76
all 2420
imp 2421 76
imp 2422 76
imp 2416 2423
imp 2424 76
= 7 450
imp 2426 76
all 2427
imp 2428 76
+ 2177 1
= 2430 114
imp 2431 76
all 2432
imp 2433 76
imp 2434 161
= 115 900
imp 2436 76
all 2437
imp 2438 76
= 367 645
v n22
s 2441
= 147 2442
imp 2443 76
all 2444
imp 2445 76
imp 2446 408
all 2447
all 2448
s 2323
* 2450 5
s 2451
= 412 2452
imp 2453 76
all 2454
imp 2455 76
* 1 2452
+ 2457 200
= 17 2458
imp 2459 76
all 2460
imp 2461 76
imp 2462 76
imp 2456 2463
imp 2464 76
imp 2465 76
imp 2449 2466
imp 2467 76
imp 2468 76
imp 383 2469
imp 2470 76
imp 2471 76
all 2472
imp 2473 76
imp 2474 76
all 2475
imp 2476 76
imp 2477 523
imp 2478 76
imp 2479 76
imp 2440 2480
imp 2481 76
imp 2482 76
all 2483
imp 2484 76
imp 2485 76
all 2486
imp 2487 76
imp 2488 76
all 2489
imp 2490 76
imp 2491 76
all 2492
imp 2493 76
imp 2439 2494
imp 2495 76
imp 2435 2496
imp 2497 76
imp 2498 557
imp 2499 76
imp 2500 76
all 2501
imp 2502 76
imp 2503 581
imp 2504 76
imp 2505 76
imp 296 2506
imp 2507 76
imp 2508 76
all 2509
imp 2510 76
imp 2511 76
all 2512
imp 2513 76
imp 2429 2514
all 2515
imp 2516 76
imp 2425 2517
imp 2518 76
imp 2519 76
imp 332 2520
imp 2521 76
imp 2522 76
all 2523
imp 2524 76
imp 2525 76
all 2526
imp 2527 76
+ 2410 1
= 2529 880
imp 2530 76
all 2531
imp 2532 76
imp 2533 161
= 881 355
imp 2535 76
all 2536
imp 2537 76
+ 624 99
= 2539 744
= 147 645
imp 2541 76
all 2542
imp 2543 76
imp 2544 408
all 2545
all 2546
s 414
* 2548 5
s 2549
= 412 2550
imp 2551 76
all 2552
imp 2553 76
* 1 2550
+ 2555 200
= 17 2556
imp 2557 76
all 2558
imp 2559 76
imp 2560 76
imp 2554 2561
imp 2562 76
imp 2563 76
imp 2547 2564
imp 2565 76
imp 2566 76
imp 383 2567
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
imp 2572 76
all 2573
imp 2574 76
= 199 2179
imp 2576 76
all 2577
imp 2578 76
+ 2184 114
= 17 2580
imp 2581 76
all 2582
imp 2583 76
imp 2584 76
imp 2579 2585
imp 2586 76
imp 2587 76
imp 2176 2588
imp 2589 76
imp 2590 76
imp 383 2591
imp 2592 76
imp 2593 76
all 2594
imp 2595 76
imp 2596 76
all 2597
imp 2598 76
imp 2599 520
imp 2600 76
imp 2601 76
imp 2575 2602
imp 2603 76
imp 2604 76
imp 2540 2605
imp 2606 76
imp 2607 76
all 2608
imp 2609 76
imp 2610 76
all 2611
imp 2612 76
imp 2613 76
all 2614
imp 2615 76
imp 2616 76
all 2617
imp 2618 76
imp 2538 2619
imp 2620 76
imp 2534 2621
imp 2622 76
= 880 545
imp 2624 76
all 2625
imp 2626 76
imp 2627 76
imp 2628 91
imp 2627 552
imp 2630 76
imp 2629 2631
imp 2632 76
imp 2633 76
imp 2623 2634
imp 2635 76
imp 2636 76
all 2637
imp 2638 76
imp 2639 848
imp 2640 76
imp 2641 76
imp 2528 2642
imp 2643 76
imp 2644 76
all 2645
imp 2646 76
imp 2647 76
all 2648
imp 2649 76
imp 2409 2650
imp 353 2142
all 2652
imp 2653 76
imp 349 2654
imp 2655 76
imp 2656 76
imp 332 2657
imp 2658 76
imp 2659 76
all 2660
imp 2661 76
imp 2662 76
all 2663
imp 2664 76
+ 2548 1
= 2666 114
imp 2667 76
all 2668
imp 2669 76
imp 2670 161
= 115 414
imp 2672 76
all 2673
imp 2674 76
= 367 1722
v n23
s 2677
= 147 2678
imp 2679 76
all 2680
imp 2681 76
imp 2682 408
all 2683
all 2684
s 2070
* 2686 5
s 2687
= 412 2688
imp 2689 76
all 2690
imp 2691 76
* 1 2688
+ 2693 200
= 17 2694
imp 2695 76
all 2696
imp 2697 76
imp 2698 76
imp 2692 2699
imp 2700 76
imp 2701 76
imp 2685 2702
imp 2703 76
imp 2704 76
imp 383 2705
imp 2706 76
imp 2707 76
all 2708
imp 2709 76
imp 2710 76
all 2711
imp 2712 76
imp 2713 523
imp 2714 76
imp 2715 76
imp 2676 2716
imp 2717 76
imp 2718 76
all 2719
imp 2720 76
imp 2721 76
all 2722
imp 2723 76
imp 2724 76
all 2725
imp 2726 76
imp 2727 76
all 2728
imp 2729 76
imp 2675 2730
imp 2731 76
imp 2671 2732
imp 2733 76
imp 2734 557
imp 2735 76
imp 2736 76
all 2737
imp 2738 76
imp 2739 581
imp 2740 76
imp 2741 76
imp 296 2742
imp 2743 76
imp 2744 76
all 2745
imp 2746 76
imp 2747 76
all 2748
imp 2749 76
imp 622 2750
all 2751
imp 2752 76
imp 618 2753
imp 2754 76
imp 2755 76
imp 332 2756
imp 2757 76
imp 2758 76
all 2759
imp 2760 76
imp 2761 76
all 2762
imp 2763 76
= 1710 200
imp 2765 76
all 2766
imp 2767 76
imp 2768 161
= 730 450
imp 2770 76
all 2771
imp 2772 76
= 735 1310
imp 1758 809
imp 2775 76
imp 2776 76
imp 2774 2777
imp 2778 76
imp 2779 76
all 2780
imp 2781 76
imp 2782 76
all 2783
imp 2784 76
imp 2785 76
all 2786
imp 2787 76
imp 2788 76
all 2789
imp 2790 76
imp 2773 2791
imp 2792 76
imp 2769 2793
imp 2794 76
imp 2795 841
imp 2796 76
imp 2797 76
all 2798
imp 2799 76
imp 2800 848
imp 2801 76
imp 2802 76
imp 2764 2803
imp 2804 76
imp 2805 76
all 2806
imp 2807 76
imp 2808 76
all 2809
imp 2810 76
imp 2665 2811
all 2812
spec 862 198 1972
spec 2813 221 2814
spec 2651 17 2815
mp 1636 2816 1972
= 99 18
+ 99 17
= 114 2819
* 1709 5
s 2821
= 199 2822
imp 2823 76
all 2824
imp 2825 76
* 1 2822
+ 2827 114
= 17 2828
imp 2829 76
all 2830
imp 2831 76
imp 2832 76
imp 2826 2833
imp 2834 76
= 7 624
imp 2836 76
all 2837
imp 2838 76
+ 414 1
= 2840 114
imp 2841 76
all 2842
imp 2843 76
imp 2844 161
= 115 413
imp 2846 76
all 2847
imp 2848 76
= 367 1721
= 147 2677
imp 2851 76
all 2852
imp 2853 76
imp 2854 408
all 2855
all 2856
* 2070 5
s 2858
= 412 2859
imp 2860 76
all 2861
imp 2862 76
* 1 2859
+ 2864 200
= 17 2865
imp 2866 76
all 2867
imp 2868 76
imp 2869 76
imp 2863 2870
imp 2871 76
imp 2872 76
imp 2857 2873
imp 2874 76
imp 2875 76
imp 383 2876
imp 2877 76
imp 2878 76
all 2879
imp 2880 76
imp 2881 76
all 2882
imp 2883 76
imp 2884 523
imp 2885 76
imp 2886 76
imp 2850 2887
imp 2888 76
imp 2889 76
all 2890
imp 2891 76
imp 2892 76
all 2893
imp 2894 76
imp 2895 76
all 2896
imp 2897 76
imp 2898 76
all 2899
imp 2900 76
imp 2849 2901
imp 2902 76
imp 2845 2903
imp 2904 76
imp 2905 557
imp 2906 76
imp 2907 76
all 2908
imp 2909 76
imp 2910 581
imp 2911 76
imp 2912 76
imp 296 2913
imp 2914 76
imp 2915 76
all 2916
imp 2917 76
imp 2918 76
all 2919
imp 2920 76
imp 2839 2921
all 2922
imp 2923 76
imp 2835 2924
imp 2925 76
imp 2926 76
imp 332 2927
imp 2928 76
imp 2929 76
all 2930
imp 2931 76
imp 2932 76
all 2933
imp 2934 76
= 1822 355
imp 2936 76
all 2937
imp 2938 76
imp 2939 161
= 356 449
imp 2941 76
all 2942
imp 2943 76
+ 744 99
= 2945 772
= 199 2550
imp 2947 76
all 2948
imp 2949 76
+ 2555 114
= 17 2951
imp 2952 76
all 2953
imp 2954 76
imp 2955 76
imp 2950 2956
imp 2957 76
imp 2958 76
imp 2547 2959
imp 2960 76
imp 2961 76
imp 383 2962
imp 2963 76
imp 2964 76
all 2965
imp 2966 76
imp 2967 76
all 2968
imp 2969 76
imp 2970 520
imp 2971 76
imp 2972 76
imp 1866 2973
imp 2974 76
imp 2975 76
imp 2946 2976
imp 2977 76
imp 2978 76
all 2979
imp 2980 76
imp 2981 76
all 2982
imp 2983 76
imp 2984 76
all 2985
imp 2986 76
imp 2987 76
all 2988
imp 2989 76
imp 2944 2990
imp 2991 76
imp 2940 2992
imp 2993 76
= 355 545
imp 2995 76
all 2996
imp 2997 76
imp 2998 76
imp 2999 91
imp 2998 552
imp 3001 76
imp 3000 3002
imp 3003 76
imp 3004 76
imp 2994 3005
imp 3006 76
imp 3007 76
all 3008
imp 3009 76
= 200 8
imp 3011 76
imp 3010 3012
imp 3013 76
imp 3014 76
imp 2935 3015
imp 3016 76
imp 3017 76
all 3018
imp 3019 76
imp 3020 76
all 3021
s 2037
* 3023 5
s 3024
= 724 3025
imp 3026 76
all 3027
imp 3028 76
* 1 3025
+ 3030 486
= 17 3031
imp 3032 76
all 3033
imp 3034 76
imp 3035 76
imp 3029 3036
imp 3037 76
= 7 2410
imp 3039 76
all 3040
imp 3041 76
+ 1310 1
= 3043 114
imp 3044 76
all 3045
imp 3046 76
imp 3047 161
= 115 772
imp 3049 76
all 3050
imp 3051 76
= 367 892
= 147 2069
imp 3054 76
all 3055
imp 3056 76
imp 3057 408
all 3058
all 3059
* 1472 5
s 3061
= 412 3062
imp 3063 76
all 3064
imp 3065 76
* 1 3062
+ 3067 200
= 17 3068
imp 3069 76
all 3070
imp 3071 76
imp 3072 76
imp 3066 3073
imp 3074 76
imp 3075 76
imp 3060 3076
imp 3077 76
imp 3078 76
imp 383 3079
imp 3080 76
imp 3081 76
all 3082
imp 3083 76
imp 3084 76
all 3085
imp 3086 76
imp 3087 523
imp 3088 76
imp 3089 76
imp 3053 3090
imp 3091 76
imp 3092 76
all 3093
imp 3094 76
imp 3095 76
all 3096
imp 3097 76
imp 3098 76
all 3099
imp 3100 76
imp 3101 76
all 3102
imp 3103 76
imp 3052 3104
imp 3105 76
imp 3048 3106
imp 3107 76
imp 3108 557
imp 3109 76
imp 3110 76
all 3111
imp 3112 76
imp 3113 581
imp 3114 76
imp 3115 76
imp 296 3116
imp 3117 76
imp 3118 76
all 3119
imp 3120 76
imp 3121 76
all 3122
imp 3123 76
imp 3042 3124
all 3125
imp 3126 76
imp 3038 3127
imp 3128 76
imp 3129 76
imp 332 3130
imp 3131 76
imp 3132 76
all 3133
imp 3134 76
imp 3135 76
all 3136
imp 3137 76
s 2410
* 3139 5
s 3140
= 333 3141
imp 3142 76
all 3143
imp 3144 76
* 1 3141
+ 3146 99
= 17 3147
imp 3148 76
all 3149
imp 3150 76
imp 3151 76
imp 3145 3152
imp 3153 76
= 7 1709
imp 3155 76
all 3156
imp 3157 76
+ 900 1
= 3159 114
imp 3160 76
all 3161
imp 3162 76
imp 3163 161
= 115 635
imp 3165 76
all 3166
imp 3167 76
= 367 384
= 147 2441
imp 3170 76
all 3171
imp 3172 76
imp 3173 408
all 3174
all 3175
* 2323 5
s 3177
= 412 3178
imp 3179 76
all 3180
imp 3181 76
* 1 3178
+ 3183 200
= 17 3184
imp 3185 76
all 3186
imp 3187 76
imp 3188 76
imp 3182 3189
imp 3190 76
imp 3191 76
imp 3176 3192
imp 3193 76
imp 3194 76
imp 383 3195
imp 3196 76
imp 3197 76
all 3198
imp 3199 76
imp 3200 76
all 3201
imp 3202 76
imp 3203 523
imp 3204 76
imp 3205 76
imp 3169 3206
imp 3207 76
imp 3208 76
all 3209
imp 3210 76
imp 3211 76
all 3212
imp 3213 76
imp 3214 76
all 3215
imp 3216 76
imp 3217 76
all 3218
imp 3219 76
imp 3168 3220
imp 3221 76
imp 3164 3222
imp 3223 76
imp 3224 557
imp 3225 76
imp 3226 76
all 3227
imp 3228 76
imp 3229 581
imp 3230 76
imp 3231 76
imp 296 3232
imp 3233 76
imp 3234 76
all 3235
imp 3236 76
imp 3237 76
all 3238
imp 3239 76
imp 3158 3240
all 3241
imp 3242 76
imp 3154 3243
imp 3244 76
imp 3245 76
imp 332 3246
imp 3247 76
imp 3248 76
all 3249
imp 3250 76
imp 3251 76
all 3252
imp 3253 76
= 7 744
imp 3255 76
all 3256
imp 3257 76
+ 1730 1
= 3259 114
imp 3260 76
all 3261
imp 3262 76
imp 3263 161
= 115 892
imp 3265 76
all 3266
imp 3267 76
= 367 637
v n24
= 147 3270
imp 3271 76
all 3272
imp 3273 76
imp 3274 408
all 3275
all 3276
* 2442 5
s 3278
= 412 3279
imp 3280 76
all 3281
imp 3282 76
* 1 3279
+ 3284 200
= 17 3285
imp 3286 76
all 3287
imp 3288 76
imp 3289 76
imp 3283 3290
imp 3291 76
imp 3292 76
imp 3277 3293
imp 3294 76
imp 3295 76
imp 383 3296
imp 3297 76
imp 3298 76
all 3299
imp 3300 76
imp 3301 76
all 3302
imp 3303 76
imp 3304 523
imp 3305 76
imp 3306 76
imp 3269 3307
imp 3308 76
imp 3309 76
all 3310
imp 3311 76
imp 3312 76
all 3313
imp 3314 76
imp 3315 76
all 3316
imp 3317 76
imp 3318 76
all 3319
imp 3320 76
imp 3268 3321
imp 3322 76
imp 3264 3323
imp 3324 76
imp 3325 557
imp 3326 76
imp 3327 76
all 3328
imp 3329 76
imp 3330 581
imp 3331 76
imp 3332 76
imp 296 3333
imp 3334 76
imp 3335 76
all 3336
imp 3337 76
imp 3338 76
all 3339
imp 3340 76
imp 3258 3341
all 3342
imp 3343 76
imp 1333 3344
imp 3345 76
imp 3346 76
imp 332 3347
imp 3348 76
imp 3349 76
all 3350
imp 3351 76
imp 3352 76
all 3353
imp 3354 76
= 625 450
imp 3356 76
all 3357
imp 3358 76
imp 3359 161
= 1822 623
imp 3361 76
all 3362
imp 3363 76
+ 1310 99
= 3365 635
= 199 1733
imp 3367 76
all 3368
imp 3369 76
+ 1738 114
= 17 3371
imp 3372 76
all 3373
imp 3374 76
imp 3375 76
imp 3370 3376
imp 3377 76
imp 3378 76
imp 1729 3379
imp 3380 76
imp 3381 76
imp 383 3382
imp 3383 76
imp 3384 76
all 3385
imp 3386 76
imp 3387 76
all 3388
imp 3389 76
imp 3390 520
imp 3391 76
imp 3392 76
imp 672 3393
imp 3394 76
imp 3395 76
imp 3366 3396
imp 3397 76
imp 3398 76
all 3399
imp 3400 76
imp 3401 76
all 3402
imp 3403 76
imp 3404 76
all 3405
imp 3406 76
imp 3407 76
all 3408
imp 3409 76
imp 3364 3410
imp 3411 76
imp 3360 3412
imp 3413 76
= 450 545
imp 3415 76
all 3416
imp 3417 76
imp 3418 76
imp 3419 91
imp 3418 552
imp 3421 76
imp 3420 3422
imp 3423 76
imp 3424 76
imp 3414 3425
imp 3426 76
imp 3427 76
all 3428
imp 3429 76
imp 3430 848
imp 3431 76
imp 3432 76
imp 3355 3433
imp 3434 76
imp 3435 76
all 3436
imp 3437 76
imp 3438 76
all 3439
imp 3440 76
imp 3254 3441
imp 353 2921
all 3443
imp 3444 76
imp 349 3445
imp 3446 76
imp 3447 76
imp 332 3448
imp 3449 76
imp 3450 76
all 3451
imp 3452 76
imp 3453 76
all 3454
imp 3455 76
+ 645 1
= 3457 114
imp 3458 76
all 3459
imp 3460 76
imp 3461 161
= 115 384
imp 3463 76
all 3464
imp 3465 76
= 367 2322
v n25
= 147 3468
imp 3469 76
all 3470
imp 3471 76
imp 3472 408
all 3473
all 3474
* 2678 5
s 3476
= 412 3477
imp 3478 76
all 3479
imp 3480 76
* 1 3477
+ 3482 200
= 17 3483
imp 3484 76
all 3485
imp 3486 76
imp 3487 76
imp 3481 3488
imp 3489 76
imp 3490 76
imp 3475 3491
imp 3492 76
imp 3493 76
imp 383 3494
imp 3495 76
imp 3496 76
all 3497
imp 3498 76
imp 3499 76
all 3500
imp 3501 76
imp 3502 523
imp 3503 76
imp 3504 76
imp 3467 3505
imp 3506 76
imp 3507 76
all 3508
imp 3509 76
imp 3510 76
all 3511
imp 3512 76
imp 3513 76
all 3514
imp 3515 76
imp 3516 76
all 3517
imp 3518 76
imp 3466 3519
imp 3520 76
imp 3462 3521
imp 3522 76
imp 3523 557
imp 3524 76
imp 3525 76
all 3526
imp 3527 76
imp 3528 581
imp 3529 76
imp 3530 76
imp 296 3531
imp 3532 76
imp 3533 76
all 3534
imp 3535 76
imp 3536 76
all 3537
imp 3538 76
imp 622 3539
all 3540
imp 3541 76
imp 618 3542
imp 3543 76
imp 3544 76
imp 332 3545
imp 3546 76
imp 3547 76
all 3548
imp 3549 76
imp 3550 76
all 3551
imp 3552 76
+ 744 1
= 3554 200
imp 3555 76
all 3556
imp 3557 76
imp 3558 161
= 730 368
imp 3560 76
all 3561
imp 3562 76
= 735 413
= 147 2322
imp 3565 76
all 3566
imp 3567 76
imp 3568 408
all 3569
all 3570
* 1722 5
s 3572
= 412 3573
imp 3574 76
all 3575
imp 3576 76
* 1 3573
+ 3578 200
= 17 3579
imp 3580 76
all 3581
imp 3582 76
imp 3583 76
imp 3577 3584
imp 3585 76
imp 3586 76
imp 3571 3587
imp 3588 76
imp 3589 76
imp 383 3590
imp 3591 76
imp 3592 76
all 3593
imp 3594 76
imp 3595 76
all 3596
imp 3597 76
imp 3598 809
imp 3599 76
imp 3600 76
imp 3564 3601
imp 3602 76
imp 3603 76
all 3604
imp 3605 76
imp 3606 76
all 3607
imp 3608 76
imp 3609 76
all 3610
imp 3611 76
imp 3612 76
all 3613
imp 3614 76
imp 3563 3615
imp 3616 76
imp 3559 3617
imp 3618 76
imp 3619 841
imp 3620 76
imp 3621 76
all 3622
imp 3623 76
imp 3624 848
imp 3625 76
imp 3626 76
imp 3553 3627
imp 3628 76
imp 3629 76
all 3630
imp 3631 76
imp 3632 76
all 3633
imp 3634 76
imp 3456 3635
all 3636
spec 862 486 1972
spec 3637 201 3638
spec 3442 99 3639
mp 3138 3640 1972
+ 114 99
= 200 3642
+ 200 114
= 486 3644
= 199 746
imp 3646 76
all 3647
imp 3648 76
+ 751 114
= 17 3650
imp 3651 76
all 3652
imp 3653 76
imp 3654 76
imp 3649 3655
imp 3656 76
= 7 772
imp 3658 76
all 3659
imp 3660 76
imp 3523 1142
imp 3662 76
imp 3663 76
all 3664
imp 3665 76
imp 3666 581
imp 3667 76
imp 3668 76
imp 296 3669
imp 3670 76
imp 3671 76
all 3672
imp 3673 76
imp 3674 76
all 3675
imp 3676 76
imp 3661 3677
all 3678
imp 3679 76
imp 3657 3680
imp 3681 76
imp 3682 76
imp 332 3683
imp 3684 76
imp 3685 76
all 3686
imp 3687 76
imp 3688 76
all 3689
imp 3690 76
= 3554 623
imp 3692 76
all 3693
imp 3694 76
imp 3695 161
+ 623 1
= 3697 368
imp 3698 76
all 3699
imp 3700 76
+ 635 99
= 3702 413
= 199 647
imp 3704 76
all 3705
imp 3706 76
+ 652 114
= 17 3708
imp 3709 76
all 3710
imp 3711 76
imp 3712 76
imp 3707 3713
imp 3714 76
imp 3715 76
imp 644 3716
imp 3717 76
imp 3718 76
imp 383 3719
imp 3720 76
imp 3721 76
all 3722
imp 3723 76
imp 3724 76
all 3725
imp 3726 76
imp 3727 520
imp 3728 76
imp 3729 76
imp 3598 3730
imp 3731 76
imp 3732 76
imp 3703 3733
imp 3734 76
imp 3735 76
all 3736
imp 3737 76
imp 3738 76
all 3739
imp 3740 76
imp 3741 76
all 3742
imp 3743 76
imp 3744 76
all 3745
imp 3746 76
imp 3701 3747
imp 3748 76
imp 3696 3749
imp 3750 76
= 623 545
imp 3752 76
all 3753
imp 3754 76
imp 3755 91
imp 3755 76
imp 3757 552
imp 3758 76
imp 3756 3759
imp 3760 76
imp 3761 76
imp 3751 3762
imp 3763 76
imp 3764 76
all 3765
imp 3766 76
= 486 8
imp 3768 76
imp 3767 3769
imp 3770 76
imp 3771 76
imp 3691 3772
imp 3773 76
imp 3774 76
all 3775
imp 3776 76
imp 3777 76
all 3778
= 2163 2822
imp 3780 76
all 3781
imp 3782 76
+ 2827 366
= 17 3784
imp 3785 76
all 3786
imp 3787 76
imp 3788 76
imp 3783 3789
imp 3790 76
imp 2905 1142
imp 3792 76
imp 3793 76
all 3794
imp 3795 76
imp 3796 581
imp 3797 76
imp 3798 76
imp 296 3799
imp 3800 76
imp 3801 76
all 3802
imp 3803 76
imp 3804 76
all 3805
imp 3806 76
imp 2839 3807
all 3808
imp 3809 76
imp 3791 3810
imp 3811 76
imp 3812 76
imp 332 3813
imp 3814 76
imp 3815 76
all 3816
imp 3817 76
imp 3818 76
all 3819
imp 3820 76
= 333 1320
imp 3822 76
all 3823
imp 3824 76
+ 1325 99
= 17 3826
imp 3827 76
all 3828
imp 3829 76
imp 3830 76
imp 3825 3831
imp 3832 76
imp 3325 1142
imp 3834 76
imp 3835 76
all 3836
imp 3837 76
imp 3838 581
imp 3839 76
imp 3840 76
imp 296 3841
imp 3842 76
imp 3843 76
all 3844
imp 3845 76
imp 3846 76
all 3847
imp 3848 76
imp 3258 3849
all 3850
imp 3851 76
imp 3833 3852
imp 3853 76
imp 3854 76
imp 332 3855
imp 3856 76
imp 3857 76
all 3858
imp 3859 76
imp 3860 76
all 3861
imp 3862 76
* 1310 5
s 3864
= 199 3865
imp 3866 76
all 3867
imp 3868 76
* 1 3865
+ 3870 114
= 17 3871
imp 3872 76
all 3873
imp 3874 76
imp 3875 76
imp 3869 3876
imp 3877 76
= 7 635
imp 3879 76
all 3880
imp 3881 76
+ 1722 1
= 3883 114
imp 3884 76
all 3885
imp 3886 76
imp 3887 161
= 115 1721
imp 3889 76
all 3890
imp 3891 76
= 367 2069
v n26
= 147 3894
imp 3895 76
all 3896
imp 3897 76
imp 3898 408
all 3899
all 3900
s 3270
* 3902 5
s 3903
= 412 3904
imp 3905 76
all 3906
imp 3907 76
* 1 3904
+ 3909 200
= 17 3910
imp 3911 76
all 3912
imp 3913 76
imp 3914 76
imp 3908 3915
imp 3916 76
imp 3917 76
imp 3901 3918
imp 3919 76
imp 3920 76
imp 383 3921
imp 3922 76
imp 3923 76
all 3924
imp 3925 76
imp 3926 76
all 3927
imp 3928 76
imp 3929 523
imp 3930 76
imp 3931 76
imp 3893 3932
imp 3933 76
imp 3934 76
all 3935
imp 3936 76
imp 3937 76
all 3938
imp 3939 76
imp 3940 76
all 3941
imp 3942 76
imp 3943 76
all 3944
imp 3945 76
imp 3892 3946
imp 3947 76
imp 3888 3948
imp 3949 76
imp 3950 1142
imp 3951 76
imp 3952 76
all 3953
imp 3954 76
imp 3955 581
imp 3956 76
imp 3957 76
imp 296 3958
imp 3959 76
imp 3960 76
all 3961
imp 3962 76
imp 3963 76
all 3964
imp 3965 76
imp 3882 3966
all 3967
imp 3968 76
imp 3878 3969
imp 3970 76
imp 3971 76
imp 332 3972
imp 3973 76
imp 3974 76
all 3975
imp 3976 76
imp 3977 76
all 3978
imp 3979 76
= 3043 368
imp 3981 76
all 3982
imp 3983 76
imp 3984 161
+ 368 1
= 3986 772
imp 3987 76
all 3988
imp 3989 76
+ 413 99
= 3991 892
= 199 3573
imp 3993 76
all 3994
imp 3995 76
+ 3578 114
= 17 3997
imp 3998 76
all 3999
imp 4000 76
imp 4001 76
imp 3996 4002
imp 4003 76
imp 4004 76
imp 3571 4005
imp 4006 76
imp 4007 76
imp 383 4008
imp 4009 76
imp 4010 76
all 4011
imp 4012 76
imp 4013 76
all 4014
imp 4015 76
imp 4016 520
imp 4017 76
imp 4018 76
imp 3087 4019
imp 4020 76
imp 4021 76
imp 3992 4022
imp 4023 76
imp 4024 76
all 4025
imp 4026 76
imp 4027 76
all 4028
imp 4029 76
imp 4030 76
all 4031
imp 4032 76
imp 4033 76
all 4034
imp 4035 76
imp 3990 4036
imp 4037 76
imp 3985 4038
imp 4039 76
= 368 545
imp 4041 76
all 4042
imp 4043 76
imp 4044 91
imp 4044 76
imp 4046 552
imp 4047 76
imp 4045 4048
imp 4049 76
imp 4050 76
imp 4040 4051
imp 4052 76
imp 4053 76
all 4054
imp 4055 76
imp 4056 848
imp 4057 76
imp 4058 76
imp 3980 4059
imp 4060 76
imp 4061 76
all 4062
imp 4063 76
imp 4064 76
all 4065
imp 4066 76
imp 3863 4067
imp 353 3677
all 4069
imp 4070 76
imp 349 4071
imp 4072 76
imp 4073 76
imp 332 4074
imp 4075 76
imp 4076 76
all 4077
imp 4078 76
imp 4079 76
all 4080
imp 4081 76
+ 1472 1
= 4083 114
imp 4084 76
all 4085
imp 4086 76
imp 4087 161
= 115 637
imp 4089 76
all 4090
imp 4091 76
= 367 2441
v n27
= 147 4094
imp 4095 76
all 4096
imp 4097 76
imp 4098 408
all 4099
all 4100
s 3468
* 4102 5
s 4103
= 412 4104
imp 4105 76
all 4106
imp 4107 76
* 1 4104
+ 4109 200
= 17 4110
imp 4111 76
all 4112
imp 4113 76
imp 4114 76
imp 4108 4115
imp 4116 76
imp 4117 76
imp 4101 4118
imp 4119 76
imp 4120 76
imp 383 4121
imp 4122 76
imp 4123 76
all 4124
imp 4125 76
imp 4126 76
all 4127
imp 4128 76
imp 4129 523
imp 4130 76
imp 4131 76
imp 4093 4132
imp 4133 76
imp 4134 76
all 4135
imp 4136 76
imp 4137 76
all 4138
imp 4139 76
imp 4140 76
all 4141
imp 4142 76
imp 4143 76
all 4144
imp 4145 76
imp 4092 4146
imp 4147 76
imp 4088 4148
imp 4149 76
imp 4150 1142
imp 4151 76
imp 4152 76
all 4153
imp 4154 76
imp 4155 581
imp 4156 76
imp 4157 76
imp 296 4158
imp 4159 76
imp 4160 76
all 4161
imp 4162 76
imp 4163 76
all 4164
imp 4165 76
imp 622 4166
all 4167
imp 4168 76
imp 618 4169
imp 4170 76
imp 4171 76
imp 332 4172
imp 4173 76
imp 4174 76
all 4175
imp 4176 76
imp 4177 76
all 4178
imp 4179 76
= 3159 200
imp 4181 76
all 4182
imp 4183 76
imp 4184 161
= 730 635
imp 4186 76
all 4187
imp 4188 76
= 735 384
imp 3203 809
imp 4191 76
imp 4192 76
imp 4190 4193
imp 4194 76
imp 4195 76
all 4196
imp 4197 76
imp 4198 76
all 4199
imp 4200 76
imp 4201 76
all 4202
imp 4203 76
imp 4204 76
all 4205
imp 4206 76
imp 4189 4207
imp 4208 76
imp 4185 4209
imp 4210 76
imp 4211 1241
imp 4212 76
imp 4213 76
all 4214
imp 4215 76
imp 4216 848
imp 4217 76
imp 4218 76
imp 4180 4219
imp 4220 76
imp 4221 76
all 4222
imp 4223 76
imp 4224 76
all 4225
imp 4226 76
imp 4082 4227
all 4228
spec 1260 478 1972
spec 4229 366 4230
spec 4068 114 4231
mp 3821 4232 1972
+ 486 200
= 366 4234
+ 366 486
= 478 4236
= 354 1
= 4234 1
+ 122 25
+ 120 122
= 4241 1
+ 2819 8
+ 1 18
+ 478 366
= 4244 4245
= 1 3642
= 1 478
refl 366
law 4249
subst 4248 366 2819 1972 4250
refl 2819
law 4252
subst 4247 2819 366 4251 4253
+ 478 1
= 4255 4245
= 1 18
= 1 366
refl 486
law 4259
subst 4258 486 8 1972 4260
refl 8
law 4262
subst 4257 8 486 4261 4263
refl 4236
law 4265
subst 4256 486 8 4264 4266
subst 4246 366 2819 4254 4267
+ 17 99
+ 5 4269
+ 1 4270
+ 3642 18
= 1 4272
= 4272 1
+ 4269 13
+ 99 114
+ 5 17
+ 4276 4277
= 4278 1
+ 5 99
+ 1 4280
+ 17 4281
+ 17 114
+ 5 4283
+ 99 4284
= 4285 1
+ 17 4280
+ 1 4287
+ 99 4283
+ 5 4289
= 4290 8
+ 99 25
+ 17 100
= 4292 4293
+ 114 8
+ 5 115
= 4295 4296
all 4297
spec 34 17 1972
spec 4298 5 4299
spec 4294 99 4300
refl 4288
law 4302
subst 4291 4287 4270 4301 4303
+ 99 8
+ 5 100
= 4305 4306
spec 4298 1 4299
spec 4307 4280 4308
subst 4286 4288 4271 4304 4309
+ 99 13
+ 17 4311
+ 114 4277
+ 99 4313
= 4314 100
= 4313 1
+ 1 122
+ 5 120
= 4318 8
+ 1 114
= 115 4320
spec 15 99 1972
spec 4321 5 4322
refl 4317
law 4324
subst 4319 122 4280 4323 4325
+ 200 8
+ 5 730
= 4327 4328
all 4329
spec 34 99 1972
spec 4330 1 4331
spec 4297 5 4332
subst 4316 4317 4281 4326 4333
refl 4312
law 4335
subst 4315 4311 4281 4334 4336
+ 4276 1
+ 99 115
= 4338 4339
+ 114 5
+ 4341 1
= 4342 4295
all 4343
spec 23 17 1972
spec 4344 99 4345
spec 4340 13 4346
subst 4279 4312 4282 4337 4347
subst 4279 4282 4271 4310 4348
+ 4269 8
+ 4276 18
= 4351 4338
= 25 42
spec 15 5 1972
spec 4353 1 4354
refl 4350
law 4356
subst 4352 8 13 4355 4357
= 4272 4244
spec 4321 17 4322
refl 4243
law 4361
subst 4359 2819 4269 4360 4362
subst 4274 4350 4275 4358 4363
subst 4274 4275 4271 4349 4364
subst 4273 4243 4271 4365 4362
+ 4280 42
+ 4283 4280
= 4368 1
+ 1 4269
+ 5 4370
all 4307
spec 34 5 1972
spec 4372 1 4373
spec 32 4269 4374
+ 99 42
+ 5 4376
+ 114 4280
+ 17 4378
= 4379 25
= 4378 1
+ 1 2819
+ 5 3642
= 4383 8
refl 4382
law 4385
subst 4384 2819 4269 4360 4386
spec 4297 17 4332
subst 4381 4382 4370 4387 4388
refl 4377
law 4390
subst 4380 4376 4370 4389 4391
+ 4283 1
+ 17 115
= 4393 4394
+ 122 1
= 4396 4305
all 4397
spec 23 5 1972
spec 4398 99 4399
spec 4395 42 4400
subst 4369 4377 4371 4392 4401
subst 4369 4371 4271 4375 4402
+ 4280 25
+ 4283 122
= 4405 4393
+ 1 99
= 100 4407
spec 15 17 1972
spec 4408 1 4409
refl 4404
law 4411
subst 4406 25 42 4410 4412
= 4241 4317
refl 4240
law 4415
subst 4414 122 4280 4323 4416
subst 4242 4404 4367 4413 4417
subst 4242 4367 4271 4403 4418
subst 4242 4271 4243 4366 4419
subst 4242 4243 4236 4268 4420
+ 1 200
= 4422 4241
= 1 486
= 724 1284
imp 4425 76
all 4426
imp 4427 76
+ 1289 486
= 17 4429
imp 4430 76
all 4431
imp 4432 76
imp 4433 76
imp 4428 4434
imp 4435 76
= 7 1310
imp 4437 76
all 4438
imp 4439 76
imp 4440 3539
all 4441
imp 4442 76
imp 4436 4443
imp 4444 76
imp 4445 76
imp 332 4446
imp 4447 76
imp 4448 76
all 4449
imp 4450 76
imp 4451 76
all 4452
imp 4453 76
= 881 1284
imp 4455 76
all 4456
imp 4457 76
+ 1289 478
= 17 4459
imp 4460 76
all 4461
imp 4462 76
imp 4463 76
imp 4458 4464
imp 4465 76
+ 1480 1
= 4467 114
imp 4468 76
all 4469
imp 4470 76
imp 4471 161
= 115 645
imp 4473 76
all 4474
imp 4475 76
= 367 2323
= 147 4102
imp 4478 76
all 4479
imp 4480 76
imp 4481 408
all 4482
all 4483
s 2678
* 4485 5
s 4486
= 412 4487
imp 4488 76
all 4489
imp 4490 76
* 1 4487
+ 4492 200
= 17 4493
imp 4494 76
all 4495
imp 4496 76
imp 4497 76
imp 4491 4498
imp 4499 76
imp 4500 76
imp 4484 4501
imp 4502 76
imp 4503 76
imp 383 4504
imp 4505 76
imp 4506 76
all 4507
imp 4508 76
imp 4509 76
all 4510
imp 4511 76
imp 4512 523
imp 4513 76
imp 4514 76
imp 4477 4515
imp 4516 76
imp 4517 76
all 4518
imp 4519 76
imp 4520 76
all 4521
imp 4522 76
imp 4523 76
all 4524
imp 4525 76
imp 4526 76
all 4527
imp 4528 76
imp 4476 4529
imp 4530 76
imp 4472 4531
imp 4532 76
imp 4533 557
imp 4534 76
imp 4535 76
all 4536
imp 4537 76
imp 4538 581
imp 4539 76
imp 4540 76
imp 296 4541
imp 4542 76
imp 4543 76
all 4544
imp 4545 76
imp 4546 76
all 4547
imp 4548 76
imp 4440 4549
all 4550
imp 4551 76
imp 4466 4552
imp 4553 76
imp 4554 76
imp 332 4555
imp 4556 76
imp 4557 76
all 4558
imp 4559 76
imp 4560 76
all 4561
imp 4562 76
= 356 2213
imp 4564 76
all 4565
imp 4566 76
+ 2218 354
= 17 4568
imp 4569 76
all 4570
imp 4571 76
imp 4572 76
imp 4567 4573
imp 4574 76
= 7 900
imp 4576 76
all 4577
imp 4578 76
+ 2331 1
= 4580 114
imp 4581 76
all 4582
imp 4583 76
imp 4584 161
= 115 1722
imp 4586 76
all 4587
imp 4588 76
= 367 2070
s 3894
= 147 4591
imp 4592 76
all 4593
imp 4594 76
imp 4595 408
all 4596
all 4597
s 3902
* 4599 5
s 4600
= 412 4601
imp 4602 76
all 4603
imp 4604 76
* 1 4601
+ 4606 200
= 17 4607
imp 4608 76
all 4609
imp 4610 76
imp 4611 76
imp 4605 4612
imp 4613 76
imp 4614 76
imp 4598 4615
imp 4616 76
imp 4617 76
imp 383 4618
imp 4619 76
imp 4620 76
all 4621
imp 4622 76
imp 4623 76
all 4624
imp 4625 76
imp 4626 523
imp 4627 76
imp 4628 76
imp 4590 4629
imp 4630 76
imp 4631 76
all 4632
imp 4633 76
imp 4634 76
all 4635
imp 4636 76
imp 4637 76
all 4638
imp 4639 76
imp 4640 76
all 4641
imp 4642 76
imp 4589 4643
imp 4644 76
imp 4585 4645
imp 4646 76
imp 4647 557
imp 4648 76
imp 4649 76
all 4650
imp 4651 76
imp 4652 581
imp 4653 76
imp 4654 76
imp 296 4655
imp 4656 76
imp 4657 76
all 4658
imp 4659 76
imp 4660 76
all 4661
imp 4662 76
imp 4579 4663
all 4664
imp 4665 76
imp 4575 4666
imp 4667 76
imp 4668 76
imp 332 4669
imp 4670 76
imp 4671 76
all 4672
imp 4673 76
imp 4674 76
all 4675
imp 4676 76
= 2163 2213
imp 4678 76
all 4679
imp 4680 76
+ 2218 366
= 17 4682
imp 4683 76
all 4684
imp 4685 76
imp 4686 76
imp 4681 4687
imp 4688 76
imp 3950 557
imp 4690 76
imp 4691 76
all 4692
imp 4693 76
imp 4694 581
imp 4695 76
imp 4696 76
imp 296 4697
imp 4698 76
imp 4699 76
all 4700
imp 4701 76
imp 4702 76
all 4703
imp 4704 76
imp 4579 4705
all 4706
imp 4707 76
imp 4689 4708
imp 4709 76
imp 4710 76
imp 332 4711
imp 4712 76
imp 4713 76
all 4714
imp 4715 76
imp 4716 76
all 4717
imp 4718 76
= 333 3865
imp 4720 76
all 4721
imp 4722 76
+ 3870 99
= 17 4724
imp 4725 76
all 4726
imp 4727 76
imp 4728 76
imp 4723 4729
imp 4730 76
imp 4731 3969
imp 4732 76
imp 4733 76
imp 332 4734
imp 4735 76
imp 4736 76
all 4737
imp 4738 76
imp 4739 76
all 4740
imp 4741 76
= 486 115
imp 4742 4743
imp 4719 4744
imp 4677 4745
= 1822 2179
imp 4747 76
all 4748
imp 4749 76
+ 2184 449
= 17 4751
imp 4752 76
all 4753
imp 4754 76
imp 4755 76
imp 4750 4756
imp 4757 76
= 7 414
imp 4759 76
all 4760
imp 4761 76
+ 2078 1
= 4763 114
imp 4764 76
all 4765
imp 4766 76
imp 4767 161
= 115 1472
imp 4769 76
all 4770
imp 4771 76
= 367 2442
s 4094
= 147 4774
imp 4775 76
all 4776
imp 4777 76
imp 4778 408
all 4779
all 4780
s 4102
* 4782 5
s 4783
= 412 4784
imp 4785 76
all 4786
imp 4787 76
* 1 4784
+ 4789 200
= 17 4790
imp 4791 76
all 4792
imp 4793 76
imp 4794 76
imp 4788 4795
imp 4796 76
imp 4797 76
imp 4781 4798
imp 4799 76
imp 4800 76
imp 383 4801
imp 4802 76
imp 4803 76
all 4804
imp 4805 76
imp 4806 76
all 4807
imp 4808 76
imp 4809 523
imp 4810 76
imp 4811 76
imp 4773 4812
imp 4813 76
imp 4814 76
all 4815
imp 4816 76
imp 4817 76
all 4818
imp 4819 76
imp 4820 76
all 4821
imp 4822 76
imp 4823 76
all 4824
imp 4825 76
imp 4772 4826
imp 4827 76
imp 4768 4828
imp 4829 76
imp 4830 557
imp 4831 76
imp 4832 76
all 4833
imp 4834 76
imp 4835 581
imp 4836 76
imp 4837 76
imp 296 4838
imp 4839 76
imp 4840 76
all 4841
imp 4842 76
imp 4843 76
all 4844
imp 4845 76
imp 4762 4846
all 4847
imp 4848 76
imp 4758 4849
imp 4850 76
imp 4851 76
imp 332 4852
imp 4853 76
imp 4854 76
all 4855
imp 4856 76
imp 4857 76
all 4858
imp 4859 76
imp 4150 557
imp 4861 76
imp 4862 76
all 4863
imp 4864 76
imp 4865 581
imp 4866 76
imp 4867 76
imp 296 4868
imp 4869 76
imp 4870 76
all 4871
imp 4872 76
imp 4873 76
all 4874
imp 4875 76
imp 4762 4876
all 4877
imp 4878 76
imp 2587 4879
imp 4880 76
imp 4881 76
imp 332 4882
imp 4883 76
imp 4884 76
all 4885
imp 4886 76
imp 4887 76
all 4888
imp 4889 76
= 333 902
imp 4891 76
all 4892
imp 4893 76
+ 907 99
= 17 4895
imp 4896 76
all 4897
imp 4898 76
imp 4899 76
imp 4894 4900
imp 4901 76
= 7 413
imp 4903 76
all 4904
imp 4905 76
imp 4906 4166
all 4907
imp 4908 76
imp 4902 4909
imp 4910 76
imp 4911 76
imp 332 4912
imp 4913 76
imp 4914 76
all 4915
imp 4916 76
imp 4917 76
all 4918
imp 4919 76
= 366 8
imp 4920 4921
imp 4890 4922
imp 4860 4923
all 4924
= 7 1730
imp 4926 76
all 4927
imp 4928 76
+ 2450 1
= 4930 114
imp 4931 76
all 4932
imp 4933 76
imp 4934 161
= 115 2323
imp 4936 76
all 4937
imp 4938 76
= 367 2678
v n28
s 4941
= 147 4942
imp 4943 76
all 4944
imp 4945 76
imp 4946 408
all 4947
all 4948
s 4591
* 4950 5
s 4951
= 412 4952
imp 4953 76
all 4954
imp 4955 76
* 1 4952
+ 4957 200
= 17 4958
imp 4959 76
all 4960
imp 4961 76
imp 4962 76
imp 4956 4963
imp 4964 76
imp 4965 76
imp 4949 4966
imp 4967 76
imp 4968 76
imp 383 4969
imp 4970 76
imp 4971 76
all 4972
imp 4973 76
imp 4974 76
all 4975
imp 4976 76
imp 4977 523
imp 4978 76
imp 4979 76
imp 4940 4980
imp 4981 76
imp 4982 76
all 4983
imp 4984 76
imp 4985 76
all 4986
imp 4987 76
imp 4988 76
all 4989
imp 4990 76
imp 4991 76
all 4992
imp 4993 76
imp 4939 4994
imp 4995 76
imp 4935 4996
imp 4997 76
imp 4998 557
imp 4999 76
imp 5000 76
all 5001
imp 5002 76
imp 5003 581
imp 5004 76
imp 5005 76
imp 296 5006
imp 5007 76
imp 5008 76
all 5009
imp 5010 76
imp 5011 76
all 5012
imp 5013 76
imp 4929 5014
all 5015
imp 5016 76
imp 2563 5017
imp 5018 76
imp 5019 76
imp 332 5020
imp 5021 76
imp 5022 76
all 5023
imp 5024 76
imp 5025 76
all 5026
imp 5027 76
+ 2323 1
= 5029 114
imp 5030 76
all 5031
imp 5032 76
imp 5033 161
= 115 2322
imp 5035 76
all 5036
imp 5037 76
= 367 2677
= 147 4941
imp 5040 76
all 5041
imp 5042 76
imp 5043 408
all 5044
all 5045
* 4591 5
s 5047
= 412 5048
imp 5049 76
all 5050
imp 5051 76
* 1 5048
+ 5053 200
= 17 5054
imp 5055 76
all 5056
imp 5057 76
imp 5058 76
imp 5052 5059
imp 5060 76
imp 5061 76
imp 5046 5062
imp 5063 76
imp 5064 76
imp 383 5065
imp 5066 76
imp 5067 76
all 5068
imp 5069 76
imp 5070 76
all 5071
imp 5072 76
imp 5073 523
imp 5074 76
imp 5075 76
imp 5039 5076
imp 5077 76
imp 5078 76
all 5079
imp 5080 76
imp 5081 76
all 5082
imp 5083 76
imp 5084 76
all 5085
imp 5086 76
imp 5087 76
all 5088
imp 5089 76
imp 5038 5090
imp 5091 76
imp 5034 5092
imp 5093 76
imp 5094 557
imp 5095 76
imp 5096 76
all 5097
imp 5098 76
imp 5099 581
imp 5100 76
imp 5101 76
imp 296 5102
imp 5103 76
imp 5104 76
all 5105
imp 5106 76
imp 5107 76
all 5108
imp 5109 76
imp 4929 5110
all 5111
imp 5112 76
imp 2958 5113
imp 5114 76
imp 5115 76
imp 332 5116
imp 5117 76
imp 5118 76
all 5119
imp 5120 76
imp 5121 76
all 5122
imp 5123 76
= 333 416
imp 5125 76
all 5126
imp 5127 76
+ 421 99
= 17 5129
imp 5130 76
all 5131
imp 5132 76
imp 5133 76
imp 5128 5134
imp 5135 76
= 7 892
imp 5137 76
all 5138
imp 5139 76
imp 5094 1142
imp 5141 76
imp 5142 76
all 5143
imp 5144 76
imp 5145 581
imp 5146 76
imp 5147 76
imp 296 5148
imp 5149 76
imp 5150 76
all 5151
imp 5152 76
imp 5153 76
all 5154
imp 5155 76
imp 5140 5156
all 5157
imp 5158 76
imp 5136 5159
imp 5160 76
imp 5161 76
imp 332 5162
imp 5163 76
imp 5164 76
all 5165
imp 5166 76
imp 5167 76
all 5168
imp 5169 76
imp 5170 847
imp 5124 5171
imp 5028 5172
all 5173
all 5174
spec 5175 200 1972
spec 4925 99 5176
spec 4746 5 5177
mp 4563 5178 1972
mp 4454 5179 1972
mp 3691 5180 1972
refl 200
law 5182
subst 4424 200 122 5181 5183
= 121 4241
= 1 200
= 3554 624
imp 5187 76
all 5188
imp 5189 76
imp 5190 161
= 625 368
imp 5192 76
all 5193
imp 5194 76
+ 900 99
= 5196 413
= 199 1482
imp 5198 76
all 5199
imp 5200 76
+ 1487 114
= 17 5202
imp 5203 76
all 5204
imp 5205 76
imp 5206 76
imp 5201 5207
imp 5208 76
imp 5209 76
imp 1479 5210
imp 5211 76
imp 5212 76
imp 383 5213
imp 5214 76
imp 5215 76
all 5216
imp 5217 76
imp 5218 76
all 5219
imp 5220 76
imp 5221 520
imp 5222 76
imp 5223 76
imp 3598 5224
imp 5225 76
imp 5226 76
imp 5197 5227
imp 5228 76
imp 5229 76
all 5230
imp 5231 76
imp 5232 76
all 5233
imp 5234 76
imp 5235 76
all 5236
imp 5237 76
imp 5238 76
all 5239
imp 5240 76
imp 5195 5241
imp 5242 76
imp 5191 5243
imp 5244 76
= 624 545
imp 5246 76
all 5247
imp 5248 76
imp 5249 76
imp 5250 1375
imp 5249 1377
imp 5252 76
imp 5251 5253
imp 5254 76
imp 5255 76
imp 5245 5256
imp 5257 76
imp 5258 76
all 5259
imp 5260 76
= 2311 624
imp 5262 76
all 5263
imp 5264 76
imp 5265 161
= 625 744
imp 5267 76
all 5268
imp 5269 76
= 5196 414
imp 2358 5224
imp 5272 76
imp 5273 76
imp 5271 5274
imp 5275 76
imp 5276 76
all 5277
imp 5278 76
imp 5279 76
all 5280
imp 5281 76
imp 5282 76
all 5283
imp 5284 76
imp 5285 76
all 5286
imp 5287 76
imp 5270 5288
imp 5289 76
imp 5266 5290
imp 5291 76
= 200 1
imp 5250 5293
= 200 0
imp 5249 5295
imp 5296 76
imp 5294 5297
imp 5298 76
imp 5299 76
imp 5292 5300
imp 5301 76
imp 5302 76
all 5303
imp 5304 76
= 2058 744
imp 5306 76
all 5307
imp 5308 76
imp 5309 161
= 3554 1310
imp 5311 76
all 5312
imp 5313 76
+ 414 99
= 5315 1730
= 199 2333
imp 5317 76
all 5318
imp 5319 76
+ 2338 114
= 17 5321
imp 5322 76
all 5323
imp 5324 76
imp 5325 76
imp 5320 5326
imp 5327 76
imp 5328 76
imp 2330 5329
imp 5330 76
imp 5331 76
imp 383 5332
imp 5333 76
imp 5334 76
all 5335
imp 5336 76
imp 5337 76
all 5338
imp 5339 76
imp 5340 520
imp 5341 76
imp 5342 76
imp 2105 5343
imp 5344 76
imp 5345 76
imp 5316 5346
imp 5347 76
imp 5348 76
all 5349
imp 5350 76
imp 5351 76
all 5352
imp 5353 76
imp 5354 76
all 5355
imp 5356 76
imp 5357 76
all 5358
imp 5359 76
imp 5314 5360
imp 5361 76
imp 5310 5362
imp 5363 76
= 744 545
imp 5365 76
all 5366
imp 5367 76
imp 5368 76
= 486 1
imp 5369 5370
= 486 0
imp 5368 5372
imp 5373 76
imp 5371 5374
imp 5375 76
imp 5376 76
imp 5364 5377
imp 5378 76
imp 5379 76
all 5380
imp 5381 76
= 3043 744
imp 5383 76
all 5384
imp 5385 76
imp 5386 161
= 3554 772
imp 5388 76
all 5389
imp 5390 76
= 5315 892
imp 3087 5343
imp 5393 76
imp 5394 76
imp 5392 5395
imp 5396 76
imp 5397 76
all 5398
imp 5399 76
imp 5400 76
all 5401
imp 5402 76
imp 5403 76
all 5404
imp 5405 76
imp 5406 76
all 5407
imp 5408 76
imp 5391 5409
imp 5410 76
imp 5387 5411
imp 5412 76
= 114 1
imp 5369 5414
= 114 0
imp 5368 5416
imp 5417 76
imp 5415 5418
imp 5419 76
imp 5420 76
imp 5413 5421
imp 5422 76
imp 5423 76
all 5424
imp 5425 76
= 200 100
imp 4056 5427
imp 5426 5428
imp 5382 5429
= 2430 1310
imp 5431 76
all 5432
imp 5433 76
imp 5434 161
= 3043 900
imp 5436 76
all 5437
imp 5438 76
+ 1730 99
= 5440 645
= 199 2080
imp 5442 76
all 5443
imp 5444 76
+ 2085 114
= 17 5446
imp 5447 76
all 5448
imp 5449 76
imp 5450 76
imp 5445 5451
imp 5452 76
imp 5453 76
imp 2077 5454
imp 5455 76
imp 5456 76
imp 383 5457
imp 5458 76
imp 5459 76
all 5460
imp 5461 76
imp 5462 76
all 5463
imp 5464 76
imp 5465 520
imp 5466 76
imp 5467 76
imp 2477 5468
imp 5469 76
imp 5470 76
imp 5441 5471
imp 5472 76
imp 5473 76
all 5474
imp 5475 76
imp 5476 76
all 5477
imp 5478 76
imp 5479 76
all 5480
imp 5481 76
imp 5482 76
all 5483
imp 5484 76
imp 5439 5485
imp 5486 76
imp 5435 5487
imp 5488 76
= 1310 545
imp 5490 76
all 5491
imp 5492 76
imp 5493 76
= 366 1
imp 5494 5495
= 366 0
imp 5493 5497
imp 5498 76
imp 5496 5499
imp 5500 76
imp 5501 76
imp 5489 5502
imp 5503 76
imp 5504 76
all 5505
imp 5506 76
= 3159 1310
imp 5508 76
all 5509
imp 5510 76
imp 5511 161
= 3043 635
imp 5513 76
all 5514
imp 5515 76
= 5440 384
imp 3203 5468
imp 5518 76
imp 5519 76
imp 5517 5520
imp 5521 76
imp 5522 76
all 5523
imp 5524 76
imp 5525 76
all 5526
imp 5527 76
imp 5528 76
all 5529
imp 5530 76
imp 5531 76
all 5532
imp 5533 76
imp 5516 5534
imp 5535 76
imp 5512 5536
imp 5537 76
imp 5494 1419
imp 5493 1421
imp 5540 76
imp 5539 5541
imp 5542 76
imp 5543 76
imp 5538 5544
imp 5545 76
imp 5546 76
all 5547
imp 5548 76
= 3159 772
imp 5550 76
all 5551
imp 5552 76
imp 5553 161
+ 772 1
= 5555 635
imp 5556 76
all 5557
imp 5558 76
+ 892 99
= 5560 384
= 199 3062
imp 5562 76
all 5563
imp 5564 76
+ 3067 114
= 17 5566
imp 5567 76
all 5568
imp 5569 76
imp 5570 76
imp 5565 5571
imp 5572 76
imp 5573 76
imp 3060 5574
imp 5575 76
imp 5576 76
imp 383 5577
imp 5578 76
imp 5579 76
all 5580
imp 5581 76
imp 5582 76
all 5583
imp 5584 76
imp 5585 520
imp 5586 76
imp 5587 76
imp 3203 5588
imp 5589 76
imp 5590 76
imp 5561 5591
imp 5592 76
imp 5593 76
all 5594
imp 5595 76
imp 5596 76
all 5597
imp 5598 76
imp 5599 76
all 5600
imp 5601 76
imp 5602 76
all 5603
imp 5604 76
imp 5559 5605
imp 5606 76
imp 5554 5607
imp 5608 76
= 772 545
imp 5610 76
all 5611
imp 5612 76
imp 5613 91
imp 5613 76
imp 5615 552
imp 5616 76
imp 5614 5617
imp 5618 76
imp 5619 76
imp 5609 5620
imp 5621 76
imp 5622 76
all 5623
imp 5624 76
imp 5625 3768
imp 5549 5626
imp 5507 5627
all 5628
= 2666 900
imp 5630 76
all 5631
imp 5632 76
imp 5633 161
= 3159 414
imp 5635 76
all 5636
imp 5637 76
+ 645 99
= 5639 1722
= 199 2452
imp 5641 76
all 5642
imp 5643 76
+ 2457 114
= 17 5645
imp 5646 76
all 5647
imp 5648 76
imp 5649 76
imp 5644 5650
imp 5651 76
imp 5652 76
imp 2449 5653
imp 5654 76
imp 5655 76
imp 383 5656
imp 5657 76
imp 5658 76
all 5659
imp 5660 76
imp 5661 76
all 5662
imp 5663 76
imp 5664 520
imp 5665 76
imp 5666 76
imp 2713 5667
imp 5668 76
imp 5669 76
imp 5640 5670
imp 5671 76
imp 5672 76
all 5673
imp 5674 76
imp 5675 76
all 5676
imp 5677 76
imp 5678 76
all 5679
imp 5680 76
imp 5681 76
all 5682
imp 5683 76
imp 5638 5684
imp 5685 76
imp 5634 5686
imp 5687 76
= 900 545
imp 5689 76
all 5690
imp 5691 76
imp 5692 76
imp 5693 1375
imp 5692 1377
imp 5695 76
imp 5694 5696
imp 5697 76
imp 5698 76
imp 5688 5699
imp 5700 76
imp 5701 76
all 5702
imp 5703 76
= 2840 900
imp 5705 76
all 5706
imp 5707 76
imp 5708 161
= 3159 413
imp 5710 76
all 5711
imp 5712 76
= 5639 1721
imp 2884 5667
imp 5715 76
imp 5716 76
imp 5714 5717
imp 5718 76
imp 5719 76
all 5720
imp 5721 76
imp 5722 76
all 5723
imp 5724 76
imp 5725 76
all 5726
imp 5727 76
imp 5728 76
all 5729
imp 5730 76
imp 5713 5731
imp 5732 76
imp 5709 5733
imp 5734 76
imp 5693 1419
imp 5692 1421
imp 5737 76
imp 5736 5738
imp 5739 76
imp 5740 76
imp 5735 5741
imp 5742 76
imp 5743 76
all 5744
imp 5745 76
= 2840 635
imp 5747 76
all 5748
imp 5749 76
imp 5750 161
+ 635 1
= 5752 413
imp 5753 76
all 5754
imp 5755 76
+ 384 99
= 5757 1721
= 199 3178
imp 5759 76
all 5760
imp 5761 76
+ 3183 114
= 17 5763
imp 5764 76
all 5765
imp 5766 76
imp 5767 76
imp 5762 5768
imp 5769 76
imp 5770 76
imp 3176 5771
imp 5772 76
imp 5773 76
imp 383 5774
imp 5775 76
imp 5776 76
all 5777
imp 5778 76
imp 5779 76
all 5780
imp 5781 76
imp 5782 520
imp 5783 76
imp 5784 76
imp 2884 5785
imp 5786 76
imp 5787 76
imp 5758 5788
imp 5789 76
imp 5790 76
all 5791
imp 5792 76
imp 5793 76
all 5794
imp 5795 76
imp 5796 76
all 5797
imp 5798 76
imp 5799 76
all 5800
imp 5801 76
imp 5756 5802
imp 5803 76
imp 5751 5804
imp 5805 76
= 635 545
imp 5807 76
all 5808
imp 5809 76
imp 5810 91
imp 5810 76
imp 5812 552
imp 5813 76
imp 5811 5814
imp 5815 76
imp 5816 76
imp 5806 5817
imp 5818 76
imp 5819 76
all 5820
imp 5821 76
imp 5822 847
imp 5746 5823
imp 5704 5824
all 5825
all 5826
+ 1731 1
= 5828 201
imp 5829 76
all 5830
imp 5831 76
imp 5832 161
= 412 1730
imp 5834 76
all 5835
imp 5836 76
= 1273 1472
= 147 3902
imp 5839 76
all 5840
imp 5841 76
imp 5842 408
all 5843
all 5844
s 2442
* 5846 5
s 5847
= 412 5848
imp 5849 76
all 5850
imp 5851 76
* 1 5848
+ 5853 200
= 17 5854
imp 5855 76
all 5856
imp 5857 76
imp 5858 76
imp 5852 5859
imp 5860 76
imp 5861 76
imp 5845 5862
imp 5863 76
imp 5864 76
imp 383 5865
imp 5866 76
imp 5867 76
all 5868
imp 5869 76
imp 5870 76
all 5871
imp 5872 76
imp 5873 1348
imp 5874 76
imp 5875 76
imp 5838 5876
imp 5877 76
imp 5878 76
all 5879
imp 5880 76
imp 5881 76
all 5882
imp 5883 76
imp 5884 76
all 5885
imp 5886 76
imp 5887 76
all 5888
imp 5889 76
imp 5837 5890
imp 5891 76
imp 5833 5892
imp 5893 76
imp 5894 1382
imp 5895 76
imp 5896 76
all 5897
imp 5898 76
= 3259 201
imp 5900 76
all 5901
imp 5902 76
imp 5903 161
= 412 892
imp 5905 76
all 5906
imp 5907 76
= 1273 637
imp 3304 1348
imp 5910 76
imp 5911 76
imp 5909 5912
imp 5913 76
imp 5914 76
all 5915
imp 5916 76
imp 5917 76
all 5918
imp 5919 76
imp 5920 76
all 5921
imp 5922 76
imp 5923 76
all 5924
imp 5925 76
imp 5908 5926
imp 5927 76
imp 5904 5928
imp 5929 76
imp 5930 1426
imp 5931 76
imp 5932 76
all 5933
imp 5934 76
= 3259 200
imp 5936 76
all 5937
imp 5938 76
imp 5939 161
= 730 892
imp 5941 76
all 5942
imp 5943 76
= 735 637
imp 3304 809
imp 5946 76
imp 5947 76
imp 5945 5948
imp 5949 76
imp 5950 76
all 5951
imp 5952 76
imp 5953 76
all 5954
imp 5955 76
imp 5956 76
all 5957
imp 5958 76
imp 5959 76
all 5960
imp 5961 76
imp 5944 5962
imp 5963 76
imp 5940 5964
imp 5965 76
imp 5966 1241
imp 5967 76
imp 5968 76
all 5969
imp 5970 76
imp 5971 847
imp 5935 5972
imp 5899 5973
all 5974
all 5975
all 5976
mp 1439 1972 1972
spec 1438 449 5978
spec 5977 354 5979
spec 5827 114 5980
spec 5629 17 5981
spec 5430 1 5982
mp 5305 5983 1972
mp 5261 5984 1972
mp 3767 5985 1972
refl 114
law 5987
subst 5186 114 25 5986 5988
subst 5185 25 114 5989 4416
subst 4423 122 200 5184 5990
subst 4239 4240 4236 4421 5991
subst 4238 3644 4236 5992 1972
intro 5993
mp 3768 1972 1972
intro 5995
intro 5996
mp 3770 1972 5997
intro 5998
dne 5999
mp 3768 5994 6000
intro 6001
mp 3767 1972 1972
intro 6003
intro 6004
mp 3770 1972 6005
intro 6006
dne 6007
mp 3767 6002 6008
intro 6009
mp 3771 1972 1972
intro 6011
intro 6012
mp 3773 1972 6013
intro 6014
dne 6015
mp 3771 6010 6016
intro 6017
mp 3691 1972 1972
intro 6019
intro 6020
mp 3773 1972 6021
intro 6022
dne 6023
mp 3691 6018 6024
intro 6025
mp 3774 6026 1972
mp 4237 1972 6027
intro 6028
gen 6029
mp 3776 1972 6030
intro 6031
dne 6032
mp 4235 1972 6033
intro 6034
gen 6035
mp 3779 4233 6036
intro 6037
dne 6038
intro 6039
mp 3011 1972 1972
intro 6041
intro 6042
mp 3013 1972 6043
intro 6044
dne 6045
mp 3011 6040 6046
intro 6047
mp 3010 1972 1972
intro 6049
intro 6050
mp 3013 1972 6051
intro 6052
dne 6053
mp 3010 6048 6054
intro 6055
mp 3014 1972 1972
intro 6057
intro 6058
mp 3016 1972 6059
intro 6060
dne 6061
mp 3014 6056 6062
intro 6063
mp 2935 1972 1972
intro 6065
intro 6066
mp 3016 1972 6067
intro 6068
dne 6069
mp 2935 6064 6070
intro 6071
mp 3017 6072 1972
mp 3645 1972 6073
intro 6074
gen 6075
mp 3019 1972 6076
intro 6077
dne 6078
mp 3643 1972 6079
intro 6080
gen 6081
mp 3022 3641 6082
intro 6083
dne 6084
intro 6085
mp 2279 1972 1972
intro 6087
intro 6088
mp 2281 1972 6089
intro 6090
dne 6091
mp 2279 6086 6092
intro 6093
mp 2278 1972 1972
intro 6095
intro 6096
mp 2281 1972 6097
intro 6098
dne 6099
mp 2278 6094 6100
intro 6101
mp 2282 1972 1972
intro 6103
intro 6104
mp 2284 1972 6105
intro 6106
dne 6107
mp 2282 6102 6108
intro 6109
mp 2156 1972 1972
intro 6111
intro 6112
mp 2284 1972 6113
intro 6114
dne 6115
mp 2156 6110 6116
intro 6117
mp 2285 6118 1972
mp 2820 1972 6119
intro 6120
gen 6121
mp 2287 1972 6122
intro 6123
dne 6124
mp 2818 1972 6125
intro 6126
gen 6127
mp 2290 2817 6128
intro 6129
dne 6130
intro 6131
intro 6132
intro 6133
gen 6134
gen 6135
gen 6136
intro 6137
gen 6138
mp 1696 2036 6139
gen 6140
intro 6141
intro 6142
intro 1972
mp 1440 6143 6144
intro 6145
* 1456 5
s 6147
= 199 6148
imp 6149 76
all 6150
imp 6151 76
* 1 6148
+ 6153 114
= 17 6154
imp 6155 76
all 6156
imp 6157 76
imp 6158 76
imp 6152 6159
imp 6160 76
= 7 478
imp 6162 76
all 6163
imp 6164 76
= 3554 114
imp 6166 76
all 6167
imp 6168 76
imp 6169 161
= 115 368
imp 6171 76
all 6172
imp 6173 76
= 367 413
imp 3598 523
imp 6176 76
imp 6177 76
imp 6175 6178
imp 6179 76
imp 6180 76
all 6181
imp 6182 76
imp 6183 76
all 6184
imp 6185 76
imp 6186 76
all 6187
imp 6188 76
imp 6189 76
all 6190
imp 6191 76
imp 6174 6192
imp 6193 76
imp 6170 6194
imp 6195 76
imp 6196 1142
imp 6197 76
imp 6198 76
all 6199
imp 6200 76
imp 6201 581
imp 6202 76
imp 6203 76
imp 296 6204
imp 6205 76
imp 6206 76
all 6207
imp 6208 76
imp 6209 76
all 6210
imp 6211 76
imp 6165 6212
all 6213
imp 6214 76
imp 6161 6215
imp 6216 76
imp 6217 76
imp 332 6218
imp 6219 76
imp 6220 76
all 6221
imp 6222 76
imp 6223 76
all 6224
imp 6225 76
= 2163 486
imp 6227 76
all 6228
imp 6229 76
imp 6230 161
+ 486 1
= 6232 366
imp 6233 76
all 6234
imp 6235 76
+ 354 99
= 6237 449
= 147 413
imp 6239 76
all 6240
imp 6241 76
imp 6242 408
all 6243
all 6244
= 412 3865
imp 6246 76
all 6247
imp 6248 76
+ 3870 200
= 17 6250
imp 6251 76
all 6252
imp 6253 76
imp 6254 76
imp 6249 6255
imp 6256 76
imp 6257 76
imp 6245 6258
imp 6259 76
imp 6260 76
imp 383 6261
imp 6262 76
imp 6263 76
all 6264
imp 6265 76
imp 6266 76
all 6267
imp 6268 76
imp 3657 76
imp 743 6270
imp 6271 76
imp 6272 76
imp 383 6273
imp 6274 76
imp 6275 76
all 6276
imp 6277 76
imp 6278 76
all 6279
imp 6280 76
imp 6281 520
imp 6282 76
imp 6283 76
imp 6269 6284
imp 6285 76
imp 6286 76
imp 6238 6287
imp 6288 76
imp 6289 76
all 6290
imp 6291 76
imp 6292 76
all 6293
imp 6294 76
imp 6295 76
all 6296
imp 6297 76
imp 6298 76
all 6299
imp 6300 76
imp 6236 6301
imp 6302 76
imp 6231 6303
imp 6304 76
= 486 545
imp 6306 76
all 6307
imp 6308 76
imp 6309 91
imp 6309 76
imp 6311 552
imp 6312 76
imp 6310 6313
imp 6314 76
imp 6315 76
imp 6305 6316
imp 6317 76
imp 6318 76
all 6319
imp 6320 76
= 99 8
imp 6322 76
imp 6321 6323
imp 6324 76
imp 6325 76
imp 6226 6326
imp 6327 76
imp 6328 76
all 6329
imp 6330 76
imp 6331 76
all 6332
imp 6333 76
* 880 5
s 6335
= 199 6336
imp 6337 76
all 6338
imp 6339 76
* 1 6336
+ 6341 114
= 17 6342
imp 6343 76
all 6344
imp 6345 76
imp 6346 76
imp 6340 6347
imp 6348 76
= 7 354
imp 6350 76
all 6351
imp 6352 76
imp 3108 1142
imp 6354 76
imp 6355 76
all 6356
imp 6357 76
imp 6358 581
imp 6359 76
imp 6360 76
imp 296 6361
imp 6362 76
imp 6363 76
all 6364
imp 6365 76
imp 6366 76
all 6367
imp 6368 76
imp 6353 6369
all 6370
imp 6371 76
imp 6349 6372
imp 6373 76
imp 6374 76
imp 332 6375
imp 6376 76
imp 6377 76
all 6378
imp 6379 76
imp 6380 76
all 6381
imp 6382 76
= 881 366
imp 6384 76
all 6385
imp 6386 76
imp 6387 161
+ 366 1
= 6389 478
imp 6390 76
all 6391
imp 6392 76
+ 449 99
= 6394 623
imp 3878 76
imp 6245 6396
imp 6397 76
imp 6398 76
imp 383 6399
imp 6400 76
imp 6401 76
all 6402
imp 6403 76
imp 6404 76
all 6405
imp 6406 76
imp 6407 520
imp 6408 76
imp 6409 76
imp 927 6410
imp 6411 76
imp 6412 76
imp 6395 6413
imp 6414 76
imp 6415 76
all 6416
imp 6417 76
imp 6418 76
all 6419
imp 6420 76
imp 6421 76
all 6422
imp 6423 76
imp 6424 76
all 6425
imp 6426 76
imp 6393 6427
imp 6428 76
imp 6388 6429
imp 6430 76
= 366 545
imp 6432 76
all 6433
imp 6434 76
imp 6435 91
imp 6435 76
imp 6437 552
imp 6438 76
imp 6436 6439
imp 6440 76
imp 6441 76
imp 6431 6442
imp 6443 76
imp 6444 76
all 6445
imp 6446 76
imp 6447 2280
imp 6448 76
imp 6449 76
imp 6383 6450
imp 6451 76
imp 6452 76
all 6453
imp 6454 76
imp 6455 76
all 6456
imp 6457 76
* 487 99
s 6459
= 147 6460
imp 6461 76
all 6462
imp 6463 76
* 1 6460
+ 6465 17
= 114 6466
imp 6467 76
all 6468
imp 6469 76
imp 6470 76
imp 6464 6471
imp 6472 76
* 1262 99
s 6474
= 564 6475
imp 6476 76
all 6477
imp 6478 76
* 1 6475
+ 6480 18
= 114 6481
imp 6482 76
all 6483
imp 6484 76
imp 6485 76
imp 6479 6486
imp 6487 76
imp 6488 76
imp 6447 6489
imp 6490 76
imp 6491 76
imp 6473 6492
imp 6493 76
imp 6494 76
all 6495
imp 6496 76
imp 6497 76
all 6498
= 199 198
imp 6500 76
all 6501
imp 6502 76
spec 1192 99 1972
spec 79 221 1972
mp 6503 6504 6505
= 199 1001
imp 6507 76
all 6508
imp 6509 76
+ 1006 114
= 17 6511
imp 6512 76
all 6513
imp 6514 76
imp 6515 76
imp 6510 6516
imp 6517 76
= 7 449
imp 6519 76
all 6520
imp 6521 76
imp 3224 1142
imp 6523 76
imp 6524 76
all 6525
imp 6526 76
imp 6527 581
imp 6528 76
imp 6529 76
imp 296 6530
imp 6531 76
imp 6532 76
all 6533
imp 6534 76
imp 6535 76
all 6536
imp 6537 76
imp 6522 6538
all 6539
imp 6540 76
imp 6518 6541
imp 6542 76
imp 6543 76
imp 332 6544
imp 6545 76
imp 6546 76
all 6547
imp 6548 76
imp 6549 76
all 6550
imp 6551 76
= 356 478
imp 6553 76
all 6554
imp 6555 76
imp 6556 161
= 4255 354
imp 6558 76
all 6559
imp 6560 76
+ 623 99
= 6562 368
= 199 902
imp 6564 76
all 6565
imp 6566 76
+ 907 114
= 17 6568
imp 6569 76
all 6570
imp 6571 76
imp 6572 76
imp 6567 6573
imp 6574 76
imp 6575 76
imp 899 6576
imp 6577 76
imp 6578 76
imp 383 6579
imp 6580 76
imp 6581 76
all 6582
imp 6583 76
imp 6584 76
all 6585
imp 6586 76
imp 6587 520
imp 6588 76
imp 6589 76
imp 441 6590
imp 6591 76
imp 6592 76
imp 6563 6593
imp 6594 76
imp 6595 76
all 6596
imp 6597 76
imp 6598 76
all 6599
imp 6600 76
imp 6601 76
all 6602
imp 6603 76
imp 6604 76
all 6605
imp 6606 76
imp 6561 6607
imp 6608 76
imp 6557 6609
imp 6610 76
= 478 545
imp 6612 76
all 6613
imp 6614 76
imp 6615 91
imp 6615 76
imp 6617 552
imp 6618 76
imp 6616 6619
imp 6620 76
imp 6621 76
imp 6611 6622
imp 6623 76
imp 6624 76
all 6625
imp 6626 76
imp 6627 3012
imp 6628 76
imp 6629 76
imp 6552 6630
imp 6631 76
imp 6632 76
all 6633
imp 6634 76
imp 6635 76
all 6636
imp 6637 76
= 7 623
imp 6639 76
all 6640
imp 6641 76
imp 6642 3807
all 6643
imp 6644 76
imp 465 6645
imp 6646 76
imp 6647 76
imp 332 6648
imp 6649 76
imp 6650 76
all 6651
imp 6652 76
imp 6653 76
all 6654
imp 6655 76
= 1822 354
imp 6657 76
all 6658
imp 6659 76
imp 6660 161
+ 354 1
= 6662 449
imp 6663 76
all 6664
imp 6665 76
+ 368 99
= 6667 772
= 199 416
imp 6669 76
all 6670
imp 6671 76
+ 421 114
= 17 6673
imp 6674 76
all 6675
imp 6676 76
imp 6677 76
imp 6672 6678
imp 6679 76
imp 6680 76
imp 411 6681
imp 6682 76
imp 6683 76
imp 383 6684
imp 6685 76
imp 6686 76
all 6687
imp 6688 76
imp 6689 76
all 6690
imp 6691 76
imp 6692 520
imp 6693 76
imp 6694 76
imp 1866 6695
imp 6696 76
imp 6697 76
imp 6668 6698
imp 6699 76
imp 6700 76
all 6701
imp 6702 76
imp 6703 76
all 6704
imp 6705 76
imp 6706 76
all 6707
imp 6708 76
imp 6709 76
all 6710
imp 6711 76
imp 6666 6712
imp 6713 76
imp 6661 6714
imp 6715 76
= 354 545
imp 6717 76
all 6718
imp 6719 76
imp 6720 91
imp 6720 76
imp 6722 552
imp 6723 76
imp 6721 6724
imp 6725 76
imp 6726 76
imp 6716 6727
imp 6728 76
imp 6729 76
all 6730
imp 6731 76
imp 6732 3769
imp 6733 76
imp 6734 76
imp 6656 6735
imp 6736 76
imp 6737 76
all 6738
imp 6739 76
imp 6740 76
all 6741
imp 6742 76
imp 1014 6541
imp 6744 76
imp 6745 76
imp 332 6746
imp 6747 76
imp 6748 76
all 6749
imp 6750 76
imp 6751 76
all 6752
imp 6753 76
= 200 25
imp 6755 76
imp 6627 6756
imp 6757 76
imp 6758 76
imp 6754 6759
imp 6760 76
imp 6761 76
all 6762
imp 6763 76
spec 6741 5 1972
spec 6762 1 1972
= 200 325
imp 6767 76
all 6768
imp 6769 76
imp 6770 76
imp 323 6771
imp 6772 76
= 333 6148
imp 6774 76
all 6775
imp 6776 76
+ 6153 99
= 200 6778
imp 6779 76
all 6780
imp 6781 76
imp 6782 76
imp 6777 6783
imp 6784 76
= 478 289
imp 6786 76
all 6787
imp 6788 76
imp 6789 76
imp 287 6790
imp 6791 76
= 478 573
imp 6793 76
all 6794
imp 6795 76
imp 6796 76
imp 571 6797
imp 6798 76
imp 6799 76
imp 6201 6800
imp 6801 76
imp 6802 76
imp 6792 6803
imp 6804 76
imp 6805 76
all 6806
imp 6807 76
imp 6808 76
all 6809
imp 6810 76
imp 6165 6811
all 6812
imp 6813 76
imp 6785 6814
imp 6815 76
imp 6816 76
imp 6773 6817
imp 6818 76
imp 6819 76
all 6820
imp 6821 76
spec 6381 99 1972
* 316 99
s 6824
= 317 6825
imp 6826 76
all 6827
imp 6828 76
* 1 6825
+ 6830 0
= 114 6831
imp 6832 76
all 6833
imp 6834 76
imp 6835 76
imp 6829 6836
imp 6837 76
* 221 486
s 6839
= 147 6840
imp 6841 76
all 6842
imp 6843 76
* 1 6840
+ 6845 17
= 366 6846
imp 6847 76
all 6848
imp 6849 76
imp 6850 76
imp 6844 6851
imp 6852 76
* 565 486
s 6854
= 564 6855
imp 6856 76
all 6857
imp 6858 76
* 1 6855
+ 6860 18
= 366 6861
imp 6862 76
all 6863
imp 6864 76
imp 6865 76
imp 6859 6866
imp 6867 76
imp 6868 76
imp 1210 6869
imp 6870 76
imp 6871 76
imp 6853 6872
imp 6873 76
imp 6874 76
all 6875
imp 6876 76
imp 6877 76
all 6878
imp 6879 76
imp 622 6880
all 6881
imp 6882 76
imp 6473 6883
imp 6884 76
imp 6885 76
imp 6838 6886
imp 6887 76
spec 6820 17 1972
mp 6838 1972 1972
mp 6473 1972 1972
= 7 880
imp 6892 76
all 6893
imp 6894 76
* 221 366
s 6896
= 147 6897
imp 6898 76
all 6899
imp 6900 76
* 1 6897
+ 6902 17
= 478 6903
imp 6904 76
all 6905
imp 6906 76
imp 6907 76
imp 6901 6908
imp 6909 76
* 565 366
s 6911
= 564 6912
imp 6913 76
all 6914
imp 6915 76
* 1 6912
+ 6917 18
= 478 6918
imp 6919 76
all 6920
imp 6921 76
imp 6922 76
imp 6916 6923
imp 6924 76
imp 6925 76
imp 6201 6926
imp 6927 76
imp 6928 76
imp 6910 6929
imp 6930 76
imp 6931 76
all 6932
imp 6933 76
imp 6934 76
all 6935
imp 6936 76
imp 6895 6937
spec 6938 1 1972
= 6389 1456
imp 6940 76
all 6941
imp 6942 76
= 4255 5
imp 6944 76
all 6945
imp 6946 76
imp 6947 182
imp 482 6948
= 333 17
imp 6950 76
all 6951
imp 6952 76
= 333 5
imp 6954 76
all 6955
imp 6956 76
imp 95 6957
imp 6953 6958
all 6959
spec 112 163 1972
spec 6960 486 6961
spec 6949 487 6962
mp 622 6963 1972
spec 89 486 1972
mp 6943 6964 6965
mp 1460 6939 6966
intro 6967
gen 6968
mp 6882 6891 6969
intro 6970
mp 6885 6890 6971
intro 6972
mp 6888 6889 6973
intro 6974
mp 6822 6823 6975
intro 6976
mp 6383 1972 6977
mp 6447 1972 1972
= 412 6475
imp 6980 76
all 6981
imp 6982 76
+ 6480 200
= 114 6984
imp 6985 76
all 6986
imp 6987 76
imp 6988 76
imp 6983 6989
imp 6990 76
* 1618 114
s 6992
= 724 6993
imp 6994 76
all 6995
imp 6996 76
* 1 6993
+ 6998 486
= 200 6999
imp 7000 76
all 7001
imp 7002 76
imp 7003 76
imp 6997 7004
imp 7005 76
= 7 6993
imp 7007 76
all 7008
imp 7009 76
+ 6998 5
= 200 7011
imp 7012 76
all 7013
imp 7014 76
imp 7015 76
imp 7010 7016
imp 7017 76
imp 7018 5293
imp 7006 7019
* 2037 200
s 7021
= 147 7022
imp 7023 76
all 7024
imp 7025 76
* 1 7022
+ 7027 17
= 486 7028
imp 7029 76
all 7030
imp 7031 76
imp 7032 76
imp 7026 7033
imp 7034 76
= 7 7022
imp 7036 76
all 7037
imp 7038 76
+ 7027 5
= 486 7040
imp 7041 76
all 7042
imp 7043 76
imp 7044 76
imp 7039 7045
imp 7046 76
imp 7047 91
imp 7035 7048
all 7049
= 7 6840
imp 7051 76
all 7052
imp 7053 76
+ 6845 5
= 366 7055
imp 7056 76
all 7057
imp 7058 76
imp 7059 76
imp 7054 7060
imp 7061 76
imp 7062 91
imp 6853 7063
all 7064
all 7065
= 478 301
imp 7067 76
all 7068
imp 7069 76
imp 7070 76
imp 300 7071
imp 7072 76
imp 7073 91
imp 6792 7074
all 7075
all 7076
all 7077
spec 314 99 1972
spec 7078 17 7079
spec 7066 201 7080
spec 7050 114 7081
spec 7020 8 7082
mp 6991 7083 1972
mp 6488 7084 1972
mp 2279 6979 7085
intro 7086
mp 6449 6978 7087
intro 7088
mp 6452 6766 7089
intro 7090
mp 6764 6765 7091
intro 7092
intro 7093
mp 6488 1972 1972
intro 7095
intro 7096
mp 6490 1972 7097
intro 7098
dne 7099
mp 6488 7094 7100
intro 7101
intro 6979
intro 7103
mp 6490 1972 7104
intro 7105
dne 7106
mp 6447 7102 7107
intro 7108
mp 6491 1972 1972
intro 7110
intro 7111
mp 6493 1972 7112
intro 7113
dne 7114
mp 6491 7109 7115
intro 7116
intro 6891
intro 7118
mp 6493 1972 7119
intro 7120
dne 7121
mp 6473 7117 7122
intro 7123
mp 6494 7124 1972
mp 6743 1972 7125
intro 7126
gen 7127
mp 6496 1972 7128
intro 7129
dne 7130
mp 6638 1972 7131
intro 7132
gen 7133
mp 6499 6506 7134
intro 7135
dne 7136
intro 7137
mp 1193 1972 1972
intro 7139
intro 7140
mp 1195 1972 7141
intro 7142
dne 7143
mp 1193 7138 7144
intro 7145
mp 349 1972 1972
intro 7147
intro 7148
mp 1195 1972 7149
intro 7150
dne 7151
mp 349 7146 7152
intro 7153
mp 1196 1972 1972
intro 7155
intro 7156
mp 1198 1972 7157
intro 7158
dne 7159
mp 1196 7154 7160
intro 7161
mp 332 1972 1972
intro 7163
intro 7164
mp 1198 1972 7165
intro 7166
dne 7167
mp 332 7162 7168
intro 7169
mp 1199 7170 1972
mp 6458 1972 7171
intro 7172
gen 7173
mp 1201 1972 7174
intro 7175
dne 7176
mp 6334 1972 7177
intro 7178
gen 7179
mp 1204 1972 7180
intro 7181
dne 7182
intro 7183
gen 7184
gen 7185
gen 7186
mp 1261 6146 7187
intro 7188
* 316 17
s 7190
= 199 7191
imp 7192 76
all 7193
imp 7194 76
* 1 7191
+ 7196 114
= 99 7197
imp 7198 76
all 7199
imp 7200 76
imp 7201 76
imp 7195 7202
imp 7203 76
= 7 7191
imp 7205 76
all 7206
imp 7207 76
+ 7196 5
= 99 7209
imp 7210 76
all 7211
imp 7212 76
imp 7213 76
imp 7208 7214
imp 7215 76
imp 7216 1375
imp 7204 7217
= 147 6825
imp 7219 76
all 7220
imp 7221 76
+ 6830 17
= 114 7223
imp 7224 76
all 7225
imp 7226 76
imp 7227 76
imp 7222 7228
imp 7229 76
= 7 6825
imp 7231 76
all 7232
imp 7233 76
+ 6830 5
= 114 7235
imp 7236 76
all 7237
imp 7238 76
imp 7239 76
imp 7234 7240
imp 7241 76
imp 7242 91
imp 7230 7243
all 7244
= 486 289
imp 7246 76
all 7247
imp 7248 76
imp 7249 76
imp 287 7250
imp 7251 76
= 486 301
imp 7253 76
all 7254
imp 7255 76
imp 7256 76
imp 300 7257
imp 7258 76
imp 7259 91
imp 7252 7260
all 7261
all 7262
all 7263
spec 314 5 1972
spec 7264 1 7265
spec 312 0 7266
spec 7245 17 7267
spec 7218 0 7268
mp 875 7269 1972
mp 332 7270 1972
intro 7271
mp 1160 1972 1972
intro 7273
intro 7274
mp 1162 1972 7275
intro 7276
dne 7277
mp 1160 7272 7278
intro 7279
mp 875 1972 1972
intro 7281
intro 7282
mp 1162 1972 7283
intro 7284
dne 7285
mp 875 7280 7286
intro 7287
mp 1163 1972 1972
intro 7289
intro 7290
mp 1165 1972 7291
intro 7292
dne 7293
mp 1163 7288 7294
intro 7295
mp 1165 1972 7165
intro 7297
dne 7298
mp 332 7296 7299
intro 7300
mp 1166 7301 1972
mp 1421 1972 7302
intro 7303
gen 7304
mp 1168 1972 7305
intro 7306
dne 7307
mp 552 1972 7308
intro 7309
gen 7310
mp 1171 1972 7311
intro 7312
dne 7313
intro 7314
gen 7315
gen 7316
mp 1175 7189 7317
intro 7318
imp 879 1903
all 7320
imp 7321 76
imp 1045 7322
imp 7323 76
imp 7324 76
imp 332 7325
imp 7326 76
imp 7327 76
all 7328
imp 7329 76
imp 7330 76
all 7331
imp 7332 76
= 412 0
imp 7334 76
all 7335
imp 7336 76
imp 7337 161
= 2 200
imp 7339 76
all 7340
imp 7341 76
= 991 478
= 412 781
imp 7344 76
all 7345
imp 7346 76
+ 786 200
= 17 7348
imp 7349 76
all 7350
imp 7351 76
imp 7352 76
imp 7347 7353
imp 7354 76
imp 7355 76
imp 779 7356
imp 7357 76
imp 7358 76
imp 383 7359
imp 7360 76
imp 7361 76
all 7362
imp 7363 76
imp 7364 76
all 7365
imp 7366 76
imp 7367 1060
imp 7368 76
imp 7369 76
imp 7343 7370
imp 7371 76
imp 7372 76
all 7373
imp 7374 76
imp 7375 76
all 7376
imp 7377 76
imp 7378 76
all 7379
imp 7380 76
imp 7381 76
all 7382
imp 7383 76
imp 7342 7384
imp 7385 76
imp 7338 7386
imp 7387 76
imp 7388 1092
imp 7389 76
imp 7390 76
all 7391
imp 7392 76
imp 7393 848
imp 7394 76
imp 7395 76
imp 7333 7396
imp 7397 76
imp 7398 76
all 7399
imp 7400 76
imp 7401 76
all 7402
imp 1119 592
all 7404
imp 7405 76
imp 1115 7406
imp 7407 76
imp 7408 76
imp 332 7409
imp 7410 76
imp 7411 76
all 7412
imp 7413 76
imp 7414 76
all 7415
imp 7416 76
imp 879 709
all 7418
imp 7419 76
imp 1045 7420
imp 7421 76
imp 7422 76
imp 332 7423
imp 7424 76
imp 7425 76
all 7426
imp 7427 76
imp 7428 76
all 7429
imp 7430 76
= 724 0
imp 7432 76
all 7433
imp 7434 76
imp 7435 161
= 2 486
imp 7437 76
all 7438
imp 7439 76
= 991 354
imp 771 1060
imp 7442 76
imp 7443 76
imp 7441 7444
imp 7445 76
imp 7446 76
all 7447
imp 7448 76
imp 7449 76
all 7450
imp 7451 76
imp 7452 76
all 7453
imp 7454 76
imp 7455 76
all 7456
imp 7457 76
imp 7440 7458
imp 7459 76
imp 7436 7460
imp 7461 76
imp 7462 1092
imp 7463 76
imp 7464 76
all 7465
imp 7466 76
imp 7467 848
imp 7468 76
imp 7469 76
imp 7431 7470
imp 7471 76
imp 7472 76
all 7473
imp 7474 76
imp 7475 76
all 7476
imp 7477 76
imp 7417 7478
imp 353 1903
all 7480
imp 7481 76
imp 349 7482
imp 7483 76
imp 7484 76
imp 332 7485
imp 7486 76
imp 7487 76
all 7488
imp 7489 76
imp 7490 76
all 7491
imp 7492 76
imp 6196 557
imp 7494 76
imp 7495 76
all 7496
imp 7497 76
imp 7498 581
imp 7499 76
imp 7500 76
imp 296 7501
imp 7502 76
imp 7503 76
all 7504
imp 7505 76
imp 7506 76
all 7507
imp 7508 76
imp 622 7509
all 7510
imp 7511 76
imp 618 7512
imp 7513 76
imp 7514 76
imp 332 7515
imp 7516 76
imp 7517 76
all 7518
imp 7519 76
imp 7520 76
all 7521
imp 7522 76
= 2163 200
imp 7524 76
all 7525
imp 7526 76
imp 7527 161
= 730 366
imp 7529 76
all 7530
imp 7531 76
= 735 449
imp 6269 809
imp 7534 76
imp 7535 76
imp 7533 7536
imp 7537 76
imp 7538 76
all 7539
imp 7540 76
imp 7541 76
all 7542
imp 7543 76
imp 7544 76
all 7545
imp 7546 76
imp 7547 76
all 7548
imp 7549 76
imp 7532 7550
imp 7551 76
imp 7528 7552
imp 7553 76
imp 7554 841
imp 7555 76
imp 7556 76
all 7557
imp 7558 76
imp 7559 848
imp 7560 76
imp 7561 76
imp 7523 7562
imp 7563 76
imp 7564 76
all 7565
imp 7566 76
imp 7567 76
all 7568
imp 7569 76
imp 7493 7570
all 7571
spec 862 5 1972
spec 7572 0 7573
spec 7479 1 7574
mp 1133 7575 1972
= 13 0
imp 875 7420
imp 7578 76
imp 7579 76
imp 332 7580
imp 7581 76
imp 7582 76
all 7583
imp 7584 76
imp 7585 76
all 7586
imp 7587 76
imp 7588 161
spec 980 99 1972
spec 7589 5 7590
mp 7333 7591 1972
subst 1956 5 0 7592 1977
= 2 0
imp 7467 161
spec 1099 99 1972
spec 7595 1 7596
mp 7393 7597 1972
subst 1980 1 0 7598 2000
subst 7594 0 1 7599 2005
subst 7577 0 5 7593 7600
subst 1375 8 0 7601 1972
intro 7602
mp 847 1972 1972
intro 7604
intro 7605
mp 7394 1972 7606
intro 7607
dne 7608
mp 847 7603 7609
intro 7610
mp 7393 1972 1972
intro 7612
intro 7613
mp 7394 1972 7614
intro 7615
dne 7616
mp 7393 7611 7617
intro 7618
mp 7395 1972 1972
intro 7620
intro 7621
mp 7397 1972 7622
intro 7623
dne 7624
mp 7395 7619 7625
intro 7626
mp 7333 1972 1972
intro 7628
intro 7629
mp 7397 1972 7630
intro 7631
dne 7632
mp 7333 7627 7633
intro 7634
mp 7398 7635 1972
mp 1421 1972 7636
intro 7637
gen 7638
mp 7400 1972 7639
intro 7640
dne 7641
mp 552 1972 7642
intro 7643
gen 7644
mp 7403 7576 7645
intro 7646
dne 7647
intro 7648
gen 7649
gen 7650
mp 1136 7319 7651
intro 7652
= 0 2002
spec 1083 0 1972
mp 7654 7655 2008
intro 7656
mp 1085 1972 7657
intro 7658
mp 1088 1972 1972
intro 7660
intro 7661
mp 1090 1972 7662
intro 7663
dne 7664
mp 1088 7659 7665
intro 7666
mp 1087 1972 1972
intro 7668
intro 7669
mp 1090 1972 7670
intro 7671
dne 7672
mp 1087 7667 7673
intro 7674
mp 1091 1972 1972
intro 7676
intro 7677
mp 1093 1972 7678
intro 7679
dne 7680
mp 1091 7675 7681
intro 7682
mp 1081 1972 1972
intro 7684
intro 7685
mp 1093 1972 7686
intro 7687
dne 7688
mp 1081 7683 7689
intro 7690
mp 1094 7691 1972
mp 552 1972 7692
intro 7693
gen 7694
mp 1096 1972 7695
intro 7696
dne 7697
intro 7698
gen 7699
gen 7700
mp 1100 7653 7701
intro 7702
mp 966 1972 1972
intro 7704
intro 7705
mp 968 1972 7706
intro 7707
dne 7708
mp 966 7272 7709
intro 7710
mp 968 1972 7283
intro 7712
dne 7713
mp 875 7711 7714
intro 7715
mp 969 1972 1972
intro 7717
intro 7718
mp 971 1972 7719
intro 7720
dne 7721
mp 969 7716 7722
intro 7723
mp 971 1972 7165
intro 7725
dne 7726
mp 332 7724 7727
intro 7728
mp 972 7729 1972
mp 1421 1972 7730
intro 7731
gen 7732
mp 974 1972 7733
intro 7734
dne 7735
mp 552 1972 7736
intro 7737
gen 7738
mp 977 1972 7739
intro 7740
dne 7741
intro 7742
gen 7743
gen 7744
mp 981 7703 7745
intro 7746
imp 6165 7509
all 7748
imp 7749 76
imp 6161 7750
imp 7751 76
imp 7752 76
imp 332 7753
imp 7754 76
imp 7755 76
all 7756
imp 7757 76
imp 7758 76
all 7759
imp 7760 76
imp 6311 91
imp 6309 552
imp 7763 76
imp 7762 7764
imp 7765 76
imp 7766 76
imp 6305 7767
imp 7768 76
imp 7769 76
all 7770
imp 7771 76
imp 7772 6323
imp 7773 76
imp 7774 76
imp 7761 7775
imp 7776 76
imp 7777 76
all 7778
imp 7779 76
imp 7780 76
all 7781
imp 7782 76
imp 6353 3124
all 7784
imp 7785 76
imp 6349 7786
imp 7787 76
imp 7788 76
imp 332 7789
imp 7790 76
imp 7791 76
all 7792
imp 7793 76
imp 7794 76
all 7795
imp 7796 76
imp 6437 91
imp 6435 552
imp 7799 76
imp 7798 7800
imp 7801 76
imp 7802 76
imp 6431 7803
imp 7804 76
imp 7805 76
all 7806
imp 7807 76
imp 7808 2280
imp 7809 76
imp 7810 76
imp 7797 7811
imp 7812 76
imp 7813 76
all 7814
imp 7815 76
imp 7816 76
all 7817
imp 7818 76
imp 7808 6489
imp 7820 76
imp 7821 76
imp 6473 7822
imp 7823 76
imp 7824 76
all 7825
imp 7826 76
imp 7827 76
all 7828
spec 593 99 1972
mp 6503 7830 6505
imp 6522 3240
all 7832
imp 7833 76
imp 6518 7834
imp 7835 76
imp 7836 76
imp 332 7837
imp 7838 76
imp 7839 76
all 7840
imp 7841 76
imp 7842 76
all 7843
imp 7844 76
imp 6617 91
imp 6615 552
imp 7847 76
imp 7846 7848
imp 7849 76
imp 7850 76
imp 6611 7851
imp 7852 76
imp 7853 76
all 7854
imp 7855 76
imp 7856 3012
imp 7857 76
imp 7858 76
imp 7845 7859
imp 7860 76
imp 7861 76
all 7862
imp 7863 76
imp 7864 76
all 7865
imp 7866 76
imp 6642 2921
all 7868
imp 7869 76
imp 465 7870
imp 7871 76
imp 7872 76
imp 332 7873
imp 7874 76
imp 7875 76
all 7876
imp 7877 76
imp 7878 76
all 7879
imp 7880 76
imp 6722 91
imp 6720 552
imp 7883 76
imp 7882 7884
imp 7885 76
imp 7886 76
imp 6716 7887
imp 7888 76
imp 7889 76
all 7890
imp 7891 76
imp 7892 3769
imp 7893 76
imp 7894 76
imp 7881 7895
imp 7896 76
imp 7897 76
all 7898
imp 7899 76
imp 7900 76
all 7901
imp 7902 76
imp 1014 7834
imp 7904 76
imp 7905 76
imp 332 7906
imp 7907 76
imp 7908 76
all 7909
imp 7910 76
imp 7911 76
all 7912
imp 7913 76
imp 7856 6756
imp 7915 76
imp 7916 76
imp 7914 7917
imp 7918 76
imp 7919 76
all 7920
imp 7921 76
spec 7901 5 1972
spec 7920 1 1972
imp 7498 6800
imp 7925 76
imp 7926 76
imp 6792 7927
imp 7928 76
imp 7929 76
all 7930
imp 7931 76
imp 7932 76
all 7933
imp 7934 76
imp 6165 7935
all 7936
imp 7937 76
imp 6785 7938
imp 7939 76
imp 7940 76
imp 6773 7941
imp 7942 76
imp 7943 76
all 7944
imp 7945 76
spec 7795 99 1972
imp 698 6869
imp 7948 76
imp 7949 76
imp 6853 7950
imp 7951 76
imp 7952 76
all 7953
imp 7954 76
imp 7955 76
all 7956
imp 7957 76
imp 622 7958
all 7959
imp 7960 76
imp 6473 7961
imp 7962 76
imp 7963 76
imp 6838 7964
imp 7965 76
spec 7944 17 1972
imp 7498 6926
imp 7968 76
imp 7969 76
imp 6910 7970
imp 7971 76
imp 7972 76
all 7973
imp 7974 76
imp 7975 76
all 7976
imp 7977 76
imp 6895 7978
spec 7979 1 1972
mp 1460 7980 6966
intro 7981
gen 7982
mp 7960 6891 7983
intro 7984
mp 7963 6890 7985
intro 7986
mp 7966 7967 7987
intro 7988
mp 7946 7947 7989
intro 7990
mp 7797 1972 7991
mp 7808 1972 1972
mp 2279 7993 7085
intro 7994
mp 7810 7992 7995
intro 7996
mp 7813 7924 7997
intro 7998
mp 7922 7923 7999
intro 8000
intro 8001
mp 7820 1972 7097
intro 8003
dne 8004
mp 6488 8002 8005
intro 8006
intro 7993
intro 8008
mp 7820 1972 8009
intro 8010
dne 8011
mp 7808 8007 8012
intro 8013
mp 7821 1972 1972
intro 8015
intro 8016
mp 7823 1972 8017
intro 8018
dne 8019
mp 7821 8014 8020
intro 8021
mp 7823 1972 7119
intro 8023
dne 8024
mp 6473 8022 8025
intro 8026
mp 7824 8027 1972
mp 7903 1972 8028
intro 8029
gen 8030
mp 7826 1972 8031
intro 8032
dne 8033
mp 7867 1972 8034
intro 8035
gen 8036
mp 7829 7831 8037
intro 8038
dne 8039
intro 8040
mp 594 1972 1972
intro 8042
intro 8043
mp 596 1972 8044
intro 8045
dne 8046
mp 594 8041 8047
intro 8048
mp 596 1972 7149
intro 8050
dne 8051
mp 349 8049 8052
intro 8053
mp 597 1972 1972
intro 8055
intro 8056
mp 599 1972 8057
intro 8058
dne 8059
mp 597 8054 8060
intro 8061
mp 599 1972 7165
intro 8063
dne 8064
mp 332 8062 8065
intro 8066
mp 600 8067 1972
mp 7819 1972 8068
intro 8069
gen 8070
mp 602 1972 8071
intro 8072
dne 8073
mp 7783 1972 8074
intro 8075
gen 8076
mp 605 1972 8077
intro 8078
dne 8079
intro 8080
gen 8081
gen 8082
gen 8083
mp 863 7747 8084
intro 8085
* 283 1
+ 8087 5
= 8088 200
imp 8089 76
all 8090
imp 8091 76
imp 8092 76
imp 300 8093
imp 8094 76
+ 8087 17
= 8096 200
imp 8097 76
all 8098
imp 8099 76
imp 8100 76
imp 287 8101
imp 8102 76
* 198 200
s 8104
= 333 8105
imp 8106 76
all 8107
imp 8108 76
* 8105 1
+ 8110 99
= 8111 486
imp 8112 76
all 8113
imp 8114 76
imp 8115 76
imp 8109 8116
imp 8117 76
= 7 8105
imp 8119 76
all 8120
imp 8121 76
+ 8110 5
= 8123 486
imp 8124 76
all 8125
imp 8126 76
imp 8127 76
imp 8122 8128
imp 8129 76
imp 8130 1419
imp 8118 8131
* 201 486
s 8133
= 147 8134
imp 8135 76
all 8136
imp 8137 76
* 8134 1
+ 8139 17
= 8140 366
imp 8141 76
all 8142
imp 8143 76
imp 8144 76
imp 8138 8145
imp 8146 76
= 7 8134
imp 8148 76
all 8149
imp 8150 76
+ 8139 5
= 8152 366
imp 8153 76
all 8154
imp 8155 76
imp 8156 76
imp 8151 8157
imp 8158 76
imp 8159 91
imp 8147 8160
all 8161
= 227 478
imp 8163 76
all 8164
imp 8165 76
imp 8166 76
imp 225 8167
imp 8168 76
= 239 478
imp 8170 76
all 8171
imp 8172 76
imp 8173 76
imp 238 8174
imp 8175 76
imp 8176 91
imp 8169 8177
all 8178
all 8179
spec 251 114 1972
spec 8180 253 8181
spec 8162 5 8182
spec 8132 1 8183
* 1 8105
+ 8185 5
= 486 8186
imp 8187 76
all 8188
imp 8189 76
imp 8190 76
imp 8122 8191
imp 8192 76
imp 8193 8130
* 146 486
s 8195
= 7 8196
imp 8197 76
all 8198
imp 8199 76
* 1 8196
+ 8201 5
= 366 8202
imp 8203 76
all 8204
imp 8205 76
imp 8206 76
imp 8200 8207
imp 8208 76
* 8196 1
+ 8210 5
= 8211 366
imp 8212 76
all 8213
imp 8214 76
imp 8215 76
imp 8200 8216
imp 8217 76
imp 8209 8218
all 8219
= 478 260
imp 8221 76
all 8222
imp 8223 76
imp 8224 76
imp 258 8225
imp 8226 76
= 269 478
imp 8228 76
all 8229
imp 8230 76
imp 8231 76
imp 258 8232
imp 8233 76
imp 8227 8234
all 8235
all 8236
spec 280 114 1972
spec 8237 99 8238
spec 8220 17 8239
spec 8194 5 8240
mp 296 8241 1972
mp 8103 8184 8242
spec 8194 1 8240
mp 308 8244 1972
mp 8095 8243 8245
intro 8246
intro 8247
gen 8248
gen 8249
gen 8250
gen 8251
gen 8252
mp 315 8086 8253
intro 8254
mp 258 1972 1972
intro 8256
intro 8257
mp 266 1972 8258
intro 8259
dne 8260
mp 258 1972 8261
mp 264 1972 1972
intro 8263
intro 8264
mp 266 1972 8265
intro 8266
dne 8267
spec 8098 1 1972
* 283 5
+ 8270 17
= 8271 1
subst 5186 114 260 1972 5988
= 8271 42
= 8087 288
spec 59 254 1972
spec 8275 1 8276
refl 269
law 8278
subst 8274 268 259 8277 8279
subst 8272 260 114 8273 8280
mp 270 8269 8281
intro 8282
mp 8100 1972 8283
intro 8284
gen 8285
mp 263 8268 8286
intro 8287
dne 8288
mp 273 8262 8289
intro 8290
intro 8291
gen 8292
gen 8293
gen 8294
gen 8295
mp 281 8255 8296
intro 8297
imp 211 76
all 8299
= 99 17
+ 206 17
= 207 8302
= 4320 4407
= 114 99
imp 8304 8305
= 4422 13
= 200 5
imp 8307 8308
all 8309
spec 46 99 1972
spec 8310 17 8311
spec 8306 206 8312
* 201 17
+ 8314 114
= 8315 1
* 201 1
+ 8317 99
+ 8314 99
= 8318 8319
= 8 99
imp 8321 76
all 8322
imp 8323 76
imp 8324 1419
imp 108 8325
spec 189 5 1972
spec 8326 1 8327
= 333 201
imp 8329 76
all 8330
imp 8331 76
= 199 487
imp 8333 76
all 8334
imp 8335 76
* 201 5
+ 8337 99
= 8338 486
+ 8317 114
= 8340 486
imp 8341 174
imp 8339 8342
imp 8336 8343
= 412 1456
imp 8345 76
all 8346
imp 8347 76
+ 488 114
= 8349 366
* 487 1
+ 8351 200
= 8352 366
imp 8353 174
imp 8350 8354
imp 8348 8355
all 8356
= 724 880
imp 8358 76
all 8359
imp 8360 76
+ 6147 200
= 8362 478
* 1456 1
+ 8364 17
= 8365 478
imp 8366 174
imp 8363 8367
imp 8361 8368
all 8369
all 8370
= 199 355
imp 8372 76
all 8373
imp 8374 76
+ 6335 99
= 8376 354
* 880 1
+ 8378 17
= 8379 354
imp 8380 174
imp 8377 8381
imp 8375 8382
all 8383
all 8384
all 8385
= 207 449
= 210 449
imp 8388 174
imp 8387 8389
imp 205 8390
all 8391
all 8392
all 8393
all 8394
spec 219 200 1972
spec 8395 114 8396
spec 8386 17 8397
spec 8371 99 8398
spec 8357 1 8399
spec 8344 5 8400
mp 8332 8401 1972
mp 211 8402 1972
mp 208 8403 1972
mp 95 8328 8404
= 8315 486
= 8318 486
imp 8407 8324
imp 8406 8408
imp 1272 8409
= 724 1456
imp 8411 76
all 8412
imp 8413 76
+ 488 200
= 8415 366
+ 8351 114
= 8417 366
imp 8418 174
imp 8416 8419
imp 8414 8420
all 8421
+ 6147 486
= 8423 478
imp 8424 8367
imp 2167 8425
all 8426
all 8427
spec 8386 99 8397
spec 8428 17 8429
spec 8422 5 8430
spec 8410 1 8431
mp 205 8432 1972
mp 208 8433 1972
mp 211 8434 1972
mp 174 8405 8435
subst 1956 5 1 8436 1977
subst 1980 1 5 8437 2000
refl 8302
law 8439
subst 8320 5 1 8438 8440
= 1 8338
refl 210
law 8443
subst 8442 210 200 1972 8444
subst 5370 210 8302 8441 8445
subst 8316 200 8302 8446 1972
mp 8303 8313 8447
mp 8301 1972 8448
intro 8449
gen 8450
mp 8300 1972 8451
intro 8452
dne 8453
mp 37 1972 8454
intro 8455
gen 8456
mp 230 1972 8457
intro 8458
dne 8459
intro 8460
mp 243 1972 1972
intro 8462
intro 8463
mp 245 1972 8464
intro 8465
dne 8466
mp 243 8461 8467
intro 8468
mp 238 1972 1972
intro 8470
intro 8471
mp 245 1972 8472
intro 8473
dne 8474
mp 238 8469 8475
intro 8476
mp 246 8477 1972
intro 8478
mp 231 1972 1972
intro 8480
intro 8481
mp 233 1972 8482
intro 8483
dne 8484
mp 231 8479 8485
intro 8486
mp 225 1972 1972
intro 8488
intro 8489
mp 233 1972 8490
intro 8491
dne 8492
mp 225 8487 8493
intro 8494
mp 234 8495 1972
intro 8496
intro 8497
gen 8498
gen 8499
gen 8500
gen 8501
mp 252 8298 8502
intro 8503
s 8315
+ 8505 1
= 8506 8315
imp 8507 76
all 8508
imp 8509 76
spec 159 207 1972
+ 8338 1
= 8512 8315
imp 8513 76
all 8514
imp 8515 76
= 8506 8338
imp 8517 76
all 8518
imp 8519 76
+ 6459 200
s 8521
+ 8522 1
* 487 17
+ 8524 114
= 8523 8525
imp 8526 76
all 8527
imp 8528 76
+ 8525 1
= 8530 5
imp 8531 76
all 8532
imp 8533 76
= 8523 5
imp 8535 76
all 8536
imp 8537 76
imp 8534 8538
imp 8529 8539
* 1456 114
+ 8541 486
s 8542
+ 8543 1
= 8544 17
imp 8545 76
all 8546
imp 8547 76
= 8544 5
imp 8549 76
all 8550
imp 8551 76
imp 95 8552
imp 8548 8553
all 8554
s 207
spec 112 8556 1972
spec 8555 210 8557
spec 8540 207 8558
+ 8314 201
+ 8560 1
= 8561 8338
imp 8562 76
all 8563
imp 8564 76
= 8506 8560
imp 8566 76
all 8567
imp 8568 76
+ 6459 487
= 8523 8570
imp 8571 76
all 8572
imp 8573 76
+ 8570 1
= 8575 5
imp 8576 76
all 8577
imp 8578 76
imp 8579 8538
imp 8574 8580
+ 206 198
spec 8555 8582 8557
spec 8581 210 8583
+ 8314 198
+ 8585 1
= 8586 8560
imp 8587 76
all 8588
imp 8589 76
= 8506 8585
imp 8591 76
all 8592
imp 8593 76
+ 6459 201
= 8523 8595
imp 8596 76
all 8597
imp 8598 76
+ 8595 1
= 8600 5
imp 8601 76
all 8602
imp 8603 76
imp 8604 8538
imp 8599 8605
+ 206 221
spec 8555 8607 8557
spec 8606 8582 8608
= 8556 8607
= 8505 1
imp 8611 8538
spec 97 8556 1972
spec 8612 8607 8613
= 1 8585
addS 206 99
law 8616
refl 8607
law 8618
subst 8615 8607 8556 8617 8619
mp 8610 8614 8620
mp 8594 8609 8621
+ 8314 1
= 8623 8314
imp 8624 76
all 8625
imp 8626 76
+ 6459 1
= 8628 6459
imp 8629 76
all 8630
imp 8631 76
= 412 5
imp 8633 76
all 8634
imp 8635 76
+ 6459 5
= 8600 8637
imp 8638 76
all 8639
imp 8640 76
imp 8636 8641
imp 8632 8642
+ 8541 1
= 8644 8541
imp 8645 76
all 8646
imp 8647 76
+ 8541 17
+ 8649 1
+ 8541 5
= 8650 8651
imp 8652 76
all 8653
imp 8654 76
imp 95 8655
imp 8648 8656
all 8657
* 880 200
+ 8659 1
= 8660 99
imp 8661 76
all 8662
imp 8663 76
+ 8659 17
+ 8665 1
= 8666 122
imp 8667 76
all 8668
imp 8669 76
imp 95 8670
imp 8664 8671
all 8672
all 8673
spec 131 206 1972
spec 8674 206 8675
spec 8658 221 8676
spec 8643 198 8677
spec 79 206 1972
mp 8627 8678 8679
mp 205 8680 1972
mp 8590 8622 8681
mp 8569 8584 8682
+ 8337 1
= 8684 8338
imp 8685 76
all 8686
imp 8687 76
= 8561 8337
imp 8689 76
all 8690
imp 8691 76
= 8575 8524
imp 8693 76
all 8694
imp 8695 76
+ 8524 1
= 8697 5
imp 8698 76
all 8699
imp 8700 76
imp 8701 8579
imp 8696 8702
+ 8541 1456
+ 8704 1
= 8705 17
imp 8706 76
all 8707
imp 8708 76
= 8705 5
imp 8710 76
all 8711
imp 8712 76
imp 95 8713
imp 8709 8714
all 8715
spec 112 8582 1972
spec 8716 209 8717
spec 8703 210 8718
* 201 146
+ 8720 1
= 8721 8337
imp 8722 76
all 8723
imp 8724 76
= 8561 8720
imp 8726 76
all 8727
imp 8728 76
* 487 221
= 8575 8730
imp 8731 76
all 8732
imp 8733 76
+ 8730 1
= 8735 5
imp 8736 76
all 8737
imp 8738 76
imp 8739 8579
imp 8734 8740
* 198 6
spec 8716 8742 8717
spec 8741 209 8743
= 8582 8742
= 8560 1
imp 8746 8579
spec 97 8582 1972
spec 8747 8742 8748
= 1 8720
mulS 198 5
law 8751
refl 8742
law 8753
subst 8750 8742 8582 8752 8754
mp 8745 8749 8755
mp 8729 8744 8756
= 412 201
imp 8758 76
all 8759
imp 8760 76
= 724 487
imp 8762 76
all 8763
imp 8764 76
= 8735 488
imp 8766 76
all 8767
imp 8768 76
imp 6957 8769
imp 8765 8770
= 2163 1456
imp 8772 76
all 8773
imp 8774 76
* 1456 17
+ 8776 1
= 8777 6147
imp 8778 76
all 8779
imp 8780 76
imp 95 8781
imp 8775 8782
all 8783
= 881 99
imp 8785 76
all 8786
imp 8787 76
* 880 17
+ 8789 1
= 8790 135
imp 8791 76
all 8792
imp 8793 76
imp 95 8794
imp 8788 8795
all 8796
all 8797
spec 144 198 1972
spec 8798 198 8799
spec 8784 6 8800
spec 8771 1 8801
spec 79 198 1972
mp 8761 8802 8803
mp 182 8804 1972
mp 8725 8757 8805
mp 8692 8719 8806
= 210 210
spec 8686 17 1972
mp 8808 8809 8444
intro 8810
mp 8688 8807 8811
mp 8565 8683 8812
mp 8520 8559 8813
= 210 207
= 8338 1
imp 8816 8534
spec 97 210 1972
spec 8817 207 8818
= 1 8315
refl 207
law 8821
subst 8820 207 200 1972 8822
subst 8816 200 207 8823 1972
mp 8815 8819 8824
mp 8516 8814 8825
mp 8510 8511 8826
intro 8827
imp 174 76
spec 196 1 1972
spec 195 5 8830
mp 8829 8831 1972
mp 182 8828 8832
intro 8833
dne 8834
intro 8835
intro 8836
intro 8837
gen 8838
gen 8839
gen 8840
gen 8841
gen 8842
gen 8843
mp 220 8504 8844
intro 8845
imp 1980 76
spec 185 1 1972
spec 184 5 8848
imp 108 76
imp 8850 8324
spec 176 5 1972
spec 8851 1 8852
mp 170 8853 1972
mp 174 8849 8854
imp 1419 108
spec 97 5 1972
spec 8856 1 8857
subst 1980 1 5 1972 2000
mp 91 8858 8859
mp 95 1972 8860
intro 8861
mp 8847 8855 8862
intro 8863
gen 8864
gen 8865
mp 197 8846 8866
intro 8867
= 147 17
imp 8869 76
all 8870
imp 8871 76
spec 159 5 1972
= 199 17
imp 8874 76
all 8875
imp 8876 76
= 199 5
imp 8878 76
all 8879
imp 8880 76
imp 95 8881
imp 8877 8882
all 8883
spec 112 6 1972
spec 8884 1 8885
spec 6959 5 8886
imp 1419 76
imp 8888 6957
imp 108 8889
spec 185 5 1972
spec 8890 1 8891
mp 95 8892 1972
mp 178 8893 1972
mp 182 8887 8894
mp 174 8895 1972
mp 8872 8873 8896
intro 8897
dne 8898
intro 8899
intro 8900
gen 8901
gen 8902
mp 190 8868 8903
intro 8904
spec 168 1 1972
mp 162 8906 1972
= 199 99
imp 8908 76
all 8909
imp 8910 76
spec 8909 1 1972
+ 198 5
= 8913 1
= 1 99
= 1 120
refl 122
law 8917
subst 8916 122 17 1972 8918
refl 17
law 8920
subst 8915 17 122 8919 8921
= 8913 115
subst 1956 5 163 1972 1977
+ 316 4407
+ 99 163
+ 114 6
= 1 8927
= 8927 1
+ 99 317
+ 316 5
+ 114 8931
= 8932 1
+ 316 100
+ 316 4341
= 8935 317
spec 4321 1 4322
refl 8934
law 8938
subst 8936 100 4407 8937 8939
+ 114 317
+ 316 115
= 8941 8942
spec 4330 316 4331
spec 8943 1 8944
subst 8933 8934 8925 8940 8945
= 8927 115
= 6 1
+ 1 316
spec 15 1 1972
spec 14 316 8950
+ 5 316
= 1 8952
= 8952 1
+ 1 0
s 8955
+ 5 0
s 8957
= 8958 163
add0 1
law 8960
refl 8956
law 8962
subst 8959 8955 1 8961 8963
addS 1 0
law 8965
subst 8954 8956 163 8964 8966
refl 8949
law 8968
subst 8953 8949 163 8967 8969
subst 8948 8949 317 8951 8970
refl 8926
law 8972
subst 8947 163 317 8971 8973
subst 8929 8930 8925 8946 8974
subst 8928 8926 8925 8975 8973
+ 316 99
+ 8977 1
+ 316 114
+ 8979 5
= 8980 1
+ 8979 1
= 8982 8942
+ 8931 1
+ 316 8
= 8984 8985
all 8986
spec 23 316 1972
spec 8987 99 8988
spec 8983 1 8989
subst 8981 8934 8925 8940 8990
= 8913 13
= 198 1
+ 99 316
spec 4321 316 4322
+ 114 316
= 1 8996
= 8996 1
+ 99 0
s 8999
+ 114 0
s 9001
= 9002 163
add0 99
law 9004
refl 9000
law 9006
subst 9003 8999 99 9005 9007
addS 99 0
law 9009
subst 8998 9000 221 9008 9010
refl 8994
law 9012
subst 8997 8994 221 9011 9013
subst 8993 8994 8977 8995 9014
refl 333
law 9016
subst 8992 221 8977 9015 9017
subst 8914 8978 8925 8991 9018
subst 8914 8925 8926 8976 9019
subst 8923 163 5 8924 9020
subst 8914 122 17 8922 9021
mp 6950 8912 9022
intro 9023
mp 8911 1972 9024
intro 9025
gen 9026
mp 166 8907 9027
intro 9028
dne 9029
mp 6953 1972 9030
intro 9031
= 99 100
subst 1980 1 0 1972 2000
= 1 8999
+ 17 0
add0 17
law 9037
refl 9036
law 9039
subst 9035 9036 17 9038 9040
subst 9033 0 1 9034 9041
subst 1375 25 5 1972 9042
mp 37 1972 9043
intro 9044
dne 9045
mp 6953 1972 9046
intro 9047
mp 162 9032 9048
intro 9049
dne 9050
mp 6953 1972 9051
intro 9052
gen 9053
mp 94 1972 9054
intro 9055
dne 9056
intro 9057
intro 9058
gen 9059
gen 9060
mp 186 8905 9061
intro 9062
imp 182 76
= 8 146
imp 9065 76
all 9066
imp 9067 76
imp 9064 9068
all 9069
imp 176 9070
all 9071
imp 84 76
= 8 0
imp 9074 76
all 9075
imp 9076 76
imp 9073 9077
all 9078
ind 176
spec 84 1 1972
mp 84 1972 9081
intro 9082
dne 9083
intro 9084
gen 9085
mp 9079 9080 9086
= 25 221
imp 9088 76
all 9089
imp 9090 76
= 8 198
imp 9092 76
all 9093
imp 9094 76
spec 153 1 1972
spec 152 17 9096
= 115 5
imp 9098 76
all 9099
imp 9100 76
imp 9101 76
= 8 114
imp 9103 76
all 9104
imp 9105 76
imp 9102 9106
spec 9107 1 1972
= 199 6
imp 9109 76
all 9110
imp 9111 76
imp 9101 9112
spec 153 17 1972
spec 9113 1 9114
mp 108 9115 1972
subst 8881 163 5 8924 9116
mp 6953 1972 9117
intro 9118
mp 8850 9108 9119
mp 8324 9097 9120
subst 9095 163 5 8924 9121
mp 9091 1972 9122
intro 9123
gen 9124
mp 166 8907 9125
intro 9126
dne 9127
mp 9068 1972 9128
intro 9129
= 8 221
imp 9131 76
all 9132
imp 9133 76
spec 84 6 1972
subst 9134 0 1 9034 9135
mp 9068 1972 9136
intro 9137
mp 162 9130 9138
intro 9139
dne 9140
intro 9141
gen 9142
intro 9143
gen 9144
mp 9072 9087 9145
mp 177 9063 9146
intro 9147
= 163 0
imp 9149 76
= 6 163
imp 9151 76
all 9152
imp 9153 76
imp 9150 9154
imp 168 9155
all 9156
= 0 0
imp 9158 76
= 0 163
imp 9160 76
all 9161
imp 9162 76
imp 9159 9163
ind 168
refl 0
law 9166
mp 9158 1972 9167
intro 9168
dne 9169
intro 9170
mp 9164 9165 9171
= 163 163
spec 9152 1 1972
refl 163
law 9175
mp 9173 9174 9176
intro 9177
intro 9178
intro 9179
gen 9180
mp 9157 9172 9181
mp 169 9148 9182
intro 9183
nz 1
law 9185
+ 5 163
= 9187 8957
+ 1 6
= 9189 8955
= 6 0
imp 9190 9191
+ 1 146
= 9193 13
= 146 5
imp 9194 9195
all 9196
spec 46 163 1972
spec 9197 0 9198
spec 9192 5 9199
+ 17 6
= 9201 1
+ 146 5
= 9203 1
= 1 9036
add0 5
law 9206
refl 8957
law 9208
subst 9205 8957 5 9207 9209
subst 9204 5 8957 9210 1972
+ 316 13
= 1 9203
+ 316 17
+ 9214 5
= 9215 1
+ 316 18
= 9217 317
refl 8985
law 9219
subst 9218 8 13 4355 9220
+ 9214 1
+ 316 25
= 9222 9223
spec 8987 5 8988
spec 9224 1 9225
subst 9216 8985 9212 9221 9226
= 9203 13
= 146 1
spec 4353 316 4354
+ 17 316
= 1 9231
= 9231 1
s 9036
= 9234 163
refl 8958
law 9236
subst 9235 8957 5 9207 9237
addS 5 0
law 9239
subst 9233 8958 6 9238 9240
refl 8952
law 9242
subst 9232 8952 6 9241 9243
subst 9229 8952 8931 9230 9244
refl 7
law 9246
subst 9228 6 8931 9245 9247
subst 9204 8984 9212 9227 9248
subst 9213 7 9212 9249 9247
+ 5 317
+ 17 8931
= 9252 1
+ 17 317
= 9254 9223
spec 4372 316 4373
spec 9255 1 9256
subst 9253 8985 9212 9221 9257
= 9201 25
refl 9187
law 9260
subst 9259 163 317 8971 9261
subst 9202 9251 9212 9258 9262
subst 9202 9212 7 9250 9263
subst 9202 7 8957 9211 9264
mp 9188 9200 9265
mp 9149 9186 9266
mp 76 1972 9267
intro 9268
gen 9269
mp 157 1972 9270
intro 9271
dne 9272
intro 9273
gen 9274
mp 160 9184 9275
intro 9276
= 333 146
imp 9278 76
all 9279
imp 9280 76
spec 9279 1 1972
+ 221 5
= 9283 163
= 1 122
refl 25
law 9286
subst 9285 25 5 1972 9287
subst 1956 5 25 9288 1977
= 9283 1
+ 316 42
s 25
s 122
= 1 9293
= 9293 1
+ 42 316
+ 4280 316
= 9297 1
+ 1 9214
= 9251 8985
spec 34 1 1972
spec 33 316 9301
spec 9300 17 9302
+ 1 9231
+ 5 8994
= 9305 8
spec 4408 316 4409
refl 9304
law 9308
subst 9306 9231 9214 9307 9309
+ 4280 1
= 9311 4306
spec 23 1 1972
spec 22 17 9313
spec 9312 316 9314
subst 9298 9304 9299 9310 9315
subst 9298 9299 9291 9303 9316
s 42
= 1 9297
+ 42 0
s 9320
+ 4280 0
s 9322
= 9323 163
add0 42
law 9325
refl 9321
law 9327
subst 9324 9320 42 9326 9328
addS 42 0
law 9330
subst 9298 9321 9318 9329 9331
refl 9296
law 9333
subst 9319 9296 9318 9332 9334
= 9293 163
refl 9292
law 9337
subst 9336 25 42 4410 9338
subst 9295 9318 9296 9335 9339
subst 9295 9296 9291 9317 9340
subst 9294 9292 9291 9341 9338
+ 8977 5
= 9343 1
+ 316 122
= 9345 317
refl 9223
law 9347
subst 9346 25 42 4410 9348
= 8978 8934
spec 8987 17 8988
spec 9350 1 9351
subst 9344 9223 9291 9349 9352
= 9283 13
= 221 1
= 1 8994
= 8994 1
= 9000 163
refl 9234
law 9359
subst 9358 9036 17 9038 9360
addS 17 0
law 9362
subst 9357 9234 146 9361 9363
refl 9231
law 9365
subst 9356 9231 146 9364 9366
subst 9355 9231 9214 9307 9367
refl 147
law 9369
subst 9354 146 9214 9368 9370
subst 9290 9222 9291 9353 9371
subst 9290 9291 9292 9342 9372
subst 9284 25 5 9289 9373
mp 148 9282 9374
intro 9375
mp 9281 1972 9376
intro 9377
gen 9378
mp 94 1972 9379
intro 9380
dne 9381
intro 9382
gen 9383
gen 9384
mp 154 9277 9385
intro 9386
* 200 99
+ 9388 1
= 9389 133
imp 9390 76
all 9391
imp 9392 76
* 486 114
+ 9394 1
= 9395 9388
imp 9396 76
all 9397
imp 9398 76
* 5 99
* 114 1
+ 9400 9401
+ 9388 9402
= 9403 133
spec 9397 9402 1972
* 17 114
+ 9406 57
+ 9394 9407
* 1 99
= 9408 9409
+ 200 5
+ 486 17
= 1 9412
refl 9411
law 9414
subst 9413 9411 114 1972 9415
subst 5186 114 9411 9416 5988
* 9412 5
+ 9406 9418
+ 9394 9419
* 9412 1
= 9420 9421
= 1 4341
refl 100
law 9424
subst 9423 100 17 1972 9425
subst 8915 17 100 9426 8921
= 9420 1
* 1 200
* 99 200
+ 9400 9430
+ 9429 9431
+ 57 9432
* 9411 100
* 9412 4341
= 1 9435
= 9435 1
+ 5 200
* 9438 4407
+ 17 486
+ 5 114
* 9440 9441
= 9442 1
+ 57 9400
+ 9429 9430
+ 9444 9445
* 5 17
+ 9447 9406
* 5 486
* 114 486
+ 9449 9450
+ 9448 9451
= 9452 1
+ 9400 9445
+ 57 9454
+ 9406 9451
+ 9447 9456
+ 9447 1
= 9457 9458
+ 9449 1
+ 9406 9460
+ 9406 1
+ 9449 9462
= 9461 9463
+ 9430 8
+ 9430 1
+ 5 9466
= 9465 9467
all 9468
spec 34 9400 1972
spec 9469 9429 9470
spec 9464 9430 9471
refl 9455
law 9473
subst 9459 9454 9432 9472 9474
+ 9448 1
+ 9447 9462
= 9476 9477
* 17 99
+ 9479 5
+ 9480 1
+ 9479 8
= 9481 9482
all 9483
spec 23 57 1972
spec 9484 9400 9485
spec 9478 9445 9486
subst 9453 9455 9433 9475 9487
* 5 4407
* 200 4407
+ 9489 9490
* 17 9441
* 486 9441
+ 9492 9493
= 9494 1
+ 9444 9490
+ 9448 9493
= 9497 9476
= 9493 1
* 200 1
+ 9500 9388
* 486 5
+ 9502 9394
= 9503 1
+ 9429 9388
+ 9449 9394
= 9506 9460
* 486 1
* 1 486
= 9508 9509
spec 59 200 1972
spec 9510 99 9511
refl 9505
law 9513
subst 9507 9388 9430 9512 9514
+ 1 9394
= 9503 9516
spec 9510 1 9511
refl 9501
law 9519
subst 9517 9500 9429 9518 9520
subst 9504 9505 9445 9515 9521
* 486 8
+ 9502 9508
= 9523 9524
* 366 8
* 366 5
* 366 1
+ 9527 9528
= 9526 9529
all 9530
spec 67 200 1972
spec 9531 1 9532
spec 9525 99 9533
subst 9499 9501 9445 9522 9534
refl 9496
law 9536
subst 9498 9490 9445 9535 9537
+ 1 9493
= 9494 9539
= 9492 1
+ 52 9400
+ 62 9406
+ 1 9406
= 9543 9544
* 1 17
= 63 9546
spec 59 5 1972
spec 9547 1 9548
refl 9542
law 9550
subst 9545 52 57 9549 9551
* 99 8
* 99 1
+ 135 9554
= 9553 9555
all 9556
spec 67 5 1972
spec 9557 1 9558
spec 65 99 9559
subst 9541 9542 9444 9552 9560
refl 9491
law 9562
subst 9540 9489 9444 9561 9563
subst 9495 9496 9446 9538 9564
* 9440 1
+ 63 9508
= 9566 9567
* 122 1
+ 9554 52
= 9569 9570
all 9571
spec 73 5 1972
spec 9572 200 9573
spec 9568 4407 9574
subst 9443 9491 9446 9565 9575
subst 9443 9446 9433 9488 9576
* 9438 100
* 9440 4341
= 9579 9566
refl 9578
law 9581
subst 9580 100 4407 8937 9582
* 1 4341
= 9435 9584
+ 1 486
= 6232 9586
spec 15 200 1972
spec 9587 5 9588
refl 9434
law 9590
subst 9585 9411 9438 9589 9591
subst 9437 9578 9439 9583 9592
subst 9437 9439 9433 9577 9593
subst 9436 9434 9433 9594 9591
+ 9429 9400
+ 57 9596
+ 9430 9597
+ 9449 9406
+ 9447 9599
+ 9450 9600
= 9601 1
+ 9430 9596
+ 57 9603
+ 9450 9599
+ 9447 9605
= 9606 9458
= 9605 1
+ 9430 9400
+ 9429 9609
+ 9450 9406
+ 9449 9611
= 9612 9460
+ 9450 1
+ 1 9450
= 9614 9615
spec 15 9430 1972
spec 9616 9400 9617
refl 9610
law 9619
subst 9613 9609 9431 9618 9620
+ 9450 9460
+ 9449 9614
= 9622 9623
* 200 366
+ 9625 8
+ 9625 1
+ 5 9627
= 9626 9628
all 9629
spec 34 9430 1972
spec 9630 9429 9631
spec 9624 9400 9632
subst 9608 9610 9432 9621 9633
refl 9604
law 9635
subst 9607 9603 9432 9634 9636
+ 9450 9458
+ 9447 9614
= 9638 9639
spec 9630 57 9631
spec 9640 9596 9641
subst 9602 9604 9433 9637 9642
* 9411 1
+ 9400 9644
+ 9430 9645
+ 9450 9419
= 9647 9614
= 9419 1
+ 57 9429
+ 9400 9650
+ 9447 9449
+ 9406 9652
= 9653 1
+ 9400 9429
+ 57 9655
+ 9406 9449
+ 9447 9657
= 9658 9458
= 9462 9544
spec 15 9400 1972
spec 9660 9429 9661
refl 9656
law 9663
subst 9659 9655 9596 9662 9664
+ 9406 9458
= 9666 9477
spec 9469 57 9470
spec 9667 9429 9668
subst 9654 9656 9597 9665 9669
= 9419 9462
= 9418 1
* 9438 1
* 9440 5
= 9674 1
+ 52 9500
+ 62 9502
= 9677 1
+ 57 9500
+ 9447 9502
= 9680 9458
refl 9679
law 9682
subst 9681 9500 9429 9518 9683
+ 1 9502
= 9677 9685
refl 9676
law 9687
subst 9686 52 57 9549 9688
subst 9678 9679 9650 9684 9689
spec 9568 1 9574
subst 9675 9676 9650 9690 9691
= 9418 57
refl 9644
law 9694
subst 9693 9411 9438 9589 9695
subst 9672 9673 9650 9692 9696
refl 9645
law 9698
subst 9671 9644 9650 9697 9699
subst 9649 9651 9597 9670 9700
refl 9646
law 9702
subst 9648 9645 9597 9701 9703
+ 1 9419
= 9420 9705
+ 9388 9645
refl 9707
law 9708
subst 9706 9388 9430 9512 9709
subst 9428 9646 9598 9704 9710
subst 9428 9598 9433 9643 9711
subst 9428 9433 9434 9595 9712
subst 9422 100 17 9427 9713
subst 9410 9411 114 9417 9714
mp 9404 9405 9715
intro 9716
mp 9399 1972 9717
intro 9718
gen 9719
mp 103 1972 9720
intro 9721
dne 9722
mp 9393 1972 9723
intro 9724
gen 9725
mp 118 1972 9726
intro 9727
dne 9728
intro 9729
intro 9730
gen 9731
gen 9732
gen 9733
gen 9734
mp 145 9387 9735
intro 9736
+ 200 99
+ 9738 1
= 9739 120
imp 9740 76
all 9741
imp 9742 76
+ 486 114
+ 9744 1
= 9745 9738
imp 9746 76
all 9747
imp 9748 76
+ 9738 8
= 9750 120
spec 9747 8 1972
+ 9744 18
= 9753 4407
+ 9412 1
= 9753 9755
= 9753 1
+ 99 200
+ 5 9758
+ 1 9759
+ 9411 100
+ 9412 4341
= 1 9762
= 9762 1
+ 9438 4407
+ 9440 9441
= 9766 1
+ 1 9758
+ 5 9768
spec 32 9758 4374
+ 200 4407
+ 5 9771
+ 486 9441
+ 17 9773
= 9774 25
= 9773 1
+ 1 9738
+ 5 9744
= 9778 8
spec 9587 99 9588
refl 9777
law 9781
subst 9779 9738 9758 9780 9782
+ 486 8
+ 5 6232
= 9784 9785
+ 366 8
+ 5 6389
= 9787 9788
all 9789
spec 34 200 1972
spec 9790 1 9791
spec 9786 99 9792
subst 9776 9777 9768 9783 9793
refl 9772
law 9795
subst 9775 9771 9768 9794 9796
+ 9440 1
+ 17 6232
= 9798 9799
spec 4398 200 4399
spec 9800 4407 9801
subst 9767 9772 9769 9797 9802
subst 9767 9769 9760 9770 9803
+ 9438 100
+ 9440 4341
= 9806 9798
refl 9805
law 9808
subst 9807 100 4407 8937 9809
+ 1 4341
= 9762 9811
refl 9761
law 9813
subst 9812 9411 9438 9589 9814
subst 9764 9805 9765 9810 9815
subst 9764 9765 9760 9804 9816
subst 9763 9761 9760 9817 9814
+ 9758 13
+ 114 486
+ 9820 4277
= 9821 1
+ 1 9438
+ 99 9823
+ 5 9440
+ 114 9825
= 9826 1
+ 99 9438
+ 1 9828
+ 114 9440
+ 5 9830
= 9831 8
+ 114 25
= 9833 4394
spec 4330 5 4331
spec 9834 200 9835
refl 9829
law 9837
subst 9832 9828 9759 9836 9838
spec 4297 9438 4332
subst 9827 9829 9760 9839 9840
+ 200 13
+ 99 9842
+ 486 4277
+ 114 9844
= 9845 115
= 9844 1
+ 1 9411
+ 5 9412
= 9849 8
refl 9848
law 9851
subst 9850 9411 9438 9589 9852
spec 9786 5 9792
subst 9847 9848 9823 9853 9854
refl 9843
law 9856
subst 9846 9842 9823 9855 9857
+ 9820 1
+ 114 6232
= 9859 9860
+ 9411 1
= 9862 4327
all 9863
spec 23 99 1972
spec 9864 200 9865
spec 9861 13 9866
subst 9822 9843 9824 9858 9867
subst 9822 9824 9760 9841 9868
+ 9758 8
+ 9820 18
= 9871 9859
refl 9870
law 9873
subst 9872 8 13 4355 9874
= 9753 4244
refl 9750
law 9877
subst 9876 9738 9758 9780 9878
subst 9757 9870 9819 9875 9879
subst 9757 9819 9760 9869 9880
subst 9757 9760 9761 9818 9881
subst 9756 100 17 9427 9882
subst 9754 9411 114 9417 9883
mp 9751 9752 9884
intro 9885
mp 9749 1972 9886
intro 9887
gen 9888
mp 103 1972 9889
intro 9890
dne 9891
mp 9743 1972 9892
intro 9893
gen 9894
mp 118 1972 9895
intro 9896
dne 9897
intro 9898
intro 9899
gen 9900
gen 9901
gen 9902
gen 9903
mp 132 9737 9904
intro 9905
= 115 17
imp 9907 76
all 9908
imp 9909 76
= 730 99
imp 9911 76
all 9912
imp 9913 76
= 4295 17
spec 9912 8 1972
+ 200 18
= 9917 1
= 9917 13
= 1 114
+ 200 17
= 1 9921
refl 4341
law 9923
subst 9922 4341 99 1972 9924
refl 99
law 9926
subst 9920 99 4341 9925 9927
+ 1 9441
+ 9921 5
= 1 9930
= 9930 1
+ 9441 1
+ 17 200
+ 9934 5
= 9935 1
+ 5 4320
spec 32 114 4374
+ 17 9411
= 9939 25
= 730 4422
spec 15 114 1972
spec 9941 1 9942
refl 4296
law 9944
subst 9940 115 4320 9943 9945
+ 9934 1
+ 17 730
= 9947 9948
spec 4398 114 4399
spec 9949 1 9950
subst 9936 4296 9937 9946 9951
subst 9936 9937 9929 9938 9952
= 9930 13
spec 9941 5 9942
refl 4342
law 9956
subst 9954 4341 9441 9955 9957
subst 9932 9933 9929 9953 9958
subst 9931 4342 9929 9959 9957
+ 114 13
+ 200 4277
= 9962 1
+ 5 9921
= 9964 8
refl 9811
law 9966
subst 9965 4341 9441 9955 9967
all 9786
spec 34 114 1972
spec 9969 1 9970
spec 4329 5 9971
subst 9963 9811 9929 9968 9972
= 9917 730
refl 4295
law 9975
subst 9974 8 13 4355 9976
subst 9918 9961 9929 9973 9977
subst 9918 9929 4342 9960 9978
subst 9919 4341 99 9928 9979
subst 9918 100 17 9427 9980
mp 9915 9916 9981
intro 9982
mp 9914 1972 9983
intro 9984
gen 9985
mp 103 1972 9986
intro 9987
dne 9988
mp 9910 1972 9989
intro 9990
gen 9991
mp 103 1972 9992
intro 9993
dne 9994
intro 9995
intro 9996
gen 9997
gen 9998
gen 9999
mp 113 9906 10000
intro 10001
= 8957 1
spec 93 0 1972
= 9036 1
subst 10005 5 1 1972 9207
mp 10003 10004 10006
intro 10007
intro 10008
gen 10009
gen 10010
mp 98 10002 10011
intro 10012
= 8949 163
spec 87 316 1972
= 1 6
subst 10016 163 317 8971 9176
subst 8954 317 163 10017 8951
mp 10014 10015 10018
intro 10019
gen 10020
mp 90 10013 10021
intro 10022
spec 82 1 1972
spec 3 1 1972
mp 3 10024 10025
intro 10026
gen 10027
mp 85 10023 10028
intro 10029
= 8955 1
spec 77 0 1972
mp 10031 10032 8961
intro 10033
gen 10034
mp 80 10030 10035
intro 10036
* 2819 5
= 10038 1
* 1 18
* 5 2819
= 10041 1
+ 9546 57
+ 9400 9447
= 10044 1
+ 63 57
+ 135 9447
+ 135 1
= 10047 10048
spec 59 1 1972
spec 58 5 10050
refl 10046
law 10052
subst 10049 57 52 10051 10053
+ 1 9447
= 10044 10055
spec 58 17 10050
refl 10043
law 10058
subst 10056 9546 63 10057 10059
subst 10045 10046 70 10054 10060
* 5 100
+ 9400 52
= 10062 10063
spec 67 1 1972
spec 66 17 10065
spec 10064 5 10066
subst 10042 10043 70 10061 10067
* 2819 1
* 1 2819
= 10069 10070
spec 59 18 1972
spec 10071 1 10072
subst 10039 10040 70 10068 10073
gen 10074
gen 10075
gen 10076
mp 74 10037 10077
intro 10078
* 17 9187
* 17 163
+ 62 10081
= 10080 10082
imp 65 10083
all 10084
* 5 8955
* 5 0
+ 52 10087
= 10086 10088
ind 65
* 17 8957
= 10091 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 10095 10096
* 17 0
= 1 10098
mul0 5
law 10100
refl 10087
law 10102
subst 10099 10087 0 10101 10103
refl 10094
law 10105
subst 10097 0 10087 10104 10106
= 1 10095
add0 52
law 10109
subst 10108 10094 52 10110 10106
subst 10093 10094 10088 10107 10111
= 10091 63
refl 10086
law 10114
subst 10113 8955 1 8961 10115
subst 10092 52 10088 10112 10116
mp 10089 10090 10117
* 99 9201
= 10119 1
* 17 9
* 99 563
= 10122 1
+ 61 17
* 99 18
+ 10125 99
= 10126 1
+ 64 17
* 99 17
+ 10129 135
+ 10130 99
= 10131 1
+ 63 17
+ 62 10133
+ 135 99
+ 10129 10135
+ 10129 1
= 10136 10137
* 99 6
= 1 10139
mulS 17 1
law 10141
refl 10081
law 10143
subst 10140 10081 10133 10142 10144
refl 10134
law 10146
subst 10138 10133 10081 10145 10147
+ 10130 1
+ 10129 10048
= 10149 10150
* 114 99
+ 10152 5
+ 10153 1
+ 10152 8
= 10154 10155
all 10156
spec 23 62 1972
spec 10157 63 10158
spec 10151 17 10159
subst 10132 10134 10082 10148 10160
= 10126 4407
refl 10124
law 10163
subst 10162 61 64 1972 10164
subst 10127 10128 10082 10161 10165
mulS 17 8
law 10167
subst 10123 10124 10082 10166 10168
= 10119 9554
addS 5 1
law 10171
refl 10080
law 10173
subst 10170 9187 9 10172 10174
subst 10120 10121 10082 10169 10175
intro 10176
gen 10177
mp 10085 10118 10178
gen 10179
gen 10180
mp 68 10079 10181
intro 10182
* 5 163
* 163 5
= 10184 10185
imp 58 10186
all 10187
* 1 0
= 10189 48
ind 58
= 10087 1
* 0 5
= 1 10193
spec 49 1 1972
refl 48
law 10196
subst 10194 48 0 10195 10197
mul0 1
law 10199
subst 10192 0 48 10198 10200
mp 10190 10191 10201
* 17 6
= 10203 1
+ 52 5
+ 62 17
= 10206 1
+ 57 5
* 6 17
= 1 10209
spec 55 1 1972
spec 54 5 10211
refl 10185
law 10213
subst 10210 10185 10208 10212 10214
= 10206 42
refl 10205
law 10217
subst 10216 52 57 1972 10218
subst 10207 10208 10185 10215 10219
mulS 5 1
law 10221
subst 10204 10205 10185 10220 10222
intro 10223
gen 10224
mp 10188 10202 10225
gen 10226
mp 60 10183 10227
intro 10228
* 6 163
+ 10184 163
= 10230 10231
imp 54 10232
all 10233
* 163 0
+ 10189 0
= 10235 10236
ind 54
* 6 0
= 10239 1
= 0 1
+ 10087 0
= 1 10242
add0 10189
law 10244
refl 10236
law 10246
subst 10243 10236 10189 10245 10247
= 1 10087
refl 10189
law 10250
subst 10249 10189 0 10200 10251
subst 10241 10189 10236 10248 10252
mul0 163
law 10254
subst 10240 0 10236 10253 10255
mp 10237 10238 10256
* 146 6
= 10258 1
+ 51 6
+ 389 146
= 10261 1
+ 53 6
+ 62 5
+ 10264 146
= 10265 1
+ 53 5
s 10267
+ 10264 17
s 10269
= 10270 1
+ 10205 1
s 10272
+ 10206 5
s 10274
= 10275 1
+ 10205 163
+ 10206 6
= 10278 9189
= 1 10203
refl 10184
law 10281
subst 10280 10184 10205 10222 10282
refl 10277
law 10284
subst 10279 10205 10184 10283 10285
= 1 10278
addS 10205 1
law 10288
subst 10287 10277 10273 10289 10285
subst 10276 10277 10231 10286 10290
= 10270 163
+ 10264 1
+ 10096 5
= 10293 10294
+ 10129 5
+ 10296 1
+ 10137 5
= 10297 10298
all 10299
spec 29 52 1972
spec 10300 1 10301
spec 10295 5 10302
refl 10268
law 10304
subst 10292 10267 10272 10303 10305
subst 10271 10273 10231 10291 10306
addS 53 5
law 10308
subst 10266 10268 10231 10307 10309
= 10261 9193
refl 10260
law 10312
subst 10311 51 53 1972 10313
subst 10262 10263 10231 10310 10314
mulS 6 1
law 10316
subst 10259 10260 10231 10315 10317
intro 10318
gen 10319
mp 10234 10257 10320
gen 10321
mp 56 10229 10322
intro 10323
* 0 163
= 10325 0
imp 49 10326
all 10327
* 0 0
= 10329 0
ind 49
mul0 0
law 10332
mp 10330 10331 10333
* 0 6
= 10335 1
+ 48 0
+ 10193 0
= 10338 1
add0 48
law 10340
subst 10339 48 0 1972 10341
mulS 0 1
law 10343
subst 10336 10337 0 10342 10344
intro 10345
gen 10346
mp 10328 10334 10347
mp 50 10324 10348
intro 10349
= 100 25
imp 10351 8301
= 115 8
= 114 5
imp 10353 10354
all 10355
spec 40 17 1972
spec 10356 5 10357
spec 10352 1 10358
= 122 1
= 4280 1
spec 14 5 8950
subst 10361 13 8 10362 1972
subst 10360 42 8 10363 4410
mp 36 10359 10364
intro 10365
gen 10366
gen 10367
gen 10368
mp 47 10350 10369
intro 10370
+ 17 163
= 10372 9187
imp 10373 37
imp 38 10374
all 10375
= 8957 8955
imp 10377 91
ind 38
subst 10005 8955 1 8961 1972
subst 1419 8957 1 10380 9210
intro 10381
mp 10378 10379 10382
= 9292 9
inj 25 8
law 10385
+ 99 6
= 10387 1
subst 10388 9187 9 10172 1972
= 1 10387
addS 17 1
law 10391
refl 10372
law 10393
subst 10390 10372 9292 10392 10394
subst 9295 10372 9 10389 10395
mp 10384 10386 10396
mp 36 1972 10397
intro 10398
intro 10399
gen 10400
mp 10376 10383 10401
gen 10402
gen 10403
mp 41 10371 10404
intro 10405
+ 99 18
= 10407 1
+ 2819 5
= 10409 1
+ 4277 1
+ 4269 1
= 10412 4293
spec 4398 17 4399
spec 10413 1 10414
= 10409 13
spec 4408 5 4409
refl 19
law 10418
subst 10416 18 4277 10417 10419
subst 10410 10411 31 10415 10420
= 1 10409
+ 2819 1
= 10423 4292
spec 4344 5 4345
spec 10424 1 10425
subst 10422 19 20 10426 10419
subst 10408 19 31 10421 10427
gen 10428
gen 10429
gen 10430
mp 35 10406 10431
intro 10432
+ 17 13
+ 122 17
= 1 10435
spec 4344 1 4345
spec 4397 5 10437
refl 26
law 10439
subst 10436 26 10434 10438 10440
= 10407 100
refl 20
law 10443
subst 10442 8 13 4355 10444
subst 10408 10434 26 10441 10445
subst 10410 20 26 10446 10426
gen 10447
gen 10448
gen 10449
mp 30 10433 10450
intro 10451
+ 18 163
+ 17 9187
= 10453 10454
imp 21 10455
all 10456
+ 8 0
+ 5 8955
= 10458 10459
ind 21
+ 18 0
= 10462 1
= 18 25
= 1 8957
refl 8955
law 10466
subst 10465 8955 1 8961 10467
subst 10464 1 8955 10468 4263
add0 8
law 10470
subst 10463 8 10459 10469 10471
mp 10460 10461 10472
+ 2819 6
= 10474 1
s 19
s 10409
= 10477 1
s 20
s 10407
= 10480 1
+ 17 9
+ 99 563
= 10483 100
= 1 9201
subst 10485 9187 9 10172 9261
refl 10482
law 10487
subst 10484 9 9187 10486 10488
= 1 10483
addS 17 8
law 10491
subst 10490 10482 10479 10492 10488
subst 10481 10482 10454 10489 10493
= 10477 163
refl 10476
law 10496
subst 10495 19 20 1972 10497
subst 10478 10479 10454 10494 10498
addS 18 1
law 10500
subst 10475 10476 10454 10499 10501
intro 10502
gen 10503
mp 10457 10473 10504
gen 10505
gen 10506
mp 24 10452 10507
intro 10508
+ 163 5
= 9187 10510
imp 14 10511
all 10512
= 8955 2
ind 14
+ 0 5
= 1 10516
refl 2
law 10518
subst 10517 2 1 10025 10519
subst 10003 1 2 10520 8961
mp 10514 10515 10521
= 563 1
s 13
+ 6 17
= 1 10525
spec 11 1 1972
spec 10 5 10527
refl 10510
law 10529
subst 10526 10510 10524 10528 10530
= 563 163
refl 9
law 10533
subst 10532 8 13 1972 10534
subst 10523 10524 10510 10531 10535
subst 9202 9 10510 10536 10172
intro 10537
gen 10538
mp 10513 10522 10539
gen 10540
mp 16 10509 10541
intro 10542
+ 6 163
s 9187
= 10544 10545
imp 10 10546
all 10547
+ 163 0
= 10549 8956
ind 10
+ 6 0
= 10552 1
subst 9151 1 8955 10468 9176
add0 163
law 10555
subst 10553 163 8956 10554 10556
mp 10550 10551 10557
+ 146 6
= 10559 1
s 7
s 9203
= 10562 1
s 9
s 563
= 10565 163
refl 10564
law 10567
subst 10566 9 9187 10486 10568
= 10562 163
refl 10561
law 10571
subst 10570 7 9 1972 10572
subst 10563 10564 10545 10569 10573
addS 6 1
law 10575
subst 10560 10561 10545 10574 10576
intro 10577
gen 10578
mp 10548 10558 10579
gen 10580
mp 12 10543 10581
intro 10582
+ 0 163
= 10584 163
imp 3 10585
all 10586
= 2002 0
ind 3
mp 10588 10589 2005
+ 0 6
= 10591 1
s 2
s 10516
= 10594 163
refl 10593
law 10596
subst 10595 2 1 1972 10597
addS 0 1
law 10599
subst 10592 10593 163 10598 10600
intro 10601
gen 10602
mp 10587 10590 10603
mp 4 10583 10604"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ (Nat.succ n0)) + n6) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ n0)) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((Nat.succ n1) + n6) = (Nat.succ n0)) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n0)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → False) → (n2 = n5)) → ((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → (n2 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = (Nat.succ n1)) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, ((((Nat.succ n1) + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, ((((((Nat.succ n1) + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ n1)) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → False) → (n3 = n5)) → ((((∀ n6 : Nat, (((Nat.succ n1) = (n6 + n6)) → False)) → False) → (n3 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, ((((((((∀ n6 : Nat, ((((Nat.succ n0) + n6) = n1) → False)) → False) → (n5 = 0)) → ((((∀ n6 : Nat, (((n1 + n6) = n0) → False)) → False) → ((∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((∀ n9 : Nat, (((((n1 + n6) = n0) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n0) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n1) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n12 : Nat, (∀ n13 : Nat, (((∀ n14 : Nat, ((((Nat.succ n12) + n14) = n6) → False)) → False) → (((((∀ n14 : Nat, ((((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)) → False)) → False) → False)) → False) → ((((∀ n14 : Nat, ((((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) → False)) → False) → (((∀ n14 : Nat, ((n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))) → False)) → False) → False)) → False))))) → (((((∀ n12 : Nat, ((((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11))) → False)) → False) → (((∀ n12 : Nat, ((n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n8 * n9) * n5) = n7) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n6 : Nat, ((n1 = (n6 + n6)) → False)) → False) → (n4 = n5)) → (((((∀ n6 : Nat, ((n1 = (n6 + n6)) → False)) → False) → False) → (n4 = 0)) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ (Nat.succ n0)) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = (Nat.succ n0)) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = (Nat.succ n0)) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = (Nat.succ n0)) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = n10)) → ((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = (Nat.succ n1)) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = n10)) → ((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n5 : Nat, (((∀ n6 : Nat, (((((((∀ n7 : Nat, ((((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n7 : Nat, ((((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6))) → False)) → False) → (((∀ n7 : Nat, ((n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)) → False)) → False) → False)) → False) → ((∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n7) + n8) = n1) → False)) → False) → ((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((((((∀ n11 : Nat, ((((Nat.succ n0) + n11) = n7) → False)) → False) → (n10 = 0)) → ((((∀ n11 : Nat, (((n7 + n11) = n0) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((∀ n14 : Nat, (((((n7 + n11) = n0) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n0) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n7) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n17 : Nat, (∀ n18 : Nat, (((∀ n19 : Nat, ((((Nat.succ n17) + n19) = n11) → False)) → False) → (((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)) → False)) → False) → False)) → False) → ((((∀ n19 : Nat, ((((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) → False)) → False) → (((∀ n19 : Nat, ((n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))) → False)) → False) → False)) → False))))) → (((((∀ n17 : Nat, ((((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16))) → False)) → False) → (((∀ n17 : Nat, ((n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n13 * n14) * n10) = n12) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → (n9 = n10)) → (((((∀ n11 : Nat, ((n7 = (n11 + n11)) → False)) → False) → False) → (n9 = 0)) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n10 : Nat, ((((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) → False)) → False) → (((∀ n10 : Nat, ((n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n2 = (n3 + n4))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    ((∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ (Nat.succ n0)) + n6) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = (Nat.succ n0))) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((Nat.succ n1) + n6) = (Nat.succ n0)) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n0))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ ((((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → False) → (n2 = n5)) ∧ ((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → (n2 = 0))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = (Nat.succ n1))) → (n5 = 0)) ∧ ((∃ n6 : Nat, (((Nat.succ n1) + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, ((((Nat.succ n1) + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ n1))) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ ((((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → False) → (n3 = n5)) ∧ ((∃ n6 : Nat, ((Nat.succ n1) = (n6 + n6))) → (n3 = 0))))) → ((∃ n5 : Nat, ((((∃ n6 : Nat, (((Nat.succ n0) + n6) = n1)) → (n5 = 0)) ∧ ((∃ n6 : Nat, ((n1 + n6) = n0)) → (∃ n6 : Nat, (∃ n7 : Nat, (∃ n8 : Nat, (∃ n9 : Nat, (((n1 + n6) = n0) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n0)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n7) + n12) = (Nat.succ ((Nat.succ n0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n0) * n11))) + n7)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n1)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n8) + n12) = (Nat.succ ((Nat.succ n1) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n1) * n11))) + n8)))))))) ∧ ((∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ (Nat.succ 0)) + n12) = (Nat.succ ((Nat.succ 0) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ 0) * n11))) + (Nat.succ 0))))) ∧ ((∀ n12 : Nat, (∀ n13 : Nat, ((∃ n14 : Nat, (((Nat.succ n12) + n14) = n6)) → (((∃ n14 : Nat, (((Nat.succ n13) + n14) = (Nat.succ ((Nat.succ n12) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ n12) * n11))) + n13)))) → ((∃ n14 : Nat, (((Nat.succ ((Nat.succ n12) * n13)) + n14) = (Nat.succ ((Nat.succ (Nat.succ n12)) * n11)))) ∧ (∃ n14 : Nat, (n10 = ((n14 * (Nat.succ ((Nat.succ (Nat.succ n12)) * n11))) + ((Nat.succ n12) * n13))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ n9) + n12) = (Nat.succ ((Nat.succ n6) * n11)))) ∧ (∃ n12 : Nat, (n10 = ((n12 * (Nat.succ ((Nat.succ n6) * n11))) + n9)))))))) ∧ (((n8 * n9) * n5) = n7))))))))))) ∧ (((∃ n6 : Nat, (n1 = (n6 + n6))) → (n4 = n5)) ∧ (((∃ n6 : Nat, (n1 = (n6 + n6))) → False) → (n4 = 0))))) → (n2 = (n3 + n4)))))))))) → (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n2) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n2)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ (Nat.succ n0)) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = (Nat.succ n0))) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = (Nat.succ n0)) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = (Nat.succ n0))) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ (Nat.succ n0)) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n0)) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ ((((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = n10)) ∧ ((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n3) + n7) = (Nat.succ ((Nat.succ (Nat.succ n1)) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ (Nat.succ n1)) * n6))) + n3)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = (Nat.succ n1))) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ ((((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = n10)) ∧ ((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → ((∃ n5 : Nat, (∃ n6 : Nat, (((∃ n7 : Nat, (((Nat.succ 0) + n7) = (Nat.succ ((Nat.succ 0) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ 0) * n6))) + 0)))) ∧ (((∃ n7 : Nat, (((Nat.succ n4) + n7) = (Nat.succ ((Nat.succ n1) * n6)))) ∧ (∃ n7 : Nat, (n5 = ((n7 * (Nat.succ ((Nat.succ n1) * n6))) + n4)))) ∧ (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n7) + n8) = n1)) → (∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n7) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ n7) * n6))) + n8)))) ∧ ((∃ n10 : Nat, ((((∃ n11 : Nat, (((Nat.succ n0) + n11) = n7)) → (n10 = 0)) ∧ ((∃ n11 : Nat, ((n7 + n11) = n0)) → (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (∃ n14 : Nat, (((n7 + n11) = n0) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n0)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n12) + n17) = (Nat.succ ((Nat.succ n0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n0) * n16))) + n12)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n7)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n13) + n17) = (Nat.succ ((Nat.succ n7) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n7) * n16))) + n13)))))))) ∧ ((∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ (Nat.succ 0)) + n17) = (Nat.succ ((Nat.succ 0) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ 0) * n16))) + (Nat.succ 0))))) ∧ ((∀ n17 : Nat, (∀ n18 : Nat, ((∃ n19 : Nat, (((Nat.succ n17) + n19) = n11)) → (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n17) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ n17) * n16))) + n18)))) → ((∃ n19 : Nat, (((Nat.succ ((Nat.succ n17) * n18)) + n19) = (Nat.succ ((Nat.succ (Nat.succ n17)) * n16)))) ∧ (∃ n19 : Nat, (n15 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n17)) * n16))) + ((Nat.succ n17) * n18))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ n14) + n17) = (Nat.succ ((Nat.succ n11) * n16)))) ∧ (∃ n17 : Nat, (n15 = ((n17 * (Nat.succ ((Nat.succ n11) * n16))) + n14)))))))) ∧ (((n13 * n14) * n10) = n12))))))))))) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → (n9 = n10)) ∧ (((∃ n11 : Nat, (n7 = (n11 + n11))) → False) → (n9 = 0))))) ∧ ((∃ n10 : Nat, (((Nat.succ (n8 + n9)) + n10) = (Nat.succ ((Nat.succ (Nat.succ n7)) * n6)))) ∧ (∃ n10 : Nat, (n5 = ((n10 * (Nat.succ ((Nat.succ (Nat.succ n7)) * n6))) + (n8 + n9))))))))))))))) → (n2 = (n3 + n4))))))))))) :=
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
