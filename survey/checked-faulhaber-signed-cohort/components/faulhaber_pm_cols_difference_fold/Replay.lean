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
+ 11 2
v n1
* 11 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n2
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
s 4
+ 30 2
v n11
s 32
s 33
* 34 13
s 35
= 31 36
imp 37 6
all 38
imp 39 6
* 2 36
+ 41 4
= 20 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 40 47
imp 48 6
s 13
+ 50 2
v n12
s 52
= 51 53
imp 54 6
all 55
imp 56 6
s 20
+ 58 2
v n3
s 60
* 61 0
s 62
= 59 63
imp 64 6
all 65
imp 66 6
* 2 63
+ 68 20
= 4 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 67 74
imp 75 6
v n9
+ 60 77
s 78
+ 79 2
v n14
s 81
= 80 82
imp 83 6
all 84
imp 85 6
v n8
+ 87 2
v n19
s 89
= 88 90
imp 91 6
all 92
imp 93 6
v n7
+ 95 0
v n18
s 97
= 96 98
imp 94 99
+ 90 2
= 101 87
imp 102 6
all 103
imp 104 6
= 0 10
imp 105 106
imp 107 6
imp 100 108
imp 109 6
s 90
+ 111 2
= 112 87
imp 113 6
all 114
imp 115 6
= 60 10
imp 116 117
+ 32 60
v n22
s 120
= 119 121
s 11
+ 123 2
= 124 15
imp 125 6
all 126
imp 127 6
+ 21 11
= 20 129
imp 130 6
all 131
imp 132 6
imp 133 6
imp 128 134
imp 135 6
v n27
s 137
= 59 138
imp 139 6
all 140
imp 141 6
* 58 60
s 143
= 51 144
imp 145 6
all 146
imp 147 6
* 2 144
+ 149 13
= 0 150
imp 151 6
all 152
imp 153 6
imp 154 6
imp 148 155
imp 156 6
* 58 13
s 158
+ 159 2
s 58
* 161 60
s 162
= 160 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 158
= 0 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
imp 157 176
imp 142 177
all 178
all 179
v n25
s 181
s 182
* 183 13
s 184
= 31 185
imp 186 6
all 187
imp 188 6
* 2 185
+ 190 4
= 20 191
imp 192 6
all 193
imp 194 6
imp 195 6
imp 189 196
imp 197 6
imp 198 6
imp 180 199
imp 200 6
imp 201 6
imp 136 202
imp 203 6
imp 204 6
all 205
imp 206 6
imp 207 6
all 208
imp 209 6
v n16
= 59 211
imp 212 6
all 213
imp 214 6
imp 215 177
all 216
all 217
* 82 13
s 219
= 3 220
imp 221 6
all 222
imp 223 6
* 2 220
+ 225 0
= 20 226
imp 227 6
all 228
imp 229 6
imp 230 6
imp 224 231
imp 232 6
imp 233 6
imp 218 234
imp 235 6
imp 236 6
imp 136 237
imp 238 6
imp 239 6
all 240
imp 241 6
imp 242 6
all 243
imp 244 6
= 59 87
imp 246 6
all 247
imp 248 6
imp 249 177
all 250
all 251
+ 61 2
v n6
s 254
* 255 13
s 256
= 253 257
imp 258 6
all 259
imp 260 6
* 2 257
+ 262 60
= 20 263
imp 264 6
all 265
imp 266 6
imp 267 6
imp 261 268
imp 269 6
imp 270 6
imp 252 271
imp 272 6
imp 273 6
imp 136 274
imp 275 6
imp 276 6
all 277
imp 278 6
imp 279 6
all 280
imp 281 6
* 13 2
* 283 95
= 284 20
imp 285 6
imp 282 286
imp 287 6
imp 288 6
imp 245 289
imp 290 6
imp 291 6
imp 210 292
imp 293 6
imp 294 6
imp 122 295
imp 296 6
imp 297 6
all 298
imp 299 6
imp 300 6
all 301
imp 302 6
imp 303 6
all 304
imp 305 6
imp 306 6
all 307
imp 308 6
imp 94 309
imp 310 6
imp 118 311
imp 312 6
= 31 81
imp 314 6
all 315
imp 316 6
= 20 10
imp 317 318
+ 81 2
= 320 4
imp 321 6
all 322
imp 323 6
v n17
+ 325 60
= 326 87
v n13
= 59 328
imp 329 6
all 330
imp 331 6
imp 332 177
all 333
all 334
* 33 13
s 336
= 31 337
imp 338 6
all 339
imp 340 6
* 2 337
+ 342 4
= 20 343
imp 344 6
all 345
imp 346 6
imp 347 6
imp 341 348
imp 349 6
imp 350 6
imp 335 351
imp 352 6
imp 353 6
imp 136 354
imp 355 6
imp 356 6
all 357
imp 358 6
imp 359 6
all 360
imp 361 6
= 59 120
imp 363 6
all 364
imp 365 6
imp 366 177
all 367
all 368
v n20
s 370
* 371 13
s 372
= 3 373
imp 374 6
all 375
imp 376 6
* 2 373
+ 378 0
= 20 379
imp 380 6
all 381
imp 382 6
imp 383 6
imp 377 384
imp 385 6
imp 386 6
imp 369 387
imp 388 6
imp 389 6
imp 136 390
imp 391 6
imp 392 6
all 393
imp 394 6
imp 395 6
all 396
imp 397 6
* 283 254
= 399 20
imp 400 6
imp 282 401
imp 402 6
imp 403 6
imp 398 404
imp 405 6
imp 406 6
imp 362 407
imp 408 6
imp 409 6
imp 327 410
imp 411 6
imp 412 6
all 413
imp 414 6
imp 415 6
all 416
imp 417 6
imp 418 6
all 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 324 424
imp 425 6
imp 319 426
imp 427 6
= 59 97
imp 429 6
all 430
imp 431 6
* 13 120
s 433
+ 434 2
= 435 163
imp 436 6
all 437
imp 438 6
+ 168 433
= 0 440
imp 441 6
all 442
imp 443 6
imp 444 6
imp 439 445
imp 446 6
imp 157 447
imp 432 448
all 449
all 450
s 211
* 452 13
s 453
= 3 454
imp 455 6
all 456
imp 457 6
* 2 454
+ 459 0
= 20 460
imp 461 6
all 462
imp 463 6
imp 464 6
imp 458 465
imp 466 6
imp 467 6
imp 451 468
imp 469 6
imp 470 6
imp 136 471
imp 472 6
imp 473 6
all 474
imp 475 6
imp 476 6
all 477
imp 478 6
s 87
* 480 120
s 481
= 51 482
imp 483 6
all 484
imp 485 6
v n23
* 2 482
+ 488 13
= 487 489
imp 490 6
all 491
imp 492 6
imp 493 6
imp 486 494
imp 495 6
* 60 20
* 497 13
* 498 2
= 4 499
imp 500 6
imp 496 501
imp 502 6
imp 503 6
imp 479 504
imp 505 6
imp 506 6
imp 428 507
imp 508 6
imp 509 6
imp 313 510
imp 511 6
imp 512 6
imp 110 513
imp 514 6
imp 515 6
all 516
imp 517 6
imp 518 6
all 519
imp 520 6
imp 521 6
all 522
imp 523 6
imp 524 6
all 525
imp 526 6
imp 527 6
all 528
imp 529 6
imp 86 530
imp 86 6
= 2 10
imp 532 533
imp 534 6
imp 531 535
imp 536 6
+ 20 13
s 538
+ 539 2
s 61
* 541 0
s 542
= 540 543
imp 544 6
all 545
imp 546 6
* 2 543
+ 548 538
= 4 549
imp 550 6
all 551
imp 552 6
imp 553 6
imp 547 554
imp 555 6
imp 556 6
imp 537 557
imp 558 6
imp 559 6
imp 76 560
imp 561 6
imp 562 6
all 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 57 568
all 569
imp 570 6
imp 49 571
imp 572 6
imp 573 6
imp 29 574
imp 575 6
imp 576 6
all 577
imp 578 6
imp 579 6
all 580
imp 581 6
= 3 36
imp 583 6
all 584
imp 585 6
+ 41 0
= 20 587
imp 588 6
all 589
imp 590 6
imp 591 6
imp 586 592
imp 593 6
* 480 370
s 595
= 51 596
imp 597 6
all 598
imp 599 6
v n21
* 2 596
+ 602 13
= 601 603
imp 604 6
all 605
imp 606 6
imp 607 6
imp 600 608
imp 609 6
imp 610 501
imp 611 6
imp 612 6
imp 479 613
imp 614 6
imp 615 6
imp 428 616
imp 617 6
imp 618 6
imp 313 619
imp 620 6
imp 621 6
imp 110 622
imp 623 6
imp 624 6
all 625
imp 626 6
imp 627 6
all 628
imp 629 6
imp 630 6
all 631
imp 632 6
imp 633 6
all 634
imp 635 6
imp 636 6
all 637
imp 638 6
imp 86 639
imp 640 535
imp 641 6
imp 642 557
imp 643 6
imp 644 6
imp 76 645
imp 646 6
imp 647 6
all 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 57 653
all 654
imp 655 6
imp 594 656
imp 657 6
imp 658 6
imp 29 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
= 60 87
* 480 254
* 669 4
= 2 670
imp 668 671
imp 668 6
imp 673 533
imp 674 6
imp 672 675
imp 676 6
+ 13 2
= 20 678
imp 677 679
imp 667 680
imp 582 681
imp 9 682
all 683
all 684
all 685
all 686
= 31 257
imp 688 6
all 689
imp 690 6
+ 262 4
= 20 692
imp 693 6
all 694
imp 695 6
imp 696 6
imp 691 697
imp 698 6
= 51 95
imp 700 6
all 701
imp 702 6
v n15
s 704
s 705
* 706 13
s 707
= 253 708
imp 709 6
all 710
imp 711 6
* 2 708
+ 713 60
= 20 714
imp 715 6
all 716
imp 717 6
imp 718 6
imp 712 719
imp 720 6
= 51 452
imp 722 6
all 723
imp 724 6
+ 60 87
s 726
+ 727 2
= 728 98
imp 729 6
all 730
imp 731 6
s 487
= 88 733
imp 734 6
all 735
imp 736 6
= 96 121
imp 737 738
+ 733 2
= 740 87
imp 741 6
all 742
imp 743 6
imp 744 106
imp 745 6
imp 739 746
imp 747 6
s 733
+ 749 2
= 750 87
imp 751 6
all 752
imp 753 6
imp 754 117
v n26
s 756
= 119 757
v n31
s 759
= 59 760
imp 761 6
all 762
imp 763 6
imp 764 177
all 765
all 766
v n29
s 768
s 769
* 770 13
s 771
= 31 772
imp 773 6
all 774
imp 775 6
* 2 772
+ 777 4
= 20 778
imp 779 6
all 780
imp 781 6
imp 782 6
imp 776 783
imp 784 6
imp 785 6
imp 767 786
imp 787 6
imp 788 6
imp 136 789
imp 790 6
imp 791 6
all 792
imp 793 6
imp 794 6
all 795
imp 796 6
imp 797 292
imp 798 6
imp 799 6
imp 758 800
imp 801 6
imp 802 6
all 803
imp 804 6
imp 805 6
all 806
imp 807 6
imp 808 6
all 809
imp 810 6
imp 811 6
all 812
imp 813 6
imp 737 814
imp 815 6
imp 755 816
imp 817 6
= 31 328
imp 819 6
all 820
imp 821 6
imp 822 318
+ 328 2
= 824 4
imp 825 6
all 826
imp 827 6
+ 211 60
= 829 87
= 59 601
imp 831 6
all 832
imp 833 6
imp 834 177
all 835
all 836
* 90 13
s 838
= 3 839
imp 840 6
all 841
imp 842 6
* 2 839
+ 844 0
= 20 845
imp 846 6
all 847
imp 848 6
imp 849 6
imp 843 850
imp 851 6
imp 852 6
imp 837 853
imp 854 6
imp 855 6
imp 136 856
imp 857 6
imp 858 6
all 859
imp 860 6
imp 861 6
all 862
imp 863 6
imp 864 404
imp 865 6
imp 866 6
imp 362 867
imp 868 6
imp 869 6
imp 830 870
imp 871 6
imp 872 6
all 873
imp 874 6
imp 875 6
all 876
imp 877 6
imp 878 6
all 879
imp 880 6
imp 881 6
all 882
imp 883 6
imp 828 884
imp 885 6
imp 823 886
imp 887 6
= 59 325
imp 889 6
all 890
imp 891 6
* 13 756
s 893
+ 894 2
= 895 163
imp 896 6
all 897
imp 898 6
+ 168 893
= 0 900
imp 901 6
all 902
imp 903 6
imp 904 6
imp 899 905
imp 906 6
imp 157 907
imp 892 908
all 909
all 910
* 705 13
s 912
= 3 913
imp 914 6
all 915
imp 916 6
* 2 913
+ 918 0
= 20 919
imp 920 6
all 921
imp 922 6
imp 923 6
imp 917 924
imp 925 6
imp 926 6
imp 911 927
imp 928 6
imp 929 6
imp 136 930
imp 931 6
imp 932 6
all 933
imp 934 6
imp 935 6
all 936
imp 937 6
* 480 756
s 939
= 51 940
imp 941 6
all 942
imp 943 6
* 2 940
+ 945 13
= 137 946
imp 947 6
all 948
imp 949 6
imp 950 6
imp 944 951
imp 952 6
imp 953 501
imp 954 6
imp 955 6
imp 938 956
imp 957 6
imp 958 6
imp 888 959
imp 960 6
imp 961 6
imp 818 962
imp 963 6
imp 964 6
imp 748 965
imp 966 6
imp 967 6
all 968
imp 969 6
imp 970 6
all 971
imp 972 6
imp 973 6
all 974
imp 975 6
imp 976 6
all 977
imp 978 6
imp 979 6
all 980
imp 981 6
imp 732 982
imp 732 6
imp 984 533
imp 985 6
imp 983 986
imp 987 6
imp 988 557
imp 989 6
imp 990 6
imp 76 991
imp 992 6
imp 993 6
all 994
imp 995 6
imp 996 6
all 997
imp 998 6
imp 725 999
all 1000
imp 1001 6
imp 721 1002
imp 1003 6
imp 1004 6
imp 29 1005
imp 1006 6
imp 1007 6
all 1008
imp 1009 6
imp 1010 6
all 1011
imp 1012 6
imp 1013 557
imp 1014 6
imp 1015 6
imp 76 1016
imp 1017 6
imp 1018 6
all 1019
imp 1020 6
imp 1021 6
all 1022
imp 1023 6
imp 703 1024
all 1025
imp 1026 6
imp 699 1027
imp 1028 6
imp 1029 6
imp 29 1030
imp 1031 6
imp 1032 6
all 1033
imp 1034 6
imp 1035 6
all 1036
imp 1037 6
= 3 257
imp 1039 6
all 1040
imp 1041 6
+ 262 0
= 20 1043
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
imp 1042 1048
imp 1049 6
v n24
* 480 1051
s 1052
= 51 1053
imp 1054 6
all 1055
imp 1056 6
* 2 1053
+ 1058 13
= 181 1059
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
imp 1057 1064
imp 1065 6
imp 1066 501
imp 1067 6
imp 1068 6
imp 938 1069
imp 1070 6
imp 1071 6
imp 888 1072
imp 1073 6
imp 1074 6
imp 818 1075
imp 1076 6
imp 1077 6
imp 748 1078
imp 1079 6
imp 1080 6
all 1081
imp 1082 6
imp 1083 6
all 1084
imp 1085 6
imp 1086 6
all 1087
imp 1088 6
imp 1089 6
all 1090
imp 1091 6
imp 1092 6
all 1093
imp 1094 6
imp 732 1095
imp 1096 986
imp 1097 6
imp 1098 557
imp 1099 6
imp 1100 6
imp 76 1101
imp 1102 6
imp 1103 6
all 1104
imp 1105 6
imp 1106 6
all 1107
imp 1108 6
imp 725 1109
all 1110
imp 1111 6
imp 721 1112
imp 1113 6
imp 1114 6
imp 29 1115
imp 1116 6
imp 1117 6
all 1118
imp 1119 6
imp 1120 6
all 1121
imp 1122 6
imp 1123 557
imp 1124 6
imp 1125 6
imp 76 1126
imp 1127 6
imp 1128 6
all 1129
imp 1130 6
imp 1131 6
all 1132
imp 1133 6
imp 703 1134
all 1135
imp 1136 6
imp 1050 1137
imp 1138 6
imp 1139 6
imp 29 1140
imp 1141 6
imp 1142 6
all 1143
imp 1144 6
imp 1145 6
all 1146
imp 1147 6
= 20 52
v n10
* 53 1150
* 1151 77
= 2 1152
imp 1149 1153
imp 1149 6
imp 1155 533
imp 1156 6
imp 1154 1157
imp 1158 6
imp 1159 557
imp 1160 6
imp 1161 6
imp 76 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 703 1170
all 1171
imp 1172 6
imp 270 1173
imp 1174 6
imp 1175 6
imp 29 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
imp 1184 679
imp 1148 1185
imp 1038 1186
all 1187
all 1188
all 1189
imp 687 1190
all 1191
all 1192
all 1193
all 1194
all 1195
all 1196
all 1197
all 1198
all 1199"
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
v n9
s 350
* 351 5
s 352
= 333 353
imp 354 76
all 355
imp 356 76
* 1 353
+ 358 99
= 17 359
imp 360 76
all 361
imp 362 76
imp 363 76
imp 357 364
imp 365 76
v n10
= 7 367
imp 368 76
all 369
imp 370 76
v n8
+ 99 372
s 373
+ 374 1
v n14
= 375 376
imp 377 76
all 378
imp 379 76
+ 372 1
v n19
= 381 382
imp 383 76
all 384
imp 385 76
v n7
+ 387 114
v n18
= 388 389
imp 386 390
+ 382 1
= 392 372
imp 393 76
all 394
imp 395 76
= 114 0
imp 396 397
imp 398 76
imp 391 399
imp 400 76
s 382
+ 402 1
= 403 372
imp 404 76
all 405
imp 406 76
= 99 0
imp 407 408
v n11
+ 410 99
v n22
= 411 412
s 316
+ 414 1
= 415 319
imp 416 76
all 417
imp 418 76
+ 324 316
= 17 420
imp 421 76
all 422
imp 423 76
imp 424 76
imp 419 425
imp 426 76
v n27
= 147 428
imp 429 76
all 430
imp 431 76
* 146 5
s 433
+ 434 1
s 146
* 436 99
s 437
= 435 438
imp 439 76
all 440
imp 441 76
* 1 438
+ 443 433
= 114 444
imp 445 76
all 446
imp 447 76
imp 448 76
imp 442 449
imp 450 76
imp 267 451
imp 432 452
all 453
all 454
+ 201 1
v n25
s 457
* 458 5
s 459
= 456 460
imp 461 76
all 462
imp 463 76
* 1 460
+ 465 200
= 17 466
imp 467 76
all 468
imp 469 76
imp 470 76
imp 464 471
imp 472 76
imp 473 76
imp 455 474
imp 475 76
imp 476 76
imp 427 477
imp 478 76
imp 479 76
all 480
imp 481 76
imp 482 76
all 483
imp 484 76
v n16
= 147 486
imp 487 76
all 488
imp 489 76
imp 490 452
all 491
all 492
s 376
* 494 5
s 495
= 199 496
imp 497 76
all 498
imp 499 76
* 1 496
+ 501 114
= 17 502
imp 503 76
all 504
imp 505 76
imp 506 76
imp 500 507
imp 508 76
imp 509 76
imp 493 510
imp 511 76
imp 512 76
imp 427 513
imp 514 76
imp 515 76
all 516
imp 517 76
imp 518 76
all 519
imp 520 76
= 147 372
imp 522 76
all 523
imp 524 76
imp 525 452
all 526
all 527
v n6
s 529
* 530 5
s 531
= 333 532
imp 533 76
all 534
imp 535 76
* 1 532
+ 537 99
= 17 538
imp 539 76
all 540
imp 541 76
imp 542 76
imp 536 543
imp 544 76
imp 545 76
imp 528 546
imp 547 76
imp 548 76
imp 427 549
imp 550 76
imp 551 76
all 552
imp 553 76
imp 554 76
all 555
imp 556 76
* 52 387
= 558 17
imp 559 76
imp 557 560
imp 561 76
imp 562 76
imp 521 563
imp 564 76
imp 565 76
imp 485 566
imp 567 76
imp 568 76
imp 413 569
imp 570 76
imp 571 76
all 572
imp 573 76
imp 574 76
all 575
imp 576 76
imp 577 76
all 578
imp 579 76
imp 580 76
all 581
imp 582 76
imp 386 583
imp 584 76
imp 409 585
imp 586 76
v n13
= 456 588
imp 589 76
all 590
imp 591 76
= 17 0
imp 592 593
+ 588 1
= 595 200
imp 596 76
all 597
imp 598 76
+ 486 99
= 600 372
= 147 588
imp 602 76
all 603
imp 604 76
imp 605 452
all 606
all 607
s 410
* 609 5
s 610
= 456 611
imp 612 76
all 613
imp 614 76
* 1 611
+ 616 200
= 17 617
imp 618 76
all 619
imp 620 76
imp 621 76
imp 615 622
imp 623 76
imp 624 76
imp 608 625
imp 626 76
imp 627 76
imp 427 628
imp 629 76
imp 630 76
all 631
imp 632 76
imp 633 76
all 634
imp 635 76
v n21
= 147 637
imp 638 76
all 639
imp 640 76
imp 641 452
all 642
all 643
* 402 5
s 645
= 199 646
imp 647 76
all 648
imp 649 76
* 1 646
+ 651 114
= 17 652
imp 653 76
all 654
imp 655 76
imp 656 76
imp 650 657
imp 658 76
imp 659 76
imp 644 660
imp 661 76
imp 662 76
imp 427 663
imp 664 76
imp 665 76
all 666
imp 667 76
imp 668 76
all 669
imp 670 76
* 52 529
= 672 17
imp 673 76
imp 557 674
imp 675 76
imp 676 76
imp 671 677
imp 678 76
imp 679 76
imp 636 680
imp 681 76
imp 682 76
imp 601 683
imp 684 76
imp 685 76
all 686
imp 687 76
imp 688 76
all 689
imp 690 76
imp 691 76
all 692
imp 693 76
imp 694 76
all 695
imp 696 76
imp 599 697
imp 698 76
imp 594 699
imp 700 76
v n17
= 147 702
imp 703 76
all 704
imp 705 76
* 5 412
s 707
+ 708 1
= 709 438
imp 710 76
all 711
imp 712 76
+ 443 707
= 114 714
imp 715 76
all 716
imp 717 76
imp 718 76
imp 713 719
imp 720 76
imp 267 721
imp 706 722
all 723
all 724
v n15
s 726
* 727 5
s 728
= 199 729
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
imp 742 76
imp 725 743
imp 744 76
imp 745 76
imp 427 746
imp 747 76
imp 748 76
all 749
imp 750 76
imp 751 76
all 752
imp 753 76
s 372
v n20
* 755 756
s 757
= 7 758
imp 759 76
all 760
imp 761 76
* 1 758
+ 763 5
= 637 764
imp 765 76
all 766
imp 767 76
imp 768 76
imp 762 769
imp 770 76
* 99 17
* 772 5
* 773 1
= 200 774
imp 775 76
imp 771 776
imp 777 76
imp 778 76
imp 754 779
imp 780 76
imp 781 76
imp 701 782
imp 783 76
imp 784 76
imp 587 785
imp 786 76
imp 787 76
imp 401 788
imp 789 76
imp 790 76
all 791
imp 792 76
imp 793 76
all 794
imp 795 76
imp 796 76
all 797
imp 798 76
imp 799 76
all 800
imp 801 76
imp 802 76
all 803
imp 804 76
imp 380 805
imp 380 76
imp 807 161
imp 808 76
imp 806 809
imp 810 76
s 18
+ 812 1
s 221
* 814 114
s 815
= 813 816
imp 817 76
all 818
imp 819 76
* 1 816
+ 821 18
= 200 822
imp 823 76
all 824
imp 825 76
imp 826 76
imp 820 827
imp 828 76
imp 829 76
imp 811 830
imp 831 76
imp 832 76
imp 296 833
imp 834 76
imp 835 76
all 836
imp 837 76
imp 838 76
all 839
imp 840 76
imp 371 841
all 842
imp 843 76
imp 366 844
imp 845 76
imp 846 76
imp 332 847
imp 848 76
imp 849 76
all 850
imp 851 76
imp 852 76
all 853
imp 854 76
imp 855 830
imp 856 76
imp 857 76
imp 296 858
imp 859 76
imp 860 76
all 861
imp 862 76
imp 863 76
all 864
imp 865 76
imp 349 866
all 867
imp 868 76
imp 345 869
imp 870 76
imp 871 76
imp 332 872
imp 873 76
imp 874 76
all 875
imp 876 76
imp 877 76
all 878
imp 879 76
imp 880 161
all 881
all 882
all 883
all 884
all 885
all 886
= 17 387
= 1 529
imp 888 889
imp 888 76
imp 891 161
imp 892 76
imp 890 893
imp 894 76
imp 895 830
imp 896 76
imp 897 76
imp 296 898
imp 899 76
imp 900 76
all 901
imp 902 76
imp 903 76
all 904
imp 905 76
imp 349 906
all 907
imp 908 76
imp 345 909
imp 910 76
imp 911 76
imp 332 912
imp 913 76
imp 914 76
all 915
imp 916 76
imp 917 76
all 918
imp 919 76
imp 920 161
all 921
all 922
all 923
s 198
* 925 5
s 926
= 333 927
imp 928 76
all 929
imp 930 76
* 1 927
+ 932 99
= 17 933
imp 934 76
all 935
imp 936 76
imp 937 76
imp 931 938
imp 939 76
= 7 201
imp 941 76
all 942
imp 943 76
s 367
* 945 5
s 946
= 333 947
imp 948 76
all 949
imp 950 76
* 1 947
+ 952 99
= 17 953
imp 954 76
all 955
imp 956 76
imp 957 76
imp 951 958
imp 959 76
= 7 410
imp 961 76
all 962
imp 963 76
= 375 726
imp 965 76
all 966
imp 967 76
= 381 756
imp 969 76
all 970
imp 971 76
= 388 382
imp 972 973
+ 756 1
= 975 372
imp 976 76
all 977
imp 978 76
imp 979 397
imp 980 76
imp 974 981
imp 982 76
s 756
+ 984 1
= 985 372
imp 986 76
all 987
imp 988 76
imp 989 408
v n23
= 411 991
v n28
= 147 993
imp 994 76
all 995
imp 996 76
imp 997 452
all 998
all 999
v n26
s 1001
* 1002 5
s 1003
= 456 1004
imp 1005 76
all 1006
imp 1007 76
* 1 1004
+ 1009 200
= 17 1010
imp 1011 76
all 1012
imp 1013 76
imp 1014 76
imp 1008 1015
imp 1016 76
imp 1017 76
imp 1000 1018
imp 1019 76
imp 1020 76
imp 427 1021
imp 1022 76
imp 1023 76
all 1024
imp 1025 76
imp 1026 76
all 1027
imp 1028 76
imp 1029 566
imp 1030 76
imp 1031 76
imp 992 1032
imp 1033 76
imp 1034 76
all 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
imp 1040 76
all 1041
imp 1042 76
imp 1043 76
all 1044
imp 1045 76
imp 972 1046
imp 1047 76
imp 990 1048
imp 1049 76
* 5 991
s 1051
+ 1052 1
= 1053 438
imp 1054 76
all 1055
imp 1056 76
+ 443 1051
= 114 1058
imp 1059 76
all 1060
imp 1061 76
imp 1062 76
imp 1057 1063
imp 1064 76
imp 267 1065
imp 706 1066
all 1067
all 1068
imp 1069 743
imp 1070 76
imp 1071 76
imp 427 1072
imp 1073 76
imp 1074 76
all 1075
imp 1076 76
imp 1077 76
all 1078
imp 1079 76
* 755 637
s 1081
= 7 1082
imp 1083 76
all 1084
imp 1085 76
* 1 1082
+ 1087 5
= 412 1088
imp 1089 76
all 1090
imp 1091 76
imp 1092 76
imp 1086 1093
imp 1094 76
imp 1095 776
imp 1096 76
imp 1097 76
imp 1080 1098
imp 1099 76
imp 1100 76
imp 701 1101
imp 1102 76
imp 1103 76
imp 1050 1104
imp 1105 76
imp 1106 76
imp 983 1107
imp 1108 76
imp 1109 76
all 1110
imp 1111 76
imp 1112 76
all 1113
imp 1114 76
imp 1115 76
all 1116
imp 1117 76
imp 1118 76
all 1119
imp 1120 76
imp 1121 76
all 1122
imp 1123 76
imp 968 1124
imp 968 76
imp 1126 161
imp 1127 76
imp 1125 1128
imp 1129 76
imp 1130 830
imp 1131 76
imp 1132 76
imp 296 1133
imp 1134 76
imp 1135 76
all 1136
imp 1137 76
imp 1138 76
all 1139
imp 1140 76
imp 964 1141
all 1142
imp 1143 76
imp 960 1144
imp 1145 76
imp 1146 76
imp 332 1147
imp 1148 76
imp 1149 76
all 1150
imp 1151 76
imp 1152 76
all 1153
imp 1154 76
imp 1155 830
imp 1156 76
imp 1157 76
imp 296 1158
imp 1159 76
imp 1160 76
all 1161
imp 1162 76
imp 1163 76
all 1164
imp 1165 76
imp 944 1166
all 1167
imp 1168 76
imp 940 1169
imp 1170 76
imp 1171 76
imp 332 1172
imp 1173 76
imp 1174 76
all 1175
imp 1176 76
imp 1177 76
all 1178
imp 1179 76
= 199 532
imp 1181 76
all 1182
imp 1183 76
+ 537 114
= 17 1185
imp 1186 76
all 1187
imp 1188 76
imp 1189 76
imp 1184 1190
imp 1191 76
= 7 387
imp 1193 76
all 1194
imp 1195 76
v n12
s 1197
* 1198 5
s 1199
= 333 1200
imp 1201 76
all 1202
imp 1203 76
* 1 1200
+ 1205 99
= 17 1206
imp 1207 76
all 1208
imp 1209 76
imp 1210 76
imp 1204 1211
imp 1212 76
= 7 588
imp 1214 76
all 1215
imp 1216 76
= 375 702
imp 1218 76
all 1219
imp 1220 76
= 381 412
imp 1222 76
all 1223
imp 1224 76
= 388 637
imp 1225 1226
+ 412 1
= 1228 372
imp 1229 76
all 1230
imp 1231 76
imp 1232 397
imp 1233 76
imp 1227 1234
imp 1235 76
s 412
+ 1237 1
= 1238 372
imp 1239 76
all 1240
imp 1241 76
imp 1242 408
= 411 457
v n30
= 147 1245
imp 1246 76
all 1247
imp 1248 76
imp 1249 452
all 1250
all 1251
s 993
* 1253 5
s 1254
= 456 1255
imp 1256 76
all 1257
imp 1258 76
* 1 1255
+ 1260 200
= 17 1261
imp 1262 76
all 1263
imp 1264 76
imp 1265 76
imp 1259 1266
imp 1267 76
imp 1268 76
imp 1252 1269
imp 1270 76
imp 1271 76
imp 427 1272
imp 1273 76
imp 1274 76
all 1275
imp 1276 76
imp 1277 76
all 1278
imp 1279 76
imp 1280 566
imp 1281 76
imp 1282 76
imp 1244 1283
imp 1284 76
imp 1285 76
all 1286
imp 1287 76
imp 1288 76
all 1289
imp 1290 76
imp 1291 76
all 1292
imp 1293 76
imp 1294 76
all 1295
imp 1296 76
imp 1225 1297
imp 1298 76
imp 1243 1299
imp 1300 76
* 5 457
s 1302
+ 1303 1
= 1304 438
imp 1305 76
all 1306
imp 1307 76
+ 443 1302
= 114 1309
imp 1310 76
all 1311
imp 1312 76
imp 1313 76
imp 1308 1314
imp 1315 76
imp 267 1316
imp 706 1317
all 1318
all 1319
imp 1320 743
imp 1321 76
imp 1322 76
imp 427 1323
imp 1324 76
imp 1325 76
all 1326
imp 1327 76
imp 1328 76
all 1329
imp 1330 76
* 755 991
s 1332
= 7 1333
imp 1334 76
all 1335
imp 1336 76
v n24
* 1 1333
+ 1339 5
= 1338 1340
imp 1341 76
all 1342
imp 1343 76
imp 1344 76
imp 1337 1345
imp 1346 76
imp 1347 776
imp 1348 76
imp 1349 76
imp 1331 1350
imp 1351 76
imp 1352 76
imp 701 1353
imp 1354 76
imp 1355 76
imp 1301 1356
imp 1357 76
imp 1358 76
imp 1236 1359
imp 1360 76
imp 1361 76
all 1362
imp 1363 76
imp 1364 76
all 1365
imp 1366 76
imp 1367 76
all 1368
imp 1369 76
imp 1370 76
all 1371
imp 1372 76
imp 1373 76
all 1374
imp 1375 76
imp 1221 1376
imp 1221 76
imp 1378 161
imp 1379 76
imp 1377 1380
imp 1381 76
imp 1382 830
imp 1383 76
imp 1384 76
imp 296 1385
imp 1386 76
imp 1387 76
all 1388
imp 1389 76
imp 1390 76
all 1391
imp 1392 76
imp 1217 1393
all 1394
imp 1395 76
imp 1213 1396
imp 1397 76
imp 1398 76
imp 332 1399
imp 1400 76
imp 1401 76
all 1402
imp 1403 76
imp 1404 76
all 1405
imp 1406 76
imp 1407 830
imp 1408 76
imp 1409 76
imp 296 1410
imp 1411 76
imp 1412 76
all 1413
imp 1414 76
imp 1415 76
all 1416
imp 1417 76
imp 1196 1418
all 1419
imp 1420 76
imp 1192 1421
imp 1422 76
imp 1423 76
imp 332 1424
imp 1425 76
imp 1426 76
all 1427
imp 1428 76
imp 1429 76
all 1430
imp 1431 76
s 387
* 1433 5
s 1434
= 333 1435
imp 1436 76
all 1437
imp 1438 76
* 1 1435
+ 1440 99
= 17 1441
imp 1442 76
all 1443
imp 1444 76
imp 1445 76
imp 1439 1446
imp 1447 76
= 7 372
imp 1449 76
all 1450
imp 1451 76
+ 99 350
s 1453
+ 1454 1
= 1455 1197
imp 1456 76
all 1457
imp 1458 76
= 381 702
imp 1460 76
all 1461
imp 1462 76
= 388 486
imp 1463 1464
+ 702 1
= 1466 372
imp 1467 76
all 1468
imp 1469 76
imp 1470 397
imp 1471 76
imp 1465 1472
imp 1473 76
s 702
+ 1475 1
= 1476 372
imp 1477 76
all 1478
imp 1479 76
imp 1480 408
= 411 756
= 147 457
imp 1483 76
all 1484
imp 1485 76
imp 1486 452
all 1487
all 1488
s 991
* 1490 5
s 1491
= 456 1492
imp 1493 76
all 1494
imp 1495 76
* 1 1492
+ 1497 200
= 17 1498
imp 1499 76
all 1500
imp 1501 76
imp 1502 76
imp 1496 1503
imp 1504 76
imp 1505 76
imp 1489 1506
imp 1507 76
imp 1508 76
imp 427 1509
imp 1510 76
imp 1511 76
all 1512
imp 1513 76
imp 1514 76
all 1515
imp 1516 76
imp 1517 566
imp 1518 76
imp 1519 76
imp 1482 1520
imp 1521 76
imp 1522 76
all 1523
imp 1524 76
imp 1525 76
all 1526
imp 1527 76
imp 1528 76
all 1529
imp 1530 76
imp 1531 76
all 1532
imp 1533 76
imp 1463 1534
imp 1535 76
imp 1481 1536
imp 1537 76
= 456 376
imp 1539 76
all 1540
imp 1541 76
imp 1542 593
+ 376 1
= 1544 200
imp 1545 76
all 1546
imp 1547 76
+ 702 99
= 1549 372
= 147 412
imp 1551 76
all 1552
imp 1553 76
imp 1554 452
all 1555
all 1556
* 984 5
s 1558
= 199 1559
imp 1560 76
all 1561
imp 1562 76
* 1 1559
+ 1564 114
= 17 1565
imp 1566 76
all 1567
imp 1568 76
imp 1569 76
imp 1563 1570
imp 1571 76
imp 1572 76
imp 1557 1573
imp 1574 76
imp 1575 76
imp 427 1576
imp 1577 76
imp 1578 76
all 1579
imp 1580 76
imp 1581 76
all 1582
imp 1583 76
imp 1584 677
imp 1585 76
imp 1586 76
imp 636 1587
imp 1588 76
imp 1589 76
imp 1550 1590
imp 1591 76
imp 1592 76
all 1593
imp 1594 76
imp 1595 76
all 1596
imp 1597 76
imp 1598 76
all 1599
imp 1600 76
imp 1601 76
all 1602
imp 1603 76
imp 1548 1604
imp 1605 76
imp 1543 1606
imp 1607 76
= 147 389
imp 1609 76
all 1610
imp 1611 76
* 5 756
s 1613
+ 1614 1
= 1615 438
imp 1616 76
all 1617
imp 1618 76
+ 443 1613
= 114 1620
imp 1621 76
all 1622
imp 1623 76
imp 1624 76
imp 1619 1625
imp 1626 76
imp 267 1627
imp 1612 1628
all 1629
all 1630
s 486
* 1632 5
s 1633
= 199 1634
imp 1635 76
all 1636
imp 1637 76
* 1 1634
+ 1639 114
= 17 1640
imp 1641 76
all 1642
imp 1643 76
imp 1644 76
imp 1638 1645
imp 1646 76
imp 1647 76
imp 1631 1648
imp 1649 76
imp 1650 76
imp 427 1651
imp 1652 76
imp 1653 76
all 1654
imp 1655 76
imp 1656 76
all 1657
imp 1658 76
* 755 389
s 1660
= 7 1661
imp 1662 76
all 1663
imp 1664 76
* 1 1661
+ 1666 5
= 382 1667
imp 1668 76
all 1669
imp 1670 76
imp 1671 76
imp 1665 1672
imp 1673 76
imp 1674 776
imp 1675 76
imp 1676 76
imp 1659 1677
imp 1678 76
imp 1679 76
imp 1608 1680
imp 1681 76
imp 1682 76
imp 1538 1683
imp 1684 76
imp 1685 76
imp 1474 1686
imp 1687 76
imp 1688 76
all 1689
imp 1690 76
imp 1691 76
all 1692
imp 1693 76
imp 1694 76
all 1695
imp 1696 76
imp 1697 76
all 1698
imp 1699 76
imp 1700 76
all 1701
imp 1702 76
imp 1459 1703
imp 1459 76
imp 1705 161
imp 1706 76
imp 1704 1707
imp 1708 76
imp 1709 830
imp 1710 76
imp 1711 76
imp 296 1712
imp 1713 76
imp 1714 76
all 1715
imp 1716 76
imp 1717 76
all 1718
imp 1719 76
imp 1452 1720
all 1721
imp 1722 76
imp 1448 1723
imp 1724 76
imp 1725 76
imp 332 1726
imp 1727 76
imp 1728 76
all 1729
imp 1730 76
imp 1731 76
all 1732
imp 1733 76
= 17 8
imp 1735 76
imp 1734 1736
imp 1737 76
imp 1738 76
imp 1432 1739
imp 1740 76
imp 1741 76
all 1742
imp 1743 76
imp 1744 76
all 1745
imp 1746 76
imp 1180 1747
all 1748
all 1749
all 1750
all 1751
all 1752
all 1753
all 1754
= 17 372
= 1 387
imp 1756 1757
imp 1756 76
imp 1759 161
imp 1760 76
imp 1758 1761
imp 1762 76
imp 1763 830
imp 1764 76
imp 1765 76
imp 296 1766
imp 1767 76
imp 1768 76
all 1769
imp 1770 76
imp 1771 76
all 1772
imp 1773 76
imp 944 1774
all 1775
imp 1776 76
imp 940 1777
imp 1778 76
imp 1779 76
imp 332 1780
imp 1781 76
imp 1782 76
all 1783
imp 1784 76
imp 1785 76
all 1786
imp 1787 76
= 17 367
= 1 350
imp 1789 1790
imp 1789 76
imp 1792 161
imp 1793 76
imp 1791 1794
imp 1795 76
imp 1796 830
imp 1797 76
imp 1798 76
imp 296 1799
imp 1800 76
imp 1801 76
all 1802
imp 1803 76
imp 1804 76
all 1805
imp 1806 76
imp 1196 1807
all 1808
imp 1809 76
imp 1192 1810
imp 1811 76
imp 1812 76
imp 332 1813
imp 1814 76
imp 1815 76
all 1816
imp 1817 76
imp 1818 76
all 1819
imp 1820 76
= 99 200
= 1 114
imp 1822 1823
imp 1822 76
imp 1825 161
imp 1826 76
imp 1824 1827
imp 1828 76
imp 1829 1736
imp 1830 76
imp 1831 76
imp 1821 1832
imp 1833 76
imp 1834 76
all 1835
imp 1836 76
imp 1837 76
all 1838
imp 1839 76
imp 1788 1840
all 1841
all 1842
all 1843
all 1844
= 199 200
imp 1846 76
all 1847
imp 1848 76
s 609
* 1850 5
s 1851
= 456 1852
imp 1853 76
all 1854
imp 1855 76
* 1 1852
+ 1857 200
= 17 1858
imp 1859 76
all 1860
imp 1861 76
imp 1862 76
imp 1856 1863
imp 1864 76
= 7 1198
imp 1866 76
all 1867
imp 1868 76
= 1455 494
imp 1870 76
all 1871
imp 1872 76
= 381 402
imp 1874 76
all 1875
imp 1876 76
s 389
= 388 1878
imp 1877 1879
imp 407 397
imp 1881 76
imp 1880 1882
imp 1883 76
s 402
+ 1885 1
= 1886 372
imp 1887 76
all 1888
imp 1889 76
imp 1890 408
= 411 1237
s 428
= 147 1893
imp 1894 76
all 1895
imp 1896 76
imp 1897 452
all 1898
all 1899
s 458
* 1901 5
s 1902
= 456 1903
imp 1904 76
all 1905
imp 1906 76
* 1 1903
+ 1908 200
= 17 1909
imp 1910 76
all 1911
imp 1912 76
imp 1913 76
imp 1907 1914
imp 1915 76
imp 1916 76
imp 1900 1917
imp 1918 76
imp 1919 76
imp 427 1920
imp 1921 76
imp 1922 76
all 1923
imp 1924 76
imp 1925 76
all 1926
imp 1927 76
imp 1928 566
imp 1929 76
imp 1930 76
imp 1892 1931
imp 1932 76
imp 1933 76
all 1934
imp 1935 76
imp 1936 76
all 1937
imp 1938 76
imp 1939 76
all 1940
imp 1941 76
imp 1942 76
all 1943
imp 1944 76
imp 1877 1945
imp 1946 76
imp 1891 1947
imp 1948 76
imp 1612 722
all 1950
all 1951
imp 1952 1648
imp 1953 76
imp 1954 76
imp 427 1955
imp 1956 76
imp 1957 76
all 1958
imp 1959 76
imp 1960 76
all 1961
imp 1962 76
* 755 412
s 1964
= 7 1965
imp 1966 76
all 1967
imp 1968 76
* 1 1965
+ 1970 5
= 991 1971
imp 1972 76
all 1973
imp 1974 76
imp 1975 76
imp 1969 1976
imp 1977 76
imp 1978 776
imp 1979 76
imp 1980 76
imp 1963 1981
imp 1982 76
imp 1983 76
imp 1608 1984
imp 1985 76
imp 1986 76
imp 1949 1987
imp 1988 76
imp 1989 76
imp 1884 1990
imp 1991 76
imp 1992 76
all 1993
imp 1994 76
imp 1995 76
all 1996
imp 1997 76
imp 1998 76
all 1999
imp 2000 76
imp 2001 76
all 2002
imp 2003 76
imp 2004 76
all 2005
imp 2006 76
imp 1873 2007
imp 1873 76
imp 2009 161
imp 2010 76
imp 2008 2011
imp 2012 76
imp 2013 830
imp 2014 76
imp 2015 76
imp 296 2016
imp 2017 76
imp 2018 76
all 2019
imp 2020 76
imp 2021 76
all 2022
imp 2023 76
imp 1869 2024
all 2025
imp 2026 76
imp 1865 2027
imp 2028 76
imp 2029 76
imp 332 2030
imp 2031 76
imp 2032 76
all 2033
imp 2034 76
imp 2035 76
all 2036
imp 2037 76
= 199 1852
imp 2039 76
all 2040
imp 2041 76
+ 1857 114
= 17 2043
imp 2044 76
all 2045
imp 2046 76
imp 2047 76
imp 2042 2048
imp 2049 76
imp 1963 779
imp 2051 76
imp 2052 76
imp 1608 2053
imp 2054 76
imp 2055 76
imp 1949 2056
imp 2057 76
imp 2058 76
imp 1884 2059
imp 2060 76
imp 2061 76
all 2062
imp 2063 76
imp 2064 76
all 2065
imp 2066 76
imp 2067 76
all 2068
imp 2069 76
imp 2070 76
all 2071
imp 2072 76
imp 2073 76
all 2074
imp 2075 76
imp 1873 2076
imp 2077 2011
imp 2078 76
imp 2079 830
imp 2080 76
imp 2081 76
imp 296 2082
imp 2083 76
imp 2084 76
all 2085
imp 2086 76
imp 2087 76
all 2088
imp 2089 76
imp 1869 2090
all 2091
imp 2092 76
imp 2050 2093
imp 2094 76
imp 2095 76
imp 332 2096
imp 2097 76
imp 2098 76
all 2099
imp 2100 76
imp 2101 76
all 2102
imp 2103 76
= 99 372
* 755 529
* 2106 200
= 1 2107
imp 2105 2108
imp 2105 76
imp 2110 161
imp 2111 76
imp 2109 2112
imp 2113 76
imp 2114 1735
imp 2104 2115
imp 2038 2116
imp 1849 2117
all 2118
all 2119
all 2120
all 2121
= 456 532
imp 2123 76
all 2124
imp 2125 76
+ 537 200
= 17 2127
imp 2128 76
all 2129
imp 2130 76
imp 2131 76
imp 2126 2132
imp 2133 76
s 727
* 2135 5
s 2136
= 333 2137
imp 2138 76
all 2139
imp 2140 76
* 1 2137
+ 2142 99
= 17 2143
imp 2144 76
all 2145
imp 2146 76
imp 2147 76
imp 2141 2148
imp 2149 76
= 7 1632
imp 2151 76
all 2152
imp 2153 76
= 375 1878
imp 2155 76
all 2156
imp 2157 76
= 381 1490
imp 2159 76
all 2160
imp 2161 76
= 388 1237
imp 2162 2163
+ 1490 1
= 2165 372
imp 2166 76
all 2167
imp 2168 76
imp 2169 397
imp 2170 76
imp 2164 2171
imp 2172 76
s 1490
+ 2174 1
= 2175 372
imp 2176 76
all 2177
imp 2178 76
imp 2179 408
= 411 1002
v n31
s 2182
= 147 2183
imp 2184 76
all 2185
imp 2186 76
imp 2187 452
all 2188
all 2189
v n29
s 2191
s 2192
* 2193 5
s 2194
= 456 2195
imp 2196 76
all 2197
imp 2198 76
* 1 2195
+ 2200 200
= 17 2201
imp 2202 76
all 2203
imp 2204 76
imp 2205 76
imp 2199 2206
imp 2207 76
imp 2208 76
imp 2190 2209
imp 2210 76
imp 2211 76
imp 427 2212
imp 2213 76
imp 2214 76
all 2215
imp 2216 76
imp 2217 76
all 2218
imp 2219 76
imp 2220 566
imp 2221 76
imp 2222 76
imp 2181 2223
imp 2224 76
imp 2225 76
all 2226
imp 2227 76
imp 2228 76
all 2229
imp 2230 76
imp 2231 76
all 2232
imp 2233 76
imp 2234 76
all 2235
imp 2236 76
imp 2162 2237
imp 2238 76
imp 2180 2239
imp 2240 76
* 5 1001
s 2242
+ 2243 1
= 2244 438
imp 2245 76
all 2246
imp 2247 76
+ 443 2242
= 114 2249
imp 2250 76
all 2251
imp 2252 76
imp 2253 76
imp 2248 2254
imp 2255 76
imp 267 2256
imp 706 2257
all 2258
all 2259
imp 2260 743
imp 2261 76
imp 2262 76
imp 427 2263
imp 2264 76
imp 2265 76
all 2266
imp 2267 76
imp 2268 76
all 2269
imp 2270 76
* 755 1001
s 2272
= 7 2273
imp 2274 76
all 2275
imp 2276 76
* 1 2273
+ 2278 5
= 428 2279
imp 2280 76
all 2281
imp 2282 76
imp 2283 76
imp 2277 2284
imp 2285 76
imp 2286 776
imp 2287 76
imp 2288 76
imp 2271 2289
imp 2290 76
imp 2291 76
imp 701 2292
imp 2293 76
imp 2294 76
imp 2241 2295
imp 2296 76
imp 2297 76
imp 2173 2298
imp 2299 76
imp 2300 76
all 2301
imp 2302 76
imp 2303 76
all 2304
imp 2305 76
imp 2306 76
all 2307
imp 2308 76
imp 2309 76
all 2310
imp 2311 76
imp 2312 76
all 2313
imp 2314 76
imp 2158 2315
imp 2158 76
imp 2317 161
imp 2318 76
imp 2316 2319
imp 2320 76
imp 2321 830
imp 2322 76
imp 2323 76
imp 296 2324
imp 2325 76
imp 2326 76
all 2327
imp 2328 76
imp 2329 76
all 2330
imp 2331 76
imp 2154 2332
all 2333
imp 2334 76
imp 2150 2335
imp 2336 76
imp 2337 76
imp 332 2338
imp 2339 76
imp 2340 76
all 2341
imp 2342 76
imp 2343 76
all 2344
imp 2345 76
imp 2346 830
imp 2347 76
imp 2348 76
imp 296 2349
imp 2350 76
imp 2351 76
all 2352
imp 2353 76
imp 2354 76
all 2355
imp 2356 76
imp 1196 2357
all 2358
imp 2359 76
imp 2134 2360
imp 2361 76
imp 2362 76
imp 332 2363
imp 2364 76
imp 2365 76
all 2366
imp 2367 76
imp 2368 76
all 2369
imp 2370 76
* 755 1338
s 2372
= 7 2373
imp 2374 76
all 2375
imp 2376 76
* 1 2373
+ 2378 5
= 457 2379
imp 2380 76
all 2381
imp 2382 76
imp 2383 76
imp 2377 2384
imp 2385 76
imp 2386 776
imp 2387 76
imp 2388 76
imp 2271 2389
imp 2390 76
imp 2391 76
imp 701 2392
imp 2393 76
imp 2394 76
imp 2241 2395
imp 2396 76
imp 2397 76
imp 2173 2398
imp 2399 76
imp 2400 76
all 2401
imp 2402 76
imp 2403 76
all 2404
imp 2405 76
imp 2406 76
all 2407
imp 2408 76
imp 2409 76
all 2410
imp 2411 76
imp 2412 76
all 2413
imp 2414 76
imp 2158 2415
imp 2416 2319
imp 2417 76
imp 2418 830
imp 2419 76
imp 2420 76
imp 296 2421
imp 2422 76
imp 2423 76
all 2424
imp 2425 76
imp 2426 76
all 2427
imp 2428 76
imp 2154 2429
all 2430
imp 2431 76
imp 2150 2432
imp 2433 76
imp 2434 76
imp 332 2435
imp 2436 76
imp 2437 76
all 2438
imp 2439 76
imp 2440 76
all 2441
imp 2442 76
imp 2443 830
imp 2444 76
imp 2445 76
imp 296 2446
imp 2447 76
imp 2448 76
all 2449
imp 2450 76
imp 2451 76
all 2452
imp 2453 76
imp 1196 2454
all 2455
imp 2456 76
imp 1192 2457
imp 2458 76
imp 2459 76
imp 332 2460
imp 2461 76
imp 2462 76
all 2463
imp 2464 76
imp 2465 76
all 2466
imp 2467 76
= 17 1197
* 1198 367
* 2470 350
= 1 2471
imp 2469 2472
imp 2469 76
imp 2474 161
imp 2475 76
imp 2473 2476
imp 2477 76
imp 2478 830
imp 2479 76
imp 2480 76
imp 296 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
imp 2486 76
all 2487
imp 2488 76
imp 1196 2489
all 2490
imp 2491 76
imp 545 2492
imp 2493 76
imp 2494 76
imp 332 2495
imp 2496 76
imp 2497 76
all 2498
imp 2499 76
imp 2500 76
all 2501
imp 2502 76
imp 2503 1735
imp 2468 2504
imp 2371 2505
all 2506
all 2507
all 2508
imp 2122 2509
imp 205 2117
all 2511
all 2512
all 2513
all 2514
s 530
* 2516 5
s 2517
= 456 2518
imp 2519 76
all 2520
imp 2521 76
* 1 2518
+ 2523 200
= 17 2524
imp 2525 76
all 2526
imp 2527 76
imp 2528 76
imp 2522 2529
imp 2530 76
= 7 1433
imp 2532 76
all 2533
imp 2534 76
imp 2535 2357
all 2536
imp 2537 76
imp 2531 2538
imp 2539 76
imp 2540 76
imp 332 2541
imp 2542 76
imp 2543 76
all 2544
imp 2545 76
imp 2546 76
all 2547
imp 2548 76
= 199 2518
imp 2550 76
all 2551
imp 2552 76
+ 2523 114
= 17 2554
imp 2555 76
all 2556
imp 2557 76
imp 2558 76
imp 2553 2559
imp 2560 76
imp 2535 2454
all 2562
imp 2563 76
imp 2561 2564
imp 2565 76
imp 2566 76
imp 332 2567
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
imp 2572 76
all 2573
imp 2574 76
= 333 2518
imp 2576 76
all 2577
imp 2578 76
+ 2523 99
= 17 2580
imp 2581 76
all 2582
imp 2583 76
imp 2584 76
imp 2579 2585
imp 2586 76
imp 2535 2489
all 2588
imp 2589 76
imp 2587 2590
imp 2591 76
imp 2592 76
imp 332 2593
imp 2594 76
imp 2595 76
all 2596
imp 2597 76
imp 2598 76
all 2599
imp 2600 76
imp 2601 1735
imp 2575 2602
imp 2549 2603
all 2604
all 2605
all 2606
imp 2515 2607
imp 2510 2608
all 2609
= 199 0
imp 2611 76
all 2612
imp 2613 76
s 945
* 2615 5
s 2616
= 456 2617
imp 2618 76
all 2619
imp 2620 76
* 1 2617
+ 2622 200
= 17 2623
imp 2624 76
all 2625
imp 2626 76
imp 2627 76
imp 2621 2628
imp 2629 76
= 7 609
imp 2631 76
all 2632
imp 2633 76
s 588
= 1455 2635
imp 2636 76
all 2637
imp 2638 76
= 381 1878
imp 2640 76
all 2641
imp 2642 76
= 388 1475
imp 2643 2644
+ 1878 1
= 2646 372
imp 2647 76
all 2648
imp 2649 76
imp 2650 397
imp 2651 76
imp 2645 2652
imp 2653 76
s 1878
+ 2655 1
= 2656 372
imp 2657 76
all 2658
imp 2659 76
imp 2660 408
s 637
= 411 2662
= 147 1002
imp 2664 76
all 2665
imp 2666 76
imp 2667 452
all 2668
all 2669
s 1338
s 2671
* 2672 5
s 2673
= 456 2674
imp 2675 76
all 2676
imp 2677 76
* 1 2674
+ 2679 200
= 17 2680
imp 2681 76
all 2682
imp 2683 76
imp 2684 76
imp 2678 2685
imp 2686 76
imp 2687 76
imp 2670 2688
imp 2689 76
imp 2690 76
imp 427 2691
imp 2692 76
imp 2693 76
all 2694
imp 2695 76
imp 2696 76
all 2697
imp 2698 76
imp 2699 566
imp 2700 76
imp 2701 76
imp 2663 2702
imp 2703 76
imp 2704 76
all 2705
imp 2706 76
imp 2707 76
all 2708
imp 2709 76
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
all 2714
imp 2715 76
imp 2643 2716
imp 2717 76
imp 2661 2718
imp 2719 76
* 5 637
s 2721
+ 2722 1
= 2723 438
imp 2724 76
all 2725
imp 2726 76
+ 443 2721
= 114 2728
imp 2729 76
all 2730
imp 2731 76
imp 2732 76
imp 2727 2733
imp 2734 76
imp 267 2735
imp 1612 2736
all 2737
all 2738
imp 2739 1648
imp 2740 76
imp 2741 76
imp 427 2742
imp 2743 76
imp 2744 76
all 2745
imp 2746 76
imp 2747 76
all 2748
imp 2749 76
imp 2750 1098
imp 2751 76
imp 2752 76
imp 1608 2753
imp 2754 76
imp 2755 76
imp 2720 2756
imp 2757 76
imp 2758 76
imp 2654 2759
imp 2760 76
imp 2761 76
all 2762
imp 2763 76
imp 2764 76
all 2765
imp 2766 76
imp 2767 76
all 2768
imp 2769 76
imp 2770 76
all 2771
imp 2772 76
imp 2773 76
all 2774
imp 2775 76
imp 2639 2776
imp 2639 76
imp 2778 161
imp 2779 76
imp 2777 2780
imp 2781 76
imp 2782 830
imp 2783 76
imp 2784 76
imp 296 2785
imp 2786 76
imp 2787 76
all 2788
imp 2789 76
imp 2790 76
all 2791
imp 2792 76
imp 2634 2793
all 2794
imp 2795 76
imp 2630 2796
imp 2797 76
imp 2798 76
imp 332 2799
imp 2800 76
imp 2801 76
all 2802
imp 2803 76
imp 2804 76
all 2805
imp 2806 76
= 199 2617
imp 2808 76
all 2809
imp 2810 76
+ 2622 114
= 17 2812
imp 2813 76
all 2814
imp 2815 76
imp 2816 76
imp 2811 2817
imp 2818 76
* 755 382
s 2820
= 7 2821
imp 2822 76
all 2823
imp 2824 76
* 1 2821
+ 2826 5
= 756 2827
imp 2828 76
all 2829
imp 2830 76
imp 2831 76
imp 2825 2832
imp 2833 76
imp 2834 776
imp 2835 76
imp 2836 76
imp 2750 2837
imp 2838 76
imp 2839 76
imp 1608 2840
imp 2841 76
imp 2842 76
imp 2720 2843
imp 2844 76
imp 2845 76
imp 2654 2846
imp 2847 76
imp 2848 76
all 2849
imp 2850 76
imp 2851 76
all 2852
imp 2853 76
imp 2854 76
all 2855
imp 2856 76
imp 2857 76
all 2858
imp 2859 76
imp 2860 76
all 2861
imp 2862 76
imp 2639 2863
imp 2864 2780
imp 2865 76
imp 2866 830
imp 2867 76
imp 2868 76
imp 296 2869
imp 2870 76
imp 2871 76
all 2872
imp 2873 76
imp 2874 76
all 2875
imp 2876 76
imp 2634 2877
all 2878
imp 2879 76
imp 2819 2880
imp 2881 76
imp 2882 76
imp 332 2883
imp 2884 76
imp 2885 76
all 2886
imp 2887 76
imp 2888 76
all 2889
imp 2890 76
= 99 387
* 1433 200
* 2893 114
= 1 2894
imp 2892 2895
imp 2892 76
imp 2897 161
imp 2898 76
imp 2896 2899
imp 2900 76
imp 2901 1735
imp 2891 2902
imp 2807 2903
imp 2614 2904
all 2905
all 2906
all 2907
all 2908
= 456 319
imp 2910 76
all 2911
imp 2912 76
+ 324 200
= 17 2914
imp 2915 76
all 2916
imp 2917 76
imp 2918 76
imp 2913 2919
imp 2920 76
s 494
* 2922 5
s 2923
= 333 2924
imp 2925 76
all 2926
imp 2927 76
* 1 2924
+ 2929 99
= 17 2930
imp 2931 76
all 2932
imp 2933 76
imp 2934 76
imp 2928 2935
imp 2936 76
= 7 727
imp 2938 76
all 2939
imp 2940 76
= 375 1475
imp 2942 76
all 2943
imp 2944 76
= 381 1237
imp 2946 76
all 2947
imp 2948 76
= 388 2662
imp 2949 2950
imp 1242 397
imp 2952 76
imp 2951 2953
imp 2954 76
s 1237
+ 2956 1
= 2957 372
imp 2958 76
all 2959
imp 2960 76
imp 2961 408
= 411 458
s 1245
= 147 2964
imp 2965 76
all 2966
imp 2967 76
imp 2968 452
all 2969
all 2970
s 1253
* 2972 5
s 2973
= 456 2974
imp 2975 76
all 2976
imp 2977 76
* 1 2974
+ 2979 200
= 17 2980
imp 2981 76
all 2982
imp 2983 76
imp 2984 76
imp 2978 2985
imp 2986 76
imp 2987 76
imp 2971 2988
imp 2989 76
imp 2990 76
imp 427 2991
imp 2992 76
imp 2993 76
all 2994
imp 2995 76
imp 2996 76
all 2997
imp 2998 76
imp 2999 566
imp 3000 76
imp 3001 76
imp 2963 3002
imp 3003 76
imp 3004 76
all 3005
imp 3006 76
imp 3007 76
all 3008
imp 3009 76
imp 3010 76
all 3011
imp 3012 76
imp 3013 76
all 3014
imp 3015 76
imp 2949 3016
imp 3017 76
imp 2962 3018
imp 3019 76
* 755 457
s 3021
= 7 3022
imp 3023 76
all 3024
imp 3025 76
* 1 3022
+ 3027 5
= 1001 3028
imp 3029 76
all 3030
imp 3031 76
imp 3032 76
imp 3026 3033
imp 3034 76
imp 3035 776
imp 3036 76
imp 3037 76
imp 1331 3038
imp 3039 76
imp 3040 76
imp 701 3041
imp 3042 76
imp 3043 76
imp 3020 3044
imp 3045 76
imp 3046 76
imp 2955 3047
imp 3048 76
imp 3049 76
all 3050
imp 3051 76
imp 3052 76
all 3053
imp 3054 76
imp 3055 76
all 3056
imp 3057 76
imp 3058 76
all 3059
imp 3060 76
imp 3061 76
all 3062
imp 3063 76
imp 2945 3064
imp 2945 76
imp 3066 161
imp 3067 76
imp 3065 3068
imp 3069 76
imp 3070 830
imp 3071 76
imp 3072 76
imp 296 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
imp 3078 76
all 3079
imp 3080 76
imp 2941 3081
all 3082
imp 3083 76
imp 2937 3084
imp 3085 76
imp 3086 76
imp 332 3087
imp 3088 76
imp 3089 76
all 3090
imp 3091 76
imp 3092 76
all 3093
imp 3094 76
imp 3095 830
imp 3096 76
imp 3097 76
imp 296 3098
imp 3099 76
imp 3100 76
all 3101
imp 3102 76
imp 3103 76
all 3104
imp 3105 76
imp 349 3106
all 3107
imp 3108 76
imp 2921 3109
imp 3110 76
imp 3111 76
imp 332 3112
imp 3113 76
imp 3114 76
all 3115
imp 3116 76
imp 3117 76
all 3118
imp 3119 76
= 199 319
imp 3121 76
all 3122
imp 3123 76
+ 324 114
= 17 3125
imp 3126 76
all 3127
imp 3128 76
imp 3129 76
imp 3124 3130
imp 3131 76
imp 3020 1356
imp 3133 76
imp 3134 76
imp 2955 3135
imp 3136 76
imp 3137 76
all 3138
imp 3139 76
imp 3140 76
all 3141
imp 3142 76
imp 3143 76
all 3144
imp 3145 76
imp 3146 76
all 3147
imp 3148 76
imp 3149 76
all 3150
imp 3151 76
imp 2945 3152
imp 3153 3068
imp 3154 76
imp 3155 830
imp 3156 76
imp 3157 76
imp 296 3158
imp 3159 76
imp 3160 76
all 3161
imp 3162 76
imp 3163 76
all 3164
imp 3165 76
imp 2941 3166
all 3167
imp 3168 76
imp 2937 3169
imp 3170 76
imp 3171 76
imp 332 3172
imp 3173 76
imp 3174 76
all 3175
imp 3176 76
imp 3177 76
all 3178
imp 3179 76
imp 3180 830
imp 3181 76
imp 3182 76
imp 296 3183
imp 3184 76
imp 3185 76
all 3186
imp 3187 76
imp 3188 76
all 3189
imp 3190 76
imp 349 3191
all 3192
imp 3193 76
imp 3132 3194
imp 3195 76
imp 3196 76
imp 332 3197
imp 3198 76
imp 3199 76
all 3200
imp 3201 76
imp 3202 76
all 3203
imp 3204 76
= 17 410
* 609 350
* 3207 372
= 1 3208
imp 3206 3209
imp 3206 76
imp 3211 161
imp 3212 76
imp 3210 3213
imp 3214 76
imp 3215 830
imp 3216 76
imp 3217 76
imp 296 3218
imp 3219 76
imp 3220 76
all 3221
imp 3222 76
imp 3223 76
all 3224
imp 3225 76
imp 349 3226
all 3227
imp 3228 76
imp 345 3229
imp 3230 76
imp 3231 76
imp 332 3232
imp 3233 76
imp 3234 76
all 3235
imp 3236 76
imp 3237 76
all 3238
imp 3239 76
imp 3240 1735
imp 3205 3241
imp 3120 3242
all 3243
all 3244
all 3245
imp 2909 3246
ind 2510
= 1 18
= 1 99
imp 349 2357
all 3251
imp 3252 76
imp 345 3253
imp 3254 76
imp 3255 76
imp 332 3256
imp 3257 76
imp 3258 76
all 3259
imp 3260 76
imp 3261 76
all 3262
imp 3263 76
imp 3264 161
= 375 402
imp 3266 76
all 3267
imp 3268 76
= 381 2671
imp 3270 76
all 3271
imp 3272 76
= 388 1490
imp 3273 3274
+ 2671 1
= 3276 372
imp 3277 76
all 3278
imp 3279 76
imp 3280 397
imp 3281 76
imp 3275 3282
imp 3283 76
+ 2672 1
= 3285 372
imp 3286 76
all 3287
imp 3288 76
imp 3289 408
= 411 1893
v n32
s 3292
= 147 3293
imp 3294 76
all 3295
imp 3296 76
imp 3297 452
all 3298
all 3299
s 2964
* 3301 5
s 3302
= 456 3303
imp 3304 76
all 3305
imp 3306 76
* 1 3303
+ 3308 200
= 17 3309
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
imp 3307 3314
imp 3315 76
imp 3316 76
imp 3300 3317
imp 3318 76
imp 3319 76
imp 427 3320
imp 3321 76
imp 3322 76
all 3323
imp 3324 76
imp 3325 76
all 3326
imp 3327 76
imp 3328 566
imp 3329 76
imp 3330 76
imp 3291 3331
imp 3332 76
imp 3333 76
all 3334
imp 3335 76
imp 3336 76
all 3337
imp 3338 76
imp 3339 76
all 3340
imp 3341 76
imp 3342 76
all 3343
imp 3344 76
imp 3273 3345
imp 3346 76
imp 3290 3347
imp 3348 76
* 5 428
s 3350
+ 3351 1
= 3352 438
imp 3353 76
all 3354
imp 3355 76
+ 443 3350
= 114 3357
imp 3358 76
all 3359
imp 3360 76
imp 3361 76
imp 3356 3362
imp 3363 76
imp 267 3364
imp 706 3365
all 3366
all 3367
imp 3368 743
imp 3369 76
imp 3370 76
imp 427 3371
imp 3372 76
imp 3373 76
all 3374
imp 3375 76
imp 3376 76
all 3377
imp 3378 76
* 755 428
s 3380
= 7 3381
imp 3382 76
all 3383
imp 3384 76
* 1 3381
+ 3386 5
= 993 3387
imp 3388 76
all 3389
imp 3390 76
imp 3391 76
imp 3385 3392
imp 3393 76
imp 3394 776
imp 3395 76
imp 3396 76
imp 3379 3397
imp 3398 76
imp 3399 76
imp 701 3400
imp 3401 76
imp 3402 76
imp 3349 3403
imp 3404 76
imp 3405 76
imp 3284 3406
imp 3407 76
imp 3408 76
all 3409
imp 3410 76
imp 3411 76
all 3412
imp 3413 76
imp 3414 76
all 3415
imp 3416 76
imp 3417 76
all 3418
imp 3419 76
imp 3420 76
all 3421
imp 3422 76
imp 3269 3423
imp 3269 76
imp 3425 161
imp 3426 76
imp 3424 3427
imp 3428 76
imp 3429 830
imp 3430 76
imp 3431 76
imp 296 3432
imp 3433 76
imp 3434 76
all 3435
imp 3436 76
imp 3437 76
all 3438
imp 3439 76
imp 371 3440
all 3441
imp 3442 76
imp 366 3443
imp 3444 76
imp 3445 76
imp 332 3446
imp 3447 76
imp 3448 76
all 3449
imp 3450 76
imp 3451 76
all 3452
imp 3453 76
imp 3454 830
imp 3455 76
imp 3456 76
imp 296 3457
imp 3458 76
imp 3459 76
all 3460
imp 3461 76
imp 3462 76
all 3463
imp 3464 76
imp 349 3465
all 3466
imp 3467 76
imp 345 3468
imp 3469 76
imp 3470 76
imp 332 3471
imp 3472 76
imp 3473 76
all 3474
imp 3475 76
imp 3476 76
all 3477
imp 3478 76
imp 3479 161
all 3480
= 375 984
imp 3482 76
all 3483
imp 3484 76
= 381 458
imp 3486 76
all 3487
imp 3488 76
= 388 2671
imp 3489 3490
+ 458 1
= 3492 372
imp 3493 76
all 3494
imp 3495 76
imp 3496 397
imp 3497 76
imp 3491 3498
imp 3499 76
+ 1901 1
= 3501 372
imp 3502 76
all 3503
imp 3504 76
imp 3505 408
= 411 1253
v n33
s 3508
= 147 3509
imp 3510 76
all 3511
imp 3512 76
imp 3513 452
all 3514
all 3515
s 2183
* 3517 5
s 3518
= 456 3519
imp 3520 76
all 3521
imp 3522 76
* 1 3519
+ 3524 200
= 17 3525
imp 3526 76
all 3527
imp 3528 76
imp 3529 76
imp 3523 3530
imp 3531 76
imp 3532 76
imp 3516 3533
imp 3534 76
imp 3535 76
imp 427 3536
imp 3537 76
imp 3538 76
all 3539
imp 3540 76
imp 3541 76
all 3542
imp 3543 76
imp 3544 566
imp 3545 76
imp 3546 76
imp 3507 3547
imp 3548 76
imp 3549 76
all 3550
imp 3551 76
imp 3552 76
all 3553
imp 3554 76
imp 3555 76
all 3556
imp 3557 76
imp 3558 76
all 3559
imp 3560 76
imp 3489 3561
imp 3562 76
imp 3506 3563
imp 3564 76
* 755 993
s 3566
= 7 3567
imp 3568 76
all 3569
imp 3570 76
* 1 3567
+ 3572 5
= 2191 3573
imp 3574 76
all 3575
imp 3576 76
imp 3577 76
imp 3571 3578
imp 3579 76
imp 3580 776
imp 3581 76
imp 3582 76
imp 754 3583
imp 3584 76
imp 3585 76
imp 701 3586
imp 3587 76
imp 3588 76
imp 3565 3589
imp 3590 76
imp 3591 76
imp 3500 3592
imp 3593 76
imp 3594 76
all 3595
imp 3596 76
imp 3597 76
all 3598
imp 3599 76
imp 3600 76
all 3601
imp 3602 76
imp 3603 76
all 3604
imp 3605 76
imp 3606 76
all 3607
imp 3608 76
imp 3485 3609
imp 3485 76
imp 3611 161
imp 3612 76
imp 3610 3613
imp 3614 76
imp 3615 830
imp 3616 76
imp 3617 76
imp 296 3618
imp 3619 76
imp 3620 76
all 3621
imp 3622 76
imp 3623 76
all 3624
imp 3625 76
imp 371 3626
all 3627
imp 3628 76
imp 366 3629
imp 3630 76
imp 3631 76
imp 332 3632
imp 3633 76
imp 3634 76
all 3635
imp 3636 76
imp 3637 76
all 3638
imp 3639 76
imp 3640 830
imp 3641 76
imp 3642 76
imp 296 3643
imp 3644 76
imp 3645 76
all 3646
imp 3647 76
imp 3648 76
all 3649
imp 3650 76
imp 349 3651
all 3652
imp 3653 76
imp 345 3654
imp 3655 76
imp 3656 76
imp 332 3657
imp 3658 76
imp 3659 76
all 3660
imp 3661 76
imp 3662 76
all 3663
imp 3664 76
imp 3665 161
all 3666
all 3667
* 755 2191
s 3669
= 7 3670
imp 3671 76
all 3672
imp 3673 76
* 1 3670
+ 3675 5
= 1245 3676
imp 3677 76
all 3678
imp 3679 76
imp 3680 76
imp 3674 3681
imp 3682 76
imp 3683 776
imp 3684 76
imp 3685 76
imp 754 3686
imp 3687 76
imp 3688 76
imp 701 3689
imp 3690 76
imp 3691 76
imp 587 3692
imp 3693 76
imp 3694 76
imp 401 3695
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
imp 3709 76
all 3710
imp 3711 76
imp 380 3712
imp 3713 809
imp 3714 76
imp 3715 830
imp 3716 76
imp 3717 76
imp 296 3718
imp 3719 76
imp 3720 76
all 3721
imp 3722 76
imp 3723 76
all 3724
imp 3725 76
imp 371 3726
all 3727
imp 3728 76
imp 366 3729
imp 3730 76
imp 3731 76
imp 332 3732
imp 3733 76
imp 3734 76
all 3735
imp 3736 76
imp 3737 76
all 3738
imp 3739 76
imp 3740 830
imp 3741 76
imp 3742 76
imp 296 3743
imp 3744 76
imp 3745 76
all 3746
imp 3747 76
imp 3748 76
all 3749
imp 3750 76
imp 349 3751
all 3752
imp 3753 76
imp 345 3754
imp 3755 76
imp 3756 76
imp 332 3757
imp 3758 76
imp 3759 76
all 3760
imp 3761 76
imp 3762 76
all 3763
imp 3764 76
imp 3765 161
all 3766
all 3767
all 3768
= 2182 764
imp 3770 76
all 3771
imp 3772 76
imp 3773 76
imp 762 3774
imp 3775 76
imp 3776 776
imp 3777 76
imp 3778 76
imp 754 3779
imp 3780 76
imp 3781 76
imp 701 3782
imp 3783 76
imp 3784 76
imp 587 3785
imp 3786 76
imp 3787 76
imp 401 3788
imp 3789 76
imp 3790 76
all 3791
imp 3792 76
imp 3793 76
all 3794
imp 3795 76
imp 3796 76
all 3797
imp 3798 76
imp 3799 76
all 3800
imp 3801 76
imp 3802 76
all 3803
imp 3804 76
imp 380 3805
imp 3806 809
imp 3807 76
imp 3808 830
imp 3809 76
imp 3810 76
imp 296 3811
imp 3812 76
imp 3813 76
all 3814
imp 3815 76
imp 3816 76
all 3817
imp 3818 76
imp 371 3819
all 3820
imp 3821 76
imp 366 3822
imp 3823 76
imp 3824 76
imp 332 3825
imp 3826 76
imp 3827 76
all 3828
imp 3829 76
imp 3830 76
all 3831
imp 3832 76
imp 3833 830
imp 3834 76
imp 3835 76
imp 296 3836
imp 3837 76
imp 3838 76
all 3839
imp 3840 76
imp 3841 76
all 3842
imp 3843 76
imp 349 3844
all 3845
imp 3846 76
imp 345 3847
imp 3848 76
imp 3849 76
imp 332 3850
imp 3851 76
imp 3852 76
all 3853
imp 3854 76
imp 3855 76
all 3856
imp 3857 76
imp 3858 161
all 3859
all 3860
all 3861
all 3862
hyp
spec 886 367 3864
spec 3863 350 3865
spec 3769 530 3866
spec 3668 200 3867
spec 3481 530 3868
spec 3265 17 3869
mp 3120 3870 3864
refl 17
law 3872
subst 3250 17 0 3871 3873
= 0 13
= 1 17
imp 349 2454
all 3877
imp 3878 76
imp 345 3879
imp 3880 76
imp 3881 76
imp 332 3882
imp 3883 76
imp 3884 76
all 3885
imp 3886 76
imp 3887 76
all 3888
imp 3889 76
imp 3890 161
imp 3379 3038
imp 3892 76
imp 3893 76
imp 701 3894
imp 3895 76
imp 3896 76
imp 3349 3897
imp 3898 76
imp 3899 76
imp 3284 3900
imp 3901 76
imp 3902 76
all 3903
imp 3904 76
imp 3905 76
all 3906
imp 3907 76
imp 3908 76
all 3909
imp 3910 76
imp 3911 76
all 3912
imp 3913 76
imp 3914 76
all 3915
imp 3916 76
imp 3269 3917
imp 3918 3427
imp 3919 76
imp 3920 830
imp 3921 76
imp 3922 76
imp 296 3923
imp 3924 76
imp 3925 76
all 3926
imp 3927 76
imp 3928 76
all 3929
imp 3930 76
imp 371 3931
all 3932
imp 3933 76
imp 366 3934
imp 3935 76
imp 3936 76
imp 332 3937
imp 3938 76
imp 3939 76
all 3940
imp 3941 76
imp 3942 76
all 3943
imp 3944 76
imp 3945 830
imp 3946 76
imp 3947 76
imp 296 3948
imp 3949 76
imp 3950 76
all 3951
imp 3952 76
imp 3953 76
all 3954
imp 3955 76
imp 349 3956
all 3957
imp 3958 76
imp 345 3959
imp 3960 76
imp 3961 76
imp 332 3962
imp 3963 76
imp 3964 76
all 3965
imp 3966 76
imp 3967 76
all 3968
imp 3969 76
imp 3970 161
all 3971
imp 754 2289
imp 3973 76
imp 3974 76
imp 701 3975
imp 3976 76
imp 3977 76
imp 3565 3978
imp 3979 76
imp 3980 76
imp 3500 3981
imp 3982 76
imp 3983 76
all 3984
imp 3985 76
imp 3986 76
all 3987
imp 3988 76
imp 3989 76
all 3990
imp 3991 76
imp 3992 76
all 3993
imp 3994 76
imp 3995 76
all 3996
imp 3997 76
imp 3485 3998
imp 3999 3613
imp 4000 76
imp 4001 830
imp 4002 76
imp 4003 76
imp 296 4004
imp 4005 76
imp 4006 76
all 4007
imp 4008 76
imp 4009 76
all 4010
imp 4011 76
imp 371 4012
all 4013
imp 4014 76
imp 366 4015
imp 4016 76
imp 4017 76
imp 332 4018
imp 4019 76
imp 4020 76
all 4021
imp 4022 76
imp 4023 76
all 4024
imp 4025 76
imp 4026 830
imp 4027 76
imp 4028 76
imp 296 4029
imp 4030 76
imp 4031 76
all 4032
imp 4033 76
imp 4034 76
all 4035
imp 4036 76
imp 349 4037
all 4038
imp 4039 76
imp 345 4040
imp 4041 76
imp 4042 76
imp 332 4043
imp 4044 76
imp 4045 76
all 4046
imp 4047 76
imp 4048 76
all 4049
imp 4050 76
imp 4051 161
all 4052
all 4053
imp 754 3397
imp 4055 76
imp 4056 76
imp 701 4057
imp 4058 76
imp 4059 76
imp 587 4060
imp 4061 76
imp 4062 76
imp 401 4063
imp 4064 76
imp 4065 76
all 4066
imp 4067 76
imp 4068 76
all 4069
imp 4070 76
imp 4071 76
all 4072
imp 4073 76
imp 4074 76
all 4075
imp 4076 76
imp 4077 76
all 4078
imp 4079 76
imp 380 4080
imp 4081 809
imp 4082 76
imp 4083 830
imp 4084 76
imp 4085 76
imp 296 4086
imp 4087 76
imp 4088 76
all 4089
imp 4090 76
imp 4091 76
all 4092
imp 4093 76
imp 371 4094
all 4095
imp 4096 76
imp 366 4097
imp 4098 76
imp 4099 76
imp 332 4100
imp 4101 76
imp 4102 76
all 4103
imp 4104 76
imp 4105 76
all 4106
imp 4107 76
imp 4108 830
imp 4109 76
imp 4110 76
imp 296 4111
imp 4112 76
imp 4113 76
all 4114
imp 4115 76
imp 4116 76
all 4117
imp 4118 76
imp 349 4119
all 4120
imp 4121 76
imp 345 4122
imp 4123 76
imp 4124 76
imp 332 4125
imp 4126 76
imp 4127 76
all 4128
imp 4129 76
imp 4130 76
all 4131
imp 4132 76
imp 4133 161
all 4134
all 4135
all 4136
= 2191 764
imp 4138 76
all 4139
imp 4140 76
imp 4141 76
imp 762 4142
imp 4143 76
imp 4144 776
imp 4145 76
imp 4146 76
imp 754 4147
imp 4148 76
imp 4149 76
imp 701 4150
imp 4151 76
imp 4152 76
imp 587 4153
imp 4154 76
imp 4155 76
imp 401 4156
imp 4157 76
imp 4158 76
all 4159
imp 4160 76
imp 4161 76
all 4162
imp 4163 76
imp 4164 76
all 4165
imp 4166 76
imp 4167 76
all 4168
imp 4169 76
imp 4170 76
all 4171
imp 4172 76
imp 380 4173
imp 4174 809
imp 4175 76
imp 4176 830
imp 4177 76
imp 4178 76
imp 296 4179
imp 4180 76
imp 4181 76
all 4182
imp 4183 76
imp 4184 76
all 4185
imp 4186 76
imp 371 4187
all 4188
imp 4189 76
imp 366 4190
imp 4191 76
imp 4192 76
imp 332 4193
imp 4194 76
imp 4195 76
all 4196
imp 4197 76
imp 4198 76
all 4199
imp 4200 76
imp 4201 830
imp 4202 76
imp 4203 76
imp 296 4204
imp 4205 76
imp 4206 76
all 4207
imp 4208 76
imp 4209 76
all 4210
imp 4211 76
imp 349 4212
all 4213
imp 4214 76
imp 345 4215
imp 4216 76
imp 4217 76
imp 332 4218
imp 4219 76
imp 4220 76
all 4221
imp 4222 76
imp 4223 76
all 4224
imp 4225 76
imp 4226 161
all 4227
all 4228
all 4229
all 4230
spec 886 372 3864
spec 4231 387 4232
spec 4137 530 4233
spec 4054 200 4234
spec 3972 530 4235
spec 3891 5 4236
mp 3205 4237 3864
refl 5
law 4239
subst 3876 5 0 4238 4240
= 0 2
= 1 5
imp 349 2489
all 4244
imp 4245 76
imp 345 4246
imp 4247 76
imp 4248 76
imp 332 4249
imp 4250 76
imp 4251 76
all 4252
imp 4253 76
imp 4254 76
all 4255
imp 4256 76
imp 4257 161
= 17 588
imp 4259 889
imp 4259 76
imp 4261 161
imp 4262 76
imp 4260 4263
imp 4264 76
imp 4265 830
imp 4266 76
imp 4267 76
imp 296 4268
imp 4269 76
imp 4270 76
all 4271
imp 4272 76
imp 4273 76
all 4274
imp 4275 76
imp 349 4276
all 4277
imp 4278 76
imp 345 4279
imp 4280 76
imp 4281 76
imp 332 4282
imp 4283 76
imp 4284 76
all 4285
imp 4286 76
imp 4287 76
all 4288
imp 4289 76
imp 4290 161
all 4291
* 530 114
* 4293 99
spec 923 529 3864
spec 4292 4294 4295
spec 4258 1 4296
mp 3240 4297 3864
refl 1
law 4299
subst 4243 1 0 4298 4300
+ 0 0
= 1 4302
add0 0
law 4304
refl 4302
law 4306
subst 4303 4302 0 4305 4307
subst 4242 0 1 4301 4308
subst 3875 0 5 4241 4309
subst 3249 0 17 3874 4310
intro 4311
intro 4312
intro 4313
gen 4314
gen 4315
gen 4316
intro 4317
mp 3247 3248 4318
* 755 5
s 4320
= 199 4321
imp 4322 76
all 4323
imp 4324 76
* 1 4321
+ 4326 114
= 17 4327
imp 4328 76
all 4329
imp 4330 76
imp 4331 76
imp 4325 4332
imp 4333 76
= 7 350
imp 4335 76
all 4336
imp 4337 76
s 1475
* 4339 5
s 4340
= 333 4341
imp 4342 76
all 4343
imp 4344 76
* 1 4341
+ 4346 99
= 17 4347
imp 4348 76
all 4349
imp 4350 76
imp 4351 76
imp 4345 4352
imp 4353 76
= 7 1878
imp 4355 76
all 4356
imp 4357 76
* 5 993
s 4359
+ 4360 1
= 4361 438
imp 4362 76
all 4363
imp 4364 76
+ 443 4359
= 114 4366
imp 4367 76
all 4368
imp 4369 76
imp 4370 76
imp 4365 4371
imp 4372 76
imp 267 4373
imp 706 4374
all 4375
all 4376
imp 4377 743
imp 4378 76
imp 4379 76
imp 427 4380
imp 4381 76
imp 4382 76
all 4383
imp 4384 76
imp 4385 76
all 4386
imp 4387 76
imp 4388 3583
imp 4389 76
imp 4390 76
imp 701 4391
imp 4392 76
imp 4393 76
imp 3565 4394
imp 4395 76
imp 4396 76
imp 3500 4397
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
imp 4411 76
all 4412
imp 4413 76
imp 3485 4414
imp 4415 3613
imp 4416 76
imp 4417 830
imp 4418 76
imp 4419 76
imp 296 4420
imp 4421 76
imp 4422 76
all 4423
imp 4424 76
imp 4425 76
all 4426
imp 4427 76
imp 4358 4428
all 4429
imp 4430 76
imp 4354 4431
imp 4432 76
imp 4433 76
imp 332 4434
imp 4435 76
imp 4436 76
all 4437
imp 4438 76
imp 4439 76
all 4440
imp 4441 76
imp 4442 830
imp 4443 76
imp 4444 76
imp 296 4445
imp 4446 76
imp 4447 76
all 4448
imp 4449 76
imp 4450 76
all 4451
imp 4452 76
imp 4338 4453
all 4454
imp 4455 76
imp 4334 4456
imp 4457 76
imp 4458 76
imp 332 4459
imp 4460 76
imp 4461 76
all 4462
imp 4463 76
imp 4464 76
all 4465
imp 4466 76
s 1198
* 4468 5
s 4469
= 333 4470
imp 4471 76
all 4472
imp 4473 76
* 1 4470
+ 4475 99
= 17 4476
imp 4477 76
all 4478
imp 4479 76
imp 4480 76
imp 4474 4481
imp 4482 76
= 7 2635
imp 4484 76
all 4485
imp 4486 76
+ 99 410
s 4488
+ 4489 1
= 4490 727
imp 4491 76
all 4492
imp 4493 76
= 381 984
imp 4495 76
all 4496
imp 4497 76
= 388 402
imp 4498 4499
imp 989 397
imp 4501 76
imp 4500 4502
imp 4503 76
s 984
+ 4505 1
= 4506 372
imp 4507 76
all 4508
imp 4509 76
imp 4510 408
= 411 1490
= 147 1253
imp 4513 76
all 4514
imp 4515 76
imp 4516 452
all 4517
all 4518
s 1002
* 4520 5
s 4521
= 456 4522
imp 4523 76
all 4524
imp 4525 76
* 1 4522
+ 4527 200
= 17 4528
imp 4529 76
all 4530
imp 4531 76
imp 4532 76
imp 4526 4533
imp 4534 76
imp 4535 76
imp 4519 4536
imp 4537 76
imp 4538 76
imp 427 4539
imp 4540 76
imp 4541 76
all 4542
imp 4543 76
imp 4544 76
all 4545
imp 4546 76
imp 4547 566
imp 4548 76
imp 4549 76
imp 4512 4550
imp 4551 76
imp 4552 76
all 4553
imp 4554 76
imp 4555 76
all 4556
imp 4557 76
imp 4558 76
all 4559
imp 4560 76
imp 4561 76
all 4562
imp 4563 76
imp 4498 4564
imp 4565 76
imp 4511 4566
imp 4567 76
= 456 486
imp 4569 76
all 4570
imp 4571 76
imp 4572 593
+ 486 1
= 4574 200
imp 4575 76
all 4576
imp 4577 76
+ 382 99
= 4579 372
= 147 1338
imp 4581 76
all 4582
imp 4583 76
imp 4584 452
all 4585
all 4586
* 1237 5
s 4588
= 199 4589
imp 4590 76
all 4591
imp 4592 76
* 1 4589
+ 4594 114
= 17 4595
imp 4596 76
all 4597
imp 4598 76
imp 4599 76
imp 4593 4600
imp 4601 76
imp 4602 76
imp 4587 4603
imp 4604 76
imp 4605 76
imp 427 4606
imp 4607 76
imp 4608 76
all 4609
imp 4610 76
imp 4611 76
all 4612
imp 4613 76
imp 4614 677
imp 4615 76
imp 4616 76
imp 636 4617
imp 4618 76
imp 4619 76
imp 4580 4620
imp 4621 76
imp 4622 76
all 4623
imp 4624 76
imp 4625 76
all 4626
imp 4627 76
imp 4628 76
all 4629
imp 4630 76
imp 4631 76
all 4632
imp 4633 76
imp 4578 4634
imp 4635 76
imp 4573 4636
imp 4637 76
= 147 756
imp 4639 76
all 4640
imp 4641 76
imp 4642 1066
all 4643
all 4644
* 1878 5
s 4646
= 199 4647
imp 4648 76
all 4649
imp 4650 76
* 1 4647
+ 4652 114
= 17 4653
imp 4654 76
all 4655
imp 4656 76
imp 4657 76
imp 4651 4658
imp 4659 76
imp 4660 76
imp 4645 4661
imp 4662 76
imp 4663 76
imp 427 4664
imp 4665 76
imp 4666 76
all 4667
imp 4668 76
imp 4669 76
all 4670
imp 4671 76
imp 4672 1350
imp 4673 76
imp 4674 76
imp 4638 4675
imp 4676 76
imp 4677 76
imp 4568 4678
imp 4679 76
imp 4680 76
imp 4504 4681
imp 4682 76
imp 4683 76
all 4684
imp 4685 76
imp 4686 76
all 4687
imp 4688 76
imp 4689 76
all 4690
imp 4691 76
imp 4692 76
all 4693
imp 4694 76
imp 4695 76
all 4696
imp 4697 76
imp 4494 4698
imp 4494 76
imp 4700 161
imp 4701 76
imp 4699 4702
imp 4703 76
imp 4704 830
imp 4705 76
imp 4706 76
imp 296 4707
imp 4708 76
imp 4709 76
all 4710
imp 4711 76
imp 4712 76
all 4713
imp 4714 76
imp 4487 4715
all 4716
imp 4717 76
imp 4483 4718
imp 4719 76
imp 4720 76
imp 332 4721
imp 4722 76
imp 4723 76
all 4724
imp 4725 76
imp 4726 76
all 4727
imp 4728 76
= 114 8
imp 4730 76
imp 4729 4731
imp 4732 76
imp 4733 76
imp 4467 4734
imp 4735 76
imp 4736 76
all 4737
imp 4738 76
imp 4739 76
all 4740
s 1433
* 4742 5
s 4743
= 333 4744
imp 4745 76
all 4746
imp 4747 76
* 1 4744
+ 4749 99
= 17 4750
imp 4751 76
all 4752
imp 4753 76
imp 4754 76
imp 4748 4755
imp 4756 76
= 7 755
imp 4758 76
all 4759
imp 4760 76
s 1632
* 4762 5
s 4763
= 333 4764
imp 4765 76
all 4766
imp 4767 76
* 1 4764
+ 4769 99
= 17 4770
imp 4771 76
all 4772
imp 4773 76
imp 4774 76
imp 4768 4775
imp 4776 76
= 7 1475
imp 4778 76
all 4779
imp 4780 76
imp 4781 3440
all 4782
imp 4783 76
imp 4777 4784
imp 4785 76
imp 4786 76
imp 332 4787
imp 4788 76
imp 4789 76
all 4790
imp 4791 76
imp 4792 76
all 4793
imp 4794 76
imp 4795 830
imp 4796 76
imp 4797 76
imp 296 4798
imp 4799 76
imp 4800 76
all 4801
imp 4802 76
imp 4803 76
all 4804
imp 4805 76
imp 4761 4806
all 4807
imp 4808 76
imp 4757 4809
imp 4810 76
imp 4811 76
imp 332 4812
imp 4813 76
imp 4814 76
all 4815
imp 4816 76
imp 4817 76
all 4818
imp 4819 76
= 199 353
imp 4821 76
all 4822
imp 4823 76
+ 358 114
= 17 4825
imp 4826 76
all 4827
imp 4828 76
imp 4829 76
imp 4824 4830
imp 4831 76
* 2655 5
s 4833
= 333 4834
imp 4835 76
all 4836
imp 4837 76
* 1 4834
+ 4839 99
= 17 4840
imp 4841 76
all 4842
imp 4843 76
imp 4844 76
imp 4838 4845
imp 4846 76
= 7 402
imp 4848 76
all 4849
imp 4850 76
= 375 2662
imp 4852 76
all 4853
imp 4854 76
= 381 1002
imp 4856 76
all 4857
imp 4858 76
= 388 458
imp 4859 4860
+ 1002 1
= 4862 372
imp 4863 76
all 4864
imp 4865 76
imp 4866 397
imp 4867 76
imp 4861 4868
imp 4869 76
+ 4520 1
= 4871 372
imp 4872 76
all 4873
imp 4874 76
imp 4875 408
= 411 2192
v n34
s 4878
= 147 4879
imp 4880 76
all 4881
imp 4882 76
imp 4883 452
all 4884
all 4885
s 3293
* 4887 5
s 4888
= 456 4889
imp 4890 76
all 4891
imp 4892 76
* 1 4889
+ 4894 200
= 17 4895
imp 4896 76
all 4897
imp 4898 76
imp 4899 76
imp 4893 4900
imp 4901 76
imp 4902 76
imp 4886 4903
imp 4904 76
imp 4905 76
imp 427 4906
imp 4907 76
imp 4908 76
all 4909
imp 4910 76
imp 4911 76
all 4912
imp 4913 76
imp 4914 566
imp 4915 76
imp 4916 76
imp 4877 4917
imp 4918 76
imp 4919 76
all 4920
imp 4921 76
imp 4922 76
all 4923
imp 4924 76
imp 4925 76
all 4926
imp 4927 76
imp 4928 76
all 4929
imp 4930 76
imp 4859 4931
imp 4932 76
imp 4876 4933
imp 4934 76
* 5 2191
s 4936
+ 4937 1
= 4938 438
imp 4939 76
all 4940
imp 4941 76
+ 443 4936
= 114 4943
imp 4944 76
all 4945
imp 4946 76
imp 4947 76
imp 4942 4948
imp 4949 76
imp 267 4950
imp 706 4951
all 4952
all 4953
imp 4954 743
imp 4955 76
imp 4956 76
imp 427 4957
imp 4958 76
imp 4959 76
all 4960
imp 4961 76
imp 4962 76
all 4963
imp 4964 76
imp 4965 3686
imp 4966 76
imp 4967 76
imp 701 4968
imp 4969 76
imp 4970 76
imp 4935 4971
imp 4972 76
imp 4973 76
imp 4870 4974
imp 4975 76
imp 4976 76
all 4977
imp 4978 76
imp 4979 76
all 4980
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
imp 4855 4991
imp 4855 76
imp 4993 161
imp 4994 76
imp 4992 4995
imp 4996 76
imp 4997 830
imp 4998 76
imp 4999 76
imp 296 5000
imp 5001 76
imp 5002 76
all 5003
imp 5004 76
imp 5005 76
all 5006
imp 5007 76
imp 4851 5008
all 5009
imp 5010 76
imp 4847 5011
imp 5012 76
imp 5013 76
imp 332 5014
imp 5015 76
imp 5016 76
all 5017
imp 5018 76
imp 5019 76
all 5020
imp 5021 76
imp 5022 830
imp 5023 76
imp 5024 76
imp 296 5025
imp 5026 76
imp 5027 76
all 5028
imp 5029 76
imp 5030 76
all 5031
imp 5032 76
imp 371 5033
all 5034
imp 5035 76
imp 4832 5036
imp 5037 76
imp 5038 76
imp 332 5039
imp 5040 76
imp 5041 76
all 5042
imp 5043 76
imp 5044 76
all 5045
imp 5046 76
s 2635
* 5048 5
s 5049
= 333 5050
imp 5051 76
all 5052
imp 5053 76
* 1 5050
+ 5055 99
= 17 5056
imp 5057 76
all 5058
imp 5059 76
imp 5060 76
imp 5054 5061
imp 5062 76
= 7 494
imp 5064 76
all 5065
imp 5066 76
+ 99 1197
s 5068
+ 5069 1
= 5070 1632
imp 5071 76
all 5072
imp 5073 76
= 381 2662
imp 5075 76
all 5076
imp 5077 76
= 388 984
imp 5078 5079
+ 2662 1
= 5081 372
imp 5082 76
all 5083
imp 5084 76
imp 5085 397
imp 5086 76
imp 5080 5087
imp 5088 76
s 2662
+ 5090 1
= 5091 372
imp 5092 76
all 5093
imp 5094 76
imp 5095 408
= 411 2671
= 147 2192
imp 5098 76
all 5099
imp 5100 76
imp 5101 452
all 5102
all 5103
s 1893
* 5105 5
s 5106
= 456 5107
imp 5108 76
all 5109
imp 5110 76
* 1 5107
+ 5112 200
= 17 5113
imp 5114 76
all 5115
imp 5116 76
imp 5117 76
imp 5111 5118
imp 5119 76
imp 5120 76
imp 5104 5121
imp 5122 76
imp 5123 76
imp 427 5124
imp 5125 76
imp 5126 76
all 5127
imp 5128 76
imp 5129 76
all 5130
imp 5131 76
imp 5132 566
imp 5133 76
imp 5134 76
imp 5097 5135
imp 5136 76
imp 5137 76
all 5138
imp 5139 76
imp 5140 76
all 5141
imp 5142 76
imp 5143 76
all 5144
imp 5145 76
imp 5146 76
all 5147
imp 5148 76
imp 5078 5149
imp 5150 76
imp 5096 5151
imp 5152 76
= 456 702
imp 5154 76
all 5155
imp 5156 76
imp 5157 593
= 1466 200
imp 5159 76
all 5160
imp 5161 76
+ 756 99
= 5163 372
= 199 1492
imp 5165 76
all 5166
imp 5167 76
+ 1497 114
= 17 5169
imp 5170 76
all 5171
imp 5172 76
imp 5173 76
imp 5168 5174
imp 5175 76
imp 5176 76
imp 1489 5177
imp 5178 76
imp 5179 76
imp 427 5180
imp 5181 76
imp 5182 76
all 5183
imp 5184 76
imp 5185 76
all 5186
imp 5187 76
imp 5188 677
imp 5189 76
imp 5190 76
imp 636 5191
imp 5192 76
imp 5193 76
imp 5164 5194
imp 5195 76
imp 5196 76
all 5197
imp 5198 76
imp 5199 76
all 5200
imp 5201 76
imp 5202 76
all 5203
imp 5204 76
imp 5205 76
all 5206
imp 5207 76
imp 5162 5208
imp 5209 76
imp 5158 5210
imp 5211 76
* 5 1338
s 5213
+ 5214 1
= 5215 438
imp 5216 76
all 5217
imp 5218 76
+ 443 5213
= 114 5220
imp 5221 76
all 5222
imp 5223 76
imp 5224 76
imp 5219 5225
imp 5226 76
imp 267 5227
imp 641 5228
all 5229
all 5230
imp 5231 660
imp 5232 76
imp 5233 76
imp 427 5234
imp 5235 76
imp 5236 76
all 5237
imp 5238 76
imp 5239 76
all 5240
imp 5241 76
imp 5242 2389
imp 5243 76
imp 5244 76
imp 5212 5245
imp 5246 76
imp 5247 76
imp 5153 5248
imp 5249 76
imp 5250 76
imp 5089 5251
imp 5252 76
imp 5253 76
all 5254
imp 5255 76
imp 5256 76
all 5257
imp 5258 76
imp 5259 76
all 5260
imp 5261 76
imp 5262 76
all 5263
imp 5264 76
imp 5265 76
all 5266
imp 5267 76
imp 5074 5268
imp 5074 76
imp 5270 161
imp 5271 76
imp 5269 5272
imp 5273 76
imp 5274 830
imp 5275 76
imp 5276 76
imp 296 5277
imp 5278 76
imp 5279 76
all 5280
imp 5281 76
imp 5282 76
all 5283
imp 5284 76
imp 5067 5285
all 5286
imp 5287 76
imp 5063 5288
imp 5289 76
imp 5290 76
imp 332 5291
imp 5292 76
imp 5293 76
all 5294
imp 5295 76
imp 5296 76
all 5297
imp 5298 76
imp 5299 1736
imp 5300 76
imp 5301 76
imp 5047 5302
imp 5303 76
imp 5304 76
all 5305
imp 5306 76
imp 5307 76
all 5308
imp 5309 76
imp 4820 5310
imp 944 4453
all 5312
imp 5313 76
imp 940 5314
imp 5315 76
imp 5316 76
imp 332 5317
imp 5318 76
imp 5319 76
all 5320
imp 5321 76
imp 5322 76
all 5323
imp 5324 76
* 1885 5
s 5326
= 333 5327
imp 5328 76
all 5329
imp 5330 76
* 1 5327
+ 5332 99
= 17 5333
imp 5334 76
all 5335
imp 5336 76
imp 5337 76
imp 5331 5338
imp 5339 76
= 7 984
imp 5341 76
all 5342
imp 5343 76
= 375 1237
imp 5345 76
all 5346
imp 5347 76
= 381 1893
imp 5349 76
all 5350
imp 5351 76
= 388 1002
imp 5352 5353
+ 1893 1
= 5355 372
imp 5356 76
all 5357
imp 5358 76
imp 5359 397
imp 5360 76
imp 5354 5361
imp 5362 76
+ 5105 1
= 5364 372
imp 5365 76
all 5366
imp 5367 76
imp 5368 408
= 411 2964
v n35
s 5371
= 147 5372
imp 5373 76
all 5374
imp 5375 76
imp 5376 452
all 5377
all 5378
s 3509
* 5380 5
s 5381
= 456 5382
imp 5383 76
all 5384
imp 5385 76
* 1 5382
+ 5387 200
= 17 5388
imp 5389 76
all 5390
imp 5391 76
imp 5392 76
imp 5386 5393
imp 5394 76
imp 5395 76
imp 5379 5396
imp 5397 76
imp 5398 76
imp 427 5399
imp 5400 76
imp 5401 76
all 5402
imp 5403 76
imp 5404 76
all 5405
imp 5406 76
imp 5407 566
imp 5408 76
imp 5409 76
imp 5370 5410
imp 5411 76
imp 5412 76
all 5413
imp 5414 76
imp 5415 76
all 5416
imp 5417 76
imp 5418 76
all 5419
imp 5420 76
imp 5421 76
all 5422
imp 5423 76
imp 5352 5424
imp 5425 76
imp 5369 5426
imp 5427 76
* 5 1245
s 5429
+ 5430 1
= 5431 438
imp 5432 76
all 5433
imp 5434 76
+ 443 5429
= 114 5436
imp 5437 76
all 5438
imp 5439 76
imp 5440 76
imp 5435 5441
imp 5442 76
imp 267 5443
imp 706 5444
all 5445
all 5446
imp 5447 743
imp 5448 76
imp 5449 76
imp 427 5450
imp 5451 76
imp 5452 76
all 5453
imp 5454 76
imp 5455 76
all 5456
imp 5457 76
* 755 1245
s 5459
= 7 5460
imp 5461 76
all 5462
imp 5463 76
* 1 5460
+ 5465 5
= 2182 5466
imp 5467 76
all 5468
imp 5469 76
imp 5470 76
imp 5464 5471
imp 5472 76
imp 5473 776
imp 5474 76
imp 5475 76
imp 5458 5476
imp 5477 76
imp 5478 76
imp 701 5479
imp 5480 76
imp 5481 76
imp 5428 5482
imp 5483 76
imp 5484 76
imp 5363 5485
imp 5486 76
imp 5487 76
all 5488
imp 5489 76
imp 5490 76
all 5491
imp 5492 76
imp 5493 76
all 5494
imp 5495 76
imp 5496 76
all 5497
imp 5498 76
imp 5499 76
all 5500
imp 5501 76
imp 5348 5502
imp 5348 76
imp 5504 161
imp 5505 76
imp 5503 5506
imp 5507 76
imp 5508 830
imp 5509 76
imp 5510 76
imp 296 5511
imp 5512 76
imp 5513 76
all 5514
imp 5515 76
imp 5516 76
all 5517
imp 5518 76
imp 5344 5519
all 5520
imp 5521 76
imp 5340 5522
imp 5523 76
imp 5524 76
imp 332 5525
imp 5526 76
imp 5527 76
all 5528
imp 5529 76
imp 5530 76
all 5531
imp 5532 76
imp 5533 830
imp 5534 76
imp 5535 76
imp 296 5536
imp 5537 76
imp 5538 76
all 5539
imp 5540 76
imp 5541 76
all 5542
imp 5543 76
imp 1196 5544
all 5545
imp 5546 76
imp 1192 5547
imp 5548 76
imp 5549 76
imp 332 5550
imp 5551 76
imp 5552 76
all 5553
imp 5554 76
imp 5555 76
all 5556
imp 5557 76
= 1455 1475
imp 5559 76
all 5560
imp 5561 76
imp 1612 1317
all 5563
all 5564
imp 5565 1648
imp 5566 76
imp 5567 76
imp 427 5568
imp 5569 76
imp 5570 76
all 5571
imp 5572 76
imp 5573 76
all 5574
imp 5575 76
imp 5576 3038
imp 5577 76
imp 5578 76
imp 1608 5579
imp 5580 76
imp 5581 76
imp 3020 5582
imp 5583 76
imp 5584 76
imp 2955 5585
imp 5586 76
imp 5587 76
all 5588
imp 5589 76
imp 5590 76
all 5591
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
imp 5562 5602
imp 5562 76
imp 5604 161
imp 5605 76
imp 5603 5606
imp 5607 76
imp 5608 830
imp 5609 76
imp 5610 76
imp 296 5611
imp 5612 76
imp 5613 76
all 5614
imp 5615 76
imp 5616 76
all 5617
imp 5618 76
imp 2941 5619
all 5620
imp 5621 76
imp 2937 5622
imp 5623 76
imp 5624 76
imp 332 5625
imp 5626 76
imp 5627 76
all 5628
imp 5629 76
imp 5630 76
all 5631
imp 5632 76
imp 5633 1736
imp 5634 76
imp 5635 76
imp 5558 5636
imp 5637 76
imp 5638 76
all 5639
imp 5640 76
imp 5641 76
all 5642
imp 5643 76
imp 5325 5644
all 5645
imp 964 5008
all 5647
imp 5648 76
imp 960 5649
imp 5650 76
imp 5651 76
imp 332 5652
imp 5653 76
imp 5654 76
all 5655
imp 5656 76
imp 5657 76
all 5658
imp 5659 76
imp 5660 830
imp 5661 76
imp 5662 76
imp 296 5663
imp 5664 76
imp 5665 76
all 5666
imp 5667 76
imp 5668 76
all 5669
imp 5670 76
imp 944 5671
all 5672
imp 5673 76
imp 940 5674
imp 5675 76
imp 5676 76
imp 332 5677
imp 5678 76
imp 5679 76
all 5680
imp 5681 76
imp 5682 76
all 5683
imp 5684 76
= 375 1490
imp 5686 76
all 5687
imp 5688 76
= 381 1253
imp 5690 76
all 5691
imp 5692 76
= 388 1893
imp 5693 5694
+ 1253 1
= 5696 372
imp 5697 76
all 5698
imp 5699 76
imp 5700 397
imp 5701 76
imp 5695 5702
imp 5703 76
+ 2972 1
= 5705 372
imp 5706 76
all 5707
imp 5708 76
imp 5709 408
= 411 2183
v n36
s 5712
= 147 5713
imp 5714 76
all 5715
imp 5716 76
imp 5717 452
all 5718
all 5719
s 4879
* 5721 5
s 5722
= 456 5723
imp 5724 76
all 5725
imp 5726 76
* 1 5723
+ 5728 200
= 17 5729
imp 5730 76
all 5731
imp 5732 76
imp 5733 76
imp 5727 5734
imp 5735 76
imp 5736 76
imp 5720 5737
imp 5738 76
imp 5739 76
imp 427 5740
imp 5741 76
imp 5742 76
all 5743
imp 5744 76
imp 5745 76
all 5746
imp 5747 76
imp 5748 566
imp 5749 76
imp 5750 76
imp 5711 5751
imp 5752 76
imp 5753 76
all 5754
imp 5755 76
imp 5756 76
all 5757
imp 5758 76
imp 5759 76
all 5760
imp 5761 76
imp 5762 76
all 5763
imp 5764 76
imp 5693 5765
imp 5766 76
imp 5710 5767
imp 5768 76
* 5 2182
s 5770
+ 5771 1
= 5772 438
imp 5773 76
all 5774
imp 5775 76
+ 443 5770
= 114 5777
imp 5778 76
all 5779
imp 5780 76
imp 5781 76
imp 5776 5782
imp 5783 76
imp 267 5784
imp 706 5785
all 5786
all 5787
imp 5788 743
imp 5789 76
imp 5790 76
imp 427 5791
imp 5792 76
imp 5793 76
all 5794
imp 5795 76
imp 5796 76
all 5797
imp 5798 76
* 755 2182
s 5800
= 7 5801
imp 5802 76
all 5803
imp 5804 76
* 1 5801
+ 5806 5
= 3292 5807
imp 5808 76
all 5809
imp 5810 76
imp 5811 76
imp 5805 5812
imp 5813 76
imp 5814 776
imp 5815 76
imp 5816 76
imp 5799 5817
imp 5818 76
imp 5819 76
imp 701 5820
imp 5821 76
imp 5822 76
imp 5769 5823
imp 5824 76
imp 5825 76
imp 5704 5826
imp 5827 76
imp 5828 76
all 5829
imp 5830 76
imp 5831 76
all 5832
imp 5833 76
imp 5834 76
all 5835
imp 5836 76
imp 5837 76
all 5838
imp 5839 76
imp 5840 76
all 5841
imp 5842 76
imp 5689 5843
imp 5689 76
imp 5845 161
imp 5846 76
imp 5844 5847
imp 5848 76
imp 5849 830
imp 5850 76
imp 5851 76
imp 296 5852
imp 5853 76
imp 5854 76
all 5855
imp 5856 76
imp 5857 76
all 5858
imp 5859 76
imp 1217 5860
all 5861
imp 5862 76
imp 1213 5863
imp 5864 76
imp 5865 76
imp 332 5866
imp 5867 76
imp 5868 76
all 5869
imp 5870 76
imp 5871 76
all 5872
imp 5873 76
imp 5874 830
imp 5875 76
imp 5876 76
imp 296 5877
imp 5878 76
imp 5879 76
all 5880
imp 5881 76
imp 5882 76
all 5883
imp 5884 76
imp 1196 5885
all 5886
imp 5887 76
imp 1192 5888
imp 5889 76
imp 5890 76
imp 332 5891
imp 5892 76
imp 5893 76
all 5894
imp 5895 76
imp 5896 76
all 5897
imp 5898 76
= 1455 1878
imp 5900 76
all 5901
imp 5902 76
imp 1612 2257
all 5904
all 5905
imp 5906 1648
imp 5907 76
imp 5908 76
imp 427 5909
imp 5910 76
imp 5911 76
all 5912
imp 5913 76
imp 5914 76
all 5915
imp 5916 76
imp 5917 2289
imp 5918 76
imp 5919 76
imp 1608 5920
imp 5921 76
imp 5922 76
imp 2241 5923
imp 5924 76
imp 5925 76
imp 2173 5926
imp 5927 76
imp 5928 76
all 5929
imp 5930 76
imp 5931 76
all 5932
imp 5933 76
imp 5934 76
all 5935
imp 5936 76
imp 5937 76
all 5938
imp 5939 76
imp 5940 76
all 5941
imp 5942 76
imp 5903 5943
imp 5903 76
imp 5945 161
imp 5946 76
imp 5944 5947
imp 5948 76
imp 5949 830
imp 5950 76
imp 5951 76
imp 296 5952
imp 5953 76
imp 5954 76
all 5955
imp 5956 76
imp 5957 76
all 5958
imp 5959 76
imp 1452 5960
all 5961
imp 5962 76
imp 1448 5963
imp 5964 76
imp 5965 76
imp 332 5966
imp 5967 76
imp 5968 76
all 5969
imp 5970 76
imp 5971 76
all 5972
imp 5973 76
imp 5974 1736
imp 5975 76
imp 5976 76
imp 5899 5977
imp 5978 76
imp 5979 76
all 5980
imp 5981 76
imp 5982 76
all 5983
imp 5984 76
imp 5685 5985
all 5986
all 5987
imp 1080 5476
imp 5989 76
imp 5990 76
imp 701 5991
imp 5992 76
imp 5993 76
imp 5428 5994
imp 5995 76
imp 5996 76
imp 5363 5997
imp 5998 76
imp 5999 76
all 6000
imp 6001 76
imp 6002 76
all 6003
imp 6004 76
imp 6005 76
all 6006
imp 6007 76
imp 6008 76
all 6009
imp 6010 76
imp 6011 76
all 6012
imp 6013 76
imp 5348 6014
imp 6015 5506
imp 6016 76
imp 6017 830
imp 6018 76
imp 6019 76
imp 296 6020
imp 6021 76
imp 6022 76
all 6023
imp 6024 76
imp 6025 76
all 6026
imp 6027 76
imp 964 6028
all 6029
imp 6030 76
imp 960 6031
imp 6032 76
imp 6033 76
imp 332 6034
imp 6035 76
imp 6036 76
all 6037
imp 6038 76
imp 6039 76
all 6040
imp 6041 76
imp 6042 830
imp 6043 76
imp 6044 76
imp 296 6045
imp 6046 76
imp 6047 76
all 6048
imp 6049 76
imp 6050 76
all 6051
imp 6052 76
imp 944 6053
all 6054
imp 6055 76
imp 940 6056
imp 6057 76
imp 6058 76
imp 332 6059
imp 6060 76
imp 6061 76
all 6062
imp 6063 76
imp 6064 76
all 6065
imp 6066 76
= 375 2671
imp 6068 76
all 6069
imp 6070 76
= 381 2192
imp 6072 76
all 6073
imp 6074 76
= 388 1253
imp 6075 6076
+ 2192 1
= 6078 372
imp 6079 76
all 6080
imp 6081 76
imp 6082 397
imp 6083 76
imp 6077 6084
imp 6085 76
+ 2193 1
= 6087 372
imp 6088 76
all 6089
imp 6090 76
imp 6091 408
= 411 3293
v n37
s 6094
= 147 6095
imp 6096 76
all 6097
imp 6098 76
imp 6099 452
all 6100
all 6101
s 5372
* 6103 5
s 6104
= 456 6105
imp 6106 76
all 6107
imp 6108 76
* 1 6105
+ 6110 200
= 17 6111
imp 6112 76
all 6113
imp 6114 76
imp 6115 76
imp 6109 6116
imp 6117 76
imp 6118 76
imp 6102 6119
imp 6120 76
imp 6121 76
imp 427 6122
imp 6123 76
imp 6124 76
all 6125
imp 6126 76
imp 6127 76
all 6128
imp 6129 76
imp 6130 566
imp 6131 76
imp 6132 76
imp 6093 6133
imp 6134 76
imp 6135 76
all 6136
imp 6137 76
imp 6138 76
all 6139
imp 6140 76
imp 6141 76
all 6142
imp 6143 76
imp 6144 76
all 6145
imp 6146 76
imp 6075 6147
imp 6148 76
imp 6092 6149
imp 6150 76
* 755 3292
s 6152
= 7 6153
imp 6154 76
all 6155
imp 6156 76
* 1 6153
+ 6158 5
= 3508 6159
imp 6160 76
all 6161
imp 6162 76
imp 6163 76
imp 6157 6164
imp 6165 76
imp 6166 776
imp 6167 76
imp 6168 76
imp 1331 6169
imp 6170 76
imp 6171 76
imp 701 6172
imp 6173 76
imp 6174 76
imp 6151 6175
imp 6176 76
imp 6177 76
imp 6086 6178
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
imp 6192 76
all 6193
imp 6194 76
imp 6071 6195
imp 6071 76
imp 6197 161
imp 6198 76
imp 6196 6199
imp 6200 76
imp 6201 830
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
imp 1217 6212
all 6213
imp 6214 76
imp 1213 6215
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
imp 6226 830
imp 6227 76
imp 6228 76
imp 296 6229
imp 6230 76
imp 6231 76
all 6232
imp 6233 76
imp 6234 76
all 6235
imp 6236 76
imp 1196 6237
all 6238
imp 6239 76
imp 1192 6240
imp 6241 76
imp 6242 76
imp 332 6243
imp 6244 76
imp 6245 76
all 6246
imp 6247 76
imp 6248 76
all 6249
imp 6250 76
= 1455 402
imp 6252 76
all 6253
imp 6254 76
imp 1659 3397
imp 6256 76
imp 6257 76
imp 1608 6258
imp 6259 76
imp 6260 76
imp 3349 6261
imp 6262 76
imp 6263 76
imp 3284 6264
imp 6265 76
imp 6266 76
all 6267
imp 6268 76
imp 6269 76
all 6270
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
imp 6255 6281
imp 6255 76
imp 6283 161
imp 6284 76
imp 6282 6285
imp 6286 76
imp 6287 830
imp 6288 76
imp 6289 76
imp 296 6290
imp 6291 76
imp 6292 76
all 6293
imp 6294 76
imp 6295 76
all 6296
imp 6297 76
imp 1452 6298
all 6299
imp 6300 76
imp 1448 6301
imp 6302 76
imp 6303 76
imp 332 6304
imp 6305 76
imp 6306 76
all 6307
imp 6308 76
imp 6309 76
all 6310
imp 6311 76
imp 6312 1736
imp 6313 76
imp 6314 76
imp 6251 6315
imp 6316 76
imp 6317 76
all 6318
imp 6319 76
imp 6320 76
all 6321
imp 6322 76
imp 6067 6323
all 6324
all 6325
all 6326
imp 1080 5817
imp 6328 76
imp 6329 76
imp 701 6330
imp 6331 76
imp 6332 76
imp 1050 6333
imp 6334 76
imp 6335 76
imp 983 6336
imp 6337 76
imp 6338 76
all 6339
imp 6340 76
imp 6341 76
all 6342
imp 6343 76
imp 6344 76
all 6345
imp 6346 76
imp 6347 76
all 6348
imp 6349 76
imp 6350 76
all 6351
imp 6352 76
imp 968 6353
imp 6354 1128
imp 6355 76
imp 6356 830
imp 6357 76
imp 6358 76
imp 296 6359
imp 6360 76
imp 6361 76
all 6362
imp 6363 76
imp 6364 76
all 6365
imp 6366 76
imp 964 6367
all 6368
imp 6369 76
imp 960 6370
imp 6371 76
imp 6372 76
imp 332 6373
imp 6374 76
imp 6375 76
all 6376
imp 6377 76
imp 6378 76
all 6379
imp 6380 76
imp 6381 830
imp 6382 76
imp 6383 76
imp 296 6384
imp 6385 76
imp 6386 76
all 6387
imp 6388 76
imp 6389 76
all 6390
imp 6391 76
imp 944 6392
all 6393
imp 6394 76
imp 940 6395
imp 6396 76
imp 6397 76
imp 332 6398
imp 6399 76
imp 6400 76
all 6401
imp 6402 76
imp 6403 76
all 6404
imp 6405 76
* 755 3508
s 6407
= 7 6408
imp 6409 76
all 6410
imp 6411 76
* 1 6408
+ 6413 5
= 4878 6414
imp 6415 76
all 6416
imp 6417 76
imp 6418 76
imp 6412 6419
imp 6420 76
imp 6421 776
imp 6422 76
imp 6423 76
imp 1331 6424
imp 6425 76
imp 6426 76
imp 701 6427
imp 6428 76
imp 6429 76
imp 1301 6430
imp 6431 76
imp 6432 76
imp 1236 6433
imp 6434 76
imp 6435 76
all 6436
imp 6437 76
imp 6438 76
all 6439
imp 6440 76
imp 6441 76
all 6442
imp 6443 76
imp 6444 76
all 6445
imp 6446 76
imp 6447 76
all 6448
imp 6449 76
imp 1221 6450
imp 6451 1380
imp 6452 76
imp 6453 830
imp 6454 76
imp 6455 76
imp 296 6456
imp 6457 76
imp 6458 76
all 6459
imp 6460 76
imp 6461 76
all 6462
imp 6463 76
imp 1217 6464
all 6465
imp 6466 76
imp 1213 6467
imp 6468 76
imp 6469 76
imp 332 6470
imp 6471 76
imp 6472 76
all 6473
imp 6474 76
imp 6475 76
all 6476
imp 6477 76
imp 6478 830
imp 6479 76
imp 6480 76
imp 296 6481
imp 6482 76
imp 6483 76
all 6484
imp 6485 76
imp 6486 76
all 6487
imp 6488 76
imp 1196 6489
all 6490
imp 6491 76
imp 1192 6492
imp 6493 76
imp 6494 76
imp 332 6495
imp 6496 76
imp 6497 76
all 6498
imp 6499 76
imp 6500 76
all 6501
imp 6502 76
imp 1659 3583
imp 6504 76
imp 6505 76
imp 1608 6506
imp 6507 76
imp 6508 76
imp 1538 6509
imp 6510 76
imp 6511 76
imp 1474 6512
imp 6513 76
imp 6514 76
all 6515
imp 6516 76
imp 6517 76
all 6518
imp 6519 76
imp 6520 76
all 6521
imp 6522 76
imp 6523 76
all 6524
imp 6525 76
imp 6526 76
all 6527
imp 6528 76
imp 1459 6529
imp 6530 1707
imp 6531 76
imp 6532 830
imp 6533 76
imp 6534 76
imp 296 6535
imp 6536 76
imp 6537 76
all 6538
imp 6539 76
imp 6540 76
all 6541
imp 6542 76
imp 1452 6543
all 6544
imp 6545 76
imp 1448 6546
imp 6547 76
imp 6548 76
imp 332 6549
imp 6550 76
imp 6551 76
all 6552
imp 6553 76
imp 6554 76
all 6555
imp 6556 76
imp 6557 1736
imp 6558 76
imp 6559 76
imp 6503 6560
imp 6561 76
imp 6562 76
all 6563
imp 6564 76
imp 6565 76
all 6566
imp 6567 76
imp 6406 6568
all 6569
all 6570
all 6571
all 6572
= 3508 1088
imp 6574 76
all 6575
imp 6576 76
imp 6577 76
imp 1086 6578
imp 6579 76
imp 6580 776
imp 6581 76
imp 6582 76
imp 1080 6583
imp 6584 76
imp 6585 76
imp 701 6586
imp 6587 76
imp 6588 76
imp 1050 6589
imp 6590 76
imp 6591 76
imp 983 6592
imp 6593 76
imp 6594 76
all 6595
imp 6596 76
imp 6597 76
all 6598
imp 6599 76
imp 6600 76
all 6601
imp 6602 76
imp 6603 76
all 6604
imp 6605 76
imp 6606 76
all 6607
imp 6608 76
imp 968 6609
imp 6610 1128
imp 6611 76
imp 6612 830
imp 6613 76
imp 6614 76
imp 296 6615
imp 6616 76
imp 6617 76
all 6618
imp 6619 76
imp 6620 76
all 6621
imp 6622 76
imp 964 6623
all 6624
imp 6625 76
imp 960 6626
imp 6627 76
imp 6628 76
imp 332 6629
imp 6630 76
imp 6631 76
all 6632
imp 6633 76
imp 6634 76
all 6635
imp 6636 76
imp 6637 830
imp 6638 76
imp 6639 76
imp 296 6640
imp 6641 76
imp 6642 76
all 6643
imp 6644 76
imp 6645 76
all 6646
imp 6647 76
imp 944 6648
all 6649
imp 6650 76
imp 940 6651
imp 6652 76
imp 6653 76
imp 332 6654
imp 6655 76
imp 6656 76
all 6657
imp 6658 76
imp 6659 76
all 6660
imp 6661 76
= 5371 1340
imp 6663 76
all 6664
imp 6665 76
imp 6666 76
imp 1337 6667
imp 6668 76
imp 6669 776
imp 6670 76
imp 6671 76
imp 1331 6672
imp 6673 76
imp 6674 76
imp 701 6675
imp 6676 76
imp 6677 76
imp 1301 6678
imp 6679 76
imp 6680 76
imp 1236 6681
imp 6682 76
imp 6683 76
all 6684
imp 6685 76
imp 6686 76
all 6687
imp 6688 76
imp 6689 76
all 6690
imp 6691 76
imp 6692 76
all 6693
imp 6694 76
imp 6695 76
all 6696
imp 6697 76
imp 1221 6698
imp 6699 1380
imp 6700 76
imp 6701 830
imp 6702 76
imp 6703 76
imp 296 6704
imp 6705 76
imp 6706 76
all 6707
imp 6708 76
imp 6709 76
all 6710
imp 6711 76
imp 1217 6712
all 6713
imp 6714 76
imp 1213 6715
imp 6716 76
imp 6717 76
imp 332 6718
imp 6719 76
imp 6720 76
all 6721
imp 6722 76
imp 6723 76
all 6724
imp 6725 76
imp 6726 830
imp 6727 76
imp 6728 76
imp 296 6729
imp 6730 76
imp 6731 76
all 6732
imp 6733 76
imp 6734 76
all 6735
imp 6736 76
imp 1196 6737
all 6738
imp 6739 76
imp 1192 6740
imp 6741 76
imp 6742 76
imp 332 6743
imp 6744 76
imp 6745 76
all 6746
imp 6747 76
imp 6748 76
all 6749
imp 6750 76
= 1245 1667
imp 6752 76
all 6753
imp 6754 76
imp 6755 76
imp 1665 6756
imp 6757 76
imp 6758 776
imp 6759 76
imp 6760 76
imp 1659 6761
imp 6762 76
imp 6763 76
imp 1608 6764
imp 6765 76
imp 6766 76
imp 1538 6767
imp 6768 76
imp 6769 76
imp 1474 6770
imp 6771 76
imp 6772 76
all 6773
imp 6774 76
imp 6775 76
all 6776
imp 6777 76
imp 6778 76
all 6779
imp 6780 76
imp 6781 76
all 6782
imp 6783 76
imp 6784 76
all 6785
imp 6786 76
imp 1459 6787
imp 6788 1707
imp 6789 76
imp 6790 830
imp 6791 76
imp 6792 76
imp 296 6793
imp 6794 76
imp 6795 76
all 6796
imp 6797 76
imp 6798 76
all 6799
imp 6800 76
imp 1452 6801
all 6802
imp 6803 76
imp 1448 6804
imp 6805 76
imp 6806 76
imp 332 6807
imp 6808 76
imp 6809 76
all 6810
imp 6811 76
imp 6812 76
all 6813
imp 6814 76
imp 6815 1736
imp 6816 76
imp 6817 76
imp 6751 6818
imp 6819 76
imp 6820 76
all 6821
imp 6822 76
imp 6823 76
all 6824
imp 6825 76
imp 6662 6826
all 6827
all 6828
all 6829
all 6830
all 6831
spec 1754 410 3864
spec 6832 367 6833
spec 6573 1433 6834
spec 6327 529 6835
spec 5988 1433 6836
spec 5646 99 6837
spec 5311 17 6838
mp 2549 6839 3864
= 99 18
+ 99 17
= 114 6842
= 199 947
imp 6844 76
all 6845
imp 6846 76
+ 952 114
= 17 6848
imp 6849 76
all 6850
imp 6851 76
imp 6852 76
imp 6847 6853
imp 6854 76
imp 5458 3583
imp 6856 76
imp 6857 76
imp 701 6858
imp 6859 76
imp 6860 76
imp 5428 6861
imp 6862 76
imp 6863 76
imp 5363 6864
imp 6865 76
imp 6866 76
all 6867
imp 6868 76
imp 6869 76
all 6870
imp 6871 76
imp 6872 76
all 6873
imp 6874 76
imp 6875 76
all 6876
imp 6877 76
imp 6878 76
all 6879
imp 6880 76
imp 5348 6881
imp 6882 5506
imp 6883 76
imp 6884 830
imp 6885 76
imp 6886 76
imp 296 6887
imp 6888 76
imp 6889 76
all 6890
imp 6891 76
imp 6892 76
all 6893
imp 6894 76
imp 5344 6895
all 6896
imp 6897 76
imp 5340 6898
imp 6899 76
imp 6900 76
imp 332 6901
imp 6902 76
imp 6903 76
all 6904
imp 6905 76
imp 6906 76
all 6907
imp 6908 76
imp 6909 830
imp 6910 76
imp 6911 76
imp 296 6912
imp 6913 76
imp 6914 76
all 6915
imp 6916 76
imp 6917 76
all 6918
imp 6919 76
imp 964 6920
all 6921
imp 6922 76
imp 6855 6923
imp 6924 76
imp 6925 76
imp 332 6926
imp 6927 76
imp 6928 76
all 6929
imp 6930 76
imp 6931 76
all 6932
imp 6933 76
+ 99 588
s 6935
+ 6936 1
= 6937 1475
imp 6938 76
all 6939
imp 6940 76
= 456 389
imp 6942 76
all 6943
imp 6944 76
imp 6945 593
+ 389 1
= 6947 200
imp 6948 76
all 6949
imp 6950 76
+ 637 99
= 6952 372
= 147 1001
imp 6954 76
all 6955
imp 6956 76
imp 6957 452
all 6958
all 6959
* 2671 5
s 6961
= 199 6962
imp 6963 76
all 6964
imp 6965 76
* 1 6962
+ 6967 114
= 17 6968
imp 6969 76
all 6970
imp 6971 76
imp 6972 76
imp 6966 6973
imp 6974 76
imp 6975 76
imp 6960 6976
imp 6977 76
imp 6978 76
imp 427 6979
imp 6980 76
imp 6981 76
all 6982
imp 6983 76
imp 6984 76
all 6985
imp 6986 76
imp 6987 677
imp 6988 76
imp 6989 76
imp 636 6990
imp 6991 76
imp 6992 76
imp 6953 6993
imp 6994 76
imp 6995 76
all 6996
imp 6997 76
imp 6998 76
all 6999
imp 7000 76
imp 7001 76
all 7002
imp 7003 76
imp 7004 76
all 7005
imp 7006 76
imp 6951 7007
imp 7008 76
imp 6946 7009
imp 7010 76
imp 1554 1317
all 7012
all 7013
imp 7014 1573
imp 7015 76
imp 7016 76
imp 427 7017
imp 7018 76
imp 7019 76
all 7020
imp 7021 76
imp 7022 76
all 7023
imp 7024 76
imp 7025 1350
imp 7026 76
imp 7027 76
imp 7011 7028
imp 7029 76
imp 7030 76
imp 3020 7031
imp 7032 76
imp 7033 76
imp 2955 7034
imp 7035 76
imp 7036 76
all 7037
imp 7038 76
imp 7039 76
all 7040
imp 7041 76
imp 7042 76
all 7043
imp 7044 76
imp 7045 76
all 7046
imp 7047 76
imp 7048 76
all 7049
imp 7050 76
imp 6941 7051
imp 6941 76
imp 7053 161
imp 7054 76
imp 7052 7055
imp 7056 76
imp 7057 830
imp 7058 76
imp 7059 76
imp 296 7060
imp 7061 76
imp 7062 76
all 7063
imp 7064 76
imp 7065 76
all 7066
imp 7067 76
imp 2941 7068
all 7069
imp 7070 76
imp 2937 7071
imp 7072 76
imp 7073 76
imp 332 7074
imp 7075 76
imp 7076 76
all 7077
imp 7078 76
imp 7079 76
all 7080
imp 7081 76
= 200 8
imp 7083 76
imp 7082 7084
imp 7085 76
imp 7086 76
imp 6934 7087
imp 7088 76
imp 7089 76
all 7090
imp 7091 76
imp 7092 76
all 7093
+ 530 1
s 755
* 7096 5
s 7097
= 7095 7098
imp 7099 76
all 7100
imp 7101 76
* 1 7098
+ 7103 529
= 17 7104
imp 7105 76
all 7106
imp 7107 76
imp 7108 76
imp 7102 7109
imp 7110 76
= 7 351
imp 7112 76
all 7113
imp 7114 76
imp 4388 2289
imp 7116 76
imp 7117 76
imp 701 7118
imp 7119 76
imp 7120 76
imp 3565 7121
imp 7122 76
imp 7123 76
imp 3500 7124
imp 7125 76
imp 7126 76
all 7127
imp 7128 76
imp 7129 76
all 7130
imp 7131 76
imp 7132 76
all 7133
imp 7134 76
imp 7135 76
all 7136
imp 7137 76
imp 7138 76
all 7139
imp 7140 76
imp 3485 7141
imp 7142 3613
imp 7143 76
imp 7144 830
imp 7145 76
imp 7146 76
imp 296 7147
imp 7148 76
imp 7149 76
all 7150
imp 7151 76
imp 7152 76
all 7153
imp 7154 76
imp 4358 7155
all 7156
imp 7157 76
imp 4354 7158
imp 7159 76
imp 7160 76
imp 332 7161
imp 7162 76
imp 7163 76
all 7164
imp 7165 76
imp 7166 76
all 7167
imp 7168 76
imp 7169 830
imp 7170 76
imp 7171 76
imp 296 7172
imp 7173 76
imp 7174 76
all 7175
imp 7176 76
imp 7177 76
all 7178
imp 7179 76
imp 7115 7180
all 7181
imp 7182 76
imp 7111 7183
imp 7184 76
imp 7185 76
imp 332 7186
imp 7187 76
imp 7188 76
all 7189
imp 7190 76
imp 7191 76
all 7192
imp 7193 76
s 351
* 7195 5
s 7196
= 333 7197
imp 7198 76
all 7199
imp 7200 76
* 1 7197
+ 7202 99
= 17 7203
imp 7204 76
all 7205
imp 7206 76
imp 7207 76
imp 7201 7208
imp 7209 76
= 7 945
imp 7211 76
all 7212
imp 7213 76
imp 4965 3397
imp 7215 76
imp 7216 76
imp 701 7217
imp 7218 76
imp 7219 76
imp 4935 7220
imp 7221 76
imp 7222 76
imp 4870 7223
imp 7224 76
imp 7225 76
all 7226
imp 7227 76
imp 7228 76
all 7229
imp 7230 76
imp 7231 76
all 7232
imp 7233 76
imp 7234 76
all 7235
imp 7236 76
imp 7237 76
all 7238
imp 7239 76
imp 4855 7240
imp 7241 4995
imp 7242 76
imp 7243 830
imp 7244 76
imp 7245 76
imp 296 7246
imp 7247 76
imp 7248 76
all 7249
imp 7250 76
imp 7251 76
all 7252
imp 7253 76
imp 4851 7254
all 7255
imp 7256 76
imp 4847 7257
imp 7258 76
imp 7259 76
imp 332 7260
imp 7261 76
imp 7262 76
all 7263
imp 7264 76
imp 7265 76
all 7266
imp 7267 76
imp 7268 830
imp 7269 76
imp 7270 76
imp 296 7271
imp 7272 76
imp 7273 76
all 7274
imp 7275 76
imp 7276 76
all 7277
imp 7278 76
imp 7214 7279
all 7280
imp 7281 76
imp 7210 7282
imp 7283 76
imp 7284 76
imp 332 7285
imp 7286 76
imp 7287 76
all 7288
imp 7289 76
imp 7290 76
all 7291
imp 7292 76
= 199 611
imp 7294 76
all 7295
imp 7296 76
+ 616 114
= 17 7298
imp 7299 76
all 7300
imp 7301 76
imp 7302 76
imp 7297 7303
imp 7304 76
= 7 1197
imp 7306 76
all 7307
imp 7308 76
* 4505 5
s 7310
= 333 7311
imp 7312 76
all 7313
imp 7314 76
* 1 7311
+ 7316 99
= 17 7317
imp 7318 76
all 7319
imp 7320 76
imp 7321 76
imp 7315 7322
imp 7323 76
= 7 2662
imp 7325 76
all 7326
imp 7327 76
imp 5799 3686
imp 7329 76
imp 7330 76
imp 701 7331
imp 7332 76
imp 7333 76
imp 5769 7334
imp 7335 76
imp 7336 76
imp 5704 7337
imp 7338 76
imp 7339 76
all 7340
imp 7341 76
imp 7342 76
all 7343
imp 7344 76
imp 7345 76
all 7346
imp 7347 76
imp 7348 76
all 7349
imp 7350 76
imp 7351 76
all 7352
imp 7353 76
imp 5689 7354
imp 7355 5847
imp 7356 76
imp 7357 830
imp 7358 76
imp 7359 76
imp 296 7360
imp 7361 76
imp 7362 76
all 7363
imp 7364 76
imp 7365 76
all 7366
imp 7367 76
imp 7328 7368
all 7369
imp 7370 76
imp 7324 7371
imp 7372 76
imp 7373 76
imp 332 7374
imp 7375 76
imp 7376 76
all 7377
imp 7378 76
imp 7379 76
all 7380
imp 7381 76
imp 7382 830
imp 7383 76
imp 7384 76
imp 296 7385
imp 7386 76
imp 7387 76
all 7388
imp 7389 76
imp 7390 76
all 7391
imp 7392 76
imp 7309 7393
all 7394
imp 7395 76
imp 7305 7396
imp 7397 76
imp 7398 76
imp 332 7399
imp 7400 76
imp 7401 76
all 7402
imp 7403 76
imp 7404 76
all 7405
imp 7406 76
+ 99 376
s 7408
+ 7409 1
= 7410 1878
imp 7411 76
all 7412
imp 7413 76
= 456 382
imp 7415 76
all 7416
imp 7417 76
imp 7418 593
= 392 200
imp 7420 76
all 7421
imp 7422 76
+ 412 99
= 7424 372
= 199 460
imp 7426 76
all 7427
imp 7428 76
+ 465 114
= 17 7430
imp 7431 76
all 7432
imp 7433 76
imp 7434 76
imp 7429 7435
imp 7436 76
imp 7437 76
imp 455 7438
imp 7439 76
imp 7440 76
imp 427 7441
imp 7442 76
imp 7443 76
all 7444
imp 7445 76
imp 7446 76
all 7447
imp 7448 76
imp 7449 677
imp 7450 76
imp 7451 76
imp 636 7452
imp 7453 76
imp 7454 76
imp 7425 7455
imp 7456 76
imp 7457 76
all 7458
imp 7459 76
imp 7460 76
all 7461
imp 7462 76
imp 7463 76
all 7464
imp 7465 76
imp 7466 76
all 7467
imp 7468 76
imp 7423 7469
imp 7470 76
imp 7419 7471
imp 7472 76
= 147 991
imp 7474 76
all 7475
imp 7476 76
imp 7477 2257
all 7478
all 7479
* 2662 5
s 7481
= 199 7482
imp 7483 76
all 7484
imp 7485 76
* 1 7482
+ 7487 114
= 17 7488
imp 7489 76
all 7490
imp 7491 76
imp 7492 76
imp 7486 7493
imp 7494 76
imp 7495 76
imp 7480 7496
imp 7497 76
imp 7498 76
imp 427 7499
imp 7500 76
imp 7501 76
all 7502
imp 7503 76
imp 7504 76
all 7505
imp 7506 76
imp 7507 2389
imp 7508 76
imp 7509 76
imp 7473 7510
imp 7511 76
imp 7512 76
imp 2241 7513
imp 7514 76
imp 7515 76
imp 2173 7516
imp 7517 76
imp 7518 76
all 7519
imp 7520 76
imp 7521 76
all 7522
imp 7523 76
imp 7524 76
all 7525
imp 7526 76
imp 7527 76
all 7528
imp 7529 76
imp 7530 76
all 7531
imp 7532 76
imp 7414 7533
imp 7414 76
imp 7535 161
imp 7536 76
imp 7534 7537
imp 7538 76
imp 7539 830
imp 7540 76
imp 7541 76
imp 296 7542
imp 7543 76
imp 7544 76
all 7545
imp 7546 76
imp 7547 76
all 7548
imp 7549 76
imp 2154 7550
all 7551
imp 7552 76
imp 2150 7553
imp 7554 76
imp 7555 76
imp 332 7556
imp 7557 76
imp 7558 76
all 7559
imp 7560 76
imp 7561 76
all 7562
imp 7563 76
imp 7564 1736
imp 7565 76
imp 7566 76
imp 7407 7567
imp 7568 76
imp 7569 76
all 7570
imp 7571 76
imp 7572 76
all 7573
imp 7574 76
imp 7293 7575
imp 944 6920
all 7577
imp 7578 76
imp 940 7579
imp 7580 76
imp 7581 76
imp 332 7582
imp 7583 76
imp 7584 76
all 7585
imp 7586 76
imp 7587 76
all 7588
imp 7589 76
* 5090 5
s 7591
= 333 7592
imp 7593 76
all 7594
imp 7595 76
* 1 7592
+ 7597 99
= 17 7598
imp 7599 76
all 7600
imp 7601 76
imp 7602 76
imp 7596 7603
imp 7604 76
= 7 1237
imp 7606 76
all 7607
imp 7608 76
* 5 3292
s 7610
+ 7611 1
= 7612 438
imp 7613 76
all 7614
imp 7615 76
+ 443 7610
= 114 7617
imp 7618 76
all 7619
imp 7620 76
imp 7621 76
imp 7616 7622
imp 7623 76
imp 267 7624
imp 706 7625
all 7626
all 7627
imp 7628 743
imp 7629 76
imp 7630 76
imp 427 7631
imp 7632 76
imp 7633 76
all 7634
imp 7635 76
imp 7636 76
all 7637
imp 7638 76
imp 7639 5476
imp 7640 76
imp 7641 76
imp 701 7642
imp 7643 76
imp 7644 76
imp 6151 7645
imp 7646 76
imp 7647 76
imp 6086 7648
imp 7649 76
imp 7650 76
all 7651
imp 7652 76
imp 7653 76
all 7654
imp 7655 76
imp 7656 76
all 7657
imp 7658 76
imp 7659 76
all 7660
imp 7661 76
imp 7662 76
all 7663
imp 7664 76
imp 6071 7665
imp 7666 6199
imp 7667 76
imp 7668 830
imp 7669 76
imp 7670 76
imp 296 7671
imp 7672 76
imp 7673 76
all 7674
imp 7675 76
imp 7676 76
all 7677
imp 7678 76
imp 7609 7679
all 7680
imp 7681 76
imp 7605 7682
imp 7683 76
imp 7684 76
imp 332 7685
imp 7686 76
imp 7687 76
all 7688
imp 7689 76
imp 7690 76
all 7691
imp 7692 76
imp 7693 830
imp 7694 76
imp 7695 76
imp 296 7696
imp 7697 76
imp 7698 76
all 7699
imp 7700 76
imp 7701 76
all 7702
imp 7703 76
imp 1196 7704
all 7705
imp 7706 76
imp 1192 7707
imp 7708 76
imp 7709 76
imp 332 7710
imp 7711 76
imp 7712 76
all 7713
imp 7714 76
imp 7715 76
all 7716
imp 7717 76
imp 1612 3365
all 7719
all 7720
imp 7721 1648
imp 7722 76
imp 7723 76
imp 427 7724
imp 7725 76
imp 7726 76
all 7727
imp 7728 76
imp 7729 76
all 7730
imp 7731 76
imp 7732 3038
imp 7733 76
imp 7734 76
imp 1608 7735
imp 7736 76
imp 7737 76
imp 3349 7738
imp 7739 76
imp 7740 76
imp 3284 7741
imp 7742 76
imp 7743 76
all 7744
imp 7745 76
imp 7746 76
all 7747
imp 7748 76
imp 7749 76
all 7750
imp 7751 76
imp 7752 76
all 7753
imp 7754 76
imp 7755 76
all 7756
imp 7757 76
imp 6255 7758
imp 7759 6285
imp 7760 76
imp 7761 830
imp 7762 76
imp 7763 76
imp 296 7764
imp 7765 76
imp 7766 76
all 7767
imp 7768 76
imp 7769 76
all 7770
imp 7771 76
imp 4781 7772
all 7773
imp 7774 76
imp 4777 7775
imp 7776 76
imp 7777 76
imp 332 7778
imp 7779 76
imp 7780 76
all 7781
imp 7782 76
imp 7783 76
all 7784
imp 7785 76
imp 7786 1736
imp 7787 76
imp 7788 76
imp 7718 7789
imp 7790 76
imp 7791 76
all 7792
imp 7793 76
imp 7794 76
all 7795
imp 7796 76
imp 7590 7797
all 7798
imp 964 7368
all 7800
imp 7801 76
imp 960 7802
imp 7803 76
imp 7804 76
imp 332 7805
imp 7806 76
imp 7807 76
all 7808
imp 7809 76
imp 7810 76
all 7811
imp 7812 76
imp 7813 830
imp 7814 76
imp 7815 76
imp 296 7816
imp 7817 76
imp 7818 76
all 7819
imp 7820 76
imp 7821 76
all 7822
imp 7823 76
imp 944 7824
all 7825
imp 7826 76
imp 940 7827
imp 7828 76
imp 7829 76
imp 332 7830
imp 7831 76
imp 7832 76
all 7833
imp 7834 76
imp 7835 76
all 7836
imp 7837 76
= 375 458
imp 7839 76
all 7840
imp 7841 76
= 381 2964
imp 7843 76
all 7844
imp 7845 76
= 388 2192
imp 7846 7847
+ 2964 1
= 7849 372
imp 7850 76
all 7851
imp 7852 76
imp 7853 397
imp 7854 76
imp 7848 7855
imp 7856 76
+ 3301 1
= 7858 372
imp 7859 76
all 7860
imp 7861 76
imp 7862 408
= 411 3509
v n38
s 7865
= 147 7866
imp 7867 76
all 7868
imp 7869 76
imp 7870 452
all 7871
all 7872
s 5713
* 7874 5
s 7875
= 456 7876
imp 7877 76
all 7878
imp 7879 76
* 1 7876
+ 7881 200
= 17 7882
imp 7883 76
all 7884
imp 7885 76
imp 7886 76
imp 7880 7887
imp 7888 76
imp 7889 76
imp 7873 7890
imp 7891 76
imp 7892 76
imp 427 7893
imp 7894 76
imp 7895 76
all 7896
imp 7897 76
imp 7898 76
all 7899
imp 7900 76
imp 7901 566
imp 7902 76
imp 7903 76
imp 7864 7904
imp 7905 76
imp 7906 76
all 7907
imp 7908 76
imp 7909 76
all 7910
imp 7911 76
imp 7912 76
all 7913
imp 7914 76
imp 7915 76
all 7916
imp 7917 76
imp 7846 7918
imp 7919 76
imp 7863 7920
imp 7921 76
* 5 3508
s 7923
+ 7924 1
= 7925 438
imp 7926 76
all 7927
imp 7928 76
+ 443 7923
= 114 7930
imp 7931 76
all 7932
imp 7933 76
imp 7934 76
imp 7929 7935
imp 7936 76
imp 267 7937
imp 706 7938
all 7939
all 7940
imp 7941 743
imp 7942 76
imp 7943 76
imp 427 7944
imp 7945 76
imp 7946 76
all 7947
imp 7948 76
imp 7949 76
all 7950
imp 7951 76
imp 7952 5817
imp 7953 76
imp 7954 76
imp 701 7955
imp 7956 76
imp 7957 76
imp 7922 7958
imp 7959 76
imp 7960 76
imp 7857 7961
imp 7962 76
imp 7963 76
all 7964
imp 7965 76
imp 7966 76
all 7967
imp 7968 76
imp 7969 76
all 7970
imp 7971 76
imp 7972 76
all 7973
imp 7974 76
imp 7975 76
all 7976
imp 7977 76
imp 7842 7978
imp 7842 76
imp 7980 161
imp 7981 76
imp 7979 7982
imp 7983 76
imp 7984 830
imp 7985 76
imp 7986 76
imp 296 7987
imp 7988 76
imp 7989 76
all 7990
imp 7991 76
imp 7992 76
all 7993
imp 7994 76
imp 1217 7995
all 7996
imp 7997 76
imp 1213 7998
imp 7999 76
imp 8000 76
imp 332 8001
imp 8002 76
imp 8003 76
all 8004
imp 8005 76
imp 8006 76
all 8007
imp 8008 76
imp 8009 830
imp 8010 76
imp 8011 76
imp 296 8012
imp 8013 76
imp 8014 76
all 8015
imp 8016 76
imp 8017 76
all 8018
imp 8019 76
imp 1196 8020
all 8021
imp 8022 76
imp 1192 8023
imp 8024 76
imp 8025 76
imp 332 8026
imp 8027 76
imp 8028 76
all 8029
imp 8030 76
imp 8031 76
all 8032
imp 8033 76
= 1455 984
imp 8035 76
all 8036
imp 8037 76
imp 1612 4374
all 8039
all 8040
imp 8041 1648
imp 8042 76
imp 8043 76
imp 427 8044
imp 8045 76
imp 8046 76
all 8047
imp 8048 76
imp 8049 76
all 8050
imp 8051 76
imp 8052 2289
imp 8053 76
imp 8054 76
imp 1608 8055
imp 8056 76
imp 8057 76
imp 3565 8058
imp 8059 76
imp 8060 76
imp 3500 8061
imp 8062 76
imp 8063 76
all 8064
imp 8065 76
imp 8066 76
all 8067
imp 8068 76
imp 8069 76
all 8070
imp 8071 76
imp 8072 76
all 8073
imp 8074 76
imp 8075 76
all 8076
imp 8077 76
imp 8038 8078
imp 8038 76
imp 8080 161
imp 8081 76
imp 8079 8082
imp 8083 76
imp 8084 830
imp 8085 76
imp 8086 76
imp 296 8087
imp 8088 76
imp 8089 76
all 8090
imp 8091 76
imp 8092 76
all 8093
imp 8094 76
imp 1452 8095
all 8096
imp 8097 76
imp 1448 8098
imp 8099 76
imp 8100 76
imp 332 8101
imp 8102 76
imp 8103 76
all 8104
imp 8105 76
imp 8106 76
all 8107
imp 8108 76
imp 8109 1736
imp 8110 76
imp 8111 76
imp 8034 8112
imp 8113 76
imp 8114 76
all 8115
imp 8116 76
imp 8117 76
all 8118
imp 8119 76
imp 7838 8120
all 8121
all 8122
imp 6151 5994
imp 8124 76
imp 8125 76
imp 6086 8126
imp 8127 76
imp 8128 76
all 8129
imp 8130 76
imp 8131 76
all 8132
imp 8133 76
imp 8134 76
all 8135
imp 8136 76
imp 8137 76
all 8138
imp 8139 76
imp 8140 76
all 8141
imp 8142 76
imp 6071 8143
imp 8144 6199
imp 8145 76
imp 8146 830
imp 8147 76
imp 8148 76
imp 296 8149
imp 8150 76
imp 8151 76
all 8152
imp 8153 76
imp 8154 76
all 8155
imp 8156 76
imp 964 8157
all 8158
imp 8159 76
imp 960 8160
imp 8161 76
imp 8162 76
imp 332 8163
imp 8164 76
imp 8165 76
all 8166
imp 8167 76
imp 8168 76
all 8169
imp 8170 76
imp 8171 830
imp 8172 76
imp 8173 76
imp 296 8174
imp 8175 76
imp 8176 76
all 8177
imp 8178 76
imp 8179 76
all 8180
imp 8181 76
imp 944 8182
all 8183
imp 8184 76
imp 940 8185
imp 8186 76
imp 8187 76
imp 332 8188
imp 8189 76
imp 8190 76
all 8191
imp 8192 76
imp 8193 76
all 8194
imp 8195 76
= 375 1002
imp 8197 76
all 8198
imp 8199 76
= 381 2183
imp 8201 76
all 8202
imp 8203 76
= 388 2964
imp 8204 8205
+ 2183 1
= 8207 372
imp 8208 76
all 8209
imp 8210 76
imp 8211 397
imp 8212 76
imp 8206 8213
imp 8214 76
+ 3517 1
= 8216 372
imp 8217 76
all 8218
imp 8219 76
imp 8220 408
= 411 4879
v n39
s 8223
= 147 8224
imp 8225 76
all 8226
imp 8227 76
imp 8228 452
all 8229
all 8230
s 6095
* 8232 5
s 8233
= 456 8234
imp 8235 76
all 8236
imp 8237 76
* 1 8234
+ 8239 200
= 17 8240
imp 8241 76
all 8242
imp 8243 76
imp 8244 76
imp 8238 8245
imp 8246 76
imp 8247 76
imp 8231 8248
imp 8249 76
imp 8250 76
imp 427 8251
imp 8252 76
imp 8253 76
all 8254
imp 8255 76
imp 8256 76
all 8257
imp 8258 76
imp 8259 566
imp 8260 76
imp 8261 76
imp 8222 8262
imp 8263 76
imp 8264 76
all 8265
imp 8266 76
imp 8267 76
all 8268
imp 8269 76
imp 8270 76
all 8271
imp 8272 76
imp 8273 76
all 8274
imp 8275 76
imp 8204 8276
imp 8277 76
imp 8221 8278
imp 8279 76
imp 8280 6175
imp 8281 76
imp 8282 76
imp 8215 8283
imp 8284 76
imp 8285 76
all 8286
imp 8287 76
imp 8288 76
all 8289
imp 8290 76
imp 8291 76
all 8292
imp 8293 76
imp 8294 76
all 8295
imp 8296 76
imp 8297 76
all 8298
imp 8299 76
imp 8200 8300
imp 8200 76
imp 8302 161
imp 8303 76
imp 8301 8304
imp 8305 76
imp 8306 830
imp 8307 76
imp 8308 76
imp 296 8309
imp 8310 76
imp 8311 76
all 8312
imp 8313 76
imp 8314 76
all 8315
imp 8316 76
imp 1217 8317
all 8318
imp 8319 76
imp 1213 8320
imp 8321 76
imp 8322 76
imp 332 8323
imp 8324 76
imp 8325 76
all 8326
imp 8327 76
imp 8328 76
all 8329
imp 8330 76
imp 8331 830
imp 8332 76
imp 8333 76
imp 296 8334
imp 8335 76
imp 8336 76
all 8337
imp 8338 76
imp 8339 76
all 8340
imp 8341 76
imp 1196 8342
all 8343
imp 8344 76
imp 1192 8345
imp 8346 76
imp 8347 76
imp 332 8348
imp 8349 76
imp 8350 76
all 8351
imp 8352 76
imp 8353 76
all 8354
imp 8355 76
= 1455 2662
imp 8357 76
all 8358
imp 8359 76
imp 4935 6261
imp 8361 76
imp 8362 76
imp 4870 8363
imp 8364 76
imp 8365 76
all 8366
imp 8367 76
imp 8368 76
all 8369
imp 8370 76
imp 8371 76
all 8372
imp 8373 76
imp 8374 76
all 8375
imp 8376 76
imp 8377 76
all 8378
imp 8379 76
imp 8360 8380
imp 8360 76
imp 8382 161
imp 8383 76
imp 8381 8384
imp 8385 76
imp 8386 830
imp 8387 76
imp 8388 76
imp 296 8389
imp 8390 76
imp 8391 76
all 8392
imp 8393 76
imp 8394 76
all 8395
imp 8396 76
imp 1452 8397
all 8398
imp 8399 76
imp 1448 8400
imp 8401 76
imp 8402 76
imp 332 8403
imp 8404 76
imp 8405 76
all 8406
imp 8407 76
imp 8408 76
all 8409
imp 8410 76
imp 8411 1736
imp 8412 76
imp 8413 76
imp 8356 8414
imp 8415 76
imp 8416 76
all 8417
imp 8418 76
imp 8419 76
all 8420
imp 8421 76
imp 8196 8422
all 8423
all 8424
all 8425
spec 6573 351 6834
spec 8426 372 8427
spec 8123 351 8428
spec 7799 200 8429
spec 7576 99 8430
mp 7194 8431 3864
+ 114 99
= 200 8433
+ 200 114
= 529 8435
= 199 1200
imp 8437 76
all 8438
imp 8439 76
+ 1205 114
= 17 8441
imp 8442 76
all 8443
imp 8444 76
imp 8445 76
imp 8440 8446
imp 8447 76
= 17 389
* 1878 486
* 8450 726
= 1 8451
imp 8449 8452
imp 8449 76
imp 8454 161
imp 8455 76
imp 8453 8456
imp 8457 76
imp 8458 830
imp 8459 76
imp 8460 76
imp 296 8461
imp 8462 76
imp 8463 76
all 8464
imp 8465 76
imp 8466 76
all 8467
imp 8468 76
imp 1217 8469
all 8470
imp 8471 76
imp 8448 8472
imp 8473 76
imp 8474 76
imp 332 8475
imp 8476 76
imp 8477 76
all 8478
imp 8479 76
imp 8480 76
all 8481
imp 8482 76
= 350 588
* 2635 410
* 8485 367
= 1 8486
imp 8484 8487
imp 8484 76
imp 8489 161
imp 8490 76
imp 8488 8491
imp 8492 76
= 529 8
imp 8494 76
imp 8493 8495
imp 8496 76
imp 8497 76
imp 8483 8498
imp 8499 76
imp 8500 76
all 8501
imp 8502 76
imp 8503 76
all 8504
+ 1433 1
= 8506 2617
imp 8507 76
all 8508
imp 8509 76
+ 2622 387
= 17 8511
imp 8512 76
all 8513
imp 8514 76
imp 8515 76
imp 8510 8516
imp 8517 76
= 17 486
* 1632 376
* 8520 588
= 1 8521
imp 8519 8522
imp 8519 76
imp 8524 161
imp 8525 76
imp 8523 8526
imp 8527 76
imp 8528 830
imp 8529 76
imp 8530 76
imp 296 8531
imp 8532 76
imp 8533 76
all 8534
imp 8535 76
imp 8536 76
all 8537
imp 8538 76
imp 2634 8539
all 8540
imp 8541 76
imp 8518 8542
imp 8543 76
imp 8544 76
imp 332 8545
imp 8546 76
imp 8547 76
all 8548
imp 8549 76
imp 8550 76
all 8551
imp 8552 76
= 333 1852
imp 8554 76
all 8555
imp 8556 76
+ 1857 99
= 17 8558
imp 8559 76
all 8560
imp 8561 76
imp 8562 76
imp 8557 8563
imp 8564 76
= 17 702
* 1475 726
* 8567 376
= 1 8568
imp 8566 8569
imp 8566 76
imp 8571 161
imp 8572 76
imp 8570 8573
imp 8574 76
imp 8575 830
imp 8576 76
imp 8577 76
imp 296 8578
imp 8579 76
imp 8580 76
all 8581
imp 8582 76
imp 8583 76
all 8584
imp 8585 76
imp 1869 8586
all 8587
imp 8588 76
imp 8565 8589
imp 8590 76
imp 8591 76
imp 332 8592
imp 8593 76
imp 8594 76
all 8595
imp 8596 76
imp 8597 76
all 8598
imp 8599 76
* 2635 5
s 8601
= 199 8602
imp 8603 76
all 8604
imp 8605 76
* 1 8602
+ 8607 114
= 17 8608
imp 8609 76
all 8610
imp 8611 76
imp 8612 76
imp 8606 8613
imp 8614 76
= 7 376
imp 8616 76
all 8617
imp 8618 76
= 17 382
* 402 702
* 8621 486
= 1 8622
imp 8620 8623
imp 8620 76
imp 8625 161
imp 8626 76
imp 8624 8627
imp 8628 76
imp 8629 830
imp 8630 76
imp 8631 76
imp 296 8632
imp 8633 76
imp 8634 76
all 8635
imp 8636 76
imp 8637 76
all 8638
imp 8639 76
imp 8619 8640
all 8641
imp 8642 76
imp 8615 8643
imp 8644 76
imp 8645 76
imp 332 8646
imp 8647 76
imp 8648 76
all 8649
imp 8650 76
imp 8651 76
all 8652
imp 8653 76
= 367 376
* 494 1197
* 8656 410
= 1 8657
imp 8655 8658
imp 8655 76
imp 8660 161
imp 8661 76
imp 8659 8662
imp 8663 76
imp 8664 1736
imp 8665 76
imp 8666 76
imp 8654 8667
imp 8668 76
imp 8669 76
all 8670
imp 8671 76
imp 8672 76
all 8673
imp 8674 76
imp 8600 8675
imp 944 8469
all 8677
imp 8678 76
imp 940 8679
imp 8680 76
imp 8681 76
imp 332 8682
imp 8683 76
imp 8684 76
all 8685
imp 8686 76
imp 8687 76
all 8688
imp 8689 76
= 17 756
* 984 389
* 8692 702
= 1 8693
imp 8691 8694
imp 8691 76
imp 8696 161
imp 8697 76
imp 8695 8698
imp 8699 76
imp 8700 830
imp 8701 76
imp 8702 76
imp 296 8703
imp 8704 76
imp 8705 76
all 8706
imp 8707 76
imp 8708 76
all 8709
imp 8710 76
imp 1196 8711
all 8712
imp 8713 76
imp 1192 8714
imp 8715 76
imp 8716 76
imp 332 8717
imp 8718 76
imp 8719 76
all 8720
imp 8721 76
imp 8722 76
all 8723
imp 8724 76
= 99 726
* 727 588
* 8727 1197
= 1 8728
imp 8726 8729
imp 8726 76
imp 8731 161
imp 8732 76
imp 8730 8733
imp 8734 76
imp 8735 1736
imp 8736 76
imp 8737 76
imp 8725 8738
imp 8739 76
imp 8740 76
all 8741
imp 8742 76
imp 8743 76
all 8744
imp 8745 76
imp 8690 8746
all 8747
imp 8620 1757
imp 8749 8627
imp 8750 76
imp 8751 830
imp 8752 76
imp 8753 76
imp 296 8754
imp 8755 76
imp 8756 76
all 8757
imp 8758 76
imp 8759 76
all 8760
imp 8761 76
imp 944 8762
all 8763
imp 8764 76
imp 940 8765
imp 8766 76
imp 8767 76
imp 332 8768
imp 8769 76
imp 8770 76
all 8771
imp 8772 76
imp 8773 76
all 8774
imp 8775 76
= 17 637
imp 8777 1790
imp 8777 76
imp 8779 161
imp 8780 76
imp 8778 8781
imp 8782 76
imp 8783 830
imp 8784 76
imp 8785 76
imp 296 8786
imp 8787 76
imp 8788 76
all 8789
imp 8790 76
imp 8791 76
all 8792
imp 8793 76
imp 1196 8794
all 8795
imp 8796 76
imp 1192 8797
imp 8798 76
imp 8799 76
imp 332 8800
imp 8801 76
imp 8802 76
all 8803
imp 8804 76
imp 8805 76
all 8806
imp 8807 76
= 99 486
imp 8809 1823
imp 8809 76
imp 8811 161
imp 8812 76
imp 8810 8813
imp 8814 76
imp 8815 1736
imp 8816 76
imp 8817 76
imp 8808 8818
imp 8819 76
imp 8820 76
all 8821
imp 8822 76
imp 8823 76
all 8824
imp 8825 76
imp 8776 8826
all 8827
all 8828
spec 1844 410 3864
spec 8829 3208 8830
spec 8748 387 8831
spec 8676 114 8832
mp 8553 8833 3864
+ 529 200
= 387 8835
+ 387 529
= 372 8837
= 200 122
= 114 25
+ 372 387
= 1 8841
refl 372
law 8843
subst 1790 372 8435 3864 8844
+ 1 387
= 8835 8846
= 1 372
refl 387
law 8849
subst 8848 387 6842 3864 8850
+ 8433 1
= 8835 8852
refl 529
law 8854
subst 1757 529 8 3864 8855
= 8835 1
+ 6842 8
+ 122 25
+ 120 122
= 8860 1
+ 17 99
+ 5 8862
+ 1 8863
+ 8433 18
= 1 8865
= 8865 1
+ 8862 13
+ 99 114
+ 5 17
+ 8869 8870
= 8871 1
+ 5 99
+ 1 8873
+ 17 8874
+ 17 114
+ 5 8876
+ 99 8877
= 8878 1
+ 17 8873
+ 1 8880
+ 99 8876
+ 5 8882
= 8883 8
+ 99 25
+ 17 100
= 8885 8886
+ 114 8
+ 5 115
= 8888 8889
all 8890
spec 34 17 3864
spec 8891 5 8892
spec 8887 99 8893
refl 8881
law 8895
subst 8884 8880 8863 8894 8896
+ 99 8
+ 5 100
= 8898 8899
spec 8891 1 8892
spec 8900 8873 8901
subst 8879 8881 8864 8897 8902
+ 99 13
+ 17 8904
+ 114 8870
+ 99 8906
= 8907 100
= 8906 1
+ 1 122
+ 5 120
= 8911 8
+ 1 114
= 115 8913
spec 15 99 3864
spec 8914 5 8915
refl 8910
law 8917
subst 8912 122 8873 8916 8918
+ 200 8
+ 200 1
+ 5 8921
= 8920 8922
all 8923
spec 34 99 3864
spec 8924 1 8925
spec 8890 5 8926
subst 8909 8910 8874 8919 8927
refl 8905
law 8929
subst 8908 8904 8874 8928 8930
+ 8869 1
+ 99 115
= 8932 8933
+ 114 5
+ 8935 1
= 8936 8888
all 8937
spec 23 17 3864
spec 8938 99 8939
spec 8934 13 8940
subst 8872 8905 8875 8931 8941
subst 8872 8875 8864 8903 8942
+ 8862 8
+ 8869 18
= 8945 8932
= 25 42
spec 15 5 3864
spec 8947 1 8948
refl 8944
law 8950
subst 8946 8 13 8949 8951
+ 1 18
= 8865 8953
spec 8914 17 8915
refl 8858
law 8956
subst 8954 6842 8862 8955 8957
subst 8867 8944 8868 8952 8958
subst 8867 8868 8864 8943 8959
subst 8866 8858 8864 8960 8957
+ 8873 42
+ 8876 8873
= 8963 1
+ 1 8862
+ 5 8965
all 8900
spec 34 5 3864
spec 8967 1 8968
spec 32 8862 8969
+ 99 42
+ 5 8971
+ 114 8873
+ 17 8973
= 8974 25
= 8973 1
+ 1 6842
+ 5 8433
= 8978 8
refl 8977
law 8980
subst 8979 6842 8862 8955 8981
spec 8890 17 8926
subst 8976 8977 8965 8982 8983
refl 8972
law 8985
subst 8975 8971 8965 8984 8986
+ 8876 1
+ 17 115
= 8988 8989
+ 122 1
= 8991 8898
all 8992
spec 23 5 3864
spec 8993 99 8994
spec 8990 42 8995
subst 8964 8972 8966 8987 8996
subst 8964 8966 8864 8970 8997
+ 8873 25
+ 8876 122
= 9000 8988
+ 1 99
= 100 9002
spec 15 17 3864
spec 9003 1 9004
refl 8999
law 9006
subst 9001 25 42 9005 9007
= 8860 8910
refl 8859
law 9010
subst 9009 122 8873 8916 9011
subst 8861 8999 8962 9008 9012
subst 8861 8962 8864 8998 9013
subst 8861 8864 8858 8961 9014
+ 1 200
= 9016 8860
refl 200
law 9018
subst 889 200 122 3864 9019
= 121 8860
= 1 200
refl 114
law 9023
subst 9022 114 25 3864 9024
subst 9021 25 114 9025 9011
subst 9017 122 200 9020 9026
subst 8857 8859 8858 9015 9027
refl 8435
law 9029
subst 8857 8435 8858 9028 9030
subst 8853 8 529 8856 9031
subst 8847 6842 387 8851 9032
subst 8842 8435 372 8845 9033
intro 9034
= 456 4764
imp 9036 76
all 9037
imp 9038 76
+ 4769 200
= 17 9040
imp 9041 76
all 9042
imp 9043 76
imp 9044 76
imp 9039 9045
imp 9046 76
+ 99 726
s 9048
+ 9049 1
= 9050 402
imp 9051 76
all 9052
imp 9053 76
= 456 756
imp 9055 76
all 9056
imp 9057 76
imp 9058 593
= 975 200
imp 9060 76
all 9061
imp 9062 76
+ 991 99
= 9064 372
= 199 1004
imp 9066 76
all 9067
imp 9068 76
+ 1009 114
= 17 9070
imp 9071 76
all 9072
imp 9073 76
imp 9074 76
imp 9069 9075
imp 9076 76
imp 9077 76
imp 1000 9078
imp 9079 76
imp 9080 76
imp 427 9081
imp 9082 76
imp 9083 76
all 9084
imp 9085 76
imp 9086 76
all 9087
imp 9088 76
imp 9089 677
imp 9090 76
imp 9091 76
imp 636 9092
imp 9093 76
imp 9094 76
imp 9065 9095
imp 9096 76
imp 9097 76
all 9098
imp 9099 76
imp 9100 76
all 9101
imp 9102 76
imp 9103 76
all 9104
imp 9105 76
imp 9106 76
all 9107
imp 9108 76
imp 9063 9109
imp 9110 76
imp 9059 9111
imp 9112 76
imp 4584 3365
all 9114
all 9115
imp 9116 4603
imp 9117 76
imp 9118 76
imp 427 9119
imp 9120 76
imp 9121 76
all 9122
imp 9123 76
imp 9124 76
all 9125
imp 9126 76
imp 9127 3038
imp 9128 76
imp 9129 76
imp 9113 9130
imp 9131 76
imp 9132 76
imp 3349 9133
imp 9134 76
imp 9135 76
imp 3284 9136
imp 9137 76
imp 9138 76
all 9139
imp 9140 76
imp 9141 76
all 9142
imp 9143 76
imp 9144 76
all 9145
imp 9146 76
imp 9147 76
all 9148
imp 9149 76
imp 9150 76
all 9151
imp 9152 76
imp 9054 9153
imp 9054 76
imp 9155 161
imp 9156 76
imp 9154 9157
imp 9158 76
imp 9159 830
imp 9160 76
imp 9161 76
imp 296 9162
imp 9163 76
imp 9164 76
all 9165
imp 9166 76
imp 9167 76
all 9168
imp 9169 76
imp 4781 9170
all 9171
imp 9172 76
imp 9047 9173
imp 9174 76
imp 9175 76
imp 332 9176
imp 9177 76
imp 9178 76
all 9179
imp 9180 76
imp 9181 76
all 9182
imp 9183 76
= 8506 4764
imp 9185 76
all 9186
imp 9187 76
+ 4769 387
= 17 9189
imp 9190 76
all 9191
imp 9192 76
imp 9193 76
imp 9188 9194
imp 9195 76
imp 9127 3397
imp 9197 76
imp 9198 76
imp 9113 9199
imp 9200 76
imp 9201 76
imp 3349 9202
imp 9203 76
imp 9204 76
imp 3284 9205
imp 9206 76
imp 9207 76
all 9208
imp 9209 76
imp 9210 76
all 9211
imp 9212 76
imp 9213 76
all 9214
imp 9215 76
imp 9216 76
all 9217
imp 9218 76
imp 9219 76
all 9220
imp 9221 76
imp 9054 9222
imp 9223 9157
imp 9224 76
imp 9225 830
imp 9226 76
imp 9227 76
imp 296 9228
imp 9229 76
imp 9230 76
all 9231
imp 9232 76
imp 9233 76
all 9234
imp 9235 76
imp 4781 9236
all 9237
imp 9238 76
imp 9196 9239
imp 9240 76
imp 9241 76
imp 332 9242
imp 9243 76
imp 9244 76
all 9245
imp 9246 76
imp 9247 76
all 9248
imp 9249 76
+ 945 1
= 9251 945
imp 9252 76
all 9253
imp 9254 76
+ 609 1
= 9256 609
imp 9257 76
all 9258
imp 9259 76
+ 755 1
= 9261 4341
imp 9262 76
all 9263
imp 9264 76
+ 4346 372
= 17 9266
imp 9267 76
all 9268
imp 9269 76
imp 9270 76
imp 9265 9271
imp 9272 76
+ 99 486
s 9274
+ 9275 1
= 9276 984
imp 9277 76
all 9278
imp 9279 76
= 456 637
imp 9281 76
all 9282
imp 9283 76
imp 9284 593
+ 637 1
= 9286 200
imp 9287 76
all 9288
imp 9289 76
+ 1338 99
= 9291 372
= 147 2191
imp 9293 76
all 9294
imp 9295 76
imp 9296 452
all 9297
all 9298
* 1893 5
s 9300
= 199 9301
imp 9302 76
all 9303
imp 9304 76
* 1 9301
+ 9306 114
= 17 9307
imp 9308 76
all 9309
imp 9310 76
imp 9311 76
imp 9305 9312
imp 9313 76
imp 9314 76
imp 9299 9315
imp 9316 76
imp 9317 76
imp 427 9318
imp 9319 76
imp 9320 76
all 9321
imp 9322 76
imp 9323 76
all 9324
imp 9325 76
imp 9326 677
imp 9327 76
imp 9328 76
imp 636 9329
imp 9330 76
imp 9331 76
imp 9292 9332
imp 9333 76
imp 9334 76
all 9335
imp 9336 76
imp 9337 76
all 9338
imp 9339 76
imp 9340 76
all 9341
imp 9342 76
imp 9343 76
all 9344
imp 9345 76
imp 9290 9346
imp 9347 76
imp 9285 9348
imp 9349 76
imp 1486 4374
all 9351
all 9352
imp 9353 5177
imp 9354 76
imp 9355 76
imp 427 9356
imp 9357 76
imp 9358 76
all 9359
imp 9360 76
imp 9361 76
all 9362
imp 9363 76
imp 9364 3583
imp 9365 76
imp 9366 76
imp 9350 9367
imp 9368 76
imp 9369 76
imp 3565 9370
imp 9371 76
imp 9372 76
imp 3500 9373
imp 9374 76
imp 9375 76
all 9376
imp 9377 76
imp 9378 76
all 9379
imp 9380 76
imp 9381 76
all 9382
imp 9383 76
imp 9384 76
all 9385
imp 9386 76
imp 9387 76
all 9388
imp 9389 76
imp 9280 9390
imp 9280 76
imp 9392 161
imp 9393 76
imp 9391 9394
imp 9395 76
imp 9396 830
imp 9397 76
imp 9398 76
imp 296 9399
imp 9400 76
imp 9401 76
all 9402
imp 9403 76
imp 9404 76
all 9405
imp 9406 76
imp 4358 9407
all 9408
imp 9409 76
imp 9273 9410
imp 9411 76
imp 9412 76
imp 332 9413
imp 9414 76
imp 9415 76
all 9416
imp 9417 76
imp 9418 76
all 9419
imp 9420 76
= 7095 4341
imp 9422 76
all 9423
imp 9424 76
+ 4346 529
= 17 9426
imp 9427 76
all 9428
imp 9429 76
imp 9430 76
imp 9425 9431
imp 9432 76
imp 9364 2289
imp 9434 76
imp 9435 76
imp 9350 9436
imp 9437 76
imp 9438 76
imp 3565 9439
imp 9440 76
imp 9441 76
imp 3500 9442
imp 9443 76
imp 9444 76
all 9445
imp 9446 76
imp 9447 76
all 9448
imp 9449 76
imp 9450 76
all 9451
imp 9452 76
imp 9453 76
all 9454
imp 9455 76
imp 9456 76
all 9457
imp 9458 76
imp 9280 9459
imp 9460 9394
imp 9461 76
imp 9462 830
imp 9463 76
imp 9464 76
imp 296 9465
imp 9466 76
imp 9467 76
all 9468
imp 9469 76
imp 9470 76
all 9471
imp 9472 76
imp 4358 9473
all 9474
imp 9475 76
imp 9433 9476
imp 9477 76
imp 9478 76
imp 332 9479
imp 9480 76
imp 9481 76
all 9482
imp 9483 76
imp 9484 76
all 9485
imp 9486 76
= 200 100
imp 8664 9488
imp 9487 9489
imp 9421 9490
imp 9260 9491
+ 1198 1
= 9493 1198
imp 9494 76
all 9495
imp 9496 76
+ 351 1
= 9498 4834
imp 9499 76
all 9500
imp 9501 76
+ 4839 350
= 17 9503
imp 9504 76
all 9505
imp 9506 76
imp 9507 76
imp 9502 9508
imp 9509 76
+ 99 702
s 9511
+ 9512 1
= 9513 2662
imp 9514 76
all 9515
imp 9516 76
= 456 412
imp 9518 76
all 9519
imp 9520 76
imp 9521 593
= 1228 200
imp 9523 76
all 9524
imp 9525 76
+ 457 99
= 9527 372
= 199 1255
imp 9529 76
all 9530
imp 9531 76
+ 1260 114
= 17 9533
imp 9534 76
all 9535
imp 9536 76
imp 9537 76
imp 9532 9538
imp 9539 76
imp 9540 76
imp 1252 9541
imp 9542 76
imp 9543 76
imp 427 9544
imp 9545 76
imp 9546 76
all 9547
imp 9548 76
imp 9549 76
all 9550
imp 9551 76
imp 9552 677
imp 9553 76
imp 9554 76
imp 636 9555
imp 9556 76
imp 9557 76
imp 9528 9558
imp 9559 76
imp 9560 76
all 9561
imp 9562 76
imp 9563 76
all 9564
imp 9565 76
imp 9566 76
all 9567
imp 9568 76
imp 9569 76
all 9570
imp 9571 76
imp 9526 9572
imp 9573 76
imp 9522 9574
imp 9575 76
imp 6957 4951
all 9577
all 9578
imp 9579 6976
imp 9580 76
imp 9581 76
imp 427 9582
imp 9583 76
imp 9584 76
all 9585
imp 9586 76
imp 9587 76
all 9588
imp 9589 76
imp 9590 3686
imp 9591 76
imp 9592 76
imp 9576 9593
imp 9594 76
imp 9595 76
imp 4935 9596
imp 9597 76
imp 9598 76
imp 4870 9599
imp 9600 76
imp 9601 76
all 9602
imp 9603 76
imp 9604 76
all 9605
imp 9606 76
imp 9607 76
all 9608
imp 9609 76
imp 9610 76
all 9611
imp 9612 76
imp 9613 76
all 9614
imp 9615 76
imp 9517 9616
imp 9517 76
imp 9618 161
imp 9619 76
imp 9617 9620
imp 9621 76
imp 9622 830
imp 9623 76
imp 9624 76
imp 296 9625
imp 9626 76
imp 9627 76
all 9628
imp 9629 76
imp 9630 76
all 9631
imp 9632 76
imp 4851 9633
all 9634
imp 9635 76
imp 9510 9636
imp 9637 76
imp 9638 76
imp 332 9639
imp 9640 76
imp 9641 76
all 9642
imp 9643 76
imp 9644 76
all 9645
imp 9646 76
= 199 4834
imp 9648 76
all 9649
imp 9650 76
+ 4839 114
= 17 9652
imp 9653 76
all 9654
imp 9655 76
imp 9656 76
imp 9651 9657
imp 9658 76
imp 9590 3397
imp 9660 76
imp 9661 76
imp 9576 9662
imp 9663 76
imp 9664 76
imp 4935 9665
imp 9666 76
imp 9667 76
imp 4870 9668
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
imp 9682 76
all 9683
imp 9684 76
imp 9517 9685
imp 9686 9620
imp 9687 76
imp 9688 830
imp 9689 76
imp 9690 76
imp 296 9691
imp 9692 76
imp 9693 76
all 9694
imp 9695 76
imp 9696 76
all 9697
imp 9698 76
imp 4851 9699
all 9700
imp 9701 76
imp 9659 9702
imp 9703 76
imp 9704 76
imp 332 9705
imp 9706 76
imp 9707 76
all 9708
imp 9709 76
imp 9710 76
all 9711
imp 9712 76
= 410 726
imp 9714 8729
imp 9714 76
imp 9716 161
imp 9717 76
imp 9715 9718
imp 9719 76
imp 9720 8494
imp 9713 9721
imp 9647 9722
imp 9497 9723
all 9724
+ 2635 1
= 9726 2635
imp 9727 76
all 9728
imp 9729 76
= 456 5327
imp 9731 76
all 9732
imp 9733 76
+ 5332 200
= 17 9735
imp 9736 76
all 9737
imp 9738 76
imp 9739 76
imp 9734 9740
imp 9741 76
+ 99 389
s 9743
+ 9744 1
= 9745 1237
imp 9746 76
all 9747
imp 9748 76
= 456 991
imp 9750 76
all 9751
imp 9752 76
imp 9753 593
+ 991 1
= 9755 200
imp 9756 76
all 9757
imp 9758 76
+ 1001 99
= 9760 372
= 147 2182
imp 9762 76
all 9763
imp 9764 76
imp 9765 452
all 9766
all 9767
* 2192 5
s 9769
= 199 9770
imp 9771 76
all 9772
imp 9773 76
* 1 9770
+ 9775 114
= 17 9776
imp 9777 76
all 9778
imp 9779 76
imp 9780 76
imp 9774 9781
imp 9782 76
imp 9783 76
imp 9768 9784
imp 9785 76
imp 9786 76
imp 427 9787
imp 9788 76
imp 9789 76
all 9790
imp 9791 76
imp 9792 76
all 9793
imp 9794 76
imp 9795 677
imp 9796 76
imp 9797 76
imp 636 9798
imp 9799 76
imp 9800 76
imp 9761 9801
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
imp 9812 76
all 9813
imp 9814 76
imp 9759 9815
imp 9816 76
imp 9754 9817
imp 9818 76
imp 432 5444
all 9820
all 9821
imp 9822 7438
imp 9823 76
imp 9824 76
imp 427 9825
imp 9826 76
imp 9827 76
all 9828
imp 9829 76
imp 9830 76
all 9831
imp 9832 76
imp 9833 5476
imp 9834 76
imp 9835 76
imp 9819 9836
imp 9837 76
imp 9838 76
imp 5428 9839
imp 9840 76
imp 9841 76
imp 5363 9842
imp 9843 76
imp 9844 76
all 9845
imp 9846 76
imp 9847 76
all 9848
imp 9849 76
imp 9850 76
all 9851
imp 9852 76
imp 9853 76
all 9854
imp 9855 76
imp 9856 76
all 9857
imp 9858 76
imp 9749 9859
imp 9749 76
imp 9861 161
imp 9862 76
imp 9860 9863
imp 9864 76
imp 9865 830
imp 9866 76
imp 9867 76
imp 296 9868
imp 9869 76
imp 9870 76
all 9871
imp 9872 76
imp 9873 76
all 9874
imp 9875 76
imp 5344 9876
all 9877
imp 9878 76
imp 9742 9879
imp 9880 76
imp 9881 76
imp 332 9882
imp 9883 76
imp 9884 76
all 9885
imp 9886 76
imp 9887 76
all 9888
imp 9889 76
= 199 5327
imp 9891 76
all 9892
imp 9893 76
+ 5332 114
= 17 9895
imp 9896 76
all 9897
imp 9898 76
imp 9899 76
imp 9894 9900
imp 9901 76
imp 9833 3583
imp 9903 76
imp 9904 76
imp 9819 9905
imp 9906 76
imp 9907 76
imp 5428 9908
imp 9909 76
imp 9910 76
imp 5363 9911
imp 9912 76
imp 9913 76
all 9914
imp 9915 76
imp 9916 76
all 9917
imp 9918 76
imp 9919 76
all 9920
imp 9921 76
imp 9922 76
all 9923
imp 9924 76
imp 9925 76
all 9926
imp 9927 76
imp 9749 9928
imp 9929 9863
imp 9930 76
imp 9931 830
imp 9932 76
imp 9933 76
imp 296 9934
imp 9935 76
imp 9936 76
all 9937
imp 9938 76
imp 9939 76
all 9940
imp 9941 76
imp 5344 9942
all 9943
imp 9944 76
imp 9902 9945
imp 9946 76
imp 9947 76
imp 332 9948
imp 9949 76
imp 9950 76
all 9951
imp 9952 76
imp 9953 76
all 9954
imp 9955 76
= 1197 486
imp 9957 8522
imp 9957 76
imp 9959 161
imp 9960 76
imp 9958 9961
imp 9962 76
imp 9963 1735
imp 9956 9964
imp 9890 9965
imp 9730 9966
all 9967
all 9968
= 199 494
imp 9970 76
all 9971
imp 9972 76
= 456 7311
imp 9974 76
all 9975
imp 9976 76
+ 7316 200
= 17 9978
imp 9979 76
all 9980
imp 9981 76
imp 9982 76
imp 9977 9983
imp 9984 76
= 1455 1490
imp 9986 76
all 9987
imp 9988 76
imp 1612 5785
all 9990
all 9991
imp 9992 1648
imp 9993 76
imp 9994 76
imp 427 9995
imp 9996 76
imp 9997 76
all 9998
imp 9999 76
imp 10000 76
all 10001
imp 10002 76
imp 10003 5817
imp 10004 76
imp 10005 76
imp 1608 10006
imp 10007 76
imp 10008 76
imp 5769 10009
imp 10010 76
imp 10011 76
imp 5704 10012
imp 10013 76
imp 10014 76
all 10015
imp 10016 76
imp 10017 76
all 10018
imp 10019 76
imp 10020 76
all 10021
imp 10022 76
imp 10023 76
all 10024
imp 10025 76
imp 10026 76
all 10027
imp 10028 76
imp 9989 10029
imp 9989 76
imp 10031 161
imp 10032 76
imp 10030 10033
imp 10034 76
imp 10035 830
imp 10036 76
imp 10037 76
imp 296 10038
imp 10039 76
imp 10040 76
all 10041
imp 10042 76
imp 10043 76
all 10044
imp 10045 76
imp 7328 10046
all 10047
imp 10048 76
imp 9985 10049
imp 10050 76
imp 10051 76
imp 332 10052
imp 10053 76
imp 10054 76
all 10055
imp 10056 76
imp 10057 76
all 10058
imp 10059 76
= 199 7311
imp 10061 76
all 10062
imp 10063 76
+ 7316 114
= 17 10065
imp 10066 76
all 10067
imp 10068 76
imp 10069 76
imp 10064 10070
imp 10071 76
imp 10003 3686
imp 10073 76
imp 10074 76
imp 1608 10075
imp 10076 76
imp 10077 76
imp 5769 10078
imp 10079 76
imp 10080 76
imp 5704 10081
imp 10082 76
imp 10083 76
all 10084
imp 10085 76
imp 10086 76
all 10087
imp 10088 76
imp 10089 76
all 10090
imp 10091 76
imp 10092 76
all 10093
imp 10094 76
imp 10095 76
all 10096
imp 10097 76
imp 9989 10098
imp 10099 10033
imp 10100 76
imp 10101 830
imp 10102 76
imp 10103 76
imp 296 10104
imp 10105 76
imp 10106 76
all 10107
imp 10108 76
imp 10109 76
all 10110
imp 10111 76
imp 7328 10112
all 10113
imp 10114 76
imp 10072 10115
imp 10116 76
imp 10117 76
imp 332 10118
imp 10119 76
imp 10120 76
all 10121
imp 10122 76
imp 10123 76
all 10124
imp 10125 76
= 99 702
imp 10127 8569
imp 10127 76
imp 10129 161
imp 10130 76
imp 10128 10131
imp 10132 76
imp 10133 1735
imp 10126 10134
imp 10060 10135
imp 9973 10136
all 10137
all 10138
all 10139
spec 10140 350 3864
spec 9969 114 10141
spec 9725 17 10142
spec 9492 1 10143
spec 79 351 3864
mp 9255 10144 10145
mp 9250 10146 3864
mp 9184 10147 3864
mp 8493 10148 3864
mp 8840 9035 10149
intro 10150
= 7095 1200
imp 10152 76
all 10153
imp 10154 76
+ 1205 529
= 17 10156
imp 10157 76
all 10158
imp 10159 76
imp 10160 76
imp 10155 10161
imp 10162 76
imp 1217 7704
all 10164
imp 10165 76
imp 10163 10166
imp 10167 76
imp 10168 76
imp 332 10169
imp 10170 76
imp 10171 76
all 10172
imp 10173 76
imp 10174 76
all 10175
imp 10176 76
= 9261 1200
imp 10178 76
all 10179
imp 10180 76
+ 1205 372
= 17 10182
imp 10183 76
all 10184
imp 10185 76
imp 10186 76
imp 10181 10187
imp 10188 76
imp 7639 6169
imp 10190 76
imp 10191 76
imp 701 10192
imp 10193 76
imp 10194 76
imp 6151 10195
imp 10196 76
imp 10197 76
imp 6086 10198
imp 10199 76
imp 10200 76
all 10201
imp 10202 76
imp 10203 76
all 10204
imp 10205 76
imp 10206 76
all 10207
imp 10208 76
imp 10209 76
all 10210
imp 10211 76
imp 10212 76
all 10213
imp 10214 76
imp 6071 10215
imp 10216 6199
imp 10217 76
imp 10218 830
imp 10219 76
imp 10220 76
imp 296 10221
imp 10222 76
imp 10223 76
all 10224
imp 10225 76
imp 10226 76
all 10227
imp 10228 76
imp 7609 10229
all 10230
imp 10231 76
imp 7605 10232
imp 10233 76
imp 10234 76
imp 332 10235
imp 10236 76
imp 10237 76
all 10238
imp 10239 76
imp 10240 76
all 10241
imp 10242 76
imp 10243 830
imp 10244 76
imp 10245 76
imp 296 10246
imp 10247 76
imp 10248 76
all 10249
imp 10250 76
imp 10251 76
all 10252
imp 10253 76
imp 1217 10254
all 10255
imp 10256 76
imp 10189 10257
imp 10258 76
imp 10259 76
imp 332 10260
imp 10261 76
imp 10262 76
all 10263
imp 10264 76
imp 10265 76
all 10266
imp 10267 76
= 9498 8602
imp 10269 76
all 10270
imp 10271 76
+ 8607 350
= 17 10273
imp 10274 76
all 10275
imp 10276 76
imp 10277 76
imp 10272 10278
imp 10279 76
* 2956 5
s 10281
= 333 10282
imp 10283 76
all 10284
imp 10285 76
* 1 10282
+ 10287 99
= 17 10288
imp 10289 76
all 10290
imp 10291 76
imp 10292 76
imp 10286 10293
imp 10294 76
= 7 1490
imp 10296 76
all 10297
imp 10298 76
imp 7952 6424
imp 10300 76
imp 10301 76
imp 701 10302
imp 10303 76
imp 10304 76
imp 7922 10305
imp 10306 76
imp 10307 76
imp 7857 10308
imp 10309 76
imp 10310 76
all 10311
imp 10312 76
imp 10313 76
all 10314
imp 10315 76
imp 10316 76
all 10317
imp 10318 76
imp 10319 76
all 10320
imp 10321 76
imp 10322 76
all 10323
imp 10324 76
imp 7842 10325
imp 10326 7982
imp 10327 76
imp 10328 830
imp 10329 76
imp 10330 76
imp 296 10331
imp 10332 76
imp 10333 76
all 10334
imp 10335 76
imp 10336 76
all 10337
imp 10338 76
imp 10299 10339
all 10340
imp 10341 76
imp 10295 10342
imp 10343 76
imp 10344 76
imp 332 10345
imp 10346 76
imp 10347 76
all 10348
imp 10349 76
imp 10350 76
all 10351
imp 10352 76
imp 10353 830
imp 10354 76
imp 10355 76
imp 296 10356
imp 10357 76
imp 10358 76
all 10359
imp 10360 76
imp 10361 76
all 10362
imp 10363 76
imp 8619 10364
all 10365
imp 10366 76
imp 10280 10367
imp 10368 76
imp 10369 76
imp 332 10370
imp 10371 76
imp 10372 76
all 10373
imp 10374 76
imp 10375 76
all 10376
imp 10377 76
= 8506 8602
imp 10379 76
all 10380
imp 10381 76
+ 8607 387
= 17 10383
imp 10384 76
all 10385
imp 10386 76
imp 10387 76
imp 10382 10388
imp 10389 76
imp 10299 7995
all 10391
imp 10392 76
imp 10295 10393
imp 10394 76
imp 10395 76
imp 332 10396
imp 10397 76
imp 10398 76
all 10399
imp 10400 76
imp 10401 76
all 10402
imp 10403 76
imp 10404 830
imp 10405 76
imp 10406 76
imp 296 10407
imp 10408 76
imp 10409 76
all 10410
imp 10411 76
imp 10412 76
all 10413
imp 10414 76
imp 8619 10415
all 10416
imp 10417 76
imp 10390 10418
imp 10419 76
imp 10420 76
imp 332 10421
imp 10422 76
imp 10423 76
all 10424
imp 10425 76
imp 10426 76
all 10427
imp 10428 76
= 333 8602
imp 10430 76
all 10431
imp 10432 76
+ 8607 99
= 17 10434
imp 10435 76
all 10436
imp 10437 76
imp 10438 76
imp 10433 10439
imp 10440 76
imp 10441 8643
imp 10442 76
imp 10443 76
imp 332 10444
imp 10445 76
imp 10446 76
all 10447
imp 10448 76
imp 10449 76
all 10450
imp 10451 76
= 529 115
imp 10452 10453
imp 10429 10454
imp 10378 10455
= 9251 496
imp 10457 76
all 10458
imp 10459 76
+ 501 367
= 17 10461
imp 10462 76
all 10463
imp 10464 76
imp 10465 76
imp 10460 10466
imp 10467 76
= 7 726
imp 10469 76
all 10470
imp 10471 76
* 2174 5
s 10473
= 333 10474
imp 10475 76
all 10476
imp 10477 76
* 1 10474
+ 10479 99
= 17 10480
imp 10481 76
all 10482
imp 10483 76
imp 10484 76
imp 10478 10485
imp 10486 76
= 7 2671
imp 10488 76
all 10489
imp 10490 76
* 5 4878
s 10492
+ 10493 1
= 10494 438
imp 10495 76
all 10496
imp 10497 76
+ 443 10492
= 114 10499
imp 10500 76
all 10501
imp 10502 76
imp 10503 76
imp 10498 10504
imp 10505 76
imp 267 10506
imp 706 10507
all 10508
all 10509
imp 10510 743
imp 10511 76
imp 10512 76
imp 427 10513
imp 10514 76
imp 10515 76
all 10516
imp 10517 76
imp 10518 76
all 10519
imp 10520 76
* 755 4878
s 10522
= 7 10523
imp 10524 76
all 10525
imp 10526 76
* 1 10523
+ 10528 5
= 5371 10529
imp 10530 76
all 10531
imp 10532 76
imp 10533 76
imp 10527 10534
imp 10535 76
imp 10536 776
imp 10537 76
imp 10538 76
imp 10521 10539
imp 10540 76
imp 10541 76
imp 701 10542
imp 10543 76
imp 10544 76
imp 8280 10545
imp 10546 76
imp 10547 76
imp 8215 10548
imp 10549 76
imp 10550 76
all 10551
imp 10552 76
imp 10553 76
all 10554
imp 10555 76
imp 10556 76
all 10557
imp 10558 76
imp 10559 76
all 10560
imp 10561 76
imp 10562 76
all 10563
imp 10564 76
imp 8200 10565
imp 10566 8304
imp 10567 76
imp 10568 830
imp 10569 76
imp 10570 76
imp 296 10571
imp 10572 76
imp 10573 76
all 10574
imp 10575 76
imp 10576 76
all 10577
imp 10578 76
imp 10491 10579
all 10580
imp 10581 76
imp 10487 10582
imp 10583 76
imp 10584 76
imp 332 10585
imp 10586 76
imp 10587 76
all 10588
imp 10589 76
imp 10590 76
all 10591
imp 10592 76
imp 10593 830
imp 10594 76
imp 10595 76
imp 296 10596
imp 10597 76
imp 10598 76
all 10599
imp 10600 76
imp 10601 76
all 10602
imp 10603 76
imp 10472 10604
all 10605
imp 10606 76
imp 10468 10607
imp 10608 76
imp 10609 76
imp 332 10610
imp 10611 76
imp 10612 76
all 10613
imp 10614 76
imp 10615 76
all 10616
imp 10617 76
imp 10521 6169
imp 10619 76
imp 10620 76
imp 701 10621
imp 10622 76
imp 10623 76
imp 8280 10624
imp 10625 76
imp 10626 76
imp 8215 10627
imp 10628 76
imp 10629 76
all 10630
imp 10631 76
imp 10632 76
all 10633
imp 10634 76
imp 10635 76
all 10636
imp 10637 76
imp 10638 76
all 10639
imp 10640 76
imp 10641 76
all 10642
imp 10643 76
imp 8200 10644
imp 10645 8304
imp 10646 76
imp 10647 830
imp 10648 76
imp 10649 76
imp 296 10650
imp 10651 76
imp 10652 76
all 10653
imp 10654 76
imp 10655 76
all 10656
imp 10657 76
imp 10491 10658
all 10659
imp 10660 76
imp 10487 10661
imp 10662 76
imp 10663 76
imp 332 10664
imp 10665 76
imp 10666 76
all 10667
imp 10668 76
imp 10669 76
all 10670
imp 10671 76
imp 10672 830
imp 10673 76
imp 10674 76
imp 296 10675
imp 10676 76
imp 10677 76
all 10678
imp 10679 76
imp 10680 76
all 10681
imp 10682 76
imp 10472 10683
all 10684
imp 10685 76
imp 509 10686
imp 10687 76
imp 10688 76
imp 332 10689
imp 10690 76
imp 10691 76
all 10692
imp 10693 76
imp 10694 76
all 10695
imp 10696 76
= 333 496
imp 10698 76
all 10699
imp 10700 76
+ 501 99
= 17 10702
imp 10703 76
all 10704
imp 10705 76
imp 10706 76
imp 10701 10707
imp 10708 76
imp 10472 8711
all 10710
imp 10711 76
imp 10709 10712
imp 10713 76
imp 10714 76
imp 332 10715
imp 10716 76
imp 10717 76
all 10718
imp 10719 76
imp 10720 76
all 10721
imp 10722 76
= 387 8
imp 10723 10724
imp 10697 10725
imp 10618 10726
all 10727
= 456 729
imp 10729 76
all 10730
imp 10731 76
+ 734 200
= 17 10733
imp 10734 76
all 10735
imp 10736 76
imp 10737 76
imp 10732 10738
imp 10739 76
= 7 486
imp 10741 76
all 10742
imp 10743 76
= 333 2674
imp 10745 76
all 10746
imp 10747 76
+ 2679 99
= 17 10749
imp 10750 76
all 10751
imp 10752 76
imp 10753 76
imp 10748 10754
imp 10755 76
= 7 458
imp 10757 76
all 10758
imp 10759 76
= 375 1893
imp 10761 76
all 10762
imp 10763 76
= 381 3293
imp 10765 76
all 10766
imp 10767 76
= 388 2183
imp 10768 10769
+ 3293 1
= 10771 372
imp 10772 76
all 10773
imp 10774 76
imp 10775 397
imp 10776 76
imp 10770 10777
imp 10778 76
+ 4887 1
= 10780 372
imp 10781 76
all 10782
imp 10783 76
imp 10784 408
= 411 5372
v n40
s 10787
= 147 10788
imp 10789 76
all 10790
imp 10791 76
imp 10792 452
all 10793
all 10794
s 7866
* 10796 5
s 10797
= 456 10798
imp 10799 76
all 10800
imp 10801 76
* 1 10798
+ 10803 200
= 17 10804
imp 10805 76
all 10806
imp 10807 76
imp 10808 76
imp 10802 10809
imp 10810 76
imp 10811 76
imp 10795 10812
imp 10813 76
imp 10814 76
imp 427 10815
imp 10816 76
imp 10817 76
all 10818
imp 10819 76
imp 10820 76
all 10821
imp 10822 76
imp 10823 566
imp 10824 76
imp 10825 76
imp 10786 10826
imp 10827 76
imp 10828 76
all 10829
imp 10830 76
imp 10831 76
all 10832
imp 10833 76
imp 10834 76
all 10835
imp 10836 76
imp 10837 76
all 10838
imp 10839 76
imp 10768 10840
imp 10841 76
imp 10785 10842
imp 10843 76
* 5 5371
s 10845
+ 10846 1
= 10847 438
imp 10848 76
all 10849
imp 10850 76
+ 443 10845
= 114 10852
imp 10853 76
all 10854
imp 10855 76
imp 10856 76
imp 10851 10857
imp 10858 76
imp 267 10859
imp 706 10860
all 10861
all 10862
imp 10863 743
imp 10864 76
imp 10865 76
imp 427 10866
imp 10867 76
imp 10868 76
all 10869
imp 10870 76
imp 10871 76
all 10872
imp 10873 76
* 755 5371
s 10875
= 7 10876
imp 10877 76
all 10878
imp 10879 76
* 1 10876
+ 10881 5
= 5712 10882
imp 10883 76
all 10884
imp 10885 76
imp 10886 76
imp 10880 10887
imp 10888 76
imp 10889 776
imp 10890 76
imp 10891 76
imp 10874 10892
imp 10893 76
imp 10894 76
imp 701 10895
imp 10896 76
imp 10897 76
imp 10844 10898
imp 10899 76
imp 10900 76
imp 10779 10901
imp 10902 76
imp 10903 76
all 10904
imp 10905 76
imp 10906 76
all 10907
imp 10908 76
imp 10909 76
all 10910
imp 10911 76
imp 10912 76
all 10913
imp 10914 76
imp 10915 76
all 10916
imp 10917 76
imp 10764 10918
imp 10764 76
imp 10920 161
imp 10921 76
imp 10919 10922
imp 10923 76
imp 10924 830
imp 10925 76
imp 10926 76
imp 296 10927
imp 10928 76
imp 10929 76
all 10930
imp 10931 76
imp 10932 76
all 10933
imp 10934 76
imp 10760 10935
all 10936
imp 10937 76
imp 10756 10938
imp 10939 76
imp 10940 76
imp 332 10941
imp 10942 76
imp 10943 76
all 10944
imp 10945 76
imp 10946 76
all 10947
imp 10948 76
imp 10949 830
imp 10950 76
imp 10951 76
imp 296 10952
imp 10953 76
imp 10954 76
all 10955
imp 10956 76
imp 10957 76
all 10958
imp 10959 76
imp 10744 10960
all 10961
imp 10962 76
imp 10740 10963
imp 10964 76
imp 10965 76
imp 332 10966
imp 10967 76
imp 10968 76
all 10969
imp 10970 76
imp 10971 76
all 10972
imp 10973 76
imp 10874 6424
imp 10975 76
imp 10976 76
imp 701 10977
imp 10978 76
imp 10979 76
imp 10844 10980
imp 10981 76
imp 10982 76
imp 10779 10983
imp 10984 76
imp 10985 76
all 10986
imp 10987 76
imp 10988 76
all 10989
imp 10990 76
imp 10991 76
all 10992
imp 10993 76
imp 10994 76
all 10995
imp 10996 76
imp 10997 76
all 10998
imp 10999 76
imp 10764 11000
imp 11001 10922
imp 11002 76
imp 11003 830
imp 11004 76
imp 11005 76
imp 296 11006
imp 11007 76
imp 11008 76
all 11009
imp 11010 76
imp 11011 76
all 11012
imp 11013 76
imp 10760 11014
all 11015
imp 11016 76
imp 10756 11017
imp 11018 76
imp 11019 76
imp 332 11020
imp 11021 76
imp 11022 76
all 11023
imp 11024 76
imp 11025 76
all 11026
imp 11027 76
imp 11028 830
imp 11029 76
imp 11030 76
imp 296 11031
imp 11032 76
imp 11033 76
all 11034
imp 11035 76
imp 11036 76
all 11037
imp 11038 76
imp 10744 11039
all 11040
imp 11041 76
imp 742 11042
imp 11043 76
imp 11044 76
imp 332 11045
imp 11046 76
imp 11047 76
all 11048
imp 11049 76
imp 11050 76
all 11051
imp 11052 76
= 333 729
imp 11054 76
all 11055
imp 11056 76
+ 734 99
= 17 11058
imp 11059 76
all 11060
imp 11061 76
imp 11062 76
imp 11057 11063
imp 11064 76
* 2662 382
* 11066 389
= 1 11067
imp 8777 11068
imp 11069 8781
imp 11070 76
imp 11071 830
imp 11072 76
imp 11073 76
imp 296 11074
imp 11075 76
imp 11076 76
all 11077
imp 11078 76
imp 11079 76
all 11080
imp 11081 76
imp 10744 11082
all 11083
imp 11084 76
imp 11065 11085
imp 11086 76
imp 11087 76
imp 332 11088
imp 11089 76
imp 11090 76
all 11091
imp 11092 76
imp 11093 76
all 11094
imp 11095 76
imp 11096 1735
imp 11053 11097
imp 10974 11098
all 11099
all 11100
= 199 376
imp 11102 76
all 11103
imp 11104 76
imp 11105 10136
all 11106
all 11107
all 11108
all 11109
= 456 727
imp 11111 76
all 11112
imp 11113 76
= 7095 7592
imp 11115 76
all 11116
imp 11117 76
+ 7597 529
= 17 11119
imp 11120 76
all 11121
imp 11122 76
imp 11123 76
imp 11118 11124
imp 11125 76
+ 99 367
s 11127
+ 11128 1
= 11129 2671
imp 11130 76
all 11131
imp 11132 76
= 456 726
imp 11134 76
all 11135
imp 11136 76
imp 11137 593
+ 726 1
= 11139 200
imp 11140 76
all 11141
imp 11142 76
+ 389 99
= 11144 372
imp 7477 452
all 11146
all 11147
imp 11148 7496
imp 11149 76
imp 11150 76
imp 427 11151
imp 11152 76
imp 11153 76
all 11154
imp 11155 76
imp 11156 76
all 11157
imp 11158 76
imp 11159 677
imp 11160 76
imp 11161 76
imp 636 11162
imp 11163 76
imp 11164 76
imp 11145 11165
imp 11166 76
imp 11167 76
all 11168
imp 11169 76
imp 11170 76
all 11171
imp 11172 76
imp 11173 76
all 11174
imp 11175 76
imp 11176 76
all 11177
imp 11178 76
imp 11143 11179
imp 11180 76
imp 11138 11181
imp 11182 76
= 147 382
imp 11184 76
all 11185
imp 11186 76
imp 11187 7625
all 11188
all 11189
* 1475 5
s 11191
= 199 11192
imp 11193 76
all 11194
imp 11195 76
* 1 11192
+ 11197 114
= 17 11198
imp 11199 76
all 11200
imp 11201 76
imp 11202 76
imp 11196 11203
imp 11204 76
imp 11205 76
imp 11190 11206
imp 11207 76
imp 11208 76
imp 427 11209
imp 11210 76
imp 11211 76
all 11212
imp 11213 76
imp 11214 76
all 11215
imp 11216 76
imp 11217 6169
imp 11218 76
imp 11219 76
imp 11183 11220
imp 11221 76
imp 11222 76
imp 6151 11223
imp 11224 76
imp 11225 76
imp 6086 11226
imp 11227 76
imp 11228 76
all 11229
imp 11230 76
imp 11231 76
all 11232
imp 11233 76
imp 11234 76
all 11235
imp 11236 76
imp 11237 76
all 11238
imp 11239 76
imp 11240 76
all 11241
imp 11242 76
imp 11133 11243
imp 11133 76
imp 11245 161
imp 11246 76
imp 11244 11247
imp 11248 76
imp 11249 830
imp 11250 76
imp 11251 76
imp 296 11252
imp 11253 76
imp 11254 76
all 11255
imp 11256 76
imp 11257 76
all 11258
imp 11259 76
imp 7609 11260
all 11261
imp 11262 76
imp 11126 11263
imp 11264 76
imp 11265 76
imp 332 11266
imp 11267 76
imp 11268 76
all 11269
imp 11270 76
imp 11271 76
all 11272
imp 11273 76
= 456 7592
imp 11275 76
all 11276
imp 11277 76
+ 7597 200
= 17 11279
imp 11280 76
all 11281
imp 11282 76
imp 11283 76
imp 11278 11284
imp 11285 76
imp 11217 5476
imp 11287 76
imp 11288 76
imp 11183 11289
imp 11290 76
imp 11291 76
imp 6151 11292
imp 11293 76
imp 11294 76
imp 6086 11295
imp 11296 76
imp 11297 76
all 11298
imp 11299 76
imp 11300 76
all 11301
imp 11302 76
imp 11303 76
all 11304
imp 11305 76
imp 11306 76
all 11307
imp 11308 76
imp 11309 76
all 11310
imp 11311 76
imp 11133 11312
imp 11313 11247
imp 11314 76
imp 11315 830
imp 11316 76
imp 11317 76
imp 296 11318
imp 11319 76
imp 11320 76
all 11321
imp 11322 76
imp 11323 76
all 11324
imp 11325 76
imp 7609 11326
all 11327
imp 11328 76
imp 11286 11329
imp 11330 76
imp 11331 76
imp 332 11332
imp 11333 76
imp 11334 76
all 11335
imp 11336 76
imp 11337 76
all 11338
imp 11339 76
= 114 389
imp 11341 8452
imp 11341 76
imp 11343 161
imp 11344 76
imp 11342 11345
imp 11346 76
= 99 25
imp 11347 11348
imp 11340 11349
imp 11274 11350
imp 11114 11351
= 7095 1632
imp 11353 76
all 11354
imp 11355 76
= 8506 10282
imp 11357 76
all 11358
imp 11359 76
+ 10287 387
= 17 11361
imp 11362 76
all 11363
imp 11364 76
imp 11365 76
imp 11360 11366
imp 11367 76
= 4490 458
imp 11369 76
all 11370
imp 11371 76
imp 4642 7938
all 11373
all 11374
imp 11375 4661
imp 11376 76
imp 11377 76
imp 427 11378
imp 11379 76
imp 11380 76
all 11381
imp 11382 76
imp 11383 76
all 11384
imp 11385 76
imp 11386 6424
imp 11387 76
imp 11388 76
imp 4638 11389
imp 11390 76
imp 11391 76
imp 7922 11392
imp 11393 76
imp 11394 76
imp 7857 11395
imp 11396 76
imp 11397 76
all 11398
imp 11399 76
imp 11400 76
all 11401
imp 11402 76
imp 11403 76
all 11404
imp 11405 76
imp 11406 76
all 11407
imp 11408 76
imp 11409 76
all 11410
imp 11411 76
imp 11372 11412
imp 11372 76
imp 11414 161
imp 11415 76
imp 11413 11416
imp 11417 76
imp 11418 830
imp 11419 76
imp 11420 76
imp 296 11421
imp 11422 76
imp 11423 76
all 11424
imp 11425 76
imp 11426 76
all 11427
imp 11428 76
imp 10299 11429
all 11430
imp 11431 76
imp 11368 11432
imp 11433 76
imp 11434 76
imp 332 11435
imp 11436 76
imp 11437 76
all 11438
imp 11439 76
imp 11440 76
all 11441
imp 11442 76
= 199 10282
imp 11444 76
all 11445
imp 11446 76
+ 10287 114
= 17 11448
imp 11449 76
all 11450
imp 11451 76
imp 11452 76
imp 11447 11453
imp 11454 76
imp 11386 5817
imp 11456 76
imp 11457 76
imp 4638 11458
imp 11459 76
imp 11460 76
imp 7922 11461
imp 11462 76
imp 11463 76
imp 7857 11464
imp 11465 76
imp 11466 76
all 11467
imp 11468 76
imp 11469 76
all 11470
imp 11471 76
imp 11472 76
all 11473
imp 11474 76
imp 11475 76
all 11476
imp 11477 76
imp 11478 76
all 11479
imp 11480 76
imp 11372 11481
imp 11482 11416
imp 11483 76
imp 11484 830
imp 11485 76
imp 11486 76
imp 296 11487
imp 11488 76
imp 11489 76
all 11490
imp 11491 76
imp 11492 76
all 11493
imp 11494 76
imp 10299 11495
all 11496
imp 11497 76
imp 11455 11498
imp 11499 76
imp 11500 76
imp 332 11501
imp 11502 76
imp 11503 76
all 11504
imp 11505 76
imp 11506 76
all 11507
imp 11508 76
= 200 382
imp 11510 8623
imp 11510 76
imp 11512 161
imp 11513 76
imp 11511 11514
imp 11515 76
imp 11516 4730
imp 11509 11517
imp 11443 11518
imp 11356 11519
all 11520
= 8506 1475
imp 11522 76
all 11523
imp 11524 76
= 456 10474
imp 11526 76
all 11527
imp 11528 76
+ 10479 200
= 17 11530
imp 11531 76
all 11532
imp 11533 76
imp 11534 76
imp 11529 11535
imp 11536 76
= 5070 1002
imp 11538 76
all 11539
imp 11540 76
imp 641 10507
all 11542
all 11543
imp 11544 660
imp 11545 76
imp 11546 76
imp 427 11547
imp 11548 76
imp 11549 76
all 11550
imp 11551 76
imp 11552 76
all 11553
imp 11554 76
imp 11555 10539
imp 11556 76
imp 11557 76
imp 5212 11558
imp 11559 76
imp 11560 76
imp 8280 11561
imp 11562 76
imp 11563 76
imp 8215 11564
imp 11565 76
imp 11566 76
all 11567
imp 11568 76
imp 11569 76
all 11570
imp 11571 76
imp 11572 76
all 11573
imp 11574 76
imp 11575 76
all 11576
imp 11577 76
imp 11578 76
all 11579
imp 11580 76
imp 11541 11581
imp 11541 76
imp 11583 161
imp 11584 76
imp 11582 11585
imp 11586 76
imp 11587 830
imp 11588 76
imp 11589 76
imp 296 11590
imp 11591 76
imp 11592 76
all 11593
imp 11594 76
imp 11595 76
all 11596
imp 11597 76
imp 10491 11598
all 11599
imp 11600 76
imp 11537 11601
imp 11602 76
imp 11603 76
imp 332 11604
imp 11605 76
imp 11606 76
all 11607
imp 11608 76
imp 11609 76
all 11610
imp 11611 76
= 199 10474
imp 11613 76
all 11614
imp 11615 76
+ 10479 114
= 17 11617
imp 11618 76
all 11619
imp 11620 76
imp 11621 76
imp 11616 11622
imp 11623 76
imp 11555 6169
imp 11625 76
imp 11626 76
imp 5212 11627
imp 11628 76
imp 11629 76
imp 8280 11630
imp 11631 76
imp 11632 76
imp 8215 11633
imp 11634 76
imp 11635 76
all 11636
imp 11637 76
imp 11638 76
all 11639
imp 11640 76
imp 11641 76
all 11642
imp 11643 76
imp 11644 76
all 11645
imp 11646 76
imp 11647 76
all 11648
imp 11649 76
imp 11541 11650
imp 11651 11585
imp 11652 76
imp 11653 830
imp 11654 76
imp 11655 76
imp 296 11656
imp 11657 76
imp 11658 76
all 11659
imp 11660 76
imp 11661 76
all 11662
imp 11663 76
imp 10491 11664
all 11665
imp 11666 76
imp 11624 11667
imp 11668 76
imp 11669 76
imp 332 11670
imp 11671 76
imp 11672 76
all 11673
imp 11674 76
imp 11675 76
all 11676
imp 11677 76
= 529 756
imp 11679 8694
imp 11679 76
imp 11681 161
imp 11682 76
imp 11680 11683
imp 11684 76
imp 11685 1735
imp 11678 11686
imp 11612 11687
imp 11525 11688
all 11689
all 11690
= 199 1878
imp 11692 76
all 11693
imp 11694 76
= 1455 1893
imp 11696 76
all 11697
imp 11698 76
imp 1612 10860
all 11700
all 11701
imp 11702 1648
imp 11703 76
imp 11704 76
imp 427 11705
imp 11706 76
imp 11707 76
all 11708
imp 11709 76
imp 11710 76
all 11711
imp 11712 76
imp 11713 10892
imp 11714 76
imp 11715 76
imp 1608 11716
imp 11717 76
imp 11718 76
imp 10844 11719
imp 11720 76
imp 11721 76
imp 10779 11722
imp 11723 76
imp 11724 76
all 11725
imp 11726 76
imp 11727 76
all 11728
imp 11729 76
imp 11730 76
all 11731
imp 11732 76
imp 11733 76
all 11734
imp 11735 76
imp 11736 76
all 11737
imp 11738 76
imp 11699 11739
imp 11699 76
imp 11741 161
imp 11742 76
imp 11740 11743
imp 11744 76
imp 11745 830
imp 11746 76
imp 11747 76
imp 296 11748
imp 11749 76
imp 11750 76
all 11751
imp 11752 76
imp 11753 76
all 11754
imp 11755 76
imp 10760 11756
all 11757
imp 11758 76
imp 2687 11759
imp 11760 76
imp 11761 76
imp 332 11762
imp 11763 76
imp 11764 76
all 11765
imp 11766 76
imp 11767 76
all 11768
imp 11769 76
= 199 2674
imp 11771 76
all 11772
imp 11773 76
+ 2679 114
= 17 11775
imp 11776 76
all 11777
imp 11778 76
imp 11779 76
imp 11774 11780
imp 11781 76
imp 11713 6424
imp 11783 76
imp 11784 76
imp 1608 11785
imp 11786 76
imp 11787 76
imp 10844 11788
imp 11789 76
imp 11790 76
imp 10779 11791
imp 11792 76
imp 11793 76
all 11794
imp 11795 76
imp 11796 76
all 11797
imp 11798 76
imp 11799 76
all 11800
imp 11801 76
imp 11802 76
all 11803
imp 11804 76
imp 11805 76
all 11806
imp 11807 76
imp 11699 11808
imp 11809 11743
imp 11810 76
imp 11811 830
imp 11812 76
imp 11813 76
imp 296 11814
imp 11815 76
imp 11816 76
all 11817
imp 11818 76
imp 11819 76
all 11820
imp 11821 76
imp 10760 11822
all 11823
imp 11824 76
imp 11782 11825
imp 11826 76
imp 11827 76
imp 332 11828
imp 11829 76
imp 11830 76
all 11831
imp 11832 76
imp 11833 76
all 11834
imp 11835 76
= 99 637
imp 11837 11068
imp 11837 76
imp 11839 161
imp 11840 76
imp 11838 11841
imp 11842 76
imp 11843 1735
imp 11836 11844
imp 11770 11845
imp 11695 11846
all 11847
all 11848
all 11849
spec 11850 99 3864
spec 11691 17 11851
spec 11521 5 11852
spec 11352 1 11853
= 1544 494
imp 11855 76
all 11856
imp 11857 76
= 11139 5
imp 11859 76
all 11860
imp 11861 76
= 456 5
imp 11863 76
all 11864
imp 11865 76
imp 11862 11866
imp 11137 11867
= 7095 17
imp 11869 76
all 11870
imp 11871 76
= 7095 5
imp 11873 76
all 11874
imp 11875 76
imp 95 11876
imp 11872 11877
all 11878
spec 112 221 3864
spec 11879 588 11880
spec 11868 2635 11881
mp 11105 11882 3864
spec 89 588 3864
mp 11858 11883 11884
mp 9973 11854 11885
mp 10060 11886 3864
mp 10126 11887 3864
mp 10133 11888 3864
intro 11889
intro 11890
intro 11891
intro 11892
gen 11893
gen 11894
gen 11895
gen 11896
mp 11110 3864 11897
spec 11101 200 11898
spec 10728 99 11899
spec 10456 5 11900
mp 10268 11901 3864
mp 10177 11902 3864
mp 8483 11903 3864
mp 8839 10151 11904
intro 11905
mp 8494 3864 3864
intro 11907
intro 11908
mp 8496 3864 11909
intro 11910
dne 11911
mp 8494 11906 11912
intro 11913
mp 8493 3864 3864
intro 11915
intro 11916
mp 8496 3864 11917
intro 11918
dne 11919
mp 8493 11914 11920
intro 11921
mp 8497 3864 3864
intro 11923
intro 11924
mp 8499 3864 11925
intro 11926
dne 11927
mp 8497 11922 11928
intro 11929
mp 8483 3864 3864
intro 11931
intro 11932
mp 8499 3864 11933
intro 11934
dne 11935
mp 8483 11930 11936
intro 11937
mp 8500 11938 3864
mp 8838 3864 11939
intro 11940
gen 11941
mp 8502 3864 11942
intro 11943
dne 11944
mp 8836 3864 11945
intro 11946
gen 11947
mp 8505 8834 11948
intro 11949
dne 11950
intro 11951
mp 7083 3864 3864
intro 11953
intro 11954
mp 7085 3864 11955
intro 11956
dne 11957
mp 7083 11952 11958
intro 11959
mp 7082 3864 3864
intro 11961
intro 11962
mp 7085 3864 11963
intro 11964
dne 11965
mp 7082 11960 11966
intro 11967
mp 7086 3864 3864
intro 11969
intro 11970
mp 7088 3864 11971
intro 11972
dne 11973
mp 7086 11968 11974
intro 11975
mp 6934 3864 3864
intro 11977
intro 11978
mp 7088 3864 11979
intro 11980
dne 11981
mp 6934 11976 11982
intro 11983
mp 7089 11984 3864
mp 8436 3864 11985
intro 11986
gen 11987
mp 7091 3864 11988
intro 11989
dne 11990
mp 8434 3864 11991
intro 11992
gen 11993
mp 7094 8432 11994
intro 11995
dne 11996
intro 11997
mp 4730 3864 3864
intro 11999
intro 12000
mp 4732 3864 12001
intro 12002
dne 12003
mp 4730 11998 12004
intro 12005
mp 4729 3864 3864
intro 12007
intro 12008
mp 4732 3864 12009
intro 12010
dne 12011
mp 4729 12006 12012
intro 12013
mp 4733 3864 3864
intro 12015
intro 12016
mp 4735 3864 12017
intro 12018
dne 12019
mp 4733 12014 12020
intro 12021
mp 4467 3864 3864
intro 12023
intro 12024
mp 4735 3864 12025
intro 12026
dne 12027
mp 4467 12022 12028
intro 12029
mp 4736 12030 3864
mp 6843 3864 12031
intro 12032
gen 12033
mp 4738 3864 12034
intro 12035
dne 12036
mp 6841 3864 12037
intro 12038
gen 12039
mp 4741 6840 12040
intro 12041
dne 12042
intro 12043
intro 12044
intro 12045
gen 12046
gen 12047
gen 12048
intro 12049
intro 12050
gen 12051
mp 2610 4319 12052
gen 12053
gen 12054
gen 12055
gen 12056
gen 12057
gen 12058
gen 12059
gen 12060
intro 12061
= 199 1435
imp 12063 76
all 12064
imp 12065 76
+ 1440 114
= 17 12067
imp 12068 76
all 12069
imp 12070 76
imp 12071 76
imp 12066 12072
imp 12073 76
= 1 367
imp 3206 12075
imp 12076 3213
imp 12077 76
imp 12078 830
imp 12079 76
imp 12080 76
imp 296 12081
imp 12082 76
imp 12083 76
all 12084
imp 12085 76
imp 12086 76
all 12087
imp 12088 76
imp 1452 12089
all 12090
imp 12091 76
imp 12074 12092
imp 12093 76
imp 12094 76
imp 332 12095
imp 12096 76
imp 12097 76
all 12098
imp 12099 76
imp 12100 76
all 12101
imp 12102 76
= 114 529
imp 12104 9022
imp 12104 76
imp 12106 161
imp 12107 76
imp 12105 12108
imp 12109 76
= 99 8
imp 12111 76
imp 12110 12112
imp 12113 76
imp 12114 76
imp 12103 12115
imp 12116 76
imp 12117 76
all 12118
imp 12119 76
imp 12120 76
all 12121
imp 12122 76
= 1 410
imp 2469 12124
imp 12125 2476
imp 12126 76
imp 12127 830
imp 12128 76
imp 12129 76
imp 296 12130
imp 12131 76
imp 12132 76
all 12133
imp 12134 76
imp 12135 76
all 12136
imp 12137 76
imp 4338 12138
all 12139
imp 12140 76
imp 4334 12141
imp 12142 76
imp 12143 76
imp 332 12144
imp 12145 76
imp 12146 76
all 12147
imp 12148 76
imp 12149 76
all 12150
imp 12151 76
= 200 387
imp 12153 889
imp 12153 76
imp 12155 161
imp 12156 76
imp 12154 12157
imp 12158 76
imp 12159 4731
imp 12160 76
imp 12161 76
imp 12152 12162
imp 12163 76
imp 12164 76
all 12165
imp 12166 76
imp 12167 76
all 12168
imp 12169 76
* 530 99
s 12171
= 147 12172
imp 12173 76
all 12174
imp 12175 76
* 1 12172
+ 12177 17
= 114 12178
imp 12179 76
all 12180
imp 12181 76
imp 12182 76
imp 12176 12183
imp 12184 76
* 2516 99
s 12186
= 813 12187
imp 12188 76
all 12189
imp 12190 76
* 1 12187
+ 12192 18
= 114 12193
imp 12194 76
all 12195
imp 12196 76
imp 12197 76
imp 12191 12198
imp 12199 76
imp 12200 76
imp 12159 12201
imp 12202 76
imp 12203 76
imp 12185 12204
imp 12205 76
imp 12206 76
all 12207
imp 12208 76
imp 12209 76
all 12210
= 199 198
imp 12212 76
all 12213
imp 12214 76
spec 1775 99 3864
spec 79 221 3864
mp 12215 12216 12217
= 1 1197
imp 4259 12219
imp 12220 4263
imp 12221 76
imp 12222 830
imp 12223 76
imp 12224 76
imp 296 12225
imp 12226 76
imp 12227 76
all 12228
imp 12229 76
imp 12230 76
all 12231
imp 12232 76
imp 371 12233
all 12234
imp 12235 76
imp 4832 12236
imp 12237 76
imp 12238 76
imp 332 12239
imp 12240 76
imp 12241 76
all 12242
imp 12243 76
imp 12244 76
all 12245
imp 12246 76
= 529 372
imp 12248 1757
imp 12248 76
imp 12250 161
imp 12251 76
imp 12249 12252
imp 12253 76
imp 12254 7084
imp 12255 76
imp 12256 76
imp 12247 12257
imp 12258 76
imp 12259 76
all 12260
imp 12261 76
imp 12262 76
all 12263
imp 12264 76
= 17 376
= 1 588
imp 12266 12267
imp 12266 76
imp 12269 161
imp 12270 76
imp 12268 12271
imp 12272 76
imp 12273 830
imp 12274 76
imp 12275 76
imp 296 12276
imp 12277 76
imp 12278 76
all 12279
imp 12280 76
imp 12281 76
all 12282
imp 12283 76
imp 964 12284
all 12285
imp 12286 76
imp 6855 12287
imp 12288 76
imp 12289 76
imp 332 12290
imp 12291 76
imp 12292 76
all 12293
imp 12294 76
imp 12295 76
all 12296
imp 12297 76
= 387 350
imp 12299 8848
imp 12299 76
imp 12301 161
imp 12302 76
imp 12300 12303
imp 12304 76
imp 12305 8495
imp 12306 76
imp 12307 76
imp 12298 12308
imp 12309 76
imp 12310 76
all 12311
imp 12312 76
imp 12313 76
all 12314
imp 12315 76
= 456 353
imp 12317 76
all 12318
imp 12319 76
+ 358 200
= 17 12321
imp 12322 76
all 12323
imp 12324 76
imp 12325 76
imp 12320 12326
imp 12327 76
imp 12328 12236
imp 12329 76
imp 12330 76
imp 332 12331
imp 12332 76
imp 12333 76
all 12334
imp 12335 76
imp 12336 76
all 12337
imp 12338 76
= 200 25
imp 12340 76
imp 12254 12341
imp 12342 76
imp 12343 76
imp 12339 12344
imp 12345 76
imp 12346 76
all 12347
imp 12348 76
spec 12314 5 3864
spec 12347 1 3864
= 200 325
imp 12352 76
all 12353
imp 12354 76
imp 12355 76
imp 323 12356
imp 12357 76
= 200 1441
imp 12359 76
all 12360
imp 12361 76
imp 12362 76
imp 1439 12363
imp 12364 76
= 372 289
imp 12366 76
all 12367
imp 12368 76
imp 12369 76
imp 287 12370
imp 12371 76
= 372 822
imp 12373 76
all 12374
imp 12375 76
imp 12376 76
imp 820 12377
imp 12378 76
imp 12379 76
imp 12078 12380
imp 12381 76
imp 12382 76
imp 12372 12383
imp 12384 76
imp 12385 76
all 12386
imp 12387 76
imp 12388 76
all 12389
imp 12390 76
imp 1452 12391
all 12392
imp 12393 76
imp 12365 12394
imp 12395 76
imp 12396 76
imp 12358 12397
imp 12398 76
imp 12399 76
all 12400
imp 12401 76
spec 12150 99 3864
* 316 99
s 12404
= 317 12405
imp 12406 76
all 12407
imp 12408 76
* 1 12405
+ 12410 0
= 114 12411
imp 12412 76
all 12413
imp 12414 76
imp 12415 76
imp 12409 12416
imp 12417 76
* 221 529
s 12419
= 147 12420
imp 12421 76
all 12422
imp 12423 76
* 1 12420
+ 12425 17
= 387 12426
imp 12427 76
all 12428
imp 12429 76
imp 12430 76
imp 12424 12431
imp 12432 76
* 814 529
s 12434
= 813 12435
imp 12436 76
all 12437
imp 12438 76
* 1 12435
+ 12440 18
= 387 12441
imp 12442 76
all 12443
imp 12444 76
imp 12445 76
imp 12439 12446
imp 12447 76
imp 12448 76
imp 1796 12449
imp 12450 76
imp 12451 76
imp 12433 12452
imp 12453 76
imp 12454 76
all 12455
imp 12456 76
imp 12457 76
all 12458
imp 12459 76
imp 1196 12460
all 12461
imp 12462 76
imp 12185 12463
imp 12464 76
imp 12465 76
imp 12418 12466
imp 12467 76
spec 12400 17 3864
mp 12418 3864 3864
mp 12185 3864 3864
* 221 387
s 12472
= 147 12473
imp 12474 76
all 12475
imp 12476 76
* 1 12473
+ 12478 17
= 372 12479
imp 12480 76
all 12481
imp 12482 76
imp 12483 76
imp 12477 12484
imp 12485 76
* 814 387
s 12487
= 813 12488
imp 12489 76
all 12490
imp 12491 76
* 1 12488
+ 12493 18
= 372 12494
imp 12495 76
all 12496
imp 12497 76
imp 12498 76
imp 12492 12499
imp 12500 76
imp 12501 76
imp 12078 12502
imp 12503 76
imp 12504 76
imp 12486 12505
imp 12506 76
imp 12507 76
all 12508
imp 12509 76
imp 12510 76
all 12511
imp 12512 76
imp 4761 12513
spec 12514 1 3864
+ 387 1
= 12516 1433
imp 12517 76
all 12518
imp 12519 76
= 381 5
imp 12521 76
all 12522
imp 12523 76
imp 12524 182
imp 525 12525
= 333 17
imp 12527 76
all 12528
imp 12529 76
= 333 5
imp 12531 76
all 12532
imp 12533 76
imp 95 12534
imp 12530 12535
all 12536
spec 112 163 3864
spec 12537 529 12538
spec 12526 530 12539
mp 1196 12540 3864
spec 89 529 3864
mp 12520 12541 12542
mp 2535 12515 12543
intro 12544
gen 12545
mp 12462 12471 12546
intro 12547
mp 12465 12470 12548
intro 12549
mp 12468 12469 12550
intro 12551
mp 12402 12403 12552
intro 12553
mp 12152 3864 12554
mp 12159 3864 3864
= 456 12187
imp 12557 76
all 12558
imp 12559 76
+ 12192 200
= 114 12561
imp 12562 76
all 12563
imp 12564 76
imp 12565 76
imp 12560 12566
imp 12567 76
* 4742 114
s 12569
= 7095 12570
imp 12571 76
all 12572
imp 12573 76
* 1 12570
+ 12575 529
= 200 12576
imp 12577 76
all 12578
imp 12579 76
imp 12580 76
imp 12574 12581
imp 12582 76
= 7 12570
imp 12584 76
all 12585
imp 12586 76
+ 12575 5
= 200 12588
imp 12589 76
all 12590
imp 12591 76
imp 12592 76
imp 12587 12593
imp 12594 76
= 200 1
imp 12595 12596
imp 12583 12597
* 7096 200
s 12599
= 147 12600
imp 12601 76
all 12602
imp 12603 76
* 1 12600
+ 12605 17
= 529 12606
imp 12607 76
all 12608
imp 12609 76
imp 12610 76
imp 12604 12611
imp 12612 76
= 7 12600
imp 12614 76
all 12615
imp 12616 76
+ 12605 5
= 529 12618
imp 12619 76
all 12620
imp 12621 76
imp 12622 76
imp 12617 12623
imp 12624 76
imp 12625 91
imp 12613 12626
all 12627
= 7 12420
imp 12629 76
all 12630
imp 12631 76
+ 12425 5
= 387 12633
imp 12634 76
all 12635
imp 12636 76
imp 12637 76
imp 12632 12638
imp 12639 76
imp 12640 91
imp 12433 12641
all 12642
all 12643
= 372 301
imp 12645 76
all 12646
imp 12647 76
imp 12648 76
imp 300 12649
imp 12650 76
imp 12651 91
imp 12372 12652
all 12653
all 12654
all 12655
spec 314 99 3864
spec 12656 17 12657
spec 12644 201 12658
spec 12628 114 12659
spec 12598 8 12660
mp 12568 12661 3864
mp 12200 12662 3864
mp 4730 12556 12663
intro 12664
mp 12161 12555 12665
intro 12666
mp 12164 12351 12667
intro 12668
mp 12349 12350 12669
intro 12670
intro 12671
mp 12200 3864 3864
intro 12673
intro 12674
mp 12202 3864 12675
intro 12676
dne 12677
mp 12200 12672 12678
intro 12679
intro 12556
intro 12681
mp 12202 3864 12682
intro 12683
dne 12684
mp 12159 12680 12685
intro 12686
mp 12203 3864 3864
intro 12688
intro 12689
mp 12205 3864 12690
intro 12691
dne 12692
mp 12203 12687 12693
intro 12694
intro 12471
intro 12696
mp 12205 3864 12697
intro 12698
dne 12699
mp 12185 12695 12700
intro 12701
mp 12206 12702 3864
mp 12316 3864 12703
intro 12704
gen 12705
mp 12208 3864 12706
intro 12707
dne 12708
mp 12265 3864 12709
intro 12710
gen 12711
mp 12211 12218 12712
intro 12713
dne 12714
intro 12715
mp 1776 3864 3864
intro 12717
intro 12718
mp 1778 3864 12719
intro 12720
dne 12721
mp 1776 12716 12722
intro 12723
mp 940 3864 3864
intro 12725
intro 12726
mp 1778 3864 12727
intro 12728
dne 12729
mp 940 12724 12730
intro 12731
mp 1779 3864 3864
intro 12733
intro 12734
mp 1781 3864 12735
intro 12736
dne 12737
mp 1779 12732 12738
intro 12739
mp 332 3864 3864
intro 12741
intro 12742
mp 1781 3864 12743
intro 12744
dne 12745
mp 332 12740 12746
intro 12747
mp 1782 12748 3864
mp 12170 3864 12749
intro 12750
gen 12751
mp 1784 3864 12752
intro 12753
dne 12754
mp 12123 3864 12755
intro 12756
gen 12757
mp 1787 3864 12758
intro 12759
dne 12760
intro 12761
gen 12762
gen 12763
gen 12764
gen 12765
mp 1845 12062 12766
intro 12767
= 375 389
imp 12769 76
all 12770
imp 12771 76
= 381 991
imp 12773 76
all 12774
imp 12775 76
= 388 412
imp 12776 12777
= 9755 372
imp 12779 76
all 12780
imp 12781 76
imp 12782 397
imp 12783 76
imp 12778 12784
imp 12785 76
imp 2169 408
= 411 1001
= 456 9770
imp 12789 76
all 12790
imp 12791 76
+ 9775 200
= 17 12793
imp 12794 76
all 12795
imp 12796 76
imp 12797 76
imp 12792 12798
imp 12799 76
imp 12800 76
imp 9768 12801
imp 12802 76
imp 12803 76
imp 427 12804
imp 12805 76
imp 12806 76
all 12807
imp 12808 76
imp 12809 76
all 12810
imp 12811 76
imp 12812 566
imp 12813 76
imp 12814 76
imp 12788 12815
imp 12816 76
imp 12817 76
all 12818
imp 12819 76
imp 12820 76
all 12821
imp 12822 76
imp 12823 76
all 12824
imp 12825 76
imp 12826 76
all 12827
imp 12828 76
imp 12776 12829
imp 12830 76
imp 12787 12831
imp 12832 76
imp 12833 2395
imp 12834 76
imp 12835 76
imp 12786 12836
imp 12837 76
imp 12838 76
all 12839
imp 12840 76
imp 12841 76
all 12842
imp 12843 76
imp 12844 76
all 12845
imp 12846 76
imp 12847 76
all 12848
imp 12849 76
imp 12850 76
all 12851
imp 12852 76
imp 12772 12853
imp 12772 76
imp 12855 161
imp 12856 76
imp 12854 12857
imp 12858 76
imp 12859 830
imp 12860 76
imp 12861 76
imp 296 12862
imp 12863 76
imp 12864 76
all 12865
imp 12866 76
imp 12867 76
all 12868
imp 12869 76
imp 8619 12870
all 12871
imp 12872 76
imp 10441 12873
imp 12874 76
imp 12875 76
imp 332 12876
imp 12877 76
imp 12878 76
all 12879
imp 12880 76
imp 12881 76
all 12882
imp 12883 76
imp 12884 830
imp 12885 76
imp 12886 76
imp 296 12887
imp 12888 76
imp 12889 76
all 12890
imp 12891 76
imp 12892 76
all 12893
imp 12894 76
imp 1452 12895
all 12896
imp 12897 76
imp 12074 12898
imp 12899 76
imp 12900 76
imp 332 12901
imp 12902 76
imp 12903 76
all 12904
imp 12905 76
imp 12906 76
all 12907
imp 12908 76
= 333 4321
imp 12910 76
all 12911
imp 12912 76
+ 4326 99
= 17 12914
imp 12915 76
all 12916
imp 12917 76
imp 12918 76
imp 12913 12919
imp 12920 76
= 11129 588
imp 12922 76
all 12923
imp 12924 76
= 381 389
imp 12926 76
all 12927
imp 12928 76
= 388 702
imp 12929 12930
= 6947 372
imp 12932 76
all 12933
imp 12934 76
imp 12935 397
imp 12936 76
imp 12931 12937
imp 12938 76
imp 2650 408
= 411 637
= 456 6962
imp 12942 76
all 12943
imp 12944 76
+ 6967 200
= 17 12946
imp 12947 76
all 12948
imp 12949 76
imp 12950 76
imp 12945 12951
imp 12952 76
imp 12953 76
imp 6960 12954
imp 12955 76
imp 12956 76
imp 427 12957
imp 12958 76
imp 12959 76
all 12960
imp 12961 76
imp 12962 76
all 12963
imp 12964 76
imp 12965 566
imp 12966 76
imp 12967 76
imp 12941 12968
imp 12969 76
imp 12970 76
all 12971
imp 12972 76
imp 12973 76
all 12974
imp 12975 76
imp 12976 76
all 12977
imp 12978 76
imp 12979 76
all 12980
imp 12981 76
imp 12929 12982
imp 12983 76
imp 12940 12984
imp 12985 76
imp 11187 2736
all 12987
all 12988
imp 12989 11206
imp 12990 76
imp 12991 76
imp 427 12992
imp 12993 76
imp 12994 76
all 12995
imp 12996 76
imp 12997 76
all 12998
imp 12999 76
imp 13000 2837
imp 13001 76
imp 13002 76
imp 11183 13003
imp 13004 76
imp 13005 76
imp 12986 13006
imp 13007 76
imp 13008 76
imp 12939 13009
imp 13010 76
imp 13011 76
all 13012
imp 13013 76
imp 13014 76
all 13015
imp 13016 76
imp 13017 76
all 13018
imp 13019 76
imp 13020 76
all 13021
imp 13022 76
imp 13023 76
all 13024
imp 13025 76
imp 12925 13026
imp 12925 76
imp 13028 161
imp 13029 76
imp 13027 13030
imp 13031 76
imp 13032 830
imp 13033 76
imp 13034 76
imp 296 13035
imp 13036 76
imp 13037 76
all 13038
imp 13039 76
imp 13040 76
all 13041
imp 13042 76
imp 4338 13043
all 13044
imp 13045 76
imp 12921 13046
imp 13047 76
imp 13048 76
imp 332 13049
imp 13050 76
imp 13051 76
all 13052
imp 13053 76
imp 13054 76
all 13055
imp 13056 76
imp 13057 12112
imp 13058 76
imp 13059 76
imp 12909 13060
imp 13061 76
imp 13062 76
all 13063
imp 13064 76
imp 13065 76
all 13066
imp 13067 76
= 375 382
imp 13069 76
all 13070
imp 13071 76
= 381 1338
imp 13073 76
all 13074
imp 13075 76
= 388 991
imp 13076 13077
+ 1338 1
= 13079 372
imp 13080 76
all 13081
imp 13082 76
imp 13083 397
imp 13084 76
imp 13078 13085
imp 13086 76
imp 3280 408
= 411 428
= 147 3292
imp 13090 76
all 13091
imp 13092 76
imp 13093 452
all 13094
all 13095
* 2964 5
s 13097
= 456 13098
imp 13099 76
all 13100
imp 13101 76
* 1 13098
+ 13103 200
= 17 13104
imp 13105 76
all 13106
imp 13107 76
imp 13108 76
imp 13102 13109
imp 13110 76
imp 13111 76
imp 13096 13112
imp 13113 76
imp 13114 76
imp 427 13115
imp 13116 76
imp 13117 76
all 13118
imp 13119 76
imp 13120 76
all 13121
imp 13122 76
imp 13123 566
imp 13124 76
imp 13125 76
imp 13089 13126
imp 13127 76
imp 13128 76
all 13129
imp 13130 76
imp 13131 76
all 13132
imp 13133 76
imp 13134 76
all 13135
imp 13136 76
imp 13137 76
all 13138
imp 13139 76
imp 13076 13140
imp 13141 76
imp 13088 13142
imp 13143 76
imp 13144 3897
imp 13145 76
imp 13146 76
imp 13087 13147
imp 13148 76
imp 13149 76
all 13150
imp 13151 76
imp 13152 76
all 13153
imp 13154 76
imp 13155 76
all 13156
imp 13157 76
imp 13158 76
all 13159
imp 13160 76
imp 13161 76
all 13162
imp 13163 76
imp 13072 13164
imp 13072 76
imp 13166 161
imp 13167 76
imp 13165 13168
imp 13169 76
imp 13170 830
imp 13171 76
imp 13172 76
imp 296 13173
imp 13174 76
imp 13175 76
all 13176
imp 13177 76
imp 13178 76
all 13179
imp 13180 76
imp 10472 13181
all 13182
imp 13183 76
imp 10709 13184
imp 13185 76
imp 13186 76
imp 332 13187
imp 13188 76
imp 13189 76
all 13190
imp 13191 76
imp 13192 76
all 13193
imp 13194 76
imp 13195 830
imp 13196 76
imp 13197 76
imp 296 13198
imp 13199 76
imp 13200 76
all 13201
imp 13202 76
imp 13203 76
all 13204
imp 13205 76
imp 4338 13206
all 13207
imp 13208 76
imp 4334 13209
imp 13210 76
imp 13211 76
imp 332 13212
imp 13213 76
imp 13214 76
all 13215
imp 13216 76
imp 13217 76
all 13218
imp 13219 76
= 4490 376
imp 13221 76
all 13222
imp 13223 76
imp 4642 722
all 13225
all 13226
imp 13227 4661
imp 13228 76
imp 13229 76
imp 427 13230
imp 13231 76
imp 13232 76
all 13233
imp 13234 76
imp 13235 76
all 13236
imp 13237 76
imp 13238 779
imp 13239 76
imp 13240 76
imp 4638 13241
imp 13242 76
imp 13243 76
imp 587 13244
imp 13245 76
imp 13246 76
imp 401 13247
imp 13248 76
imp 13249 76
all 13250
imp 13251 76
imp 13252 76
all 13253
imp 13254 76
imp 13255 76
all 13256
imp 13257 76
imp 13258 76
all 13259
imp 13260 76
imp 13261 76
all 13262
imp 13263 76
imp 13224 13264
imp 13224 76
imp 13266 161
imp 13267 76
imp 13265 13268
imp 13269 76
imp 13270 830
imp 13271 76
imp 13272 76
imp 296 13273
imp 13274 76
imp 13275 76
all 13276
imp 13277 76
imp 13278 76
all 13279
imp 13280 76
imp 371 13281
all 13282
imp 13283 76
imp 366 13284
imp 13285 76
imp 13286 76
imp 332 13287
imp 13288 76
imp 13289 76
all 13290
imp 13291 76
imp 13292 76
all 13293
imp 13294 76
imp 13295 4731
imp 13296 76
imp 13297 76
imp 13220 13298
imp 13299 76
imp 13300 76
all 13301
imp 13302 76
imp 13303 76
all 13304
imp 13305 76
imp 13295 12201
imp 13307 76
imp 13308 76
imp 12185 13309
imp 13310 76
imp 13311 76
all 13312
imp 13313 76
imp 13314 76
all 13315
spec 1167 99 3864
mp 12215 13317 12217
= 375 756
imp 13319 76
all 13320
imp 13321 76
= 381 457
imp 13323 76
all 13324
imp 13325 76
= 388 1338
imp 13326 13327
+ 457 1
= 13329 372
imp 13330 76
all 13331
imp 13332 76
imp 13333 397
imp 13334 76
imp 13328 13335
imp 13336 76
imp 3496 408
= 411 993
= 147 3508
imp 13340 76
all 13341
imp 13342 76
imp 13343 452
all 13344
all 13345
* 2183 5
s 13347
= 456 13348
imp 13349 76
all 13350
imp 13351 76
* 1 13348
+ 13353 200
= 17 13354
imp 13355 76
all 13356
imp 13357 76
imp 13358 76
imp 13352 13359
imp 13360 76
imp 13361 76
imp 13346 13362
imp 13363 76
imp 13364 76
imp 427 13365
imp 13366 76
imp 13367 76
all 13368
imp 13369 76
imp 13370 76
all 13371
imp 13372 76
imp 13373 566
imp 13374 76
imp 13375 76
imp 13339 13376
imp 13377 76
imp 13378 76
all 13379
imp 13380 76
imp 13381 76
all 13382
imp 13383 76
imp 13384 76
all 13385
imp 13386 76
imp 13387 76
all 13388
imp 13389 76
imp 13326 13390
imp 13391 76
imp 13338 13392
imp 13393 76
imp 13394 7121
imp 13395 76
imp 13396 76
imp 13337 13397
imp 13398 76
imp 13399 76
all 13400
imp 13401 76
imp 13402 76
all 13403
imp 13404 76
imp 13405 76
all 13406
imp 13407 76
imp 13408 76
all 13409
imp 13410 76
imp 13411 76
all 13412
imp 13413 76
imp 13322 13414
imp 13322 76
imp 13416 161
imp 13417 76
imp 13415 13418
imp 13419 76
imp 13420 830
imp 13421 76
imp 13422 76
imp 296 13423
imp 13424 76
imp 13425 76
all 13426
imp 13427 76
imp 13428 76
all 13429
imp 13430 76
imp 10744 13431
all 13432
imp 13433 76
imp 11065 13434
imp 13435 76
imp 13436 76
imp 332 13437
imp 13438 76
imp 13439 76
all 13440
imp 13441 76
imp 13442 76
all 13443
imp 13444 76
imp 13445 830
imp 13446 76
imp 13447 76
imp 296 13448
imp 13449 76
imp 13450 76
all 13451
imp 13452 76
imp 13453 76
all 13454
imp 13455 76
imp 371 13456
all 13457
imp 13458 76
imp 4832 13459
imp 13460 76
imp 13461 76
imp 332 13462
imp 13463 76
imp 13464 76
all 13465
imp 13466 76
imp 13467 76
all 13468
imp 13469 76
= 5070 726
imp 13471 76
all 13472
imp 13473 76
imp 641 1066
all 13475
all 13476
imp 13477 660
imp 13478 76
imp 13479 76
imp 427 13480
imp 13481 76
imp 13482 76
all 13483
imp 13484 76
imp 13485 76
all 13486
imp 13487 76
imp 13488 1098
imp 13489 76
imp 13490 76
imp 5212 13491
imp 13492 76
imp 13493 76
imp 1050 13494
imp 13495 76
imp 13496 76
imp 983 13497
imp 13498 76
imp 13499 76
all 13500
imp 13501 76
imp 13502 76
all 13503
imp 13504 76
imp 13505 76
all 13506
imp 13507 76
imp 13508 76
all 13509
imp 13510 76
imp 13511 76
all 13512
imp 13513 76
imp 13474 13514
imp 13474 76
imp 13516 161
imp 13517 76
imp 13515 13518
imp 13519 76
imp 13520 830
imp 13521 76
imp 13522 76
imp 296 13523
imp 13524 76
imp 13525 76
all 13526
imp 13527 76
imp 13528 76
all 13529
imp 13530 76
imp 964 13531
all 13532
imp 13533 76
imp 960 13534
imp 13535 76
imp 13536 76
imp 332 13537
imp 13538 76
imp 13539 76
all 13540
imp 13541 76
imp 13542 76
all 13543
imp 13544 76
imp 13545 7084
imp 13546 76
imp 13547 76
imp 13470 13548
imp 13549 76
imp 13550 76
all 13551
imp 13552 76
imp 13553 76
all 13554
imp 13555 76
= 333 1634
imp 13557 76
all 13558
imp 13559 76
+ 1639 99
= 17 13561
imp 13562 76
all 13563
imp 13564 76
imp 13565 76
imp 13560 13566
imp 13567 76
= 7 702
imp 13569 76
all 13570
imp 13571 76
= 375 637
imp 13573 76
all 13574
imp 13575 76
= 381 1001
imp 13577 76
all 13578
imp 13579 76
= 388 457
imp 13580 13581
+ 1001 1
= 13583 372
imp 13584 76
all 13585
imp 13586 76
imp 13587 397
imp 13588 76
imp 13582 13589
imp 13590 76
imp 4866 408
= 411 2191
= 147 4878
imp 13594 76
all 13595
imp 13596 76
imp 13597 452
all 13598
all 13599
* 3293 5
s 13601
= 456 13602
imp 13603 76
all 13604
imp 13605 76
* 1 13602
+ 13607 200
= 17 13608
imp 13609 76
all 13610
imp 13611 76
imp 13612 76
imp 13606 13613
imp 13614 76
imp 13615 76
imp 13600 13616
imp 13617 76
imp 13618 76
imp 427 13619
imp 13620 76
imp 13621 76
all 13622
imp 13623 76
imp 13624 76
all 13625
imp 13626 76
imp 13627 566
imp 13628 76
imp 13629 76
imp 13593 13630
imp 13631 76
imp 13632 76
all 13633
imp 13634 76
imp 13635 76
all 13636
imp 13637 76
imp 13638 76
all 13639
imp 13640 76
imp 13641 76
all 13642
imp 13643 76
imp 13580 13644
imp 13645 76
imp 13592 13646
imp 13647 76
imp 13648 7220
imp 13649 76
imp 13650 76
imp 13591 13651
imp 13652 76
imp 13653 76
all 13654
imp 13655 76
imp 13656 76
all 13657
imp 13658 76
imp 13659 76
all 13660
imp 13661 76
imp 13662 76
all 13663
imp 13664 76
imp 13665 76
all 13666
imp 13667 76
imp 13576 13668
imp 13576 76
imp 13670 161
imp 13671 76
imp 13669 13672
imp 13673 76
imp 13674 830
imp 13675 76
imp 13676 76
imp 296 13677
imp 13678 76
imp 13679 76
all 13680
imp 13681 76
imp 13682 76
all 13683
imp 13684 76
imp 13572 13685
all 13686
imp 13687 76
imp 13568 13688
imp 13689 76
imp 13690 76
imp 332 13691
imp 13692 76
imp 13693 76
all 13694
imp 13695 76
imp 13696 76
all 13697
imp 13698 76
imp 13699 830
imp 13700 76
imp 13701 76
imp 296 13702
imp 13703 76
imp 13704 76
all 13705
imp 13706 76
imp 13707 76
all 13708
imp 13709 76
imp 964 13710
all 13711
imp 13712 76
imp 6855 13713
imp 13714 76
imp 13715 76
imp 332 13716
imp 13717 76
imp 13718 76
all 13719
imp 13720 76
imp 13721 76
all 13722
imp 13723 76
= 333 611
imp 13725 76
all 13726
imp 13727 76
+ 616 99
= 17 13729
imp 13730 76
all 13731
imp 13732 76
imp 13733 76
imp 13728 13734
imp 13735 76
= 6937 486
imp 13737 76
all 13738
imp 13739 76
= 381 637
imp 13741 76
all 13742
imp 13743 76
= 388 756
imp 13744 13745
= 9286 372
imp 13747 76
all 13748
imp 13749 76
imp 13750 397
imp 13751 76
imp 13746 13752
imp 13753 76
imp 5085 408
= 411 1338
= 456 9301
imp 13757 76
all 13758
imp 13759 76
+ 9306 200
= 17 13761
imp 13762 76
all 13763
imp 13764 76
imp 13765 76
imp 13760 13766
imp 13767 76
imp 13768 76
imp 9299 13769
imp 13770 76
imp 13771 76
imp 427 13772
imp 13773 76
imp 13774 76
all 13775
imp 13776 76
imp 13777 76
all 13778
imp 13779 76
imp 13780 566
imp 13781 76
imp 13782 76
imp 13756 13783
imp 13784 76
imp 13785 76
all 13786
imp 13787 76
imp 13788 76
all 13789
imp 13790 76
imp 13791 76
all 13792
imp 13793 76
imp 13794 76
all 13795
imp 13796 76
imp 13744 13797
imp 13798 76
imp 13755 13799
imp 13800 76
imp 1554 5228
all 13802
all 13803
imp 13804 1573
imp 13805 76
imp 13806 76
imp 427 13807
imp 13808 76
imp 13809 76
all 13810
imp 13811 76
imp 13812 76
all 13813
imp 13814 76
imp 13815 1981
imp 13816 76
imp 13817 76
imp 7011 13818
imp 13819 76
imp 13820 76
imp 13801 13821
imp 13822 76
imp 13823 76
imp 13754 13824
imp 13825 76
imp 13826 76
all 13827
imp 13828 76
imp 13829 76
all 13830
imp 13831 76
imp 13832 76
all 13833
imp 13834 76
imp 13835 76
all 13836
imp 13837 76
imp 13838 76
all 13839
imp 13840 76
imp 13740 13841
imp 13740 76
imp 13843 161
imp 13844 76
imp 13842 13845
imp 13846 76
imp 13847 830
imp 13848 76
imp 13849 76
imp 296 13850
imp 13851 76
imp 13852 76
all 13853
imp 13854 76
imp 13855 76
all 13856
imp 13857 76
imp 7309 13858
all 13859
imp 13860 76
imp 13736 13861
imp 13862 76
imp 13863 76
imp 332 13864
imp 13865 76
imp 13866 76
all 13867
imp 13868 76
imp 13869 76
all 13870
imp 13871 76
imp 13872 8495
imp 13873 76
imp 13874 76
imp 13724 13875
imp 13876 76
imp 13877 76
all 13878
imp 13879 76
imp 13880 76
all 13881
imp 13882 76
imp 12328 13459
imp 13884 76
imp 13885 76
imp 332 13886
imp 13887 76
imp 13888 76
all 13889
imp 13890 76
imp 13891 76
all 13892
imp 13893 76
imp 13545 12341
imp 13895 76
imp 13896 76
imp 13894 13897
imp 13898 76
imp 13899 76
all 13900
imp 13901 76
spec 13881 5 3864
spec 13900 1 3864
imp 12884 12380
imp 13905 76
imp 13906 76
imp 12372 13907
imp 13908 76
imp 13909 76
all 13910
imp 13911 76
imp 13912 76
all 13913
imp 13914 76
imp 1452 13915
all 13916
imp 13917 76
imp 12365 13918
imp 13919 76
imp 13920 76
imp 12358 13921
imp 13922 76
imp 13923 76
all 13924
imp 13925 76
spec 13218 99 3864
imp 1407 12449
imp 13928 76
imp 13929 76
imp 12433 13930
imp 13931 76
imp 13932 76
all 13933
imp 13934 76
imp 13935 76
all 13936
imp 13937 76
imp 1196 13938
all 13939
imp 13940 76
imp 12185 13941
imp 13942 76
imp 13943 76
imp 12418 13944
imp 13945 76
spec 13924 17 3864
imp 12884 12502
imp 13948 76
imp 13949 76
imp 12486 13950
imp 13951 76
imp 13952 76
all 13953
imp 13954 76
imp 13955 76
all 13956
imp 13957 76
imp 4761 13958
spec 13959 1 3864
mp 2535 13960 12543
intro 13961
gen 13962
mp 13940 12471 13963
intro 13964
mp 13943 12470 13965
intro 13966
mp 13946 13947 13967
intro 13968
mp 13926 13927 13969
intro 13970
mp 13220 3864 13971
mp 13295 3864 3864
mp 4730 13973 12663
intro 13974
mp 13297 13972 13975
intro 13976
mp 13300 13904 13977
intro 13978
mp 13902 13903 13979
intro 13980
intro 13981
mp 13307 3864 12675
intro 13983
dne 13984
mp 12200 13982 13985
intro 13986
intro 13973
intro 13988
mp 13307 3864 13989
intro 13990
dne 13991
mp 13295 13987 13992
intro 13993
mp 13308 3864 3864
intro 13995
intro 13996
mp 13310 3864 13997
intro 13998
dne 13999
mp 13308 13994 14000
intro 14001
mp 13310 3864 12697
intro 14003
dne 14004
mp 12185 14002 14005
intro 14006
mp 13311 14007 3864
mp 13883 3864 14008
intro 14009
gen 14010
mp 13313 3864 14011
intro 14012
dne 14013
mp 13556 3864 14014
intro 14015
gen 14016
mp 13316 13318 14017
intro 14018
dne 14019
intro 14020
mp 1168 3864 3864
intro 14022
intro 14023
mp 1170 3864 14024
intro 14025
dne 14026
mp 1168 14021 14027
intro 14028
mp 1170 3864 12727
intro 14030
dne 14031
mp 940 14029 14032
intro 14033
mp 1171 3864 3864
intro 14035
intro 14036
mp 1173 3864 14037
intro 14038
dne 14039
mp 1171 14034 14040
intro 14041
mp 1173 3864 12743
intro 14043
dne 14044
mp 332 14042 14045
intro 14046
mp 1174 14047 3864
mp 13306 3864 14048
intro 14049
gen 14050
mp 1176 3864 14051
intro 14052
dne 14053
mp 13068 3864 14054
intro 14055
gen 14056
mp 1179 3864 14057
intro 14058
dne 14059
intro 14060
gen 14061
gen 14062
gen 14063
gen 14064
gen 14065
gen 14066
gen 14067
mp 1755 12768 14068
intro 14069
= 5 0
* 316 17
s 14072
= 199 14073
imp 14074 76
all 14075
imp 14076 76
* 1 14073
+ 14078 114
= 99 14079
imp 14080 76
all 14081
imp 14082 76
imp 14083 76
imp 14077 14084
imp 14085 76
= 7 14073
imp 14087 76
all 14088
imp 14089 76
+ 14078 5
= 99 14091
imp 14092 76
all 14093
imp 14094 76
imp 14095 76
imp 14090 14096
imp 14097 76
= 99 1
imp 14098 14099
imp 14086 14100
= 147 12405
imp 14102 76
all 14103
imp 14104 76
+ 12410 17
= 114 14106
imp 14107 76
all 14108
imp 14109 76
imp 14110 76
imp 14105 14111
imp 14112 76
= 7 12405
imp 14114 76
all 14115
imp 14116 76
+ 12410 5
= 114 14118
imp 14119 76
all 14120
imp 14121 76
imp 14122 76
imp 14117 14123
imp 14124 76
imp 14125 91
imp 14113 14126
all 14127
= 529 289
imp 14129 76
all 14130
imp 14131 76
imp 14132 76
imp 287 14133
imp 14134 76
= 529 301
imp 14136 76
all 14137
imp 14138 76
imp 14139 76
imp 300 14140
imp 14141 76
imp 14142 91
imp 14135 14143
all 14144
all 14145
all 14146
spec 314 5 3864
spec 14147 1 14148
spec 312 0 14149
spec 14128 17 14150
spec 14101 0 14151
mp 345 14152 3864
mp 332 14153 3864
intro 14154
mp 908 3864 3864
intro 14156
intro 14157
mp 910 3864 14158
intro 14159
dne 14160
mp 908 14155 14161
intro 14162
mp 345 3864 3864
intro 14164
intro 14165
mp 910 3864 14166
intro 14167
dne 14168
mp 345 14163 14169
intro 14170
mp 911 3864 3864
intro 14172
intro 14173
mp 913 3864 14174
intro 14175
dne 14176
mp 911 14171 14177
intro 14178
mp 913 3864 12743
intro 14180
dne 14181
mp 332 14179 14182
intro 14183
mp 914 14184 3864
mp 593 3864 14185
intro 14186
gen 14187
mp 916 3864 14188
intro 14189
dne 14190
mp 14071 3864 14191
intro 14192
gen 14193
mp 919 3864 14194
intro 14195
dne 14196
intro 14197
gen 14198
gen 14199
gen 14200
mp 924 14070 14201
intro 14202
mp 868 3864 3864
intro 14204
intro 14205
mp 870 3864 14206
intro 14207
dne 14208
mp 868 14155 14209
intro 14210
mp 870 3864 14166
intro 14212
dne 14213
mp 345 14211 14214
intro 14215
mp 871 3864 3864
intro 14217
intro 14218
mp 873 3864 14219
intro 14220
dne 14221
mp 871 14216 14222
intro 14223
mp 873 3864 12743
intro 14225
dne 14226
mp 332 14224 14227
intro 14228
mp 874 14229 3864
mp 593 3864 14230
intro 14231
gen 14232
mp 876 3864 14233
intro 14234
dne 14235
mp 14071 3864 14236
intro 14237
gen 14238
mp 879 3864 14239
intro 14240
dne 14241
intro 14242
gen 14243
gen 14244
gen 14245
gen 14246
gen 14247
gen 14248
mp 887 14203 14249
intro 14250
* 283 1
+ 14252 5
= 14253 200
imp 14254 76
all 14255
imp 14256 76
imp 14257 76
imp 300 14258
imp 14259 76
+ 14252 17
= 14261 200
imp 14262 76
all 14263
imp 14264 76
imp 14265 76
imp 287 14266
imp 14267 76
* 198 200
s 14269
= 333 14270
imp 14271 76
all 14272
imp 14273 76
* 14270 1
+ 14275 99
= 14276 529
imp 14277 76
all 14278
imp 14279 76
imp 14280 76
imp 14274 14281
imp 14282 76
= 7 14270
imp 14284 76
all 14285
imp 14286 76
+ 14275 5
= 14288 529
imp 14289 76
all 14290
imp 14291 76
imp 14292 76
imp 14287 14293
imp 14294 76
= 17 1
imp 14295 14296
imp 14283 14297
* 201 529
s 14299
= 147 14300
imp 14301 76
all 14302
imp 14303 76
* 14300 1
+ 14305 17
= 14306 387
imp 14307 76
all 14308
imp 14309 76
imp 14310 76
imp 14304 14311
imp 14312 76
= 7 14300
imp 14314 76
all 14315
imp 14316 76
+ 14305 5
= 14318 387
imp 14319 76
all 14320
imp 14321 76
imp 14322 76
imp 14317 14323
imp 14324 76
imp 14325 91
imp 14313 14326
all 14327
= 227 372
imp 14329 76
all 14330
imp 14331 76
imp 14332 76
imp 225 14333
imp 14334 76
= 239 372
imp 14336 76
all 14337
imp 14338 76
imp 14339 76
imp 238 14340
imp 14341 76
imp 14342 91
imp 14335 14343
all 14344
all 14345
spec 251 114 3864
spec 14346 253 14347
spec 14328 5 14348
spec 14298 1 14349
* 1 14270
+ 14351 5
= 529 14352
imp 14353 76
all 14354
imp 14355 76
imp 14356 76
imp 14287 14357
imp 14358 76
imp 14359 14295
* 146 529
s 14361
= 7 14362
imp 14363 76
all 14364
imp 14365 76
* 1 14362
+ 14367 5
= 387 14368
imp 14369 76
all 14370
imp 14371 76
imp 14372 76
imp 14366 14373
imp 14374 76
* 14362 1
+ 14376 5
= 14377 387
imp 14378 76
all 14379
imp 14380 76
imp 14381 76
imp 14366 14382
imp 14383 76
imp 14375 14384
all 14385
= 372 260
imp 14387 76
all 14388
imp 14389 76
imp 14390 76
imp 258 14391
imp 14392 76
= 269 372
imp 14394 76
all 14395
imp 14396 76
imp 14397 76
imp 258 14398
imp 14399 76
imp 14393 14400
all 14401
all 14402
spec 280 114 3864
spec 14403 99 14404
spec 14386 17 14405
spec 14360 5 14406
mp 296 14407 3864
mp 14268 14350 14408
spec 14360 1 14406
mp 308 14410 3864
mp 14260 14409 14411
intro 14412
intro 14413
gen 14414
gen 14415
gen 14416
gen 14417
gen 14418
mp 315 14251 14419
intro 14420
mp 258 3864 3864
intro 14422
intro 14423
mp 266 3864 14424
intro 14425
dne 14426
mp 258 3864 14427
mp 264 3864 3864
intro 14429
intro 14430
mp 266 3864 14431
intro 14432
dne 14433
spec 14263 1 3864
* 283 5
+ 14436 17
= 14437 1
subst 9022 114 260 3864 9024
= 14437 42
= 14252 288
spec 59 254 3864
spec 14441 1 14442
refl 269
law 14444
subst 14440 268 259 14443 14445
subst 14438 260 114 14439 14446
mp 270 14435 14447
intro 14448
mp 14265 3864 14449
intro 14450
gen 14451
mp 263 14434 14452
intro 14453
dne 14454
mp 273 14428 14455
intro 14456
intro 14457
gen 14458
gen 14459
gen 14460
gen 14461
mp 281 14421 14462
intro 14463
imp 211 76
all 14465
= 99 17
+ 206 17
= 207 14468
= 8913 9002
= 114 99
imp 14470 14471
= 9016 13
= 200 5
imp 14473 14474
all 14475
spec 46 99 3864
spec 14476 17 14477
spec 14472 206 14478
* 201 17
+ 14480 114
= 14481 1
= 529 1
* 201 1
+ 14484 99
+ 14480 99
= 14485 14486
= 8 99
imp 14488 76
all 14489
imp 14490 76
imp 14491 14296
imp 108 14492
spec 189 5 3864
spec 14493 1 14494
= 333 201
imp 14496 76
all 14497
imp 14498 76
= 199 530
imp 14500 76
all 14501
imp 14502 76
* 201 5
+ 14504 99
= 14505 529
+ 14484 114
= 14507 529
imp 14508 174
imp 14506 14509
imp 14503 14510
= 456 1433
imp 14512 76
all 14513
imp 14514 76
+ 531 114
= 14516 387
* 530 1
+ 14518 200
= 14519 387
imp 14520 174
imp 14517 14521
imp 14515 14522
all 14523
= 7095 755
imp 14525 76
all 14526
imp 14527 76
+ 1434 200
= 14529 372
* 1433 1
+ 14531 17
= 14532 372
imp 14533 174
imp 14530 14534
imp 14528 14535
all 14536
all 14537
= 199 351
imp 14539 76
all 14540
imp 14541 76
+ 4320 99
= 14543 350
* 755 1
+ 14545 17
= 14546 350
imp 14547 174
imp 14544 14548
imp 14542 14549
all 14550
all 14551
all 14552
= 207 367
= 210 367
imp 14555 174
imp 14554 14556
imp 205 14557
all 14558
all 14559
all 14560
all 14561
spec 219 200 3864
spec 14562 114 14563
spec 14553 17 14564
spec 14538 99 14565
spec 14524 1 14566
spec 14511 5 14567
mp 14499 14568 3864
mp 211 14569 3864
mp 208 14570 3864
mp 95 14495 14571
= 456 530
imp 14573 76
all 14574
imp 14575 76
= 14481 529
= 14485 529
imp 14578 14491
imp 14577 14579
imp 14576 14580
= 7095 1433
imp 14582 76
all 14583
imp 14584 76
+ 531 200
= 14586 387
+ 14518 114
= 14588 387
imp 14589 174
imp 14587 14590
imp 14585 14591
all 14592
= 8506 755
imp 14594 76
all 14595
imp 14596 76
+ 1434 529
= 14598 372
imp 14599 14534
imp 14597 14600
all 14601
all 14602
spec 14553 99 14564
spec 14603 17 14604
spec 14593 5 14605
spec 14581 1 14606
mp 205 14607 3864
mp 208 14608 3864
mp 211 14609 3864
mp 174 14572 14610
subst 3876 5 1 14611 4240
subst 4243 1 5 14612 4300
refl 14468
law 14614
subst 14487 5 1 14613 14615
= 1 14505
refl 210
law 14618
subst 14617 210 200 3864 14619
subst 14483 210 14468 14616 14620
subst 14482 200 14468 14621 3864
mp 14469 14479 14622
mp 14467 3864 14623
intro 14624
gen 14625
mp 14466 3864 14626
intro 14627
dne 14628
mp 37 3864 14629
intro 14630
gen 14631
mp 230 3864 14632
intro 14633
dne 14634
intro 14635
mp 243 3864 3864
intro 14637
intro 14638
mp 245 3864 14639
intro 14640
dne 14641
mp 243 14636 14642
intro 14643
mp 238 3864 3864
intro 14645
intro 14646
mp 245 3864 14647
intro 14648
dne 14649
mp 238 14644 14650
intro 14651
mp 246 14652 3864
intro 14653
mp 231 3864 3864
intro 14655
intro 14656
mp 233 3864 14657
intro 14658
dne 14659
mp 231 14654 14660
intro 14661
mp 225 3864 3864
intro 14663
intro 14664
mp 233 3864 14665
intro 14666
dne 14667
mp 225 14662 14668
intro 14669
mp 234 14670 3864
intro 14671
intro 14672
gen 14673
gen 14674
gen 14675
gen 14676
mp 252 14464 14677
intro 14678
s 14481
+ 14680 1
= 14681 14481
imp 14682 76
all 14683
imp 14684 76
spec 159 207 3864
+ 14505 1
= 14687 14481
imp 14688 76
all 14689
imp 14690 76
= 14681 14505
imp 14692 76
all 14693
imp 14694 76
+ 12171 200
s 14696
+ 14697 1
* 530 17
+ 14699 114
= 14698 14700
imp 14701 76
all 14702
imp 14703 76
+ 14700 1
= 14705 5
imp 14706 76
all 14707
imp 14708 76
= 14698 5
imp 14710 76
all 14711
imp 14712 76
imp 14709 14713
imp 14704 14714
* 1433 114
+ 14716 529
s 14717
+ 14718 1
= 14719 17
imp 14720 76
all 14721
imp 14722 76
= 14719 5
imp 14724 76
all 14725
imp 14726 76
imp 95 14727
imp 14723 14728
all 14729
s 207
spec 112 14731 3864
spec 14730 210 14732
spec 14715 207 14733
+ 14480 201
+ 14735 1
= 14736 14505
imp 14737 76
all 14738
imp 14739 76
= 14681 14735
imp 14741 76
all 14742
imp 14743 76
+ 12171 530
= 14698 14745
imp 14746 76
all 14747
imp 14748 76
+ 14745 1
= 14750 5
imp 14751 76
all 14752
imp 14753 76
imp 14754 14713
imp 14749 14755
+ 206 198
spec 14730 14757 14732
spec 14756 210 14758
+ 14480 198
+ 14760 1
= 14761 14735
imp 14762 76
all 14763
imp 14764 76
= 14681 14760
imp 14766 76
all 14767
imp 14768 76
+ 12171 201
= 14698 14770
imp 14771 76
all 14772
imp 14773 76
+ 14770 1
= 14775 5
imp 14776 76
all 14777
imp 14778 76
imp 14779 14713
imp 14774 14780
+ 206 221
spec 14730 14782 14732
spec 14781 14757 14783
= 14731 14782
= 14680 1
imp 14786 14713
spec 97 14731 3864
spec 14787 14782 14788
= 1 14760
addS 206 99
law 14791
refl 14782
law 14793
subst 14790 14782 14731 14792 14794
mp 14785 14789 14795
mp 14769 14784 14796
+ 14480 1
= 14798 14480
imp 14799 76
all 14800
imp 14801 76
+ 12171 1
= 14803 12171
imp 14804 76
all 14805
imp 14806 76
+ 12171 5
= 14775 14808
imp 14809 76
all 14810
imp 14811 76
imp 11866 14812
imp 14807 14813
+ 14716 1
= 14815 14716
imp 14816 76
all 14817
imp 14818 76
+ 14716 17
+ 14820 1
+ 14716 5
= 14821 14822
imp 14823 76
all 14824
imp 14825 76
imp 95 14826
imp 14819 14827
all 14828
* 755 200
+ 14830 1
= 14831 99
imp 14832 76
all 14833
imp 14834 76
+ 14830 17
+ 14836 1
= 14837 122
imp 14838 76
all 14839
imp 14840 76
imp 95 14841
imp 14835 14842
all 14843
all 14844
spec 131 206 3864
spec 14845 206 14846
spec 14829 221 14847
spec 14814 198 14848
spec 79 206 3864
mp 14802 14849 14850
mp 205 14851 3864
mp 14765 14797 14852
mp 14744 14759 14853
+ 14504 1
= 14855 14505
imp 14856 76
all 14857
imp 14858 76
= 14736 14504
imp 14860 76
all 14861
imp 14862 76
= 14750 14699
imp 14864 76
all 14865
imp 14866 76
+ 14699 1
= 14868 5
imp 14869 76
all 14870
imp 14871 76
imp 14872 14754
imp 14867 14873
+ 14716 1433
+ 14875 1
= 14876 17
imp 14877 76
all 14878
imp 14879 76
= 14876 5
imp 14881 76
all 14882
imp 14883 76
imp 95 14884
imp 14880 14885
all 14886
spec 112 14757 3864
spec 14887 209 14888
spec 14874 210 14889
* 201 146
+ 14891 1
= 14892 14504
imp 14893 76
all 14894
imp 14895 76
= 14736 14891
imp 14897 76
all 14898
imp 14899 76
* 530 221
= 14750 14901
imp 14902 76
all 14903
imp 14904 76
+ 14901 1
= 14906 5
imp 14907 76
all 14908
imp 14909 76
imp 14910 14754
imp 14905 14911
* 198 6
spec 14887 14913 14888
spec 14912 209 14914
= 14757 14913
= 14735 1
imp 14917 14754
spec 97 14757 3864
spec 14918 14913 14919
= 1 14891
mulS 198 5
law 14922
refl 14913
law 14924
subst 14921 14913 14757 14923 14925
mp 14916 14920 14926
mp 14900 14915 14927
= 456 201
imp 14929 76
all 14930
imp 14931 76
= 7095 530
imp 14933 76
all 14934
imp 14935 76
= 14906 531
imp 14937 76
all 14938
imp 14939 76
imp 12534 14940
imp 14936 14941
= 8506 1433
imp 14943 76
all 14944
imp 14945 76
* 1433 17
+ 14947 1
= 14948 1434
imp 14949 76
all 14950
imp 14951 76
imp 95 14952
imp 14946 14953
all 14954
= 9261 99
imp 14956 76
all 14957
imp 14958 76
* 755 17
+ 14960 1
= 14961 135
imp 14962 76
all 14963
imp 14964 76
imp 95 14965
imp 14959 14966
all 14967
all 14968
spec 144 198 3864
spec 14969 198 14970
spec 14955 6 14971
spec 14942 1 14972
spec 79 198 3864
mp 14932 14973 14974
mp 182 14975 3864
mp 14896 14928 14976
mp 14863 14890 14977
= 210 210
spec 14857 17 3864
mp 14979 14980 14619
intro 14981
mp 14859 14978 14982
mp 14740 14854 14983
mp 14695 14734 14984
= 210 207
= 14505 1
imp 14987 14709
spec 97 210 3864
spec 14988 207 14989
= 1 14481
refl 207
law 14992
subst 14991 207 200 3864 14993
subst 14987 200 207 14994 3864
mp 14986 14990 14995
mp 14691 14985 14996
mp 14685 14686 14997
intro 14998
imp 174 76
spec 196 1 3864
spec 195 5 15001
mp 15000 15002 3864
mp 182 14999 15003
intro 15004
dne 15005
intro 15006
intro 15007
intro 15008
gen 15009
gen 15010
gen 15011
gen 15012
gen 15013
gen 15014
mp 220 14679 15015
intro 15016
imp 4243 76
spec 185 1 3864
spec 184 5 15019
imp 108 76
imp 15021 14491
spec 176 5 3864
spec 15022 1 15023
mp 170 15024 3864
mp 174 15020 15025
imp 14296 108
spec 97 5 3864
spec 15027 1 15028
subst 4243 1 5 3864 4300
mp 91 15029 15030
mp 95 3864 15031
intro 15032
mp 15018 15026 15033
intro 15034
gen 15035
gen 15036
mp 197 15017 15037
intro 15038
= 147 17
imp 15040 76
all 15041
imp 15042 76
spec 159 5 3864
= 199 17
imp 15045 76
all 15046
imp 15047 76
= 199 5
imp 15049 76
all 15050
imp 15051 76
imp 95 15052
imp 15048 15053
all 15054
spec 112 6 3864
spec 15055 1 15056
spec 12536 5 15057
imp 14296 76
imp 15059 12534
imp 108 15060
spec 185 5 3864
spec 15061 1 15062
mp 95 15063 3864
mp 178 15064 3864
mp 182 15058 15065
mp 174 15066 3864
mp 15043 15044 15067
intro 15068
dne 15069
intro 15070
intro 15071
gen 15072
gen 15073
mp 190 15039 15074
intro 15075
spec 168 1 3864
mp 162 15077 3864
= 199 99
imp 15079 76
all 15080
imp 15081 76
spec 15080 1 3864
+ 198 5
= 15084 1
= 1 120
refl 122
law 15087
subst 15086 122 17 3864 15088
subst 3250 17 122 15089 3873
= 15084 115
subst 3876 5 163 3864 4240
+ 316 9002
+ 99 163
+ 114 6
= 1 15095
= 15095 1
+ 99 317
+ 316 5
+ 114 15099
= 15100 1
+ 316 100
+ 316 8935
= 15103 317
spec 8914 1 8915
refl 15102
law 15106
subst 15104 100 9002 15105 15107
+ 114 317
+ 316 115
= 15109 15110
spec 8924 316 8925
spec 15111 1 15112
subst 15101 15102 15093 15108 15113
= 15095 115
= 6 1
+ 1 316
spec 15 1 3864
spec 14 316 15118
+ 5 316
= 1 15120
= 15120 1
+ 1 0
s 15123
+ 5 0
s 15125
= 15126 163
add0 1
law 15128
refl 15124
law 15130
subst 15127 15123 1 15129 15131
addS 1 0
law 15133
subst 15122 15124 163 15132 15134
refl 15117
law 15136
subst 15121 15117 163 15135 15137
subst 15116 15117 317 15119 15138
refl 15094
law 15140
subst 15115 163 317 15139 15141
subst 15097 15098 15093 15114 15142
subst 15096 15094 15093 15143 15141
+ 316 99
+ 15145 1
+ 316 114
+ 15147 5
= 15148 1
+ 15147 1
= 15150 15110
+ 15099 1
+ 316 8
= 15152 15153
all 15154
spec 23 316 3864
spec 15155 99 15156
spec 15151 1 15157
subst 15149 15102 15093 15108 15158
= 15084 13
= 198 1
+ 99 316
spec 8914 316 8915
+ 114 316
= 1 15164
= 15164 1
+ 99 0
s 15167
+ 114 0
s 15169
= 15170 163
add0 99
law 15172
refl 15168
law 15174
subst 15171 15167 99 15173 15175
addS 99 0
law 15177
subst 15166 15168 221 15176 15178
refl 15162
law 15180
subst 15165 15162 221 15179 15181
subst 15161 15162 15145 15163 15182
refl 333
law 15184
subst 15160 221 15145 15183 15185
subst 15085 15146 15093 15159 15186
subst 15085 15093 15094 15144 15187
subst 15091 163 5 15092 15188
subst 15085 122 17 15090 15189
mp 12527 15083 15190
intro 15191
mp 15082 3864 15192
intro 15193
gen 15194
mp 166 15078 15195
intro 15196
dne 15197
mp 12530 3864 15198
intro 15199
= 99 100
subst 4243 1 0 3864 4300
= 1 15167
+ 17 0
add0 17
law 15205
refl 15204
law 15207
subst 15203 15204 17 15206 15208
subst 15201 0 1 15202 15209
subst 14099 25 5 3864 15210
mp 37 3864 15211
intro 15212
dne 15213
mp 12530 3864 15214
intro 15215
mp 162 15200 15216
intro 15217
dne 15218
mp 12530 3864 15219
intro 15220
gen 15221
mp 94 3864 15222
intro 15223
dne 15224
intro 15225
intro 15226
gen 15227
gen 15228
mp 186 15076 15229
intro 15230
imp 182 76
= 8 146
imp 15233 76
all 15234
imp 15235 76
imp 15232 15236
all 15237
imp 176 15238
all 15239
imp 84 76
= 8 0
imp 15242 76
all 15243
imp 15244 76
imp 15241 15245
all 15246
ind 176
spec 84 1 3864
mp 84 3864 15249
intro 15250
dne 15251
intro 15252
gen 15253
mp 15247 15248 15254
= 25 221
imp 15256 76
all 15257
imp 15258 76
= 8 198
imp 15260 76
all 15261
imp 15262 76
spec 153 1 3864
spec 152 17 15264
= 115 5
imp 15266 76
all 15267
imp 15268 76
imp 15269 76
= 8 114
imp 15271 76
all 15272
imp 15273 76
imp 15270 15274
spec 15275 1 3864
= 199 6
imp 15277 76
all 15278
imp 15279 76
imp 15269 15280
spec 153 17 3864
spec 15281 1 15282
mp 108 15283 3864
subst 15052 163 5 15092 15284
mp 12530 3864 15285
intro 15286
mp 15021 15276 15287
mp 14491 15265 15288
subst 15263 163 5 15092 15289
mp 15259 3864 15290
intro 15291
gen 15292
mp 166 15078 15293
intro 15294
dne 15295
mp 15236 3864 15296
intro 15297
= 8 221
imp 15299 76
all 15300
imp 15301 76
spec 84 6 3864
subst 15302 0 1 15202 15303
mp 15236 3864 15304
intro 15305
mp 162 15298 15306
intro 15307
dne 15308
intro 15309
gen 15310
intro 15311
gen 15312
mp 15240 15255 15313
mp 177 15231 15314
intro 15315
= 163 0
imp 15317 76
= 6 163
imp 15319 76
all 15320
imp 15321 76
imp 15318 15322
imp 168 15323
all 15324
= 0 0
imp 15326 76
= 0 163
imp 15328 76
all 15329
imp 15330 76
imp 15327 15331
ind 168
refl 0
law 15334
mp 15326 3864 15335
intro 15336
dne 15337
intro 15338
mp 15332 15333 15339
= 163 163
spec 15320 1 3864
refl 163
law 15343
mp 15341 15342 15344
intro 15345
intro 15346
intro 15347
gen 15348
mp 15325 15340 15349
mp 169 15316 15350
intro 15351
nz 1
law 15353
+ 5 163
= 15355 15125
+ 1 6
= 15357 15123
= 6 0
imp 15358 15359
+ 1 146
= 15361 13
= 146 5
imp 15362 15363
all 15364
spec 46 163 3864
spec 15365 0 15366
spec 15360 5 15367
+ 17 6
= 15369 1
+ 146 5
= 15371 1
= 1 15204
add0 5
law 15374
refl 15125
law 15376
subst 15373 15125 5 15375 15377
subst 15372 5 15125 15378 3864
+ 316 13
= 1 15371
+ 316 17
+ 15382 5
= 15383 1
+ 316 18
= 15385 317
refl 15153
law 15387
subst 15386 8 13 8949 15388
+ 15382 1
+ 316 25
= 15390 15391
spec 15155 5 15156
spec 15392 1 15393
subst 15384 15153 15380 15389 15394
= 15371 13
= 146 1
spec 8947 316 8948
+ 17 316
= 1 15399
= 15399 1
s 15204
= 15402 163
refl 15126
law 15404
subst 15403 15125 5 15375 15405
addS 5 0
law 15407
subst 15401 15126 6 15406 15408
refl 15120
law 15410
subst 15400 15120 6 15409 15411
subst 15397 15120 15099 15398 15412
refl 7
law 15414
subst 15396 6 15099 15413 15415
subst 15372 15152 15380 15395 15416
subst 15381 7 15380 15417 15415
+ 5 317
+ 17 15099
= 15420 1
+ 17 317
= 15422 15391
spec 8967 316 8968
spec 15423 1 15424
subst 15421 15153 15380 15389 15425
= 15369 25
refl 15355
law 15428
subst 15427 163 317 15139 15429
subst 15370 15419 15380 15426 15430
subst 15370 15380 7 15418 15431
subst 15370 7 15125 15379 15432
mp 15356 15368 15433
mp 15317 15354 15434
mp 76 3864 15435
intro 15436
gen 15437
mp 157 3864 15438
intro 15439
dne 15440
intro 15441
gen 15442
mp 160 15352 15443
intro 15444
= 333 146
imp 15446 76
all 15447
imp 15448 76
spec 15447 1 3864
+ 221 5
= 15451 163
= 1 122
refl 25
law 15454
subst 15453 25 5 3864 15455
subst 3876 5 25 15456 4240
= 15451 1
+ 316 42
s 25
s 122
= 1 15461
= 15461 1
+ 42 316
+ 8873 316
= 15465 1
+ 1 15382
= 15419 15153
spec 34 1 3864
spec 33 316 15469
spec 15468 17 15470
+ 1 15399
+ 5 15162
= 15473 8
spec 9003 316 9004
refl 15472
law 15476
subst 15474 15399 15382 15475 15477
+ 8873 1
= 15479 8899
spec 23 1 3864
spec 22 17 15481
spec 15480 316 15482
subst 15466 15472 15467 15478 15483
subst 15466 15467 15459 15471 15484
s 42
= 1 15465
+ 42 0
s 15488
+ 8873 0
s 15490
= 15491 163
add0 42
law 15493
refl 15489
law 15495
subst 15492 15488 42 15494 15496
addS 42 0
law 15498
subst 15466 15489 15486 15497 15499
refl 15464
law 15501
subst 15487 15464 15486 15500 15502
= 15461 163
refl 15460
law 15505
subst 15504 25 42 9005 15506
subst 15463 15486 15464 15503 15507
subst 15463 15464 15459 15485 15508
subst 15462 15460 15459 15509 15506
+ 15145 5
= 15511 1
+ 316 122
= 15513 317
refl 15391
law 15515
subst 15514 25 42 9005 15516
= 15146 15102
spec 15155 17 15156
spec 15518 1 15519
subst 15512 15391 15459 15517 15520
= 15451 13
= 221 1
= 1 15162
= 15162 1
= 15168 163
refl 15402
law 15527
subst 15526 15204 17 15206 15528
addS 17 0
law 15530
subst 15525 15402 146 15529 15531
refl 15399
law 15533
subst 15524 15399 146 15532 15534
subst 15523 15399 15382 15475 15535
refl 147
law 15537
subst 15522 146 15382 15536 15538
subst 15458 15390 15459 15521 15539
subst 15458 15459 15460 15510 15540
subst 15452 25 5 15457 15541
mp 148 15450 15542
intro 15543
mp 15449 3864 15544
intro 15545
gen 15546
mp 94 3864 15547
intro 15548
dne 15549
intro 15550
gen 15551
gen 15552
mp 154 15445 15553
intro 15554
* 200 99
+ 15556 1
= 15557 133
imp 15558 76
all 15559
imp 15560 76
* 529 114
+ 15562 1
= 15563 15556
imp 15564 76
all 15565
imp 15566 76
* 5 99
* 114 1
+ 15568 15569
+ 15556 15570
= 15571 133
spec 15565 15570 3864
* 17 114
+ 15574 57
+ 15562 15575
* 1 99
= 15576 15577
+ 200 5
+ 529 17
= 1 15580
refl 15579
law 15582
subst 15581 15579 114 3864 15583
subst 9022 114 15579 15584 9024
* 15580 5
+ 15574 15586
+ 15562 15587
* 15580 1
= 15588 15589
= 1 8935
refl 100
law 15592
subst 15591 100 17 3864 15593
subst 3250 17 100 15594 3873
= 15588 1
* 1 200
* 99 200
+ 15568 15598
+ 15597 15599
+ 57 15600
* 15579 100
* 15580 8935
= 1 15603
= 15603 1
+ 5 200
* 15606 9002
+ 17 529
+ 5 114
* 15608 15609
= 15610 1
+ 57 15568
+ 15597 15598
+ 15612 15613
* 5 17
+ 15615 15574
* 5 529
* 114 529
+ 15617 15618
+ 15616 15619
= 15620 1
+ 15568 15613
+ 57 15622
+ 15574 15619
+ 15615 15624
+ 15615 1
= 15625 15626
+ 15617 1
+ 15574 15628
+ 15574 1
+ 15617 15630
= 15629 15631
+ 15598 8
+ 15598 1
+ 5 15634
= 15633 15635
all 15636
spec 34 15568 3864
spec 15637 15597 15638
spec 15632 15598 15639
refl 15623
law 15641
subst 15627 15622 15600 15640 15642
+ 15616 1
+ 15615 15630
= 15644 15645
* 17 99
+ 15647 5
+ 15648 1
+ 15647 8
= 15649 15650
all 15651
spec 23 57 3864
spec 15652 15568 15653
spec 15646 15613 15654
subst 15621 15623 15601 15643 15655
* 5 9002
* 200 9002
+ 15657 15658
* 17 15609
* 529 15609
+ 15660 15661
= 15662 1
+ 15612 15658
+ 15616 15661
= 15665 15644
= 15661 1
* 200 1
+ 15668 15556
* 529 5
+ 15670 15562
= 15671 1
+ 15597 15556
+ 15617 15562
= 15674 15628
* 529 1
* 1 529
= 15676 15677
spec 59 200 3864
spec 15678 99 15679
refl 15673
law 15681
subst 15675 15556 15598 15680 15682
+ 1 15562
= 15671 15684
spec 15678 1 15679
refl 15669
law 15687
subst 15685 15668 15597 15686 15688
subst 15672 15673 15613 15683 15689
* 529 8
+ 15670 15676
= 15691 15692
* 387 8
* 387 5
* 387 1
+ 15695 15696
= 15694 15697
all 15698
spec 67 200 3864
spec 15699 1 15700
spec 15693 99 15701
subst 15667 15669 15613 15690 15702
refl 15664
law 15704
subst 15666 15658 15613 15703 15705
+ 1 15661
= 15662 15707
= 15660 1
+ 52 15568
+ 62 15574
+ 1 15574
= 15711 15712
* 1 17
= 63 15714
spec 59 5 3864
spec 15715 1 15716
refl 15710
law 15718
subst 15713 52 57 15717 15719
* 99 8
* 99 1
+ 135 15722
= 15721 15723
all 15724
spec 67 5 3864
spec 15725 1 15726
spec 65 99 15727
subst 15709 15710 15612 15720 15728
refl 15659
law 15730
subst 15708 15657 15612 15729 15731
subst 15663 15664 15614 15706 15732
* 15608 1
+ 63 15676
= 15734 15735
* 122 1
+ 15722 52
= 15737 15738
all 15739
spec 73 5 3864
spec 15740 200 15741
spec 15736 9002 15742
subst 15611 15659 15614 15733 15743
subst 15611 15614 15601 15656 15744
* 15606 100
* 15608 8935
= 15747 15734
refl 15746
law 15749
subst 15748 100 9002 15105 15750
* 1 8935
= 15603 15752
+ 529 1
+ 1 529
= 15754 15755
spec 15 200 3864
spec 15756 5 15757
refl 15602
law 15759
subst 15753 15579 15606 15758 15760
subst 15605 15746 15607 15751 15761
subst 15605 15607 15601 15745 15762
subst 15604 15602 15601 15763 15760
+ 15597 15568
+ 57 15765
+ 15598 15766
+ 15617 15574
+ 15615 15768
+ 15618 15769
= 15770 1
+ 15598 15765
+ 57 15772
+ 15618 15768
+ 15615 15774
= 15775 15626
= 15774 1
+ 15598 15568
+ 15597 15778
+ 15618 15574
+ 15617 15780
= 15781 15628
+ 15618 1
+ 1 15618
= 15783 15784
spec 15 15598 3864
spec 15785 15568 15786
refl 15779
law 15788
subst 15782 15778 15599 15787 15789
+ 15618 15628
+ 15617 15783
= 15791 15792
* 200 387
+ 15794 8
+ 15794 1
+ 5 15796
= 15795 15797
all 15798
spec 34 15598 3864
spec 15799 15597 15800
spec 15793 15568 15801
subst 15777 15779 15600 15790 15802
refl 15773
law 15804
subst 15776 15772 15600 15803 15805
+ 15618 15626
+ 15615 15783
= 15807 15808
spec 15799 57 15800
spec 15809 15765 15810
subst 15771 15773 15601 15806 15811
* 15579 1
+ 15568 15813
+ 15598 15814
+ 15618 15587
= 15816 15783
= 15587 1
+ 57 15597
+ 15568 15819
+ 15615 15617
+ 15574 15821
= 15822 1
+ 15568 15597
+ 57 15824
+ 15574 15617
+ 15615 15826
= 15827 15626
= 15630 15712
spec 15 15568 3864
spec 15829 15597 15830
refl 15825
law 15832
subst 15828 15824 15765 15831 15833
+ 15574 15626
= 15835 15645
spec 15637 57 15638
spec 15836 15597 15837
subst 15823 15825 15766 15834 15838
= 15587 15630
= 15586 1
* 15606 1
* 15608 5
= 15843 1
+ 52 15668
+ 62 15670
= 15846 1
+ 57 15668
+ 15615 15670
= 15849 15626
refl 15848
law 15851
subst 15850 15668 15597 15686 15852
+ 1 15670
= 15846 15854
refl 15845
law 15856
subst 15855 52 57 15717 15857
subst 15847 15848 15819 15853 15858
spec 15736 1 15742
subst 15844 15845 15819 15859 15860
= 15586 57
refl 15813
law 15863
subst 15862 15579 15606 15758 15864
subst 15841 15842 15819 15861 15865
refl 15814
law 15867
subst 15840 15813 15819 15866 15868
subst 15818 15820 15766 15839 15869
refl 15815
law 15871
subst 15817 15814 15766 15870 15872
+ 1 15587
= 15588 15874
+ 15556 15814
refl 15876
law 15877
subst 15875 15556 15598 15680 15878
subst 15596 15815 15767 15873 15879
subst 15596 15767 15601 15812 15880
subst 15596 15601 15602 15764 15881
subst 15590 100 17 15595 15882
subst 15578 15579 114 15585 15883
mp 15572 15573 15884
intro 15885
mp 15567 3864 15886
intro 15887
gen 15888
mp 103 3864 15889
intro 15890
dne 15891
mp 15561 3864 15892
intro 15893
gen 15894
mp 118 3864 15895
intro 15896
dne 15897
intro 15898
intro 15899
gen 15900
gen 15901
gen 15902
gen 15903
mp 145 15555 15904
intro 15905
+ 200 99
+ 15907 1
= 15908 120
imp 15909 76
all 15910
imp 15911 76
+ 529 114
+ 15913 1
= 15914 15907
imp 15915 76
all 15916
imp 15917 76
+ 15907 8
= 15919 120
spec 15916 8 3864
+ 15913 18
= 15922 9002
+ 15580 1
= 15922 15924
= 15922 1
+ 99 200
+ 5 15927
+ 1 15928
+ 15579 100
+ 15580 8935
= 1 15931
= 15931 1
+ 15606 9002
+ 15608 15609
= 15935 1
+ 1 15927
+ 5 15937
spec 32 15927 8969
+ 200 9002
+ 5 15940
+ 529 15609
+ 17 15942
= 15943 25
= 15942 1
+ 1 15907
+ 5 15913
= 15947 8
spec 15756 99 15757
refl 15946
law 15950
subst 15948 15907 15927 15949 15951
+ 529 8
+ 5 15754
= 15953 15954
+ 387 8
+ 5 12516
= 15956 15957
all 15958
spec 34 200 3864
spec 15959 1 15960
spec 15955 99 15961
subst 15945 15946 15937 15952 15962
refl 15941
law 15964
subst 15944 15940 15937 15963 15965
+ 15608 1
+ 17 15754
= 15967 15968
spec 8993 200 8994
spec 15969 9002 15970
subst 15936 15941 15938 15966 15971
subst 15936 15938 15929 15939 15972
+ 15606 100
+ 15608 8935
= 15975 15967
refl 15974
law 15977
subst 15976 100 9002 15105 15978
+ 1 8935
= 15931 15980
refl 15930
law 15982
subst 15981 15579 15606 15758 15983
subst 15933 15974 15934 15979 15984
subst 15933 15934 15929 15973 15985
subst 15932 15930 15929 15986 15983
+ 15927 13
+ 114 529
+ 15989 8870
= 15990 1
+ 1 15606
+ 99 15992
+ 5 15608
+ 114 15994
= 15995 1
+ 99 15606
+ 1 15997
+ 114 15608
+ 5 15999
= 16000 8
+ 114 25
= 16002 8989
spec 8924 5 8925
spec 16003 200 16004
refl 15998
law 16006
subst 16001 15997 15928 16005 16007
spec 8890 15606 8926
subst 15996 15998 15929 16008 16009
+ 200 13
+ 99 16011
+ 529 8870
+ 114 16013
= 16014 115
= 16013 1
+ 1 15579
+ 5 15580
= 16018 8
refl 16017
law 16020
subst 16019 15579 15606 15758 16021
spec 15955 5 15961
subst 16016 16017 15992 16022 16023
refl 16012
law 16025
subst 16015 16011 15992 16024 16026
+ 15989 1
+ 114 15754
= 16028 16029
+ 15579 1
= 16031 8920
all 16032
spec 23 99 3864
spec 16033 200 16034
spec 16030 13 16035
subst 15991 16012 15993 16027 16036
subst 15991 15993 15929 16010 16037
+ 15927 8
+ 15989 18
= 16040 16028
refl 16039
law 16042
subst 16041 8 13 8949 16043
= 15922 8953
refl 15919
law 16046
subst 16045 15907 15927 15949 16047
subst 15926 16039 15988 16044 16048
subst 15926 15988 15929 16038 16049
subst 15926 15929 15930 15987 16050
subst 15925 100 17 15595 16051
subst 15923 15579 114 15585 16052
mp 15920 15921 16053
intro 16054
mp 15918 3864 16055
intro 16056
gen 16057
mp 103 3864 16058
intro 16059
dne 16060
mp 15912 3864 16061
intro 16062
gen 16063
mp 118 3864 16064
intro 16065
dne 16066
intro 16067
intro 16068
gen 16069
gen 16070
gen 16071
gen 16072
mp 132 15906 16073
intro 16074
= 115 17
imp 16076 76
all 16077
imp 16078 76
= 8921 99
imp 16080 76
all 16081
imp 16082 76
= 8888 17
spec 16081 8 3864
+ 200 18
= 16086 1
= 16086 13
+ 200 17
= 1 16089
refl 8935
law 16091
subst 16090 8935 99 3864 16092
refl 99
law 16094
subst 1823 99 8935 16093 16095
+ 1 15609
+ 16089 5
= 1 16098
= 16098 1
+ 15609 1
+ 17 200
+ 16102 5
= 16103 1
+ 5 8913
spec 32 114 8969
+ 17 15579
= 16107 25
= 8921 9016
spec 15 114 3864
spec 16109 1 16110
refl 8889
law 16112
subst 16108 115 8913 16111 16113
+ 16102 1
+ 17 8921
= 16115 16116
spec 8993 114 8994
spec 16117 1 16118
subst 16104 8889 16105 16114 16119
subst 16104 16105 16097 16106 16120
= 16098 13
spec 16109 5 16110
refl 8936
law 16124
subst 16122 8935 15609 16123 16125
subst 16100 16101 16097 16121 16126
subst 16099 8936 16097 16127 16125
+ 114 13
+ 200 8870
= 16130 1
+ 5 16089
= 16132 8
refl 15980
law 16134
subst 16133 8935 15609 16123 16135
all 15955
spec 34 114 3864
spec 16137 1 16138
spec 8923 5 16139
subst 16131 15980 16097 16136 16140
= 16086 8921
refl 8888
law 16143
subst 16142 8 13 8949 16144
subst 16087 16129 16097 16141 16145
subst 16087 16097 8936 16128 16146
subst 16088 8935 99 16096 16147
subst 16087 100 17 15595 16148
mp 16084 16085 16149
intro 16150
mp 16083 3864 16151
intro 16152
gen 16153
mp 103 3864 16154
intro 16155
dne 16156
mp 16079 3864 16157
intro 16158
gen 16159
mp 103 3864 16160
intro 16161
dne 16162
intro 16163
intro 16164
gen 16165
gen 16166
gen 16167
mp 113 16075 16168
intro 16169
= 15125 1
spec 93 0 3864
= 15204 1
subst 16173 5 1 3864 15375
mp 16171 16172 16174
intro 16175
intro 16176
gen 16177
gen 16178
mp 98 16170 16179
intro 16180
= 15117 163
spec 87 316 3864
= 1 6
subst 16184 163 317 15139 15344
subst 15122 317 163 16185 15119
mp 16182 16183 16186
intro 16187
gen 16188
mp 90 16181 16189
intro 16190
spec 82 1 3864
spec 3 1 3864
mp 3 16192 16193
intro 16194
gen 16195
mp 85 16191 16196
intro 16197
= 15123 1
spec 77 0 3864
mp 16199 16200 15129
intro 16201
gen 16202
mp 80 16198 16203
intro 16204
* 6842 5
= 16206 1
* 1 18
* 5 6842
= 16209 1
+ 15714 57
+ 15568 15615
= 16212 1
+ 63 57
+ 135 15615
+ 135 1
= 16215 16216
spec 59 1 3864
spec 58 5 16218
refl 16214
law 16220
subst 16217 57 52 16219 16221
+ 1 15615
= 16212 16223
spec 58 17 16218
refl 16211
law 16226
subst 16224 15714 63 16225 16227
subst 16213 16214 70 16222 16228
* 5 100
+ 15568 52
= 16230 16231
spec 67 1 3864
spec 66 17 16233
spec 16232 5 16234
subst 16210 16211 70 16229 16235
* 6842 1
* 1 6842
= 16237 16238
spec 59 18 3864
spec 16239 1 16240
subst 16207 16208 70 16236 16241
gen 16242
gen 16243
gen 16244
mp 74 16205 16245
intro 16246
* 17 15355
* 17 163
+ 62 16249
= 16248 16250
imp 65 16251
all 16252
* 5 15123
* 5 0
+ 52 16255
= 16254 16256
ind 65
* 17 15125
= 16259 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 16263 16264
* 17 0
= 1 16266
mul0 5
law 16268
refl 16255
law 16270
subst 16267 16255 0 16269 16271
refl 16262
law 16273
subst 16265 0 16255 16272 16274
= 1 16263
add0 52
law 16277
subst 16276 16262 52 16278 16274
subst 16261 16262 16256 16275 16279
= 16259 63
refl 16254
law 16282
subst 16281 15123 1 15129 16283
subst 16260 52 16256 16280 16284
mp 16257 16258 16285
* 99 15369
= 16287 1
* 17 9
* 99 812
= 16290 1
+ 61 17
* 99 18
+ 16293 99
= 16294 1
+ 64 17
+ 772 135
+ 16297 99
= 16298 1
+ 63 17
+ 62 16300
+ 135 99
+ 772 16302
+ 772 1
= 16303 16304
* 99 6
= 1 16306
mulS 17 1
law 16308
refl 16249
law 16310
subst 16307 16249 16300 16309 16311
refl 16301
law 16313
subst 16305 16300 16249 16312 16314
+ 16297 1
+ 772 16216
= 16316 16317
* 114 99
+ 16319 5
+ 16320 1
+ 16319 8
= 16321 16322
all 16323
spec 23 62 3864
spec 16324 63 16325
spec 16318 17 16326
subst 16299 16301 16250 16315 16327
= 16294 9002
refl 16292
law 16330
subst 16329 61 64 3864 16331
subst 16295 16296 16250 16328 16332
mulS 17 8
law 16334
subst 16291 16292 16250 16333 16335
= 16287 15722
addS 5 1
law 16338
refl 16248
law 16340
subst 16337 15355 9 16339 16341
subst 16288 16289 16250 16336 16342
intro 16343
gen 16344
mp 16253 16286 16345
gen 16346
gen 16347
mp 68 16247 16348
intro 16349
* 5 163
* 163 5
= 16351 16352
imp 58 16353
all 16354
* 1 0
= 16356 48
ind 58
= 16255 1
* 0 5
= 1 16360
spec 49 1 3864
refl 48
law 16363
subst 16361 48 0 16362 16364
mul0 1
law 16366
subst 16359 0 48 16365 16367
mp 16357 16358 16368
* 17 6
= 16370 1
+ 52 5
+ 62 17
= 16373 1
+ 57 5
* 6 17
= 1 16376
spec 55 1 3864
spec 54 5 16378
refl 16352
law 16380
subst 16377 16352 16375 16379 16381
= 16373 42
refl 16372
law 16384
subst 16383 52 57 3864 16385
subst 16374 16375 16352 16382 16386
mulS 5 1
law 16388
subst 16371 16372 16352 16387 16389
intro 16390
gen 16391
mp 16355 16369 16392
gen 16393
mp 60 16350 16394
intro 16395
* 6 163
+ 16351 163
= 16397 16398
imp 54 16399
all 16400
* 163 0
+ 16356 0
= 16402 16403
ind 54
* 6 0
= 16406 1
= 0 1
+ 16255 0
= 1 16409
add0 16356
law 16411
refl 16403
law 16413
subst 16410 16403 16356 16412 16414
= 1 16255
refl 16356
law 16417
subst 16416 16356 0 16367 16418
subst 16408 16356 16403 16415 16419
mul0 163
law 16421
subst 16407 0 16403 16420 16422
mp 16404 16405 16423
* 146 6
= 16425 1
+ 51 6
+ 433 146
= 16428 1
+ 53 6
+ 62 5
+ 16431 146
= 16432 1
+ 53 5
s 16434
+ 16431 17
s 16436
= 16437 1
+ 16372 1
s 16439
+ 16373 5
s 16441
= 16442 1
+ 16372 163
+ 16373 6
= 16445 15357
= 1 16370
refl 16351
law 16448
subst 16447 16351 16372 16389 16449
refl 16444
law 16451
subst 16446 16372 16351 16450 16452
= 1 16445
addS 16372 1
law 16455
subst 16454 16444 16440 16456 16452
subst 16443 16444 16398 16453 16457
= 16437 163
+ 16431 1
+ 16264 5
= 16460 16461
+ 772 5
+ 16463 1
+ 16304 5
= 16464 16465
all 16466
spec 29 52 3864
spec 16467 1 16468
spec 16462 5 16469
refl 16435
law 16471
subst 16459 16434 16439 16470 16472
subst 16438 16440 16398 16458 16473
addS 53 5
law 16475
subst 16433 16435 16398 16474 16476
= 16428 15361
refl 16427
law 16479
subst 16478 51 53 3864 16480
subst 16429 16430 16398 16477 16481
mulS 6 1
law 16483
subst 16426 16427 16398 16482 16484
intro 16485
gen 16486
mp 16401 16424 16487
gen 16488
mp 56 16396 16489
intro 16490
* 0 163
= 16492 0
imp 49 16493
all 16494
* 0 0
= 16496 0
ind 49
mul0 0
law 16499
mp 16497 16498 16500
* 0 6
= 16502 1
+ 48 0
+ 16360 0
= 16505 1
add0 48
law 16507
subst 16506 48 0 3864 16508
mulS 0 1
law 16510
subst 16503 16504 0 16509 16511
intro 16512
gen 16513
mp 16495 16501 16514
mp 50 16491 16515
intro 16516
= 100 25
imp 16518 14467
= 115 8
= 114 5
imp 16520 16521
all 16522
spec 40 17 3864
spec 16523 5 16524
spec 16519 1 16525
= 122 1
= 8873 1
spec 14 5 15118
subst 16528 13 8 16529 3864
subst 16527 42 8 16530 9005
mp 36 16526 16531
intro 16532
gen 16533
gen 16534
gen 16535
mp 47 16517 16536
intro 16537
+ 17 163
= 16539 15355
imp 16540 37
imp 38 16541
all 16542
= 15125 15123
imp 16544 91
ind 38
subst 16173 15123 1 15129 3864
subst 14296 15125 1 16547 15378
intro 16548
mp 16545 16546 16549
= 15460 9
inj 25 8
law 16552
+ 99 6
= 16554 1
subst 16555 15355 9 16339 3864
= 1 16554
addS 17 1
law 16558
refl 16539
law 16560
subst 16557 16539 15460 16559 16561
subst 15463 16539 9 16556 16562
mp 16551 16553 16563
mp 36 3864 16564
intro 16565
intro 16566
gen 16567
mp 16543 16550 16568
gen 16569
gen 16570
mp 41 16538 16571
intro 16572
+ 99 18
= 16574 1
+ 6842 5
= 16576 1
+ 8870 1
+ 8862 1
= 16579 8886
spec 8993 17 8994
spec 16580 1 16581
= 16576 13
spec 9003 5 9004
refl 19
law 16585
subst 16583 18 8870 16584 16586
subst 16577 16578 31 16582 16587
= 1 16576
+ 6842 1
= 16590 8885
spec 8938 5 8939
spec 16591 1 16592
subst 16589 19 20 16593 16586
subst 16575 19 31 16588 16594
gen 16595
gen 16596
gen 16597
mp 35 16573 16598
intro 16599
+ 17 13
+ 122 17
= 1 16602
spec 8938 1 8939
spec 8992 5 16604
refl 26
law 16606
subst 16603 26 16601 16605 16607
= 16574 100
refl 20
law 16610
subst 16609 8 13 8949 16611
subst 16575 16601 26 16608 16612
subst 16577 20 26 16613 16593
gen 16614
gen 16615
gen 16616
mp 30 16600 16617
intro 16618
+ 18 163
+ 17 15355
= 16620 16621
imp 21 16622
all 16623
+ 8 0
+ 5 15123
= 16625 16626
ind 21
+ 18 0
= 16629 1
= 18 25
= 1 15125
refl 15123
law 16633
subst 16632 15123 1 15129 16634
refl 8
law 16636
subst 16631 1 15123 16635 16637
add0 8
law 16639
subst 16630 8 16626 16638 16640
mp 16627 16628 16641
+ 6842 6
= 16643 1
s 19
s 16576
= 16646 1
s 20
s 16574
= 16649 1
+ 17 9
+ 99 812
= 16652 100
= 1 15369
subst 16654 15355 9 16339 15429
refl 16651
law 16656
subst 16653 9 15355 16655 16657
= 1 16652
addS 17 8
law 16660
subst 16659 16651 16648 16661 16657
subst 16650 16651 16621 16658 16662
= 16646 163
refl 16645
law 16665
subst 16664 19 20 3864 16666
subst 16647 16648 16621 16663 16667
addS 18 1
law 16669
subst 16644 16645 16621 16668 16670
intro 16671
gen 16672
mp 16624 16642 16673
gen 16674
gen 16675
mp 24 16619 16676
intro 16677
+ 163 5
= 15355 16679
imp 14 16680
all 16681
= 15123 2
ind 14
+ 0 5
= 1 16685
refl 2
law 16687
subst 16686 2 1 16193 16688
subst 16171 1 2 16689 15129
mp 16683 16684 16690
= 812 1
s 13
+ 6 17
= 1 16694
spec 11 1 3864
spec 10 5 16696
refl 16679
law 16698
subst 16695 16679 16693 16697 16699
= 812 163
refl 9
law 16702
subst 16701 8 13 3864 16703
subst 16692 16693 16679 16700 16704
subst 15370 9 16679 16705 16339
intro 16706
gen 16707
mp 16682 16691 16708
gen 16709
mp 16 16678 16710
intro 16711
+ 6 163
s 15355
= 16713 16714
imp 10 16715
all 16716
+ 163 0
= 16718 15124
ind 10
+ 6 0
= 16721 1
subst 15319 1 15123 16635 15344
add0 163
law 16724
subst 16722 163 15124 16723 16725
mp 16719 16720 16726
+ 146 6
= 16728 1
s 7
s 15371
= 16731 1
s 9
s 812
= 16734 163
refl 16733
law 16736
subst 16735 9 15355 16655 16737
= 16731 163
refl 16730
law 16740
subst 16739 7 9 3864 16741
subst 16732 16733 16714 16738 16742
addS 6 1
law 16744
subst 16729 16730 16714 16743 16745
intro 16746
gen 16747
mp 16717 16727 16748
gen 16749
mp 12 16712 16750
intro 16751
+ 0 163
= 16753 163
imp 3 16754
all 16755
= 4302 0
ind 3
mp 16757 16758 4305
+ 0 6
= 16760 1
s 2
s 16685
= 16763 163
refl 16762
law 16765
subst 16764 2 1 3864 16766
addS 0 1
law 16768
subst 16761 16762 163 16767 16769
intro 16770
gen 16771
mp 16756 16759 16772
mp 4 16752 16773"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, (((∀ n13 : Nat, ((((Nat.succ n9) + n13) = n8) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n14))) + n10)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n4)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4)) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((((((∀ n23 : Nat, (((n15 + n23) = (Nat.succ n4)) → False)) → False) → ((n15 + n18) = (Nat.succ n4))) → ((((∀ n23 : Nat, ((((Nat.succ n4) + n23) = n15) → False)) → False) → (n18 = 0)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ n4)) + n23) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n23 : Nat, (((n15 + n23) = (Nat.succ n4)) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n15 + n23) = (Nat.succ n4)) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n4)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n15) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n19) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n9) → False)) → False) → (n20 = 0)) → ((((∀ n23 : Nat, (((n9 + n23) = n18) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n9 + n23) = n18) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n9) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n9) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n9) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n20) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (n26 * n5)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n15) * n1))) → False)) → False) → (((∀ n23 : Nat, ((n0 = ((n23 * (Nat.succ ((Nat.succ n15) * n1))) + n22)) → False)) → False) → False)) → False) → ((n17 = (((n19 * n20) * n21) * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n18 : Nat, ((((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4)) → False)) → False) → False) → (n17 = 0)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n13 : Nat, (((∀ n14 : Nat, (((((((∀ n15 : Nat, ((((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n14))) → False)) → False) → (((∀ n15 : Nat, ((n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n14))) + n11)) → False)) → False) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, ((((Nat.succ n15) + n16) = (Nat.succ n4)) → False)) → False) → ((∀ n16 : Nat, (((∀ n17 : Nat, (((((((∀ n18 : Nat, ((((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)) → False)) → False) → False)) → False) → ((((((((∀ n18 : Nat, ((((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4)) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((∀ n22 : Nat, ((((((((∀ n23 : Nat, (((n15 + n23) = (Nat.succ n4)) → False)) → False) → ((n15 + n18) = (Nat.succ n4))) → ((((∀ n23 : Nat, ((((Nat.succ n4) + n23) = n15) → False)) → False) → (n18 = 0)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ n4)) + n23) = n15) → False)) → False) → (n19 = 0)) → ((((∀ n23 : Nat, (((n15 + n23) = (Nat.succ n4)) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n15 + n23) = (Nat.succ n4)) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = (Nat.succ n4)) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n15) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n19) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = n9) → False)) → False) → (n20 = 0)) → ((((∀ n23 : Nat, (((n9 + n23) = n18) → False)) → False) → ((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, (((((n9 + n23) = n18) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n18) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n18) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n9) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n9) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n9) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n23) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n25 * n26) * n20) = n24) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n23 : Nat, (((∀ n24 : Nat, (((((((∀ n25 : Nat, ((((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, (∀ n26 : Nat, (((∀ n27 : Nat, ((((Nat.succ n25) + n27) = n9) → False)) → False) → (((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, ((((Nat.succ (n26 * n5)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) → False)) → False) → (((∀ n27 : Nat, ((n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n25 : Nat, ((((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n9) * n24))) → False)) → False) → (((∀ n25 : Nat, ((n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n23 : Nat, ((((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n15) * n3))) → False)) → False) → (((∀ n23 : Nat, ((n2 = ((n23 * (Nat.succ ((Nat.succ n15) * n3))) + n22)) → False)) → False) → False)) → False) → ((n17 = (((n19 * n20) * n21) * n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n18 : Nat, ((((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4)) → False)) → False) → False) → (n17 = 0)) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) → False)) → False) → (((∀ n18 : Nat, ((n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((n9 = n4) → (n12 = (((Nat.succ n4) * n6) * n7))) → ((((n9 = n4) → False) → (n12 = 0)) → False)) → False) → (n10 = (n11 + n12)))))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n9)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ n4)) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, ((((((((∀ n27 : Nat, (((n19 + n27) = (Nat.succ n4)) → False)) → False) → ((n19 + n22) = (Nat.succ n4))) → ((((∀ n27 : Nat, ((((Nat.succ n4) + n27) = n19) → False)) → False) → (n22 = 0)) → False)) → False) → ((((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ n4)) + n27) = n19) → False)) → False) → (n23 = 0)) → ((((∀ n27 : Nat, (((n19 + n27) = (Nat.succ n4)) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((n19 + n27) = (Nat.succ n4)) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = (Nat.succ n4)) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n32))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n19) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n19) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n19) * n32))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n27) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n29 * n30) * n23) = n28) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = n14) → False)) → False) → (n24 = 0)) → ((((∀ n27 : Nat, (((n14 + n27) = n22) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((n14 + n27) = n22) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n22) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ n22) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n22) * n32))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n14) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n14) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n14) * n32))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n27) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n29 * n30) * n24) = n28) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n14) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ (n30 * n5)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n19) * n1))) → False)) → False) → (((∀ n27 : Nat, ((n0 = ((n27 * (Nat.succ ((Nat.succ n19) * n1))) + n26)) → False)) → False) → False)) → False) → ((n21 = (((n23 * n24) * n25) * n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n22 : Nat, ((((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4)) → False)) → False) → False) → (n21 = 0)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n10)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((((∀ n19 : Nat, ((((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) → False)) → False) → (((∀ n19 : Nat, ((n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)) → False)) → False) → False)) → False) → ((∀ n19 : Nat, (((∀ n20 : Nat, ((((Nat.succ n19) + n20) = (Nat.succ n4)) → False)) → False) → ((∀ n20 : Nat, (((∀ n21 : Nat, (((((((∀ n22 : Nat, ((((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)) → False)) → False) → False)) → False) → ((((((((∀ n22 : Nat, ((((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4)) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((∀ n26 : Nat, ((((((((∀ n27 : Nat, (((n19 + n27) = (Nat.succ n4)) → False)) → False) → ((n19 + n22) = (Nat.succ n4))) → ((((∀ n27 : Nat, ((((Nat.succ n4) + n27) = n19) → False)) → False) → (n22 = 0)) → False)) → False) → ((((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ n4)) + n27) = n19) → False)) → False) → (n23 = 0)) → ((((∀ n27 : Nat, (((n19 + n27) = (Nat.succ n4)) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((n19 + n27) = (Nat.succ n4)) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = (Nat.succ n4)) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n32))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n19) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n19) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n19) * n32))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n27) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n29 * n30) * n23) = n28) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = n14) → False)) → False) → (n24 = 0)) → ((((∀ n27 : Nat, (((n14 + n27) = n22) → False)) → False) → ((∀ n27 : Nat, (((∀ n28 : Nat, (((∀ n29 : Nat, (((∀ n30 : Nat, (((((n14 + n27) = n22) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n22) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ n22) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n22) * n32))) + n28)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n14) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n14) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n14) * n32))) + n29)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n31 : Nat, (((∀ n32 : Nat, (((((((∀ n33 : Nat, ((((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n33 : Nat, (∀ n34 : Nat, (((∀ n35 : Nat, ((((Nat.succ n33) + n35) = n27) → False)) → False) → (((((∀ n35 : Nat, ((((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)) → False)) → False) → False)) → False) → ((((∀ n35 : Nat, ((((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) → False)) → False) → (((∀ n35 : Nat, ((n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))) → False)) → False) → False)) → False))))) → (((((∀ n33 : Nat, ((((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32))) → False)) → False) → (((∀ n33 : Nat, ((n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n29 * n30) * n24) = n28) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((∀ n27 : Nat, (((∀ n28 : Nat, (((((((∀ n29 : Nat, ((((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, (∀ n30 : Nat, (((∀ n31 : Nat, ((((Nat.succ n29) + n31) = n14) → False)) → False) → (((((∀ n31 : Nat, ((((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)) → False)) → False) → False)) → False) → ((((∀ n31 : Nat, ((((Nat.succ (n30 * n5)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) → False)) → False) → (((∀ n31 : Nat, ((n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 * n5))) → False)) → False) → False)) → False))))) → (((((∀ n29 : Nat, ((((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28))) → False)) → False) → (((∀ n29 : Nat, ((n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n27 : Nat, ((((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n19) * n3))) → False)) → False) → (((∀ n27 : Nat, ((n2 = ((n27 * (Nat.succ ((Nat.succ n19) * n3))) + n26)) → False)) → False) → False)) → False) → ((n21 = (((n23 * n24) * n25) * n26)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → (((((∀ n22 : Nat, ((((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4)) → False)) → False) → False) → (n21 = 0)) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) → False)) → False) → (((∀ n22 : Nat, ((n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n8) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((((n14 = n4) → (n16 = (((Nat.succ n4) * n6) * n7))) → ((((n14 = n4) → False) → (n16 = 0)) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n9 = (n10 + n11)))))))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (∀ n8 : Nat, ((∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, (∀ n12 : Nat, ((∃ n13 : Nat, (((Nat.succ n9) + n13) = n8)) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n10) + n15) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n14))) + n10)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n4))) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((((∃ n18 : Nat, (((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4))) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((((∃ n23 : Nat, ((n15 + n23) = (Nat.succ n4))) → ((n15 + n18) = (Nat.succ n4))) ∧ ((∃ n23 : Nat, (((Nat.succ n4) + n23) = n15)) → (n18 = 0))) ∧ ((((∃ n23 : Nat, (((Nat.succ (Nat.succ n4)) + n23) = n15)) → (n19 = 0)) ∧ ((∃ n23 : Nat, ((n15 + n23) = (Nat.succ n4))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n15 + n23) = (Nat.succ n4)) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n4))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n15)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n19) = n24))))))))))) ∧ ((((∃ n23 : Nat, (((Nat.succ n18) + n23) = n9)) → (n20 = 0)) ∧ ((∃ n23 : Nat, ((n9 + n23) = n18)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n9 + n23) = n18) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n9)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n9) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n9) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n20) = n24))))))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ (n26 * n5)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n5))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n21)))))))) ∧ (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n15) * n1)))) ∧ (∃ n23 : Nat, (n0 = ((n23 * (Nat.succ ((Nat.succ n15) * n1))) + n22)))) ∧ (n17 = (((n19 * n20) * n21) * n22))))))))))))) ∧ (((∃ n18 : Nat, (((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4))) → False) → (n17 = 0))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → ((∃ n13 : Nat, (∃ n14 : Nat, (((∃ n15 : Nat, (((Nat.succ 0) + n15) = (Nat.succ ((Nat.succ 0) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ 0) * n14))) + 0)))) ∧ (((∃ n15 : Nat, (((Nat.succ n11) + n15) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n14)))) ∧ (∃ n15 : Nat, (n13 = ((n15 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n14))) + n11)))) ∧ (∀ n15 : Nat, ((∃ n16 : Nat, (((Nat.succ n15) + n16) = (Nat.succ n4))) → (∃ n16 : Nat, (∃ n17 : Nat, (((∃ n18 : Nat, (((Nat.succ n16) + n18) = (Nat.succ ((Nat.succ n15) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ n15) * n14))) + n16)))) ∧ ((((∃ n18 : Nat, (((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4))) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (∃ n22 : Nat, ((((∃ n23 : Nat, ((n15 + n23) = (Nat.succ n4))) → ((n15 + n18) = (Nat.succ n4))) ∧ ((∃ n23 : Nat, (((Nat.succ n4) + n23) = n15)) → (n18 = 0))) ∧ ((((∃ n23 : Nat, (((Nat.succ (Nat.succ n4)) + n23) = n15)) → (n19 = 0)) ∧ ((∃ n23 : Nat, ((n15 + n23) = (Nat.succ n4))) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n15 + n23) = (Nat.succ n4)) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = (Nat.succ n4))) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n15)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n15) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n15) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n19) = n24))))))))))) ∧ ((((∃ n23 : Nat, (((Nat.succ n18) + n23) = n9)) → (n20 = 0)) ∧ ((∃ n23 : Nat, ((n9 + n23) = n18)) → (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, (((n9 + n23) = n18) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n18)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n24) + n29) = (Nat.succ ((Nat.succ n18) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n18) * n28))) + n24)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n9)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n9) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n9) * n28))) + n25)))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n23)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ ((Nat.succ n29) * n30)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + ((Nat.succ n29) * n30))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n26) + n29) = (Nat.succ ((Nat.succ n23) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n23) * n28))) + n26)))))))) ∧ (((n25 * n26) * n20) = n24))))))))))) ∧ ((∃ n23 : Nat, (∃ n24 : Nat, (((∃ n25 : Nat, (((Nat.succ (Nat.succ 0)) + n25) = (Nat.succ ((Nat.succ 0) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ 0) * n24))) + (Nat.succ 0))))) ∧ ((∀ n25 : Nat, (∀ n26 : Nat, ((∃ n27 : Nat, (((Nat.succ n25) + n27) = n9)) → (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n25) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ n25) * n24))) + n26)))) → ((∃ n27 : Nat, (((Nat.succ (n26 * n5)) + n27) = (Nat.succ ((Nat.succ (Nat.succ n25)) * n24)))) ∧ (∃ n27 : Nat, (n23 = ((n27 * (Nat.succ ((Nat.succ (Nat.succ n25)) * n24))) + (n26 * n5))))))))) ∧ ((∃ n25 : Nat, (((Nat.succ n21) + n25) = (Nat.succ ((Nat.succ n9) * n24)))) ∧ (∃ n25 : Nat, (n23 = ((n25 * (Nat.succ ((Nat.succ n9) * n24))) + n21)))))))) ∧ (((∃ n23 : Nat, (((Nat.succ n22) + n23) = (Nat.succ ((Nat.succ n15) * n3)))) ∧ (∃ n23 : Nat, (n2 = ((n23 * (Nat.succ ((Nat.succ n15) * n3))) + n22)))) ∧ (n17 = (((n19 * n20) * n21) * n22))))))))))))) ∧ (((∃ n18 : Nat, (((Nat.succ (n15 + n9)) + n18) = (Nat.succ n4))) → False) → (n17 = 0))) ∧ ((∃ n18 : Nat, (((Nat.succ (n16 + n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n15)) * n14)))) ∧ (∃ n18 : Nat, (n13 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n15)) * n14))) + (n16 + n17))))))))))))))) → ((((n9 = n4) → (n12 = (((Nat.succ n4) * n6) * n7))) ∧ (((n9 = n4) → False) → (n12 = 0))) → (n10 = (n11 + n12)))))))))) → (∀ n9 : Nat, (∀ n10 : Nat, (∀ n11 : Nat, ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n9) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n9)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n8)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ n4))) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) ∧ ((((∃ n22 : Nat, (((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, ((((∃ n27 : Nat, ((n19 + n27) = (Nat.succ n4))) → ((n19 + n22) = (Nat.succ n4))) ∧ ((∃ n27 : Nat, (((Nat.succ n4) + n27) = n19)) → (n22 = 0))) ∧ ((((∃ n27 : Nat, (((Nat.succ (Nat.succ n4)) + n27) = n19)) → (n23 = 0)) ∧ ((∃ n27 : Nat, ((n19 + n27) = (Nat.succ n4))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((n19 + n27) = (Nat.succ n4)) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = (Nat.succ n4))) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n32))) + n28)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n19)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n19) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n19) * n32))) + n29)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n27)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)))))))) ∧ (((n29 * n30) * n23) = n28))))))))))) ∧ ((((∃ n27 : Nat, (((Nat.succ n22) + n27) = n14)) → (n24 = 0)) ∧ ((∃ n27 : Nat, ((n14 + n27) = n22)) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((n14 + n27) = n22) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n22)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ n22) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n22) * n32))) + n28)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n14)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n14) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n14) * n32))) + n29)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n27)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)))))))) ∧ (((n29 * n30) * n24) = n28))))))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n14)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ (n30 * n5)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 * n5))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)))))))) ∧ (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n19) * n1)))) ∧ (∃ n27 : Nat, (n0 = ((n27 * (Nat.succ ((Nat.succ n19) * n1))) + n26)))) ∧ (n21 = (((n23 * n24) * n25) * n26))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4))) → False) → (n21 = 0))) ∧ ((∃ n22 : Nat, (((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n10) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n10)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n8)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, (((∃ n19 : Nat, (((Nat.succ 0) + n19) = (Nat.succ ((Nat.succ 0) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ 0) * n18))) + 0)))) ∧ (((∃ n19 : Nat, (((Nat.succ n16) + n19) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n18)))) ∧ (∃ n19 : Nat, (n17 = ((n19 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n18))) + n16)))) ∧ (∀ n19 : Nat, ((∃ n20 : Nat, (((Nat.succ n19) + n20) = (Nat.succ n4))) → (∃ n20 : Nat, (∃ n21 : Nat, (((∃ n22 : Nat, (((Nat.succ n20) + n22) = (Nat.succ ((Nat.succ n19) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ n19) * n18))) + n20)))) ∧ ((((∃ n22 : Nat, (((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4))) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (∃ n26 : Nat, ((((∃ n27 : Nat, ((n19 + n27) = (Nat.succ n4))) → ((n19 + n22) = (Nat.succ n4))) ∧ ((∃ n27 : Nat, (((Nat.succ n4) + n27) = n19)) → (n22 = 0))) ∧ ((((∃ n27 : Nat, (((Nat.succ (Nat.succ n4)) + n27) = n19)) → (n23 = 0)) ∧ ((∃ n27 : Nat, ((n19 + n27) = (Nat.succ n4))) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((n19 + n27) = (Nat.succ n4)) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = (Nat.succ n4))) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ (Nat.succ n4)) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ (Nat.succ n4)) * n32))) + n28)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n19)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n19) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n19) * n32))) + n29)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n27)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)))))))) ∧ (((n29 * n30) * n23) = n28))))))))))) ∧ ((((∃ n27 : Nat, (((Nat.succ n22) + n27) = n14)) → (n24 = 0)) ∧ ((∃ n27 : Nat, ((n14 + n27) = n22)) → (∃ n27 : Nat, (∃ n28 : Nat, (∃ n29 : Nat, (∃ n30 : Nat, (((n14 + n27) = n22) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n22)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n28) + n33) = (Nat.succ ((Nat.succ n22) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n22) * n32))) + n28)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n14)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n29) + n33) = (Nat.succ ((Nat.succ n14) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n14) * n32))) + n29)))))))) ∧ ((∃ n31 : Nat, (∃ n32 : Nat, (((∃ n33 : Nat, (((Nat.succ (Nat.succ 0)) + n33) = (Nat.succ ((Nat.succ 0) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ 0) * n32))) + (Nat.succ 0))))) ∧ ((∀ n33 : Nat, (∀ n34 : Nat, ((∃ n35 : Nat, (((Nat.succ n33) + n35) = n27)) → (((∃ n35 : Nat, (((Nat.succ n34) + n35) = (Nat.succ ((Nat.succ n33) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ n33) * n32))) + n34)))) → ((∃ n35 : Nat, (((Nat.succ ((Nat.succ n33) * n34)) + n35) = (Nat.succ ((Nat.succ (Nat.succ n33)) * n32)))) ∧ (∃ n35 : Nat, (n31 = ((n35 * (Nat.succ ((Nat.succ (Nat.succ n33)) * n32))) + ((Nat.succ n33) * n34))))))))) ∧ ((∃ n33 : Nat, (((Nat.succ n30) + n33) = (Nat.succ ((Nat.succ n27) * n32)))) ∧ (∃ n33 : Nat, (n31 = ((n33 * (Nat.succ ((Nat.succ n27) * n32))) + n30)))))))) ∧ (((n29 * n30) * n24) = n28))))))))))) ∧ ((∃ n27 : Nat, (∃ n28 : Nat, (((∃ n29 : Nat, (((Nat.succ (Nat.succ 0)) + n29) = (Nat.succ ((Nat.succ 0) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ 0) * n28))) + (Nat.succ 0))))) ∧ ((∀ n29 : Nat, (∀ n30 : Nat, ((∃ n31 : Nat, (((Nat.succ n29) + n31) = n14)) → (((∃ n31 : Nat, (((Nat.succ n30) + n31) = (Nat.succ ((Nat.succ n29) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ n29) * n28))) + n30)))) → ((∃ n31 : Nat, (((Nat.succ (n30 * n5)) + n31) = (Nat.succ ((Nat.succ (Nat.succ n29)) * n28)))) ∧ (∃ n31 : Nat, (n27 = ((n31 * (Nat.succ ((Nat.succ (Nat.succ n29)) * n28))) + (n30 * n5))))))))) ∧ ((∃ n29 : Nat, (((Nat.succ n25) + n29) = (Nat.succ ((Nat.succ n14) * n28)))) ∧ (∃ n29 : Nat, (n27 = ((n29 * (Nat.succ ((Nat.succ n14) * n28))) + n25)))))))) ∧ (((∃ n27 : Nat, (((Nat.succ n26) + n27) = (Nat.succ ((Nat.succ n19) * n3)))) ∧ (∃ n27 : Nat, (n2 = ((n27 * (Nat.succ ((Nat.succ n19) * n3))) + n26)))) ∧ (n21 = (((n23 * n24) * n25) * n26))))))))))))) ∧ (((∃ n22 : Nat, (((Nat.succ (n19 + n14)) + n22) = (Nat.succ n4))) → False) → (n21 = 0))) ∧ ((∃ n22 : Nat, (((Nat.succ (n20 + n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n19)) * n18)))) ∧ (∃ n22 : Nat, (n17 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n19)) * n18))) + (n20 + n21))))))))))))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n8) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n8) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n8)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((((n14 = n4) → (n16 = (((Nat.succ n4) * n6) * n7))) ∧ (((n14 = n4) → False) → (n16 = 0))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) → (n9 = (n10 + n11)))))))))))))))))) :=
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
