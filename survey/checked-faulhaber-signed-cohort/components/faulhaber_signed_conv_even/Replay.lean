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
  peanis_table% "v n3
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
s 3
* 32 12
s 33
= 31 34
imp 35 5
all 36
imp 37 5
* 1 34
+ 39 29
= 19 40
imp 41 5
all 42
imp 43 5
imp 44 5
imp 38 45
imp 46 5
s 12
+ 48 1
v n6
= 49 50
imp 51 5
all 52
imp 53 5
s 19
+ 55 1
s 0
* 57 29
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 19
= 3 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n15
* 32 73
s 74
= 56 75
imp 76 5
all 77
imp 78 5
v n16
* 1 75
+ 81 19
= 80 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 79 87
imp 88 5
v n10
s 90
+ 91 1
= 92 3
imp 93 5
all 94
imp 95 5
= 1 9
imp 96 97
+ 3 1
= 99 90
imp 100 5
all 101
imp 102 5
v n8
+ 104 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 56 122
imp 123 5
all 124
imp 125 5
* 55 0
s 127
= 49 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 55 12
s 142
+ 143 1
s 55
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 32 1
s 80
* 166 12
s 167
= 165 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 3
= 19 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 164 182
imp 183 5
imp 184 5
imp 121 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 56 106
imp 194 5
all 195
imp 196 5
imp 197 161
all 198
all 199
v n11
s 201
* 202 12
s 203
= 31 204
imp 205 5
all 206
imp 207 5
* 1 204
+ 209 29
= 19 210
imp 211 5
all 212
imp 213 5
imp 214 5
imp 208 215
imp 216 5
imp 217 5
imp 200 218
imp 219 5
imp 220 5
imp 121 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 226 5
all 227
imp 228 5
= 56 104
imp 230 5
all 231
imp 232 5
imp 233 161
all 234
all 235
+ 57 1
s 50
* 238 12
s 239
= 237 240
imp 241 5
all 242
imp 243 5
* 1 240
+ 245 0
= 19 246
imp 247 5
all 248
imp 249 5
imp 250 5
imp 244 251
imp 252 5
imp 253 5
imp 236 254
imp 255 5
imp 256 5
imp 121 257
imp 258 5
imp 259 5
all 260
imp 261 5
imp 262 5
all 263
imp 264 5
* 12 1
* 266 29
= 267 19
imp 268 5
imp 265 269
imp 270 5
imp 271 5
imp 229 272
imp 273 5
imp 274 5
imp 193 275
imp 276 5
imp 277 5
imp 107 278
imp 279 5
imp 280 5
all 281
imp 282 5
imp 283 5
all 284
imp 285 5
imp 286 5
all 287
imp 288 5
imp 289 5
all 290
imp 291 5
imp 103 292
imp 293 5
imp 98 294
imp 295 5
= 19 266
imp 297 5
imp 296 298
imp 299 5
imp 300 5
imp 89 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
+ 19 12
s 310
+ 311 1
s 57
* 313 29
s 314
= 312 315
imp 316 5
all 317
imp 318 5
* 1 315
+ 320 310
= 3 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 319 326
imp 327 5
imp 328 5
imp 309 329
imp 330 5
imp 331 5
imp 72 332
imp 333 5
imp 334 5
all 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 54 340
all 341
imp 342 5
imp 47 343
imp 344 5
imp 345 5
imp 28 346
imp 347 5
imp 348 5
all 349
imp 350 5
imp 351 5
all 352
imp 353 5
= 237 34
imp 355 5
all 356
imp 357 5
+ 39 0
= 19 359
imp 360 5
all 361
imp 362 5
imp 363 5
imp 358 364
imp 365 5
* 32 106
s 367
= 56 368
imp 369 5
all 370
imp 371 5
v n14
* 1 368
+ 374 19
= 373 375
imp 376 5
all 377
imp 378 5
imp 379 5
imp 372 380
imp 381 5
imp 382 301
imp 383 5
imp 384 5
all 385
imp 386 5
imp 387 5
all 388
imp 389 5
imp 390 329
imp 391 5
imp 392 5
imp 72 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 54 401
all 402
imp 403 5
imp 366 404
imp 405 5
imp 406 5
imp 28 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
* 19 0
+ 1 416
= 12 417
imp 415 418
imp 354 419
imp 8 420
all 421
all 422
all 423
= 31 240
imp 425 5
all 426
imp 427 5
+ 245 29
= 19 429
imp 430 5
all 431
imp 432 5
imp 433 5
imp 428 434
imp 435 5
v n7
= 49 437
imp 438 5
all 439
imp 440 5
* 32 373
s 442
= 56 443
imp 444 5
all 445
imp 446 5
* 1 443
+ 448 19
= 73 449
imp 450 5
all 451
imp 452 5
imp 453 5
imp 447 454
imp 455 5
+ 202 1
= 457 3
imp 458 5
all 459
imp 460 5
imp 461 97
= 99 201
imp 463 5
all 464
imp 465 5
= 105 373
v n19
= 56 468
imp 469 5
all 470
imp 471 5
imp 472 161
all 473
all 474
v n17
s 476
* 477 12
s 478
= 165 479
imp 480 5
all 481
imp 482 5
* 1 479
+ 484 3
= 19 485
imp 486 5
all 487
imp 488 5
imp 489 5
imp 483 490
imp 491 5
imp 492 5
imp 475 493
imp 494 5
imp 495 5
imp 121 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 501 5
all 502
imp 503 5
imp 504 275
imp 505 5
imp 506 5
imp 467 507
imp 508 5
imp 509 5
all 510
imp 511 5
imp 512 5
all 513
imp 514 5
imp 515 5
all 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 466 521
imp 522 5
imp 462 523
imp 524 5
imp 525 298
imp 526 5
imp 527 5
imp 456 528
imp 529 5
imp 530 5
all 531
imp 532 5
imp 533 5
all 534
imp 535 5
imp 536 329
imp 537 5
imp 538 5
imp 72 539
imp 540 5
imp 541 5
all 542
imp 543 5
imp 544 5
all 545
imp 546 5
imp 441 547
all 548
imp 549 5
imp 436 550
imp 551 5
imp 552 5
imp 28 553
imp 554 5
imp 555 5
all 556
imp 557 5
imp 558 5
all 559
imp 560 5
v n12
* 32 562
s 563
= 56 564
imp 565 5
all 566
imp 567 5
* 1 564
+ 569 19
= 106 570
imp 571 5
all 572
imp 573 5
imp 574 5
imp 568 575
imp 576 5
imp 577 528
imp 578 5
imp 579 5
all 580
imp 581 5
imp 582 5
all 583
imp 584 5
imp 585 329
imp 586 5
imp 587 5
imp 72 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 441 596
all 597
imp 598 5
imp 253 599
imp 600 5
imp 601 5
imp 28 602
imp 603 5
imp 604 5
all 605
imp 606 5
imp 607 5
all 608
imp 609 5
* 0 19
+ 1 611
= 12 612
imp 613 5
imp 610 614
imp 615 5
imp 616 5
imp 561 617
imp 618 5
imp 619 5
all 620
imp 621 5
imp 622 5
all 623
imp 624 5
imp 424 625
all 626
all 627
all 628
all 629
all 630
all 631
= 109 12
imp 633 5
all 634
imp 635 5
+ 1 1
= 12 637
imp 638 5
all 639
imp 640 5
= 457 50
imp 642 5
all 643
imp 644 5
imp 645 97
+ 50 1
= 647 201
imp 648 5
all 649
imp 650 5
v n9
+ 652 0
= 653 373
= 56 373
imp 655 5
all 656
imp 657 5
imp 658 161
all 659
all 660
s 562
* 662 12
s 663
= 31 664
imp 665 5
all 666
imp 667 5
* 1 664
+ 669 29
= 19 670
imp 671 5
all 672
imp 673 5
imp 674 5
imp 668 675
imp 676 5
imp 677 5
imp 661 678
imp 679 5
imp 680 5
imp 121 681
imp 682 5
imp 683 5
all 684
imp 685 5
imp 686 5
all 687
imp 688 5
imp 689 272
imp 690 5
imp 691 5
imp 504 692
imp 693 5
imp 694 5
imp 654 695
imp 696 5
imp 697 5
all 698
imp 699 5
imp 700 5
all 701
imp 702 5
imp 703 5
all 704
imp 705 5
imp 706 5
all 707
imp 708 5
imp 651 709
imp 710 5
imp 646 711
imp 712 5
= 50 637
imp 714 5
all 715
imp 716 5
= 19 1
imp 717 718
imp 717 5
= 19 9
imp 720 721
imp 722 5
imp 719 723
imp 724 5
imp 725 5
imp 713 726
imp 727 5
imp 728 5
all 729
imp 730 5
= 165 10
imp 732 5
all 733
imp 734 5
imp 735 97
= 11 3
imp 737 5
all 738
imp 739 5
+ 10 0
= 741 104
= 165 204
imp 743 5
all 744
imp 745 5
+ 209 3
= 19 747
imp 748 5
all 749
imp 750 5
imp 751 5
imp 746 752
imp 753 5
imp 754 5
imp 200 755
imp 756 5
imp 757 5
imp 121 758
imp 759 5
imp 760 5
all 761
imp 762 5
imp 763 5
all 764
imp 765 5
= 56 10
imp 767 5
all 768
imp 769 5
imp 770 161
all 771
all 772
* 108 12
s 774
= 31 775
imp 776 5
all 777
imp 778 5
* 1 775
+ 780 29
= 19 781
imp 782 5
all 783
imp 784 5
imp 785 5
imp 779 786
imp 787 5
imp 788 5
imp 773 789
imp 790 5
imp 791 5
imp 121 792
imp 793 5
imp 794 5
all 795
imp 796 5
imp 797 5
all 798
imp 799 5
imp 800 272
imp 801 5
imp 802 5
imp 766 803
imp 804 5
imp 805 5
imp 742 806
imp 807 5
imp 808 5
all 809
imp 810 5
imp 811 5
all 812
imp 813 5
imp 814 5
all 815
imp 816 5
imp 817 5
all 818
imp 819 5
imp 740 820
imp 821 5
imp 736 822
imp 823 5
imp 824 298
imp 825 5
imp 826 5
imp 731 827
imp 828 5
imp 829 5
all 830
imp 831 5
imp 832 5
all 833
imp 834 5
imp 835 329
imp 836 5
imp 837 5
imp 72 838
imp 839 5
imp 840 5
all 841
imp 842 5
imp 843 5
all 844
imp 845 5
imp 54 846
all 847
imp 848 5
imp 47 849
imp 850 5
imp 851 5
imp 28 852
imp 853 5
imp 854 5
all 855
imp 856 5
imp 857 5
all 858
imp 859 5
imp 720 718
imp 717 721
imp 862 5
imp 861 863
imp 864 5
imp 865 5
imp 713 866
imp 867 5
imp 868 5
all 869
imp 870 5
imp 871 827
imp 872 5
imp 873 5
all 874
imp 875 5
imp 876 5
all 877
imp 878 5
imp 879 329
imp 880 5
imp 881 5
imp 72 882
imp 883 5
imp 884 5
all 885
imp 886 5
imp 887 5
all 888
imp 889 5
imp 54 890
all 891
imp 892 5
imp 366 893
imp 894 5
imp 895 5
imp 28 896
imp 897 5
imp 898 5
all 899
imp 900 5
imp 901 5
all 902
imp 903 5
+ 12 19
= 905 1
imp 906 5
imp 904 907
imp 908 5
imp 909 5
imp 860 910
imp 911 5
imp 912 5
all 913
imp 914 5
imp 915 5
all 916
imp 917 5
imp 641 918
imp 636 919
all 920
= 90 637
imp 922 5
all 923
imp 924 5
= 2 106
imp 926 5
all 927
imp 928 5
v n23
* 32 930
s 931
= 56 932
imp 933 5
all 934
imp 935 5
v n24
* 1 932
+ 938 19
= 937 939
imp 940 5
all 941
imp 942 5
imp 943 5
imp 936 944
imp 945 5
imp 946 301
imp 947 5
imp 948 5
all 949
imp 950 5
imp 951 5
all 952
imp 953 5
imp 954 329
imp 955 5
imp 956 5
imp 72 957
imp 958 5
imp 959 5
all 960
imp 961 5
imp 962 5
all 963
imp 964 5
imp 54 965
all 966
imp 967 5
imp 47 968
imp 969 5
imp 970 5
imp 28 971
imp 972 5
imp 973 5
all 974
imp 975 5
imp 976 5
all 977
imp 978 5
v n21
* 32 980
s 981
= 56 982
imp 983 5
all 984
imp 985 5
v n22
* 1 982
+ 988 19
= 987 989
imp 990 5
all 991
imp 992 5
imp 993 5
imp 986 994
imp 995 5
imp 996 301
imp 997 5
imp 998 5
all 999
imp 1000 5
imp 1001 5
all 1002
imp 1003 5
imp 1004 329
imp 1005 5
imp 1006 5
imp 72 1007
imp 1008 5
imp 1009 5
all 1010
imp 1011 5
imp 1012 5
all 1013
imp 1014 5
imp 54 1015
all 1016
imp 1017 5
imp 366 1018
imp 1019 5
imp 1020 5
imp 28 1021
imp 1022 5
imp 1023 5
all 1024
imp 1025 5
imp 1026 5
all 1027
imp 1028 5
* 19 201
+ 1 1030
= 12 1031
imp 1029 1032
imp 979 1033
imp 929 1034
all 1035
all 1036
all 1037
= 92 664
imp 1039 5
all 1040
imp 1041 5
+ 669 90
= 19 1043
imp 1044 5
all 1045
imp 1046 5
imp 1047 5
imp 1042 1048
imp 1049 5
= 49 106
imp 1051 5
all 1052
imp 1053 5
s 122
+ 1055 1
= 1056 50
imp 1057 5
all 1058
imp 1059 5
imp 1060 97
= 647 122
imp 1062 5
all 1063
imp 1064 5
= 653 980
v n26
= 56 1067
imp 1068 5
all 1069
imp 1070 5
imp 1071 161
all 1072
all 1073
s 937
* 1075 12
s 1076
= 165 1077
imp 1078 5
all 1079
imp 1080 5
* 1 1077
+ 1082 3
= 19 1083
imp 1084 5
all 1085
imp 1086 5
imp 1087 5
imp 1081 1088
imp 1089 5
imp 1090 5
imp 1074 1091
imp 1092 5
imp 1093 5
imp 121 1094
imp 1095 5
imp 1096 5
all 1097
imp 1098 5
imp 1099 5
all 1100
imp 1101 5
imp 1102 692
imp 1103 5
imp 1104 5
imp 1066 1105
imp 1106 5
imp 1107 5
all 1108
imp 1109 5
imp 1110 5
all 1111
imp 1112 5
imp 1113 5
all 1114
imp 1115 5
imp 1116 5
all 1117
imp 1118 5
imp 1065 1119
imp 1120 5
imp 1061 1121
imp 1122 5
imp 1123 726
imp 1124 5
imp 1125 5
all 1126
imp 1127 5
v n20
* 32 1129
s 1130
= 49 1131
imp 1132 5
all 1133
imp 1134 5
* 1 1131
+ 1136 12
= 980 1137
imp 1138 5
all 1139
imp 1140 5
imp 1141 5
imp 1135 1142
imp 1143 5
imp 1144 298
imp 1145 5
imp 1146 5
imp 1128 1147
imp 1148 5
imp 1149 5
all 1150
imp 1151 5
imp 1152 5
all 1153
imp 1154 5
imp 1155 329
imp 1156 5
imp 1157 5
imp 72 1158
imp 1159 5
imp 1160 5
all 1161
imp 1162 5
imp 1163 5
all 1164
imp 1165 5
imp 1054 1166
all 1167
imp 1168 5
imp 1050 1169
imp 1170 5
imp 1171 5
imp 28 1172
imp 1173 5
imp 1174 5
all 1175
imp 1176 5
imp 1177 5
all 1178
imp 1179 5
s 652
+ 1181 1
= 1182 664
imp 1183 5
all 1184
imp 1185 5
+ 669 652
= 19 1187
imp 1188 5
all 1189
imp 1190 5
imp 1191 5
imp 1186 1192
imp 1193 5
imp 1123 866
imp 1195 5
imp 1196 5
all 1197
imp 1198 5
imp 1199 1147
imp 1200 5
imp 1201 5
all 1202
imp 1203 5
imp 1204 5
all 1205
imp 1206 5
imp 1207 329
imp 1208 5
imp 1209 5
imp 72 1210
imp 1211 5
imp 1212 5
all 1213
imp 1214 5
imp 1215 5
all 1216
imp 1217 5
imp 1054 1218
all 1219
imp 1220 5
imp 1194 1221
imp 1222 5
imp 1223 5
imp 28 1224
imp 1225 5
imp 1226 5
all 1227
imp 1228 5
imp 1229 5
all 1230
imp 1231 5
s 104
+ 1233 1
= 1234 664
imp 1235 5
all 1236
imp 1237 5
+ 669 104
= 19 1239
imp 1240 5
all 1241
imp 1242 5
imp 1243 5
imp 1238 1244
imp 1245 5
* 32 122
s 1247
= 49 1248
imp 1249 5
all 1250
imp 1251 5
* 1 1248
+ 1253 12
= 468 1254
imp 1255 5
all 1256
imp 1257 5
imp 1258 5
imp 1252 1259
imp 1260 5
imp 1261 298
imp 1262 5
imp 1263 5
imp 1128 1264
imp 1265 5
imp 1266 5
all 1267
imp 1268 5
imp 1269 5
all 1270
imp 1271 5
imp 1272 329
imp 1273 5
imp 1274 5
imp 72 1275
imp 1276 5
imp 1277 5
all 1278
imp 1279 5
imp 1280 5
all 1281
imp 1282 5
imp 1054 1283
all 1284
imp 1285 5
imp 1246 1286
imp 1287 5
imp 1288 5
imp 28 1289
imp 1290 5
imp 1291 5
all 1292
imp 1293 5
imp 1294 5
all 1295
imp 1296 5
s 437
+ 1298 1
= 1299 664
imp 1300 5
all 1301
imp 1302 5
+ 669 437
= 19 1304
imp 1305 5
all 1306
imp 1307 5
imp 1308 5
imp 1303 1309
imp 1310 5
imp 1199 1264
imp 1312 5
imp 1313 5
all 1314
imp 1315 5
imp 1316 5
all 1317
imp 1318 5
imp 1319 329
imp 1320 5
imp 1321 5
imp 72 1322
imp 1323 5
imp 1324 5
all 1325
imp 1326 5
imp 1327 5
all 1328
imp 1329 5
imp 1054 1330
all 1331
imp 1332 5
imp 1311 1333
imp 1334 5
imp 1335 5
imp 28 1336
imp 1337 5
imp 1338 5
all 1339
imp 1340 5
imp 1341 5
all 1342
imp 1343 5
+ 238 1
= 1345 664
imp 1346 5
all 1347
imp 1348 5
+ 669 50
= 19 1350
imp 1351 5
all 1352
imp 1353 5
imp 1354 5
imp 1349 1355
imp 1356 5
= 56 1131
imp 1358 5
all 1359
imp 1360 5
+ 1136 19
= 980 1362
imp 1363 5
all 1364
imp 1365 5
imp 1366 5
imp 1361 1367
imp 1368 5
+ 477 1
= 1370 3
imp 1371 5
all 1372
imp 1373 5
imp 1374 97
= 99 476
imp 1376 5
all 1377
imp 1378 5
= 105 1129
v n25
= 56 1381
imp 1382 5
all 1383
imp 1384 5
imp 1385 161
all 1386
all 1387
s 930
* 1389 12
s 1390
= 165 1391
imp 1392 5
all 1393
imp 1394 5
* 1 1391
+ 1396 3
= 19 1397
imp 1398 5
all 1399
imp 1400 5
imp 1401 5
imp 1395 1402
imp 1403 5
imp 1404 5
imp 1388 1405
imp 1406 5
imp 1407 5
imp 121 1408
imp 1409 5
imp 1410 5
all 1411
imp 1412 5
imp 1413 5
all 1414
imp 1415 5
imp 1416 275
imp 1417 5
imp 1418 5
imp 1380 1419
imp 1420 5
imp 1421 5
all 1422
imp 1423 5
imp 1424 5
all 1425
imp 1426 5
imp 1427 5
all 1428
imp 1429 5
imp 1430 5
all 1431
imp 1432 5
imp 1379 1433
imp 1434 5
imp 1375 1435
imp 1436 5
imp 1437 298
imp 1438 5
imp 1439 5
imp 1369 1440
imp 1441 5
imp 1442 5
all 1443
imp 1444 5
imp 1445 5
all 1446
imp 1447 5
imp 1448 329
imp 1449 5
imp 1450 5
imp 72 1451
imp 1452 5
imp 1453 5
all 1454
imp 1455 5
imp 1456 5
all 1457
imp 1458 5
imp 1054 1459
all 1460
imp 1461 5
imp 1357 1462
imp 1463 5
imp 1464 5
imp 28 1465
imp 1466 5
imp 1467 5
all 1468
imp 1469 5
imp 1470 5
all 1471
imp 1472 5
= 165 664
imp 1474 5
all 1475
imp 1476 5
+ 669 3
= 19 1478
imp 1479 5
all 1480
imp 1481 5
imp 1482 5
imp 1477 1483
imp 1484 5
= 56 1248
imp 1486 5
all 1487
imp 1488 5
+ 1253 19
= 468 1490
imp 1491 5
all 1492
imp 1493 5
imp 1494 5
imp 1489 1495
imp 1496 5
imp 1497 1440
imp 1498 5
imp 1499 5
all 1500
imp 1501 5
imp 1502 5
all 1503
imp 1504 5
imp 1505 329
imp 1506 5
imp 1507 5
imp 72 1508
imp 1509 5
imp 1510 5
all 1511
imp 1512 5
imp 1513 5
all 1514
imp 1515 5
imp 1054 1516
all 1517
imp 1518 5
imp 1485 1519
imp 1520 5
imp 1521 5
imp 28 1522
imp 1523 5
imp 1524 5
all 1525
imp 1526 5
imp 1527 5
all 1528
imp 1529 5
imp 1128 827
imp 1531 5
imp 1532 5
all 1533
imp 1534 5
imp 1535 5
all 1536
imp 1537 5
imp 1538 329
imp 1539 5
imp 1540 5
imp 72 1541
imp 1542 5
imp 1543 5
all 1544
imp 1545 5
imp 1546 5
all 1547
imp 1548 5
imp 1054 1549
all 1550
imp 1551 5
imp 677 1552
imp 1553 5
imp 1554 5
imp 28 1555
imp 1556 5
imp 1557 5
all 1558
imp 1559 5
imp 1560 5
all 1561
imp 1562 5
= 237 664
imp 1564 5
all 1565
imp 1566 5
+ 669 0
= 19 1568
imp 1569 5
all 1570
imp 1571 5
imp 1572 5
imp 1567 1573
imp 1574 5
imp 1199 827
imp 1576 5
imp 1577 5
all 1578
imp 1579 5
imp 1580 5
all 1581
imp 1582 5
imp 1583 329
imp 1584 5
imp 1585 5
imp 72 1586
imp 1587 5
imp 1588 5
all 1589
imp 1590 5
imp 1591 5
all 1592
imp 1593 5
imp 1054 1594
all 1595
imp 1596 5
imp 1575 1597
imp 1598 5
imp 1599 5
imp 28 1600
imp 1601 5
imp 1602 5
all 1603
imp 1604 5
imp 1605 5
all 1606
imp 1607 5
+ 0 652
+ 12 201
* 562 3
+ 1610 1611
= 1609 1612
+ 19 104
+ 1 90
* 562 29
+ 1615 1616
= 1614 1617
+ 0 437
= 1619 19
+ 12 50
= 1621 1
imp 1622 5
imp 1620 1623
imp 1624 5
imp 1625 5
imp 1618 1626
imp 1627 5
imp 1628 5
imp 1613 1629
imp 1630 5
imp 1631 5
all 1632
imp 1633 5
imp 1634 5
all 1635
imp 1636 5
imp 1637 5
all 1638
imp 1639 5
imp 1640 5
all 1641
imp 1642 5
imp 1608 1643
imp 1563 1644
imp 1530 1645
imp 1473 1646
imp 1344 1647
imp 1297 1648
imp 1232 1649
imp 1180 1650
imp 1038 1651
imp 925 1652
all 1653
all 1654
all 1655
all 1656
all 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
* 106 562
+ 90 1668
= 201 1669
+ 437 12
+ 3 0
* 562 652
+ 1672 1673
= 1671 1674
+ 29 19
* 562 104
+ 1676 1677
= 647 1678
+ 652 106
= 1680 104
+ 437 201
= 1682 50
+ 3 90
= 1684 29
= 2 905
imp 1685 1686
imp 1683 1687
imp 1681 1688
imp 1679 1689
imp 1675 1690
imp 1670 1691
all 1692
all 1693
all 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
= 109 50
imp 1707 5
all 1708
imp 1709 5
= 2 652
imp 1711 5
all 1712
imp 1713 5
* 32 468
s 1715
= 56 1716
imp 1717 5
all 1718
imp 1719 5
* 1 1716
+ 1721 19
= 1129 1722
imp 1723 5
all 1724
imp 1725 5
imp 1726 5
imp 1720 1727
imp 1728 5
imp 1729 301
imp 1730 5
imp 1731 5
all 1732
imp 1733 5
imp 1734 5
all 1735
imp 1736 5
imp 1737 329
imp 1738 5
imp 1739 5
imp 72 1740
imp 1741 5
imp 1742 5
all 1743
imp 1744 5
imp 1745 5
all 1746
imp 1747 5
imp 54 1748
all 1749
imp 1750 5
imp 47 1751
imp 1752 5
imp 1753 5
imp 28 1754
imp 1755 5
imp 1756 5
all 1757
imp 1758 5
imp 1759 5
all 1760
imp 1761 5
* 32 476
s 1763
= 56 1764
imp 1765 5
all 1766
imp 1767 5
* 1 1764
+ 1769 19
= 122 1770
imp 1771 5
all 1772
imp 1773 5
imp 1774 5
imp 1768 1775
imp 1776 5
imp 1777 301
imp 1778 5
imp 1779 5
all 1780
imp 1781 5
imp 1782 5
all 1783
imp 1784 5
imp 1785 329
imp 1786 5
imp 1787 5
imp 72 1788
imp 1789 5
imp 1790 5
all 1791
imp 1792 5
imp 1793 5
all 1794
imp 1795 5
imp 54 1796
all 1797
imp 1798 5
imp 366 1799
imp 1800 5
imp 1801 5
imp 28 1802
imp 1803 5
imp 1804 5
all 1805
imp 1806 5
imp 1807 5
all 1808
imp 1809 5
* 19 437
+ 1 1811
= 12 1812
imp 1810 1813
imp 1762 1814
imp 1714 1815
all 1816
all 1817
all 1818
* 1233 12
s 1820
= 1345 1821
imp 1822 5
all 1823
imp 1824 5
* 1 1821
+ 1826 50
= 19 1827
imp 1828 5
all 1829
imp 1830 5
imp 1831 5
imp 1825 1832
imp 1833 5
= 49 652
imp 1835 5
all 1836
imp 1837 5
s 373
+ 1839 1
= 1840 50
imp 1841 5
all 1842
imp 1843 5
imp 1844 97
= 647 373
imp 1846 5
all 1847
imp 1848 5
= 653 476
= 56 987
imp 1851 5
all 1852
imp 1853 5
imp 1854 161
all 1855
all 1856
s 1129
* 1858 12
s 1859
= 165 1860
imp 1861 5
all 1862
imp 1863 5
* 1 1860
+ 1865 3
= 19 1866
imp 1867 5
all 1868
imp 1869 5
imp 1870 5
imp 1864 1871
imp 1872 5
imp 1873 5
imp 1857 1874
imp 1875 5
imp 1876 5
imp 121 1877
imp 1878 5
imp 1879 5
all 1880
imp 1881 5
imp 1882 5
all 1883
imp 1884 5
imp 1885 692
imp 1886 5
imp 1887 5
imp 1850 1888
imp 1889 5
imp 1890 5
all 1891
imp 1892 5
imp 1893 5
all 1894
imp 1895 5
imp 1896 5
all 1897
imp 1898 5
imp 1899 5
all 1900
imp 1901 5
imp 1849 1902
imp 1903 5
imp 1845 1904
imp 1905 5
imp 1906 726
imp 1907 5
imp 1908 5
all 1909
imp 1910 5
* 32 80
s 1912
= 49 1913
imp 1914 5
all 1915
imp 1916 5
* 1 1913
+ 1918 12
= 476 1919
imp 1920 5
all 1921
imp 1922 5
imp 1923 5
imp 1917 1924
imp 1925 5
imp 1926 298
imp 1927 5
imp 1928 5
imp 1911 1929
imp 1930 5
imp 1931 5
all 1932
imp 1933 5
imp 1934 5
all 1935
imp 1936 5
imp 1937 329
imp 1938 5
imp 1939 5
imp 72 1940
imp 1941 5
imp 1942 5
all 1943
imp 1944 5
imp 1945 5
all 1946
imp 1947 5
imp 1838 1948
all 1949
imp 1950 5
imp 1834 1951
imp 1952 5
imp 1953 5
imp 28 1954
imp 1955 5
imp 1956 5
all 1957
imp 1958 5
imp 1959 5
all 1960
imp 1961 5
= 165 1821
imp 1963 5
all 1964
imp 1965 5
+ 1826 3
= 19 1967
imp 1968 5
all 1969
imp 1970 5
imp 1971 5
imp 1966 1972
imp 1973 5
imp 1906 866
imp 1975 5
imp 1976 5
all 1977
imp 1978 5
imp 1979 1929
imp 1980 5
imp 1981 5
all 1982
imp 1983 5
imp 1984 5
all 1985
imp 1986 5
imp 1987 329
imp 1988 5
imp 1989 5
imp 72 1990
imp 1991 5
imp 1992 5
all 1993
imp 1994 5
imp 1995 5
all 1996
imp 1997 5
imp 1838 1998
all 1999
imp 2000 5
imp 1974 2001
imp 2002 5
imp 2003 5
imp 28 2004
imp 2005 5
imp 2006 5
all 2007
imp 2008 5
imp 2009 5
all 2010
imp 2011 5
= 31 1821
imp 2013 5
all 2014
imp 2015 5
+ 1826 29
= 19 2017
imp 2018 5
all 2019
imp 2020 5
imp 2021 5
imp 2016 2022
imp 2023 5
= 49 443
imp 2025 5
all 2026
imp 2027 5
+ 448 12
= 73 2029
imp 2030 5
all 2031
imp 2032 5
imp 2033 5
imp 2028 2034
imp 2035 5
imp 2036 298
imp 2037 5
imp 2038 5
imp 1911 2039
imp 2040 5
imp 2041 5
all 2042
imp 2043 5
imp 2044 5
all 2045
imp 2046 5
imp 2047 329
imp 2048 5
imp 2049 5
imp 72 2050
imp 2051 5
imp 2052 5
all 2053
imp 2054 5
imp 2055 5
all 2056
imp 2057 5
imp 1838 2058
all 2059
imp 2060 5
imp 2024 2061
imp 2062 5
imp 2063 5
imp 28 2064
imp 2065 5
imp 2066 5
all 2067
imp 2068 5
imp 2069 5
all 2070
imp 2071 5
= 237 1821
imp 2073 5
all 2074
imp 2075 5
+ 1826 0
= 19 2077
imp 2078 5
all 2079
imp 2080 5
imp 2081 5
imp 2076 2082
imp 2083 5
imp 1979 2039
imp 2085 5
imp 2086 5
all 2087
imp 2088 5
imp 2089 5
all 2090
imp 2091 5
imp 2092 329
imp 2093 5
imp 2094 5
imp 72 2095
imp 2096 5
imp 2097 5
all 2098
imp 2099 5
imp 2100 5
all 2101
imp 2102 5
imp 1838 2103
all 2104
imp 2105 5
imp 2084 2106
imp 2107 5
imp 2108 5
imp 28 2109
imp 2110 5
imp 2111 5
all 2112
imp 2113 5
imp 2114 5
all 2115
imp 2116 5
imp 2117 1686
imp 2072 2118
imp 2012 2119
imp 1962 2120
imp 1819 2121
imp 717 2122
imp 1710 2123
all 2124
all 2125
all 2126
all 2127
all 2128
all 2129
all 2130
all 2131
all 2132
all 2133
imp 1706 2134
imp 1667 2135
imp 921 2136
imp 632 2137"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
v n0
+ 0 1
v n5
= 2 3
bot
imp 4 5
all 6
imp 7 5
z
s 9
+ 10 1
v n1
* 10 12
s 13
= 11 14
imp 15 5
all 16
imp 17 5
v n2
* 1 14
+ 20 9
= 19 21
imp 22 5
all 23
imp 24 5
imp 25 5
imp 18 26
imp 27 5
v n4
s 29
+ 30 1
s 3
* 32 12
s 33
= 31 34
imp 35 5
all 36
imp 37 5
* 1 34
+ 39 29
= 19 40
imp 41 5
all 42
imp 43 5
imp 44 5
imp 38 45
imp 46 5
s 12
+ 48 1
v n6
= 49 50
imp 51 5
all 52
imp 53 5
s 19
+ 55 1
s 0
* 57 29
s 58
= 56 59
imp 60 5
all 61
imp 62 5
* 1 59
+ 64 19
= 3 65
imp 66 5
all 67
imp 68 5
imp 69 5
imp 63 70
imp 71 5
v n15
* 32 73
s 74
= 56 75
imp 76 5
all 77
imp 78 5
v n16
* 1 75
+ 81 19
= 80 82
imp 83 5
all 84
imp 85 5
imp 86 5
imp 79 87
imp 88 5
v n10
s 90
+ 91 1
= 92 3
imp 93 5
all 94
imp 95 5
= 1 9
imp 96 97
+ 3 1
= 99 90
imp 100 5
all 101
imp 102 5
v n8
+ 104 0
v n13
= 105 106
s 10
+ 108 1
= 109 14
imp 110 5
all 111
imp 112 5
+ 20 10
= 19 114
imp 115 5
all 116
imp 117 5
imp 118 5
imp 113 119
imp 120 5
v n18
= 56 122
imp 123 5
all 124
imp 125 5
* 55 0
s 127
= 49 128
imp 129 5
all 130
imp 131 5
* 1 128
+ 133 12
= 29 134
imp 135 5
all 136
imp 137 5
imp 138 5
imp 132 139
imp 140 5
* 55 12
s 142
+ 143 1
s 55
* 145 0
s 146
= 144 147
imp 148 5
all 149
imp 150 5
* 1 147
+ 152 142
= 29 153
imp 154 5
all 155
imp 156 5
imp 157 5
imp 151 158
imp 159 5
imp 141 160
imp 126 161
all 162
all 163
+ 32 1
s 80
* 166 12
s 167
= 165 168
imp 169 5
all 170
imp 171 5
* 1 168
+ 173 3
= 19 174
imp 175 5
all 176
imp 177 5
imp 178 5
imp 172 179
imp 180 5
imp 181 5
imp 164 182
imp 183 5
imp 184 5
imp 121 185
imp 186 5
imp 187 5
all 188
imp 189 5
imp 190 5
all 191
imp 192 5
= 56 106
imp 194 5
all 195
imp 196 5
imp 197 161
all 198
all 199
v n11
s 201
* 202 12
s 203
= 31 204
imp 205 5
all 206
imp 207 5
* 1 204
+ 209 29
= 19 210
imp 211 5
all 212
imp 213 5
imp 214 5
imp 208 215
imp 216 5
imp 217 5
imp 200 218
imp 219 5
imp 220 5
imp 121 221
imp 222 5
imp 223 5
all 224
imp 225 5
imp 226 5
all 227
imp 228 5
= 56 104
imp 230 5
all 231
imp 232 5
imp 233 161
all 234
all 235
+ 57 1
s 50
* 238 12
s 239
= 237 240
imp 241 5
all 242
imp 243 5
* 1 240
+ 245 0
= 19 246
imp 247 5
all 248
imp 249 5
imp 250 5
imp 244 251
imp 252 5
imp 253 5
imp 236 254
imp 255 5
imp 256 5
imp 121 257
imp 258 5
imp 259 5
all 260
imp 261 5
imp 262 5
all 263
imp 264 5
* 12 1
* 266 29
= 267 19
imp 268 5
imp 265 269
imp 270 5
imp 271 5
imp 229 272
imp 273 5
imp 274 5
imp 193 275
imp 276 5
imp 277 5
imp 107 278
imp 279 5
imp 280 5
all 281
imp 282 5
imp 283 5
all 284
imp 285 5
imp 286 5
all 287
imp 288 5
imp 289 5
all 290
imp 291 5
imp 103 292
imp 293 5
imp 98 294
imp 295 5
= 19 266
imp 297 5
imp 296 298
imp 299 5
imp 300 5
imp 89 301
imp 302 5
imp 303 5
all 304
imp 305 5
imp 306 5
all 307
imp 308 5
+ 19 12
s 310
+ 311 1
s 57
* 313 29
s 314
= 312 315
imp 316 5
all 317
imp 318 5
* 1 315
+ 320 310
= 3 321
imp 322 5
all 323
imp 324 5
imp 325 5
imp 319 326
imp 327 5
imp 328 5
imp 309 329
imp 330 5
imp 331 5
imp 72 332
imp 333 5
imp 334 5
all 335
imp 336 5
imp 337 5
all 338
imp 339 5
imp 54 340
all 341
imp 342 5
imp 47 343
imp 344 5
imp 345 5
imp 28 346
imp 347 5
imp 348 5
all 349
imp 350 5
imp 351 5
all 352
imp 353 5
= 237 34
imp 355 5
all 356
imp 357 5
+ 39 0
= 19 359
imp 360 5
all 361
imp 362 5
imp 363 5
imp 358 364
imp 365 5
* 32 106
s 367
= 56 368
imp 369 5
all 370
imp 371 5
v n14
* 1 368
+ 374 19
= 373 375
imp 376 5
all 377
imp 378 5
imp 379 5
imp 372 380
imp 381 5
imp 382 301
imp 383 5
imp 384 5
all 385
imp 386 5
imp 387 5
all 388
imp 389 5
imp 390 329
imp 391 5
imp 392 5
imp 72 393
imp 394 5
imp 395 5
all 396
imp 397 5
imp 398 5
all 399
imp 400 5
imp 54 401
all 402
imp 403 5
imp 366 404
imp 405 5
imp 406 5
imp 28 407
imp 408 5
imp 409 5
all 410
imp 411 5
imp 412 5
all 413
imp 414 5
* 19 0
+ 1 416
= 12 417
imp 415 418
imp 354 419
imp 8 420
all 421
all 422
all 423
= 31 240
imp 425 5
all 426
imp 427 5
+ 245 29
= 19 429
imp 430 5
all 431
imp 432 5
imp 433 5
imp 428 434
imp 435 5
v n7
= 49 437
imp 438 5
all 439
imp 440 5
* 32 373
s 442
= 56 443
imp 444 5
all 445
imp 446 5
* 1 443
+ 448 19
= 73 449
imp 450 5
all 451
imp 452 5
imp 453 5
imp 447 454
imp 455 5
+ 202 1
= 457 3
imp 458 5
all 459
imp 460 5
imp 461 97
= 99 201
imp 463 5
all 464
imp 465 5
= 105 373
v n19
= 56 468
imp 469 5
all 470
imp 471 5
imp 472 161
all 473
all 474
v n17
s 476
* 477 12
s 478
= 165 479
imp 480 5
all 481
imp 482 5
* 1 479
+ 484 3
= 19 485
imp 486 5
all 487
imp 488 5
imp 489 5
imp 483 490
imp 491 5
imp 492 5
imp 475 493
imp 494 5
imp 495 5
imp 121 496
imp 497 5
imp 498 5
all 499
imp 500 5
imp 501 5
all 502
imp 503 5
imp 504 275
imp 505 5
imp 506 5
imp 467 507
imp 508 5
imp 509 5
all 510
imp 511 5
imp 512 5
all 513
imp 514 5
imp 515 5
all 516
imp 517 5
imp 518 5
all 519
imp 520 5
imp 466 521
imp 522 5
imp 462 523
imp 524 5
imp 525 298
imp 526 5
imp 527 5
imp 456 528
imp 529 5
imp 530 5
all 531
imp 532 5
imp 533 5
all 534
imp 535 5
imp 536 329
imp 537 5
imp 538 5
imp 72 539
imp 540 5
imp 541 5
all 542
imp 543 5
imp 544 5
all 545
imp 546 5
imp 441 547
all 548
imp 549 5
imp 436 550
imp 551 5
imp 552 5
imp 28 553
imp 554 5
imp 555 5
all 556
imp 557 5
imp 558 5
all 559
imp 560 5
v n12
* 32 562
s 563
= 56 564
imp 565 5
all 566
imp 567 5
* 1 564
+ 569 19
= 106 570
imp 571 5
all 572
imp 573 5
imp 574 5
imp 568 575
imp 576 5
imp 577 528
imp 578 5
imp 579 5
all 580
imp 581 5
imp 582 5
all 583
imp 584 5
imp 585 329
imp 586 5
imp 587 5
imp 72 588
imp 589 5
imp 590 5
all 591
imp 592 5
imp 593 5
all 594
imp 595 5
imp 441 596
all 597
imp 598 5
imp 253 599
imp 600 5
imp 601 5
imp 28 602
imp 603 5
imp 604 5
all 605
imp 606 5
imp 607 5
all 608
imp 609 5
* 0 19
+ 1 611
= 12 612
imp 613 5
imp 610 614
imp 615 5
imp 616 5
imp 561 617
imp 618 5
imp 619 5
all 620
imp 621 5
imp 622 5
all 623
imp 624 5
imp 424 625
all 626
all 627
all 628
all 629
all 630
all 631
imp 632 632
= 109 12
imp 634 5
all 635
imp 636 5
+ 1 1
= 12 638
imp 639 5
all 640
imp 641 5
= 457 50
imp 643 5
all 644
imp 645 5
imp 646 97
+ 50 1
= 648 201
imp 649 5
all 650
imp 651 5
v n9
+ 653 0
= 654 373
= 56 373
imp 656 5
all 657
imp 658 5
imp 659 161
all 660
all 661
s 562
* 663 12
s 664
= 31 665
imp 666 5
all 667
imp 668 5
* 1 665
+ 670 29
= 19 671
imp 672 5
all 673
imp 674 5
imp 675 5
imp 669 676
imp 677 5
imp 678 5
imp 662 679
imp 680 5
imp 681 5
imp 121 682
imp 683 5
imp 684 5
all 685
imp 686 5
imp 687 5
all 688
imp 689 5
imp 690 272
imp 691 5
imp 692 5
imp 504 693
imp 694 5
imp 695 5
imp 655 696
imp 697 5
imp 698 5
all 699
imp 700 5
imp 701 5
all 702
imp 703 5
imp 704 5
all 705
imp 706 5
imp 707 5
all 708
imp 709 5
imp 652 710
imp 711 5
imp 647 712
imp 713 5
= 50 638
imp 715 5
all 716
imp 717 5
= 19 1
imp 718 719
imp 718 5
= 19 9
imp 721 722
imp 723 5
imp 720 724
imp 725 5
imp 726 5
imp 714 727
imp 728 5
imp 729 5
all 730
imp 731 5
= 165 10
imp 733 5
all 734
imp 735 5
imp 736 97
= 11 3
imp 738 5
all 739
imp 740 5
+ 10 0
= 742 104
= 165 204
imp 744 5
all 745
imp 746 5
+ 209 3
= 19 748
imp 749 5
all 750
imp 751 5
imp 752 5
imp 747 753
imp 754 5
imp 755 5
imp 200 756
imp 757 5
imp 758 5
imp 121 759
imp 760 5
imp 761 5
all 762
imp 763 5
imp 764 5
all 765
imp 766 5
= 56 10
imp 768 5
all 769
imp 770 5
imp 771 161
all 772
all 773
* 108 12
s 775
= 31 776
imp 777 5
all 778
imp 779 5
* 1 776
+ 781 29
= 19 782
imp 783 5
all 784
imp 785 5
imp 786 5
imp 780 787
imp 788 5
imp 789 5
imp 774 790
imp 791 5
imp 792 5
imp 121 793
imp 794 5
imp 795 5
all 796
imp 797 5
imp 798 5
all 799
imp 800 5
imp 801 272
imp 802 5
imp 803 5
imp 767 804
imp 805 5
imp 806 5
imp 743 807
imp 808 5
imp 809 5
all 810
imp 811 5
imp 812 5
all 813
imp 814 5
imp 815 5
all 816
imp 817 5
imp 818 5
all 819
imp 820 5
imp 741 821
imp 822 5
imp 737 823
imp 824 5
imp 825 298
imp 826 5
imp 827 5
imp 732 828
imp 829 5
imp 830 5
all 831
imp 832 5
imp 833 5
all 834
imp 835 5
imp 836 329
imp 837 5
imp 838 5
imp 72 839
imp 840 5
imp 841 5
all 842
imp 843 5
imp 844 5
all 845
imp 846 5
imp 54 847
all 848
imp 849 5
imp 47 850
imp 851 5
imp 852 5
imp 28 853
imp 854 5
imp 855 5
all 856
imp 857 5
imp 858 5
all 859
imp 860 5
imp 721 719
imp 718 722
imp 863 5
imp 862 864
imp 865 5
imp 866 5
imp 714 867
imp 868 5
imp 869 5
all 870
imp 871 5
imp 872 828
imp 873 5
imp 874 5
all 875
imp 876 5
imp 877 5
all 878
imp 879 5
imp 880 329
imp 881 5
imp 882 5
imp 72 883
imp 884 5
imp 885 5
all 886
imp 887 5
imp 888 5
all 889
imp 890 5
imp 54 891
all 892
imp 893 5
imp 366 894
imp 895 5
imp 896 5
imp 28 897
imp 898 5
imp 899 5
all 900
imp 901 5
imp 902 5
all 903
imp 904 5
+ 12 19
= 906 1
imp 907 5
imp 905 908
imp 909 5
imp 910 5
imp 861 911
imp 912 5
imp 913 5
all 914
imp 915 5
imp 916 5
all 917
imp 918 5
imp 642 919
imp 637 920
all 921
imp 922 922
= 90 638
imp 924 5
all 925
imp 926 5
= 2 106
imp 928 5
all 929
imp 930 5
v n23
* 32 932
s 933
= 56 934
imp 935 5
all 936
imp 937 5
v n24
* 1 934
+ 940 19
= 939 941
imp 942 5
all 943
imp 944 5
imp 945 5
imp 938 946
imp 947 5
imp 948 301
imp 949 5
imp 950 5
all 951
imp 952 5
imp 953 5
all 954
imp 955 5
imp 956 329
imp 957 5
imp 958 5
imp 72 959
imp 960 5
imp 961 5
all 962
imp 963 5
imp 964 5
all 965
imp 966 5
imp 54 967
all 968
imp 969 5
imp 47 970
imp 971 5
imp 972 5
imp 28 973
imp 974 5
imp 975 5
all 976
imp 977 5
imp 978 5
all 979
imp 980 5
v n21
* 32 982
s 983
= 56 984
imp 985 5
all 986
imp 987 5
v n22
* 1 984
+ 990 19
= 989 991
imp 992 5
all 993
imp 994 5
imp 995 5
imp 988 996
imp 997 5
imp 998 301
imp 999 5
imp 1000 5
all 1001
imp 1002 5
imp 1003 5
all 1004
imp 1005 5
imp 1006 329
imp 1007 5
imp 1008 5
imp 72 1009
imp 1010 5
imp 1011 5
all 1012
imp 1013 5
imp 1014 5
all 1015
imp 1016 5
imp 54 1017
all 1018
imp 1019 5
imp 366 1020
imp 1021 5
imp 1022 5
imp 28 1023
imp 1024 5
imp 1025 5
all 1026
imp 1027 5
imp 1028 5
all 1029
imp 1030 5
* 19 201
+ 1 1032
= 12 1033
imp 1031 1034
imp 981 1035
imp 931 1036
all 1037
all 1038
all 1039
= 92 665
imp 1041 5
all 1042
imp 1043 5
+ 670 90
= 19 1045
imp 1046 5
all 1047
imp 1048 5
imp 1049 5
imp 1044 1050
imp 1051 5
= 49 106
imp 1053 5
all 1054
imp 1055 5
s 122
+ 1057 1
= 1058 50
imp 1059 5
all 1060
imp 1061 5
imp 1062 97
= 648 122
imp 1064 5
all 1065
imp 1066 5
= 654 982
v n26
= 56 1069
imp 1070 5
all 1071
imp 1072 5
imp 1073 161
all 1074
all 1075
s 939
* 1077 12
s 1078
= 165 1079
imp 1080 5
all 1081
imp 1082 5
* 1 1079
+ 1084 3
= 19 1085
imp 1086 5
all 1087
imp 1088 5
imp 1089 5
imp 1083 1090
imp 1091 5
imp 1092 5
imp 1076 1093
imp 1094 5
imp 1095 5
imp 121 1096
imp 1097 5
imp 1098 5
all 1099
imp 1100 5
imp 1101 5
all 1102
imp 1103 5
imp 1104 693
imp 1105 5
imp 1106 5
imp 1068 1107
imp 1108 5
imp 1109 5
all 1110
imp 1111 5
imp 1112 5
all 1113
imp 1114 5
imp 1115 5
all 1116
imp 1117 5
imp 1118 5
all 1119
imp 1120 5
imp 1067 1121
imp 1122 5
imp 1063 1123
imp 1124 5
imp 1125 727
imp 1126 5
imp 1127 5
all 1128
imp 1129 5
v n20
* 32 1131
s 1132
= 49 1133
imp 1134 5
all 1135
imp 1136 5
* 1 1133
+ 1138 12
= 982 1139
imp 1140 5
all 1141
imp 1142 5
imp 1143 5
imp 1137 1144
imp 1145 5
imp 1146 298
imp 1147 5
imp 1148 5
imp 1130 1149
imp 1150 5
imp 1151 5
all 1152
imp 1153 5
imp 1154 5
all 1155
imp 1156 5
imp 1157 329
imp 1158 5
imp 1159 5
imp 72 1160
imp 1161 5
imp 1162 5
all 1163
imp 1164 5
imp 1165 5
all 1166
imp 1167 5
imp 1056 1168
all 1169
imp 1170 5
imp 1052 1171
imp 1172 5
imp 1173 5
imp 28 1174
imp 1175 5
imp 1176 5
all 1177
imp 1178 5
imp 1179 5
all 1180
imp 1181 5
s 653
+ 1183 1
= 1184 665
imp 1185 5
all 1186
imp 1187 5
+ 670 653
= 19 1189
imp 1190 5
all 1191
imp 1192 5
imp 1193 5
imp 1188 1194
imp 1195 5
imp 1125 867
imp 1197 5
imp 1198 5
all 1199
imp 1200 5
imp 1201 1149
imp 1202 5
imp 1203 5
all 1204
imp 1205 5
imp 1206 5
all 1207
imp 1208 5
imp 1209 329
imp 1210 5
imp 1211 5
imp 72 1212
imp 1213 5
imp 1214 5
all 1215
imp 1216 5
imp 1217 5
all 1218
imp 1219 5
imp 1056 1220
all 1221
imp 1222 5
imp 1196 1223
imp 1224 5
imp 1225 5
imp 28 1226
imp 1227 5
imp 1228 5
all 1229
imp 1230 5
imp 1231 5
all 1232
imp 1233 5
s 104
+ 1235 1
= 1236 665
imp 1237 5
all 1238
imp 1239 5
+ 670 104
= 19 1241
imp 1242 5
all 1243
imp 1244 5
imp 1245 5
imp 1240 1246
imp 1247 5
* 32 122
s 1249
= 49 1250
imp 1251 5
all 1252
imp 1253 5
* 1 1250
+ 1255 12
= 468 1256
imp 1257 5
all 1258
imp 1259 5
imp 1260 5
imp 1254 1261
imp 1262 5
imp 1263 298
imp 1264 5
imp 1265 5
imp 1130 1266
imp 1267 5
imp 1268 5
all 1269
imp 1270 5
imp 1271 5
all 1272
imp 1273 5
imp 1274 329
imp 1275 5
imp 1276 5
imp 72 1277
imp 1278 5
imp 1279 5
all 1280
imp 1281 5
imp 1282 5
all 1283
imp 1284 5
imp 1056 1285
all 1286
imp 1287 5
imp 1248 1288
imp 1289 5
imp 1290 5
imp 28 1291
imp 1292 5
imp 1293 5
all 1294
imp 1295 5
imp 1296 5
all 1297
imp 1298 5
s 437
+ 1300 1
= 1301 665
imp 1302 5
all 1303
imp 1304 5
+ 670 437
= 19 1306
imp 1307 5
all 1308
imp 1309 5
imp 1310 5
imp 1305 1311
imp 1312 5
imp 1201 1266
imp 1314 5
imp 1315 5
all 1316
imp 1317 5
imp 1318 5
all 1319
imp 1320 5
imp 1321 329
imp 1322 5
imp 1323 5
imp 72 1324
imp 1325 5
imp 1326 5
all 1327
imp 1328 5
imp 1329 5
all 1330
imp 1331 5
imp 1056 1332
all 1333
imp 1334 5
imp 1313 1335
imp 1336 5
imp 1337 5
imp 28 1338
imp 1339 5
imp 1340 5
all 1341
imp 1342 5
imp 1343 5
all 1344
imp 1345 5
+ 238 1
= 1347 665
imp 1348 5
all 1349
imp 1350 5
+ 670 50
= 19 1352
imp 1353 5
all 1354
imp 1355 5
imp 1356 5
imp 1351 1357
imp 1358 5
= 56 1133
imp 1360 5
all 1361
imp 1362 5
+ 1138 19
= 982 1364
imp 1365 5
all 1366
imp 1367 5
imp 1368 5
imp 1363 1369
imp 1370 5
+ 477 1
= 1372 3
imp 1373 5
all 1374
imp 1375 5
imp 1376 97
= 99 476
imp 1378 5
all 1379
imp 1380 5
= 105 1131
v n25
= 56 1383
imp 1384 5
all 1385
imp 1386 5
imp 1387 161
all 1388
all 1389
s 932
* 1391 12
s 1392
= 165 1393
imp 1394 5
all 1395
imp 1396 5
* 1 1393
+ 1398 3
= 19 1399
imp 1400 5
all 1401
imp 1402 5
imp 1403 5
imp 1397 1404
imp 1405 5
imp 1406 5
imp 1390 1407
imp 1408 5
imp 1409 5
imp 121 1410
imp 1411 5
imp 1412 5
all 1413
imp 1414 5
imp 1415 5
all 1416
imp 1417 5
imp 1418 275
imp 1419 5
imp 1420 5
imp 1382 1421
imp 1422 5
imp 1423 5
all 1424
imp 1425 5
imp 1426 5
all 1427
imp 1428 5
imp 1429 5
all 1430
imp 1431 5
imp 1432 5
all 1433
imp 1434 5
imp 1381 1435
imp 1436 5
imp 1377 1437
imp 1438 5
imp 1439 298
imp 1440 5
imp 1441 5
imp 1371 1442
imp 1443 5
imp 1444 5
all 1445
imp 1446 5
imp 1447 5
all 1448
imp 1449 5
imp 1450 329
imp 1451 5
imp 1452 5
imp 72 1453
imp 1454 5
imp 1455 5
all 1456
imp 1457 5
imp 1458 5
all 1459
imp 1460 5
imp 1056 1461
all 1462
imp 1463 5
imp 1359 1464
imp 1465 5
imp 1466 5
imp 28 1467
imp 1468 5
imp 1469 5
all 1470
imp 1471 5
imp 1472 5
all 1473
imp 1474 5
= 165 665
imp 1476 5
all 1477
imp 1478 5
+ 670 3
= 19 1480
imp 1481 5
all 1482
imp 1483 5
imp 1484 5
imp 1479 1485
imp 1486 5
= 56 1250
imp 1488 5
all 1489
imp 1490 5
+ 1255 19
= 468 1492
imp 1493 5
all 1494
imp 1495 5
imp 1496 5
imp 1491 1497
imp 1498 5
imp 1499 1442
imp 1500 5
imp 1501 5
all 1502
imp 1503 5
imp 1504 5
all 1505
imp 1506 5
imp 1507 329
imp 1508 5
imp 1509 5
imp 72 1510
imp 1511 5
imp 1512 5
all 1513
imp 1514 5
imp 1515 5
all 1516
imp 1517 5
imp 1056 1518
all 1519
imp 1520 5
imp 1487 1521
imp 1522 5
imp 1523 5
imp 28 1524
imp 1525 5
imp 1526 5
all 1527
imp 1528 5
imp 1529 5
all 1530
imp 1531 5
imp 1130 828
imp 1533 5
imp 1534 5
all 1535
imp 1536 5
imp 1537 5
all 1538
imp 1539 5
imp 1540 329
imp 1541 5
imp 1542 5
imp 72 1543
imp 1544 5
imp 1545 5
all 1546
imp 1547 5
imp 1548 5
all 1549
imp 1550 5
imp 1056 1551
all 1552
imp 1553 5
imp 678 1554
imp 1555 5
imp 1556 5
imp 28 1557
imp 1558 5
imp 1559 5
all 1560
imp 1561 5
imp 1562 5
all 1563
imp 1564 5
= 237 665
imp 1566 5
all 1567
imp 1568 5
+ 670 0
= 19 1570
imp 1571 5
all 1572
imp 1573 5
imp 1574 5
imp 1569 1575
imp 1576 5
imp 1201 828
imp 1578 5
imp 1579 5
all 1580
imp 1581 5
imp 1582 5
all 1583
imp 1584 5
imp 1585 329
imp 1586 5
imp 1587 5
imp 72 1588
imp 1589 5
imp 1590 5
all 1591
imp 1592 5
imp 1593 5
all 1594
imp 1595 5
imp 1056 1596
all 1597
imp 1598 5
imp 1577 1599
imp 1600 5
imp 1601 5
imp 28 1602
imp 1603 5
imp 1604 5
all 1605
imp 1606 5
imp 1607 5
all 1608
imp 1609 5
+ 0 653
+ 12 201
* 562 3
+ 1612 1613
= 1611 1614
+ 19 104
+ 1 90
* 562 29
+ 1617 1618
= 1616 1619
+ 0 437
= 1621 19
+ 12 50
= 1623 1
imp 1624 5
imp 1622 1625
imp 1626 5
imp 1627 5
imp 1620 1628
imp 1629 5
imp 1630 5
imp 1615 1631
imp 1632 5
imp 1633 5
all 1634
imp 1635 5
imp 1636 5
all 1637
imp 1638 5
imp 1639 5
all 1640
imp 1641 5
imp 1642 5
all 1643
imp 1644 5
imp 1610 1645
imp 1565 1646
imp 1532 1647
imp 1475 1648
imp 1346 1649
imp 1299 1650
imp 1234 1651
imp 1182 1652
imp 1040 1653
imp 927 1654
all 1655
all 1656
all 1657
all 1658
all 1659
all 1660
all 1661
all 1662
all 1663
all 1664
all 1665
all 1666
all 1667
all 1668
imp 1669 1669
* 106 562
+ 90 1671
= 201 1672
+ 437 12
+ 3 0
* 562 653
+ 1675 1676
= 1674 1677
+ 29 19
* 562 104
+ 1679 1680
= 648 1681
+ 653 106
= 1683 104
+ 437 201
= 1685 50
+ 3 90
= 1687 29
= 2 906
imp 1688 1689
imp 1686 1690
imp 1684 1691
imp 1682 1692
imp 1678 1693
imp 1673 1694
all 1695
all 1696
all 1697
all 1698
all 1699
all 1700
all 1701
all 1702
all 1703
all 1704
all 1705
all 1706
all 1707
all 1708
imp 1709 1709
* 91 12
s 1711
= 31 1712
imp 1713 5
all 1714
imp 1715 5
* 1 1712
+ 1717 29
= 19 1718
imp 1719 5
all 1720
imp 1721 5
imp 1722 5
imp 1716 1723
imp 1724 5
= 49 201
imp 1726 5
all 1727
imp 1728 5
s 73
+ 1730 1
= 1731 3
imp 1732 5
all 1733
imp 1734 5
imp 1735 97
= 99 73
imp 1737 5
all 1738
imp 1739 5
= 105 122
= 56 932
imp 1742 5
all 1743
imp 1744 5
imp 1745 161
all 1746
all 1747
s 982
* 1749 12
s 1750
= 165 1751
imp 1752 5
all 1753
imp 1754 5
* 1 1751
+ 1756 3
= 19 1757
imp 1758 5
all 1759
imp 1760 5
imp 1761 5
imp 1755 1762
imp 1763 5
imp 1764 5
imp 1748 1765
imp 1766 5
imp 1767 5
imp 121 1768
imp 1769 5
imp 1770 5
all 1771
imp 1772 5
imp 1773 5
all 1774
imp 1775 5
imp 1776 275
imp 1777 5
imp 1778 5
imp 1741 1779
imp 1780 5
imp 1781 5
all 1782
imp 1783 5
imp 1784 5
all 1785
imp 1786 5
imp 1787 5
all 1788
imp 1789 5
imp 1790 5
all 1791
imp 1792 5
imp 1740 1793
imp 1794 5
imp 1736 1795
imp 1796 5
imp 1797 298
imp 1798 5
imp 1799 5
imp 1499 1800
imp 1801 5
imp 1802 5
all 1803
imp 1804 5
imp 1805 5
all 1806
imp 1807 5
imp 1808 329
imp 1809 5
imp 1810 5
imp 72 1811
imp 1812 5
imp 1813 5
all 1814
imp 1815 5
imp 1816 5
all 1817
imp 1818 5
imp 1729 1819
all 1820
imp 1821 5
imp 1725 1822
imp 1823 5
imp 1824 5
imp 28 1825
imp 1826 5
imp 1827 5
all 1828
imp 1829 5
imp 1830 5
all 1831
imp 1832 5
= 237 1712
imp 1834 5
all 1835
imp 1836 5
+ 1717 0
= 19 1838
imp 1839 5
all 1840
imp 1841 5
imp 1842 5
imp 1837 1843
imp 1844 5
* 32 80
s 1846
= 56 1847
imp 1848 5
all 1849
imp 1850 5
* 1 1847
+ 1852 19
= 476 1853
imp 1854 5
all 1855
imp 1856 5
imp 1857 5
imp 1851 1858
imp 1859 5
imp 1860 1800
imp 1861 5
imp 1862 5
all 1863
imp 1864 5
imp 1865 5
all 1866
imp 1867 5
imp 1868 329
imp 1869 5
imp 1870 5
imp 72 1871
imp 1872 5
imp 1873 5
all 1874
imp 1875 5
imp 1876 5
all 1877
imp 1878 5
imp 1729 1879
all 1880
imp 1881 5
imp 1845 1882
imp 1883 5
imp 1884 5
imp 28 1885
imp 1886 5
imp 1887 5
all 1888
imp 1889 5
imp 1890 5
all 1891
imp 1892 5
* 437 50
+ 1 1894
= 12 1895
imp 1896 5
imp 1893 1897
imp 1898 5
imp 1899 5
imp 1833 1900
imp 1901 5
imp 1902 5
all 1903
imp 1904 5
imp 1905 5
all 1906
= 2 653
imp 1908 5
all 1909
imp 1910 5
* 32 468
s 1912
= 56 1913
imp 1914 5
all 1915
imp 1916 5
* 1 1913
+ 1918 19
= 1131 1919
imp 1920 5
all 1921
imp 1922 5
imp 1923 5
imp 1917 1924
imp 1925 5
imp 1926 301
imp 1927 5
imp 1928 5
all 1929
imp 1930 5
imp 1931 5
all 1932
imp 1933 5
imp 1934 329
imp 1935 5
imp 1936 5
imp 72 1937
imp 1938 5
imp 1939 5
all 1940
imp 1941 5
imp 1942 5
all 1943
imp 1944 5
imp 54 1945
all 1946
imp 1947 5
imp 47 1948
imp 1949 5
imp 1950 5
imp 28 1951
imp 1952 5
imp 1953 5
all 1954
imp 1955 5
imp 1956 5
all 1957
imp 1958 5
* 32 476
s 1960
= 56 1961
imp 1962 5
all 1963
imp 1964 5
* 1 1961
+ 1966 19
= 122 1967
imp 1968 5
all 1969
imp 1970 5
imp 1971 5
imp 1965 1972
imp 1973 5
imp 1974 301
imp 1975 5
imp 1976 5
all 1977
imp 1978 5
imp 1979 5
all 1980
imp 1981 5
imp 1982 329
imp 1983 5
imp 1984 5
imp 72 1985
imp 1986 5
imp 1987 5
all 1988
imp 1989 5
imp 1990 5
all 1991
imp 1992 5
imp 54 1993
all 1994
imp 1995 5
imp 366 1996
imp 1997 5
imp 1998 5
imp 28 1999
imp 2000 5
imp 2001 5
all 2002
imp 2003 5
imp 2004 5
all 2005
imp 2006 5
* 19 437
+ 1 2008
= 12 2009
imp 2007 2010
imp 1959 2011
imp 1911 2012
all 2013
all 2014
all 2015
= 2 90
imp 2017 5
all 2018
imp 2019 5
imp 1371 301
imp 2021 5
imp 2022 5
all 2023
imp 2024 5
imp 2025 5
all 2026
imp 2027 5
imp 2028 329
imp 2029 5
imp 2030 5
imp 72 2031
imp 2032 5
imp 2033 5
all 2034
imp 2035 5
imp 2036 5
all 2037
imp 2038 5
imp 54 2039
all 2040
imp 2041 5
imp 47 2042
imp 2043 5
imp 2044 5
imp 28 2045
imp 2046 5
imp 2047 5
all 2048
imp 2049 5
imp 2050 5
all 2051
imp 2052 5
imp 1499 301
imp 2054 5
imp 2055 5
all 2056
imp 2057 5
imp 2058 5
all 2059
imp 2060 5
imp 2061 329
imp 2062 5
imp 2063 5
imp 72 2064
imp 2065 5
imp 2066 5
all 2067
imp 2068 5
imp 2069 5
all 2070
imp 2071 5
imp 54 2072
all 2073
imp 2074 5
imp 366 2075
imp 2076 5
imp 2077 5
imp 28 2078
imp 2079 5
imp 2080 5
all 2081
imp 2082 5
imp 2083 5
all 2084
imp 2085 5
imp 2086 418
imp 2053 2087
imp 2020 2088
all 2089
all 2090
all 2091
= 49 562
imp 2093 5
all 2094
imp 2095 5
+ 166 1
= 2097 3
imp 2098 5
all 2099
imp 2100 5
imp 2101 97
= 99 80
imp 2103 5
all 2104
imp 2105 5
= 105 468
= 56 939
imp 2108 5
all 2109
imp 2110 5
imp 2111 161
all 2112
all 2113
s 989
* 2115 12
s 2116
= 165 2117
imp 2118 5
all 2119
imp 2120 5
* 1 2117
+ 2122 3
= 19 2123
imp 2124 5
all 2125
imp 2126 5
imp 2127 5
imp 2121 2128
imp 2129 5
imp 2130 5
imp 2114 2131
imp 2132 5
imp 2133 5
imp 121 2134
imp 2135 5
imp 2136 5
all 2137
imp 2138 5
imp 2139 5
all 2140
imp 2141 5
imp 2142 275
imp 2143 5
imp 2144 5
imp 2107 2145
imp 2146 5
imp 2147 5
all 2148
imp 2149 5
imp 2150 5
all 2151
imp 2152 5
imp 2153 5
all 2154
imp 2155 5
imp 2156 5
all 2157
imp 2158 5
imp 2106 2159
imp 2160 5
imp 2102 2161
imp 2162 5
imp 2163 298
imp 2164 5
imp 2165 5
imp 1926 2166
imp 2167 5
imp 2168 5
all 2169
imp 2170 5
imp 2171 5
all 2172
imp 2173 5
imp 2174 329
imp 2175 5
imp 2176 5
imp 72 2177
imp 2178 5
imp 2179 5
all 2180
imp 2181 5
imp 2182 5
all 2183
imp 2184 5
imp 2096 2185
all 2186
imp 2187 5
imp 217 2188
imp 2189 5
imp 2190 5
imp 28 2191
imp 2192 5
imp 2193 5
all 2194
imp 2195 5
imp 2196 5
all 2197
imp 2198 5
= 237 204
imp 2200 5
all 2201
imp 2202 5
+ 209 0
= 19 2204
imp 2205 5
all 2206
imp 2207 5
imp 2208 5
imp 2203 2209
imp 2210 5
imp 1974 2166
imp 2212 5
imp 2213 5
all 2214
imp 2215 5
imp 2216 5
all 2217
imp 2218 5
imp 2219 329
imp 2220 5
imp 2221 5
imp 72 2222
imp 2223 5
imp 2224 5
all 2225
imp 2226 5
imp 2227 5
all 2228
imp 2229 5
imp 2096 2230
all 2231
imp 2232 5
imp 2211 2233
imp 2234 5
imp 2235 5
imp 28 2236
imp 2237 5
imp 2238 5
all 2239
imp 2240 5
imp 2241 5
all 2242
imp 2243 5
* 104 19
+ 1 2245
= 12 2246
imp 2247 5
imp 2244 2248
imp 2249 5
imp 2250 5
imp 2199 2251
imp 2252 5
imp 2253 5
all 2254
imp 2255 5
imp 2256 5
all 2257
imp 2258 5
imp 2092 2259
imp 47 1020
imp 2261 5
imp 2262 5
imp 28 2263
imp 2264 5
imp 2265 5
all 2266
imp 2267 5
imp 2268 5
all 2269
imp 2270 5
imp 366 1948
imp 2272 5
imp 2273 5
imp 28 2274
imp 2275 5
imp 2276 5
all 2277
imp 2278 5
imp 2279 5
all 2280
imp 2281 5
imp 2282 418
imp 2271 2283
imp 8 2284
all 2285
all 2286
all 2287
imp 1371 528
imp 2289 5
imp 2290 5
all 2291
imp 2292 5
imp 2293 5
all 2294
imp 2295 5
imp 2296 329
imp 2297 5
imp 2298 5
imp 72 2299
imp 2300 5
imp 2301 5
all 2302
imp 2303 5
imp 2304 5
all 2305
imp 2306 5
imp 441 2307
all 2308
imp 2309 5
imp 436 2310
imp 2311 5
imp 2312 5
imp 28 2313
imp 2314 5
imp 2315 5
all 2316
imp 2317 5
imp 2318 5
all 2319
imp 2320 5
imp 1499 528
imp 2322 5
imp 2323 5
all 2324
imp 2325 5
imp 2326 5
all 2327
imp 2328 5
imp 2329 329
imp 2330 5
imp 2331 5
imp 72 2332
imp 2333 5
imp 2334 5
all 2335
imp 2336 5
imp 2337 5
all 2338
imp 2339 5
imp 441 2340
all 2341
imp 2342 5
imp 253 2343
imp 2344 5
imp 2345 5
imp 28 2346
imp 2347 5
imp 2348 5
all 2349
imp 2350 5
imp 2351 5
all 2352
imp 2353 5
imp 2354 614
imp 2355 5
imp 2356 5
imp 2321 2357
imp 2358 5
imp 2359 5
all 2360
imp 2361 5
imp 2362 5
all 2363
imp 2364 5
imp 2288 2365
all 2366
* 32 989
s 2368
= 56 2369
imp 2370 5
all 2371
imp 2372 5
* 1 2369
+ 2374 19
= 932 2375
imp 2376 5
all 2377
imp 2378 5
imp 2379 5
imp 2373 2380
imp 2381 5
imp 2382 301
imp 2383 5
imp 2384 5
all 2385
imp 2386 5
imp 2387 5
all 2388
imp 2389 5
imp 2390 329
imp 2391 5
imp 2392 5
imp 72 2393
imp 2394 5
imp 2395 5
all 2396
imp 2397 5
imp 2398 5
all 2399
imp 2400 5
imp 54 2401
all 2402
imp 2403 5
imp 47 2404
imp 2405 5
imp 2406 5
imp 28 2407
imp 2408 5
imp 2409 5
all 2410
imp 2411 5
imp 2412 5
all 2413
imp 2414 5
= 982 375
imp 2416 5
all 2417
imp 2418 5
imp 2419 5
imp 372 2420
imp 2421 5
imp 2422 301
imp 2423 5
imp 2424 5
all 2425
imp 2426 5
imp 2427 5
all 2428
imp 2429 5
imp 2430 329
imp 2431 5
imp 2432 5
imp 72 2433
imp 2434 5
imp 2435 5
all 2436
imp 2437 5
imp 2438 5
all 2439
imp 2440 5
imp 54 2441
all 2442
imp 2443 5
imp 366 2444
imp 2445 5
imp 2446 5
imp 28 2447
imp 2448 5
imp 2449 5
all 2450
imp 2451 5
imp 2452 5
all 2453
imp 2454 5
imp 2455 418
imp 2415 2456
imp 8 2457
all 2458
all 2459
all 2460
imp 998 528
imp 2462 5
imp 2463 5
all 2464
imp 2465 5
imp 2466 5
all 2467
imp 2468 5
imp 2469 329
imp 2470 5
imp 2471 5
imp 72 2472
imp 2473 5
imp 2474 5
all 2475
imp 2476 5
imp 2477 5
all 2478
imp 2479 5
imp 441 2480
all 2481
imp 2482 5
imp 436 2483
imp 2484 5
imp 2485 5
imp 28 2486
imp 2487 5
imp 2488 5
all 2489
imp 2490 5
imp 2491 5
all 2492
imp 2493 5
= 1131 570
imp 2495 5
all 2496
imp 2497 5
imp 2498 5
imp 568 2499
imp 2500 5
imp 2501 528
imp 2502 5
imp 2503 5
all 2504
imp 2505 5
imp 2506 5
all 2507
imp 2508 5
imp 2509 329
imp 2510 5
imp 2511 5
imp 72 2512
imp 2513 5
imp 2514 5
all 2515
imp 2516 5
imp 2517 5
all 2518
imp 2519 5
imp 441 2520
all 2521
imp 2522 5
imp 253 2523
imp 2524 5
imp 2525 5
imp 28 2526
imp 2527 5
imp 2528 5
all 2529
imp 2530 5
imp 2531 5
all 2532
imp 2533 5
imp 2534 614
imp 2535 5
imp 2536 5
imp 2494 2537
imp 2538 5
imp 2539 5
all 2540
imp 2541 5
imp 2542 5
all 2543
imp 2544 5
imp 2461 2545
all 2546
all 2547
imp 981 419
imp 8 2549
all 2550
all 2551
all 2552
imp 2382 528
imp 2554 5
imp 2555 5
all 2556
imp 2557 5
imp 2558 5
all 2559
imp 2560 5
imp 2561 329
imp 2562 5
imp 2563 5
imp 72 2564
imp 2565 5
imp 2566 5
all 2567
imp 2568 5
imp 2569 5
all 2570
imp 2571 5
imp 441 2572
all 2573
imp 2574 5
imp 436 2575
imp 2576 5
imp 2577 5
imp 28 2578
imp 2579 5
imp 2580 5
all 2581
imp 2582 5
imp 2583 5
all 2584
imp 2585 5
imp 2586 617
imp 2587 5
imp 2588 5
all 2589
imp 2590 5
imp 2591 5
all 2592
imp 2593 5
imp 2553 2594
all 2595
all 2596
all 2597
= 1383 82
imp 2599 5
all 2600
imp 2601 5
imp 2602 5
imp 79 2603
imp 2604 5
imp 2605 301
imp 2606 5
imp 2607 5
all 2608
imp 2609 5
imp 2610 5
all 2611
imp 2612 5
imp 2613 329
imp 2614 5
imp 2615 5
imp 72 2616
imp 2617 5
imp 2618 5
all 2619
imp 2620 5
imp 2621 5
all 2622
imp 2623 5
imp 54 2624
all 2625
imp 2626 5
imp 47 2627
imp 2628 5
imp 2629 5
imp 28 2630
imp 2631 5
imp 2632 5
all 2633
imp 2634 5
imp 2635 5
all 2636
imp 2637 5
imp 2638 419
imp 8 2639
all 2640
all 2641
all 2642
= 939 449
imp 2644 5
all 2645
imp 2646 5
imp 2647 5
imp 447 2648
imp 2649 5
imp 2650 528
imp 2651 5
imp 2652 5
all 2653
imp 2654 5
imp 2655 5
all 2656
imp 2657 5
imp 2658 329
imp 2659 5
imp 2660 5
imp 72 2661
imp 2662 5
imp 2663 5
all 2664
imp 2665 5
imp 2666 5
all 2667
imp 2668 5
imp 441 2669
all 2670
imp 2671 5
imp 436 2672
imp 2673 5
imp 2674 5
imp 28 2675
imp 2676 5
imp 2677 5
all 2678
imp 2679 5
imp 2680 5
all 2681
imp 2682 5
imp 2683 617
imp 2684 5
imp 2685 5
all 2686
imp 2687 5
imp 2688 5
all 2689
imp 2690 5
imp 2643 2691
all 2692
all 2693
all 2694
all 2695
hyp
mp 632 2697 2697
spec 631 653 2698
spec 2696 104 2699
spec 2598 437 2700
spec 2548 50 2701
spec 2367 3 2702
spec 2260 29 2703
mp 2016 2704 2697
+ 29 12
+ 19 0
= 2706 2707
+ 3 19
+ 0 29
= 2709 2710
+ 12 653
= 2712 1
imp 2713 5
imp 1610 2714
imp 2715 5
imp 2716 5
imp 1565 2717
imp 2718 5
imp 2719 5
all 2720
imp 2721 5
imp 2722 5
all 2723
= 104 638
imp 2725 5
all 2726
imp 2727 5
= 109 104
imp 2729 5
all 2730
imp 2731 5
mp 922 2697 2697
spec 921 437 2733
mp 2732 2734 2697
mp 2728 2735 2697
+ 50 0
+ 29 3
= 2737 2738
+ 437 29
+ 3 50
= 2740 2741
= 201 638
imp 2743 5
all 2744
imp 2745 5
= 2 373
imp 2747 5
all 2748
imp 2749 5
* 32 939
s 2751
= 56 2752
imp 2753 5
all 2754
imp 2755 5
* 1 2752
+ 2757 19
= 1383 2758
imp 2759 5
all 2760
imp 2761 5
imp 2762 5
imp 2756 2763
imp 2764 5
imp 2765 301
imp 2766 5
imp 2767 5
all 2768
imp 2769 5
imp 2770 5
all 2771
imp 2772 5
imp 2773 329
imp 2774 5
imp 2775 5
imp 72 2776
imp 2777 5
imp 2778 5
all 2779
imp 2780 5
imp 2781 5
all 2782
imp 2783 5
imp 54 2784
all 2785
imp 2786 5
imp 47 2787
imp 2788 5
imp 2789 5
imp 28 2790
imp 2791 5
imp 2792 5
all 2793
imp 2794 5
imp 2795 5
all 2796
imp 2797 5
imp 366 2404
imp 2799 5
imp 2800 5
imp 28 2801
imp 2802 5
imp 2803 5
all 2804
imp 2805 5
imp 2806 5
all 2807
imp 2808 5
* 19 562
+ 1 2810
= 12 2811
imp 2809 2812
imp 2798 2813
imp 2750 2814
all 2815
all 2816
all 2817
s 106
* 2819 12
s 2820
= 457 2821
imp 2822 5
all 2823
imp 2824 5
* 1 2821
+ 2826 201
= 19 2827
imp 2828 5
all 2829
imp 2830 5
imp 2831 5
imp 2825 2832
imp 2833 5
= 49 373
imp 2835 5
all 2836
imp 2837 5
s 468
+ 2839 1
= 2840 50
imp 2841 5
all 2842
imp 2843 5
imp 2844 97
= 648 468
imp 2846 5
all 2847
imp 2848 5
= 654 989
v n27
= 56 2851
imp 2852 5
all 2853
imp 2854 5
imp 2855 161
all 2856
all 2857
s 1383
* 2859 12
s 2860
= 165 2861
imp 2862 5
all 2863
imp 2864 5
* 1 2861
+ 2866 3
= 19 2867
imp 2868 5
all 2869
imp 2870 5
imp 2871 5
imp 2865 2872
imp 2873 5
imp 2874 5
imp 2858 2875
imp 2876 5
imp 2877 5
imp 121 2878
imp 2879 5
imp 2880 5
all 2881
imp 2882 5
imp 2883 5
all 2884
imp 2885 5
imp 2886 693
imp 2887 5
imp 2888 5
imp 2850 2889
imp 2890 5
imp 2891 5
all 2892
imp 2893 5
imp 2894 5
all 2895
imp 2896 5
imp 2897 5
all 2898
imp 2899 5
imp 2900 5
all 2901
imp 2902 5
imp 2849 2903
imp 2904 5
imp 2845 2905
imp 2906 5
imp 2907 727
imp 2908 5
imp 2909 5
all 2910
imp 2911 5
= 49 984
imp 2913 5
all 2914
imp 2915 5
+ 990 12
= 989 2917
imp 2918 5
all 2919
imp 2920 5
imp 2921 5
imp 2916 2922
imp 2923 5
imp 2924 298
imp 2925 5
imp 2926 5
imp 2912 2927
imp 2928 5
imp 2929 5
all 2930
imp 2931 5
imp 2932 5
all 2933
imp 2934 5
imp 2935 329
imp 2936 5
imp 2937 5
imp 72 2938
imp 2939 5
imp 2940 5
all 2941
imp 2942 5
imp 2943 5
all 2944
imp 2945 5
imp 2838 2946
all 2947
imp 2948 5
imp 2834 2949
imp 2950 5
imp 2951 5
imp 28 2952
imp 2953 5
imp 2954 5
all 2955
imp 2956 5
imp 2957 5
all 2958
imp 2959 5
= 92 2821
imp 2961 5
all 2962
imp 2963 5
+ 2826 90
= 19 2965
imp 2966 5
all 2967
imp 2968 5
imp 2969 5
imp 2964 2970
imp 2971 5
imp 2907 867
imp 2973 5
imp 2974 5
all 2975
imp 2976 5
imp 2977 2927
imp 2978 5
imp 2979 5
all 2980
imp 2981 5
imp 2982 5
all 2983
imp 2984 5
imp 2985 329
imp 2986 5
imp 2987 5
imp 72 2988
imp 2989 5
imp 2990 5
all 2991
imp 2992 5
imp 2993 5
all 2994
imp 2995 5
imp 2838 2996
all 2997
imp 2998 5
imp 2972 2999
imp 3000 5
imp 3001 5
imp 28 3002
imp 3003 5
imp 3004 5
all 3005
imp 3006 5
imp 3007 5
all 3008
imp 3009 5
= 1184 2821
imp 3011 5
all 3012
imp 3013 5
+ 2826 653
= 19 3015
imp 3016 5
all 3017
imp 3018 5
imp 3019 5
imp 3014 3020
imp 3021 5
= 49 1913
imp 3023 5
all 3024
imp 3025 5
+ 1918 12
= 1131 3027
imp 3028 5
all 3029
imp 3030 5
imp 3031 5
imp 3026 3032
imp 3033 5
imp 3034 298
imp 3035 5
imp 3036 5
imp 2912 3037
imp 3038 5
imp 3039 5
all 3040
imp 3041 5
imp 3042 5
all 3043
imp 3044 5
imp 3045 329
imp 3046 5
imp 3047 5
imp 72 3048
imp 3049 5
imp 3050 5
all 3051
imp 3052 5
imp 3053 5
all 3054
imp 3055 5
imp 2838 3056
all 3057
imp 3058 5
imp 3022 3059
imp 3060 5
imp 3061 5
imp 28 3062
imp 3063 5
imp 3064 5
all 3065
imp 3066 5
imp 3067 5
all 3068
imp 3069 5
= 1236 2821
imp 3071 5
all 3072
imp 3073 5
+ 2826 104
= 19 3075
imp 3076 5
all 3077
imp 3078 5
imp 3079 5
imp 3074 3080
imp 3081 5
imp 2977 3037
imp 3083 5
imp 3084 5
all 3085
imp 3086 5
imp 3087 5
all 3088
imp 3089 5
imp 3090 329
imp 3091 5
imp 3092 5
imp 72 3093
imp 3094 5
imp 3095 5
all 3096
imp 3097 5
imp 3098 5
all 3099
imp 3100 5
imp 2838 3101
all 3102
imp 3103 5
imp 3082 3104
imp 3105 5
imp 3106 5
imp 28 3107
imp 3108 5
imp 3109 5
all 3110
imp 3111 5
imp 3112 5
all 3113
imp 3114 5
= 1301 2821
imp 3116 5
all 3117
imp 3118 5
+ 2826 437
= 19 3120
imp 3121 5
all 3122
imp 3123 5
imp 3124 5
imp 3119 3125
imp 3126 5
= 1058 3
imp 3128 5
all 3129
imp 3130 5
imp 3131 97
= 99 122
imp 3133 5
all 3134
imp 3135 5
= 105 982
imp 1104 275
imp 3138 5
imp 3139 5
imp 3137 3140
imp 3141 5
imp 3142 5
all 3143
imp 3144 5
imp 3145 5
all 3146
imp 3147 5
imp 3148 5
all 3149
imp 3150 5
imp 3151 5
all 3152
imp 3153 5
imp 3136 3154
imp 3155 5
imp 3132 3156
imp 3157 5
imp 3158 298
imp 3159 5
imp 3160 5
imp 998 3161
imp 3162 5
imp 3163 5
all 3164
imp 3165 5
imp 3166 5
all 3167
imp 3168 5
imp 3169 329
imp 3170 5
imp 3171 5
imp 72 3172
imp 3173 5
imp 3174 5
all 3175
imp 3176 5
imp 3177 5
all 3178
imp 3179 5
imp 2838 3180
all 3181
imp 3182 5
imp 3127 3183
imp 3184 5
imp 3185 5
imp 28 3186
imp 3187 5
imp 3188 5
all 3189
imp 3190 5
imp 3191 5
all 3192
imp 3193 5
= 1347 2821
imp 3195 5
all 3196
imp 3197 5
+ 2826 50
= 19 3199
imp 3200 5
all 3201
imp 3202 5
imp 3203 5
imp 3198 3204
imp 3205 5
imp 1926 3161
imp 3207 5
imp 3208 5
all 3209
imp 3210 5
imp 3211 5
all 3212
imp 3213 5
imp 3214 329
imp 3215 5
imp 3216 5
imp 72 3217
imp 3218 5
imp 3219 5
all 3220
imp 3221 5
imp 3222 5
all 3223
imp 3224 5
imp 2838 3225
all 3226
imp 3227 5
imp 3206 3228
imp 3229 5
imp 3230 5
imp 28 3231
imp 3232 5
imp 3233 5
all 3234
imp 3235 5
imp 3236 5
all 3237
imp 3238 5
= 165 2821
imp 3240 5
all 3241
imp 3242 5
+ 2826 3
= 19 3244
imp 3245 5
all 3246
imp 3247 5
imp 3248 5
imp 3243 3249
imp 3250 5
imp 2912 828
imp 3252 5
imp 3253 5
all 3254
imp 3255 5
imp 3256 5
all 3257
imp 3258 5
imp 3259 329
imp 3260 5
imp 3261 5
imp 72 3262
imp 3263 5
imp 3264 5
all 3265
imp 3266 5
imp 3267 5
all 3268
imp 3269 5
imp 2838 3270
all 3271
imp 3272 5
imp 3251 3273
imp 3274 5
imp 3275 5
imp 28 3276
imp 3277 5
imp 3278 5
all 3279
imp 3280 5
imp 3281 5
all 3282
imp 3283 5
= 237 2821
imp 3285 5
all 3286
imp 3287 5
+ 2826 0
= 19 3289
imp 3290 5
all 3291
imp 3292 5
imp 3293 5
imp 3288 3294
imp 3295 5
imp 2977 828
imp 3297 5
imp 3298 5
all 3299
imp 3300 5
imp 3301 5
all 3302
imp 3303 5
imp 3304 329
imp 3305 5
imp 3306 5
imp 72 3307
imp 3308 5
imp 3309 5
all 3310
imp 3311 5
imp 3312 5
all 3313
imp 3314 5
imp 2838 3315
all 3316
imp 3317 5
imp 3296 3318
imp 3319 5
imp 3320 5
imp 28 3321
imp 3322 5
imp 3323 5
all 3324
imp 3325 5
imp 3326 5
all 3327
imp 3328 5
+ 0 90
+ 12 562
* 106 50
+ 3331 3332
= 3330 3333
+ 19 653
+ 1 201
* 106 29
+ 3336 3337
= 3335 3338
+ 0 104
= 3340 19
+ 12 437
= 3342 1
imp 3343 5
imp 3341 3344
imp 3345 5
imp 3346 5
imp 3339 3347
imp 3348 5
imp 3349 5
imp 3334 3350
imp 3351 5
imp 3352 5
all 3353
imp 3354 5
imp 3355 5
all 3356
imp 3357 5
imp 3358 5
all 3359
imp 3360 5
imp 3361 5
all 3362
imp 3363 5
imp 3329 3364
imp 3284 3365
imp 3239 3366
imp 3194 3367
imp 3115 3368
imp 3070 3369
imp 3010 3370
imp 2960 3371
imp 2818 3372
imp 2746 3373
= 562 638
imp 3375 5
all 3376
imp 3377 5
= 2 73
imp 3379 5
all 3380
imp 3381 5
* 32 1383
s 3383
= 56 3384
imp 3385 5
all 3386
imp 3387 5
* 1 3384
+ 3389 19
= 1069 3390
imp 3391 5
all 3392
imp 3393 5
imp 3394 5
imp 3388 3395
imp 3396 5
imp 3397 301
imp 3398 5
imp 3399 5
all 3400
imp 3401 5
imp 3402 5
all 3403
imp 3404 5
imp 3405 329
imp 3406 5
imp 3407 5
imp 72 3408
imp 3409 5
imp 3410 5
all 3411
imp 3412 5
imp 3413 5
all 3414
imp 3415 5
imp 54 3416
all 3417
imp 3418 5
imp 47 3419
imp 3420 5
imp 3421 5
imp 28 3422
imp 3423 5
imp 3424 5
all 3425
imp 3426 5
imp 3427 5
all 3428
imp 3429 5
imp 366 970
imp 3431 5
imp 3432 5
imp 28 3433
imp 3434 5
imp 3435 5
all 3436
imp 3437 5
imp 3438 5
all 3439
imp 3440 5
* 19 106
+ 1 3442
= 12 3443
imp 3441 3444
imp 3430 3445
imp 3382 3446
all 3447
all 3448
all 3449
+ 663 1
s 373
* 3452 12
s 3453
= 3451 3454
imp 3455 5
all 3456
imp 3457 5
* 1 3454
+ 3459 562
= 19 3460
imp 3461 5
all 3462
imp 3463 5
imp 3464 5
imp 3458 3465
imp 3466 5
= 49 73
imp 3468 5
all 3469
imp 3470 5
s 1131
+ 3472 1
= 3473 50
imp 3474 5
all 3475
imp 3476 5
imp 3477 97
= 648 1131
imp 3479 5
all 3480
imp 3481 5
= 654 932
v n28
= 56 3484
imp 3485 5
all 3486
imp 3487 5
imp 3488 161
all 3489
all 3490
s 1069
* 3492 12
s 3493
= 165 3494
imp 3495 5
all 3496
imp 3497 5
* 1 3494
+ 3499 3
= 19 3500
imp 3501 5
all 3502
imp 3503 5
imp 3504 5
imp 3498 3505
imp 3506 5
imp 3507 5
imp 3491 3508
imp 3509 5
imp 3510 5
imp 121 3511
imp 3512 5
imp 3513 5
all 3514
imp 3515 5
imp 3516 5
all 3517
imp 3518 5
imp 3519 693
imp 3520 5
imp 3521 5
imp 3483 3522
imp 3523 5
imp 3524 5
all 3525
imp 3526 5
imp 3527 5
all 3528
imp 3529 5
imp 3530 5
all 3531
imp 3532 5
imp 3533 5
all 3534
imp 3535 5
imp 3482 3536
imp 3537 5
imp 3478 3538
imp 3539 5
imp 3540 727
imp 3541 5
imp 3542 5
all 3543
imp 3544 5
= 49 2369
imp 3546 5
all 3547
imp 3548 5
+ 2374 12
= 932 3550
imp 3551 5
all 3552
imp 3553 5
imp 3554 5
imp 3549 3555
imp 3556 5
imp 3557 298
imp 3558 5
imp 3559 5
imp 3545 3560
imp 3561 5
imp 3562 5
all 3563
imp 3564 5
imp 3565 5
all 3566
imp 3567 5
imp 3568 329
imp 3569 5
imp 3570 5
imp 72 3571
imp 3572 5
imp 3573 5
all 3574
imp 3575 5
imp 3576 5
all 3577
imp 3578 5
imp 3471 3579
all 3580
imp 3581 5
imp 3467 3582
imp 3583 5
imp 3584 5
imp 28 3585
imp 3586 5
imp 3587 5
all 3588
imp 3589 5
imp 3590 5
all 3591
imp 3592 5
= 457 3454
imp 3594 5
all 3595
imp 3596 5
+ 3459 201
= 19 3598
imp 3599 5
all 3600
imp 3601 5
imp 3602 5
imp 3597 3603
imp 3604 5
imp 3540 867
imp 3606 5
imp 3607 5
all 3608
imp 3609 5
imp 3610 3560
imp 3611 5
imp 3612 5
all 3613
imp 3614 5
imp 3615 5
all 3616
imp 3617 5
imp 3618 329
imp 3619 5
imp 3620 5
imp 72 3621
imp 3622 5
imp 3623 5
all 3624
imp 3625 5
imp 3626 5
all 3627
imp 3628 5
imp 3471 3629
all 3630
imp 3631 5
imp 3605 3632
imp 3633 5
imp 3634 5
imp 28 3635
imp 3636 5
imp 3637 5
all 3638
imp 3639 5
imp 3640 5
all 3641
imp 3642 5
= 92 3454
imp 3644 5
all 3645
imp 3646 5
+ 3459 90
= 19 3648
imp 3649 5
all 3650
imp 3651 5
imp 3652 5
imp 3647 3653
imp 3654 5
imp 3545 1149
imp 3656 5
imp 3657 5
all 3658
imp 3659 5
imp 3660 5
all 3661
imp 3662 5
imp 3663 329
imp 3664 5
imp 3665 5
imp 72 3666
imp 3667 5
imp 3668 5
all 3669
imp 3670 5
imp 3671 5
all 3672
imp 3673 5
imp 3471 3674
all 3675
imp 3676 5
imp 3655 3677
imp 3678 5
imp 3679 5
imp 28 3680
imp 3681 5
imp 3682 5
all 3683
imp 3684 5
imp 3685 5
all 3686
imp 3687 5
= 1184 3454
imp 3689 5
all 3690
imp 3691 5
+ 3459 653
= 19 3693
imp 3694 5
all 3695
imp 3696 5
imp 3697 5
imp 3692 3698
imp 3699 5
imp 3610 1149
imp 3701 5
imp 3702 5
all 3703
imp 3704 5
imp 3705 5
all 3706
imp 3707 5
imp 3708 329
imp 3709 5
imp 3710 5
imp 72 3711
imp 3712 5
imp 3713 5
all 3714
imp 3715 5
imp 3716 5
all 3717
imp 3718 5
imp 3471 3719
all 3720
imp 3721 5
imp 3700 3722
imp 3723 5
imp 3724 5
imp 28 3725
imp 3726 5
imp 3727 5
all 3728
imp 3729 5
imp 3730 5
all 3731
imp 3732 5
= 1236 3454
imp 3734 5
all 3735
imp 3736 5
+ 3459 104
= 19 3738
imp 3739 5
all 3740
imp 3741 5
imp 3742 5
imp 3737 3743
imp 3744 5
= 2840 3
imp 3746 5
all 3747
imp 3748 5
imp 3749 97
= 99 468
imp 3751 5
all 3752
imp 3753 5
= 105 989
imp 2886 275
imp 3756 5
imp 3757 5
imp 3755 3758
imp 3759 5
imp 3760 5
all 3761
imp 3762 5
imp 3763 5
all 3764
imp 3765 5
imp 3766 5
all 3767
imp 3768 5
imp 3769 5
all 3770
imp 3771 5
imp 3754 3772
imp 3773 5
imp 3750 3774
imp 3775 5
imp 3776 298
imp 3777 5
imp 3778 5
imp 2382 3779
imp 3780 5
imp 3781 5
all 3782
imp 3783 5
imp 3784 5
all 3785
imp 3786 5
imp 3787 329
imp 3788 5
imp 3789 5
imp 72 3790
imp 3791 5
imp 3792 5
all 3793
imp 3794 5
imp 3795 5
all 3796
imp 3797 5
imp 3471 3798
all 3799
imp 3800 5
imp 3745 3801
imp 3802 5
imp 3803 5
imp 28 3804
imp 3805 5
imp 3806 5
all 3807
imp 3808 5
imp 3809 5
all 3810
imp 3811 5
= 1301 3454
imp 3813 5
all 3814
imp 3815 5
+ 3459 437
= 19 3817
imp 3818 5
all 3819
imp 3820 5
imp 3821 5
imp 3816 3822
imp 3823 5
imp 1371 3779
imp 3825 5
imp 3826 5
all 3827
imp 3828 5
imp 3829 5
all 3830
imp 3831 5
imp 3832 329
imp 3833 5
imp 3834 5
imp 72 3835
imp 3836 5
imp 3837 5
all 3838
imp 3839 5
imp 3840 5
all 3841
imp 3842 5
imp 3471 3843
all 3844
imp 3845 5
imp 3824 3846
imp 3847 5
imp 3848 5
imp 28 3849
imp 3850 5
imp 3851 5
all 3852
imp 3853 5
imp 3854 5
all 3855
imp 3856 5
= 31 3454
imp 3858 5
all 3859
imp 3860 5
+ 3459 29
= 19 3862
imp 3863 5
all 3864
imp 3865 5
imp 3866 5
imp 3861 3867
imp 3868 5
imp 3545 828
imp 3870 5
imp 3871 5
all 3872
imp 3873 5
imp 3874 5
all 3875
imp 3876 5
imp 3877 329
imp 3878 5
imp 3879 5
imp 72 3880
imp 3881 5
imp 3882 5
all 3883
imp 3884 5
imp 3885 5
all 3886
imp 3887 5
imp 3471 3888
all 3889
imp 3890 5
imp 3869 3891
imp 3892 5
imp 3893 5
imp 28 3894
imp 3895 5
imp 3896 5
all 3897
imp 3898 5
imp 3899 5
all 3900
imp 3901 5
= 237 3454
imp 3903 5
all 3904
imp 3905 5
+ 3459 0
= 19 3907
imp 3908 5
all 3909
imp 3910 5
imp 3911 5
imp 3906 3912
imp 3913 5
imp 3610 828
imp 3915 5
imp 3916 5
all 3917
imp 3918 5
imp 3919 5
all 3920
imp 3921 5
imp 3922 329
imp 3923 5
imp 3924 5
imp 72 3925
imp 3926 5
imp 3927 5
all 3928
imp 3929 5
imp 3930 5
all 3931
imp 3932 5
imp 3471 3933
all 3934
imp 3935 5
imp 3914 3936
imp 3937 5
imp 3938 5
imp 28 3939
imp 3940 5
imp 3941 5
all 3942
imp 3943 5
imp 3944 5
all 3945
imp 3946 5
+ 0 201
+ 12 106
* 373 3
+ 3949 3950
= 3948 3951
+ 19 90
+ 1 562
* 373 29
+ 3954 3955
= 3953 3956
= 1611 19
+ 12 104
= 3959 1
imp 3960 5
imp 3958 3961
imp 3962 5
imp 3963 5
imp 3957 3964
imp 3965 5
imp 3966 5
imp 3952 3967
imp 3968 5
imp 3969 5
all 3970
imp 3971 5
imp 3972 5
all 3973
imp 3974 5
imp 3975 5
all 3976
imp 3977 5
imp 3978 5
all 3979
imp 3980 5
imp 3947 3981
imp 3902 3982
imp 3857 3983
imp 3812 3984
imp 3733 3985
imp 3688 3986
imp 3643 3987
imp 3593 3988
imp 3450 3989
imp 3378 3990
all 3991
= 106 638
imp 3993 5
all 3994
imp 3995 5
= 2 80
imp 3997 5
all 3998
imp 3999 5
* 32 1069
s 4001
= 56 4002
imp 4003 5
all 4004
imp 4005 5
* 1 4002
+ 4007 19
= 2851 4008
imp 4009 5
all 4010
imp 4011 5
imp 4012 5
imp 4006 4013
imp 4014 5
imp 4015 301
imp 4016 5
imp 4017 5
all 4018
imp 4019 5
imp 4020 5
all 4021
imp 4022 5
imp 4023 329
imp 4024 5
imp 4025 5
imp 72 4026
imp 4027 5
imp 4028 5
all 4029
imp 4030 5
imp 4031 5
all 4032
imp 4033 5
imp 54 4034
all 4035
imp 4036 5
imp 47 4037
imp 4038 5
imp 4039 5
imp 28 4040
imp 4041 5
imp 4042 5
all 4043
imp 4044 5
imp 4045 5
all 4046
imp 4047 5
imp 366 2787
imp 4049 5
imp 4050 5
imp 28 4051
imp 4052 5
imp 4053 5
all 4054
imp 4055 5
imp 4056 5
all 4057
imp 4058 5
* 19 373
+ 1 4060
= 12 4061
imp 4059 4062
imp 4048 4063
imp 4000 4064
all 4065
all 4066
all 4067
+ 2819 1
* 1730 12
s 4070
= 4069 4071
imp 4072 5
all 4073
imp 4074 5
* 1 4071
+ 4076 106
= 19 4077
imp 4078 5
all 4079
imp 4080 5
imp 4081 5
imp 4075 4082
imp 4083 5
= 49 80
imp 4085 5
all 4086
imp 4087 5
+ 1749 1
= 4089 50
imp 4090 5
all 4091
imp 4092 5
imp 4093 97
= 648 982
imp 4095 5
all 4096
imp 4097 5
= 654 939
v n29
= 56 4100
imp 4101 5
all 4102
imp 4103 5
imp 4104 161
all 4105
all 4106
s 2851
* 4108 12
s 4109
= 165 4110
imp 4111 5
all 4112
imp 4113 5
* 1 4110
+ 4115 3
= 19 4116
imp 4117 5
all 4118
imp 4119 5
imp 4120 5
imp 4114 4121
imp 4122 5
imp 4123 5
imp 4107 4124
imp 4125 5
imp 4126 5
imp 121 4127
imp 4128 5
imp 4129 5
all 4130
imp 4131 5
imp 4132 5
all 4133
imp 4134 5
imp 4135 693
imp 4136 5
imp 4137 5
imp 4099 4138
imp 4139 5
imp 4140 5
all 4141
imp 4142 5
imp 4143 5
all 4144
imp 4145 5
imp 4146 5
all 4147
imp 4148 5
imp 4149 5
all 4150
imp 4151 5
imp 4098 4152
imp 4153 5
imp 4094 4154
imp 4155 5
imp 4156 727
imp 4157 5
imp 4158 5
all 4159
imp 4160 5
= 49 934
imp 4162 5
all 4163
imp 4164 5
+ 940 12
= 939 4166
imp 4167 5
all 4168
imp 4169 5
imp 4170 5
imp 4165 4171
imp 4172 5
imp 4173 298
imp 4174 5
imp 4175 5
imp 4161 4176
imp 4177 5
imp 4178 5
all 4179
imp 4180 5
imp 4181 5
all 4182
imp 4183 5
imp 4184 329
imp 4185 5
imp 4186 5
imp 72 4187
imp 4188 5
imp 4189 5
all 4190
imp 4191 5
imp 4192 5
all 4193
imp 4194 5
imp 4088 4195
all 4196
imp 4197 5
imp 4084 4198
imp 4199 5
imp 4200 5
imp 28 4201
imp 4202 5
imp 4203 5
all 4204
imp 4205 5
imp 4206 5
all 4207
imp 4208 5
= 3451 4071
imp 4210 5
all 4211
imp 4212 5
+ 4076 562
= 19 4214
imp 4215 5
all 4216
imp 4217 5
imp 4218 5
imp 4213 4219
imp 4220 5
imp 4156 867
imp 4222 5
imp 4223 5
all 4224
imp 4225 5
imp 4226 4176
imp 4227 5
imp 4228 5
all 4229
imp 4230 5
imp 4231 5
all 4232
imp 4233 5
imp 4234 329
imp 4235 5
imp 4236 5
imp 72 4237
imp 4238 5
imp 4239 5
all 4240
imp 4241 5
imp 4242 5
all 4243
imp 4244 5
imp 4088 4245
all 4246
imp 4247 5
imp 4221 4248
imp 4249 5
imp 4250 5
imp 28 4251
imp 4252 5
imp 4253 5
all 4254
imp 4255 5
imp 4256 5
all 4257
imp 4258 5
= 457 4071
imp 4260 5
all 4261
imp 4262 5
+ 4076 201
= 19 4264
imp 4265 5
all 4266
imp 4267 5
imp 4268 5
imp 4263 4269
imp 4270 5
imp 4161 2927
imp 4272 5
imp 4273 5
all 4274
imp 4275 5
imp 4276 5
all 4277
imp 4278 5
imp 4279 329
imp 4280 5
imp 4281 5
imp 72 4282
imp 4283 5
imp 4284 5
all 4285
imp 4286 5
imp 4287 5
all 4288
imp 4289 5
imp 4088 4290
all 4291
imp 4292 5
imp 4271 4293
imp 4294 5
imp 4295 5
imp 28 4296
imp 4297 5
imp 4298 5
all 4299
imp 4300 5
imp 4301 5
all 4302
imp 4303 5
= 92 4071
imp 4305 5
all 4306
imp 4307 5
+ 4076 90
= 19 4309
imp 4310 5
all 4311
imp 4312 5
imp 4313 5
imp 4308 4314
imp 4315 5
imp 4226 2927
imp 4317 5
imp 4318 5
all 4319
imp 4320 5
imp 4321 5
all 4322
imp 4323 5
imp 4324 329
imp 4325 5
imp 4326 5
imp 72 4327
imp 4328 5
imp 4329 5
all 4330
imp 4331 5
imp 4332 5
all 4333
imp 4334 5
imp 4088 4335
all 4336
imp 4337 5
imp 4316 4338
imp 4339 5
imp 4340 5
imp 28 4341
imp 4342 5
imp 4343 5
all 4344
imp 4345 5
imp 4346 5
all 4347
imp 4348 5
= 1184 4071
imp 4350 5
all 4351
imp 4352 5
+ 4076 653
= 19 4354
imp 4355 5
all 4356
imp 4357 5
imp 4358 5
imp 4353 4359
imp 4360 5
= 3473 3
imp 4362 5
all 4363
imp 4364 5
imp 4365 97
= 99 1131
imp 4367 5
all 4368
imp 4369 5
= 105 932
imp 3519 275
imp 4372 5
imp 4373 5
imp 4371 4374
imp 4375 5
imp 4376 5
all 4377
imp 4378 5
imp 4379 5
all 4380
imp 4381 5
imp 4382 5
all 4383
imp 4384 5
imp 4385 5
all 4386
imp 4387 5
imp 4370 4388
imp 4389 5
imp 4366 4390
imp 4391 5
imp 4392 298
imp 4393 5
imp 4394 5
imp 948 4395
imp 4396 5
imp 4397 5
all 4398
imp 4399 5
imp 4400 5
all 4401
imp 4402 5
imp 4403 329
imp 4404 5
imp 4405 5
imp 72 4406
imp 4407 5
imp 4408 5
all 4409
imp 4410 5
imp 4411 5
all 4412
imp 4413 5
imp 4088 4414
all 4415
imp 4416 5
imp 4361 4417
imp 4418 5
imp 4419 5
imp 28 4420
imp 4421 5
imp 4422 5
all 4423
imp 4424 5
imp 4425 5
all 4426
imp 4427 5
= 165 4071
imp 4429 5
all 4430
imp 4431 5
+ 4076 3
= 19 4433
imp 4434 5
all 4435
imp 4436 5
imp 4437 5
imp 4432 4438
imp 4439 5
imp 998 4395
imp 4441 5
imp 4442 5
all 4443
imp 4444 5
imp 4445 5
all 4446
imp 4447 5
imp 4448 329
imp 4449 5
imp 4450 5
imp 72 4451
imp 4452 5
imp 4453 5
all 4454
imp 4455 5
imp 4456 5
all 4457
imp 4458 5
imp 4088 4459
all 4460
imp 4461 5
imp 4440 4462
imp 4463 5
imp 4464 5
imp 28 4465
imp 4466 5
imp 4467 5
all 4468
imp 4469 5
imp 4470 5
all 4471
imp 4472 5
= 31 4071
imp 4474 5
all 4475
imp 4476 5
+ 4076 29
= 19 4478
imp 4479 5
all 4480
imp 4481 5
imp 4482 5
imp 4477 4483
imp 4484 5
imp 4161 828
imp 4486 5
imp 4487 5
all 4488
imp 4489 5
imp 4490 5
all 4491
imp 4492 5
imp 4493 329
imp 4494 5
imp 4495 5
imp 72 4496
imp 4497 5
imp 4498 5
all 4499
imp 4500 5
imp 4501 5
all 4502
imp 4503 5
imp 4088 4504
all 4505
imp 4506 5
imp 4485 4507
imp 4508 5
imp 4509 5
imp 28 4510
imp 4511 5
imp 4512 5
all 4513
imp 4514 5
imp 4515 5
all 4516
imp 4517 5
= 237 4071
imp 4519 5
all 4520
imp 4521 5
+ 4076 0
= 19 4523
imp 4524 5
all 4525
imp 4526 5
imp 4527 5
imp 4522 4528
imp 4529 5
imp 4226 828
imp 4531 5
imp 4532 5
all 4533
imp 4534 5
imp 4535 5
all 4536
imp 4537 5
imp 4538 329
imp 4539 5
imp 4540 5
imp 72 4541
imp 4542 5
imp 4543 5
all 4544
imp 4545 5
imp 4546 5
all 4547
imp 4548 5
imp 4088 4549
all 4550
imp 4551 5
imp 4530 4552
imp 4553 5
imp 4554 5
imp 28 4555
imp 4556 5
imp 4557 5
all 4558
imp 4559 5
imp 4560 5
all 4561
imp 4562 5
+ 0 562
+ 12 373
* 73 3
+ 4565 4566
= 4564 4567
+ 19 201
+ 1 106
* 73 29
+ 4570 4571
= 4569 4572
= 3330 19
imp 4574 1625
imp 4575 5
imp 4576 5
imp 4573 4577
imp 4578 5
imp 4579 5
imp 4568 4580
imp 4581 5
imp 4582 5
all 4583
imp 4584 5
imp 4585 5
all 4586
imp 4587 5
imp 4588 5
all 4589
imp 4590 5
imp 4591 5
all 4592
imp 4593 5
imp 4563 4594
imp 4518 4595
imp 4473 4596
imp 4428 4597
imp 4349 4598
imp 4304 4599
imp 4259 4600
imp 4209 4601
imp 4068 4602
imp 3996 4603
all 4604
all 4605
= 373 638
imp 4607 5
all 4608
imp 4609 5
= 2 476
imp 4611 5
all 4612
imp 4613 5
* 32 2851
s 4615
= 56 4616
imp 4617 5
all 4618
imp 4619 5
* 1 4616
+ 4621 19
= 3484 4622
imp 4623 5
all 4624
imp 4625 5
imp 4626 5
imp 4620 4627
imp 4628 5
imp 4629 301
imp 4630 5
imp 4631 5
all 4632
imp 4633 5
imp 4634 5
all 4635
imp 4636 5
imp 4637 329
imp 4638 5
imp 4639 5
imp 72 4640
imp 4641 5
imp 4642 5
all 4643
imp 4644 5
imp 4645 5
all 4646
imp 4647 5
imp 54 4648
all 4649
imp 4650 5
imp 47 4651
imp 4652 5
imp 4653 5
imp 28 4654
imp 4655 5
imp 4656 5
all 4657
imp 4658 5
imp 4659 5
all 4660
imp 4661 5
imp 366 3419
imp 4663 5
imp 4664 5
imp 28 4665
imp 4666 5
imp 4667 5
all 4668
imp 4669 5
imp 4670 5
all 4671
imp 4672 5
* 19 73
+ 1 4674
= 12 4675
imp 4673 4676
imp 4662 4677
imp 4614 4678
all 4679
all 4680
all 4681
+ 3452 1
= 4683 168
imp 4684 5
all 4685
imp 4686 5
+ 173 373
= 19 4688
imp 4689 5
all 4690
imp 4691 5
imp 4692 5
imp 4687 4693
imp 4694 5
= 49 476
imp 4696 5
all 4697
imp 4698 5
+ 2115 1
= 4700 50
imp 4701 5
all 4702
imp 4703 5
imp 4704 97
= 648 989
imp 4706 5
all 4707
imp 4708 5
= 654 1383
v n30
= 56 4711
imp 4712 5
all 4713
imp 4714 5
imp 4715 161
all 4716
all 4717
s 3484
* 4719 12
s 4720
= 165 4721
imp 4722 5
all 4723
imp 4724 5
* 1 4721
+ 4726 3
= 19 4727
imp 4728 5
all 4729
imp 4730 5
imp 4731 5
imp 4725 4732
imp 4733 5
imp 4734 5
imp 4718 4735
imp 4736 5
imp 4737 5
imp 121 4738
imp 4739 5
imp 4740 5
all 4741
imp 4742 5
imp 4743 5
all 4744
imp 4745 5
imp 4746 693
imp 4747 5
imp 4748 5
imp 4710 4749
imp 4750 5
imp 4751 5
all 4752
imp 4753 5
imp 4754 5
all 4755
imp 4756 5
imp 4757 5
all 4758
imp 4759 5
imp 4760 5
all 4761
imp 4762 5
imp 4709 4763
imp 4764 5
imp 4705 4765
imp 4766 5
imp 4767 727
imp 4768 5
imp 4769 5
all 4770
imp 4771 5
= 49 2752
imp 4773 5
all 4774
imp 4775 5
+ 2757 12
= 1383 4777
imp 4778 5
all 4779
imp 4780 5
imp 4781 5
imp 4776 4782
imp 4783 5
imp 4784 298
imp 4785 5
imp 4786 5
imp 4772 4787
imp 4788 5
imp 4789 5
all 4790
imp 4791 5
imp 4792 5
all 4793
imp 4794 5
imp 4795 329
imp 4796 5
imp 4797 5
imp 72 4798
imp 4799 5
imp 4800 5
all 4801
imp 4802 5
imp 4803 5
all 4804
imp 4805 5
imp 4699 4806
all 4807
imp 4808 5
imp 4695 4809
imp 4810 5
imp 4811 5
imp 28 4812
imp 4813 5
imp 4814 5
all 4815
imp 4816 5
imp 4817 5
all 4818
imp 4819 5
= 4069 168
imp 4821 5
all 4822
imp 4823 5
+ 173 106
= 19 4825
imp 4826 5
all 4827
imp 4828 5
imp 4829 5
imp 4824 4830
imp 4831 5
imp 4767 867
imp 4833 5
imp 4834 5
all 4835
imp 4836 5
imp 4837 4787
imp 4838 5
imp 4839 5
all 4840
imp 4841 5
imp 4842 5
all 4843
imp 4844 5
imp 4845 329
imp 4846 5
imp 4847 5
imp 72 4848
imp 4849 5
imp 4850 5
all 4851
imp 4852 5
imp 4853 5
all 4854
imp 4855 5
imp 4699 4856
all 4857
imp 4858 5
imp 4832 4859
imp 4860 5
imp 4861 5
imp 28 4862
imp 4863 5
imp 4864 5
all 4865
imp 4866 5
imp 4867 5
all 4868
imp 4869 5
= 3451 168
imp 4871 5
all 4872
imp 4873 5
+ 173 562
= 19 4875
imp 4876 5
all 4877
imp 4878 5
imp 4879 5
imp 4874 4880
imp 4881 5
imp 4772 3560
imp 4883 5
imp 4884 5
all 4885
imp 4886 5
imp 4887 5
all 4888
imp 4889 5
imp 4890 329
imp 4891 5
imp 4892 5
imp 72 4893
imp 4894 5
imp 4895 5
all 4896
imp 4897 5
imp 4898 5
all 4899
imp 4900 5
imp 4699 4901
all 4902
imp 4903 5
imp 4882 4904
imp 4905 5
imp 4906 5
imp 28 4907
imp 4908 5
imp 4909 5
all 4910
imp 4911 5
imp 4912 5
all 4913
imp 4914 5
= 457 168
imp 4916 5
all 4917
imp 4918 5
+ 173 201
= 19 4920
imp 4921 5
all 4922
imp 4923 5
imp 4924 5
imp 4919 4925
imp 4926 5
imp 4837 3560
imp 4928 5
imp 4929 5
all 4930
imp 4931 5
imp 4932 5
all 4933
imp 4934 5
imp 4935 329
imp 4936 5
imp 4937 5
imp 72 4938
imp 4939 5
imp 4940 5
all 4941
imp 4942 5
imp 4943 5
all 4944
imp 4945 5
imp 4699 4946
all 4947
imp 4948 5
imp 4927 4949
imp 4950 5
imp 4951 5
imp 28 4952
imp 4953 5
imp 4954 5
all 4955
imp 4956 5
imp 4957 5
all 4958
imp 4959 5
= 1347 168
imp 4961 5
all 4962
imp 4963 5
+ 173 50
= 19 4965
imp 4966 5
all 4967
imp 4968 5
imp 4969 5
imp 4964 4970
imp 4971 5
= 4089 3
imp 4973 5
all 4974
imp 4975 5
imp 4976 97
= 99 982
imp 4978 5
all 4979
imp 4980 5
= 105 939
imp 4135 275
imp 4983 5
imp 4984 5
imp 4982 4985
imp 4986 5
imp 4987 5
all 4988
imp 4989 5
imp 4990 5
all 4991
imp 4992 5
imp 4993 5
all 4994
imp 4995 5
imp 4996 5
all 4997
imp 4998 5
imp 4981 4999
imp 5000 5
imp 4977 5001
imp 5002 5
imp 5003 298
imp 5004 5
imp 5005 5
imp 2765 5006
imp 5007 5
imp 5008 5
all 5009
imp 5010 5
imp 5011 5
all 5012
imp 5013 5
imp 5014 329
imp 5015 5
imp 5016 5
imp 72 5017
imp 5018 5
imp 5019 5
all 5020
imp 5021 5
imp 5022 5
all 5023
imp 5024 5
imp 4699 5025
all 5026
imp 5027 5
imp 4972 5028
imp 5029 5
imp 5030 5
imp 28 5031
imp 5032 5
imp 5033 5
all 5034
imp 5035 5
imp 5036 5
all 5037
imp 5038 5
imp 2382 5006
imp 5040 5
imp 5041 5
all 5042
imp 5043 5
imp 5044 5
all 5045
imp 5046 5
imp 5047 329
imp 5048 5
imp 5049 5
imp 72 5050
imp 5051 5
imp 5052 5
all 5053
imp 5054 5
imp 5055 5
all 5056
imp 5057 5
imp 4699 5058
all 5059
imp 5060 5
imp 181 5061
imp 5062 5
imp 5063 5
imp 28 5064
imp 5065 5
imp 5066 5
all 5067
imp 5068 5
imp 5069 5
all 5070
imp 5071 5
= 31 168
imp 5073 5
all 5074
imp 5075 5
+ 173 29
= 19 5077
imp 5078 5
all 5079
imp 5080 5
imp 5081 5
imp 5076 5082
imp 5083 5
imp 4772 828
imp 5085 5
imp 5086 5
all 5087
imp 5088 5
imp 5089 5
all 5090
imp 5091 5
imp 5092 329
imp 5093 5
imp 5094 5
imp 72 5095
imp 5096 5
imp 5097 5
all 5098
imp 5099 5
imp 5100 5
all 5101
imp 5102 5
imp 4699 5103
all 5104
imp 5105 5
imp 5084 5106
imp 5107 5
imp 5108 5
imp 28 5109
imp 5110 5
imp 5111 5
all 5112
imp 5113 5
imp 5114 5
all 5115
imp 5116 5
= 237 168
imp 5118 5
all 5119
imp 5120 5
+ 173 0
= 19 5122
imp 5123 5
all 5124
imp 5125 5
imp 5126 5
imp 5121 5127
imp 5128 5
imp 4837 828
imp 5130 5
imp 5131 5
all 5132
imp 5133 5
imp 5134 5
all 5135
imp 5136 5
imp 5137 329
imp 5138 5
imp 5139 5
imp 72 5140
imp 5141 5
imp 5142 5
all 5143
imp 5144 5
imp 5145 5
all 5146
imp 5147 5
imp 4699 5148
all 5149
imp 5150 5
imp 5129 5151
imp 5152 5
imp 5153 5
imp 28 5154
imp 5155 5
imp 5156 5
all 5157
imp 5158 5
imp 5159 5
all 5160
imp 5161 5
+ 0 106
+ 12 73
* 80 3
+ 5164 5165
= 5163 5166
+ 19 562
+ 1 373
* 80 29
+ 5169 5170
= 5168 5171
imp 5172 1628
imp 5173 5
imp 5174 5
imp 5167 5175
imp 5176 5
imp 5177 5
all 5178
imp 5179 5
imp 5180 5
all 5181
imp 5182 5
imp 5183 5
all 5184
imp 5185 5
imp 5186 5
all 5187
imp 5188 5
imp 5162 5189
imp 5117 5190
imp 5072 5191
imp 5039 5192
imp 4960 5193
imp 4915 5194
imp 4870 5195
imp 4820 5196
imp 4682 5197
imp 4610 5198
all 5199
all 5200
all 5201
= 73 638
imp 5203 5
all 5204
imp 5205 5
= 2 122
imp 5207 5
all 5208
imp 5209 5
* 32 3484
s 5211
= 56 5212
imp 5213 5
all 5214
imp 5215 5
* 1 5212
+ 5217 19
= 4100 5218
imp 5219 5
all 5220
imp 5221 5
imp 5222 5
imp 5216 5223
imp 5224 5
imp 5225 301
imp 5226 5
imp 5227 5
all 5228
imp 5229 5
imp 5230 5
all 5231
imp 5232 5
imp 5233 329
imp 5234 5
imp 5235 5
imp 72 5236
imp 5237 5
imp 5238 5
all 5239
imp 5240 5
imp 5241 5
all 5242
imp 5243 5
imp 54 5244
all 5245
imp 5246 5
imp 47 5247
imp 5248 5
imp 5249 5
imp 28 5250
imp 5251 5
imp 5252 5
all 5253
imp 5254 5
imp 5255 5
all 5256
imp 5257 5
imp 366 4037
imp 5259 5
imp 5260 5
imp 28 5261
imp 5262 5
imp 5263 5
all 5264
imp 5265 5
imp 5266 5
all 5267
imp 5268 5
* 19 80
+ 1 5270
= 12 5271
imp 5269 5272
imp 5258 5273
imp 5210 5274
all 5275
all 5276
all 5277
= 1731 479
imp 5279 5
all 5280
imp 5281 5
+ 484 73
= 19 5283
imp 5284 5
all 5285
imp 5286 5
imp 5287 5
imp 5282 5288
imp 5289 5
= 49 122
imp 5291 5
all 5292
imp 5293 5
+ 1391 1
= 5295 50
imp 5296 5
all 5297
imp 5298 5
imp 5299 97
= 648 932
imp 5301 5
all 5302
imp 5303 5
= 654 1069
v n31
= 56 5306
imp 5307 5
all 5308
imp 5309 5
imp 5310 161
all 5311
all 5312
s 4100
* 5314 12
s 5315
= 165 5316
imp 5317 5
all 5318
imp 5319 5
* 1 5316
+ 5321 3
= 19 5322
imp 5323 5
all 5324
imp 5325 5
imp 5326 5
imp 5320 5327
imp 5328 5
imp 5329 5
imp 5313 5330
imp 5331 5
imp 5332 5
imp 121 5333
imp 5334 5
imp 5335 5
all 5336
imp 5337 5
imp 5338 5
all 5339
imp 5340 5
imp 5341 693
imp 5342 5
imp 5343 5
imp 5305 5344
imp 5345 5
imp 5346 5
all 5347
imp 5348 5
imp 5349 5
all 5350
imp 5351 5
imp 5352 5
all 5353
imp 5354 5
imp 5355 5
all 5356
imp 5357 5
imp 5304 5358
imp 5359 5
imp 5300 5360
imp 5361 5
imp 5362 727
imp 5363 5
imp 5364 5
all 5365
imp 5366 5
= 49 3384
imp 5368 5
all 5369
imp 5370 5
+ 3389 12
= 1069 5372
imp 5373 5
all 5374
imp 5375 5
imp 5376 5
imp 5371 5377
imp 5378 5
imp 5379 298
imp 5380 5
imp 5381 5
imp 5367 5382
imp 5383 5
imp 5384 5
all 5385
imp 5386 5
imp 5387 5
all 5388
imp 5389 5
imp 5390 329
imp 5391 5
imp 5392 5
imp 72 5393
imp 5394 5
imp 5395 5
all 5396
imp 5397 5
imp 5398 5
all 5399
imp 5400 5
imp 5294 5401
all 5402
imp 5403 5
imp 5290 5404
imp 5405 5
imp 5406 5
imp 28 5407
imp 5408 5
imp 5409 5
all 5410
imp 5411 5
imp 5412 5
all 5413
imp 5414 5
= 4683 479
imp 5416 5
all 5417
imp 5418 5
+ 484 373
= 19 5420
imp 5421 5
all 5422
imp 5423 5
imp 5424 5
imp 5419 5425
imp 5426 5
imp 5362 867
imp 5428 5
imp 5429 5
all 5430
imp 5431 5
imp 5432 5382
imp 5433 5
imp 5434 5
all 5435
imp 5436 5
imp 5437 5
all 5438
imp 5439 5
imp 5440 329
imp 5441 5
imp 5442 5
imp 72 5443
imp 5444 5
imp 5445 5
all 5446
imp 5447 5
imp 5448 5
all 5449
imp 5450 5
imp 5294 5451
all 5452
imp 5453 5
imp 5427 5454
imp 5455 5
imp 5456 5
imp 28 5457
imp 5458 5
imp 5459 5
all 5460
imp 5461 5
imp 5462 5
all 5463
imp 5464 5
= 4069 479
imp 5466 5
all 5467
imp 5468 5
+ 484 106
= 19 5470
imp 5471 5
all 5472
imp 5473 5
imp 5474 5
imp 5469 5475
imp 5476 5
imp 5367 4176
imp 5478 5
imp 5479 5
all 5480
imp 5481 5
imp 5482 5
all 5483
imp 5484 5
imp 5485 329
imp 5486 5
imp 5487 5
imp 72 5488
imp 5489 5
imp 5490 5
all 5491
imp 5492 5
imp 5493 5
all 5494
imp 5495 5
imp 5294 5496
all 5497
imp 5498 5
imp 5477 5499
imp 5500 5
imp 5501 5
imp 28 5502
imp 5503 5
imp 5504 5
all 5505
imp 5506 5
imp 5507 5
all 5508
imp 5509 5
= 1301 479
imp 5511 5
all 5512
imp 5513 5
+ 484 437
= 19 5515
imp 5516 5
all 5517
imp 5518 5
imp 5519 5
imp 5514 5520
imp 5521 5
imp 5432 4176
imp 5523 5
imp 5524 5
all 5525
imp 5526 5
imp 5527 5
all 5528
imp 5529 5
imp 5530 329
imp 5531 5
imp 5532 5
imp 72 5533
imp 5534 5
imp 5535 5
all 5536
imp 5537 5
imp 5538 5
all 5539
imp 5540 5
imp 5294 5541
all 5542
imp 5543 5
imp 5522 5544
imp 5545 5
imp 5546 5
imp 28 5547
imp 5548 5
imp 5549 5
all 5550
imp 5551 5
imp 5552 5
all 5553
imp 5554 5
= 1347 479
imp 5556 5
all 5557
imp 5558 5
+ 484 50
= 19 5560
imp 5561 5
all 5562
imp 5563 5
imp 5564 5
imp 5559 5565
imp 5566 5
= 4700 3
imp 5568 5
all 5569
imp 5570 5
imp 5571 97
= 99 989
imp 5573 5
all 5574
imp 5575 5
= 105 1383
imp 4746 275
imp 5578 5
imp 5579 5
imp 5577 5580
imp 5581 5
imp 5582 5
all 5583
imp 5584 5
imp 5585 5
all 5586
imp 5587 5
imp 5588 5
all 5589
imp 5590 5
imp 5591 5
all 5592
imp 5593 5
imp 5576 5594
imp 5595 5
imp 5572 5596
imp 5597 5
imp 5598 298
imp 5599 5
imp 5600 5
imp 3397 5601
imp 5602 5
imp 5603 5
all 5604
imp 5605 5
imp 5606 5
all 5607
imp 5608 5
imp 5609 329
imp 5610 5
imp 5611 5
imp 72 5612
imp 5613 5
imp 5614 5
all 5615
imp 5616 5
imp 5617 5
all 5618
imp 5619 5
imp 5294 5620
all 5621
imp 5622 5
imp 5567 5623
imp 5624 5
imp 5625 5
imp 28 5626
imp 5627 5
imp 5628 5
all 5629
imp 5630 5
imp 5631 5
all 5632
imp 5633 5
imp 948 5601
imp 5635 5
imp 5636 5
all 5637
imp 5638 5
imp 5639 5
all 5640
imp 5641 5
imp 5642 329
imp 5643 5
imp 5644 5
imp 72 5645
imp 5646 5
imp 5647 5
all 5648
imp 5649 5
imp 5650 5
all 5651
imp 5652 5
imp 5294 5653
all 5654
imp 5655 5
imp 492 5656
imp 5657 5
imp 5658 5
imp 28 5659
imp 5660 5
imp 5661 5
all 5662
imp 5663 5
imp 5664 5
all 5665
imp 5666 5
= 31 479
imp 5668 5
all 5669
imp 5670 5
+ 484 29
= 19 5672
imp 5673 5
all 5674
imp 5675 5
imp 5676 5
imp 5671 5677
imp 5678 5
imp 5367 828
imp 5680 5
imp 5681 5
all 5682
imp 5683 5
imp 5684 5
all 5685
imp 5686 5
imp 5687 329
imp 5688 5
imp 5689 5
imp 72 5690
imp 5691 5
imp 5692 5
all 5693
imp 5694 5
imp 5695 5
all 5696
imp 5697 5
imp 5294 5698
all 5699
imp 5700 5
imp 5679 5701
imp 5702 5
imp 5703 5
imp 28 5704
imp 5705 5
imp 5706 5
all 5707
imp 5708 5
imp 5709 5
all 5710
imp 5711 5
= 237 479
imp 5713 5
all 5714
imp 5715 5
+ 484 0
= 19 5717
imp 5718 5
all 5719
imp 5720 5
imp 5721 5
imp 5716 5722
imp 5723 5
imp 5432 828
imp 5725 5
imp 5726 5
all 5727
imp 5728 5
imp 5729 5
all 5730
imp 5731 5
imp 5732 329
imp 5733 5
imp 5734 5
imp 72 5735
imp 5736 5
imp 5737 5
all 5738
imp 5739 5
imp 5740 5
all 5741
imp 5742 5
imp 5294 5743
all 5744
imp 5745 5
imp 5724 5746
imp 5747 5
imp 5748 5
imp 28 5749
imp 5750 5
imp 5751 5
all 5752
imp 5753 5
imp 5754 5
all 5755
imp 5756 5
+ 0 373
+ 12 80
* 476 3
+ 5759 5760
= 5758 5761
+ 1 73
* 476 29
+ 5763 5764
= 1616 5765
imp 5766 1628
imp 5767 5
imp 5768 5
imp 5762 5769
imp 5770 5
imp 5771 5
all 5772
imp 5773 5
imp 5774 5
all 5775
imp 5776 5
imp 5777 5
all 5778
imp 5779 5
imp 5780 5
all 5781
imp 5782 5
imp 5757 5783
imp 5712 5784
imp 5667 5785
imp 5634 5786
imp 5555 5787
imp 5510 5788
imp 5465 5789
imp 5415 5790
imp 5278 5791
imp 5206 5792
all 5793
all 5794
all 5795
all 5796
= 80 638
imp 5798 5
all 5799
imp 5800 5
= 2 468
imp 5802 5
all 5803
imp 5804 5
* 32 4100
s 5806
= 56 5807
imp 5808 5
all 5809
imp 5810 5
* 1 5807
+ 5812 19
= 4711 5813
imp 5814 5
all 5815
imp 5816 5
imp 5817 5
imp 5811 5818
imp 5819 5
imp 5820 301
imp 5821 5
imp 5822 5
all 5823
imp 5824 5
imp 5825 5
all 5826
imp 5827 5
imp 5828 329
imp 5829 5
imp 5830 5
imp 72 5831
imp 5832 5
imp 5833 5
all 5834
imp 5835 5
imp 5836 5
all 5837
imp 5838 5
imp 54 5839
all 5840
imp 5841 5
imp 47 5842
imp 5843 5
imp 5844 5
imp 28 5845
imp 5846 5
imp 5847 5
all 5848
imp 5849 5
imp 5850 5
all 5851
imp 5852 5
imp 366 4651
imp 5854 5
imp 5855 5
imp 28 5856
imp 5857 5
imp 5858 5
all 5859
imp 5860 5
imp 5861 5
all 5862
imp 5863 5
* 19 476
+ 1 5865
= 12 5866
imp 5864 5867
imp 5853 5868
imp 5805 5869
all 5870
all 5871
all 5872
* 1057 12
s 5874
= 2097 5875
imp 5876 5
all 5877
imp 5878 5
* 1 5875
+ 5880 80
= 19 5881
imp 5882 5
all 5883
imp 5884 5
imp 5885 5
imp 5879 5886
imp 5887 5
= 49 468
imp 5889 5
all 5890
imp 5891 5
+ 1077 1
= 5893 50
imp 5894 5
all 5895
imp 5896 5
imp 5897 97
= 648 939
imp 5899 5
all 5900
imp 5901 5
= 654 2851
v n32
= 56 5904
imp 5905 5
all 5906
imp 5907 5
imp 5908 161
all 5909
all 5910
s 4711
* 5912 12
s 5913
= 165 5914
imp 5915 5
all 5916
imp 5917 5
* 1 5914
+ 5919 3
= 19 5920
imp 5921 5
all 5922
imp 5923 5
imp 5924 5
imp 5918 5925
imp 5926 5
imp 5927 5
imp 5911 5928
imp 5929 5
imp 5930 5
imp 121 5931
imp 5932 5
imp 5933 5
all 5934
imp 5935 5
imp 5936 5
all 5937
imp 5938 5
imp 5939 693
imp 5940 5
imp 5941 5
imp 5903 5942
imp 5943 5
imp 5944 5
all 5945
imp 5946 5
imp 5947 5
all 5948
imp 5949 5
imp 5950 5
all 5951
imp 5952 5
imp 5953 5
all 5954
imp 5955 5
imp 5902 5956
imp 5957 5
imp 5898 5958
imp 5959 5
imp 5960 727
imp 5961 5
imp 5962 5
all 5963
imp 5964 5
= 49 4002
imp 5966 5
all 5967
imp 5968 5
+ 4007 12
= 2851 5970
imp 5971 5
all 5972
imp 5973 5
imp 5974 5
imp 5969 5975
imp 5976 5
imp 5977 298
imp 5978 5
imp 5979 5
imp 5965 5980
imp 5981 5
imp 5982 5
all 5983
imp 5984 5
imp 5985 5
all 5986
imp 5987 5
imp 5988 329
imp 5989 5
imp 5990 5
imp 72 5991
imp 5992 5
imp 5993 5
all 5994
imp 5995 5
imp 5996 5
all 5997
imp 5998 5
imp 5892 5999
all 6000
imp 6001 5
imp 5888 6002
imp 6003 5
imp 6004 5
imp 28 6005
imp 6006 5
imp 6007 5
all 6008
imp 6009 5
imp 6010 5
all 6011
imp 6012 5
= 1731 5875
imp 6014 5
all 6015
imp 6016 5
+ 5880 73
= 19 6018
imp 6019 5
all 6020
imp 6021 5
imp 6022 5
imp 6017 6023
imp 6024 5
imp 5960 867
imp 6026 5
imp 6027 5
all 6028
imp 6029 5
imp 6030 5980
imp 6031 5
imp 6032 5
all 6033
imp 6034 5
imp 6035 5
all 6036
imp 6037 5
imp 6038 329
imp 6039 5
imp 6040 5
imp 72 6041
imp 6042 5
imp 6043 5
all 6044
imp 6045 5
imp 6046 5
all 6047
imp 6048 5
imp 5892 6049
all 6050
imp 6051 5
imp 6025 6052
imp 6053 5
imp 6054 5
imp 28 6055
imp 6056 5
imp 6057 5
all 6058
imp 6059 5
imp 6060 5
all 6061
imp 6062 5
= 1236 5875
imp 6064 5
all 6065
imp 6066 5
+ 5880 104
= 19 6068
imp 6069 5
all 6070
imp 6071 5
imp 6072 5
imp 6067 6073
imp 6074 5
imp 5965 4787
imp 6076 5
imp 6077 5
all 6078
imp 6079 5
imp 6080 5
all 6081
imp 6082 5
imp 6083 329
imp 6084 5
imp 6085 5
imp 72 6086
imp 6087 5
imp 6088 5
all 6089
imp 6090 5
imp 6091 5
all 6092
imp 6093 5
imp 5892 6094
all 6095
imp 6096 5
imp 6075 6097
imp 6098 5
imp 6099 5
imp 28 6100
imp 6101 5
imp 6102 5
all 6103
imp 6104 5
imp 6105 5
all 6106
imp 6107 5
= 1301 5875
imp 6109 5
all 6110
imp 6111 5
+ 5880 437
= 19 6113
imp 6114 5
all 6115
imp 6116 5
imp 6117 5
imp 6112 6118
imp 6119 5
imp 6030 4787
imp 6121 5
imp 6122 5
all 6123
imp 6124 5
imp 6125 5
all 6126
imp 6127 5
imp 6128 329
imp 6129 5
imp 6130 5
imp 72 6131
imp 6132 5
imp 6133 5
all 6134
imp 6135 5
imp 6136 5
all 6137
imp 6138 5
imp 5892 6139
all 6140
imp 6141 5
imp 6120 6142
imp 6143 5
imp 6144 5
imp 28 6145
imp 6146 5
imp 6147 5
all 6148
imp 6149 5
imp 6150 5
all 6151
imp 6152 5
= 1347 5875
imp 6154 5
all 6155
imp 6156 5
+ 5880 50
= 19 6158
imp 6159 5
all 6160
imp 6161 5
imp 6162 5
imp 6157 6163
imp 6164 5
= 5295 3
imp 6166 5
all 6167
imp 6168 5
imp 6169 97
= 99 932
imp 6171 5
all 6172
imp 6173 5
= 105 1069
imp 5341 275
imp 6176 5
imp 6177 5
imp 6175 6178
imp 6179 5
imp 6180 5
all 6181
imp 6182 5
imp 6183 5
all 6184
imp 6185 5
imp 6186 5
all 6187
imp 6188 5
imp 6189 5
all 6190
imp 6191 5
imp 6174 6192
imp 6193 5
imp 6170 6194
imp 6195 5
imp 6196 298
imp 6197 5
imp 6198 5
imp 4015 6199
imp 6200 5
imp 6201 5
all 6202
imp 6203 5
imp 6204 5
all 6205
imp 6206 5
imp 6207 329
imp 6208 5
imp 6209 5
imp 72 6210
imp 6211 5
imp 6212 5
all 6213
imp 6214 5
imp 6215 5
all 6216
imp 6217 5
imp 5892 6218
all 6219
imp 6220 5
imp 6165 6221
imp 6222 5
imp 6223 5
imp 28 6224
imp 6225 5
imp 6226 5
all 6227
imp 6228 5
imp 6229 5
all 6230
imp 6231 5
= 165 5875
imp 6233 5
all 6234
imp 6235 5
+ 5880 3
= 19 6237
imp 6238 5
all 6239
imp 6240 5
imp 6241 5
imp 6236 6242
imp 6243 5
imp 2765 6199
imp 6245 5
imp 6246 5
all 6247
imp 6248 5
imp 6249 5
all 6250
imp 6251 5
imp 6252 329
imp 6253 5
imp 6254 5
imp 72 6255
imp 6256 5
imp 6257 5
all 6258
imp 6259 5
imp 6260 5
all 6261
imp 6262 5
imp 5892 6263
all 6264
imp 6265 5
imp 6244 6266
imp 6267 5
imp 6268 5
imp 28 6269
imp 6270 5
imp 6271 5
all 6272
imp 6273 5
imp 6274 5
all 6275
imp 6276 5
= 31 5875
imp 6278 5
all 6279
imp 6280 5
+ 5880 29
= 19 6282
imp 6283 5
all 6284
imp 6285 5
imp 6286 5
imp 6281 6287
imp 6288 5
imp 5965 828
imp 6290 5
imp 6291 5
all 6292
imp 6293 5
imp 6294 5
all 6295
imp 6296 5
imp 6297 329
imp 6298 5
imp 6299 5
imp 72 6300
imp 6301 5
imp 6302 5
all 6303
imp 6304 5
imp 6305 5
all 6306
imp 6307 5
imp 5892 6308
all 6309
imp 6310 5
imp 6289 6311
imp 6312 5
imp 6313 5
imp 28 6314
imp 6315 5
imp 6316 5
all 6317
imp 6318 5
imp 6319 5
all 6320
imp 6321 5
= 237 5875
imp 6323 5
all 6324
imp 6325 5
+ 5880 0
= 19 6327
imp 6328 5
all 6329
imp 6330 5
imp 6331 5
imp 6326 6332
imp 6333 5
imp 6030 828
imp 6335 5
imp 6336 5
all 6337
imp 6338 5
imp 6339 5
all 6340
imp 6341 5
imp 6342 329
imp 6343 5
imp 6344 5
imp 72 6345
imp 6346 5
imp 6347 5
all 6348
imp 6349 5
imp 6350 5
all 6351
imp 6352 5
imp 5892 6353
all 6354
imp 6355 5
imp 6334 6356
imp 6357 5
imp 6358 5
imp 28 6359
imp 6360 5
imp 6361 5
all 6362
imp 6363 5
imp 6364 5
all 6365
imp 6366 5
+ 12 476
* 122 3
+ 6368 6369
= 1611 6370
+ 1 80
* 122 29
+ 6372 6373
= 1616 6374
imp 6375 1628
imp 6376 5
imp 6377 5
imp 6371 6378
imp 6379 5
imp 6380 5
all 6381
imp 6382 5
imp 6383 5
all 6384
imp 6385 5
imp 6386 5
all 6387
imp 6388 5
imp 6389 5
all 6390
imp 6391 5
imp 6367 6392
imp 6322 6393
imp 6277 6394
imp 6232 6395
imp 6153 6396
imp 6108 6397
imp 6063 6398
imp 6013 6399
imp 5873 6400
imp 5801 6401
all 6402
all 6403
all 6404
all 6405
all 6406
= 476 638
imp 6408 5
all 6409
imp 6410 5
= 2 1131
imp 6412 5
all 6413
imp 6414 5
* 32 4711
s 6416
= 56 6417
imp 6418 5
all 6419
imp 6420 5
* 1 6417
+ 6422 19
= 5306 6423
imp 6424 5
all 6425
imp 6426 5
imp 6427 5
imp 6421 6428
imp 6429 5
imp 6430 301
imp 6431 5
imp 6432 5
all 6433
imp 6434 5
imp 6435 5
all 6436
imp 6437 5
imp 6438 329
imp 6439 5
imp 6440 5
imp 72 6441
imp 6442 5
imp 6443 5
all 6444
imp 6445 5
imp 6446 5
all 6447
imp 6448 5
imp 54 6449
all 6450
imp 6451 5
imp 47 6452
imp 6453 5
imp 6454 5
imp 28 6455
imp 6456 5
imp 6457 5
all 6458
imp 6459 5
imp 6460 5
all 6461
imp 6462 5
imp 366 5247
imp 6464 5
imp 6465 5
imp 28 6466
imp 6467 5
imp 6468 5
all 6469
imp 6470 5
imp 6471 5
all 6472
imp 6473 5
* 19 122
+ 1 6475
= 12 6476
imp 6474 6477
imp 6463 6478
imp 6415 6479
all 6480
all 6481
all 6482
* 2839 12
s 6484
= 1372 6485
imp 6486 5
all 6487
imp 6488 5
* 1 6485
+ 6490 476
= 19 6491
imp 6492 5
all 6493
imp 6494 5
imp 6495 5
imp 6489 6496
imp 6497 5
= 49 1131
imp 6499 5
all 6500
imp 6501 5
+ 2859 1
= 6503 50
imp 6504 5
all 6505
imp 6506 5
imp 6507 97
= 648 1383
imp 6509 5
all 6510
imp 6511 5
= 654 3484
v n33
= 56 6514
imp 6515 5
all 6516
imp 6517 5
imp 6518 161
all 6519
all 6520
s 5306
* 6522 12
s 6523
= 165 6524
imp 6525 5
all 6526
imp 6527 5
* 1 6524
+ 6529 3
= 19 6530
imp 6531 5
all 6532
imp 6533 5
imp 6534 5
imp 6528 6535
imp 6536 5
imp 6537 5
imp 6521 6538
imp 6539 5
imp 6540 5
imp 121 6541
imp 6542 5
imp 6543 5
all 6544
imp 6545 5
imp 6546 5
all 6547
imp 6548 5
imp 6549 693
imp 6550 5
imp 6551 5
imp 6513 6552
imp 6553 5
imp 6554 5
all 6555
imp 6556 5
imp 6557 5
all 6558
imp 6559 5
imp 6560 5
all 6561
imp 6562 5
imp 6563 5
all 6564
imp 6565 5
imp 6512 6566
imp 6567 5
imp 6508 6568
imp 6569 5
imp 6570 727
imp 6571 5
imp 6572 5
all 6573
imp 6574 5
= 49 4616
imp 6576 5
all 6577
imp 6578 5
+ 4621 12
= 3484 6580
imp 6581 5
all 6582
imp 6583 5
imp 6584 5
imp 6579 6585
imp 6586 5
imp 6587 298
imp 6588 5
imp 6589 5
imp 6575 6590
imp 6591 5
imp 6592 5
all 6593
imp 6594 5
imp 6595 5
all 6596
imp 6597 5
imp 6598 329
imp 6599 5
imp 6600 5
imp 72 6601
imp 6602 5
imp 6603 5
all 6604
imp 6605 5
imp 6606 5
all 6607
imp 6608 5
imp 6502 6609
all 6610
imp 6611 5
imp 6498 6612
imp 6613 5
imp 6614 5
imp 28 6615
imp 6616 5
imp 6617 5
all 6618
imp 6619 5
imp 6620 5
all 6621
imp 6622 5
= 1184 6485
imp 6624 5
all 6625
imp 6626 5
+ 6490 653
= 19 6628
imp 6629 5
all 6630
imp 6631 5
imp 6632 5
imp 6627 6633
imp 6634 5
imp 6570 867
imp 6636 5
imp 6637 5
all 6638
imp 6639 5
imp 6640 6590
imp 6641 5
imp 6642 5
all 6643
imp 6644 5
imp 6645 5
all 6646
imp 6647 5
imp 6648 329
imp 6649 5
imp 6650 5
imp 72 6651
imp 6652 5
imp 6653 5
all 6654
imp 6655 5
imp 6656 5
all 6657
imp 6658 5
imp 6502 6659
all 6660
imp 6661 5
imp 6635 6662
imp 6663 5
imp 6664 5
imp 28 6665
imp 6666 5
imp 6667 5
all 6668
imp 6669 5
imp 6670 5
all 6671
imp 6672 5
= 1236 6485
imp 6674 5
all 6675
imp 6676 5
+ 6490 104
= 19 6678
imp 6679 5
all 6680
imp 6681 5
imp 6682 5
imp 6677 6683
imp 6684 5
imp 6575 5382
imp 6686 5
imp 6687 5
all 6688
imp 6689 5
imp 6690 5
all 6691
imp 6692 5
imp 6693 329
imp 6694 5
imp 6695 5
imp 72 6696
imp 6697 5
imp 6698 5
all 6699
imp 6700 5
imp 6701 5
all 6702
imp 6703 5
imp 6502 6704
all 6705
imp 6706 5
imp 6685 6707
imp 6708 5
imp 6709 5
imp 28 6710
imp 6711 5
imp 6712 5
all 6713
imp 6714 5
imp 6715 5
all 6716
imp 6717 5
= 1301 6485
imp 6719 5
all 6720
imp 6721 5
+ 6490 437
= 19 6723
imp 6724 5
all 6725
imp 6726 5
imp 6727 5
imp 6722 6728
imp 6729 5
imp 6640 5382
imp 6731 5
imp 6732 5
all 6733
imp 6734 5
imp 6735 5
all 6736
imp 6737 5
imp 6738 329
imp 6739 5
imp 6740 5
imp 72 6741
imp 6742 5
imp 6743 5
all 6744
imp 6745 5
imp 6746 5
all 6747
imp 6748 5
imp 6502 6749
all 6750
imp 6751 5
imp 6730 6752
imp 6753 5
imp 6754 5
imp 28 6755
imp 6756 5
imp 6757 5
all 6758
imp 6759 5
imp 6760 5
all 6761
imp 6762 5
= 1347 6485
imp 6764 5
all 6765
imp 6766 5
+ 6490 50
= 19 6768
imp 6769 5
all 6770
imp 6771 5
imp 6772 5
imp 6767 6773
imp 6774 5
= 5893 3
imp 6776 5
all 6777
imp 6778 5
imp 6779 97
= 99 939
imp 6781 5
all 6782
imp 6783 5
= 105 2851
imp 5939 275
imp 6786 5
imp 6787 5
imp 6785 6788
imp 6789 5
imp 6790 5
all 6791
imp 6792 5
imp 6793 5
all 6794
imp 6795 5
imp 6796 5
all 6797
imp 6798 5
imp 6799 5
all 6800
imp 6801 5
imp 6784 6802
imp 6803 5
imp 6780 6804
imp 6805 5
imp 6806 298
imp 6807 5
imp 6808 5
imp 4629 6809
imp 6810 5
imp 6811 5
all 6812
imp 6813 5
imp 6814 5
all 6815
imp 6816 5
imp 6817 329
imp 6818 5
imp 6819 5
imp 72 6820
imp 6821 5
imp 6822 5
all 6823
imp 6824 5
imp 6825 5
all 6826
imp 6827 5
imp 6502 6828
all 6829
imp 6830 5
imp 6775 6831
imp 6832 5
imp 6833 5
imp 28 6834
imp 6835 5
imp 6836 5
all 6837
imp 6838 5
imp 6839 5
all 6840
imp 6841 5
= 165 6485
imp 6843 5
all 6844
imp 6845 5
+ 6490 3
= 19 6847
imp 6848 5
all 6849
imp 6850 5
imp 6851 5
imp 6846 6852
imp 6853 5
imp 3397 6809
imp 6855 5
imp 6856 5
all 6857
imp 6858 5
imp 6859 5
all 6860
imp 6861 5
imp 6862 329
imp 6863 5
imp 6864 5
imp 72 6865
imp 6866 5
imp 6867 5
all 6868
imp 6869 5
imp 6870 5
all 6871
imp 6872 5
imp 6502 6873
all 6874
imp 6875 5
imp 6854 6876
imp 6877 5
imp 6878 5
imp 28 6879
imp 6880 5
imp 6881 5
all 6882
imp 6883 5
imp 6884 5
all 6885
imp 6886 5
= 31 6485
imp 6888 5
all 6889
imp 6890 5
+ 6490 29
= 19 6892
imp 6893 5
all 6894
imp 6895 5
imp 6896 5
imp 6891 6897
imp 6898 5
imp 6575 828
imp 6900 5
imp 6901 5
all 6902
imp 6903 5
imp 6904 5
all 6905
imp 6906 5
imp 6907 329
imp 6908 5
imp 6909 5
imp 72 6910
imp 6911 5
imp 6912 5
all 6913
imp 6914 5
imp 6915 5
all 6916
imp 6917 5
imp 6502 6918
all 6919
imp 6920 5
imp 6899 6921
imp 6922 5
imp 6923 5
imp 28 6924
imp 6925 5
imp 6926 5
all 6927
imp 6928 5
imp 6929 5
all 6930
imp 6931 5
= 237 6485
imp 6933 5
all 6934
imp 6935 5
+ 6490 0
= 19 6937
imp 6938 5
all 6939
imp 6940 5
imp 6941 5
imp 6936 6942
imp 6943 5
imp 6640 828
imp 6945 5
imp 6946 5
all 6947
imp 6948 5
imp 6949 5
all 6950
imp 6951 5
imp 6952 329
imp 6953 5
imp 6954 5
imp 72 6955
imp 6956 5
imp 6957 5
all 6958
imp 6959 5
imp 6960 5
all 6961
imp 6962 5
imp 6502 6963
all 6964
imp 6965 5
imp 6944 6966
imp 6967 5
imp 6968 5
imp 28 6969
imp 6970 5
imp 6971 5
all 6972
imp 6973 5
imp 6974 5
all 6975
imp 6976 5
+ 12 122
* 468 3
+ 6978 6979
= 1611 6980
* 468 29
+ 1617 6982
= 1616 6983
imp 6984 1628
imp 6985 5
imp 6986 5
imp 6981 6987
imp 6988 5
imp 6989 5
all 6990
imp 6991 5
imp 6992 5
all 6993
imp 6994 5
imp 6995 5
all 6996
imp 6997 5
imp 6998 5
all 6999
imp 7000 5
imp 6977 7001
imp 6932 7002
imp 6887 7003
imp 6842 7004
imp 6763 7005
imp 6718 7006
imp 6673 7007
imp 6623 7008
imp 6483 7009
imp 6411 7010
all 7011
all 7012
all 7013
all 7014
all 7015
all 7016
= 122 638
imp 7018 5
all 7019
imp 7020 5
= 2 982
imp 7022 5
all 7023
imp 7024 5
* 32 5306
s 7026
= 56 7027
imp 7028 5
all 7029
imp 7030 5
* 1 7027
+ 7032 19
= 5904 7033
imp 7034 5
all 7035
imp 7036 5
imp 7037 5
imp 7031 7038
imp 7039 5
imp 7040 301
imp 7041 5
imp 7042 5
all 7043
imp 7044 5
imp 7045 5
all 7046
imp 7047 5
imp 7048 329
imp 7049 5
imp 7050 5
imp 72 7051
imp 7052 5
imp 7053 5
all 7054
imp 7055 5
imp 7056 5
all 7057
imp 7058 5
imp 54 7059
all 7060
imp 7061 5
imp 47 7062
imp 7063 5
imp 7064 5
imp 28 7065
imp 7066 5
imp 7067 5
all 7068
imp 7069 5
imp 7070 5
all 7071
imp 7072 5
imp 366 5842
imp 7074 5
imp 7075 5
imp 28 7076
imp 7077 5
imp 7078 5
all 7079
imp 7080 5
imp 7081 5
all 7082
imp 7083 5
* 19 468
+ 1 7085
= 12 7086
imp 7084 7087
imp 7073 7088
imp 7025 7089
all 7090
all 7091
all 7092
* 3472 12
s 7094
= 92 7095
imp 7096 5
all 7097
imp 7098 5
* 1 7095
+ 7100 90
= 19 7101
imp 7102 5
all 7103
imp 7104 5
imp 7105 5
imp 7099 7106
imp 7107 5
= 49 982
imp 7109 5
all 7110
imp 7111 5
+ 3492 1
= 7113 50
imp 7114 5
all 7115
imp 7116 5
imp 7117 97
= 648 1069
imp 7119 5
all 7120
imp 7121 5
= 654 4100
v n34
= 56 7124
imp 7125 5
all 7126
imp 7127 5
imp 7128 161
all 7129
all 7130
s 5904
* 7132 12
s 7133
= 165 7134
imp 7135 5
all 7136
imp 7137 5
* 1 7134
+ 7139 3
= 19 7140
imp 7141 5
all 7142
imp 7143 5
imp 7144 5
imp 7138 7145
imp 7146 5
imp 7147 5
imp 7131 7148
imp 7149 5
imp 7150 5
imp 121 7151
imp 7152 5
imp 7153 5
all 7154
imp 7155 5
imp 7156 5
all 7157
imp 7158 5
imp 7159 693
imp 7160 5
imp 7161 5
imp 7123 7162
imp 7163 5
imp 7164 5
all 7165
imp 7166 5
imp 7167 5
all 7168
imp 7169 5
imp 7170 5
all 7171
imp 7172 5
imp 7173 5
all 7174
imp 7175 5
imp 7122 7176
imp 7177 5
imp 7118 7178
imp 7179 5
imp 7180 727
imp 7181 5
imp 7182 5
all 7183
imp 7184 5
= 49 5212
imp 7186 5
all 7187
imp 7188 5
+ 5217 12
= 4100 7190
imp 7191 5
all 7192
imp 7193 5
imp 7194 5
imp 7189 7195
imp 7196 5
imp 7197 298
imp 7198 5
imp 7199 5
imp 7185 7200
imp 7201 5
imp 7202 5
all 7203
imp 7204 5
imp 7205 5
all 7206
imp 7207 5
imp 7208 329
imp 7209 5
imp 7210 5
imp 72 7211
imp 7212 5
imp 7213 5
all 7214
imp 7215 5
imp 7216 5
all 7217
imp 7218 5
imp 7112 7219
all 7220
imp 7221 5
imp 7108 7222
imp 7223 5
imp 7224 5
imp 28 7225
imp 7226 5
imp 7227 5
all 7228
imp 7229 5
imp 7230 5
all 7231
imp 7232 5
= 1184 7095
imp 7234 5
all 7235
imp 7236 5
+ 7100 653
= 19 7238
imp 7239 5
all 7240
imp 7241 5
imp 7242 5
imp 7237 7243
imp 7244 5
imp 7180 867
imp 7246 5
imp 7247 5
all 7248
imp 7249 5
imp 7250 7200
imp 7251 5
imp 7252 5
all 7253
imp 7254 5
imp 7255 5
all 7256
imp 7257 5
imp 7258 329
imp 7259 5
imp 7260 5
imp 72 7261
imp 7262 5
imp 7263 5
all 7264
imp 7265 5
imp 7266 5
all 7267
imp 7268 5
imp 7112 7269
all 7270
imp 7271 5
imp 7245 7272
imp 7273 5
imp 7274 5
imp 28 7275
imp 7276 5
imp 7277 5
all 7278
imp 7279 5
imp 7280 5
all 7281
imp 7282 5
= 1236 7095
imp 7284 5
all 7285
imp 7286 5
+ 7100 104
= 19 7288
imp 7289 5
all 7290
imp 7291 5
imp 7292 5
imp 7287 7293
imp 7294 5
imp 7185 5980
imp 7296 5
imp 7297 5
all 7298
imp 7299 5
imp 7300 5
all 7301
imp 7302 5
imp 7303 329
imp 7304 5
imp 7305 5
imp 72 7306
imp 7307 5
imp 7308 5
all 7309
imp 7310 5
imp 7311 5
all 7312
imp 7313 5
imp 7112 7314
all 7315
imp 7316 5
imp 7295 7317
imp 7318 5
imp 7319 5
imp 28 7320
imp 7321 5
imp 7322 5
all 7323
imp 7324 5
imp 7325 5
all 7326
imp 7327 5
= 1301 7095
imp 7329 5
all 7330
imp 7331 5
+ 7100 437
= 19 7333
imp 7334 5
all 7335
imp 7336 5
imp 7337 5
imp 7332 7338
imp 7339 5
imp 7250 5980
imp 7341 5
imp 7342 5
all 7343
imp 7344 5
imp 7345 5
all 7346
imp 7347 5
imp 7348 329
imp 7349 5
imp 7350 5
imp 72 7351
imp 7352 5
imp 7353 5
all 7354
imp 7355 5
imp 7356 5
all 7357
imp 7358 5
imp 7112 7359
all 7360
imp 7361 5
imp 7340 7362
imp 7363 5
imp 7364 5
imp 28 7365
imp 7366 5
imp 7367 5
all 7368
imp 7369 5
imp 7370 5
all 7371
imp 7372 5
= 1347 7095
imp 7374 5
all 7375
imp 7376 5
+ 7100 50
= 19 7378
imp 7379 5
all 7380
imp 7381 5
imp 7382 5
imp 7377 7383
imp 7384 5
= 6503 3
imp 7386 5
all 7387
imp 7388 5
imp 7389 97
= 99 1383
imp 7391 5
all 7392
imp 7393 5
= 105 3484
imp 6549 275
imp 7396 5
imp 7397 5
imp 7395 7398
imp 7399 5
imp 7400 5
all 7401
imp 7402 5
imp 7403 5
all 7404
imp 7405 5
imp 7406 5
all 7407
imp 7408 5
imp 7409 5
all 7410
imp 7411 5
imp 7394 7412
imp 7413 5
imp 7390 7414
imp 7415 5
imp 7416 298
imp 7417 5
imp 7418 5
imp 5225 7419
imp 7420 5
imp 7421 5
all 7422
imp 7423 5
imp 7424 5
all 7425
imp 7426 5
imp 7427 329
imp 7428 5
imp 7429 5
imp 72 7430
imp 7431 5
imp 7432 5
all 7433
imp 7434 5
imp 7435 5
all 7436
imp 7437 5
imp 7112 7438
all 7439
imp 7440 5
imp 7385 7441
imp 7442 5
imp 7443 5
imp 28 7444
imp 7445 5
imp 7446 5
all 7447
imp 7448 5
imp 7449 5
all 7450
imp 7451 5
= 165 7095
imp 7453 5
all 7454
imp 7455 5
+ 7100 3
= 19 7457
imp 7458 5
all 7459
imp 7460 5
imp 7461 5
imp 7456 7462
imp 7463 5
imp 4015 7419
imp 7465 5
imp 7466 5
all 7467
imp 7468 5
imp 7469 5
all 7470
imp 7471 5
imp 7472 329
imp 7473 5
imp 7474 5
imp 72 7475
imp 7476 5
imp 7477 5
all 7478
imp 7479 5
imp 7480 5
all 7481
imp 7482 5
imp 7112 7483
all 7484
imp 7485 5
imp 7464 7486
imp 7487 5
imp 7488 5
imp 28 7489
imp 7490 5
imp 7491 5
all 7492
imp 7493 5
imp 7494 5
all 7495
imp 7496 5
= 31 7095
imp 7498 5
all 7499
imp 7500 5
+ 7100 29
= 19 7502
imp 7503 5
all 7504
imp 7505 5
imp 7506 5
imp 7501 7507
imp 7508 5
imp 7185 828
imp 7510 5
imp 7511 5
all 7512
imp 7513 5
imp 7514 5
all 7515
imp 7516 5
imp 7517 329
imp 7518 5
imp 7519 5
imp 72 7520
imp 7521 5
imp 7522 5
all 7523
imp 7524 5
imp 7525 5
all 7526
imp 7527 5
imp 7112 7528
all 7529
imp 7530 5
imp 7509 7531
imp 7532 5
imp 7533 5
imp 28 7534
imp 7535 5
imp 7536 5
all 7537
imp 7538 5
imp 7539 5
all 7540
imp 7541 5
= 237 7095
imp 7543 5
all 7544
imp 7545 5
+ 7100 0
= 19 7547
imp 7548 5
all 7549
imp 7550 5
imp 7551 5
imp 7546 7552
imp 7553 5
imp 7250 828
imp 7555 5
imp 7556 5
all 7557
imp 7558 5
imp 7559 5
all 7560
imp 7561 5
imp 7562 329
imp 7563 5
imp 7564 5
imp 72 7565
imp 7566 5
imp 7567 5
all 7568
imp 7569 5
imp 7570 5
all 7571
imp 7572 5
imp 7112 7573
all 7574
imp 7575 5
imp 7554 7576
imp 7577 5
imp 7578 5
imp 28 7579
imp 7580 5
imp 7581 5
all 7582
imp 7583 5
imp 7584 5
all 7585
imp 7586 5
* 1131 3
+ 1612 7588
= 1611 7589
* 1131 29
+ 1617 7591
= 1616 7592
imp 7593 1628
imp 7594 5
imp 7595 5
imp 7590 7596
imp 7597 5
imp 7598 5
all 7599
imp 7600 5
imp 7601 5
all 7602
imp 7603 5
imp 7604 5
all 7605
imp 7606 5
imp 7607 5
all 7608
imp 7609 5
imp 7587 7610
imp 7542 7611
imp 7497 7612
imp 7452 7613
imp 7373 7614
imp 7328 7615
imp 7283 7616
imp 7233 7617
imp 7093 7618
imp 7021 7619
all 7620
all 7621
all 7622
all 7623
all 7624
all 7625
all 7626
= 468 638
imp 7628 5
all 7629
imp 7630 5
= 2 989
imp 7632 5
all 7633
imp 7634 5
* 32 5904
s 7636
= 56 7637
imp 7638 5
all 7639
imp 7640 5
* 1 7637
+ 7642 19
= 6514 7643
imp 7644 5
all 7645
imp 7646 5
imp 7647 5
imp 7641 7648
imp 7649 5
imp 7650 301
imp 7651 5
imp 7652 5
all 7653
imp 7654 5
imp 7655 5
all 7656
imp 7657 5
imp 7658 329
imp 7659 5
imp 7660 5
imp 72 7661
imp 7662 5
imp 7663 5
all 7664
imp 7665 5
imp 7666 5
all 7667
imp 7668 5
imp 54 7669
all 7670
imp 7671 5
imp 47 7672
imp 7673 5
imp 7674 5
imp 28 7675
imp 7676 5
imp 7677 5
all 7678
imp 7679 5
imp 7680 5
all 7681
imp 7682 5
imp 366 6452
imp 7684 5
imp 7685 5
imp 28 7686
imp 7687 5
imp 7688 5
all 7689
imp 7690 5
imp 7691 5
all 7692
imp 7693 5
imp 7694 1034
imp 7683 7695
imp 7635 7696
all 7697
all 7698
all 7699
= 92 1751
imp 7701 5
all 7702
imp 7703 5
+ 1756 90
= 19 7705
imp 7706 5
all 7707
imp 7708 5
imp 7709 5
imp 7704 7710
imp 7711 5
= 49 989
imp 7713 5
all 7714
imp 7715 5
+ 4108 1
= 7717 50
imp 7718 5
all 7719
imp 7720 5
imp 7721 97
= 648 2851
imp 7723 5
all 7724
imp 7725 5
= 654 4711
v n35
= 56 7728
imp 7729 5
all 7730
imp 7731 5
imp 7732 161
all 7733
all 7734
s 6514
* 7736 12
s 7737
= 165 7738
imp 7739 5
all 7740
imp 7741 5
* 1 7738
+ 7743 3
= 19 7744
imp 7745 5
all 7746
imp 7747 5
imp 7748 5
imp 7742 7749
imp 7750 5
imp 7751 5
imp 7735 7752
imp 7753 5
imp 7754 5
imp 121 7755
imp 7756 5
imp 7757 5
all 7758
imp 7759 5
imp 7760 5
all 7761
imp 7762 5
imp 7763 693
imp 7764 5
imp 7765 5
imp 7727 7766
imp 7767 5
imp 7768 5
all 7769
imp 7770 5
imp 7771 5
all 7772
imp 7773 5
imp 7774 5
all 7775
imp 7776 5
imp 7777 5
all 7778
imp 7779 5
imp 7726 7780
imp 7781 5
imp 7722 7782
imp 7783 5
imp 7784 727
imp 7785 5
imp 7786 5
all 7787
imp 7788 5
= 49 5807
imp 7790 5
all 7791
imp 7792 5
+ 5812 12
= 4711 7794
imp 7795 5
all 7796
imp 7797 5
imp 7798 5
imp 7793 7799
imp 7800 5
imp 7801 298
imp 7802 5
imp 7803 5
imp 7789 7804
imp 7805 5
imp 7806 5
all 7807
imp 7808 5
imp 7809 5
all 7810
imp 7811 5
imp 7812 329
imp 7813 5
imp 7814 5
imp 72 7815
imp 7816 5
imp 7817 5
all 7818
imp 7819 5
imp 7820 5
all 7821
imp 7822 5
imp 7716 7823
all 7824
imp 7825 5
imp 7712 7826
imp 7827 5
imp 7828 5
imp 28 7829
imp 7830 5
imp 7831 5
all 7832
imp 7833 5
imp 7834 5
all 7835
imp 7836 5
= 1184 1751
imp 7838 5
all 7839
imp 7840 5
+ 1756 653
= 19 7842
imp 7843 5
all 7844
imp 7845 5
imp 7846 5
imp 7841 7847
imp 7848 5
imp 7784 867
imp 7850 5
imp 7851 5
all 7852
imp 7853 5
imp 7854 7804
imp 7855 5
imp 7856 5
all 7857
imp 7858 5
imp 7859 5
all 7860
imp 7861 5
imp 7862 329
imp 7863 5
imp 7864 5
imp 72 7865
imp 7866 5
imp 7867 5
all 7868
imp 7869 5
imp 7870 5
all 7871
imp 7872 5
imp 7716 7873
all 7874
imp 7875 5
imp 7849 7876
imp 7877 5
imp 7878 5
imp 28 7879
imp 7880 5
imp 7881 5
all 7882
imp 7883 5
imp 7884 5
all 7885
imp 7886 5
= 1236 1751
imp 7888 5
all 7889
imp 7890 5
+ 1756 104
= 19 7892
imp 7893 5
all 7894
imp 7895 5
imp 7896 5
imp 7891 7897
imp 7898 5
imp 7789 6590
imp 7900 5
imp 7901 5
all 7902
imp 7903 5
imp 7904 5
all 7905
imp 7906 5
imp 7907 329
imp 7908 5
imp 7909 5
imp 72 7910
imp 7911 5
imp 7912 5
all 7913
imp 7914 5
imp 7915 5
all 7916
imp 7917 5
imp 7716 7918
all 7919
imp 7920 5
imp 7899 7921
imp 7922 5
imp 7923 5
imp 28 7924
imp 7925 5
imp 7926 5
all 7927
imp 7928 5
imp 7929 5
all 7930
imp 7931 5
= 1301 1751
imp 7933 5
all 7934
imp 7935 5
+ 1756 437
= 19 7937
imp 7938 5
all 7939
imp 7940 5
imp 7941 5
imp 7936 7942
imp 7943 5
imp 7854 6590
imp 7945 5
imp 7946 5
all 7947
imp 7948 5
imp 7949 5
all 7950
imp 7951 5
imp 7952 329
imp 7953 5
imp 7954 5
imp 72 7955
imp 7956 5
imp 7957 5
all 7958
imp 7959 5
imp 7960 5
all 7961
imp 7962 5
imp 7716 7963
all 7964
imp 7965 5
imp 7944 7966
imp 7967 5
imp 7968 5
imp 28 7969
imp 7970 5
imp 7971 5
all 7972
imp 7973 5
imp 7974 5
all 7975
imp 7976 5
= 1347 1751
imp 7978 5
all 7979
imp 7980 5
+ 1756 50
= 19 7982
imp 7983 5
all 7984
imp 7985 5
imp 7986 5
imp 7981 7987
imp 7988 5
= 7113 3
imp 7990 5
all 7991
imp 7992 5
imp 7993 97
= 99 1069
imp 7995 5
all 7996
imp 7997 5
= 105 4100
imp 7159 275
imp 8000 5
imp 8001 5
imp 7999 8002
imp 8003 5
imp 8004 5
all 8005
imp 8006 5
imp 8007 5
all 8008
imp 8009 5
imp 8010 5
all 8011
imp 8012 5
imp 8013 5
all 8014
imp 8015 5
imp 7998 8016
imp 8017 5
imp 7994 8018
imp 8019 5
imp 8020 298
imp 8021 5
imp 8022 5
imp 5820 8023
imp 8024 5
imp 8025 5
all 8026
imp 8027 5
imp 8028 5
all 8029
imp 8030 5
imp 8031 329
imp 8032 5
imp 8033 5
imp 72 8034
imp 8035 5
imp 8036 5
all 8037
imp 8038 5
imp 8039 5
all 8040
imp 8041 5
imp 7716 8042
all 8043
imp 8044 5
imp 7989 8045
imp 8046 5
imp 8047 5
imp 28 8048
imp 8049 5
imp 8050 5
all 8051
imp 8052 5
imp 8053 5
all 8054
imp 8055 5
imp 4629 8023
imp 8057 5
imp 8058 5
all 8059
imp 8060 5
imp 8061 5
all 8062
imp 8063 5
imp 8064 329
imp 8065 5
imp 8066 5
imp 72 8067
imp 8068 5
imp 8069 5
all 8070
imp 8071 5
imp 8072 5
all 8073
imp 8074 5
imp 7716 8075
all 8076
imp 8077 5
imp 1764 8078
imp 8079 5
imp 8080 5
imp 28 8081
imp 8082 5
imp 8083 5
all 8084
imp 8085 5
imp 8086 5
all 8087
imp 8088 5
= 31 1751
imp 8090 5
all 8091
imp 8092 5
+ 1756 29
= 19 8094
imp 8095 5
all 8096
imp 8097 5
imp 8098 5
imp 8093 8099
imp 8100 5
imp 7789 828
imp 8102 5
imp 8103 5
all 8104
imp 8105 5
imp 8106 5
all 8107
imp 8108 5
imp 8109 329
imp 8110 5
imp 8111 5
imp 72 8112
imp 8113 5
imp 8114 5
all 8115
imp 8116 5
imp 8117 5
all 8118
imp 8119 5
imp 7716 8120
all 8121
imp 8122 5
imp 8101 8123
imp 8124 5
imp 8125 5
imp 28 8126
imp 8127 5
imp 8128 5
all 8129
imp 8130 5
imp 8131 5
all 8132
imp 8133 5
= 237 1751
imp 8135 5
all 8136
imp 8137 5
+ 1756 0
= 19 8139
imp 8140 5
all 8141
imp 8142 5
imp 8143 5
imp 8138 8144
imp 8145 5
imp 7854 828
imp 8147 5
imp 8148 5
all 8149
imp 8150 5
imp 8151 5
all 8152
imp 8153 5
imp 8154 329
imp 8155 5
imp 8156 5
imp 72 8157
imp 8158 5
imp 8159 5
all 8160
imp 8161 5
imp 8162 5
all 8163
imp 8164 5
imp 7716 8165
all 8166
imp 8167 5
imp 8146 8168
imp 8169 5
imp 8170 5
imp 28 8171
imp 8172 5
imp 8173 5
all 8174
imp 8175 5
imp 8176 5
all 8177
imp 8178 5
imp 8179 1645
imp 8134 8180
imp 8089 8181
imp 8056 8182
imp 7977 8183
imp 7932 8184
imp 7887 8185
imp 7837 8186
imp 7700 8187
imp 7631 8188
all 8189
all 8190
all 8191
all 8192
all 8193
all 8194
all 8195
all 8196
* 32 6514
s 8198
= 56 8199
imp 8200 5
all 8201
imp 8202 5
* 1 8199
+ 8204 19
= 7124 8205
imp 8206 5
all 8207
imp 8208 5
imp 8209 5
imp 8203 8210
imp 8211 5
imp 8212 301
imp 8213 5
imp 8214 5
all 8215
imp 8216 5
imp 8217 5
all 8218
imp 8219 5
imp 8220 329
imp 8221 5
imp 8222 5
imp 72 8223
imp 8224 5
imp 8225 5
all 8226
imp 8227 5
imp 8228 5
all 8229
imp 8230 5
imp 54 8231
all 8232
imp 8233 5
imp 47 8234
imp 8235 5
imp 8236 5
imp 28 8237
imp 8238 5
imp 8239 5
all 8240
imp 8241 5
imp 8242 5
all 8243
imp 8244 5
imp 366 7062
imp 8246 5
imp 8247 5
imp 28 8248
imp 8249 5
imp 8250 5
all 8251
imp 8252 5
imp 8253 5
all 8254
imp 8255 5
imp 8256 1034
imp 8245 8257
imp 931 8258
all 8259
all 8260
all 8261
= 49 6417
imp 8263 5
all 8264
imp 8265 5
+ 6422 12
= 5306 8267
imp 8268 5
all 8269
imp 8270 5
imp 8271 5
imp 8266 8272
imp 8273 5
imp 8274 298
imp 8275 5
imp 8276 5
imp 1130 8277
imp 8278 5
imp 8279 5
all 8280
imp 8281 5
imp 8282 5
all 8283
imp 8284 5
imp 8285 329
imp 8286 5
imp 8287 5
imp 72 8288
imp 8289 5
imp 8290 5
all 8291
imp 8292 5
imp 8293 5
all 8294
imp 8295 5
imp 1056 8296
all 8297
imp 8298 5
imp 1052 8299
imp 8300 5
imp 8301 5
imp 28 8302
imp 8303 5
imp 8304 5
all 8305
imp 8306 5
imp 8307 5
all 8308
imp 8309 5
imp 1201 8277
imp 8311 5
imp 8312 5
all 8313
imp 8314 5
imp 8315 5
all 8316
imp 8317 5
imp 8318 329
imp 8319 5
imp 8320 5
imp 72 8321
imp 8322 5
imp 8323 5
all 8324
imp 8325 5
imp 8326 5
all 8327
imp 8328 5
imp 1056 8329
all 8330
imp 8331 5
imp 1196 8332
imp 8333 5
imp 8334 5
imp 28 8335
imp 8336 5
imp 8337 5
all 8338
imp 8339 5
imp 8340 5
all 8341
imp 8342 5
imp 1130 7200
imp 8344 5
imp 8345 5
all 8346
imp 8347 5
imp 8348 5
all 8349
imp 8350 5
imp 8351 329
imp 8352 5
imp 8353 5
imp 72 8354
imp 8355 5
imp 8356 5
all 8357
imp 8358 5
imp 8359 5
all 8360
imp 8361 5
imp 1056 8362
all 8363
imp 8364 5
imp 1248 8365
imp 8366 5
imp 8367 5
imp 28 8368
imp 8369 5
imp 8370 5
all 8371
imp 8372 5
imp 8373 5
all 8374
imp 8375 5
imp 1201 7200
imp 8377 5
imp 8378 5
all 8379
imp 8380 5
imp 8381 5
all 8382
imp 8383 5
imp 8384 329
imp 8385 5
imp 8386 5
imp 72 8387
imp 8388 5
imp 8389 5
all 8390
imp 8391 5
imp 8392 5
all 8393
imp 8394 5
imp 1056 8395
all 8396
imp 8397 5
imp 1313 8398
imp 8399 5
imp 8400 5
imp 28 8401
imp 8402 5
imp 8403 5
all 8404
imp 8405 5
imp 8406 5
all 8407
imp 8408 5
imp 6430 1442
imp 8410 5
imp 8411 5
all 8412
imp 8413 5
imp 8414 5
all 8415
imp 8416 5
imp 8417 329
imp 8418 5
imp 8419 5
imp 72 8420
imp 8421 5
imp 8422 5
all 8423
imp 8424 5
imp 8425 5
all 8426
imp 8427 5
imp 1056 8428
all 8429
imp 8430 5
imp 1359 8431
imp 8432 5
imp 8433 5
imp 28 8434
imp 8435 5
imp 8436 5
all 8437
imp 8438 5
imp 8439 5
all 8440
imp 8441 5
imp 5225 1442
imp 8443 5
imp 8444 5
all 8445
imp 8446 5
imp 8447 5
all 8448
imp 8449 5
imp 8450 329
imp 8451 5
imp 8452 5
imp 72 8453
imp 8454 5
imp 8455 5
all 8456
imp 8457 5
imp 8458 5
all 8459
imp 8460 5
imp 1056 8461
all 8462
imp 8463 5
imp 1487 8464
imp 8465 5
imp 8466 5
imp 28 8467
imp 8468 5
imp 8469 5
all 8470
imp 8471 5
imp 8472 5
all 8473
imp 8474 5
imp 8475 1647
imp 8442 8476
imp 8409 8477
imp 8376 8478
imp 8343 8479
imp 8310 8480
imp 8262 8481
imp 927 8482
all 8483
all 8484
all 8485
all 8486
all 8487
all 8488
all 8489
all 8490
all 8491
* 32 7124
s 8493
= 56 8494
imp 8495 5
all 8496
imp 8497 5
* 1 8494
+ 8499 19
= 7728 8500
imp 8501 5
all 8502
imp 8503 5
imp 8504 5
imp 8498 8505
imp 8506 5
imp 8507 301
imp 8508 5
imp 8509 5
all 8510
imp 8511 5
imp 8512 5
all 8513
imp 8514 5
imp 8515 329
imp 8516 5
imp 8517 5
imp 72 8518
imp 8519 5
imp 8520 5
all 8521
imp 8522 5
imp 8523 5
all 8524
imp 8525 5
imp 54 8526
all 8527
imp 8528 5
imp 47 8529
imp 8530 5
imp 8531 5
imp 28 8532
imp 8533 5
imp 8534 5
all 8535
imp 8536 5
imp 8537 5
all 8538
imp 8539 5
= 6514 991
imp 8541 5
all 8542
imp 8543 5
imp 8544 5
imp 988 8545
imp 8546 5
imp 8547 301
imp 8548 5
imp 8549 5
all 8550
imp 8551 5
imp 8552 5
all 8553
imp 8554 5
imp 8555 329
imp 8556 5
imp 8557 5
imp 72 8558
imp 8559 5
imp 8560 5
all 8561
imp 8562 5
imp 8563 5
all 8564
imp 8565 5
imp 54 8566
all 8567
imp 8568 5
imp 366 8569
imp 8570 5
imp 8571 5
imp 28 8572
imp 8573 5
imp 8574 5
all 8575
imp 8576 5
imp 8577 5
all 8578
imp 8579 5
imp 8580 1034
imp 8540 8581
imp 931 8582
all 8583
all 8584
all 8585
= 49 7027
imp 8587 5
all 8588
imp 8589 5
+ 7032 12
= 5904 8591
imp 8592 5
all 8593
imp 8594 5
imp 8595 5
imp 8590 8596
imp 8597 5
imp 8598 298
imp 8599 5
imp 8600 5
imp 1130 8601
imp 8602 5
imp 8603 5
all 8604
imp 8605 5
imp 8606 5
all 8607
imp 8608 5
imp 8609 329
imp 8610 5
imp 8611 5
imp 72 8612
imp 8613 5
imp 8614 5
all 8615
imp 8616 5
imp 8617 5
all 8618
imp 8619 5
imp 1056 8620
all 8621
imp 8622 5
imp 1052 8623
imp 8624 5
imp 8625 5
imp 28 8626
imp 8627 5
imp 8628 5
all 8629
imp 8630 5
imp 8631 5
all 8632
imp 8633 5
imp 1201 8601
imp 8635 5
imp 8636 5
all 8637
imp 8638 5
imp 8639 5
all 8640
imp 8641 5
imp 8642 329
imp 8643 5
imp 8644 5
imp 72 8645
imp 8646 5
imp 8647 5
all 8648
imp 8649 5
imp 8650 5
all 8651
imp 8652 5
imp 1056 8653
all 8654
imp 8655 5
imp 1196 8656
imp 8657 5
imp 8658 5
imp 28 8659
imp 8660 5
imp 8661 5
all 8662
imp 8663 5
imp 8664 5
all 8665
imp 8666 5
= 4711 1256
imp 8668 5
all 8669
imp 8670 5
imp 8671 5
imp 1254 8672
imp 8673 5
imp 8674 298
imp 8675 5
imp 8676 5
imp 1130 8677
imp 8678 5
imp 8679 5
all 8680
imp 8681 5
imp 8682 5
all 8683
imp 8684 5
imp 8685 329
imp 8686 5
imp 8687 5
imp 72 8688
imp 8689 5
imp 8690 5
all 8691
imp 8692 5
imp 8693 5
all 8694
imp 8695 5
imp 1056 8696
all 8697
imp 8698 5
imp 1248 8699
imp 8700 5
imp 8701 5
imp 28 8702
imp 8703 5
imp 8704 5
all 8705
imp 8706 5
imp 8707 5
all 8708
imp 8709 5
imp 1201 8677
imp 8711 5
imp 8712 5
all 8713
imp 8714 5
imp 8715 5
all 8716
imp 8717 5
imp 8718 329
imp 8719 5
imp 8720 5
imp 72 8721
imp 8722 5
imp 8723 5
all 8724
imp 8725 5
imp 8726 5
all 8727
imp 8728 5
imp 1056 8729
all 8730
imp 8731 5
imp 1313 8732
imp 8733 5
imp 8734 5
imp 28 8735
imp 8736 5
imp 8737 5
all 8738
imp 8739 5
imp 8740 5
all 8741
imp 8742 5
imp 7040 1442
imp 8744 5
imp 8745 5
all 8746
imp 8747 5
imp 8748 5
all 8749
imp 8750 5
imp 8751 329
imp 8752 5
imp 8753 5
imp 72 8754
imp 8755 5
imp 8756 5
all 8757
imp 8758 5
imp 8759 5
all 8760
imp 8761 5
imp 1056 8762
all 8763
imp 8764 5
imp 1359 8765
imp 8766 5
imp 8767 5
imp 28 8768
imp 8769 5
imp 8770 5
all 8771
imp 8772 5
imp 8773 5
all 8774
imp 8775 5
= 4711 1492
imp 8777 5
all 8778
imp 8779 5
imp 8780 5
imp 1491 8781
imp 8782 5
imp 8783 1442
imp 8784 5
imp 8785 5
all 8786
imp 8787 5
imp 8788 5
all 8789
imp 8790 5
imp 8791 329
imp 8792 5
imp 8793 5
imp 72 8794
imp 8795 5
imp 8796 5
all 8797
imp 8798 5
imp 8799 5
all 8800
imp 8801 5
imp 1056 8802
all 8803
imp 8804 5
imp 1487 8805
imp 8806 5
imp 8807 5
imp 28 8808
imp 8809 5
imp 8810 5
all 8811
imp 8812 5
imp 8813 5
all 8814
imp 8815 5
imp 8816 1647
imp 8776 8817
imp 8743 8818
imp 8710 8819
imp 8667 8820
imp 8634 8821
imp 8586 8822
imp 927 8823
all 8824
all 8825
all 8826
all 8827
all 8828
all 8829
all 8830
all 8831
all 8832
all 8833
* 32 7728
s 8835
= 56 8836
imp 8837 5
all 8838
imp 8839 5
v n36
* 1 8836
+ 8842 19
= 8841 8843
imp 8844 5
all 8845
imp 8846 5
imp 8847 5
imp 8840 8848
imp 8849 5
imp 8850 301
imp 8851 5
imp 8852 5
all 8853
imp 8854 5
imp 8855 5
all 8856
imp 8857 5
imp 8858 329
imp 8859 5
imp 8860 5
imp 72 8861
imp 8862 5
imp 8863 5
all 8864
imp 8865 5
imp 8866 5
all 8867
imp 8868 5
imp 54 8869
all 8870
imp 8871 5
imp 47 8872
imp 8873 5
imp 8874 5
imp 28 8875
imp 8876 5
imp 8877 5
all 8878
imp 8879 5
imp 8880 5
all 8881
imp 8882 5
imp 8883 1035
imp 931 8884
all 8885
all 8886
all 8887
= 49 7637
imp 8889 5
all 8890
imp 8891 5
+ 7642 12
= 6514 8893
imp 8894 5
all 8895
imp 8896 5
imp 8897 5
imp 8892 8898
imp 8899 5
imp 8900 298
imp 8901 5
imp 8902 5
imp 1130 8903
imp 8904 5
imp 8905 5
all 8906
imp 8907 5
imp 8908 5
all 8909
imp 8910 5
imp 8911 329
imp 8912 5
imp 8913 5
imp 72 8914
imp 8915 5
imp 8916 5
all 8917
imp 8918 5
imp 8919 5
all 8920
imp 8921 5
imp 1056 8922
all 8923
imp 8924 5
imp 1052 8925
imp 8926 5
imp 8927 5
imp 28 8928
imp 8929 5
imp 8930 5
all 8931
imp 8932 5
imp 8933 5
all 8934
imp 8935 5
imp 1201 8903
imp 8937 5
imp 8938 5
all 8939
imp 8940 5
imp 8941 5
all 8942
imp 8943 5
imp 8944 329
imp 8945 5
imp 8946 5
imp 72 8947
imp 8948 5
imp 8949 5
all 8950
imp 8951 5
imp 8952 5
all 8953
imp 8954 5
imp 1056 8955
all 8956
imp 8957 5
imp 1196 8958
imp 8959 5
imp 8960 5
imp 28 8961
imp 8962 5
imp 8963 5
all 8964
imp 8965 5
imp 8966 5
all 8967
imp 8968 5
imp 7650 1442
imp 8970 5
imp 8971 5
all 8972
imp 8973 5
imp 8974 5
all 8975
imp 8976 5
imp 8977 329
imp 8978 5
imp 8979 5
imp 72 8980
imp 8981 5
imp 8982 5
all 8983
imp 8984 5
imp 8985 5
all 8986
imp 8987 5
imp 1056 8988
all 8989
imp 8990 5
imp 1359 8991
imp 8992 5
imp 8993 5
imp 28 8994
imp 8995 5
imp 8996 5
all 8997
imp 8998 5
imp 8999 5
all 9000
imp 9001 5
imp 9002 1648
imp 1346 9003
imp 1299 9004
imp 8969 9005
imp 8936 9006
imp 8888 9007
imp 927 9008
all 9009
all 9010
all 9011
all 9012
all 9013
all 9014
all 9015
all 9016
all 9017
all 9018
all 9019
v n37
= 9021 941
imp 9022 5
all 9023
imp 9024 5
imp 9025 5
imp 938 9026
imp 9027 5
imp 9028 301
imp 9029 5
imp 9030 5
all 9031
imp 9032 5
imp 9033 5
all 9034
imp 9035 5
imp 9036 329
imp 9037 5
imp 9038 5
imp 72 9039
imp 9040 5
imp 9041 5
all 9042
imp 9043 5
imp 9044 5
all 9045
imp 9046 5
imp 54 9047
all 9048
imp 9049 5
imp 47 9050
imp 9051 5
imp 9052 5
imp 28 9053
imp 9054 5
imp 9055 5
all 9056
imp 9057 5
imp 9058 5
all 9059
imp 9060 5
imp 9061 1035
imp 931 9062
all 9063
all 9064
all 9065
= 7124 1139
imp 9067 5
all 9068
imp 9069 5
imp 9070 5
imp 1137 9071
imp 9072 5
imp 9073 298
imp 9074 5
imp 9075 5
imp 1130 9076
imp 9077 5
imp 9078 5
all 9079
imp 9080 5
imp 9081 5
all 9082
imp 9083 5
imp 9084 329
imp 9085 5
imp 9086 5
imp 72 9087
imp 9088 5
imp 9089 5
all 9090
imp 9091 5
imp 9092 5
all 9093
imp 9094 5
imp 1056 9095
all 9096
imp 9097 5
imp 1052 9098
imp 9099 5
imp 9100 5
imp 28 9101
imp 9102 5
imp 9103 5
all 9104
imp 9105 5
imp 9106 5
all 9107
imp 9108 5
imp 1201 9076
imp 9110 5
imp 9111 5
all 9112
imp 9113 5
imp 9114 5
all 9115
imp 9116 5
imp 9117 329
imp 9118 5
imp 9119 5
imp 72 9120
imp 9121 5
imp 9122 5
all 9123
imp 9124 5
imp 9125 5
all 9126
imp 9127 5
imp 1056 9128
all 9129
imp 9130 5
imp 1196 9131
imp 9132 5
imp 9133 5
imp 28 9134
imp 9135 5
imp 9136 5
all 9137
imp 9138 5
imp 9139 5
all 9140
imp 9141 5
= 7124 1364
imp 9143 5
all 9144
imp 9145 5
imp 9146 5
imp 1363 9147
imp 9148 5
imp 9149 1442
imp 9150 5
imp 9151 5
all 9152
imp 9153 5
imp 9154 5
all 9155
imp 9156 5
imp 9157 329
imp 9158 5
imp 9159 5
imp 72 9160
imp 9161 5
imp 9162 5
all 9163
imp 9164 5
imp 9165 5
all 9166
imp 9167 5
imp 1056 9168
all 9169
imp 9170 5
imp 1359 9171
imp 9172 5
imp 9173 5
imp 28 9174
imp 9175 5
imp 9176 5
all 9177
imp 9178 5
imp 9179 5
all 9180
imp 9181 5
imp 9182 1648
imp 1346 9183
imp 1299 9184
imp 9142 9185
imp 9109 9186
imp 9066 9187
imp 927 9188
all 9189
all 9190
all 9191
all 9192
all 9193
all 9194
all 9195
all 9196
all 9197
all 9198
all 9199
all 9200
mp 1669 2697 2697
spec 1668 106 9202
spec 9201 562 9203
spec 9020 201 9204
spec 8834 90 9205
spec 8492 653 9206
spec 8197 104 9207
spec 7627 437 9208
spec 7017 50 9209
spec 6407 3 9210
spec 5797 29 9211
spec 5202 0 9212
spec 4606 19 9213
spec 3992 12 9214
spec 3374 1 9215
mp 927 9216 2697
mp 1040 9217 2697
mp 1182 9218 2697
mp 1234 9219 2697
mp 1299 9220 2697
mp 1346 9221 2697
mp 1475 9222 2697
mp 1532 9223 2697
mp 1565 9224 2697
mp 1610 9225 2697
+ 104 3
+ 50 437
= 9227 9228
+ 653 50
+ 437 104
= 9230 9231
+ 90 437
+ 104 653
= 9233 9234
+ 201 104
+ 653 90
= 9236 9237
+ 3 106
= 9239 29
+ 50 1671
= 437 9241
* 373 106
+ 437 9243
= 104 9244
+ 29 90
+ 5168 3332
= 9246 9247
* 106 3
+ 1612 9249
= 2 9250
+ 50 373
= 9252 3
+ 29 104
= 9254 0
+ 19 437
= 9256 12
+ 562 1
+ 90 201
= 9258 9259
imp 9257 9260
imp 9255 9261
imp 9253 9262
imp 9251 9263
imp 9248 9264
imp 9245 9265
* 73 373
+ 104 9267
= 653 9268
+ 3 12
* 373 437
+ 5163 9271
= 9270 9272
+ 29 1
* 373 50
+ 5168 9275
= 9274 9276
+ 437 73
= 9278 50
+ 3 653
= 9280 29
+ 106 1
= 9282 3331
imp 3341 9283
imp 9281 9284
imp 9279 9285
imp 9277 9286
imp 9273 9287
imp 9269 9288
all 9289
* 80 73
+ 653 9291
= 90 9292
+ 50 12
+ 29 373
* 73 104
+ 9295 9296
= 9294 9297
+ 0 19
* 73 437
+ 9299 9300
= 99 9301
+ 104 80
= 9303 437
+ 50 90
= 9305 3
+ 29 653
= 9307 0
+ 373 1
= 9309 906
imp 9308 9310
imp 9306 9311
imp 9304 9312
imp 9302 9313
imp 9298 9314
imp 9293 9315
all 9316
all 9317
* 476 80
+ 90 9319
= 201 9320
* 80 653
+ 1675 9322
= 1674 9323
* 80 104
+ 1679 9325
= 648 9326
+ 653 476
= 9328 104
imp 9329 1691
imp 9327 9330
imp 9324 9331
imp 9321 9332
all 9333
all 9334
all 9335
* 122 476
+ 201 9337
= 562 9338
+ 104 12
* 476 90
+ 2737 9341
= 9340 9342
+ 437 1
* 476 653
+ 1679 9345
= 9344 9346
+ 90 122
= 9348 653
+ 104 562
= 9350 437
+ 50 201
= 9352 29
imp 9353 1689
imp 9351 9354
imp 9349 9355
imp 9347 9356
imp 9343 9357
imp 9339 9358
all 9359
all 9360
all 9361
all 9362
* 468 122
+ 562 9364
= 106 9365
+ 653 12
* 122 201
+ 1675 9368
= 9367 9369
+ 104 1
* 122 90
+ 1679 9372
= 9371 9373
+ 201 468
= 9375 90
+ 3 562
= 9377 29
imp 9378 1689
imp 1684 9379
imp 9376 9380
imp 9374 9381
imp 9370 9382
imp 9366 9383
all 9384
all 9385
all 9386
all 9387
all 9388
* 1131 468
+ 106 9390
= 373 9391
+ 90 12
* 468 562
+ 1675 9394
= 9393 9395
* 468 201
+ 1679 9397
= 648 9398
+ 562 1131
= 9400 201
+ 90 373
= 9402 50
imp 9240 1689
imp 9403 9404
imp 9401 9405
imp 9399 9406
imp 9396 9407
imp 9392 9408
all 9409
all 9410
all 9411
all 9412
all 9413
all 9414
* 982 1131
+ 373 9416
= 73 9417
* 1131 106
+ 1675 9419
= 1674 9420
* 1131 562
+ 1679 9422
= 648 9423
+ 106 982
= 9425 562
+ 3 373
= 9427 29
imp 9428 1689
imp 9279 9429
imp 9426 9430
imp 9424 9431
imp 9421 9432
imp 9418 9433
all 9434
all 9435
all 9436
all 9437
all 9438
all 9439
all 9440
* 989 982
+ 73 9442
= 80 9443
* 982 373
+ 1675 9445
= 1674 9446
* 982 104
+ 1679 9448
= 648 9449
+ 373 989
= 9451 104
+ 437 80
= 9453 50
+ 3 73
= 9455 29
imp 9456 1689
imp 9454 9457
imp 9452 9458
imp 9450 9459
imp 9447 9460
imp 9444 9461
all 9462
all 9463
all 9464
all 9465
all 9466
all 9467
all 9468
all 9469
* 932 989
+ 80 9471
= 476 9472
* 989 653
+ 1675 9474
= 1674 9475
* 989 104
+ 1679 9477
= 648 9478
+ 653 932
= 9480 104
+ 437 476
= 9482 50
+ 3 80
= 9484 29
imp 9485 1689
imp 9483 9486
imp 9481 9487
imp 9479 9488
imp 9476 9489
imp 9473 9490
all 9491
all 9492
all 9493
all 9494
all 9495
all 9496
all 9497
all 9498
all 9499
* 939 932
+ 90 9501
= 122 9502
* 932 653
+ 1675 9504
= 1674 9505
* 932 104
+ 1679 9507
= 648 9508
+ 653 939
= 9510 104
+ 437 122
= 9512 50
imp 9513 1690
imp 9511 9514
imp 9509 9515
imp 9506 9516
imp 9503 9517
all 9518
all 9519
all 9520
all 9521
all 9522
all 9523
all 9524
all 9525
all 9526
all 9527
* 1383 939
+ 90 9529
= 201 9530
* 939 653
+ 1675 9532
= 1674 9533
* 939 104
+ 1679 9535
= 648 9536
+ 653 1383
= 9538 104
imp 9539 1691
imp 9537 9540
imp 9534 9541
imp 9531 9542
all 9543
all 9544
all 9545
all 9546
all 9547
all 9548
all 9549
all 9550
all 9551
all 9552
all 9553
* 1069 562
+ 90 9555
= 201 9556
+ 653 1069
= 9558 104
imp 9559 1691
imp 1682 9560
imp 1678 9561
imp 9557 9562
all 9563
all 9564
all 9565
all 9566
all 9567
all 9568
all 9569
all 9570
all 9571
all 9572
all 9573
all 9574
mp 1709 2697 2697
spec 1708 106 9576
spec 9575 562 9577
spec 9554 437 9578
spec 9528 50 9579
spec 9500 3 9580
spec 9470 29 9581
spec 9441 0 9582
spec 9415 19 9583
spec 9389 12 9584
spec 9363 1 9585
spec 9336 201 9586
spec 9318 90 9587
spec 9290 653 9588
spec 9266 104 9589
mp 9242 9590 2697
mp 1615 9591 2697
mp 1620 9592 2697
mp 9240 9593 2697
mp 1622 9594 2697
mp 1624 9595 2697
intro 9596
mp 1624 2697 2697
intro 9598
intro 9599
mp 1626 2697 9600
intro 9601
dne 9602
mp 1624 9597 9603
intro 9604
mp 1622 2697 2697
intro 9606
intro 9607
mp 1626 2697 9608
intro 9609
dne 9610
mp 1622 9605 9611
intro 9612
mp 1627 2697 2697
intro 9614
intro 9615
mp 1629 2697 9616
intro 9617
dne 9618
mp 1627 9613 9619
intro 9620
mp 1620 2697 2697
intro 9622
intro 9623
mp 1629 2697 9624
intro 9625
dne 9626
mp 1620 9621 9627
intro 9628
mp 1630 2697 2697
intro 9630
intro 9631
mp 1632 2697 9632
intro 9633
dne 9634
mp 1630 9629 9635
intro 9636
mp 1615 2697 2697
intro 9638
intro 9639
mp 1632 2697 9640
intro 9641
dne 9642
mp 1615 9637 9643
intro 9644
mp 1633 9645 2697
mp 9238 2697 9646
intro 9647
gen 9648
mp 1635 2697 9649
intro 9650
dne 9651
mp 9235 2697 9652
intro 9653
gen 9654
mp 1638 2697 9655
intro 9656
dne 9657
mp 9232 2697 9658
intro 9659
gen 9660
mp 1641 2697 9661
intro 9662
dne 9663
mp 9229 2697 9664
intro 9665
gen 9666
mp 1644 9226 9667
intro 9668
dne 9669
intro 9670
mp 2713 2697 2697
intro 9672
intro 9673
mp 2715 2697 9674
intro 9675
dne 9676
mp 2713 9671 9677
intro 9678
mp 1610 2697 2697
intro 9680
intro 9681
mp 2715 2697 9682
intro 9683
dne 9684
mp 1610 9679 9685
intro 9686
mp 2716 2697 2697
intro 9688
intro 9689
mp 2718 2697 9690
intro 9691
dne 9692
mp 2716 9687 9693
intro 9694
mp 1565 2697 2697
intro 9696
intro 9697
mp 2718 2697 9698
intro 9699
dne 9700
mp 1565 9695 9701
intro 9702
mp 2719 9703 2697
mp 2742 2697 9704
intro 9705
gen 9706
mp 2721 2697 9707
intro 9708
dne 9709
mp 2739 2697 9710
intro 9711
gen 9712
mp 2724 2736 9713
intro 9714
dne 9715
intro 9716
mp 1896 2697 2697
intro 9718
intro 9719
mp 1898 2697 9720
intro 9721
dne 9722
mp 1896 9717 9723
intro 9724
mp 1893 2697 2697
intro 9726
intro 9727
mp 1898 2697 9728
intro 9729
dne 9730
mp 1893 9725 9731
intro 9732
mp 1899 2697 2697
intro 9734
intro 9735
mp 1901 2697 9736
intro 9737
dne 9738
mp 1899 9733 9739
intro 9740
mp 1833 2697 2697
intro 9742
intro 9743
mp 1901 2697 9744
intro 9745
dne 9746
mp 1833 9741 9747
intro 9748
mp 1902 9749 2697
mp 2711 2697 9750
intro 9751
gen 9752
mp 1904 2697 9753
intro 9754
dne 9755
mp 2708 2697 9756
intro 9757
gen 9758
mp 1907 2705 9759
intro 9760
dne 9761
intro 9762
intro 9763
intro 9764
intro 9765
intro 9766
intro 9767
intro 9768
gen 9769
gen 9770
gen 9771
gen 9772
gen 9773
gen 9774
gen 9775
gen 9776
gen 9777
gen 9778
intro 9779
intro 9780
intro 9781
intro 9782
intro 9783
intro 2697
mp 1710 9784 9785
intro 9786
mp 1670 9787 9785
intro 9788
mp 923 9789 9785
intro 9790
mp 633 9791 9785"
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
