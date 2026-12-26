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
v n4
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
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n19
s 88
+ 89 2
v n13
= 90 91
imp 92 8
all 93
imp 94 8
= 2 0
imp 95 96
+ 91 2
= 98 88
imp 99 8
all 100
imp 101 8
v n16
+ 103 22
v n22
= 104 105
s 1
+ 107 2
= 108 6
imp 109 8
all 110
imp 111 8
+ 13 1
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 112 118
imp 119 8
v n27
= 50 121
imp 122 8
all 123
imp 124 8
* 49 22
s 126
= 43 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 4
= 25 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
* 49 4
s 141
+ 142 2
s 49
* 144 22
s 145
= 143 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 141
= 25 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 140 159
imp 125 160
all 161
all 162
s 44
+ 164 2
v n25
s 166
* 167 4
s 168
= 165 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 44
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 8
imp 163 183
imp 184 8
imp 185 8
imp 120 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
v n21
= 50 195
imp 196 8
all 197
imp 198 8
imp 199 160
all 200
all 201
+ 26 2
* 89 4
s 204
= 203 205
imp 206 8
all 207
imp 208 8
* 2 205
+ 210 25
= 12 211
imp 212 8
all 213
imp 214 8
imp 215 8
imp 209 216
imp 217 8
imp 218 8
imp 202 219
imp 220 8
imp 221 8
imp 120 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
v n8
= 50 231
imp 232 8
all 233
imp 234 8
imp 235 160
all 236
all 237
v n6
s 239
* 240 4
s 241
= 24 242
imp 243 8
all 244
imp 245 8
* 2 242
+ 247 22
= 12 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 246 253
imp 254 8
imp 255 8
imp 238 256
imp 257 8
imp 258 8
imp 120 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
* 4 2
* 268 25
= 269 12
imp 270 8
imp 267 271
imp 272 8
imp 273 8
imp 230 274
imp 275 8
imp 276 8
imp 194 277
imp 278 8
imp 279 8
imp 106 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 102 294
imp 295 8
imp 97 296
imp 297 8
+ 2 2
= 91 299
imp 300 8
all 301
imp 302 8
= 12 2
imp 303 304
imp 303 8
= 12 0
imp 306 307
imp 308 8
imp 305 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n12
s 318
+ 319 2
v n7
= 320 321
imp 322 8
all 323
imp 324 8
imp 325 96
+ 321 2
= 327 318
imp 328 8
all 329
imp 330 8
+ 66 22
v n15
= 332 333
v n20
= 50 335
imp 336 8
all 337
imp 338 8
imp 339 160
all 340
all 341
v n18
s 343
* 344 4
s 345
= 165 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 44
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 342 360
imp 361 8
imp 362 8
imp 120 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
= 50 333
imp 372 8
all 373
imp 374 8
imp 375 160
all 376
all 377
s 91
* 379 4
s 380
= 203 381
imp 382 8
all 383
imp 384 8
* 2 381
+ 386 25
= 12 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 385 392
imp 393 8
imp 394 8
imp 378 395
imp 396 8
imp 397 8
imp 120 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 274
imp 407 8
imp 408 8
imp 371 409
imp 410 8
imp 411 8
imp 334 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 331 426
imp 427 8
imp 326 428
imp 429 8
= 22 268
imp 431 8
imp 430 432
imp 433 8
imp 434 8
imp 317 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
v n17
* 164 444
s 445
= 43 446
imp 447 8
all 448
imp 449 8
* 2 446
+ 451 4
= 343 452
imp 453 8
all 454
imp 455 8
imp 456 8
imp 450 457
imp 458 8
= 12 268
imp 460 8
imp 459 461
imp 462 8
imp 463 8
imp 443 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
+ 12 4
s 473
+ 474 2
s 23
* 476 25
s 477
= 475 478
imp 479 8
all 480
imp 481 8
* 2 478
+ 483 473
= 44 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 482 489
imp 490 8
imp 491 8
imp 472 492
imp 493 8
imp 494 8
imp 65 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 87 503
all 504
imp 505 8
imp 82 506
imp 507 8
imp 508 8
imp 21 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 492
imp 518 8
imp 519 8
imp 65 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 48 528
all 529
imp 530 8
imp 41 531
imp 532 8
imp 533 8
imp 21 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 539 8
all 540
imp 541 8
imp 542 8
all 543
imp 544 8
all 545
all 546
all 547
all 548
all 549
imp 306 304
imp 303 307
imp 552 8
imp 551 553
imp 554 8
imp 555 8
imp 298 556
imp 557 8
imp 558 8
all 559
imp 560 8
imp 561 435
imp 562 8
imp 563 8
all 564
imp 565 8
imp 566 8
all 567
imp 568 8
imp 569 464
imp 570 8
imp 571 8
all 572
imp 573 8
imp 574 8
all 575
imp 576 8
imp 577 492
imp 578 8
imp 579 8
imp 65 580
imp 581 8
imp 582 8
all 583
imp 584 8
imp 585 8
all 586
imp 587 8
imp 87 588
all 589
imp 590 8
imp 82 591
imp 592 8
imp 593 8
imp 21 594
imp 595 8
imp 596 8
all 597
imp 598 8
imp 599 8
all 600
imp 601 8
imp 602 492
imp 603 8
imp 604 8
imp 65 605
imp 606 8
imp 607 8
all 608
imp 609 8
imp 610 8
all 611
imp 612 8
imp 48 613
all 614
imp 615 8
imp 41 616
imp 617 8
imp 618 8
imp 21 619
imp 620 8
imp 621 8
all 622
imp 623 8
imp 624 8
all 625
imp 626 8
imp 627 8
all 628
imp 629 8
all 630
all 631
all 632
all 633
all 634
= 25 299
imp 636 8
all 637
imp 638 8
= 165 242
imp 640 8
all 641
imp 642 8
+ 247 44
= 12 644
imp 645 8
all 646
imp 647 8
imp 648 8
imp 643 649
imp 650 8
= 43 321
imp 652 8
all 653
imp 654 8
s 83
* 656 4
s 657
= 24 658
imp 659 8
all 660
imp 661 8
* 2 658
+ 663 22
= 12 664
imp 665 8
all 666
imp 667 8
imp 668 8
imp 662 669
imp 670 8
= 43 318
imp 672 8
all 673
imp 674 8
imp 675 503
all 676
imp 677 8
imp 671 678
imp 679 8
imp 680 8
imp 21 681
imp 682 8
imp 683 8
all 684
imp 685 8
imp 686 8
all 687
imp 688 8
imp 689 492
imp 690 8
imp 691 8
imp 65 692
imp 693 8
imp 694 8
all 695
imp 696 8
imp 697 8
all 698
imp 699 8
imp 655 700
all 701
imp 702 8
imp 651 703
imp 704 8
imp 705 8
imp 21 706
imp 707 8
imp 708 8
all 709
imp 710 8
imp 711 8
all 712
imp 713 8
= 203 242
imp 715 8
all 716
imp 717 8
+ 247 25
= 12 719
imp 720 8
all 721
imp 722 8
imp 723 8
imp 718 724
imp 725 8
imp 675 588
all 727
imp 728 8
imp 671 729
imp 730 8
imp 731 8
imp 21 732
imp 733 8
imp 734 8
all 735
imp 736 8
imp 737 8
all 738
imp 739 8
imp 740 492
imp 741 8
imp 742 8
imp 65 743
imp 744 8
imp 745 8
all 746
imp 747 8
imp 748 8
all 749
imp 750 8
imp 655 751
all 752
imp 753 8
imp 726 754
imp 755 8
imp 756 8
imp 21 757
imp 758 8
imp 759 8
all 760
imp 761 8
imp 762 8
all 763
imp 764 8
* 164 318
s 766
= 50 767
imp 768 8
all 769
imp 770 8
* 2 767
+ 772 12
= 91 773
imp 774 8
all 775
imp 776 8
imp 777 8
imp 771 778
imp 779 8
+ 656 2
= 781 44
imp 782 8
all 783
imp 784 8
imp 785 96
+ 44 2
= 787 83
imp 788 8
all 789
imp 790 8
+ 231 22
v n14
= 792 793
= 50 88
imp 795 8
all 796
imp 797 8
imp 798 160
all 799
all 800
s 444
* 802 4
s 803
= 165 804
imp 805 8
all 806
imp 807 8
* 2 804
+ 809 44
= 12 810
imp 811 8
all 812
imp 813 8
imp 814 8
imp 808 815
imp 816 8
imp 817 8
imp 801 818
imp 819 8
imp 820 8
imp 120 821
imp 822 8
imp 823 8
all 824
imp 825 8
imp 826 8
all 827
imp 828 8
= 50 91
imp 830 8
all 831
imp 832 8
imp 833 160
all 834
all 835
= 203 658
imp 837 8
all 838
imp 839 8
+ 663 25
= 12 841
imp 842 8
all 843
imp 844 8
imp 845 8
imp 840 846
imp 847 8
imp 848 8
imp 836 849
imp 850 8
imp 851 8
imp 120 852
imp 853 8
imp 854 8
all 855
imp 856 8
imp 857 8
all 858
imp 859 8
imp 860 274
imp 861 8
imp 862 8
imp 829 863
imp 864 8
imp 865 8
imp 794 866
imp 867 8
imp 868 8
all 869
imp 870 8
imp 871 8
all 872
imp 873 8
imp 874 8
all 875
imp 876 8
imp 877 8
all 878
imp 879 8
imp 791 880
imp 881 8
imp 786 882
imp 883 8
imp 884 461
imp 885 8
imp 886 8
imp 780 887
imp 888 8
imp 889 8
all 890
imp 891 8
imp 892 8
all 893
imp 894 8
imp 895 492
imp 896 8
imp 897 8
imp 65 898
imp 899 8
imp 900 8
all 901
imp 902 8
imp 903 8
all 904
imp 905 8
imp 655 906
all 907
imp 908 8
imp 255 909
imp 910 8
imp 911 8
imp 21 912
imp 913 8
imp 914 8
all 915
imp 916 8
imp 917 8
all 918
imp 919 8
+ 12 2
= 921 4
imp 920 922
imp 765 923
imp 714 924
imp 639 925
all 926
all 927
all 928
all 929
all 930
all 931
= 12 299
imp 933 8
all 934
imp 935 8
* 164 66
s 937
= 50 938
imp 939 8
all 940
imp 941 8
* 2 938
+ 943 12
= 83 944
imp 945 8
all 946
imp 947 8
imp 948 8
imp 942 949
imp 950 8
v n9
s 952
+ 953 2
= 954 44
imp 955 8
all 956
imp 957 8
imp 958 96
= 787 952
imp 960 8
all 961
imp 962 8
= 792 318
= 50 444
imp 965 8
all 966
imp 967 8
imp 968 160
all 969
all 970
s 333
* 972 4
s 973
= 165 974
imp 975 8
all 976
imp 977 8
* 2 974
+ 979 44
= 12 980
imp 981 8
all 982
imp 983 8
imp 984 8
imp 978 985
imp 986 8
imp 987 8
imp 971 988
imp 989 8
imp 990 8
imp 120 991
imp 992 8
imp 993 8
all 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 863
imp 1000 8
imp 1001 8
imp 964 1002
imp 1003 8
imp 1004 8
all 1005
imp 1006 8
imp 1007 8
all 1008
imp 1009 8
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
all 1014
imp 1015 8
imp 963 1016
imp 1017 8
imp 959 1018
imp 1019 8
imp 1020 461
imp 1021 8
imp 1022 8
imp 951 1023
imp 1024 8
imp 1025 8
all 1026
imp 1027 8
imp 1028 8
all 1029
imp 1030 8
imp 1031 492
imp 1032 8
imp 1033 8
imp 65 1034
imp 1035 8
imp 1036 8
all 1037
imp 1038 8
imp 1039 8
all 1040
imp 1041 8
imp 48 1042
all 1043
imp 1044 8
imp 41 1045
imp 1046 8
imp 1047 8
imp 21 1048
imp 1049 8
imp 1050 8
all 1051
imp 1052 8
imp 1053 8
all 1054
imp 1055 8
imp 726 703
imp 1057 8
imp 1058 8
imp 21 1059
imp 1060 8
imp 1061 8
all 1062
imp 1063 8
imp 1064 8
all 1065
imp 1066 8
imp 255 754
imp 1068 8
imp 1069 8
imp 21 1070
imp 1071 8
imp 1072 8
all 1073
imp 1074 8
imp 1075 8
all 1076
imp 1077 8
+ 4 12
= 1079 2
imp 1080 8
imp 1078 1081
imp 1082 8
imp 1083 8
imp 1067 1084
imp 1085 8
imp 1086 8
all 1087
imp 1088 8
imp 1089 8
all 1090
imp 1091 8
imp 1056 1092
imp 936 1093
all 1094
all 1095
all 1096
all 1097
imp 932 1098
imp 635 1099
imp 550 1100"
noncomputable def certificate : Peanis.Proof :=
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
v n4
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
v n5
= 43 44
imp 45 8
all 46
imp 47 8
s 12
+ 49 2
* 23 25
s 51
= 50 52
imp 53 8
all 54
imp 55 8
* 2 52
+ 57 12
= 44 58
imp 59 8
all 60
imp 61 8
imp 62 8
imp 56 63
imp 64 8
v n10
s 66
* 67 4
s 68
= 24 69
imp 70 8
all 71
imp 72 8
* 2 69
+ 74 22
= 12 75
imp 76 8
all 77
imp 78 8
imp 79 8
imp 73 80
imp 81 8
v n11
= 43 83
imp 84 8
all 85
imp 86 8
v n19
s 88
+ 89 2
v n13
= 90 91
imp 92 8
all 93
imp 94 8
= 2 0
imp 95 96
+ 91 2
= 98 88
imp 99 8
all 100
imp 101 8
v n16
+ 103 22
v n22
= 104 105
s 1
+ 107 2
= 108 6
imp 109 8
all 110
imp 111 8
+ 13 1
= 12 113
imp 114 8
all 115
imp 116 8
imp 117 8
imp 112 118
imp 119 8
v n27
= 50 121
imp 122 8
all 123
imp 124 8
* 49 22
s 126
= 43 127
imp 128 8
all 129
imp 130 8
* 2 127
+ 132 4
= 25 133
imp 134 8
all 135
imp 136 8
imp 137 8
imp 131 138
imp 139 8
* 49 4
s 141
+ 142 2
s 49
* 144 22
s 145
= 143 146
imp 147 8
all 148
imp 149 8
* 2 146
+ 151 141
= 25 152
imp 153 8
all 154
imp 155 8
imp 156 8
imp 150 157
imp 158 8
imp 140 159
imp 125 160
all 161
all 162
s 44
+ 164 2
v n25
s 166
* 167 4
s 168
= 165 169
imp 170 8
all 171
imp 172 8
* 2 169
+ 174 44
= 12 175
imp 176 8
all 177
imp 178 8
imp 179 8
imp 173 180
imp 181 8
imp 182 8
imp 163 183
imp 184 8
imp 185 8
imp 120 186
imp 187 8
imp 188 8
all 189
imp 190 8
imp 191 8
all 192
imp 193 8
v n21
= 50 195
imp 196 8
all 197
imp 198 8
imp 199 160
all 200
all 201
+ 26 2
* 89 4
s 204
= 203 205
imp 206 8
all 207
imp 208 8
* 2 205
+ 210 25
= 12 211
imp 212 8
all 213
imp 214 8
imp 215 8
imp 209 216
imp 217 8
imp 218 8
imp 202 219
imp 220 8
imp 221 8
imp 120 222
imp 223 8
imp 224 8
all 225
imp 226 8
imp 227 8
all 228
imp 229 8
v n8
= 50 231
imp 232 8
all 233
imp 234 8
imp 235 160
all 236
all 237
v n6
s 239
* 240 4
s 241
= 24 242
imp 243 8
all 244
imp 245 8
* 2 242
+ 247 22
= 12 248
imp 249 8
all 250
imp 251 8
imp 252 8
imp 246 253
imp 254 8
imp 255 8
imp 238 256
imp 257 8
imp 258 8
imp 120 259
imp 260 8
imp 261 8
all 262
imp 263 8
imp 264 8
all 265
imp 266 8
* 4 2
* 268 25
= 269 12
imp 270 8
imp 267 271
imp 272 8
imp 273 8
imp 230 274
imp 275 8
imp 276 8
imp 194 277
imp 278 8
imp 279 8
imp 106 280
imp 281 8
imp 282 8
all 283
imp 284 8
imp 285 8
all 286
imp 287 8
imp 288 8
all 289
imp 290 8
imp 291 8
all 292
imp 293 8
imp 102 294
imp 295 8
imp 97 296
imp 297 8
+ 2 2
= 91 299
imp 300 8
all 301
imp 302 8
= 12 2
imp 303 304
imp 303 8
= 12 0
imp 306 307
imp 308 8
imp 305 309
imp 310 8
imp 311 8
imp 298 312
imp 313 8
imp 314 8
all 315
imp 316 8
v n12
s 318
+ 319 2
v n7
= 320 321
imp 322 8
all 323
imp 324 8
imp 325 96
+ 321 2
= 327 318
imp 328 8
all 329
imp 330 8
+ 66 22
v n15
= 332 333
v n20
= 50 335
imp 336 8
all 337
imp 338 8
imp 339 160
all 340
all 341
v n18
s 343
* 344 4
s 345
= 165 346
imp 347 8
all 348
imp 349 8
* 2 346
+ 351 44
= 12 352
imp 353 8
all 354
imp 355 8
imp 356 8
imp 350 357
imp 358 8
imp 359 8
imp 342 360
imp 361 8
imp 362 8
imp 120 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
= 50 333
imp 372 8
all 373
imp 374 8
imp 375 160
all 376
all 377
s 91
* 379 4
s 380
= 203 381
imp 382 8
all 383
imp 384 8
* 2 381
+ 386 25
= 12 387
imp 388 8
all 389
imp 390 8
imp 391 8
imp 385 392
imp 393 8
imp 394 8
imp 378 395
imp 396 8
imp 397 8
imp 120 398
imp 399 8
imp 400 8
all 401
imp 402 8
imp 403 8
all 404
imp 405 8
imp 406 274
imp 407 8
imp 408 8
imp 371 409
imp 410 8
imp 411 8
imp 334 412
imp 413 8
imp 414 8
all 415
imp 416 8
imp 417 8
all 418
imp 419 8
imp 420 8
all 421
imp 422 8
imp 423 8
all 424
imp 425 8
imp 331 426
imp 427 8
imp 326 428
imp 429 8
= 22 268
imp 431 8
imp 430 432
imp 433 8
imp 434 8
imp 317 435
imp 436 8
imp 437 8
all 438
imp 439 8
imp 440 8
all 441
imp 442 8
v n17
* 164 444
s 445
= 43 446
imp 447 8
all 448
imp 449 8
* 2 446
+ 451 4
= 343 452
imp 453 8
all 454
imp 455 8
imp 456 8
imp 450 457
imp 458 8
= 12 268
imp 460 8
imp 459 461
imp 462 8
imp 463 8
imp 443 464
imp 465 8
imp 466 8
all 467
imp 468 8
imp 469 8
all 470
imp 471 8
+ 12 4
s 473
+ 474 2
s 23
* 476 25
s 477
= 475 478
imp 479 8
all 480
imp 481 8
* 2 478
+ 483 473
= 44 484
imp 485 8
all 486
imp 487 8
imp 488 8
imp 482 489
imp 490 8
imp 491 8
imp 472 492
imp 493 8
imp 494 8
imp 65 495
imp 496 8
imp 497 8
all 498
imp 499 8
imp 500 8
all 501
imp 502 8
imp 87 503
all 504
imp 505 8
imp 82 506
imp 507 8
imp 508 8
imp 21 509
imp 510 8
imp 511 8
all 512
imp 513 8
imp 514 8
all 515
imp 516 8
imp 517 492
imp 518 8
imp 519 8
imp 65 520
imp 521 8
imp 522 8
all 523
imp 524 8
imp 525 8
all 526
imp 527 8
imp 48 528
all 529
imp 530 8
imp 41 531
imp 532 8
imp 533 8
imp 21 534
imp 535 8
imp 536 8
all 537
imp 538 8
imp 539 8
all 540
imp 541 8
imp 542 8
all 543
imp 544 8
all 545
all 546
all 547
all 548
all 549
imp 550 550
imp 306 304
imp 303 307
imp 553 8
imp 552 554
imp 555 8
imp 556 8
imp 298 557
imp 558 8
imp 559 8
all 560
imp 561 8
imp 562 435
imp 563 8
imp 564 8
all 565
imp 566 8
imp 567 8
all 568
imp 569 8
imp 570 464
imp 571 8
imp 572 8
all 573
imp 574 8
imp 575 8
all 576
imp 577 8
imp 578 492
imp 579 8
imp 580 8
imp 65 581
imp 582 8
imp 583 8
all 584
imp 585 8
imp 586 8
all 587
imp 588 8
imp 87 589
all 590
imp 591 8
imp 82 592
imp 593 8
imp 594 8
imp 21 595
imp 596 8
imp 597 8
all 598
imp 599 8
imp 600 8
all 601
imp 602 8
imp 603 492
imp 604 8
imp 605 8
imp 65 606
imp 607 8
imp 608 8
all 609
imp 610 8
imp 611 8
all 612
imp 613 8
imp 48 614
all 615
imp 616 8
imp 41 617
imp 618 8
imp 619 8
imp 21 620
imp 621 8
imp 622 8
all 623
imp 624 8
imp 625 8
all 626
imp 627 8
imp 628 8
all 629
imp 630 8
all 631
all 632
all 633
all 634
all 635
imp 636 636
= 25 299
imp 638 8
all 639
imp 640 8
= 165 242
imp 642 8
all 643
imp 644 8
+ 247 44
= 12 646
imp 647 8
all 648
imp 649 8
imp 650 8
imp 645 651
imp 652 8
= 43 321
imp 654 8
all 655
imp 656 8
s 83
* 658 4
s 659
= 24 660
imp 661 8
all 662
imp 663 8
* 2 660
+ 665 22
= 12 666
imp 667 8
all 668
imp 669 8
imp 670 8
imp 664 671
imp 672 8
= 43 318
imp 674 8
all 675
imp 676 8
imp 677 503
all 678
imp 679 8
imp 673 680
imp 681 8
imp 682 8
imp 21 683
imp 684 8
imp 685 8
all 686
imp 687 8
imp 688 8
all 689
imp 690 8
imp 691 492
imp 692 8
imp 693 8
imp 65 694
imp 695 8
imp 696 8
all 697
imp 698 8
imp 699 8
all 700
imp 701 8
imp 657 702
all 703
imp 704 8
imp 653 705
imp 706 8
imp 707 8
imp 21 708
imp 709 8
imp 710 8
all 711
imp 712 8
imp 713 8
all 714
imp 715 8
= 203 242
imp 717 8
all 718
imp 719 8
+ 247 25
= 12 721
imp 722 8
all 723
imp 724 8
imp 725 8
imp 720 726
imp 727 8
imp 677 589
all 729
imp 730 8
imp 673 731
imp 732 8
imp 733 8
imp 21 734
imp 735 8
imp 736 8
all 737
imp 738 8
imp 739 8
all 740
imp 741 8
imp 742 492
imp 743 8
imp 744 8
imp 65 745
imp 746 8
imp 747 8
all 748
imp 749 8
imp 750 8
all 751
imp 752 8
imp 657 753
all 754
imp 755 8
imp 728 756
imp 757 8
imp 758 8
imp 21 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 764 8
all 765
imp 766 8
* 164 318
s 768
= 50 769
imp 770 8
all 771
imp 772 8
* 2 769
+ 774 12
= 91 775
imp 776 8
all 777
imp 778 8
imp 779 8
imp 773 780
imp 781 8
+ 658 2
= 783 44
imp 784 8
all 785
imp 786 8
imp 787 96
+ 44 2
= 789 83
imp 790 8
all 791
imp 792 8
+ 231 22
v n14
= 794 795
= 50 88
imp 797 8
all 798
imp 799 8
imp 800 160
all 801
all 802
s 444
* 804 4
s 805
= 165 806
imp 807 8
all 808
imp 809 8
* 2 806
+ 811 44
= 12 812
imp 813 8
all 814
imp 815 8
imp 816 8
imp 810 817
imp 818 8
imp 819 8
imp 803 820
imp 821 8
imp 822 8
imp 120 823
imp 824 8
imp 825 8
all 826
imp 827 8
imp 828 8
all 829
imp 830 8
= 50 91
imp 832 8
all 833
imp 834 8
imp 835 160
all 836
all 837
= 203 660
imp 839 8
all 840
imp 841 8
+ 665 25
= 12 843
imp 844 8
all 845
imp 846 8
imp 847 8
imp 842 848
imp 849 8
imp 850 8
imp 838 851
imp 852 8
imp 853 8
imp 120 854
imp 855 8
imp 856 8
all 857
imp 858 8
imp 859 8
all 860
imp 861 8
imp 862 274
imp 863 8
imp 864 8
imp 831 865
imp 866 8
imp 867 8
imp 796 868
imp 869 8
imp 870 8
all 871
imp 872 8
imp 873 8
all 874
imp 875 8
imp 876 8
all 877
imp 878 8
imp 879 8
all 880
imp 881 8
imp 793 882
imp 883 8
imp 788 884
imp 885 8
imp 886 461
imp 887 8
imp 888 8
imp 782 889
imp 890 8
imp 891 8
all 892
imp 893 8
imp 894 8
all 895
imp 896 8
imp 897 492
imp 898 8
imp 899 8
imp 65 900
imp 901 8
imp 902 8
all 903
imp 904 8
imp 905 8
all 906
imp 907 8
imp 657 908
all 909
imp 910 8
imp 255 911
imp 912 8
imp 913 8
imp 21 914
imp 915 8
imp 916 8
all 917
imp 918 8
imp 919 8
all 920
imp 921 8
+ 12 2
= 923 4
imp 922 924
imp 767 925
imp 716 926
imp 641 927
all 928
all 929
all 930
all 931
all 932
all 933
imp 934 934
* 164 4
s 936
= 24 937
imp 938 8
all 939
imp 940 8
* 2 937
+ 942 22
= 12 943
imp 944 8
all 945
imp 946 8
imp 947 8
imp 941 948
imp 949 8
= 43 239
imp 951 8
all 952
imp 953 8
+ 344 2
= 955 91
imp 956 8
all 957
imp 958 8
imp 959 96
= 98 343
imp 961 8
all 962
imp 963 8
= 104 195
v n26
= 50 966
imp 967 8
all 968
imp 969 8
imp 970 160
all 971
all 972
v n24
s 974
* 975 4
s 976
= 165 977
imp 978 8
all 979
imp 980 8
* 2 977
+ 982 44
= 12 983
imp 984 8
all 985
imp 986 8
imp 987 8
imp 981 988
imp 989 8
imp 990 8
imp 973 991
imp 992 8
imp 993 8
imp 120 994
imp 995 8
imp 996 8
all 997
imp 998 8
imp 999 8
all 1000
imp 1001 8
imp 1002 277
imp 1003 8
imp 1004 8
imp 965 1005
imp 1006 8
imp 1007 8
all 1008
imp 1009 8
imp 1010 8
all 1011
imp 1012 8
imp 1013 8
all 1014
imp 1015 8
imp 1016 8
all 1017
imp 1018 8
imp 964 1019
imp 1020 8
imp 960 1021
imp 1022 8
imp 1023 312
imp 1024 8
imp 1025 8
all 1026
imp 1027 8
imp 1028 435
imp 1029 8
imp 1030 8
all 1031
imp 1032 8
imp 1033 8
all 1034
imp 1035 8
* 164 103
s 1037
= 43 1038
imp 1039 8
all 1040
imp 1041 8
* 2 1038
+ 1043 4
= 444 1044
imp 1045 8
all 1046
imp 1047 8
imp 1048 8
imp 1042 1049
imp 1050 8
imp 1051 461
imp 1052 8
imp 1053 8
imp 1036 1054
imp 1055 8
imp 1056 8
all 1057
imp 1058 8
imp 1059 8
all 1060
imp 1061 8
imp 1062 492
imp 1063 8
imp 1064 8
imp 65 1065
imp 1066 8
imp 1067 8
all 1068
imp 1069 8
imp 1070 8
all 1071
imp 1072 8
imp 87 1073
all 1074
imp 1075 8
imp 82 1076
imp 1077 8
imp 1078 8
imp 21 1079
imp 1080 8
imp 1081 8
all 1082
imp 1083 8
imp 1084 8
all 1085
imp 1086 8
imp 1087 492
imp 1088 8
imp 1089 8
imp 65 1090
imp 1091 8
imp 1092 8
all 1093
imp 1094 8
imp 1095 8
all 1096
imp 1097 8
imp 954 1098
all 1099
imp 1100 8
imp 950 1101
imp 1102 8
imp 1103 8
imp 21 1104
imp 1105 8
imp 1106 8
all 1107
imp 1108 8
imp 1109 8
all 1110
imp 1111 8
imp 1112 8
all 1113
imp 48 702
all 1115
imp 1116 8
imp 41 1117
imp 1118 8
imp 1119 8
imp 21 1120
imp 1121 8
imp 1122 8
all 1123
imp 1124 8
imp 1125 8
all 1126
imp 1127 8
imp 1128 8
all 1129
imp 1130 8
s 335
+ 1132 2
= 1133 91
imp 1134 8
all 1135
imp 1136 8
imp 1137 96
= 98 335
imp 1139 8
all 1140
imp 1141 8
v n23
= 104 1143
v n28
= 50 1145
imp 1146 8
all 1147
imp 1148 8
imp 1149 160
all 1150
all 1151
s 966
* 1153 4
s 1154
= 165 1155
imp 1156 8
all 1157
imp 1158 8
* 2 1155
+ 1160 44
= 12 1161
imp 1162 8
all 1163
imp 1164 8
imp 1165 8
imp 1159 1166
imp 1167 8
imp 1168 8
imp 1152 1169
imp 1170 8
imp 1171 8
imp 120 1172
imp 1173 8
imp 1174 8
all 1175
imp 1176 8
imp 1177 8
all 1178
imp 1179 8
imp 1180 277
imp 1181 8
imp 1182 8
imp 1144 1183
imp 1184 8
imp 1185 8
all 1186
imp 1187 8
imp 1188 8
all 1189
imp 1190 8
imp 1191 8
all 1192
imp 1193 8
imp 1194 8
all 1195
imp 1196 8
imp 1142 1197
imp 1198 8
imp 1138 1199
imp 1200 8
imp 1201 312
imp 1202 8
imp 1203 8
all 1204
imp 1205 8
imp 1206 435
imp 1207 8
imp 1208 8
all 1209
imp 1210 8
imp 1211 8
all 1212
imp 1213 8
* 164 343
s 1215
= 43 1216
imp 1217 8
all 1218
imp 1219 8
* 2 1216
+ 1221 4
= 88 1222
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
imp 1220 1227
imp 1228 8
imp 1229 461
imp 1230 8
imp 1231 8
imp 1214 1232
imp 1233 8
imp 1234 8
all 1235
imp 1236 8
imp 1237 8
all 1238
imp 1239 8
imp 1240 492
imp 1241 8
imp 1242 8
imp 65 1243
imp 1244 8
imp 1245 8
all 1246
imp 1247 8
imp 1248 8
all 1249
imp 1250 8
imp 87 1251
all 1252
imp 1253 8
imp 82 1254
imp 1255 8
imp 1256 8
imp 21 1257
imp 1258 8
imp 1259 8
all 1260
imp 1261 8
imp 1262 8
all 1263
imp 1264 8
imp 1265 492
imp 1266 8
imp 1267 8
imp 65 1268
imp 1269 8
imp 1270 8
all 1271
imp 1272 8
imp 1273 8
all 1274
imp 1275 8
imp 48 1276
all 1277
imp 1278 8
imp 41 1279
imp 1280 8
imp 1281 8
imp 21 1282
imp 1283 8
imp 1284 8
all 1285
imp 1286 8
imp 1287 8
all 1288
imp 1289 8
imp 1290 8
all 1291
imp 1292 8
all 1293
* 164 88
s 1295
= 43 1296
imp 1297 8
all 1298
imp 1299 8
* 2 1296
+ 1301 4
= 335 1302
imp 1303 8
all 1304
imp 1305 8
imp 1306 8
imp 1300 1307
imp 1308 8
imp 1309 461
imp 1310 8
imp 1311 8
imp 443 1312
imp 1313 8
imp 1314 8
all 1315
imp 1316 8
imp 1317 8
all 1318
imp 1319 8
imp 1320 492
imp 1321 8
imp 1322 8
imp 65 1323
imp 1324 8
imp 1325 8
all 1326
imp 1327 8
imp 1328 8
all 1329
imp 1330 8
imp 87 1331
all 1332
imp 1333 8
imp 82 1334
imp 1335 8
imp 1336 8
imp 21 1337
imp 1338 8
imp 1339 8
all 1340
imp 1341 8
imp 1342 8
all 1343
imp 1344 8
imp 1345 492
imp 1346 8
imp 1347 8
imp 65 1348
imp 1349 8
imp 1350 8
all 1351
imp 1352 8
imp 1353 8
all 1354
imp 1355 8
imp 48 1356
all 1357
imp 1358 8
imp 41 1359
imp 1360 8
imp 1361 8
imp 21 1362
imp 1363 8
imp 1364 8
all 1365
imp 1366 8
imp 1367 8
all 1368
imp 1369 8
imp 1370 8
all 1371
imp 1372 8
all 1373
all 1374
= 195 452
imp 1376 8
all 1377
imp 1378 8
imp 1379 8
imp 450 1380
imp 1381 8
imp 1382 461
imp 1383 8
imp 1384 8
imp 443 1385
imp 1386 8
imp 1387 8
all 1388
imp 1389 8
imp 1390 8
all 1391
imp 1392 8
imp 1393 492
imp 1394 8
imp 1395 8
imp 65 1396
imp 1397 8
imp 1398 8
all 1399
imp 1400 8
imp 1401 8
all 1402
imp 1403 8
imp 87 1404
all 1405
imp 1406 8
imp 82 1407
imp 1408 8
imp 1409 8
imp 21 1410
imp 1411 8
imp 1412 8
all 1413
imp 1414 8
imp 1415 8
all 1416
imp 1417 8
imp 1418 492
imp 1419 8
imp 1420 8
imp 65 1421
imp 1422 8
imp 1423 8
all 1424
imp 1425 8
imp 1426 8
all 1427
imp 1428 8
imp 48 1429
all 1430
imp 1431 8
imp 41 1432
imp 1433 8
imp 1434 8
imp 21 1435
imp 1436 8
imp 1437 8
all 1438
imp 1439 8
imp 1440 8
all 1441
imp 1442 8
imp 1443 8
all 1444
imp 1445 8
all 1446
all 1447
all 1448
hyp
mp 550 1450 1450
spec 549 22 1451
spec 1449 12 1452
spec 1375 4 1453
spec 1294 4 1454
spec 1131 4 1455
s 321
* 1457 4
s 1458
= 203 1459
imp 1460 8
all 1461
imp 1462 8
* 2 1459
+ 1464 25
= 12 1465
imp 1466 8
all 1467
imp 1468 8
imp 1469 8
imp 1463 1470
imp 1471 8
= 43 231
imp 1473 8
all 1474
imp 1475 8
* 319 4
s 1477
= 24 1478
imp 1479 8
all 1480
imp 1481 8
* 2 1478
+ 1483 22
= 12 1484
imp 1485 8
all 1486
imp 1487 8
imp 1488 8
imp 1482 1489
imp 1490 8
= 43 91
imp 1492 8
all 1493
imp 1494 8
imp 1495 1251
all 1496
imp 1497 8
imp 1491 1498
imp 1499 8
imp 1500 8
imp 21 1501
imp 1502 8
imp 1503 8
all 1504
imp 1505 8
imp 1506 8
all 1507
imp 1508 8
imp 1509 492
imp 1510 8
imp 1511 8
imp 65 1512
imp 1513 8
imp 1514 8
all 1515
imp 1516 8
imp 1517 8
all 1518
imp 1519 8
imp 1476 1520
all 1521
imp 1522 8
imp 1472 1523
imp 1524 8
imp 1525 8
imp 21 1526
imp 1527 8
imp 1528 8
all 1529
imp 1530 8
imp 1531 8
all 1532
imp 1533 8
= 24 1459
imp 1535 8
all 1536
imp 1537 8
+ 1464 22
= 12 1539
imp 1540 8
all 1541
imp 1542 8
imp 1543 8
imp 1538 1544
imp 1545 8
imp 1201 557
imp 1547 8
imp 1548 8
all 1549
imp 1550 8
imp 1551 435
imp 1552 8
imp 1553 8
all 1554
imp 1555 8
imp 1556 8
all 1557
imp 1558 8
imp 1559 1232
imp 1560 8
imp 1561 8
all 1562
imp 1563 8
imp 1564 8
all 1565
imp 1566 8
imp 1567 492
imp 1568 8
imp 1569 8
imp 65 1570
imp 1571 8
imp 1572 8
all 1573
imp 1574 8
imp 1575 8
all 1576
imp 1577 8
imp 1495 1578
all 1579
imp 1580 8
imp 1491 1581
imp 1582 8
imp 1583 8
imp 21 1584
imp 1585 8
imp 1586 8
all 1587
imp 1588 8
imp 1589 8
all 1590
imp 1591 8
imp 1592 492
imp 1593 8
imp 1594 8
imp 65 1595
imp 1596 8
imp 1597 8
all 1598
imp 1599 8
imp 1600 8
all 1601
imp 1602 8
imp 1476 1603
all 1604
imp 1605 8
imp 1546 1606
imp 1607 8
imp 1608 8
imp 21 1609
imp 1610 8
imp 1611 8
all 1612
imp 1613 8
imp 1614 8
all 1615
imp 1616 8
+ 4 22
= 1618 2
imp 1619 8
imp 1617 1620
imp 1621 8
imp 1622 8
imp 1534 1623
imp 1624 8
imp 1625 8
all 1626
imp 1627 8
imp 1628 8
all 1629
imp 1630 8
imp 255 756
imp 1632 8
imp 1633 8
imp 21 1634
imp 1635 8
imp 1636 8
all 1637
imp 1638 8
imp 1639 8
all 1640
imp 1641 8
imp 1642 8
all 1643
imp 48 1603
all 1645
imp 1646 8
imp 41 1647
imp 1648 8
imp 1649 8
imp 21 1650
imp 1651 8
imp 1652 8
all 1653
imp 1654 8
imp 1655 8
all 1656
imp 1657 8
imp 1658 8
all 1659
imp 1660 8
s 195
+ 1662 2
= 1663 91
imp 1664 8
all 1665
imp 1666 8
imp 1667 96
= 98 195
imp 1669 8
all 1670
imp 1671 8
= 104 974
v n29
= 50 1674
imp 1675 8
all 1676
imp 1677 8
imp 1678 160
all 1679
all 1680
s 121
* 1682 4
s 1683
= 165 1684
imp 1685 8
all 1686
imp 1687 8
* 2 1684
+ 1689 44
= 12 1690
imp 1691 8
all 1692
imp 1693 8
imp 1694 8
imp 1688 1695
imp 1696 8
imp 1697 8
imp 1681 1698
imp 1699 8
imp 1700 8
imp 120 1701
imp 1702 8
imp 1703 8
all 1704
imp 1705 8
imp 1706 8
all 1707
imp 1708 8
imp 1709 277
imp 1710 8
imp 1711 8
imp 1673 1712
imp 1713 8
imp 1714 8
all 1715
imp 1716 8
imp 1717 8
all 1718
imp 1719 8
imp 1720 8
all 1721
imp 1722 8
imp 1723 8
all 1724
imp 1725 8
imp 1672 1726
imp 1727 8
imp 1668 1728
imp 1729 8
imp 1730 557
imp 1731 8
imp 1732 8
all 1733
imp 1734 8
imp 1735 435
imp 1736 8
imp 1737 8
all 1738
imp 1739 8
imp 1740 8
all 1741
imp 1742 8
imp 1743 1312
imp 1744 8
imp 1745 8
all 1746
imp 1747 8
imp 1748 8
all 1749
imp 1750 8
imp 1751 492
imp 1752 8
imp 1753 8
imp 65 1754
imp 1755 8
imp 1756 8
all 1757
imp 1758 8
imp 1759 8
all 1760
imp 1761 8
imp 87 1762
all 1763
imp 1764 8
imp 82 1765
imp 1766 8
imp 1767 8
imp 21 1768
imp 1769 8
imp 1770 8
all 1771
imp 1772 8
imp 1773 8
all 1774
imp 1775 8
imp 1776 492
imp 1777 8
imp 1778 8
imp 65 1779
imp 1780 8
imp 1781 8
all 1782
imp 1783 8
imp 1784 8
all 1785
imp 1786 8
imp 48 1787
all 1788
imp 1789 8
imp 41 1790
imp 1791 8
imp 1792 8
imp 21 1793
imp 1794 8
imp 1795 8
all 1796
imp 1797 8
imp 1798 8
all 1799
imp 1800 8
imp 1801 8
all 1802
imp 1803 8
all 1804
* 164 335
s 1806
= 43 1807
imp 1808 8
all 1809
imp 1810 8
* 2 1807
+ 1812 4
= 195 1813
imp 1814 8
all 1815
imp 1816 8
imp 1817 8
imp 1811 1818
imp 1819 8
imp 1820 461
imp 1821 8
imp 1822 8
imp 570 1823
imp 1824 8
imp 1825 8
all 1826
imp 1827 8
imp 1828 8
all 1829
imp 1830 8
imp 1831 492
imp 1832 8
imp 1833 8
imp 65 1834
imp 1835 8
imp 1836 8
all 1837
imp 1838 8
imp 1839 8
all 1840
imp 1841 8
imp 87 1842
all 1843
imp 1844 8
imp 82 1845
imp 1846 8
imp 1847 8
imp 21 1848
imp 1849 8
imp 1850 8
all 1851
imp 1852 8
imp 1853 8
all 1854
imp 1855 8
imp 1856 492
imp 1857 8
imp 1858 8
imp 65 1859
imp 1860 8
imp 1861 8
all 1862
imp 1863 8
imp 1864 8
all 1865
imp 1866 8
imp 48 1867
all 1868
imp 1869 8
imp 41 1870
imp 1871 8
imp 1872 8
imp 21 1873
imp 1874 8
imp 1875 8
all 1876
imp 1877 8
imp 1878 8
all 1879
imp 1880 8
imp 1881 8
all 1882
imp 1883 8
all 1884
all 1885
= 105 452
imp 1887 8
all 1888
imp 1889 8
imp 1890 8
imp 450 1891
imp 1892 8
imp 1893 461
imp 1894 8
imp 1895 8
imp 570 1896
imp 1897 8
imp 1898 8
all 1899
imp 1900 8
imp 1901 8
all 1902
imp 1903 8
imp 1904 492
imp 1905 8
imp 1906 8
imp 65 1907
imp 1908 8
imp 1909 8
all 1910
imp 1911 8
imp 1912 8
all 1913
imp 1914 8
imp 87 1915
all 1916
imp 1917 8
imp 82 1918
imp 1919 8
imp 1920 8
imp 21 1921
imp 1922 8
imp 1923 8
all 1924
imp 1925 8
imp 1926 8
all 1927
imp 1928 8
imp 1929 492
imp 1930 8
imp 1931 8
imp 65 1932
imp 1933 8
imp 1934 8
all 1935
imp 1936 8
imp 1937 8
all 1938
imp 1939 8
imp 48 1940
all 1941
imp 1942 8
imp 41 1943
imp 1944 8
imp 1945 8
imp 21 1946
imp 1947 8
imp 1948 8
all 1949
imp 1950 8
imp 1951 8
all 1952
imp 1953 8
imp 1954 8
all 1955
imp 1956 8
all 1957
all 1958
all 1959
mp 636 1450 1450
spec 635 25 1961
spec 1960 22 1962
spec 1886 12 1963
spec 1805 12 1964
spec 1661 12 1965
s 231
* 1967 4
s 1968
= 203 1969
imp 1970 8
all 1971
imp 1972 8
* 2 1969
+ 1974 25
= 12 1975
imp 1976 8
all 1977
imp 1978 8
imp 1979 8
imp 1973 1980
imp 1981 8
v n9
= 43 1983
imp 1984 8
all 1985
imp 1986 8
= 24 381
imp 1988 8
all 1989
imp 1990 8
+ 386 22
= 12 1992
imp 1993 8
all 1994
imp 1995 8
imp 1996 8
imp 1991 1997
imp 1998 8
= 43 795
imp 2000 8
all 2001
imp 2002 8
imp 1730 312
imp 2004 8
imp 2005 8
all 2006
imp 2007 8
imp 2008 435
imp 2009 8
imp 2010 8
all 2011
imp 2012 8
imp 2013 8
all 2014
imp 2015 8
imp 2016 1312
imp 2017 8
imp 2018 8
all 2019
imp 2020 8
imp 2021 8
all 2022
imp 2023 8
imp 2024 492
imp 2025 8
imp 2026 8
imp 65 2027
imp 2028 8
imp 2029 8
all 2030
imp 2031 8
imp 2032 8
all 2033
imp 2034 8
imp 2003 2035
all 2036
imp 2037 8
imp 1999 2038
imp 2039 8
imp 2040 8
imp 21 2041
imp 2042 8
imp 2043 8
all 2044
imp 2045 8
imp 2046 8
all 2047
imp 2048 8
imp 2049 492
imp 2050 8
imp 2051 8
imp 65 2052
imp 2053 8
imp 2054 8
all 2055
imp 2056 8
imp 2057 8
all 2058
imp 2059 8
imp 1987 2060
all 2061
imp 2062 8
imp 1982 2063
imp 2064 8
imp 2065 8
imp 21 2066
imp 2067 8
imp 2068 8
all 2069
imp 2070 8
imp 2071 8
all 2072
imp 2073 8
= 24 1969
imp 2075 8
all 2076
imp 2077 8
+ 1974 22
= 12 2079
imp 2080 8
all 2081
imp 2082 8
imp 2083 8
imp 2078 2084
imp 2085 8
imp 2003 1762
all 2087
imp 2088 8
imp 1999 2089
imp 2090 8
imp 2091 8
imp 21 2092
imp 2093 8
imp 2094 8
all 2095
imp 2096 8
imp 2097 8
all 2098
imp 2099 8
imp 2100 492
imp 2101 8
imp 2102 8
imp 65 2103
imp 2104 8
imp 2105 8
all 2106
imp 2107 8
imp 2108 8
all 2109
imp 2110 8
imp 1987 2111
all 2112
imp 2113 8
imp 2086 2114
imp 2115 8
imp 2116 8
imp 21 2117
imp 2118 8
imp 2119 8
all 2120
imp 2121 8
imp 2122 8
all 2123
imp 2124 8
+ 4 25
= 2126 2
imp 2127 8
imp 2125 2128
imp 2129 8
imp 2130 8
imp 2074 2131
imp 2132 8
imp 2133 8
all 2134
imp 2135 8
imp 2136 8
all 2137
imp 2138 8
= 165 1459
imp 2140 8
all 2141
imp 2142 8
+ 1464 44
= 12 2144
imp 2145 8
all 2146
imp 2147 8
imp 2148 8
imp 2143 2149
imp 2150 8
imp 2151 1523
imp 2152 8
imp 2153 8
imp 21 2154
imp 2155 8
imp 2156 8
all 2157
imp 2158 8
imp 2159 8
all 2160
imp 2161 8
+ 12 22
= 2163 2
imp 2164 8
imp 1617 2165
imp 2166 8
imp 2167 8
imp 2162 2168
imp 2169 8
imp 2170 8
all 2171
imp 2172 8
spec 2137 4 1450
imp 728 705
imp 2175 8
imp 2176 8
imp 21 2177
imp 2178 8
imp 2179 8
all 2180
imp 2181 8
imp 2182 8
all 2183
imp 2184 8
+ 4 12
= 2186 2
imp 2187 8
imp 1642 2188
imp 2189 8
imp 2190 8
imp 2185 2191
imp 2192 8
spec 2171 2 1450
mp 2185 1450 1450
mp 1642 1450 1450
imp 653 911
imp 2197 8
imp 2198 8
imp 21 2199
imp 2200 8
imp 2201 8
all 2202
imp 2203 8
imp 2204 8
all 2205
imp 2206 8
= 44 299
imp 2208 8
all 2209
imp 2210 8
imp 1472 1606
imp 2212 8
imp 2213 8
imp 21 2214
imp 2215 8
imp 2216 8
all 2217
imp 2218 8
imp 2219 8
all 2220
imp 2221 8
* 164 91
s 2223
= 50 2224
imp 2225 8
all 2226
imp 2227 8
* 2 2224
+ 2229 12
= 795 2230
imp 2231 8
all 2232
imp 2233 8
imp 2234 8
imp 2228 2235
imp 2236 8
= 320 44
imp 2238 8
all 2239
imp 2240 8
imp 2241 96
= 789 318
imp 2243 8
all 2244
imp 2245 8
= 794 333
imp 371 865
imp 2248 8
imp 2249 8
imp 2247 2250
imp 2251 8
imp 2252 8
all 2253
imp 2254 8
imp 2255 8
all 2256
imp 2257 8
imp 2258 8
all 2259
imp 2260 8
imp 2261 8
all 2262
imp 2263 8
imp 2246 2264
imp 2265 8
imp 2242 2266
imp 2267 8
imp 2268 461
imp 2269 8
imp 2270 8
imp 2237 2271
imp 2272 8
imp 2273 8
all 2274
imp 2275 8
imp 2276 8
all 2277
imp 2278 8
imp 2279 492
imp 2280 8
imp 2281 8
imp 65 2282
imp 2283 8
imp 2284 8
all 2285
imp 2286 8
imp 2287 8
all 2288
imp 2289 8
imp 1476 2290
all 2291
imp 2292 8
imp 1546 2293
imp 2294 8
imp 2295 8
imp 21 2296
imp 2297 8
imp 2298 8
all 2299
imp 2300 8
imp 2301 8
all 2302
imp 2303 8
imp 2304 924
imp 2222 2305
imp 2162 2306
imp 2211 2307
= 239 299
imp 2309 8
all 2310
imp 2311 8
+ 240 2
= 2313 1969
imp 2314 8
all 2315
imp 2316 8
+ 1974 239
= 12 2318
imp 2319 8
all 2320
imp 2321 8
imp 2322 8
imp 2317 2323
imp 2324 8
imp 2325 2063
imp 2326 8
imp 2327 8
imp 21 2328
imp 2329 8
imp 2330 8
all 2331
imp 2332 8
imp 2333 8
all 2334
imp 2335 8
imp 1982 2114
imp 2337 8
imp 2338 8
imp 21 2339
imp 2340 8
imp 2341 8
all 2342
imp 2343 8
imp 2344 8
all 2345
imp 2346 8
* 164 795
s 2348
= 50 2349
imp 2350 8
all 2351
imp 2352 8
* 2 2349
+ 2354 12
= 333 2355
imp 2356 8
all 2357
imp 2358 8
imp 2359 8
imp 2353 2360
imp 2361 8
+ 379 2
= 2363 44
imp 2364 8
all 2365
imp 2366 8
imp 2367 96
= 789 91
imp 2369 8
all 2370
imp 2371 8
= 794 103
= 165 205
imp 2374 8
all 2375
imp 2376 8
+ 210 44
= 12 2378
imp 2379 8
all 2380
imp 2381 8
imp 2382 8
imp 2377 2383
imp 2384 8
imp 2385 8
imp 202 2386
imp 2387 8
imp 2388 8
imp 120 2389
imp 2390 8
imp 2391 8
all 2392
imp 2393 8
imp 2394 8
all 2395
imp 2396 8
imp 2397 865
imp 2398 8
imp 2399 8
imp 2373 2400
imp 2401 8
imp 2402 8
all 2403
imp 2404 8
imp 2405 8
all 2406
imp 2407 8
imp 2408 8
all 2409
imp 2410 8
imp 2411 8
all 2412
imp 2413 8
imp 2372 2414
imp 2415 8
imp 2368 2416
imp 2417 8
imp 2418 461
imp 2419 8
imp 2420 8
imp 2362 2421
imp 2422 8
imp 2423 8
all 2424
imp 2425 8
imp 2426 8
all 2427
imp 2428 8
imp 2429 492
imp 2430 8
imp 2431 8
imp 65 2432
imp 2433 8
imp 2434 8
all 2435
imp 2436 8
imp 2437 8
all 2438
imp 2439 8
imp 1987 2440
all 2441
imp 2442 8
imp 2086 2443
imp 2444 8
imp 2445 8
imp 21 2446
imp 2447 8
imp 2448 8
all 2449
imp 2450 8
imp 2451 8
all 2452
imp 2453 8
+ 22 2
= 2455 4
imp 2454 2456
imp 2347 2457
imp 2336 2458
imp 2312 2459
all 2460
= 321 299
imp 2462 8
all 2463
imp 2464 8
s 1983
* 2466 4
s 2467
= 165 2468
imp 2469 8
all 2470
imp 2471 8
* 2 2468
+ 2473 44
= 12 2474
imp 2475 8
all 2476
imp 2477 8
imp 2478 8
imp 2472 2479
imp 2480 8
= 43 66
imp 2482 8
all 2483
imp 2484 8
s 795
* 2486 4
s 2487
= 24 2488
imp 2489 8
all 2490
imp 2491 8
* 2 2488
+ 2493 22
= 12 2494
imp 2495 8
all 2496
imp 2497 8
imp 2498 8
imp 2492 2499
imp 2500 8
= 43 333
imp 2502 8
all 2503
imp 2504 8
s 105
+ 2506 2
= 2507 91
imp 2508 8
all 2509
imp 2510 8
imp 2511 96
= 98 105
imp 2513 8
all 2514
imp 2515 8
= 104 166
v n30
= 50 2518
imp 2519 8
all 2520
imp 2521 8
imp 2522 160
all 2523
all 2524
s 1145
* 2526 4
s 2527
= 165 2528
imp 2529 8
all 2530
imp 2531 8
* 2 2528
+ 2533 44
= 12 2534
imp 2535 8
all 2536
imp 2537 8
imp 2538 8
imp 2532 2539
imp 2540 8
imp 2541 8
imp 2525 2542
imp 2543 8
imp 2544 8
imp 120 2545
imp 2546 8
imp 2547 8
all 2548
imp 2549 8
imp 2550 8
all 2551
imp 2552 8
imp 2553 277
imp 2554 8
imp 2555 8
imp 2517 2556
imp 2557 8
imp 2558 8
all 2559
imp 2560 8
imp 2561 8
all 2562
imp 2563 8
imp 2564 8
all 2565
imp 2566 8
imp 2567 8
all 2568
imp 2569 8
imp 2516 2570
imp 2571 8
imp 2512 2572
imp 2573 8
imp 2574 312
imp 2575 8
imp 2576 8
all 2577
imp 2578 8
imp 2579 435
imp 2580 8
imp 2581 8
all 2582
imp 2583 8
imp 2584 8
all 2585
imp 2586 8
imp 2587 1823
imp 2588 8
imp 2589 8
all 2590
imp 2591 8
imp 2592 8
all 2593
imp 2594 8
imp 2595 492
imp 2596 8
imp 2597 8
imp 65 2598
imp 2599 8
imp 2600 8
all 2601
imp 2602 8
imp 2603 8
all 2604
imp 2605 8
imp 2505 2606
all 2607
imp 2608 8
imp 2501 2609
imp 2610 8
imp 2611 8
imp 21 2612
imp 2613 8
imp 2614 8
all 2615
imp 2616 8
imp 2617 8
all 2618
imp 2619 8
imp 2620 492
imp 2621 8
imp 2622 8
imp 65 2623
imp 2624 8
imp 2625 8
all 2626
imp 2627 8
imp 2628 8
all 2629
imp 2630 8
imp 2485 2631
all 2632
imp 2633 8
imp 2481 2634
imp 2635 8
imp 2636 8
imp 21 2637
imp 2638 8
imp 2639 8
all 2640
imp 2641 8
imp 2642 8
all 2643
imp 2644 8
= 203 2468
imp 2646 8
all 2647
imp 2648 8
+ 2473 25
= 12 2650
imp 2651 8
all 2652
imp 2653 8
imp 2654 8
imp 2649 2655
imp 2656 8
imp 2574 557
imp 2658 8
imp 2659 8
all 2660
imp 2661 8
imp 2662 435
imp 2663 8
imp 2664 8
all 2665
imp 2666 8
imp 2667 8
all 2668
imp 2669 8
imp 2670 1823
imp 2671 8
imp 2672 8
all 2673
imp 2674 8
imp 2675 8
all 2676
imp 2677 8
imp 2678 492
imp 2679 8
imp 2680 8
imp 65 2681
imp 2682 8
imp 2683 8
all 2684
imp 2685 8
imp 2686 8
all 2687
imp 2688 8
imp 2505 2689
all 2690
imp 2691 8
imp 2501 2692
imp 2693 8
imp 2694 8
imp 21 2695
imp 2696 8
imp 2697 8
all 2698
imp 2699 8
imp 2700 8
all 2701
imp 2702 8
imp 2703 492
imp 2704 8
imp 2705 8
imp 65 2706
imp 2707 8
imp 2708 8
all 2709
imp 2710 8
imp 2711 8
all 2712
imp 2713 8
imp 2485 2714
all 2715
imp 2716 8
imp 2657 2717
imp 2718 8
imp 2719 8
imp 21 2720
imp 2721 8
imp 2722 8
all 2723
imp 2724 8
imp 2725 8
all 2726
imp 2727 8
= 24 2468
imp 2729 8
all 2730
imp 2731 8
+ 2473 22
= 12 2733
imp 2734 8
all 2735
imp 2736 8
imp 2737 8
imp 2732 2738
imp 2739 8
* 164 333
s 2741
= 50 2742
imp 2743 8
all 2744
imp 2745 8
* 2 2742
+ 2747 12
= 103 2748
imp 2749 8
all 2750
imp 2751 8
imp 2752 8
imp 2746 2753
imp 2754 8
+ 2486 2
= 2756 44
imp 2757 8
all 2758
imp 2759 8
imp 2760 96
= 789 795
imp 2762 8
all 2763
imp 2764 8
= 794 444
= 50 105
imp 2767 8
all 2768
imp 2769 8
imp 2770 160
all 2771
all 2772
* 1132 4
s 2774
= 165 2775
imp 2776 8
all 2777
imp 2778 8
* 2 2775
+ 2780 44
= 12 2781
imp 2782 8
all 2783
imp 2784 8
imp 2785 8
imp 2779 2786
imp 2787 8
imp 2788 8
imp 2773 2789
imp 2790 8
imp 2791 8
imp 120 2792
imp 2793 8
imp 2794 8
all 2795
imp 2796 8
imp 2797 8
all 2798
imp 2799 8
imp 2800 865
imp 2801 8
imp 2802 8
imp 2766 2803
imp 2804 8
imp 2805 8
all 2806
imp 2807 8
imp 2808 8
all 2809
imp 2810 8
imp 2811 8
all 2812
imp 2813 8
imp 2814 8
all 2815
imp 2816 8
imp 2765 2817
imp 2818 8
imp 2761 2819
imp 2820 8
imp 2821 461
imp 2822 8
imp 2823 8
imp 2755 2824
imp 2825 8
imp 2826 8
all 2827
imp 2828 8
imp 2829 8
all 2830
imp 2831 8
imp 2832 492
imp 2833 8
imp 2834 8
imp 65 2835
imp 2836 8
imp 2837 8
all 2838
imp 2839 8
imp 2840 8
all 2841
imp 2842 8
imp 2485 2843
all 2844
imp 2845 8
imp 2740 2846
imp 2847 8
imp 2848 8
imp 21 2849
imp 2850 8
imp 2851 8
all 2852
imp 2853 8
imp 2854 8
all 2855
imp 2856 8
imp 2857 924
imp 2728 2858
imp 2645 2859
imp 2465 2860
all 2861
all 2862
* 164 195
s 2864
= 43 2865
imp 2866 8
all 2867
imp 2868 8
* 2 2865
+ 2870 4
= 105 2871
imp 2872 8
all 2873
imp 2874 8
imp 2875 8
imp 2869 2876
imp 2877 8
imp 2878 461
imp 2879 8
imp 2880 8
imp 443 2881
imp 2882 8
imp 2883 8
all 2884
imp 2885 8
imp 2886 8
all 2887
imp 2888 8
imp 2889 492
imp 2890 8
imp 2891 8
imp 65 2892
imp 2893 8
imp 2894 8
all 2895
imp 2896 8
imp 2897 8
all 2898
imp 2899 8
imp 677 2900
all 2901
imp 2902 8
imp 673 2903
imp 2904 8
imp 2905 8
imp 21 2906
imp 2907 8
imp 2908 8
all 2909
imp 2910 8
imp 2911 8
all 2912
imp 2913 8
imp 2914 492
imp 2915 8
imp 2916 8
imp 65 2917
imp 2918 8
imp 2919 8
all 2920
imp 2921 8
imp 2922 8
all 2923
imp 2924 8
imp 657 2925
all 2926
imp 2927 8
imp 653 2928
imp 2929 8
imp 2930 8
imp 21 2931
imp 2932 8
imp 2933 8
all 2934
imp 2935 8
imp 2936 8
all 2937
imp 2938 8
imp 570 2881
imp 2940 8
imp 2941 8
all 2942
imp 2943 8
imp 2944 8
all 2945
imp 2946 8
imp 2947 492
imp 2948 8
imp 2949 8
imp 65 2950
imp 2951 8
imp 2952 8
all 2953
imp 2954 8
imp 2955 8
all 2956
imp 2957 8
imp 677 2958
all 2959
imp 2960 8
imp 673 2961
imp 2962 8
imp 2963 8
imp 21 2964
imp 2965 8
imp 2966 8
all 2967
imp 2968 8
imp 2969 8
all 2970
imp 2971 8
imp 2972 492
imp 2973 8
imp 2974 8
imp 65 2975
imp 2976 8
imp 2977 8
all 2978
imp 2979 8
imp 2980 8
all 2981
imp 2982 8
imp 657 2983
all 2984
imp 2985 8
imp 728 2986
imp 2987 8
imp 2988 8
imp 21 2989
imp 2990 8
imp 2991 8
all 2992
imp 2993 8
imp 2994 8
all 2995
imp 2996 8
= 50 1038
imp 2998 8
all 2999
imp 3000 8
+ 1043 12
= 444 3002
imp 3003 8
all 3004
imp 3005 8
imp 3006 8
imp 3001 3007
imp 3008 8
imp 3009 889
imp 3010 8
imp 3011 8
all 3012
imp 3013 8
imp 3014 8
all 3015
imp 3016 8
imp 3017 492
imp 3018 8
imp 3019 8
imp 65 3020
imp 3021 8
imp 3022 8
all 3023
imp 3024 8
imp 3025 8
all 3026
imp 3027 8
imp 657 3028
all 3029
imp 3030 8
imp 255 3031
imp 3032 8
imp 3033 8
imp 21 3034
imp 3035 8
imp 3036 8
all 3037
imp 3038 8
imp 3039 8
all 3040
imp 3041 8
imp 3042 924
imp 2997 3043
imp 2939 3044
imp 641 3045
all 3046
all 3047
all 3048
= 1143 452
imp 3050 8
all 3051
imp 3052 8
imp 3053 8
imp 450 3054
imp 3055 8
imp 3056 461
imp 3057 8
imp 3058 8
imp 443 3059
imp 3060 8
imp 3061 8
all 3062
imp 3063 8
imp 3064 8
all 3065
imp 3066 8
imp 3067 492
imp 3068 8
imp 3069 8
imp 65 3070
imp 3071 8
imp 3072 8
all 3073
imp 3074 8
imp 3075 8
all 3076
imp 3077 8
imp 677 3078
all 3079
imp 3080 8
imp 673 3081
imp 3082 8
imp 3083 8
imp 21 3084
imp 3085 8
imp 3086 8
all 3087
imp 3088 8
imp 3089 8
all 3090
imp 3091 8
imp 3092 492
imp 3093 8
imp 3094 8
imp 65 3095
imp 3096 8
imp 3097 8
all 3098
imp 3099 8
imp 3100 8
all 3101
imp 3102 8
imp 657 3103
all 3104
imp 3105 8
imp 653 3106
imp 3107 8
imp 3108 8
imp 21 3109
imp 3110 8
imp 3111 8
all 3112
imp 3113 8
imp 3114 8
all 3115
imp 3116 8
imp 570 3059
imp 3118 8
imp 3119 8
all 3120
imp 3121 8
imp 3122 8
all 3123
imp 3124 8
imp 3125 492
imp 3126 8
imp 3127 8
imp 65 3128
imp 3129 8
imp 3130 8
all 3131
imp 3132 8
imp 3133 8
all 3134
imp 3135 8
imp 677 3136
all 3137
imp 3138 8
imp 673 3139
imp 3140 8
imp 3141 8
imp 21 3142
imp 3143 8
imp 3144 8
all 3145
imp 3146 8
imp 3147 8
all 3148
imp 3149 8
imp 3150 492
imp 3151 8
imp 3152 8
imp 65 3153
imp 3154 8
imp 3155 8
all 3156
imp 3157 8
imp 3158 8
all 3159
imp 3160 8
imp 657 3161
all 3162
imp 3163 8
imp 728 3164
imp 3165 8
imp 3166 8
imp 21 3167
imp 3168 8
imp 3169 8
all 3170
imp 3171 8
imp 3172 8
all 3173
imp 3174 8
= 343 775
imp 3176 8
all 3177
imp 3178 8
imp 3179 8
imp 773 3180
imp 3181 8
imp 3182 889
imp 3183 8
imp 3184 8
all 3185
imp 3186 8
imp 3187 8
all 3188
imp 3189 8
imp 3190 492
imp 3191 8
imp 3192 8
imp 65 3193
imp 3194 8
imp 3195 8
all 3196
imp 3197 8
imp 3198 8
all 3199
imp 3200 8
imp 657 3201
all 3202
imp 3203 8
imp 255 3204
imp 3205 8
imp 3206 8
imp 21 3207
imp 3208 8
imp 3209 8
all 3210
imp 3211 8
imp 3212 8
all 3213
imp 3214 8
imp 3215 924
imp 3175 3216
imp 3117 3217
imp 641 3218
all 3219
all 3220
all 3221
all 3222
mp 934 1450 1450
spec 933 44 3224
spec 3223 25 3225
spec 3049 22 3226
spec 2863 4 3227
spec 2461 2 3228
spec 2308 12 3229
mp 641 3230 1450
mp 2185 3231 1450
mp 1642 3232 1450
mp 2207 3233 1450
mp 2187 2196 3234
intro 3235
mp 2190 2195 3236
intro 3237
mp 2193 2194 3238
intro 3239
mp 2173 2174 3240
intro 3241
mp 2139 1450 3242
intro 3243
gen 3244
mp 1644 1966 3245
intro 3246
dne 3247
mp 1631 1450 3248
intro 3249
gen 3250
mp 1114 1456 3251
intro 3252
dne 3253
intro 3254
intro 3255
gen 3256
gen 3257
gen 3258
gen 3259
intro 3260
intro 3261
intro 3262
intro 3263
intro 1450
mp 935 3264 3265
intro 3266
mp 637 3267 3265
intro 3268
mp 551 3269 3265"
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
