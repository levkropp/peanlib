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
  peanis_table% "v n2
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
+ 9 1
v n1
* 9 11
s 12
= 10 13
imp 14 4
all 15
imp 16 4
* 1 13
+ 18 8
= 0 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 17 24
imp 25 4
v n3
s 27
+ 28 1
v n4
s 30
* 31 11
s 32
= 29 33
imp 34 4
all 35
imp 36 4
* 1 33
+ 38 27
= 0 39
imp 40 4
all 41
imp 42 4
imp 43 4
imp 37 44
imp 45 4
s 11
+ 47 1
v n5
= 48 49
imp 50 4
all 51
imp 52 4
s 0
+ 54 1
* 28 30
s 56
= 55 57
imp 58 4
all 59
imp 60 4
* 1 57
+ 62 0
= 49 63
imp 64 4
all 65
imp 66 4
imp 67 4
imp 61 68
imp 69 4
s 49
v n10
* 71 72
s 73
= 55 74
imp 75 4
all 76
imp 77 4
v n11
* 1 74
+ 80 0
= 79 81
imp 82 4
all 83
imp 84 4
imp 85 4
imp 78 86
imp 87 4
v n9
s 89
+ 90 1
= 91 49
imp 92 4
all 93
imp 94 4
= 1 8
imp 95 96
+ 49 1
= 98 89
imp 99 4
all 100
imp 101 4
v n8
+ 103 27
v n12
= 104 105
s 9
+ 107 1
= 108 13
imp 109 4
all 110
imp 111 4
+ 18 9
= 0 113
imp 114 4
all 115
imp 116 4
imp 117 4
imp 112 118
imp 119 4
v n17
= 55 121
imp 122 4
all 123
imp 124 4
* 54 27
s 126
= 48 127
imp 128 4
all 129
imp 130 4
* 1 127
+ 132 11
= 30 133
imp 134 4
all 135
imp 136 4
imp 137 4
imp 131 138
imp 139 4
* 54 11
s 141
+ 142 1
s 54
* 144 27
s 145
= 143 146
imp 147 4
all 148
imp 149 4
* 1 146
+ 151 141
= 30 152
imp 153 4
all 154
imp 155 4
imp 156 4
imp 150 157
imp 158 4
imp 140 159
imp 125 160
all 161
all 162
+ 71 1
v n15
s 165
* 166 11
s 167
= 164 168
imp 169 4
all 170
imp 171 4
* 1 168
+ 173 49
= 0 174
imp 175 4
all 176
imp 177 4
imp 178 4
imp 172 179
imp 180 4
imp 181 4
imp 163 182
imp 183 4
imp 184 4
imp 120 185
imp 186 4
imp 187 4
all 188
imp 189 4
imp 190 4
all 191
imp 192 4
v n13
= 55 194
imp 195 4
all 196
imp 197 4
imp 198 160
all 199
all 200
+ 31 1
s 79
* 203 11
s 204
= 202 205
imp 206 4
all 207
imp 208 4
* 1 205
+ 210 30
= 0 211
imp 212 4
all 213
imp 214 4
imp 215 4
imp 209 216
imp 217 4
imp 218 4
imp 201 219
imp 220 4
imp 221 4
imp 120 222
imp 223 4
imp 224 4
all 225
imp 226 4
imp 227 4
all 228
imp 229 4
= 55 103
imp 231 4
all 232
imp 233 4
imp 234 160
all 235
all 236
v n6
s 238
* 239 11
s 240
= 29 241
imp 242 4
all 243
imp 244 4
* 1 241
+ 246 27
= 0 247
imp 248 4
all 249
imp 250 4
imp 251 4
imp 245 252
imp 253 4
imp 254 4
imp 237 255
imp 256 4
imp 257 4
imp 120 258
imp 259 4
imp 260 4
all 261
imp 262 4
imp 263 4
all 264
imp 265 4
* 11 1
* 267 30
= 268 0
imp 269 4
imp 266 270
imp 271 4
imp 272 4
imp 230 273
imp 274 4
imp 275 4
imp 193 276
imp 277 4
imp 278 4
imp 106 279
imp 280 4
imp 281 4
all 282
imp 283 4
imp 284 4
all 285
imp 286 4
imp 287 4
all 288
imp 289 4
imp 290 4
all 291
imp 292 4
imp 102 293
imp 294 4
imp 97 295
imp 296 4
= 0 267
imp 298 4
imp 297 299
imp 300 4
imp 301 4
imp 88 302
imp 303 4
imp 304 4
all 305
imp 306 4
imp 307 4
all 308
imp 309 4
+ 0 11
s 311
+ 312 1
s 28
* 314 30
s 315
= 313 316
imp 317 4
all 318
imp 319 4
* 1 316
+ 321 311
= 49 322
imp 323 4
all 324
imp 325 4
imp 326 4
imp 320 327
imp 328 4
imp 329 4
imp 310 330
imp 331 4
imp 332 4
imp 70 333
imp 334 4
imp 335 4
all 336
imp 337 4
imp 338 4
all 339
imp 340 4
imp 53 341
all 342
imp 343 4
imp 46 344
imp 345 4
imp 346 4
imp 26 347
imp 348 4
imp 349 4
all 350
imp 351 4
imp 352 4
all 353
imp 354 4
= 202 241
imp 356 4
all 357
imp 358 4
+ 246 30
= 0 360
imp 361 4
all 362
imp 363 4
imp 364 4
imp 359 365
imp 366 4
v n7
= 48 368
imp 369 4
all 370
imp 371 4
= 29 205
imp 373 4
all 374
imp 375 4
+ 210 27
= 0 377
imp 378 4
all 379
imp 380 4
imp 381 4
imp 376 382
imp 383 4
= 48 105
imp 385 4
all 386
imp 387 4
v n19
s 389
+ 390 1
= 391 194
imp 392 4
all 393
imp 394 4
imp 395 96
+ 194 1
= 397 389
imp 398 4
all 399
imp 400 4
v n16
+ 402 27
v n22
= 403 404
v n27
= 55 406
imp 407 4
all 408
imp 409 4
imp 410 160
all 411
all 412
v n25
s 414
* 415 11
s 416
= 164 417
imp 418 4
all 419
imp 420 4
* 1 417
+ 422 49
= 0 423
imp 424 4
all 425
imp 426 4
imp 427 4
imp 421 428
imp 429 4
imp 430 4
imp 413 431
imp 432 4
imp 433 4
imp 120 434
imp 435 4
imp 436 4
all 437
imp 438 4
imp 439 4
all 440
imp 441 4
v n21
= 55 443
imp 444 4
all 445
imp 446 4
imp 447 160
all 448
all 449
* 390 11
s 451
= 202 452
imp 453 4
all 454
imp 455 4
* 1 452
+ 457 30
= 0 458
imp 459 4
all 460
imp 461 4
imp 462 4
imp 456 463
imp 464 4
imp 465 4
imp 450 466
imp 467 4
imp 468 4
imp 120 469
imp 470 4
imp 471 4
all 472
imp 473 4
imp 474 4
all 475
imp 476 4
imp 477 273
imp 478 4
imp 479 4
imp 442 480
imp 481 4
imp 482 4
imp 405 483
imp 484 4
imp 485 4
all 486
imp 487 4
imp 488 4
all 489
imp 490 4
imp 491 4
all 492
imp 493 4
imp 494 4
all 495
imp 496 4
imp 401 497
imp 498 4
imp 396 499
imp 500 4
= 194 2
imp 502 4
all 503
imp 504 4
= 0 1
imp 505 506
imp 505 4
= 0 8
imp 508 509
imp 510 4
imp 507 511
imp 512 4
imp 513 4
imp 501 514
imp 515 4
imp 516 4
all 517
imp 518 4
s 105
+ 520 1
= 521 368
imp 522 4
all 523
imp 524 4
imp 525 96
+ 368 1
= 527 105
imp 528 4
all 529
imp 530 4
+ 72 27
= 532 165
v n20
= 55 534
imp 535 4
all 536
imp 537 4
imp 538 160
all 539
all 540
v n18
s 542
* 543 11
s 544
= 164 545
imp 546 4
all 547
imp 548 4
* 1 545
+ 550 49
= 0 551
imp 552 4
all 553
imp 554 4
imp 555 4
imp 549 556
imp 557 4
imp 558 4
imp 541 559
imp 560 4
imp 561 4
imp 120 562
imp 563 4
imp 564 4
all 565
imp 566 4
imp 567 4
all 568
imp 569 4
= 55 165
imp 571 4
all 572
imp 573 4
imp 574 160
all 575
all 576
s 194
* 578 11
s 579
= 202 580
imp 581 4
all 582
imp 583 4
* 1 580
+ 585 30
= 0 586
imp 587 4
all 588
imp 589 4
imp 590 4
imp 584 591
imp 592 4
imp 593 4
imp 577 594
imp 595 4
imp 596 4
imp 120 597
imp 598 4
imp 599 4
all 600
imp 601 4
imp 602 4
all 603
imp 604 4
imp 605 273
imp 606 4
imp 607 4
imp 570 608
imp 609 4
imp 610 4
imp 533 611
imp 612 4
imp 613 4
all 614
imp 615 4
imp 616 4
all 617
imp 618 4
imp 619 4
all 620
imp 621 4
imp 622 4
all 623
imp 624 4
imp 531 625
imp 626 4
imp 526 627
imp 628 4
= 27 267
imp 630 4
imp 629 631
imp 632 4
imp 633 4
imp 519 634
imp 635 4
imp 636 4
all 637
imp 638 4
imp 639 4
all 640
imp 641 4
* 71 121
s 643
= 48 644
imp 645 4
all 646
imp 647 4
* 1 644
+ 649 11
= 542 650
imp 651 4
all 652
imp 653 4
imp 654 4
imp 648 655
imp 656 4
imp 657 299
imp 658 4
imp 659 4
imp 642 660
imp 661 4
imp 662 4
all 663
imp 664 4
imp 665 4
all 666
imp 667 4
imp 668 330
imp 669 4
imp 670 4
imp 70 671
imp 672 4
imp 673 4
all 674
imp 675 4
imp 676 4
all 677
imp 678 4
imp 388 679
all 680
imp 681 4
imp 384 682
imp 683 4
imp 684 4
imp 26 685
imp 686 4
imp 687 4
all 688
imp 689 4
imp 690 4
all 691
imp 692 4
imp 693 330
imp 694 4
imp 695 4
imp 70 696
imp 697 4
imp 698 4
all 699
imp 700 4
imp 701 4
all 702
imp 703 4
imp 372 704
all 705
imp 706 4
imp 367 707
imp 708 4
imp 709 4
imp 26 710
imp 711 4
imp 712 4
all 713
imp 714 4
imp 715 4
all 716
imp 717 4
imp 508 506
imp 505 509
imp 720 4
imp 719 721
imp 722 4
imp 723 4
imp 501 724
imp 725 4
imp 726 4
all 727
imp 728 4
imp 729 634
imp 730 4
imp 731 4
all 732
imp 733 4
imp 734 4
all 735
imp 736 4
imp 737 660
imp 738 4
imp 739 4
all 740
imp 741 4
imp 742 4
all 743
imp 744 4
imp 745 330
imp 746 4
imp 747 4
imp 70 748
imp 749 4
imp 750 4
all 751
imp 752 4
imp 753 4
all 754
imp 755 4
imp 388 756
all 757
imp 758 4
imp 384 759
imp 760 4
imp 761 4
imp 26 762
imp 763 4
imp 764 4
all 765
imp 766 4
imp 767 4
all 768
imp 769 4
imp 770 330
imp 771 4
imp 772 4
imp 70 773
imp 774 4
imp 775 4
all 776
imp 777 4
imp 778 4
all 779
imp 780 4
imp 372 781
all 782
imp 783 4
imp 254 784
imp 785 4
imp 786 4
imp 26 787
imp 788 4
imp 789 4
all 790
imp 791 4
imp 792 4
all 793
imp 794 4
+ 11 0
= 796 1
imp 797 4
imp 795 798
imp 799 4
imp 800 4
imp 718 801
imp 802 4
imp 803 4
all 804
imp 805 4
imp 806 4
all 807
imp 808 4
imp 355 809
imp 7 810
all 811
all 812
all 813
all 814
+ 27 1
= 816 72
imp 817 4
all 818
imp 819 4
* 71 11
s 821
= 202 822
imp 823 4
all 824
imp 825 4
* 1 822
+ 827 30
= 0 828
imp 829 4
all 830
imp 831 4
imp 832 4
imp 826 833
imp 834 4
= 48 238
imp 836 4
all 837
imp 838 4
* 71 534
s 840
= 55 841
imp 842 4
all 843
imp 844 4
* 1 841
+ 846 0
= 443 847
imp 848 4
all 849
imp 850 4
imp 851 4
imp 845 852
imp 853 4
s 72
+ 855 1
= 856 49
imp 857 4
all 858
imp 859 4
imp 860 96
= 98 72
imp 862 4
all 863
imp 864 4
= 104 194
= 55 542
imp 867 4
all 868
imp 869 4
imp 870 160
all 871
all 872
s 402
* 874 11
s 875
= 164 876
imp 877 4
all 878
imp 879 4
* 1 876
+ 881 49
= 0 882
imp 883 4
all 884
imp 885 4
imp 886 4
imp 880 887
imp 888 4
imp 889 4
imp 873 890
imp 891 4
imp 892 4
imp 120 893
imp 894 4
imp 895 4
all 896
imp 897 4
imp 898 4
all 899
imp 900 4
imp 901 276
imp 902 4
imp 903 4
imp 866 904
imp 905 4
imp 906 4
all 907
imp 908 4
imp 909 4
all 910
imp 911 4
imp 912 4
all 913
imp 914 4
imp 915 4
all 916
imp 917 4
imp 865 918
imp 919 4
imp 861 920
imp 921 4
imp 922 299
imp 923 4
imp 924 4
imp 854 925
imp 926 4
imp 927 4
all 928
imp 929 4
imp 930 4
all 931
imp 932 4
imp 933 330
imp 934 4
imp 935 4
imp 70 936
imp 937 4
imp 938 4
all 939
imp 940 4
imp 941 4
all 942
imp 943 4
imp 839 944
all 945
imp 946 4
imp 835 947
imp 948 4
imp 949 4
imp 26 950
imp 951 4
imp 952 4
all 953
imp 954 4
imp 955 4
all 956
imp 957 4
= 29 822
imp 959 4
all 960
imp 961 4
+ 827 27
= 0 963
imp 964 4
all 965
imp 966 4
imp 967 4
imp 962 968
imp 969 4
* 71 542
s 971
= 55 972
imp 973 4
all 974
imp 975 4
* 1 972
+ 977 0
= 389 978
imp 979 4
all 980
imp 981 4
imp 982 4
imp 976 983
imp 984 4
imp 985 925
imp 986 4
imp 987 4
all 988
imp 989 4
imp 990 4
all 991
imp 992 4
imp 993 330
imp 994 4
imp 995 4
imp 70 996
imp 997 4
imp 998 4
all 999
imp 1000 4
imp 1001 4
all 1002
imp 1003 4
imp 839 1004
all 1005
imp 1006 4
imp 970 1007
imp 1008 4
imp 1009 4
imp 26 1010
imp 1011 4
imp 1012 4
all 1013
imp 1014 4
imp 1015 4
all 1016
imp 1017 4
* 0 103
+ 1 1019
= 11 1020
imp 1018 1021
imp 958 1022
imp 820 1023
all 1024
all 1025
all 1026
s 368
+ 1028 1
* 90 11
s 1030
= 1029 1031
imp 1032 4
all 1033
imp 1034 4
* 1 1031
+ 1036 368
= 0 1037
imp 1038 4
all 1039
imp 1040 4
imp 1041 4
imp 1035 1042
imp 1043 4
= 48 72
imp 1045 4
all 1046
imp 1047 4
v n14
s 1049
* 1050 11
s 1051
= 29 1052
imp 1053 4
all 1054
imp 1055 4
* 1 1052
+ 1057 27
= 0 1058
imp 1059 4
all 1060
imp 1061 4
imp 1062 4
imp 1056 1063
imp 1064 4
= 48 165
imp 1066 4
all 1067
imp 1068 4
s 404
+ 1070 1
= 1071 194
imp 1072 4
all 1073
imp 1074 4
imp 1075 96
= 397 404
imp 1077 4
all 1078
imp 1079 4
= 403 414
v n30
= 55 1082
imp 1083 4
all 1084
imp 1085 4
imp 1086 160
all 1087
all 1088
v n28
s 1090
* 1091 11
s 1092
= 164 1093
imp 1094 4
all 1095
imp 1096 4
* 1 1093
+ 1098 49
= 0 1099
imp 1100 4
all 1101
imp 1102 4
imp 1103 4
imp 1097 1104
imp 1105 4
imp 1106 4
imp 1089 1107
imp 1108 4
imp 1109 4
imp 120 1110
imp 1111 4
imp 1112 4
all 1113
imp 1114 4
imp 1115 4
all 1116
imp 1117 4
imp 1118 480
imp 1119 4
imp 1120 4
imp 1081 1121
imp 1122 4
imp 1123 4
all 1124
imp 1125 4
imp 1126 4
all 1127
imp 1128 4
imp 1129 4
all 1130
imp 1131 4
imp 1132 4
all 1133
imp 1134 4
imp 1080 1135
imp 1136 4
imp 1076 1137
imp 1138 4
imp 1139 514
imp 1140 4
imp 1141 4
all 1142
imp 1143 4
imp 1144 634
imp 1145 4
imp 1146 4
all 1147
imp 1148 4
imp 1149 4
all 1150
imp 1151 4
* 71 404
s 1153
= 48 1154
imp 1155 4
all 1156
imp 1157 4
v n23
* 1 1154
+ 1160 11
= 1159 1161
imp 1162 4
all 1163
imp 1164 4
imp 1165 4
imp 1158 1166
imp 1167 4
imp 1168 299
imp 1169 4
imp 1170 4
imp 1152 1171
imp 1172 4
imp 1173 4
all 1174
imp 1175 4
imp 1176 4
all 1177
imp 1178 4
imp 1179 330
imp 1180 4
imp 1181 4
imp 70 1182
imp 1183 4
imp 1184 4
all 1185
imp 1186 4
imp 1187 4
all 1188
imp 1189 4
imp 1069 1190
all 1191
imp 1192 4
imp 1065 1193
imp 1194 4
imp 1195 4
imp 26 1196
imp 1197 4
imp 1198 4
all 1199
imp 1200 4
imp 1201 4
all 1202
imp 1203 4
imp 1204 330
imp 1205 4
imp 1206 4
imp 70 1207
imp 1208 4
imp 1209 4
all 1210
imp 1211 4
imp 1212 4
all 1213
imp 1214 4
imp 1048 1215
all 1216
imp 1217 4
imp 1044 1218
imp 1219 4
imp 1220 4
imp 26 1221
imp 1222 4
imp 1223 4
all 1224
imp 1225 4
imp 1226 4
all 1227
imp 1228 4
+ 239 1
= 1230 1031
imp 1231 4
all 1232
imp 1233 4
+ 1036 238
= 0 1235
imp 1236 4
all 1237
imp 1238 4
imp 1239 4
imp 1234 1240
imp 1241 4
= 48 841
imp 1243 4
all 1244
imp 1245 4
+ 846 11
= 443 1247
imp 1248 4
all 1249
imp 1250 4
imp 1251 4
imp 1246 1252
imp 1253 4
imp 1254 299
imp 1255 4
imp 1256 4
imp 1152 1257
imp 1258 4
imp 1259 4
all 1260
imp 1261 4
imp 1262 4
all 1263
imp 1264 4
imp 1265 330
imp 1266 4
imp 1267 4
imp 70 1268
imp 1269 4
imp 1270 4
all 1271
imp 1272 4
imp 1273 4
all 1274
imp 1275 4
imp 1069 1276
all 1277
imp 1278 4
imp 1065 1279
imp 1280 4
imp 1281 4
imp 26 1282
imp 1283 4
imp 1284 4
all 1285
imp 1286 4
imp 1287 4
all 1288
imp 1289 4
imp 1290 330
imp 1291 4
imp 1292 4
imp 70 1293
imp 1294 4
imp 1295 4
all 1296
imp 1297 4
imp 1298 4
all 1299
imp 1300 4
imp 1048 1301
all 1302
imp 1303 4
imp 1242 1304
imp 1305 4
imp 1306 4
imp 26 1307
imp 1308 4
imp 1309 4
all 1310
imp 1311 4
imp 1312 4
all 1313
imp 1314 4
= 164 1031
imp 1316 4
all 1317
imp 1318 4
+ 1036 49
= 0 1320
imp 1321 4
all 1322
imp 1323 4
imp 1324 4
imp 1319 1325
imp 1326 4
+ 166 1
= 1328 238
imp 1329 4
all 1330
imp 1331 4
imp 1332 96
+ 238 1
= 1334 165
imp 1335 4
all 1336
imp 1337 4
+ 89 27
= 1339 542
= 55 1159
imp 1341 4
all 1342
imp 1343 4
imp 1344 160
all 1345
all 1346
s 443
* 1348 11
s 1349
= 164 1350
imp 1351 4
all 1352
imp 1353 4
* 1 1350
+ 1355 49
= 0 1356
imp 1357 4
all 1358
imp 1359 4
imp 1360 4
imp 1354 1361
imp 1362 4
imp 1363 4
imp 1347 1364
imp 1365 4
imp 1366 4
imp 120 1367
imp 1368 4
imp 1369 4
all 1370
imp 1371 4
imp 1372 4
all 1373
imp 1374 4
= 55 1049
imp 1376 4
all 1377
imp 1378 4
imp 1379 160
all 1380
all 1381
* 520 11
s 1383
= 202 1384
imp 1385 4
all 1386
imp 1387 4
* 1 1384
+ 1389 30
= 0 1390
imp 1391 4
all 1392
imp 1393 4
imp 1394 4
imp 1388 1395
imp 1396 4
imp 1397 4
imp 1382 1398
imp 1399 4
imp 1400 4
imp 120 1401
imp 1402 4
imp 1403 4
all 1404
imp 1405 4
imp 1406 4
all 1407
imp 1408 4
imp 1409 273
imp 1410 4
imp 1411 4
imp 1375 1412
imp 1413 4
imp 1414 4
imp 1340 1415
imp 1416 4
imp 1417 4
all 1418
imp 1419 4
imp 1420 4
all 1421
imp 1422 4
imp 1423 4
all 1424
imp 1425 4
imp 1426 4
all 1427
imp 1428 4
imp 1338 1429
imp 1430 4
imp 1333 1431
imp 1432 4
= 238 2
imp 1434 4
all 1435
imp 1436 4
imp 1437 506
imp 1437 4
imp 1439 509
imp 1440 4
imp 1438 1441
imp 1442 4
imp 1443 4
imp 1433 1444
imp 1445 4
imp 1446 4
all 1447
imp 1448 4
imp 1449 660
imp 1450 4
imp 1451 4
all 1452
imp 1453 4
imp 1454 4
all 1455
imp 1456 4
imp 1457 330
imp 1458 4
imp 1459 4
imp 70 1460
imp 1461 4
imp 1462 4
all 1463
imp 1464 4
imp 1465 4
all 1466
imp 1467 4
imp 1048 1468
all 1469
imp 1470 4
imp 1327 1471
imp 1472 4
imp 1473 4
imp 26 1474
imp 1475 4
imp 1476 4
all 1477
imp 1478 4
imp 1479 4
all 1480
imp 1481 4
= 202 1031
imp 1483 4
all 1484
imp 1485 4
+ 1036 30
= 0 1487
imp 1488 4
all 1489
imp 1490 4
imp 1491 4
imp 1486 1492
imp 1493 4
* 71 165
s 1495
= 48 1496
imp 1497 4
all 1498
imp 1499 4
* 1 1496
+ 1501 11
= 402 1502
imp 1503 4
all 1504
imp 1505 4
imp 1506 4
imp 1500 1507
imp 1508 4
imp 1509 299
imp 1510 4
imp 1511 4
imp 1449 1512
imp 1513 4
imp 1514 4
all 1515
imp 1516 4
imp 1517 4
all 1518
imp 1519 4
imp 1520 330
imp 1521 4
imp 1522 4
imp 70 1523
imp 1524 4
imp 1525 4
all 1526
imp 1527 4
imp 1528 4
all 1529
imp 1530 4
imp 1048 1531
all 1532
imp 1533 4
imp 1494 1534
imp 1535 4
imp 1536 4
imp 26 1537
imp 1538 4
imp 1539 4
all 1540
imp 1541 4
imp 1542 4
all 1543
imp 1544 4
= 29 1031
imp 1546 4
all 1547
imp 1548 4
+ 1036 27
= 0 1550
imp 1551 4
all 1552
imp 1553 4
imp 1554 4
imp 1549 1555
imp 1556 4
= 164 9
imp 1558 4
all 1559
imp 1560 4
imp 1561 96
= 10 49
imp 1563 4
all 1564
imp 1565 4
+ 9 27
= 1567 103
= 164 205
imp 1569 4
all 1570
imp 1571 4
+ 210 49
= 0 1573
imp 1574 4
all 1575
imp 1576 4
imp 1577 4
imp 1572 1578
imp 1579 4
imp 1580 4
imp 201 1581
imp 1582 4
imp 1583 4
imp 120 1584
imp 1585 4
imp 1586 4
all 1587
imp 1588 4
imp 1589 4
all 1590
imp 1591 4
= 55 9
imp 1593 4
all 1594
imp 1595 4
imp 1596 160
all 1597
all 1598
* 107 11
s 1600
= 202 1601
imp 1602 4
all 1603
imp 1604 4
* 1 1601
+ 1606 30
= 0 1607
imp 1608 4
all 1609
imp 1610 4
imp 1611 4
imp 1605 1612
imp 1613 4
imp 1614 4
imp 1599 1615
imp 1616 4
imp 1617 4
imp 120 1618
imp 1619 4
imp 1620 4
all 1621
imp 1622 4
imp 1623 4
all 1624
imp 1625 4
imp 1626 273
imp 1627 4
imp 1628 4
imp 1592 1629
imp 1630 4
imp 1631 4
imp 1568 1632
imp 1633 4
imp 1634 4
all 1635
imp 1636 4
imp 1637 4
all 1638
imp 1639 4
imp 1640 4
all 1641
imp 1642 4
imp 1643 4
all 1644
imp 1645 4
imp 1566 1646
imp 1647 4
imp 1562 1648
imp 1649 4
imp 1650 299
imp 1651 4
imp 1652 4
imp 1449 1653
imp 1654 4
imp 1655 4
all 1656
imp 1657 4
imp 1658 4
all 1659
imp 1660 4
imp 1661 330
imp 1662 4
imp 1663 4
imp 70 1664
imp 1665 4
imp 1666 4
all 1667
imp 1668 4
imp 1669 4
all 1670
imp 1671 4
imp 1048 1672
all 1673
imp 1674 4
imp 1557 1675
imp 1676 4
imp 1677 4
imp 26 1678
imp 1679 4
imp 1680 4
all 1681
imp 1682 4
imp 1683 4
all 1684
imp 1685 4
+ 30 11
+ 27 0
* 49 1
+ 1688 1689
= 1687 1690
imp 1686 1691
imp 1545 1692
imp 1482 1693
imp 1315 1694
imp 1229 1695
imp 1027 1696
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
imp 1139 724
imp 1709 4
imp 1710 4
all 1711
imp 1712 4
imp 1713 634
imp 1714 4
imp 1715 4
all 1716
imp 1717 4
imp 1718 4
all 1719
imp 1720 4
imp 1721 1171
imp 1722 4
imp 1723 4
all 1724
imp 1725 4
imp 1726 4
all 1727
imp 1728 4
imp 1729 330
imp 1730 4
imp 1731 4
imp 70 1732
imp 1733 4
imp 1734 4
all 1735
imp 1736 4
imp 1737 4
all 1738
imp 1739 4
imp 1069 1740
all 1741
imp 1742 4
imp 1065 1743
imp 1744 4
imp 1745 4
imp 26 1746
imp 1747 4
imp 1748 4
all 1749
imp 1750 4
imp 1751 4
all 1752
imp 1753 4
imp 1754 330
imp 1755 4
imp 1756 4
imp 70 1757
imp 1758 4
imp 1759 4
all 1760
imp 1761 4
imp 1762 4
all 1763
imp 1764 4
imp 1048 1765
all 1766
imp 1767 4
imp 1044 1768
imp 1769 4
imp 1770 4
imp 26 1771
imp 1772 4
imp 1773 4
all 1774
imp 1775 4
imp 1776 4
all 1777
imp 1778 4
imp 1721 1257
imp 1780 4
imp 1781 4
all 1782
imp 1783 4
imp 1784 4
all 1785
imp 1786 4
imp 1787 330
imp 1788 4
imp 1789 4
imp 70 1790
imp 1791 4
imp 1792 4
all 1793
imp 1794 4
imp 1795 4
all 1796
imp 1797 4
imp 1069 1798
all 1799
imp 1800 4
imp 1065 1801
imp 1802 4
imp 1803 4
imp 26 1804
imp 1805 4
imp 1806 4
all 1807
imp 1808 4
imp 1809 4
all 1810
imp 1811 4
imp 1812 330
imp 1813 4
imp 1814 4
imp 70 1815
imp 1816 4
imp 1817 4
all 1818
imp 1819 4
imp 1820 4
all 1821
imp 1822 4
imp 1048 1823
all 1824
imp 1825 4
imp 1242 1826
imp 1827 4
imp 1828 4
imp 26 1829
imp 1830 4
imp 1831 4
all 1832
imp 1833 4
imp 1834 4
all 1835
imp 1836 4
imp 1439 506
imp 1437 509
imp 1839 4
imp 1838 1840
imp 1841 4
imp 1842 4
imp 1433 1843
imp 1844 4
imp 1845 4
all 1846
imp 1847 4
imp 1848 660
imp 1849 4
imp 1850 4
all 1851
imp 1852 4
imp 1853 4
all 1854
imp 1855 4
imp 1856 330
imp 1857 4
imp 1858 4
imp 70 1859
imp 1860 4
imp 1861 4
all 1862
imp 1863 4
imp 1864 4
all 1865
imp 1866 4
imp 1048 1867
all 1868
imp 1869 4
imp 1327 1870
imp 1871 4
imp 1872 4
imp 26 1873
imp 1874 4
imp 1875 4
all 1876
imp 1877 4
imp 1878 4
all 1879
imp 1880 4
imp 1848 1512
imp 1882 4
imp 1883 4
all 1884
imp 1885 4
imp 1886 4
all 1887
imp 1888 4
imp 1889 330
imp 1890 4
imp 1891 4
imp 70 1892
imp 1893 4
imp 1894 4
all 1895
imp 1896 4
imp 1897 4
all 1898
imp 1899 4
imp 1048 1900
all 1901
imp 1902 4
imp 1494 1903
imp 1904 4
imp 1905 4
imp 26 1906
imp 1907 4
imp 1908 4
all 1909
imp 1910 4
imp 1911 4
all 1912
imp 1913 4
imp 1848 1653
imp 1915 4
imp 1916 4
all 1917
imp 1918 4
imp 1919 4
all 1920
imp 1921 4
imp 1922 330
imp 1923 4
imp 1924 4
imp 70 1925
imp 1926 4
imp 1927 4
all 1928
imp 1929 4
imp 1930 4
all 1931
imp 1932 4
imp 1048 1933
all 1934
imp 1935 4
imp 1557 1936
imp 1937 4
imp 1938 4
imp 26 1939
imp 1940 4
imp 1941 4
all 1942
imp 1943 4
imp 1944 4
all 1945
imp 1946 4
imp 1947 1691
imp 1914 1948
imp 1881 1949
imp 1837 1950
imp 1779 1951
imp 1027 1952
all 1953
all 1954
all 1955
all 1956
all 1957
all 1958
all 1959
all 1960
all 1961
all 1962
all 1963
= 72 2
imp 1965 4
all 1966
imp 1967 4
= 816 194
imp 1969 4
all 1970
imp 1971 4
* 71 1159
s 1973
= 55 1974
imp 1975 4
all 1976
imp 1977 4
v n24
* 1 1974
+ 1980 0
= 1979 1981
imp 1982 4
all 1983
imp 1984 4
imp 1985 4
imp 1978 1986
imp 1987 4
imp 1988 925
imp 1989 4
imp 1990 4
all 1991
imp 1992 4
imp 1993 4
all 1994
imp 1995 4
imp 1996 330
imp 1997 4
imp 1998 4
imp 70 1999
imp 2000 4
imp 2001 4
all 2002
imp 2003 4
imp 2004 4
all 2005
imp 2006 4
imp 839 2007
all 2008
imp 2009 4
imp 835 2010
imp 2011 4
imp 2012 4
imp 26 2013
imp 2014 4
imp 2015 4
all 2016
imp 2017 4
imp 2018 4
all 2019
imp 2020 4
* 71 443
s 2022
= 55 2023
imp 2024 4
all 2025
imp 2026 4
* 1 2023
+ 2028 0
= 404 2029
imp 2030 4
all 2031
imp 2032 4
imp 2033 4
imp 2027 2034
imp 2035 4
imp 2036 925
imp 2037 4
imp 2038 4
all 2039
imp 2040 4
imp 2041 4
all 2042
imp 2043 4
imp 2044 330
imp 2045 4
imp 2046 4
imp 70 2047
imp 2048 4
imp 2049 4
all 2050
imp 2051 4
imp 2052 4
all 2053
imp 2054 4
imp 839 2055
all 2056
imp 2057 4
imp 970 2058
imp 2059 4
imp 2060 4
imp 26 2061
imp 2062 4
imp 2063 4
all 2064
imp 2065 4
imp 2066 4
all 2067
imp 2068 4
* 0 79
+ 1 2070
= 11 2071
imp 2069 2072
imp 2021 2073
imp 1972 2074
all 2075
all 2076
all 2077
= 856 1384
imp 2079 4
all 2080
imp 2081 4
+ 1389 72
= 0 2083
imp 2084 4
all 2085
imp 2086 4
imp 2087 4
imp 2082 2088
imp 2089 4
= 48 194
imp 2091 4
all 2092
imp 2093 4
+ 543 1
= 2095 238
imp 2096 4
all 2097
imp 2098 4
imp 2099 96
= 1334 542
imp 2101 4
all 2102
imp 2103 4
= 1339 443
v n26
= 55 2106
imp 2107 4
all 2108
imp 2109 4
imp 2110 160
all 2111
all 2112
s 1979
* 2114 11
s 2115
= 164 2116
imp 2117 4
all 2118
imp 2119 4
* 1 2116
+ 2121 49
= 0 2122
imp 2123 4
all 2124
imp 2125 4
imp 2126 4
imp 2120 2127
imp 2128 4
imp 2129 4
imp 2113 2130
imp 2131 4
imp 2132 4
imp 120 2133
imp 2134 4
imp 2135 4
all 2136
imp 2137 4
imp 2138 4
all 2139
imp 2140 4
imp 2141 1412
imp 2142 4
imp 2143 4
imp 2105 2144
imp 2145 4
imp 2146 4
all 2147
imp 2148 4
imp 2149 4
all 2150
imp 2151 4
imp 2152 4
all 2153
imp 2154 4
imp 2155 4
all 2156
imp 2157 4
imp 2104 2158
imp 2159 4
imp 2100 2160
imp 2161 4
imp 2162 1444
imp 2163 4
imp 2164 4
all 2165
imp 2166 4
imp 2167 1257
imp 2168 4
imp 2169 4
all 2170
imp 2171 4
imp 2172 4
all 2173
imp 2174 4
imp 2175 330
imp 2176 4
imp 2177 4
imp 70 2178
imp 2179 4
imp 2180 4
all 2181
imp 2182 4
imp 2183 4
all 2184
imp 2185 4
imp 2094 2186
all 2187
imp 2188 4
imp 2090 2189
imp 2190 4
imp 2191 4
imp 26 2192
imp 2193 4
imp 2194 4
all 2195
imp 2196 4
imp 2197 4
all 2198
imp 2199 4
= 91 1384
imp 2201 4
all 2202
imp 2203 4
+ 1389 89
= 0 2205
imp 2206 4
all 2207
imp 2208 4
imp 2209 4
imp 2204 2210
imp 2211 4
imp 2162 1843
imp 2213 4
imp 2214 4
all 2215
imp 2216 4
imp 2217 1257
imp 2218 4
imp 2219 4
all 2220
imp 2221 4
imp 2222 4
all 2223
imp 2224 4
imp 2225 330
imp 2226 4
imp 2227 4
imp 70 2228
imp 2229 4
imp 2230 4
all 2231
imp 2232 4
imp 2233 4
all 2234
imp 2235 4
imp 2094 2236
all 2237
imp 2238 4
imp 2212 2239
imp 2240 4
imp 2241 4
imp 26 2242
imp 2243 4
imp 2244 4
all 2245
imp 2246 4
imp 2247 4
all 2248
imp 2249 4
s 103
+ 2251 1
= 2252 1384
imp 2253 4
all 2254
imp 2255 4
+ 1389 103
= 0 2257
imp 2258 4
all 2259
imp 2260 4
imp 2261 4
imp 2256 2262
imp 2263 4
= 48 972
imp 2265 4
all 2266
imp 2267 4
+ 977 11
= 389 2269
imp 2270 4
all 2271
imp 2272 4
imp 2273 4
imp 2268 2274
imp 2275 4
imp 2276 299
imp 2277 4
imp 2278 4
imp 2167 2279
imp 2280 4
imp 2281 4
all 2282
imp 2283 4
imp 2284 4
all 2285
imp 2286 4
imp 2287 330
imp 2288 4
imp 2289 4
imp 70 2290
imp 2291 4
imp 2292 4
all 2293
imp 2294 4
imp 2295 4
all 2296
imp 2297 4
imp 2094 2298
all 2299
imp 2300 4
imp 2264 2301
imp 2302 4
imp 2303 4
imp 26 2304
imp 2305 4
imp 2306 4
all 2307
imp 2308 4
imp 2309 4
all 2310
imp 2311 4
= 1029 1384
imp 2313 4
all 2314
imp 2315 4
+ 1389 368
= 0 2317
imp 2318 4
all 2319
imp 2320 4
imp 2321 4
imp 2316 2322
imp 2323 4
imp 2217 2279
imp 2325 4
imp 2326 4
all 2327
imp 2328 4
imp 2329 4
all 2330
imp 2331 4
imp 2332 330
imp 2333 4
imp 2334 4
imp 70 2335
imp 2336 4
imp 2337 4
all 2338
imp 2339 4
imp 2340 4
all 2341
imp 2342 4
imp 2094 2343
all 2344
imp 2345 4
imp 2324 2346
imp 2347 4
imp 2348 4
imp 26 2349
imp 2350 4
imp 2351 4
all 2352
imp 2353 4
imp 2354 4
all 2355
imp 2356 4
= 1230 1384
imp 2358 4
all 2359
imp 2360 4
+ 1389 238
= 0 2362
imp 2363 4
all 2364
imp 2365 4
imp 2366 4
imp 2361 2367
imp 2368 4
s 121
+ 2370 1
= 2371 49
imp 2372 4
all 2373
imp 2374 4
imp 2375 96
= 98 121
imp 2377 4
all 2378
imp 2379 4
= 104 534
= 55 414
imp 2382 4
all 2383
imp 2384 4
imp 2385 160
all 2386
all 2387
s 1159
* 2389 11
s 2390
= 164 2391
imp 2392 4
all 2393
imp 2394 4
* 1 2391
+ 2396 49
= 0 2397
imp 2398 4
all 2399
imp 2400 4
imp 2401 4
imp 2395 2402
imp 2403 4
imp 2404 4
imp 2388 2405
imp 2406 4
imp 2407 4
imp 120 2408
imp 2409 4
imp 2410 4
all 2411
imp 2412 4
imp 2413 4
all 2414
imp 2415 4
imp 2416 276
imp 2417 4
imp 2418 4
imp 2381 2419
imp 2420 4
imp 2421 4
all 2422
imp 2423 4
imp 2424 4
all 2425
imp 2426 4
imp 2427 4
all 2428
imp 2429 4
imp 2430 4
all 2431
imp 2432 4
imp 2380 2433
imp 2434 4
imp 2376 2435
imp 2436 4
imp 2437 299
imp 2438 4
imp 2439 4
imp 854 2440
imp 2441 4
imp 2442 4
all 2443
imp 2444 4
imp 2445 4
all 2446
imp 2447 4
imp 2448 330
imp 2449 4
imp 2450 4
imp 70 2451
imp 2452 4
imp 2453 4
all 2454
imp 2455 4
imp 2456 4
all 2457
imp 2458 4
imp 2094 2459
all 2460
imp 2461 4
imp 2369 2462
imp 2463 4
imp 2464 4
imp 26 2465
imp 2466 4
imp 2467 4
all 2468
imp 2469 4
imp 2470 4
all 2471
imp 2472 4
= 164 1384
imp 2474 4
all 2475
imp 2476 4
+ 1389 49
= 0 2478
imp 2479 4
all 2480
imp 2481 4
imp 2482 4
imp 2477 2483
imp 2484 4
imp 985 2440
imp 2486 4
imp 2487 4
all 2488
imp 2489 4
imp 2490 4
all 2491
imp 2492 4
imp 2493 330
imp 2494 4
imp 2495 4
imp 70 2496
imp 2497 4
imp 2498 4
all 2499
imp 2500 4
imp 2501 4
all 2502
imp 2503 4
imp 2094 2504
all 2505
imp 2506 4
imp 2485 2507
imp 2508 4
imp 2509 4
imp 26 2510
imp 2511 4
imp 2512 4
all 2513
imp 2514 4
imp 2515 4
all 2516
imp 2517 4
imp 2167 1653
imp 2519 4
imp 2520 4
all 2521
imp 2522 4
imp 2523 4
all 2524
imp 2525 4
imp 2526 330
imp 2527 4
imp 2528 4
imp 70 2529
imp 2530 4
imp 2531 4
all 2532
imp 2533 4
imp 2534 4
all 2535
imp 2536 4
imp 2094 2537
all 2538
imp 2539 4
imp 1397 2540
imp 2541 4
imp 2542 4
imp 26 2543
imp 2544 4
imp 2545 4
all 2546
imp 2547 4
imp 2548 4
all 2549
imp 2550 4
= 29 1384
imp 2552 4
all 2553
imp 2554 4
+ 1389 27
= 0 2556
imp 2557 4
all 2558
imp 2559 4
imp 2560 4
imp 2555 2561
imp 2562 4
imp 2217 1653
imp 2564 4
imp 2565 4
all 2566
imp 2567 4
imp 2568 4
all 2569
imp 2570 4
imp 2571 330
imp 2572 4
imp 2573 4
imp 70 2574
imp 2575 4
imp 2576 4
all 2577
imp 2578 4
imp 2579 4
all 2580
imp 2581 4
imp 2094 2582
all 2583
imp 2584 4
imp 2563 2585
imp 2586 4
imp 2587 4
imp 26 2588
imp 2589 4
imp 2590 4
all 2591
imp 2592 4
imp 2593 4
all 2594
imp 2595 4
+ 27 89
+ 11 79
* 105 49
+ 2598 2599
= 2597 2600
+ 0 103
+ 1 72
* 105 30
+ 2603 2604
= 2602 2605
+ 27 368
= 2607 0
+ 11 238
= 2609 1
imp 2610 4
imp 2608 2611
imp 2612 4
imp 2613 4
imp 2606 2614
imp 2615 4
imp 2616 4
imp 2601 2617
imp 2618 4
imp 2619 4
all 2620
imp 2621 4
imp 2622 4
all 2623
imp 2624 4
imp 2625 4
all 2626
imp 2627 4
imp 2628 4
all 2629
imp 2630 4
imp 2596 2631
imp 2551 2632
imp 2518 2633
imp 2473 2634
imp 2357 2635
imp 2312 2636
imp 2250 2637
imp 2200 2638
imp 2078 2639
imp 1968 2640
all 2641
all 2642
all 2643
all 2644
all 2645
all 2646
all 2647
all 2648
all 2649
all 2650
all 2651
all 2652
all 2653
all 2654
imp 1964 2655
imp 1708 2656
imp 815 2657"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n2
v n0
+ 1 1
= 0 2
bot
imp 3 4
all 5
imp 6 4
z
s 8
+ 9 1
v n1
* 9 11
s 12
= 10 13
imp 14 4
all 15
imp 16 4
* 1 13
+ 18 8
= 0 19
imp 20 4
all 21
imp 22 4
imp 23 4
imp 17 24
imp 25 4
v n3
s 27
+ 28 1
v n4
s 30
* 31 11
s 32
= 29 33
imp 34 4
all 35
imp 36 4
* 1 33
+ 38 27
= 0 39
imp 40 4
all 41
imp 42 4
imp 43 4
imp 37 44
imp 45 4
s 11
+ 47 1
v n5
= 48 49
imp 50 4
all 51
imp 52 4
s 0
+ 54 1
* 28 30
s 56
= 55 57
imp 58 4
all 59
imp 60 4
* 1 57
+ 62 0
= 49 63
imp 64 4
all 65
imp 66 4
imp 67 4
imp 61 68
imp 69 4
s 49
v n10
* 71 72
s 73
= 55 74
imp 75 4
all 76
imp 77 4
v n11
* 1 74
+ 80 0
= 79 81
imp 82 4
all 83
imp 84 4
imp 85 4
imp 78 86
imp 87 4
v n9
s 89
+ 90 1
= 91 49
imp 92 4
all 93
imp 94 4
= 1 8
imp 95 96
+ 49 1
= 98 89
imp 99 4
all 100
imp 101 4
v n8
+ 103 27
v n12
= 104 105
s 9
+ 107 1
= 108 13
imp 109 4
all 110
imp 111 4
+ 18 9
= 0 113
imp 114 4
all 115
imp 116 4
imp 117 4
imp 112 118
imp 119 4
v n17
= 55 121
imp 122 4
all 123
imp 124 4
* 54 27
s 126
= 48 127
imp 128 4
all 129
imp 130 4
* 1 127
+ 132 11
= 30 133
imp 134 4
all 135
imp 136 4
imp 137 4
imp 131 138
imp 139 4
* 54 11
s 141
+ 142 1
s 54
* 144 27
s 145
= 143 146
imp 147 4
all 148
imp 149 4
* 1 146
+ 151 141
= 30 152
imp 153 4
all 154
imp 155 4
imp 156 4
imp 150 157
imp 158 4
imp 140 159
imp 125 160
all 161
all 162
+ 71 1
v n15
s 165
* 166 11
s 167
= 164 168
imp 169 4
all 170
imp 171 4
* 1 168
+ 173 49
= 0 174
imp 175 4
all 176
imp 177 4
imp 178 4
imp 172 179
imp 180 4
imp 181 4
imp 163 182
imp 183 4
imp 184 4
imp 120 185
imp 186 4
imp 187 4
all 188
imp 189 4
imp 190 4
all 191
imp 192 4
v n13
= 55 194
imp 195 4
all 196
imp 197 4
imp 198 160
all 199
all 200
+ 31 1
s 79
* 203 11
s 204
= 202 205
imp 206 4
all 207
imp 208 4
* 1 205
+ 210 30
= 0 211
imp 212 4
all 213
imp 214 4
imp 215 4
imp 209 216
imp 217 4
imp 218 4
imp 201 219
imp 220 4
imp 221 4
imp 120 222
imp 223 4
imp 224 4
all 225
imp 226 4
imp 227 4
all 228
imp 229 4
= 55 103
imp 231 4
all 232
imp 233 4
imp 234 160
all 235
all 236
v n6
s 238
* 239 11
s 240
= 29 241
imp 242 4
all 243
imp 244 4
* 1 241
+ 246 27
= 0 247
imp 248 4
all 249
imp 250 4
imp 251 4
imp 245 252
imp 253 4
imp 254 4
imp 237 255
imp 256 4
imp 257 4
imp 120 258
imp 259 4
imp 260 4
all 261
imp 262 4
imp 263 4
all 264
imp 265 4
* 11 1
* 267 30
= 268 0
imp 269 4
imp 266 270
imp 271 4
imp 272 4
imp 230 273
imp 274 4
imp 275 4
imp 193 276
imp 277 4
imp 278 4
imp 106 279
imp 280 4
imp 281 4
all 282
imp 283 4
imp 284 4
all 285
imp 286 4
imp 287 4
all 288
imp 289 4
imp 290 4
all 291
imp 292 4
imp 102 293
imp 294 4
imp 97 295
imp 296 4
= 0 267
imp 298 4
imp 297 299
imp 300 4
imp 301 4
imp 88 302
imp 303 4
imp 304 4
all 305
imp 306 4
imp 307 4
all 308
imp 309 4
+ 0 11
s 311
+ 312 1
s 28
* 314 30
s 315
= 313 316
imp 317 4
all 318
imp 319 4
* 1 316
+ 321 311
= 49 322
imp 323 4
all 324
imp 325 4
imp 326 4
imp 320 327
imp 328 4
imp 329 4
imp 310 330
imp 331 4
imp 332 4
imp 70 333
imp 334 4
imp 335 4
all 336
imp 337 4
imp 338 4
all 339
imp 340 4
imp 53 341
all 342
imp 343 4
imp 46 344
imp 345 4
imp 346 4
imp 26 347
imp 348 4
imp 349 4
all 350
imp 351 4
imp 352 4
all 353
imp 354 4
= 202 241
imp 356 4
all 357
imp 358 4
+ 246 30
= 0 360
imp 361 4
all 362
imp 363 4
imp 364 4
imp 359 365
imp 366 4
v n7
= 48 368
imp 369 4
all 370
imp 371 4
= 29 205
imp 373 4
all 374
imp 375 4
+ 210 27
= 0 377
imp 378 4
all 379
imp 380 4
imp 381 4
imp 376 382
imp 383 4
= 48 105
imp 385 4
all 386
imp 387 4
v n19
s 389
+ 390 1
= 391 194
imp 392 4
all 393
imp 394 4
imp 395 96
+ 194 1
= 397 389
imp 398 4
all 399
imp 400 4
v n16
+ 402 27
v n22
= 403 404
v n27
= 55 406
imp 407 4
all 408
imp 409 4
imp 410 160
all 411
all 412
v n25
s 414
* 415 11
s 416
= 164 417
imp 418 4
all 419
imp 420 4
* 1 417
+ 422 49
= 0 423
imp 424 4
all 425
imp 426 4
imp 427 4
imp 421 428
imp 429 4
imp 430 4
imp 413 431
imp 432 4
imp 433 4
imp 120 434
imp 435 4
imp 436 4
all 437
imp 438 4
imp 439 4
all 440
imp 441 4
v n21
= 55 443
imp 444 4
all 445
imp 446 4
imp 447 160
all 448
all 449
* 390 11
s 451
= 202 452
imp 453 4
all 454
imp 455 4
* 1 452
+ 457 30
= 0 458
imp 459 4
all 460
imp 461 4
imp 462 4
imp 456 463
imp 464 4
imp 465 4
imp 450 466
imp 467 4
imp 468 4
imp 120 469
imp 470 4
imp 471 4
all 472
imp 473 4
imp 474 4
all 475
imp 476 4
imp 477 273
imp 478 4
imp 479 4
imp 442 480
imp 481 4
imp 482 4
imp 405 483
imp 484 4
imp 485 4
all 486
imp 487 4
imp 488 4
all 489
imp 490 4
imp 491 4
all 492
imp 493 4
imp 494 4
all 495
imp 496 4
imp 401 497
imp 498 4
imp 396 499
imp 500 4
= 194 2
imp 502 4
all 503
imp 504 4
= 0 1
imp 505 506
imp 505 4
= 0 8
imp 508 509
imp 510 4
imp 507 511
imp 512 4
imp 513 4
imp 501 514
imp 515 4
imp 516 4
all 517
imp 518 4
s 105
+ 520 1
= 521 368
imp 522 4
all 523
imp 524 4
imp 525 96
+ 368 1
= 527 105
imp 528 4
all 529
imp 530 4
+ 72 27
= 532 165
v n20
= 55 534
imp 535 4
all 536
imp 537 4
imp 538 160
all 539
all 540
v n18
s 542
* 543 11
s 544
= 164 545
imp 546 4
all 547
imp 548 4
* 1 545
+ 550 49
= 0 551
imp 552 4
all 553
imp 554 4
imp 555 4
imp 549 556
imp 557 4
imp 558 4
imp 541 559
imp 560 4
imp 561 4
imp 120 562
imp 563 4
imp 564 4
all 565
imp 566 4
imp 567 4
all 568
imp 569 4
= 55 165
imp 571 4
all 572
imp 573 4
imp 574 160
all 575
all 576
s 194
* 578 11
s 579
= 202 580
imp 581 4
all 582
imp 583 4
* 1 580
+ 585 30
= 0 586
imp 587 4
all 588
imp 589 4
imp 590 4
imp 584 591
imp 592 4
imp 593 4
imp 577 594
imp 595 4
imp 596 4
imp 120 597
imp 598 4
imp 599 4
all 600
imp 601 4
imp 602 4
all 603
imp 604 4
imp 605 273
imp 606 4
imp 607 4
imp 570 608
imp 609 4
imp 610 4
imp 533 611
imp 612 4
imp 613 4
all 614
imp 615 4
imp 616 4
all 617
imp 618 4
imp 619 4
all 620
imp 621 4
imp 622 4
all 623
imp 624 4
imp 531 625
imp 626 4
imp 526 627
imp 628 4
= 27 267
imp 630 4
imp 629 631
imp 632 4
imp 633 4
imp 519 634
imp 635 4
imp 636 4
all 637
imp 638 4
imp 639 4
all 640
imp 641 4
* 71 121
s 643
= 48 644
imp 645 4
all 646
imp 647 4
* 1 644
+ 649 11
= 542 650
imp 651 4
all 652
imp 653 4
imp 654 4
imp 648 655
imp 656 4
imp 657 299
imp 658 4
imp 659 4
imp 642 660
imp 661 4
imp 662 4
all 663
imp 664 4
imp 665 4
all 666
imp 667 4
imp 668 330
imp 669 4
imp 670 4
imp 70 671
imp 672 4
imp 673 4
all 674
imp 675 4
imp 676 4
all 677
imp 678 4
imp 388 679
all 680
imp 681 4
imp 384 682
imp 683 4
imp 684 4
imp 26 685
imp 686 4
imp 687 4
all 688
imp 689 4
imp 690 4
all 691
imp 692 4
imp 693 330
imp 694 4
imp 695 4
imp 70 696
imp 697 4
imp 698 4
all 699
imp 700 4
imp 701 4
all 702
imp 703 4
imp 372 704
all 705
imp 706 4
imp 367 707
imp 708 4
imp 709 4
imp 26 710
imp 711 4
imp 712 4
all 713
imp 714 4
imp 715 4
all 716
imp 717 4
imp 508 506
imp 505 509
imp 720 4
imp 719 721
imp 722 4
imp 723 4
imp 501 724
imp 725 4
imp 726 4
all 727
imp 728 4
imp 729 634
imp 730 4
imp 731 4
all 732
imp 733 4
imp 734 4
all 735
imp 736 4
imp 737 660
imp 738 4
imp 739 4
all 740
imp 741 4
imp 742 4
all 743
imp 744 4
imp 745 330
imp 746 4
imp 747 4
imp 70 748
imp 749 4
imp 750 4
all 751
imp 752 4
imp 753 4
all 754
imp 755 4
imp 388 756
all 757
imp 758 4
imp 384 759
imp 760 4
imp 761 4
imp 26 762
imp 763 4
imp 764 4
all 765
imp 766 4
imp 767 4
all 768
imp 769 4
imp 770 330
imp 771 4
imp 772 4
imp 70 773
imp 774 4
imp 775 4
all 776
imp 777 4
imp 778 4
all 779
imp 780 4
imp 372 781
all 782
imp 783 4
imp 254 784
imp 785 4
imp 786 4
imp 26 787
imp 788 4
imp 789 4
all 790
imp 791 4
imp 792 4
all 793
imp 794 4
+ 11 0
= 796 1
imp 797 4
imp 795 798
imp 799 4
imp 800 4
imp 718 801
imp 802 4
imp 803 4
all 804
imp 805 4
imp 806 4
all 807
imp 808 4
imp 355 809
imp 7 810
all 811
all 812
all 813
all 814
imp 815 815
+ 27 1
= 817 72
imp 818 4
all 819
imp 820 4
* 71 11
s 822
= 202 823
imp 824 4
all 825
imp 826 4
* 1 823
+ 828 30
= 0 829
imp 830 4
all 831
imp 832 4
imp 833 4
imp 827 834
imp 835 4
= 48 238
imp 837 4
all 838
imp 839 4
* 71 534
s 841
= 55 842
imp 843 4
all 844
imp 845 4
* 1 842
+ 847 0
= 443 848
imp 849 4
all 850
imp 851 4
imp 852 4
imp 846 853
imp 854 4
s 72
+ 856 1
= 857 49
imp 858 4
all 859
imp 860 4
imp 861 96
= 98 72
imp 863 4
all 864
imp 865 4
= 104 194
= 55 542
imp 868 4
all 869
imp 870 4
imp 871 160
all 872
all 873
s 402
* 875 11
s 876
= 164 877
imp 878 4
all 879
imp 880 4
* 1 877
+ 882 49
= 0 883
imp 884 4
all 885
imp 886 4
imp 887 4
imp 881 888
imp 889 4
imp 890 4
imp 874 891
imp 892 4
imp 893 4
imp 120 894
imp 895 4
imp 896 4
all 897
imp 898 4
imp 899 4
all 900
imp 901 4
imp 902 276
imp 903 4
imp 904 4
imp 867 905
imp 906 4
imp 907 4
all 908
imp 909 4
imp 910 4
all 911
imp 912 4
imp 913 4
all 914
imp 915 4
imp 916 4
all 917
imp 918 4
imp 866 919
imp 920 4
imp 862 921
imp 922 4
imp 923 299
imp 924 4
imp 925 4
imp 855 926
imp 927 4
imp 928 4
all 929
imp 930 4
imp 931 4
all 932
imp 933 4
imp 934 330
imp 935 4
imp 936 4
imp 70 937
imp 938 4
imp 939 4
all 940
imp 941 4
imp 942 4
all 943
imp 944 4
imp 840 945
all 946
imp 947 4
imp 836 948
imp 949 4
imp 950 4
imp 26 951
imp 952 4
imp 953 4
all 954
imp 955 4
imp 956 4
all 957
imp 958 4
= 29 823
imp 960 4
all 961
imp 962 4
+ 828 27
= 0 964
imp 965 4
all 966
imp 967 4
imp 968 4
imp 963 969
imp 970 4
* 71 542
s 972
= 55 973
imp 974 4
all 975
imp 976 4
* 1 973
+ 978 0
= 389 979
imp 980 4
all 981
imp 982 4
imp 983 4
imp 977 984
imp 985 4
imp 986 926
imp 987 4
imp 988 4
all 989
imp 990 4
imp 991 4
all 992
imp 993 4
imp 994 330
imp 995 4
imp 996 4
imp 70 997
imp 998 4
imp 999 4
all 1000
imp 1001 4
imp 1002 4
all 1003
imp 1004 4
imp 840 1005
all 1006
imp 1007 4
imp 971 1008
imp 1009 4
imp 1010 4
imp 26 1011
imp 1012 4
imp 1013 4
all 1014
imp 1015 4
imp 1016 4
all 1017
imp 1018 4
* 0 103
+ 1 1020
= 11 1021
imp 1019 1022
imp 959 1023
imp 821 1024
all 1025
all 1026
all 1027
s 368
+ 1029 1
* 90 11
s 1031
= 1030 1032
imp 1033 4
all 1034
imp 1035 4
* 1 1032
+ 1037 368
= 0 1038
imp 1039 4
all 1040
imp 1041 4
imp 1042 4
imp 1036 1043
imp 1044 4
= 48 72
imp 1046 4
all 1047
imp 1048 4
v n14
s 1050
* 1051 11
s 1052
= 29 1053
imp 1054 4
all 1055
imp 1056 4
* 1 1053
+ 1058 27
= 0 1059
imp 1060 4
all 1061
imp 1062 4
imp 1063 4
imp 1057 1064
imp 1065 4
= 48 165
imp 1067 4
all 1068
imp 1069 4
s 404
+ 1071 1
= 1072 194
imp 1073 4
all 1074
imp 1075 4
imp 1076 96
= 397 404
imp 1078 4
all 1079
imp 1080 4
= 403 414
v n30
= 55 1083
imp 1084 4
all 1085
imp 1086 4
imp 1087 160
all 1088
all 1089
v n28
s 1091
* 1092 11
s 1093
= 164 1094
imp 1095 4
all 1096
imp 1097 4
* 1 1094
+ 1099 49
= 0 1100
imp 1101 4
all 1102
imp 1103 4
imp 1104 4
imp 1098 1105
imp 1106 4
imp 1107 4
imp 1090 1108
imp 1109 4
imp 1110 4
imp 120 1111
imp 1112 4
imp 1113 4
all 1114
imp 1115 4
imp 1116 4
all 1117
imp 1118 4
imp 1119 480
imp 1120 4
imp 1121 4
imp 1082 1122
imp 1123 4
imp 1124 4
all 1125
imp 1126 4
imp 1127 4
all 1128
imp 1129 4
imp 1130 4
all 1131
imp 1132 4
imp 1133 4
all 1134
imp 1135 4
imp 1081 1136
imp 1137 4
imp 1077 1138
imp 1139 4
imp 1140 514
imp 1141 4
imp 1142 4
all 1143
imp 1144 4
imp 1145 634
imp 1146 4
imp 1147 4
all 1148
imp 1149 4
imp 1150 4
all 1151
imp 1152 4
* 71 404
s 1154
= 48 1155
imp 1156 4
all 1157
imp 1158 4
v n23
* 1 1155
+ 1161 11
= 1160 1162
imp 1163 4
all 1164
imp 1165 4
imp 1166 4
imp 1159 1167
imp 1168 4
imp 1169 299
imp 1170 4
imp 1171 4
imp 1153 1172
imp 1173 4
imp 1174 4
all 1175
imp 1176 4
imp 1177 4
all 1178
imp 1179 4
imp 1180 330
imp 1181 4
imp 1182 4
imp 70 1183
imp 1184 4
imp 1185 4
all 1186
imp 1187 4
imp 1188 4
all 1189
imp 1190 4
imp 1070 1191
all 1192
imp 1193 4
imp 1066 1194
imp 1195 4
imp 1196 4
imp 26 1197
imp 1198 4
imp 1199 4
all 1200
imp 1201 4
imp 1202 4
all 1203
imp 1204 4
imp 1205 330
imp 1206 4
imp 1207 4
imp 70 1208
imp 1209 4
imp 1210 4
all 1211
imp 1212 4
imp 1213 4
all 1214
imp 1215 4
imp 1049 1216
all 1217
imp 1218 4
imp 1045 1219
imp 1220 4
imp 1221 4
imp 26 1222
imp 1223 4
imp 1224 4
all 1225
imp 1226 4
imp 1227 4
all 1228
imp 1229 4
+ 239 1
= 1231 1032
imp 1232 4
all 1233
imp 1234 4
+ 1037 238
= 0 1236
imp 1237 4
all 1238
imp 1239 4
imp 1240 4
imp 1235 1241
imp 1242 4
= 48 842
imp 1244 4
all 1245
imp 1246 4
+ 847 11
= 443 1248
imp 1249 4
all 1250
imp 1251 4
imp 1252 4
imp 1247 1253
imp 1254 4
imp 1255 299
imp 1256 4
imp 1257 4
imp 1153 1258
imp 1259 4
imp 1260 4
all 1261
imp 1262 4
imp 1263 4
all 1264
imp 1265 4
imp 1266 330
imp 1267 4
imp 1268 4
imp 70 1269
imp 1270 4
imp 1271 4
all 1272
imp 1273 4
imp 1274 4
all 1275
imp 1276 4
imp 1070 1277
all 1278
imp 1279 4
imp 1066 1280
imp 1281 4
imp 1282 4
imp 26 1283
imp 1284 4
imp 1285 4
all 1286
imp 1287 4
imp 1288 4
all 1289
imp 1290 4
imp 1291 330
imp 1292 4
imp 1293 4
imp 70 1294
imp 1295 4
imp 1296 4
all 1297
imp 1298 4
imp 1299 4
all 1300
imp 1301 4
imp 1049 1302
all 1303
imp 1304 4
imp 1243 1305
imp 1306 4
imp 1307 4
imp 26 1308
imp 1309 4
imp 1310 4
all 1311
imp 1312 4
imp 1313 4
all 1314
imp 1315 4
= 164 1032
imp 1317 4
all 1318
imp 1319 4
+ 1037 49
= 0 1321
imp 1322 4
all 1323
imp 1324 4
imp 1325 4
imp 1320 1326
imp 1327 4
+ 166 1
= 1329 238
imp 1330 4
all 1331
imp 1332 4
imp 1333 96
+ 238 1
= 1335 165
imp 1336 4
all 1337
imp 1338 4
+ 89 27
= 1340 542
= 55 1160
imp 1342 4
all 1343
imp 1344 4
imp 1345 160
all 1346
all 1347
s 443
* 1349 11
s 1350
= 164 1351
imp 1352 4
all 1353
imp 1354 4
* 1 1351
+ 1356 49
= 0 1357
imp 1358 4
all 1359
imp 1360 4
imp 1361 4
imp 1355 1362
imp 1363 4
imp 1364 4
imp 1348 1365
imp 1366 4
imp 1367 4
imp 120 1368
imp 1369 4
imp 1370 4
all 1371
imp 1372 4
imp 1373 4
all 1374
imp 1375 4
= 55 1050
imp 1377 4
all 1378
imp 1379 4
imp 1380 160
all 1381
all 1382
* 520 11
s 1384
= 202 1385
imp 1386 4
all 1387
imp 1388 4
* 1 1385
+ 1390 30
= 0 1391
imp 1392 4
all 1393
imp 1394 4
imp 1395 4
imp 1389 1396
imp 1397 4
imp 1398 4
imp 1383 1399
imp 1400 4
imp 1401 4
imp 120 1402
imp 1403 4
imp 1404 4
all 1405
imp 1406 4
imp 1407 4
all 1408
imp 1409 4
imp 1410 273
imp 1411 4
imp 1412 4
imp 1376 1413
imp 1414 4
imp 1415 4
imp 1341 1416
imp 1417 4
imp 1418 4
all 1419
imp 1420 4
imp 1421 4
all 1422
imp 1423 4
imp 1424 4
all 1425
imp 1426 4
imp 1427 4
all 1428
imp 1429 4
imp 1339 1430
imp 1431 4
imp 1334 1432
imp 1433 4
= 238 2
imp 1435 4
all 1436
imp 1437 4
imp 1438 506
imp 1438 4
imp 1440 509
imp 1441 4
imp 1439 1442
imp 1443 4
imp 1444 4
imp 1434 1445
imp 1446 4
imp 1447 4
all 1448
imp 1449 4
imp 1450 660
imp 1451 4
imp 1452 4
all 1453
imp 1454 4
imp 1455 4
all 1456
imp 1457 4
imp 1458 330
imp 1459 4
imp 1460 4
imp 70 1461
imp 1462 4
imp 1463 4
all 1464
imp 1465 4
imp 1466 4
all 1467
imp 1468 4
imp 1049 1469
all 1470
imp 1471 4
imp 1328 1472
imp 1473 4
imp 1474 4
imp 26 1475
imp 1476 4
imp 1477 4
all 1478
imp 1479 4
imp 1480 4
all 1481
imp 1482 4
= 202 1032
imp 1484 4
all 1485
imp 1486 4
+ 1037 30
= 0 1488
imp 1489 4
all 1490
imp 1491 4
imp 1492 4
imp 1487 1493
imp 1494 4
* 71 165
s 1496
= 48 1497
imp 1498 4
all 1499
imp 1500 4
* 1 1497
+ 1502 11
= 402 1503
imp 1504 4
all 1505
imp 1506 4
imp 1507 4
imp 1501 1508
imp 1509 4
imp 1510 299
imp 1511 4
imp 1512 4
imp 1450 1513
imp 1514 4
imp 1515 4
all 1516
imp 1517 4
imp 1518 4
all 1519
imp 1520 4
imp 1521 330
imp 1522 4
imp 1523 4
imp 70 1524
imp 1525 4
imp 1526 4
all 1527
imp 1528 4
imp 1529 4
all 1530
imp 1531 4
imp 1049 1532
all 1533
imp 1534 4
imp 1495 1535
imp 1536 4
imp 1537 4
imp 26 1538
imp 1539 4
imp 1540 4
all 1541
imp 1542 4
imp 1543 4
all 1544
imp 1545 4
= 29 1032
imp 1547 4
all 1548
imp 1549 4
+ 1037 27
= 0 1551
imp 1552 4
all 1553
imp 1554 4
imp 1555 4
imp 1550 1556
imp 1557 4
= 164 9
imp 1559 4
all 1560
imp 1561 4
imp 1562 96
= 10 49
imp 1564 4
all 1565
imp 1566 4
+ 9 27
= 1568 103
= 164 205
imp 1570 4
all 1571
imp 1572 4
+ 210 49
= 0 1574
imp 1575 4
all 1576
imp 1577 4
imp 1578 4
imp 1573 1579
imp 1580 4
imp 1581 4
imp 201 1582
imp 1583 4
imp 1584 4
imp 120 1585
imp 1586 4
imp 1587 4
all 1588
imp 1589 4
imp 1590 4
all 1591
imp 1592 4
= 55 9
imp 1594 4
all 1595
imp 1596 4
imp 1597 160
all 1598
all 1599
* 107 11
s 1601
= 202 1602
imp 1603 4
all 1604
imp 1605 4
* 1 1602
+ 1607 30
= 0 1608
imp 1609 4
all 1610
imp 1611 4
imp 1612 4
imp 1606 1613
imp 1614 4
imp 1615 4
imp 1600 1616
imp 1617 4
imp 1618 4
imp 120 1619
imp 1620 4
imp 1621 4
all 1622
imp 1623 4
imp 1624 4
all 1625
imp 1626 4
imp 1627 273
imp 1628 4
imp 1629 4
imp 1593 1630
imp 1631 4
imp 1632 4
imp 1569 1633
imp 1634 4
imp 1635 4
all 1636
imp 1637 4
imp 1638 4
all 1639
imp 1640 4
imp 1641 4
all 1642
imp 1643 4
imp 1644 4
all 1645
imp 1646 4
imp 1567 1647
imp 1648 4
imp 1563 1649
imp 1650 4
imp 1651 299
imp 1652 4
imp 1653 4
imp 1450 1654
imp 1655 4
imp 1656 4
all 1657
imp 1658 4
imp 1659 4
all 1660
imp 1661 4
imp 1662 330
imp 1663 4
imp 1664 4
imp 70 1665
imp 1666 4
imp 1667 4
all 1668
imp 1669 4
imp 1670 4
all 1671
imp 1672 4
imp 1049 1673
all 1674
imp 1675 4
imp 1558 1676
imp 1677 4
imp 1678 4
imp 26 1679
imp 1680 4
imp 1681 4
all 1682
imp 1683 4
imp 1684 4
all 1685
imp 1686 4
+ 30 11
+ 27 0
* 49 1
+ 1689 1690
= 1688 1691
imp 1687 1692
imp 1546 1693
imp 1483 1694
imp 1316 1695
imp 1230 1696
imp 1028 1697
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
imp 1140 724
imp 1711 4
imp 1712 4
all 1713
imp 1714 4
imp 1715 634
imp 1716 4
imp 1717 4
all 1718
imp 1719 4
imp 1720 4
all 1721
imp 1722 4
imp 1723 1172
imp 1724 4
imp 1725 4
all 1726
imp 1727 4
imp 1728 4
all 1729
imp 1730 4
imp 1731 330
imp 1732 4
imp 1733 4
imp 70 1734
imp 1735 4
imp 1736 4
all 1737
imp 1738 4
imp 1739 4
all 1740
imp 1741 4
imp 1070 1742
all 1743
imp 1744 4
imp 1066 1745
imp 1746 4
imp 1747 4
imp 26 1748
imp 1749 4
imp 1750 4
all 1751
imp 1752 4
imp 1753 4
all 1754
imp 1755 4
imp 1756 330
imp 1757 4
imp 1758 4
imp 70 1759
imp 1760 4
imp 1761 4
all 1762
imp 1763 4
imp 1764 4
all 1765
imp 1766 4
imp 1049 1767
all 1768
imp 1769 4
imp 1045 1770
imp 1771 4
imp 1772 4
imp 26 1773
imp 1774 4
imp 1775 4
all 1776
imp 1777 4
imp 1778 4
all 1779
imp 1780 4
imp 1723 1258
imp 1782 4
imp 1783 4
all 1784
imp 1785 4
imp 1786 4
all 1787
imp 1788 4
imp 1789 330
imp 1790 4
imp 1791 4
imp 70 1792
imp 1793 4
imp 1794 4
all 1795
imp 1796 4
imp 1797 4
all 1798
imp 1799 4
imp 1070 1800
all 1801
imp 1802 4
imp 1066 1803
imp 1804 4
imp 1805 4
imp 26 1806
imp 1807 4
imp 1808 4
all 1809
imp 1810 4
imp 1811 4
all 1812
imp 1813 4
imp 1814 330
imp 1815 4
imp 1816 4
imp 70 1817
imp 1818 4
imp 1819 4
all 1820
imp 1821 4
imp 1822 4
all 1823
imp 1824 4
imp 1049 1825
all 1826
imp 1827 4
imp 1243 1828
imp 1829 4
imp 1830 4
imp 26 1831
imp 1832 4
imp 1833 4
all 1834
imp 1835 4
imp 1836 4
all 1837
imp 1838 4
imp 1440 506
imp 1438 509
imp 1841 4
imp 1840 1842
imp 1843 4
imp 1844 4
imp 1434 1845
imp 1846 4
imp 1847 4
all 1848
imp 1849 4
imp 1850 660
imp 1851 4
imp 1852 4
all 1853
imp 1854 4
imp 1855 4
all 1856
imp 1857 4
imp 1858 330
imp 1859 4
imp 1860 4
imp 70 1861
imp 1862 4
imp 1863 4
all 1864
imp 1865 4
imp 1866 4
all 1867
imp 1868 4
imp 1049 1869
all 1870
imp 1871 4
imp 1328 1872
imp 1873 4
imp 1874 4
imp 26 1875
imp 1876 4
imp 1877 4
all 1878
imp 1879 4
imp 1880 4
all 1881
imp 1882 4
imp 1850 1513
imp 1884 4
imp 1885 4
all 1886
imp 1887 4
imp 1888 4
all 1889
imp 1890 4
imp 1891 330
imp 1892 4
imp 1893 4
imp 70 1894
imp 1895 4
imp 1896 4
all 1897
imp 1898 4
imp 1899 4
all 1900
imp 1901 4
imp 1049 1902
all 1903
imp 1904 4
imp 1495 1905
imp 1906 4
imp 1907 4
imp 26 1908
imp 1909 4
imp 1910 4
all 1911
imp 1912 4
imp 1913 4
all 1914
imp 1915 4
imp 1850 1654
imp 1917 4
imp 1918 4
all 1919
imp 1920 4
imp 1921 4
all 1922
imp 1923 4
imp 1924 330
imp 1925 4
imp 1926 4
imp 70 1927
imp 1928 4
imp 1929 4
all 1930
imp 1931 4
imp 1932 4
all 1933
imp 1934 4
imp 1049 1935
all 1936
imp 1937 4
imp 1558 1938
imp 1939 4
imp 1940 4
imp 26 1941
imp 1942 4
imp 1943 4
all 1944
imp 1945 4
imp 1946 4
all 1947
imp 1948 4
imp 1949 1692
imp 1916 1950
imp 1883 1951
imp 1839 1952
imp 1781 1953
imp 1028 1954
all 1955
all 1956
all 1957
all 1958
all 1959
all 1960
all 1961
all 1962
all 1963
all 1964
all 1965
imp 1966 1966
= 202 1053
imp 1968 4
all 1969
imp 1970 4
+ 1058 30
= 0 1972
imp 1973 4
all 1974
imp 1975 4
imp 1976 4
imp 1971 1977
imp 1978 4
= 29 452
imp 1980 4
all 1981
imp 1982 4
+ 457 27
= 0 1984
imp 1985 4
all 1986
imp 1987 4
imp 1988 4
imp 1983 1989
imp 1990 4
= 48 534
imp 1992 4
all 1993
imp 1994 4
s 406
+ 1996 1
= 1997 194
imp 1998 4
all 1999
imp 2000 4
imp 2001 96
= 397 406
imp 2003 4
all 2004
imp 2005 4
= 403 1083
v n35
= 55 2008
imp 2009 4
all 2010
imp 2011 4
imp 2012 160
all 2013
all 2014
v n33
s 2016
* 2017 11
s 2018
= 164 2019
imp 2020 4
all 2021
imp 2022 4
* 1 2019
+ 2024 49
= 0 2025
imp 2026 4
all 2027
imp 2028 4
imp 2029 4
imp 2023 2030
imp 2031 4
imp 2032 4
imp 2015 2033
imp 2034 4
imp 2035 4
imp 120 2036
imp 2037 4
imp 2038 4
all 2039
imp 2040 4
imp 2041 4
all 2042
imp 2043 4
imp 2044 480
imp 2045 4
imp 2046 4
imp 2007 2047
imp 2048 4
imp 2049 4
all 2050
imp 2051 4
imp 2052 4
all 2053
imp 2054 4
imp 2055 4
all 2056
imp 2057 4
imp 2058 4
all 2059
imp 2060 4
imp 2006 2061
imp 2062 4
imp 2002 2063
imp 2064 4
imp 2065 514
imp 2066 4
imp 2067 4
all 2068
imp 2069 4
imp 2070 634
imp 2071 4
imp 2072 4
all 2073
imp 2074 4
imp 2075 4
all 2076
imp 2077 4
* 71 406
s 2079
= 48 2080
imp 2081 4
all 2082
imp 2083 4
* 1 2080
+ 2085 11
= 1091 2086
imp 2087 4
all 2088
imp 2089 4
imp 2090 4
imp 2084 2091
imp 2092 4
imp 2093 299
imp 2094 4
imp 2095 4
imp 2078 2096
imp 2097 4
imp 2098 4
all 2099
imp 2100 4
imp 2101 4
all 2102
imp 2103 4
imp 2104 330
imp 2105 4
imp 2106 4
imp 70 2107
imp 2108 4
imp 2109 4
all 2110
imp 2111 4
imp 2112 4
all 2113
imp 2114 4
imp 1995 2115
all 2116
imp 2117 4
imp 1991 2118
imp 2119 4
imp 2120 4
imp 26 2121
imp 2122 4
imp 2123 4
all 2124
imp 2125 4
imp 2126 4
all 2127
imp 2128 4
imp 2129 330
imp 2130 4
imp 2131 4
imp 70 2132
imp 2133 4
imp 2134 4
all 2135
imp 2136 4
imp 2137 4
all 2138
imp 2139 4
imp 1070 2140
all 2141
imp 2142 4
imp 1979 2143
imp 2144 4
imp 2145 4
imp 26 2146
imp 2147 4
imp 2148 4
all 2149
imp 2150 4
imp 2151 4
all 2152
imp 2153 4
imp 2065 724
imp 2155 4
imp 2156 4
all 2157
imp 2158 4
imp 2159 634
imp 2160 4
imp 2161 4
all 2162
imp 2163 4
imp 2164 4
all 2165
imp 2166 4
imp 2167 2096
imp 2168 4
imp 2169 4
all 2170
imp 2171 4
imp 2172 4
all 2173
imp 2174 4
imp 2175 330
imp 2176 4
imp 2177 4
imp 70 2178
imp 2179 4
imp 2180 4
all 2181
imp 2182 4
imp 2183 4
all 2184
imp 2185 4
imp 1995 2186
all 2187
imp 2188 4
imp 1991 2189
imp 2190 4
imp 2191 4
imp 26 2192
imp 2193 4
imp 2194 4
all 2195
imp 2196 4
imp 2197 4
all 2198
imp 2199 4
imp 2200 330
imp 2201 4
imp 2202 4
imp 70 2203
imp 2204 4
imp 2205 4
all 2206
imp 2207 4
imp 2208 4
all 2209
imp 2210 4
imp 1070 2211
all 2212
imp 2213 4
imp 1066 2214
imp 2215 4
imp 2216 4
imp 26 2217
imp 2218 4
imp 2219 4
all 2220
imp 2221 4
imp 2222 4
all 2223
imp 2224 4
+ 11 49
= 2226 1
imp 2227 4
imp 2225 2228
imp 2229 4
imp 2230 4
imp 2154 2231
imp 2232 4
imp 2233 4
all 2234
imp 2235 4
imp 2236 4
all 2237
= 1231 1385
imp 2239 4
all 2240
imp 2241 4
+ 1390 238
= 0 2243
imp 2244 4
all 2245
imp 2246 4
imp 2247 4
imp 2242 2248
imp 2249 4
= 48 194
imp 2251 4
all 2252
imp 2253 4
s 121
+ 2255 1
= 2256 49
imp 2257 4
all 2258
imp 2259 4
imp 2260 96
= 98 121
imp 2262 4
all 2263
imp 2264 4
= 104 534
= 55 414
imp 2267 4
all 2268
imp 2269 4
imp 2270 160
all 2271
all 2272
s 1160
* 2274 11
s 2275
= 164 2276
imp 2277 4
all 2278
imp 2279 4
* 1 2276
+ 2281 49
= 0 2282
imp 2283 4
all 2284
imp 2285 4
imp 2286 4
imp 2280 2287
imp 2288 4
imp 2289 4
imp 2273 2290
imp 2291 4
imp 2292 4
imp 120 2293
imp 2294 4
imp 2295 4
all 2296
imp 2297 4
imp 2298 4
all 2299
imp 2300 4
imp 2301 276
imp 2302 4
imp 2303 4
imp 2266 2304
imp 2305 4
imp 2306 4
all 2307
imp 2308 4
imp 2309 4
all 2310
imp 2311 4
imp 2312 4
all 2313
imp 2314 4
imp 2315 4
all 2316
imp 2317 4
imp 2265 2318
imp 2319 4
imp 2261 2320
imp 2321 4
imp 2322 299
imp 2323 4
imp 2324 4
imp 855 2325
imp 2326 4
imp 2327 4
all 2328
imp 2329 4
imp 2330 4
all 2331
imp 2332 4
imp 2333 330
imp 2334 4
imp 2335 4
imp 70 2336
imp 2337 4
imp 2338 4
all 2339
imp 2340 4
imp 2341 4
all 2342
imp 2343 4
imp 2254 2344
all 2345
imp 2346 4
imp 2250 2347
imp 2348 4
imp 2349 4
imp 26 2350
imp 2351 4
imp 2352 4
all 2353
imp 2354 4
imp 2355 4
all 2356
imp 2357 4
= 72 2
imp 2359 4
all 2360
imp 2361 4
= 79 2
imp 2363 4
all 2364
imp 2365 4
= 29 580
imp 2367 4
all 2368
imp 2369 4
+ 585 27
= 0 2371
imp 2372 4
all 2373
imp 2374 4
imp 2375 4
imp 2370 2376
imp 2377 4
= 48 1050
imp 2379 4
all 2380
imp 2381 4
* 71 443
s 2383
= 55 2384
imp 2385 4
all 2386
imp 2387 4
* 1 2384
+ 2389 0
= 404 2390
imp 2391 4
all 2392
imp 2393 4
imp 2394 4
imp 2388 2395
imp 2396 4
+ 543 1
= 2398 49
imp 2399 4
all 2400
imp 2401 4
imp 2402 96
= 98 542
imp 2404 4
all 2405
imp 2406 4
= 104 443
v n26
= 55 2409
imp 2410 4
all 2411
imp 2412 4
imp 2413 160
all 2414
all 2415
v n24
s 2417
* 2418 11
s 2419
= 164 2420
imp 2421 4
all 2422
imp 2423 4
* 1 2420
+ 2425 49
= 0 2426
imp 2427 4
all 2428
imp 2429 4
imp 2430 4
imp 2424 2431
imp 2432 4
imp 2433 4
imp 2416 2434
imp 2435 4
imp 2436 4
imp 120 2437
imp 2438 4
imp 2439 4
all 2440
imp 2441 4
imp 2442 4
all 2443
imp 2444 4
imp 2445 276
imp 2446 4
imp 2447 4
imp 2408 2448
imp 2449 4
imp 2450 4
all 2451
imp 2452 4
imp 2453 4
all 2454
imp 2455 4
imp 2456 4
all 2457
imp 2458 4
imp 2459 4
all 2460
imp 2461 4
imp 2407 2462
imp 2463 4
imp 2403 2464
imp 2465 4
imp 2466 299
imp 2467 4
imp 2468 4
imp 2397 2469
imp 2470 4
imp 2471 4
all 2472
imp 2473 4
imp 2474 4
all 2475
imp 2476 4
imp 2477 330
imp 2478 4
imp 2479 4
imp 70 2480
imp 2481 4
imp 2482 4
all 2483
imp 2484 4
imp 2485 4
all 2486
imp 2487 4
imp 2382 2488
all 2489
imp 2490 4
imp 2378 2491
imp 2492 4
imp 2493 4
imp 26 2494
imp 2495 4
imp 2496 4
all 2497
imp 2498 4
imp 2499 4
all 2500
imp 2501 4
= 202 168
imp 2503 4
all 2504
imp 2505 4
+ 173 30
= 0 2507
imp 2508 4
all 2509
imp 2510 4
imp 2511 4
imp 2506 2512
imp 2513 4
= 48 402
imp 2515 4
all 2516
imp 2517 4
s 534
* 2519 11
s 2520
= 29 2521
imp 2522 4
all 2523
imp 2524 4
* 1 2521
+ 2526 27
= 0 2527
imp 2528 4
all 2529
imp 2530 4
imp 2531 4
imp 2525 2532
imp 2533 4
= 48 443
imp 2535 4
all 2536
imp 2537 4
+ 1092 1
= 2539 194
imp 2540 4
all 2541
imp 2542 4
imp 2543 96
= 397 1091
imp 2545 4
all 2546
imp 2547 4
v n31
= 403 2549
v n36
= 55 2551
imp 2552 4
all 2553
imp 2554 4
imp 2555 160
all 2556
all 2557
v n34
s 2559
* 2560 11
s 2561
= 164 2562
imp 2563 4
all 2564
imp 2565 4
* 1 2562
+ 2567 49
= 0 2568
imp 2569 4
all 2570
imp 2571 4
imp 2572 4
imp 2566 2573
imp 2574 4
imp 2575 4
imp 2558 2576
imp 2577 4
imp 2578 4
imp 120 2579
imp 2580 4
imp 2581 4
all 2582
imp 2583 4
imp 2584 4
all 2585
imp 2586 4
imp 2587 480
imp 2588 4
imp 2589 4
imp 2550 2590
imp 2591 4
imp 2592 4
all 2593
imp 2594 4
imp 2595 4
all 2596
imp 2597 4
imp 2598 4
all 2599
imp 2600 4
imp 2601 4
all 2602
imp 2603 4
imp 2548 2604
imp 2605 4
imp 2544 2606
imp 2607 4
imp 2608 514
imp 2609 4
imp 2610 4
all 2611
imp 2612 4
imp 2613 634
imp 2614 4
imp 2615 4
all 2616
imp 2617 4
imp 2618 4
all 2619
imp 2620 4
* 71 1091
s 2622
= 48 2623
imp 2624 4
all 2625
imp 2626 4
v n29
* 1 2623
+ 2629 11
= 2628 2630
imp 2631 4
all 2632
imp 2633 4
imp 2634 4
imp 2627 2635
imp 2636 4
imp 2637 299
imp 2638 4
imp 2639 4
imp 2621 2640
imp 2641 4
imp 2642 4
all 2643
imp 2644 4
imp 2645 4
all 2646
imp 2647 4
imp 2648 330
imp 2649 4
imp 2650 4
imp 70 2651
imp 2652 4
imp 2653 4
all 2654
imp 2655 4
imp 2656 4
all 2657
imp 2658 4
imp 2538 2659
all 2660
imp 2661 4
imp 2534 2662
imp 2663 4
imp 2664 4
imp 26 2665
imp 2666 4
imp 2667 4
all 2668
imp 2669 4
imp 2670 4
all 2671
imp 2672 4
imp 2673 330
imp 2674 4
imp 2675 4
imp 70 2676
imp 2677 4
imp 2678 4
all 2679
imp 2680 4
imp 2681 4
all 2682
imp 2683 4
imp 2518 2684
all 2685
imp 2686 4
imp 2514 2687
imp 2688 4
imp 2689 4
imp 26 2690
imp 2691 4
imp 2692 4
all 2693
imp 2694 4
imp 2695 4
all 2696
imp 2697 4
= 29 168
imp 2699 4
all 2700
imp 2701 4
+ 173 27
= 0 2703
imp 2704 4
all 2705
imp 2706 4
imp 2707 4
imp 2702 2708
imp 2709 4
imp 2608 724
imp 2711 4
imp 2712 4
all 2713
imp 2714 4
imp 2715 634
imp 2716 4
imp 2717 4
all 2718
imp 2719 4
imp 2720 4
all 2721
imp 2722 4
imp 2723 2640
imp 2724 4
imp 2725 4
all 2726
imp 2727 4
imp 2728 4
all 2729
imp 2730 4
imp 2731 330
imp 2732 4
imp 2733 4
imp 70 2734
imp 2735 4
imp 2736 4
all 2737
imp 2738 4
imp 2739 4
all 2740
imp 2741 4
imp 2538 2742
all 2743
imp 2744 4
imp 2534 2745
imp 2746 4
imp 2747 4
imp 26 2748
imp 2749 4
imp 2750 4
all 2751
imp 2752 4
imp 2753 4
all 2754
imp 2755 4
imp 2756 330
imp 2757 4
imp 2758 4
imp 70 2759
imp 2760 4
imp 2761 4
all 2762
imp 2763 4
imp 2764 4
all 2765
imp 2766 4
imp 2518 2767
all 2768
imp 2769 4
imp 2710 2770
imp 2771 4
imp 2772 4
imp 26 2773
imp 2774 4
imp 2775 4
all 2776
imp 2777 4
imp 2778 4
all 2779
imp 2780 4
imp 2781 798
imp 2782 4
imp 2783 4
imp 2698 2784
imp 2785 4
imp 2786 4
all 2787
imp 2788 4
imp 2789 4
all 2790
imp 2791 4
imp 2502 2792
imp 2366 2793
= 55 1155
imp 2795 4
all 2796
imp 2797 4
+ 1161 0
= 1160 2799
imp 2800 4
all 2801
imp 2802 4
imp 2803 4
imp 2798 2804
imp 2805 4
imp 2806 302
imp 2807 4
imp 2808 4
all 2809
imp 2810 4
imp 2811 4
all 2812
imp 2813 4
imp 2814 330
imp 2815 4
imp 2816 4
imp 70 2817
imp 2818 4
imp 2819 4
all 2820
imp 2821 4
imp 2822 4
all 2823
imp 2824 4
imp 53 2825
all 2826
imp 2827 4
imp 46 2828
imp 2829 4
imp 2830 4
imp 26 2831
imp 2832 4
imp 2833 4
all 2834
imp 2835 4
imp 2836 4
all 2837
imp 2838 4
* 71 2628
s 2840
= 48 2841
imp 2842 4
all 2843
imp 2844 4
* 1 2841
+ 2846 11
= 1083 2847
imp 2848 4
all 2849
imp 2850 4
imp 2851 4
imp 2845 2852
imp 2853 4
imp 2854 299
imp 2855 4
imp 2856 4
imp 642 2857
imp 2858 4
imp 2859 4
all 2860
imp 2861 4
imp 2862 4
all 2863
imp 2864 4
imp 2865 330
imp 2866 4
imp 2867 4
imp 70 2868
imp 2869 4
imp 2870 4
all 2871
imp 2872 4
imp 2873 4
all 2874
imp 2875 4
imp 388 2876
all 2877
imp 2878 4
imp 384 2879
imp 2880 4
imp 2881 4
imp 26 2882
imp 2883 4
imp 2884 4
all 2885
imp 2886 4
imp 2887 4
all 2888
imp 2889 4
imp 2890 330
imp 2891 4
imp 2892 4
imp 70 2893
imp 2894 4
imp 2895 4
all 2896
imp 2897 4
imp 2898 4
all 2899
imp 2900 4
imp 372 2901
all 2902
imp 2903 4
imp 367 2904
imp 2905 4
imp 2906 4
imp 26 2907
imp 2908 4
imp 2909 4
all 2910
imp 2911 4
imp 2912 4
all 2913
imp 2914 4
imp 737 2857
imp 2916 4
imp 2917 4
all 2918
imp 2919 4
imp 2920 4
all 2921
imp 2922 4
imp 2923 330
imp 2924 4
imp 2925 4
imp 70 2926
imp 2927 4
imp 2928 4
all 2929
imp 2930 4
imp 2931 4
all 2932
imp 2933 4
imp 388 2934
all 2935
imp 2936 4
imp 384 2937
imp 2938 4
imp 2939 4
imp 26 2940
imp 2941 4
imp 2942 4
all 2943
imp 2944 4
imp 2945 4
all 2946
imp 2947 4
imp 2948 330
imp 2949 4
imp 2950 4
imp 70 2951
imp 2952 4
imp 2953 4
all 2954
imp 2955 4
imp 2956 4
all 2957
imp 2958 4
imp 372 2959
all 2960
imp 2961 4
imp 254 2962
imp 2963 4
imp 2964 4
imp 26 2965
imp 2966 4
imp 2967 4
all 2968
imp 2969 4
imp 2970 4
all 2971
imp 2972 4
imp 2973 798
imp 2974 4
imp 2975 4
imp 2915 2976
imp 2977 4
imp 2978 4
all 2979
imp 2980 4
imp 2981 4
all 2982
imp 2983 4
imp 2839 2984
imp 7 2985
all 2986
= 2417 81
imp 2988 4
all 2989
imp 2990 4
imp 2991 4
imp 78 2992
imp 2993 4
imp 2994 302
imp 2995 4
imp 2996 4
all 2997
imp 2998 4
imp 2999 4
all 3000
imp 3001 4
imp 3002 330
imp 3003 4
imp 3004 4
imp 70 3005
imp 3006 4
imp 3007 4
all 3008
imp 3009 4
imp 3010 4
all 3011
imp 3012 4
imp 53 3013
all 3014
imp 3015 4
imp 46 3016
imp 3017 4
imp 3018 4
imp 26 3019
imp 3020 4
imp 3021 4
all 3022
imp 3023 4
imp 3024 4
all 3025
imp 3026 4
= 2549 650
imp 3028 4
all 3029
imp 3030 4
imp 3031 4
imp 648 3032
imp 3033 4
imp 3034 299
imp 3035 4
imp 3036 4
imp 642 3037
imp 3038 4
imp 3039 4
all 3040
imp 3041 4
imp 3042 4
all 3043
imp 3044 4
imp 3045 330
imp 3046 4
imp 3047 4
imp 70 3048
imp 3049 4
imp 3050 4
all 3051
imp 3052 4
imp 3053 4
all 3054
imp 3055 4
imp 388 3056
all 3057
imp 3058 4
imp 384 3059
imp 3060 4
imp 3061 4
imp 26 3062
imp 3063 4
imp 3064 4
all 3065
imp 3066 4
imp 3067 4
all 3068
imp 3069 4
imp 3070 330
imp 3071 4
imp 3072 4
imp 70 3073
imp 3074 4
imp 3075 4
all 3076
imp 3077 4
imp 3078 4
all 3079
imp 3080 4
imp 372 3081
all 3082
imp 3083 4
imp 367 3084
imp 3085 4
imp 3086 4
imp 26 3087
imp 3088 4
imp 3089 4
all 3090
imp 3091 4
imp 3092 4
all 3093
imp 3094 4
imp 737 3037
imp 3096 4
imp 3097 4
all 3098
imp 3099 4
imp 3100 4
all 3101
imp 3102 4
imp 3103 330
imp 3104 4
imp 3105 4
imp 70 3106
imp 3107 4
imp 3108 4
all 3109
imp 3110 4
imp 3111 4
all 3112
imp 3113 4
imp 388 3114
all 3115
imp 3116 4
imp 384 3117
imp 3118 4
imp 3119 4
imp 26 3120
imp 3121 4
imp 3122 4
all 3123
imp 3124 4
imp 3125 4
all 3126
imp 3127 4
imp 3128 330
imp 3129 4
imp 3130 4
imp 70 3131
imp 3132 4
imp 3133 4
all 3134
imp 3135 4
imp 3136 4
all 3137
imp 3138 4
imp 372 3139
all 3140
imp 3141 4
imp 254 3142
imp 3143 4
imp 3144 4
imp 26 3145
imp 3146 4
imp 3147 4
all 3148
imp 3149 4
imp 3150 4
all 3151
imp 3152 4
imp 3153 798
imp 3154 4
imp 3155 4
imp 3095 3156
imp 3157 4
imp 3158 4
all 3159
imp 3160 4
imp 3161 4
all 3162
imp 3163 4
imp 3027 3164
imp 7 3165
all 3166
all 3167
hyp
mp 815 3169 3169
spec 814 194 3170
spec 3168 105 3171
spec 2987 89 3172
spec 2794 27 3173
mp 2362 3174 3169
mp 2358 3175 3169
+ 27 72
+ 11 105
* 194 238
+ 3178 3179
= 3177 3180
+ 0 89
+ 1 79
* 194 49
+ 3183 3184
= 3182 3185
+ 27 103
= 3187 0
+ 11 368
= 3189 1
imp 3190 4
imp 3188 3191
imp 3192 4
imp 3193 4
imp 3186 3194
imp 3195 4
imp 3196 4
imp 3181 3197
imp 3198 4
imp 3199 4
all 3200
imp 3201 4
imp 3202 4
all 3203
imp 3204 4
imp 3205 4
all 3206
imp 3207 4
imp 3208 4
all 3209
imp 3210 4
+ 27 79
+ 11 194
* 1050 368
+ 3213 3214
= 3212 3215
+ 0 72
+ 1 105
* 1050 238
+ 3218 3219
= 3217 3220
+ 27 89
= 3222 0
+ 11 103
= 3224 1
imp 3225 4
imp 3223 3226
imp 3227 4
imp 3228 4
imp 3221 3229
imp 3230 4
imp 3231 4
imp 3216 3232
imp 3233 4
imp 3234 4
all 3235
imp 3236 4
imp 3237 4
all 3238
imp 3239 4
imp 3240 4
all 3241
imp 3242 4
imp 3243 4
all 3244
imp 3245 4
= 202 877
imp 3247 4
all 3248
imp 3249 4
+ 882 30
= 0 3251
imp 3252 4
all 3253
imp 3254 4
imp 3255 4
imp 3250 3256
imp 3257 4
= 48 121
imp 3259 4
all 3260
imp 3261 4
= 29 1351
imp 3263 4
all 3264
imp 3265 4
+ 1356 27
= 0 3267
imp 3268 4
all 3269
imp 3270 4
imp 3271 4
imp 3266 3272
imp 3273 4
= 48 404
imp 3275 4
all 3276
imp 3277 4
s 2628
+ 3279 1
= 3280 194
imp 3281 4
all 3282
imp 3283 4
imp 3284 96
= 397 2628
imp 3286 4
all 3287
imp 3288 4
v n32
= 403 3290
v n37
= 55 3292
imp 3293 4
all 3294
imp 3295 4
imp 3296 160
all 3297
all 3298
s 2008
* 3300 11
s 3301
= 164 3302
imp 3303 4
all 3304
imp 3305 4
* 1 3302
+ 3307 49
= 0 3308
imp 3309 4
all 3310
imp 3311 4
imp 3312 4
imp 3306 3313
imp 3314 4
imp 3315 4
imp 3299 3316
imp 3317 4
imp 3318 4
imp 120 3319
imp 3320 4
imp 3321 4
all 3322
imp 3323 4
imp 3324 4
all 3325
imp 3326 4
imp 3327 480
imp 3328 4
imp 3329 4
imp 3291 3330
imp 3331 4
imp 3332 4
all 3333
imp 3334 4
imp 3335 4
all 3336
imp 3337 4
imp 3338 4
all 3339
imp 3340 4
imp 3341 4
all 3342
imp 3343 4
imp 3289 3344
imp 3345 4
imp 3285 3346
imp 3347 4
imp 3348 514
imp 3349 4
imp 3350 4
all 3351
imp 3352 4
imp 3353 634
imp 3354 4
imp 3355 4
all 3356
imp 3357 4
imp 3358 4
all 3359
imp 3360 4
imp 3361 2096
imp 3362 4
imp 3363 4
all 3364
imp 3365 4
imp 3366 4
all 3367
imp 3368 4
imp 3369 330
imp 3370 4
imp 3371 4
imp 70 3372
imp 3373 4
imp 3374 4
all 3375
imp 3376 4
imp 3377 4
all 3378
imp 3379 4
imp 3278 3380
all 3381
imp 3382 4
imp 3274 3383
imp 3384 4
imp 3385 4
imp 26 3386
imp 3387 4
imp 3388 4
all 3389
imp 3390 4
imp 3391 4
all 3392
imp 3393 4
imp 3394 330
imp 3395 4
imp 3396 4
imp 70 3397
imp 3398 4
imp 3399 4
all 3400
imp 3401 4
imp 3402 4
all 3403
imp 3404 4
imp 3262 3405
all 3406
imp 3407 4
imp 3258 3408
imp 3409 4
imp 3410 4
imp 26 3411
imp 3412 4
imp 3413 4
all 3414
imp 3415 4
imp 3416 4
all 3417
imp 3418 4
= 29 877
imp 3420 4
all 3421
imp 3422 4
+ 882 27
= 0 3424
imp 3425 4
all 3426
imp 3427 4
imp 3428 4
imp 3423 3429
imp 3430 4
imp 3348 724
imp 3432 4
imp 3433 4
all 3434
imp 3435 4
imp 3436 634
imp 3437 4
imp 3438 4
all 3439
imp 3440 4
imp 3441 4
all 3442
imp 3443 4
imp 3444 2096
imp 3445 4
imp 3446 4
all 3447
imp 3448 4
imp 3449 4
all 3450
imp 3451 4
imp 3452 330
imp 3453 4
imp 3454 4
imp 70 3455
imp 3456 4
imp 3457 4
all 3458
imp 3459 4
imp 3460 4
all 3461
imp 3462 4
imp 3278 3463
all 3464
imp 3465 4
imp 3274 3466
imp 3467 4
imp 3468 4
imp 26 3469
imp 3470 4
imp 3471 4
all 3472
imp 3473 4
imp 3474 4
all 3475
imp 3476 4
imp 3477 330
imp 3478 4
imp 3479 4
imp 70 3480
imp 3481 4
imp 3482 4
all 3483
imp 3484 4
imp 3485 4
all 3486
imp 3487 4
imp 3262 3488
all 3489
imp 3490 4
imp 3431 3491
imp 3492 4
imp 3493 4
imp 26 3494
imp 3495 4
imp 3496 4
all 3497
imp 3498 4
imp 3499 4
all 3500
imp 3501 4
+ 11 238
= 3503 1
imp 3504 4
imp 3502 3505
imp 3506 4
imp 3507 4
imp 3419 3508
imp 3509 4
imp 3510 4
all 3511
imp 3512 4
imp 3513 4
all 3514
= 1030 1053
imp 3516 4
all 3517
imp 3518 4
+ 1058 368
= 0 3520
imp 3521 4
all 3522
imp 3523 4
imp 3524 4
imp 3519 3525
imp 3526 4
= 391 49
imp 3528 4
all 3529
imp 3530 4
imp 3531 96
= 98 389
imp 3533 4
all 3534
imp 3535 4
= 104 404
imp 442 276
imp 3538 4
imp 3539 4
imp 3537 3540
imp 3541 4
imp 3542 4
all 3543
imp 3544 4
imp 3545 4
all 3546
imp 3547 4
imp 3548 4
all 3549
imp 3550 4
imp 3551 4
all 3552
imp 3553 4
imp 3536 3554
imp 3555 4
imp 3532 3556
imp 3557 4
imp 3558 299
imp 3559 4
imp 3560 4
imp 855 3561
imp 3562 4
imp 3563 4
all 3564
imp 3565 4
imp 3566 4
all 3567
imp 3568 4
imp 3569 330
imp 3570 4
imp 3571 4
imp 70 3572
imp 3573 4
imp 3574 4
all 3575
imp 3576 4
imp 3577 4
all 3578
imp 3579 4
imp 1070 3580
all 3581
imp 3582 4
imp 3527 3583
imp 3584 4
imp 3585 4
imp 26 3586
imp 3587 4
imp 3588 4
all 3589
imp 3590 4
imp 3591 4
all 3592
imp 3593 4
= 105 2
imp 3595 4
all 3596
imp 3597 4
+ 2519 1
= 3599 49
imp 3600 4
all 3601
imp 3602 4
imp 3603 96
= 98 534
imp 3605 4
all 3606
imp 3607 4
= 104 1160
= 55 1091
imp 3610 4
all 3611
imp 3612 4
imp 3613 160
all 3614
all 3615
s 2409
* 3617 11
s 3618
= 164 3619
imp 3620 4
all 3621
imp 3622 4
* 1 3619
+ 3624 49
= 0 3625
imp 3626 4
all 3627
imp 3628 4
imp 3629 4
imp 3623 3630
imp 3631 4
imp 3632 4
imp 3616 3633
imp 3634 4
imp 3635 4
imp 120 3636
imp 3637 4
imp 3638 4
all 3639
imp 3640 4
imp 3641 4
all 3642
imp 3643 4
imp 3644 276
imp 3645 4
imp 3646 4
imp 3609 3647
imp 3648 4
imp 3649 4
all 3650
imp 3651 4
imp 3652 4
all 3653
imp 3654 4
imp 3655 4
all 3656
imp 3657 4
imp 3658 4
all 3659
imp 3660 4
imp 3608 3661
imp 3662 4
imp 3604 3663
imp 3664 4
imp 3665 299
imp 3666 4
imp 3667 4
imp 2397 3668
imp 3669 4
imp 3670 4
all 3671
imp 3672 4
imp 3673 4
all 3674
imp 3675 4
imp 3676 330
imp 3677 4
imp 3678 4
imp 70 3679
imp 3680 4
imp 3681 4
all 3682
imp 3683 4
imp 3684 4
all 3685
imp 3686 4
imp 2518 3687
all 3688
imp 3689 4
imp 2710 3690
imp 3691 4
imp 3692 4
imp 26 3693
imp 3694 4
imp 3695 4
all 3696
imp 3697 4
imp 3698 4
all 3699
imp 3700 4
* 2255 11
s 3702
= 202 3703
imp 3704 4
all 3705
imp 3706 4
* 1 3703
+ 3708 30
= 0 3709
imp 3710 4
all 3711
imp 3712 4
imp 3713 4
imp 3707 3714
imp 3715 4
= 48 542
imp 3717 4
all 3718
imp 3719 4
* 1071 11
s 3721
= 29 3722
imp 3723 4
all 3724
imp 3725 4
* 1 3722
+ 3727 27
= 0 3728
imp 3729 4
all 3730
imp 3731 4
imp 3732 4
imp 3726 3733
imp 3734 4
= 48 1160
imp 3736 4
all 3737
imp 3738 4
s 1083
+ 3740 1
= 3741 194
imp 3742 4
all 3743
imp 3744 4
imp 3745 96
= 397 1083
imp 3747 4
all 3748
imp 3749 4
= 403 2016
v n38
= 55 3752
imp 3753 4
all 3754
imp 3755 4
imp 3756 160
all 3757
all 3758
s 2551
* 3760 11
s 3761
= 164 3762
imp 3763 4
all 3764
imp 3765 4
* 1 3762
+ 3767 49
= 0 3768
imp 3769 4
all 3770
imp 3771 4
imp 3772 4
imp 3766 3773
imp 3774 4
imp 3775 4
imp 3759 3776
imp 3777 4
imp 3778 4
imp 120 3779
imp 3780 4
imp 3781 4
all 3782
imp 3783 4
imp 3784 4
all 3785
imp 3786 4
imp 3787 480
imp 3788 4
imp 3789 4
imp 3751 3790
imp 3791 4
imp 3792 4
all 3793
imp 3794 4
imp 3795 4
all 3796
imp 3797 4
imp 3798 4
all 3799
imp 3800 4
imp 3801 4
all 3802
imp 3803 4
imp 3750 3804
imp 3805 4
imp 3746 3806
imp 3807 4
imp 3808 514
imp 3809 4
imp 3810 4
all 3811
imp 3812 4
imp 3813 634
imp 3814 4
imp 3815 4
all 3816
imp 3817 4
imp 3818 4
all 3819
imp 3820 4
imp 3821 2640
imp 3822 4
imp 3823 4
all 3824
imp 3825 4
imp 3826 4
all 3827
imp 3828 4
imp 3829 330
imp 3830 4
imp 3831 4
imp 70 3832
imp 3833 4
imp 3834 4
all 3835
imp 3836 4
imp 3837 4
all 3838
imp 3839 4
imp 3739 3840
all 3841
imp 3842 4
imp 3735 3843
imp 3844 4
imp 3845 4
imp 26 3846
imp 3847 4
imp 3848 4
all 3849
imp 3850 4
imp 3851 4
all 3852
imp 3853 4
imp 3854 330
imp 3855 4
imp 3856 4
imp 70 3857
imp 3858 4
imp 3859 4
all 3860
imp 3861 4
imp 3862 4
all 3863
imp 3864 4
imp 3720 3865
all 3866
imp 3867 4
imp 3716 3868
imp 3869 4
imp 3870 4
imp 26 3871
imp 3872 4
imp 3873 4
all 3874
imp 3875 4
imp 3876 4
all 3877
imp 3878 4
= 29 3703
imp 3880 4
all 3881
imp 3882 4
+ 3708 27
= 0 3884
imp 3885 4
all 3886
imp 3887 4
imp 3888 4
imp 3883 3889
imp 3890 4
imp 3808 724
imp 3892 4
imp 3893 4
all 3894
imp 3895 4
imp 3896 634
imp 3897 4
imp 3898 4
all 3899
imp 3900 4
imp 3901 4
all 3902
imp 3903 4
imp 3904 2640
imp 3905 4
imp 3906 4
all 3907
imp 3908 4
imp 3909 4
all 3910
imp 3911 4
imp 3912 330
imp 3913 4
imp 3914 4
imp 70 3915
imp 3916 4
imp 3917 4
all 3918
imp 3919 4
imp 3920 4
all 3921
imp 3922 4
imp 3739 3923
all 3924
imp 3925 4
imp 3735 3926
imp 3927 4
imp 3928 4
imp 26 3929
imp 3930 4
imp 3931 4
all 3932
imp 3933 4
imp 3934 4
all 3935
imp 3936 4
imp 3937 330
imp 3938 4
imp 3939 4
imp 70 3940
imp 3941 4
imp 3942 4
all 3943
imp 3944 4
imp 3945 4
all 3946
imp 3947 4
imp 3720 3948
all 3949
imp 3950 4
imp 3891 3951
imp 3952 4
imp 3953 4
imp 26 3954
imp 3955 4
imp 3956 4
all 3957
imp 3958 4
imp 3959 4
all 3960
imp 3961 4
imp 3962 798
imp 3963 4
imp 3964 4
imp 3879 3965
imp 3966 4
imp 3967 4
all 3968
imp 3969 4
imp 3970 4
all 3971
imp 3972 4
imp 3701 3973
imp 505 3974
spec 2987 79 3172
spec 3975 30 3976
mp 3598 3977 3169
mp 3594 3978 3169
+ 27 105
+ 11 1050
* 165 103
+ 3981 3982
= 3980 3983
+ 0 79
+ 1 194
* 165 368
+ 3986 3987
= 3985 3988
= 3177 0
+ 11 89
= 3991 1
imp 3992 4
imp 3990 3993
imp 3994 4
imp 3995 4
imp 3989 3996
imp 3997 4
imp 3998 4
imp 3984 3999
imp 4000 4
imp 4001 4
all 4002
imp 4003 4
imp 4004 4
all 4005
imp 4006 4
imp 4007 4
all 4008
imp 4009 4
imp 4010 4
all 4011
imp 4012 4
+ 27 194
+ 11 165
* 402 89
+ 4015 4016
= 4014 4017
+ 0 105
+ 1 1050
* 402 103
+ 4020 4021
= 4019 4022
= 3212 0
+ 11 72
= 4025 1
imp 4026 4
imp 4024 4027
imp 4028 4
imp 4029 4
imp 4023 4030
imp 4031 4
imp 4032 4
imp 4018 4033
imp 4034 4
imp 4035 4
all 4036
imp 4037 4
imp 4038 4
all 4039
imp 4040 4
imp 4041 4
all 4042
imp 4043 4
imp 4044 4
all 4045
imp 4046 4
+ 238 105
= 4048 3983
+ 238 72
= 4050 0
imp 4051 3993
imp 4052 4
imp 4053 4
imp 3989 4054
imp 4055 4
imp 4056 4
imp 4049 4057
imp 4058 4
imp 4059 4
all 4060
imp 4061 4
imp 4062 4
all 4063
imp 4064 4
imp 4065 4
all 4066
imp 4067 4
spec 4045 27 3169
+ 49 79
= 4070 3215
+ 30 72
= 4072 3220
+ 49 89
= 4074 30
imp 4075 3226
imp 4076 4
imp 4077 4
imp 4073 4078
imp 4079 4
imp 4080 4
imp 4071 4081
imp 4082 4
imp 4083 4
all 4084
imp 4085 4
imp 4086 4
all 4087
imp 4088 4
spec 4066 0 3169
+ 4019 3179
= 4072 4091
= 3222 3185
+ 30 103
= 4094 27
+ 0 368
= 4096 1
imp 4097 4
imp 4095 4098
imp 4099 4
imp 4100 4
imp 4093 4101
imp 4102 4
imp 4103 4
imp 4092 4104
imp 4105 4
imp 4106 4
all 4107
imp 4108 4
spec 4087 11 3169
+ 11 79
* 105 49
+ 4111 4112
= 3222 4113
+ 0 103
+ 1 72
* 105 30
+ 4116 4117
= 4115 4118
+ 27 368
= 4120 0
imp 4121 3505
imp 4122 4
imp 4123 4
imp 4119 4124
imp 4125 4
imp 4126 4
imp 4114 4127
imp 4128 4
spec 4107 1 3169
s 103
+ 4131 1
= 4132 877
imp 4133 4
all 4134
imp 4135 4
+ 882 103
= 0 4137
imp 4138 4
all 4139
imp 4140 4
imp 4141 4
imp 4136 4142
imp 4143 4
= 1072 238
imp 4145 4
all 4146
imp 4147 4
imp 4148 96
= 1335 404
imp 4150 4
all 4151
imp 4152 4
= 1340 414
imp 1119 1413
imp 4155 4
imp 4156 4
imp 4154 4157
imp 4158 4
imp 4159 4
all 4160
imp 4161 4
imp 4162 4
all 4163
imp 4164 4
imp 4165 4
all 4166
imp 4167 4
imp 4168 4
all 4169
imp 4170 4
imp 4153 4171
imp 4172 4
imp 4149 4173
imp 4174 4
imp 4175 1445
imp 4176 4
imp 4177 4
all 4178
imp 4179 4
imp 4180 1654
imp 4181 4
imp 4182 4
all 4183
imp 4184 4
imp 4185 4
all 4186
imp 4187 4
imp 4188 330
imp 4189 4
imp 4190 4
imp 70 4191
imp 4192 4
imp 4193 4
all 4194
imp 4195 4
imp 4196 4
all 4197
imp 4198 4
imp 3262 4199
all 4200
imp 4201 4
imp 4144 4202
imp 4203 4
imp 4204 4
imp 26 4205
imp 4206 4
imp 4207 4
all 4208
imp 4209 4
imp 4210 4
all 4211
imp 4212 4
= 521 877
imp 4214 4
all 4215
imp 4216 4
+ 882 105
= 0 4218
imp 4219 4
all 4220
imp 4221 4
imp 4222 4
imp 4217 4223
imp 4224 4
imp 4180 1172
imp 4226 4
imp 4227 4
all 4228
imp 4229 4
imp 4230 4
all 4231
imp 4232 4
imp 4233 330
imp 4234 4
imp 4235 4
imp 70 4236
imp 4237 4
imp 4238 4
all 4239
imp 4240 4
imp 4241 4
all 4242
imp 4243 4
imp 3262 4244
all 4245
imp 4246 4
imp 4225 4247
imp 4248 4
imp 4249 4
imp 26 4250
imp 4251 4
imp 4252 4
all 4253
imp 4254 4
imp 4255 4
all 4256
imp 4257 4
+ 1051 1
= 4259 877
imp 4260 4
all 4261
imp 4262 4
+ 882 1050
= 0 4264
imp 4265 4
all 4266
imp 4267 4
imp 4268 4
imp 4263 4269
imp 4270 4
* 71 2417
s 4272
= 48 4273
imp 4274 4
all 4275
imp 4276 4
* 1 4273
+ 4278 11
= 414 4279
imp 4280 4
all 4281
imp 4282 4
imp 4283 4
imp 4277 4284
imp 4285 4
imp 4286 299
imp 4287 4
imp 4288 4
imp 4180 4289
imp 4290 4
imp 4291 4
all 4292
imp 4293 4
imp 4294 4
all 4295
imp 4296 4
imp 4297 330
imp 4298 4
imp 4299 4
imp 70 4300
imp 4301 4
imp 4302 4
all 4303
imp 4304 4
imp 4305 4
all 4306
imp 4307 4
imp 3262 4308
all 4309
imp 4310 4
imp 4271 4311
imp 4312 4
imp 4313 4
imp 26 4314
imp 4315 4
imp 4316 4
all 4317
imp 4318 4
imp 4319 4
all 4320
imp 4321 4
= 1231 877
imp 4323 4
all 4324
imp 4325 4
+ 882 238
= 0 4327
imp 4328 4
all 4329
imp 4330 4
imp 4331 4
imp 4326 4332
imp 4333 4
imp 3361 2857
imp 4335 4
imp 4336 4
all 4337
imp 4338 4
imp 4339 4
all 4340
imp 4341 4
imp 4342 330
imp 4343 4
imp 4344 4
imp 70 4345
imp 4346 4
imp 4347 4
all 4348
imp 4349 4
imp 4350 4
all 4351
imp 4352 4
imp 3278 4353
all 4354
imp 4355 4
imp 3274 4356
imp 4357 4
imp 4358 4
imp 26 4359
imp 4360 4
imp 4361 4
all 4362
imp 4363 4
imp 4364 4
all 4365
imp 4366 4
imp 4367 330
imp 4368 4
imp 4369 4
imp 70 4370
imp 4371 4
imp 4372 4
all 4373
imp 4374 4
imp 4375 4
all 4376
imp 4377 4
imp 3262 4378
all 4379
imp 4380 4
imp 4334 4381
imp 4382 4
imp 4383 4
imp 26 4384
imp 4385 4
imp 4386 4
all 4387
imp 4388 4
imp 4389 4
all 4390
imp 4391 4
= 817 121
imp 4393 4
all 4394
imp 4395 4
= 55 2080
imp 4397 4
all 4398
imp 4399 4
+ 2085 0
= 1091 4401
imp 4402 4
all 4403
imp 4404 4
imp 4405 4
imp 4400 4406
imp 4407 4
imp 4408 926
imp 4409 4
imp 4410 4
all 4411
imp 4412 4
imp 4413 4
all 4414
imp 4415 4
imp 4416 330
imp 4417 4
imp 4418 4
imp 70 4419
imp 4420 4
imp 4421 4
all 4422
imp 4423 4
imp 4424 4
all 4425
imp 4426 4
imp 840 4427
all 4428
imp 4429 4
imp 836 4430
imp 4431 4
imp 4432 4
imp 26 4433
imp 4434 4
imp 4435 4
all 4436
imp 4437 4
imp 4438 4
all 4439
imp 4440 4
* 71 414
s 4442
= 55 4443
imp 4444 4
all 4445
imp 4446 4
* 1 4443
+ 4448 0
= 2409 4449
imp 4450 4
all 4451
imp 4452 4
imp 4453 4
imp 4447 4454
imp 4455 4
imp 4456 926
imp 4457 4
imp 4458 4
all 4459
imp 4460 4
imp 4461 4
all 4462
imp 4463 4
imp 4464 330
imp 4465 4
imp 4466 4
imp 70 4467
imp 4468 4
imp 4469 4
all 4470
imp 4471 4
imp 4472 4
all 4473
imp 4474 4
imp 840 4475
all 4476
imp 4477 4
imp 971 4478
imp 4479 4
imp 4480 4
imp 26 4481
imp 4482 4
imp 4483 4
all 4484
imp 4485 4
imp 4486 4
all 4487
imp 4488 4
* 0 165
+ 1 4490
= 11 4491
imp 4489 4492
imp 4441 4493
imp 4396 4494
all 4495
all 4496
all 4497
= 817 542
imp 4499 4
all 4500
imp 4501 4
= 55 2623
imp 4503 4
all 4504
imp 4505 4
+ 2629 0
= 2628 4507
imp 4508 4
all 4509
imp 4510 4
imp 4511 4
imp 4506 4512
imp 4513 4
imp 4514 926
imp 4515 4
imp 4516 4
all 4517
imp 4518 4
imp 4519 4
all 4520
imp 4521 4
imp 4522 330
imp 4523 4
imp 4524 4
imp 70 4525
imp 4526 4
imp 4527 4
all 4528
imp 4529 4
imp 4530 4
all 4531
imp 4532 4
imp 840 4533
all 4534
imp 4535 4
imp 836 4536
imp 4537 4
imp 4538 4
imp 26 4539
imp 4540 4
imp 4541 4
all 4542
imp 4543 4
imp 4544 4
all 4545
imp 4546 4
* 71 2409
s 4548
= 55 4549
imp 4550 4
all 4551
imp 4552 4
* 1 4549
+ 4554 0
= 406 4555
imp 4556 4
all 4557
imp 4558 4
imp 4559 4
imp 4553 4560
imp 4561 4
imp 4562 926
imp 4563 4
imp 4564 4
all 4565
imp 4566 4
imp 4567 4
all 4568
imp 4569 4
imp 4570 330
imp 4571 4
imp 4572 4
imp 70 4573
imp 4574 4
imp 4575 4
all 4576
imp 4577 4
imp 4578 4
all 4579
imp 4580 4
imp 840 4581
all 4582
imp 4583 4
imp 971 4584
imp 4585 4
imp 4586 4
imp 26 4587
imp 4588 4
imp 4589 4
all 4590
imp 4591 4
imp 4592 4
all 4593
imp 4594 4
* 0 402
+ 1 4596
= 11 4597
imp 4595 4598
imp 4547 4599
imp 4502 4600
all 4601
all 4602
all 4603
= 1030 3703
imp 4605 4
all 4606
imp 4607 4
+ 3708 368
= 0 4609
imp 4610 4
all 4611
imp 4612 4
imp 4613 4
imp 4608 4614
imp 4615 4
* 71 1083
s 4617
= 48 4618
imp 4619 4
all 4620
imp 4621 4
* 1 4618
+ 4623 11
= 2549 4624
imp 4625 4
all 4626
imp 4627 4
imp 4628 4
imp 4622 4629
imp 4630 4
imp 4631 299
imp 4632 4
imp 4633 4
imp 3821 4634
imp 4635 4
imp 4636 4
all 4637
imp 4638 4
imp 4639 4
all 4640
imp 4641 4
imp 4642 330
imp 4643 4
imp 4644 4
imp 70 4645
imp 4646 4
imp 4647 4
all 4648
imp 4649 4
imp 4650 4
all 4651
imp 4652 4
imp 3739 4653
all 4654
imp 4655 4
imp 3735 4656
imp 4657 4
imp 4658 4
imp 26 4659
imp 4660 4
imp 4661 4
all 4662
imp 4663 4
imp 4664 4
all 4665
imp 4666 4
imp 4667 330
imp 4668 4
imp 4669 4
imp 70 4670
imp 4671 4
imp 4672 4
all 4673
imp 4674 4
imp 4675 4
all 4676
imp 4677 4
imp 3720 4678
all 4679
imp 4680 4
imp 4616 4681
imp 4682 4
imp 4683 4
imp 26 4684
imp 4685 4
imp 4686 4
all 4687
imp 4688 4
imp 4689 4
all 4690
imp 4691 4
= 164 3703
imp 4693 4
all 4694
imp 4695 4
+ 3708 49
= 0 4697
imp 4698 4
all 4699
imp 4700 4
imp 4701 4
imp 4696 4702
imp 4703 4
imp 4704 3868
imp 4705 4
imp 4706 4
imp 26 4707
imp 4708 4
imp 4709 4
all 4710
imp 4711 4
imp 4712 4
all 4713
imp 4714 4
= 1329 3703
imp 4716 4
all 4717
imp 4718 4
+ 3708 165
= 0 4720
imp 4721 4
all 4722
imp 4723 4
imp 4724 4
imp 4719 4725
imp 4726 4
+ 2274 1
= 4728 238
imp 4729 4
all 4730
imp 4731 4
imp 4732 96
= 1335 1160
imp 4734 4
all 4735
imp 4736 4
= 1340 2409
= 55 2549
imp 4739 4
all 4740
imp 4741 4
imp 4742 160
all 4743
all 4744
* 3279 11
s 4746
= 164 4747
imp 4748 4
all 4749
imp 4750 4
* 1 4747
+ 4752 49
= 0 4753
imp 4754 4
all 4755
imp 4756 4
imp 4757 4
imp 4751 4758
imp 4759 4
imp 4760 4
imp 4745 4761
imp 4762 4
imp 4763 4
imp 120 4764
imp 4765 4
imp 4766 4
all 4767
imp 4768 4
imp 4769 4
all 4770
imp 4771 4
imp 4772 1413
imp 4773 4
imp 4774 4
imp 4738 4775
imp 4776 4
imp 4777 4
all 4778
imp 4779 4
imp 4780 4
all 4781
imp 4782 4
imp 4783 4
all 4784
imp 4785 4
imp 4786 4
all 4787
imp 4788 4
imp 4737 4789
imp 4790 4
imp 4733 4791
imp 4792 4
imp 4793 1445
imp 4794 4
imp 4795 4
all 4796
imp 4797 4
= 48 4443
imp 4799 4
all 4800
imp 4801 4
+ 4448 11
= 2409 4803
imp 4804 4
all 4805
imp 4806 4
imp 4807 4
imp 4802 4808
imp 4809 4
imp 4810 299
imp 4811 4
imp 4812 4
imp 4798 4813
imp 4814 4
imp 4815 4
all 4816
imp 4817 4
imp 4818 4
all 4819
imp 4820 4
imp 4821 330
imp 4822 4
imp 4823 4
imp 70 4824
imp 4825 4
imp 4826 4
all 4827
imp 4828 4
imp 4829 4
all 4830
imp 4831 4
imp 3720 4832
all 4833
imp 4834 4
imp 4727 4835
imp 4836 4
imp 4837 4
imp 26 4838
imp 4839 4
imp 4840 4
all 4841
imp 4842 4
imp 4843 4
all 4844
imp 4845 4
+ 578 1
= 4847 3703
imp 4848 4
all 4849
imp 4850 4
+ 3708 194
= 0 4852
imp 4853 4
all 4854
imp 4855 4
imp 4856 4
imp 4851 4857
imp 4858 4
* 71 1160
s 4860
= 48 4861
imp 4862 4
all 4863
imp 4864 4
* 1 4861
+ 4866 11
= 2417 4867
imp 4868 4
all 4869
imp 4870 4
imp 4871 4
imp 4865 4872
imp 4873 4
imp 4874 299
imp 4875 4
imp 4876 4
imp 4798 4877
imp 4878 4
imp 4879 4
all 4880
imp 4881 4
imp 4882 4
all 4883
imp 4884 4
imp 4885 330
imp 4886 4
imp 4887 4
imp 70 4888
imp 4889 4
imp 4890 4
all 4891
imp 4892 4
imp 4893 4
all 4894
imp 4895 4
imp 3720 4896
all 4897
imp 4898 4
imp 4859 4899
imp 4900 4
imp 4901 4
imp 26 4902
imp 4903 4
imp 4904 4
all 4905
imp 4906 4
imp 4907 4
all 4908
imp 4909 4
imp 4798 1654
imp 4911 4
imp 4912 4
all 4913
imp 4914 4
imp 4915 4
all 4916
imp 4917 4
imp 4918 330
imp 4919 4
imp 4920 4
imp 70 4921
imp 4922 4
imp 4923 4
all 4924
imp 4925 4
imp 4926 4
all 4927
imp 4928 4
imp 3720 4929
all 4930
imp 4931 4
imp 3891 4932
imp 4933 4
imp 4934 4
imp 26 4935
imp 4936 4
imp 4937 4
all 4938
imp 4939 4
imp 4940 4
all 4941
imp 4942 4
* 194 1
+ 4019 4944
= 4072 4945
imp 4943 4946
imp 4910 4947
imp 4846 4948
imp 4715 4949
imp 4692 4950
imp 4604 4951
= 817 389
imp 4953 4
all 4954
imp 4955 4
= 55 2841
imp 4957 4
all 4958
imp 4959 4
+ 2846 0
= 1083 4961
imp 4962 4
all 4963
imp 4964 4
imp 4965 4
imp 4960 4966
imp 4967 4
imp 4968 926
imp 4969 4
imp 4970 4
all 4971
imp 4972 4
imp 4973 4
all 4974
imp 4975 4
imp 4976 330
imp 4977 4
imp 4978 4
imp 70 4979
imp 4980 4
imp 4981 4
all 4982
imp 4983 4
imp 4984 4
all 4985
imp 4986 4
imp 840 4987
all 4988
imp 4989 4
imp 836 4990
imp 4991 4
imp 4992 4
imp 26 4993
imp 4994 4
imp 4995 4
all 4996
imp 4997 4
imp 4998 4
all 4999
imp 5000 4
imp 971 4430
imp 5002 4
imp 5003 4
imp 26 5004
imp 5005 4
imp 5006 4
all 5007
imp 5008 4
imp 5009 4
all 5010
imp 5011 4
* 0 121
+ 1 5013
= 11 5014
imp 5012 5015
imp 5001 5016
imp 4956 5017
all 5018
all 5019
all 5020
= 4132 545
imp 5022 4
all 5023
imp 5024 4
+ 550 103
= 0 5026
imp 5027 4
all 5028
imp 5029 4
imp 5030 4
imp 5025 5031
imp 5032 4
= 48 389
imp 5034 4
all 5035
imp 5036 4
= 29 2276
imp 5038 4
all 5039
imp 5040 4
+ 2281 27
= 0 5042
imp 5043 4
all 5044
imp 5045 4
imp 5046 4
imp 5041 5047
imp 5048 4
= 48 2417
imp 5050 4
all 5051
imp 5052 4
s 2549
+ 5054 1
= 5055 194
imp 5056 4
all 5057
imp 5058 4
imp 5059 96
= 397 2549
imp 5061 4
all 5062
imp 5063 4
= 403 2559
v n39
= 55 5066
imp 5067 4
all 5068
imp 5069 4
imp 5070 160
all 5071
all 5072
s 3292
* 5074 11
s 5075
= 164 5076
imp 5077 4
all 5078
imp 5079 4
* 1 5076
+ 5081 49
= 0 5082
imp 5083 4
all 5084
imp 5085 4
imp 5086 4
imp 5080 5087
imp 5088 4
imp 5089 4
imp 5073 5090
imp 5091 4
imp 5092 4
imp 120 5093
imp 5094 4
imp 5095 4
all 5096
imp 5097 4
imp 5098 4
all 5099
imp 5100 4
imp 5101 480
imp 5102 4
imp 5103 4
imp 5065 5104
imp 5105 4
imp 5106 4
all 5107
imp 5108 4
imp 5109 4
all 5110
imp 5111 4
imp 5112 4
all 5113
imp 5114 4
imp 5115 4
all 5116
imp 5117 4
imp 5064 5118
imp 5119 4
imp 5060 5120
imp 5121 4
imp 5122 514
imp 5123 4
imp 5124 4
all 5125
imp 5126 4
imp 5127 634
imp 5128 4
imp 5129 4
all 5130
imp 5131 4
imp 5132 4
all 5133
imp 5134 4
* 71 2549
s 5136
= 48 5137
imp 5138 4
all 5139
imp 5140 4
* 1 5137
+ 5142 11
= 3290 5143
imp 5144 4
all 5145
imp 5146 4
imp 5147 4
imp 5141 5148
imp 5149 4
imp 5150 299
imp 5151 4
imp 5152 4
imp 5135 5153
imp 5154 4
imp 5155 4
all 5156
imp 5157 4
imp 5158 4
all 5159
imp 5160 4
imp 5161 330
imp 5162 4
imp 5163 4
imp 70 5164
imp 5165 4
imp 5166 4
all 5167
imp 5168 4
imp 5169 4
all 5170
imp 5171 4
imp 5053 5172
all 5173
imp 5174 4
imp 5049 5175
imp 5176 4
imp 5177 4
imp 26 5178
imp 5179 4
imp 5180 4
all 5181
imp 5182 4
imp 5183 4
all 5184
imp 5185 4
imp 5186 330
imp 5187 4
imp 5188 4
imp 70 5189
imp 5190 4
imp 5191 4
all 5192
imp 5193 4
imp 5194 4
all 5195
imp 5196 4
imp 5037 5197
all 5198
imp 5199 4
imp 5033 5200
imp 5201 4
imp 5202 4
imp 26 5203
imp 5204 4
imp 5205 4
all 5206
imp 5207 4
imp 5208 4
all 5209
imp 5210 4
= 1231 545
imp 5212 4
all 5213
imp 5214 4
+ 550 238
= 0 5216
imp 5217 4
all 5218
imp 5219 4
imp 5220 4
imp 5215 5221
imp 5222 4
imp 5135 2857
imp 5224 4
imp 5225 4
all 5226
imp 5227 4
imp 5228 4
all 5229
imp 5230 4
imp 5231 330
imp 5232 4
imp 5233 4
imp 70 5234
imp 5235 4
imp 5236 4
all 5237
imp 5238 4
imp 5239 4
all 5240
imp 5241 4
imp 5053 5242
all 5243
imp 5244 4
imp 5049 5245
imp 5246 4
imp 5247 4
imp 26 5248
imp 5249 4
imp 5250 4
all 5251
imp 5252 4
imp 5253 4
all 5254
imp 5255 4
imp 5256 330
imp 5257 4
imp 5258 4
imp 70 5259
imp 5260 4
imp 5261 4
all 5262
imp 5263 4
imp 5264 4
all 5265
imp 5266 4
imp 5037 5267
all 5268
imp 5269 4
imp 5223 5270
imp 5271 4
imp 5272 4
imp 26 5273
imp 5274 4
imp 5275 4
all 5276
imp 5277 4
imp 5278 4
all 5279
imp 5280 4
+ 875 1
= 5282 545
imp 5283 4
all 5284
imp 5285 4
+ 550 402
= 0 5287
imp 5288 4
all 5289
imp 5290 4
imp 5291 4
imp 5286 5292
imp 5293 4
+ 2418 1
= 5295 238
imp 5296 4
all 5297
imp 5298 4
imp 5299 96
= 1335 2417
imp 5301 4
all 5302
imp 5303 4
= 1340 406
= 55 3290
imp 5306 4
all 5307
imp 5308 4
imp 5309 160
all 5310
all 5311
* 3740 11
s 5313
= 164 5314
imp 5315 4
all 5316
imp 5317 4
* 1 5314
+ 5319 49
= 0 5320
imp 5321 4
all 5322
imp 5323 4
imp 5324 4
imp 5318 5325
imp 5326 4
imp 5327 4
imp 5312 5328
imp 5329 4
imp 5330 4
imp 120 5331
imp 5332 4
imp 5333 4
all 5334
imp 5335 4
imp 5336 4
all 5337
imp 5338 4
imp 5339 1413
imp 5340 4
imp 5341 4
imp 5305 5342
imp 5343 4
imp 5344 4
all 5345
imp 5346 4
imp 5347 4
all 5348
imp 5349 4
imp 5350 4
all 5351
imp 5352 4
imp 5353 4
all 5354
imp 5355 4
imp 5304 5356
imp 5357 4
imp 5300 5358
imp 5359 4
imp 5360 1445
imp 5361 4
imp 5362 4
all 5363
imp 5364 4
= 48 4549
imp 5366 4
all 5367
imp 5368 4
+ 4554 11
= 406 5370
imp 5371 4
all 5372
imp 5373 4
imp 5374 4
imp 5369 5375
imp 5376 4
imp 5377 299
imp 5378 4
imp 5379 4
imp 5365 5380
imp 5381 4
imp 5382 4
all 5383
imp 5384 4
imp 5385 4
all 5386
imp 5387 4
imp 5388 330
imp 5389 4
imp 5390 4
imp 70 5391
imp 5392 4
imp 5393 4
all 5394
imp 5395 4
imp 5396 4
all 5397
imp 5398 4
imp 5037 5399
all 5400
imp 5401 4
imp 5294 5402
imp 5403 4
imp 5404 4
imp 26 5405
imp 5406 4
imp 5407 4
all 5408
imp 5409 4
imp 5410 4
all 5411
imp 5412 4
= 202 545
imp 5414 4
all 5415
imp 5416 4
+ 550 30
= 0 5418
imp 5419 4
all 5420
imp 5421 4
imp 5422 4
imp 5417 5423
imp 5424 4
imp 5365 4289
imp 5426 4
imp 5427 4
all 5428
imp 5429 4
imp 5430 4
all 5431
imp 5432 4
imp 5433 330
imp 5434 4
imp 5435 4
imp 70 5436
imp 5437 4
imp 5438 4
all 5439
imp 5440 4
imp 5441 4
all 5442
imp 5443 4
imp 5037 5444
all 5445
imp 5446 4
imp 5425 5447
imp 5448 4
imp 5449 4
imp 26 5450
imp 5451 4
imp 5452 4
all 5453
imp 5454 4
imp 5455 4
all 5456
imp 5457 4
= 29 545
imp 5459 4
all 5460
imp 5461 4
+ 550 27
= 0 5463
imp 5464 4
all 5465
imp 5466 4
imp 5467 4
imp 5462 5468
imp 5469 4
imp 5365 1654
imp 5471 4
imp 5472 4
all 5473
imp 5474 4
imp 5475 4
all 5476
imp 5477 4
imp 5478 330
imp 5479 4
imp 5480 4
imp 70 5481
imp 5482 4
imp 5483 4
all 5484
imp 5485 4
imp 5486 4
all 5487
imp 5488 4
imp 5037 5489
all 5490
imp 5491 4
imp 5470 5492
imp 5493 4
imp 5494 4
imp 26 5495
imp 5496 4
imp 5497 4
all 5498
imp 5499 4
imp 5500 4
all 5501
imp 5502 4
+ 49 11
* 1050 1
+ 4014 5505
= 5504 5506
imp 5503 5507
imp 5458 5508
imp 5413 5509
imp 5281 5510
imp 5211 5511
imp 5021 5512
all 5513
= 817 534
imp 5515 4
all 5516
imp 5517 4
= 55 4618
imp 5519 4
all 5520
imp 5521 4
+ 4623 0
= 2549 5523
imp 5524 4
all 5525
imp 5526 4
imp 5527 4
imp 5522 5528
imp 5529 4
imp 5530 926
imp 5531 4
imp 5532 4
all 5533
imp 5534 4
imp 5535 4
all 5536
imp 5537 4
imp 5538 330
imp 5539 4
imp 5540 4
imp 70 5541
imp 5542 4
imp 5543 4
all 5544
imp 5545 4
imp 5546 4
all 5547
imp 5548 4
imp 840 5549
all 5550
imp 5551 4
imp 836 5552
imp 5553 4
imp 5554 4
imp 26 5555
imp 5556 4
imp 5557 4
all 5558
imp 5559 4
imp 5560 4
all 5561
imp 5562 4
imp 971 4536
imp 5564 4
imp 5565 4
imp 26 5566
imp 5567 4
imp 5568 4
all 5569
imp 5570 4
imp 5571 4
all 5572
imp 5573 4
* 0 542
+ 1 5575
= 11 5576
imp 5574 5577
imp 5563 5578
imp 5518 5579
all 5580
all 5581
all 5582
= 91 452
imp 5584 4
all 5585
imp 5586 4
+ 457 89
= 0 5588
imp 5589 4
all 5590
imp 5591 4
imp 5592 4
imp 5587 5593
imp 5594 4
= 29 2420
imp 5596 4
all 5597
imp 5598 4
+ 2425 27
= 0 5600
imp 5601 4
all 5602
imp 5603 4
imp 5604 4
imp 5599 5605
imp 5606 4
= 48 414
imp 5608 4
all 5609
imp 5610 4
s 3290
+ 5612 1
= 5613 194
imp 5614 4
all 5615
imp 5616 4
imp 5617 96
= 397 3290
imp 5619 4
all 5620
imp 5621 4
= 403 2008
v n40
= 55 5624
imp 5625 4
all 5626
imp 5627 4
imp 5628 160
all 5629
all 5630
s 3752
* 5632 11
s 5633
= 164 5634
imp 5635 4
all 5636
imp 5637 4
* 1 5634
+ 5639 49
= 0 5640
imp 5641 4
all 5642
imp 5643 4
imp 5644 4
imp 5638 5645
imp 5646 4
imp 5647 4
imp 5631 5648
imp 5649 4
imp 5650 4
imp 120 5651
imp 5652 4
imp 5653 4
all 5654
imp 5655 4
imp 5656 4
all 5657
imp 5658 4
imp 5659 480
imp 5660 4
imp 5661 4
imp 5623 5662
imp 5663 4
imp 5664 4
all 5665
imp 5666 4
imp 5667 4
all 5668
imp 5669 4
imp 5670 4
all 5671
imp 5672 4
imp 5673 4
all 5674
imp 5675 4
imp 5622 5676
imp 5677 4
imp 5618 5678
imp 5679 4
imp 5680 514
imp 5681 4
imp 5682 4
all 5683
imp 5684 4
imp 5685 634
imp 5686 4
imp 5687 4
all 5688
imp 5689 4
imp 5690 4
all 5691
imp 5692 4
* 71 3290
s 5694
= 48 5695
imp 5696 4
all 5697
imp 5698 4
* 1 5695
+ 5700 11
= 2016 5701
imp 5702 4
all 5703
imp 5704 4
imp 5705 4
imp 5699 5706
imp 5707 4
imp 5708 299
imp 5709 4
imp 5710 4
imp 5693 5711
imp 5712 4
imp 5713 4
all 5714
imp 5715 4
imp 5716 4
all 5717
imp 5718 4
imp 5719 330
imp 5720 4
imp 5721 4
imp 70 5722
imp 5723 4
imp 5724 4
all 5725
imp 5726 4
imp 5727 4
all 5728
imp 5729 4
imp 5611 5730
all 5731
imp 5732 4
imp 5607 5733
imp 5734 4
imp 5735 4
imp 26 5736
imp 5737 4
imp 5738 4
all 5739
imp 5740 4
imp 5741 4
all 5742
imp 5743 4
imp 5744 330
imp 5745 4
imp 5746 4
imp 70 5747
imp 5748 4
imp 5749 4
all 5750
imp 5751 4
imp 5752 4
all 5753
imp 5754 4
imp 1995 5755
all 5756
imp 5757 4
imp 5595 5758
imp 5759 4
imp 5760 4
imp 26 5761
imp 5762 4
imp 5763 4
all 5764
imp 5765 4
imp 5766 4
all 5767
imp 5768 4
= 1030 452
imp 5770 4
all 5771
imp 5772 4
+ 457 368
= 0 5774
imp 5775 4
all 5776
imp 5777 4
imp 5778 4
imp 5773 5779
imp 5780 4
imp 5693 4634
imp 5782 4
imp 5783 4
all 5784
imp 5785 4
imp 5786 4
all 5787
imp 5788 4
imp 5789 330
imp 5790 4
imp 5791 4
imp 70 5792
imp 5793 4
imp 5794 4
all 5795
imp 5796 4
imp 5797 4
all 5798
imp 5799 4
imp 5611 5800
all 5801
imp 5802 4
imp 5607 5803
imp 5804 4
imp 5805 4
imp 26 5806
imp 5807 4
imp 5808 4
all 5809
imp 5810 4
imp 5811 4
all 5812
imp 5813 4
imp 5814 330
imp 5815 4
imp 5816 4
imp 70 5817
imp 5818 4
imp 5819 4
all 5820
imp 5821 4
imp 5822 4
all 5823
imp 5824 4
imp 1995 5825
all 5826
imp 5827 4
imp 5781 5828
imp 5829 4
imp 5830 4
imp 26 5831
imp 5832 4
imp 5833 4
all 5834
imp 5835 4
imp 5836 4
all 5837
imp 5838 4
= 164 452
imp 5840 4
all 5841
imp 5842 4
+ 457 49
= 0 5844
imp 5845 4
all 5846
imp 5847 4
imp 5848 4
imp 5843 5849
imp 5850 4
+ 415 1
= 5852 238
imp 5853 4
all 5854
imp 5855 4
imp 5856 96
= 1335 414
imp 5858 4
all 5859
imp 5860 4
= 1340 1091
= 55 2016
imp 5863 4
all 5864
imp 5865 4
imp 5866 160
all 5867
all 5868
* 5054 11
s 5870
= 164 5871
imp 5872 4
all 5873
imp 5874 4
* 1 5871
+ 5876 49
= 0 5877
imp 5878 4
all 5879
imp 5880 4
imp 5881 4
imp 5875 5882
imp 5883 4
imp 5884 4
imp 5869 5885
imp 5886 4
imp 5887 4
imp 120 5888
imp 5889 4
imp 5890 4
all 5891
imp 5892 4
imp 5893 4
all 5894
imp 5895 4
imp 5896 1413
imp 5897 4
imp 5898 4
imp 5862 5899
imp 5900 4
imp 5901 4
all 5902
imp 5903 4
imp 5904 4
all 5905
imp 5906 4
imp 5907 4
all 5908
imp 5909 4
imp 5910 4
all 5911
imp 5912 4
imp 5861 5913
imp 5914 4
imp 5857 5915
imp 5916 4
imp 5917 1445
imp 5918 4
imp 5919 4
all 5920
imp 5921 4
imp 5922 2096
imp 5923 4
imp 5924 4
all 5925
imp 5926 4
imp 5927 4
all 5928
imp 5929 4
imp 5930 330
imp 5931 4
imp 5932 4
imp 70 5933
imp 5934 4
imp 5935 4
all 5936
imp 5937 4
imp 5938 4
all 5939
imp 5940 4
imp 1995 5941
all 5942
imp 5943 4
imp 5851 5944
imp 5945 4
imp 5946 4
imp 26 5947
imp 5948 4
imp 5949 4
all 5950
imp 5951 4
imp 5952 4
all 5953
imp 5954 4
imp 5922 4813
imp 5956 4
imp 5957 4
all 5958
imp 5959 4
imp 5960 4
all 5961
imp 5962 4
imp 5963 330
imp 5964 4
imp 5965 4
imp 70 5966
imp 5967 4
imp 5968 4
all 5969
imp 5970 4
imp 5971 4
all 5972
imp 5973 4
imp 1995 5974
all 5975
imp 5976 4
imp 465 5977
imp 5978 4
imp 5979 4
imp 26 5980
imp 5981 4
imp 5982 4
all 5983
imp 5984 4
imp 5985 4
all 5986
imp 5987 4
imp 5922 1654
imp 5989 4
imp 5990 4
all 5991
imp 5992 4
imp 5993 4
all 5994
imp 5995 4
imp 5996 330
imp 5997 4
imp 5998 4
imp 70 5999
imp 6000 4
imp 6001 4
all 6002
imp 6003 4
imp 6004 4
all 6005
imp 6006 4
imp 1995 6007
all 6008
imp 6009 4
imp 1991 6010
imp 6011 4
imp 6012 4
imp 26 6013
imp 6014 4
imp 6015 4
all 6016
imp 6017 4
imp 6018 4
all 6019
imp 6020 4
+ 238 11
+ 30 0
* 165 1
+ 6023 6024
= 6022 6025
imp 6021 6026
imp 5988 6027
imp 5955 6028
imp 5839 6029
imp 5769 6030
imp 5583 6031
all 6032
all 6033
= 817 443
imp 6035 4
all 6036
imp 6037 4
= 55 5137
imp 6039 4
all 6040
imp 6041 4
+ 5142 0
= 3290 6043
imp 6044 4
all 6045
imp 6046 4
imp 6047 4
imp 6042 6048
imp 6049 4
imp 6050 926
imp 6051 4
imp 6052 4
all 6053
imp 6054 4
imp 6055 4
all 6056
imp 6057 4
imp 6058 330
imp 6059 4
imp 6060 4
imp 70 6061
imp 6062 4
imp 6063 4
all 6064
imp 6065 4
imp 6066 4
all 6067
imp 6068 4
imp 840 6069
all 6070
imp 6071 4
imp 836 6072
imp 6073 4
imp 6074 4
imp 26 6075
imp 6076 4
imp 6077 4
all 6078
imp 6079 4
imp 6080 4
all 6081
imp 6082 4
imp 971 4990
imp 6084 4
imp 6085 4
imp 26 6086
imp 6087 4
imp 6088 4
all 6089
imp 6090 4
imp 6091 4
all 6092
imp 6093 4
* 0 389
+ 1 6095
= 11 6096
imp 6094 6097
imp 6083 6098
imp 6038 6099
all 6100
all 6101
all 6102
= 857 2521
imp 6104 4
all 6105
imp 6106 4
+ 2526 72
= 0 6108
imp 6109 4
all 6110
imp 6111 4
imp 6112 4
imp 6107 6113
imp 6114 4
= 29 417
imp 6116 4
all 6117
imp 6118 4
+ 422 27
= 0 6120
imp 6121 4
all 6122
imp 6123 4
imp 6124 4
imp 6119 6125
imp 6126 4
= 48 2409
imp 6128 4
all 6129
imp 6130 4
+ 2017 1
= 6132 194
imp 6133 4
all 6134
imp 6135 4
imp 6136 96
= 397 2016
imp 6138 4
all 6139
imp 6140 4
= 403 2551
v n41
= 55 6143
imp 6144 4
all 6145
imp 6146 4
imp 6147 160
all 6148
all 6149
s 5066
* 6151 11
s 6152
= 164 6153
imp 6154 4
all 6155
imp 6156 4
* 1 6153
+ 6158 49
= 0 6159
imp 6160 4
all 6161
imp 6162 4
imp 6163 4
imp 6157 6164
imp 6165 4
imp 6166 4
imp 6150 6167
imp 6168 4
imp 6169 4
imp 120 6170
imp 6171 4
imp 6172 4
all 6173
imp 6174 4
imp 6175 4
all 6176
imp 6177 4
imp 6178 480
imp 6179 4
imp 6180 4
imp 6142 6181
imp 6182 4
imp 6183 4
all 6184
imp 6185 4
imp 6186 4
all 6187
imp 6188 4
imp 6189 4
all 6190
imp 6191 4
imp 6192 4
all 6193
imp 6194 4
imp 6141 6195
imp 6196 4
imp 6137 6197
imp 6198 4
imp 6199 514
imp 6200 4
imp 6201 4
all 6202
imp 6203 4
imp 6204 634
imp 6205 4
imp 6206 4
all 6207
imp 6208 4
imp 6209 4
all 6210
imp 6211 4
* 71 2016
s 6213
= 48 6214
imp 6215 4
all 6216
imp 6217 4
* 1 6214
+ 6219 11
= 2559 6220
imp 6221 4
all 6222
imp 6223 4
imp 6224 4
imp 6218 6225
imp 6226 4
imp 6227 299
imp 6228 4
imp 6229 4
imp 6212 6230
imp 6231 4
imp 6232 4
all 6233
imp 6234 4
imp 6235 4
all 6236
imp 6237 4
imp 6238 330
imp 6239 4
imp 6240 4
imp 70 6241
imp 6242 4
imp 6243 4
all 6244
imp 6245 4
imp 6246 4
all 6247
imp 6248 4
imp 6131 6249
all 6250
imp 6251 4
imp 6127 6252
imp 6253 4
imp 6254 4
imp 26 6255
imp 6256 4
imp 6257 4
all 6258
imp 6259 4
imp 6260 4
all 6261
imp 6262 4
imp 6263 330
imp 6264 4
imp 6265 4
imp 70 6266
imp 6267 4
imp 6268 4
all 6269
imp 6270 4
imp 6271 4
all 6272
imp 6273 4
imp 2538 6274
all 6275
imp 6276 4
imp 6115 6277
imp 6278 4
imp 6279 4
imp 26 6280
imp 6281 4
imp 6282 4
all 6283
imp 6284 4
imp 6285 4
all 6286
imp 6287 4
= 1231 2521
imp 6289 4
all 6290
imp 6291 4
+ 2526 238
= 0 6293
imp 6294 4
all 6295
imp 6296 4
imp 6297 4
imp 6292 6298
imp 6299 4
imp 6212 5153
imp 6301 4
imp 6302 4
all 6303
imp 6304 4
imp 6305 4
all 6306
imp 6307 4
imp 6308 330
imp 6309 4
imp 6310 4
imp 70 6311
imp 6312 4
imp 6313 4
all 6314
imp 6315 4
imp 6316 4
all 6317
imp 6318 4
imp 6131 6319
all 6320
imp 6321 4
imp 6127 6322
imp 6323 4
imp 6324 4
imp 26 6325
imp 6326 4
imp 6327 4
all 6328
imp 6329 4
imp 6330 4
all 6331
imp 6332 4
imp 6333 330
imp 6334 4
imp 6335 4
imp 70 6336
imp 6337 4
imp 6338 4
all 6339
imp 6340 4
imp 6341 4
all 6342
imp 6343 4
imp 2538 6344
all 6345
imp 6346 4
imp 6300 6347
imp 6348 4
imp 6349 4
imp 26 6350
imp 6351 4
imp 6352 4
all 6353
imp 6354 4
imp 6355 4
all 6356
imp 6357 4
= 164 2521
imp 6359 4
all 6360
imp 6361 4
+ 2526 49
= 0 6363
imp 6364 4
all 6365
imp 6366 4
imp 6367 4
imp 6362 6368
imp 6369 4
+ 3617 1
= 6371 238
imp 6372 4
all 6373
imp 6374 4
imp 6375 96
= 1335 2409
imp 6377 4
all 6378
imp 6379 4
= 1340 2628
= 55 2559
imp 6382 4
all 6383
imp 6384 4
imp 6385 160
all 6386
all 6387
* 5612 11
s 6389
= 164 6390
imp 6391 4
all 6392
imp 6393 4
* 1 6390
+ 6395 49
= 0 6396
imp 6397 4
all 6398
imp 6399 4
imp 6400 4
imp 6394 6401
imp 6402 4
imp 6403 4
imp 6388 6404
imp 6405 4
imp 6406 4
imp 120 6407
imp 6408 4
imp 6409 4
all 6410
imp 6411 4
imp 6412 4
all 6413
imp 6414 4
imp 6415 1413
imp 6416 4
imp 6417 4
imp 6381 6418
imp 6419 4
imp 6420 4
all 6421
imp 6422 4
imp 6423 4
all 6424
imp 6425 4
imp 6426 4
all 6427
imp 6428 4
imp 6429 4
all 6430
imp 6431 4
imp 6380 6432
imp 6433 4
imp 6376 6434
imp 6435 4
imp 6436 1445
imp 6437 4
imp 6438 4
all 6439
imp 6440 4
imp 6441 2640
imp 6442 4
imp 6443 4
all 6444
imp 6445 4
imp 6446 4
all 6447
imp 6448 4
imp 6449 330
imp 6450 4
imp 6451 4
imp 70 6452
imp 6453 4
imp 6454 4
all 6455
imp 6456 4
imp 6457 4
all 6458
imp 6459 4
imp 2538 6460
all 6461
imp 6462 4
imp 6370 6463
imp 6464 4
imp 6465 4
imp 26 6466
imp 6467 4
imp 6468 4
all 6469
imp 6470 4
imp 6471 4
all 6472
imp 6473 4
= 202 2521
imp 6475 4
all 6476
imp 6477 4
+ 2526 30
= 0 6479
imp 6480 4
all 6481
imp 6482 4
imp 6483 4
imp 6478 6484
imp 6485 4
imp 6441 5380
imp 6487 4
imp 6488 4
all 6489
imp 6490 4
imp 6491 4
all 6492
imp 6493 4
imp 6494 330
imp 6495 4
imp 6496 4
imp 70 6497
imp 6498 4
imp 6499 4
all 6500
imp 6501 4
imp 6502 4
all 6503
imp 6504 4
imp 2538 6505
all 6506
imp 6507 4
imp 6486 6508
imp 6509 4
imp 6510 4
imp 26 6511
imp 6512 4
imp 6513 4
all 6514
imp 6515 4
imp 6516 4
all 6517
imp 6518 4
imp 6441 1654
imp 6520 4
imp 6521 4
all 6522
imp 6523 4
imp 6524 4
all 6525
imp 6526 4
imp 6527 330
imp 6528 4
imp 6529 4
imp 70 6530
imp 6531 4
imp 6532 4
all 6533
imp 6534 4
imp 6535 4
all 6536
imp 6537 4
imp 2538 6538
all 6539
imp 6540 4
imp 2534 6541
imp 6542 4
imp 6543 4
imp 26 6544
imp 6545 4
imp 6546 4
all 6547
imp 6548 4
imp 6549 4
all 6550
imp 6551 4
+ 368 11
* 402 1
+ 1689 6554
= 6553 6555
imp 6552 6556
imp 6519 6557
imp 6474 6558
imp 6358 6559
imp 6288 6560
imp 6103 6561
all 6562
all 6563
all 6564
= 817 404
imp 6566 4
all 6567
imp 6568 4
= 55 5695
imp 6570 4
all 6571
imp 6572 4
+ 5700 0
= 2016 6574
imp 6575 4
all 6576
imp 6577 4
imp 6578 4
imp 6573 6579
imp 6580 4
imp 6581 926
imp 6582 4
imp 6583 4
all 6584
imp 6585 4
imp 6586 4
all 6587
imp 6588 4
imp 6589 330
imp 6590 4
imp 6591 4
imp 70 6592
imp 6593 4
imp 6594 4
all 6595
imp 6596 4
imp 6597 4
all 6598
imp 6599 4
imp 840 6600
all 6601
imp 6602 4
imp 836 6603
imp 6604 4
imp 6605 4
imp 26 6606
imp 6607 4
imp 6608 4
all 6609
imp 6610 4
imp 6611 4
all 6612
imp 6613 4
imp 971 5552
imp 6615 4
imp 6616 4
imp 26 6617
imp 6618 4
imp 6619 4
all 6620
imp 6621 4
imp 6622 4
all 6623
imp 6624 4
* 0 534
+ 1 6626
= 11 6627
imp 6625 6628
imp 6614 6629
imp 6569 6630
all 6631
all 6632
all 6633
= 1030 1351
imp 6635 4
all 6636
imp 6637 4
+ 1356 368
= 0 6639
imp 6640 4
all 6641
imp 6642 4
imp 6643 4
imp 6638 6644
imp 6645 4
= 29 3619
imp 6647 4
all 6648
imp 6649 4
+ 3624 27
= 0 6651
imp 6652 4
all 6653
imp 6654 4
imp 6655 4
imp 6650 6656
imp 6657 4
= 48 406
imp 6659 4
all 6660
imp 6661 4
+ 2560 1
= 6663 194
imp 6664 4
all 6665
imp 6666 4
imp 6667 96
= 397 2559
imp 6669 4
all 6670
imp 6671 4
= 403 3292
v n42
= 55 6674
imp 6675 4
all 6676
imp 6677 4
imp 6678 160
all 6679
all 6680
s 5624
* 6682 11
s 6683
= 164 6684
imp 6685 4
all 6686
imp 6687 4
* 1 6684
+ 6689 49
= 0 6690
imp 6691 4
all 6692
imp 6693 4
imp 6694 4
imp 6688 6695
imp 6696 4
imp 6697 4
imp 6681 6698
imp 6699 4
imp 6700 4
imp 120 6701
imp 6702 4
imp 6703 4
all 6704
imp 6705 4
imp 6706 4
all 6707
imp 6708 4
imp 6709 480
imp 6710 4
imp 6711 4
imp 6673 6712
imp 6713 4
imp 6714 4
all 6715
imp 6716 4
imp 6717 4
all 6718
imp 6719 4
imp 6720 4
all 6721
imp 6722 4
imp 6723 4
all 6724
imp 6725 4
imp 6672 6726
imp 6727 4
imp 6668 6728
imp 6729 4
imp 6730 514
imp 6731 4
imp 6732 4
all 6733
imp 6734 4
imp 6735 634
imp 6736 4
imp 6737 4
all 6738
imp 6739 4
imp 6740 4
all 6741
imp 6742 4
* 71 2559
s 6744
= 48 6745
imp 6746 4
all 6747
imp 6748 4
* 1 6745
+ 6750 11
= 2008 6751
imp 6752 4
all 6753
imp 6754 4
imp 6755 4
imp 6749 6756
imp 6757 4
imp 6758 299
imp 6759 4
imp 6760 4
imp 6743 6761
imp 6762 4
imp 6763 4
all 6764
imp 6765 4
imp 6766 4
all 6767
imp 6768 4
imp 6769 330
imp 6770 4
imp 6771 4
imp 70 6772
imp 6773 4
imp 6774 4
all 6775
imp 6776 4
imp 6777 4
all 6778
imp 6779 4
imp 6662 6780
all 6781
imp 6782 4
imp 6658 6783
imp 6784 4
imp 6785 4
imp 26 6786
imp 6787 4
imp 6788 4
all 6789
imp 6790 4
imp 6791 4
all 6792
imp 6793 4
imp 6794 330
imp 6795 4
imp 6796 4
imp 70 6797
imp 6798 4
imp 6799 4
all 6800
imp 6801 4
imp 6802 4
all 6803
imp 6804 4
imp 3278 6805
all 6806
imp 6807 4
imp 6646 6808
imp 6809 4
imp 6810 4
imp 26 6811
imp 6812 4
imp 6813 4
all 6814
imp 6815 4
imp 6816 4
all 6817
imp 6818 4
= 1231 1351
imp 6820 4
all 6821
imp 6822 4
+ 1356 238
= 0 6824
imp 6825 4
all 6826
imp 6827 4
imp 6828 4
imp 6823 6829
imp 6830 4
imp 6743 5711
imp 6832 4
imp 6833 4
all 6834
imp 6835 4
imp 6836 4
all 6837
imp 6838 4
imp 6839 330
imp 6840 4
imp 6841 4
imp 70 6842
imp 6843 4
imp 6844 4
all 6845
imp 6846 4
imp 6847 4
all 6848
imp 6849 4
imp 6662 6850
all 6851
imp 6852 4
imp 6658 6853
imp 6854 4
imp 6855 4
imp 26 6856
imp 6857 4
imp 6858 4
all 6859
imp 6860 4
imp 6861 4
all 6862
imp 6863 4
imp 6864 330
imp 6865 4
imp 6866 4
imp 70 6867
imp 6868 4
imp 6869 4
all 6870
imp 6871 4
imp 6872 4
all 6873
imp 6874 4
imp 3278 6875
all 6876
imp 6877 4
imp 6831 6878
imp 6879 4
imp 6880 4
imp 26 6881
imp 6882 4
imp 6883 4
all 6884
imp 6885 4
imp 6886 4
all 6887
imp 6888 4
= 1997 238
imp 6890 4
all 6891
imp 6892 4
imp 6893 96
= 1335 406
imp 6895 4
all 6896
imp 6897 4
= 1340 1083
imp 2044 1413
imp 6900 4
imp 6901 4
imp 6899 6902
imp 6903 4
imp 6904 4
all 6905
imp 6906 4
imp 6907 4
all 6908
imp 6909 4
imp 6910 4
all 6911
imp 6912 4
imp 6913 4
all 6914
imp 6915 4
imp 6898 6916
imp 6917 4
imp 6894 6918
imp 6919 4
imp 6920 1445
imp 6921 4
imp 6922 4
all 6923
imp 6924 4
imp 6925 2857
imp 6926 4
imp 6927 4
all 6928
imp 6929 4
imp 6930 4
all 6931
imp 6932 4
imp 6933 330
imp 6934 4
imp 6935 4
imp 70 6936
imp 6937 4
imp 6938 4
all 6939
imp 6940 4
imp 6941 4
all 6942
imp 6943 4
imp 3278 6944
all 6945
imp 6946 4
imp 1364 6947
imp 6948 4
imp 6949 4
imp 26 6950
imp 6951 4
imp 6952 4
all 6953
imp 6954 4
imp 6955 4
all 6956
imp 6957 4
= 202 1351
imp 6959 4
all 6960
imp 6961 4
+ 1356 30
= 0 6963
imp 6964 4
all 6965
imp 6966 4
imp 6967 4
imp 6962 6968
imp 6969 4
imp 6925 2096
imp 6971 4
imp 6972 4
all 6973
imp 6974 4
imp 6975 4
all 6976
imp 6977 4
imp 6978 330
imp 6979 4
imp 6980 4
imp 70 6981
imp 6982 4
imp 6983 4
all 6984
imp 6985 4
imp 6986 4
all 6987
imp 6988 4
imp 3278 6989
all 6990
imp 6991 4
imp 6970 6992
imp 6993 4
imp 6994 4
imp 26 6995
imp 6996 4
imp 6997 4
all 6998
imp 6999 4
imp 7000 4
all 7001
imp 7002 4
imp 6925 1654
imp 7004 4
imp 7005 4
all 7006
imp 7007 4
imp 7008 4
all 7009
imp 7010 4
imp 7011 330
imp 7012 4
imp 7013 4
imp 70 7014
imp 7015 4
imp 7016 4
all 7017
imp 7018 4
imp 7019 4
all 7020
imp 7021 4
imp 3278 7022
all 7023
imp 7024 4
imp 3274 7025
imp 7026 4
imp 7027 4
imp 26 7028
imp 7029 4
imp 7030 4
all 7031
imp 7032 4
imp 7033 4
all 7034
imp 7035 4
* 121 1
+ 1689 7037
= 1688 7038
imp 7036 7039
imp 7003 7040
imp 6958 7041
imp 6889 7042
imp 6819 7043
imp 6634 7044
all 7045
all 7046
all 7047
all 7048
= 817 1160
imp 7050 4
all 7051
imp 7052 4
= 55 6214
imp 7054 4
all 7055
imp 7056 4
+ 6219 0
= 2559 7058
imp 7059 4
all 7060
imp 7061 4
imp 7062 4
imp 7057 7063
imp 7064 4
imp 7065 926
imp 7066 4
imp 7067 4
all 7068
imp 7069 4
imp 7070 4
all 7071
imp 7072 4
imp 7073 330
imp 7074 4
imp 7075 4
imp 70 7076
imp 7077 4
imp 7078 4
all 7079
imp 7080 4
imp 7081 4
all 7082
imp 7083 4
imp 840 7084
all 7085
imp 7086 4
imp 836 7087
imp 7088 4
imp 7089 4
imp 26 7090
imp 7091 4
imp 7092 4
all 7093
imp 7094 4
imp 7095 4
all 7096
imp 7097 4
imp 971 6072
imp 7099 4
imp 7100 4
imp 26 7101
imp 7102 4
imp 7103 4
all 7104
imp 7105 4
imp 7106 4
all 7107
imp 7108 4
imp 7109 1022
imp 7098 7110
imp 7053 7111
all 7112
all 7113
all 7114
= 1030 3722
imp 7116 4
all 7117
imp 7118 4
+ 3727 368
= 0 7120
imp 7121 4
all 7122
imp 7123 4
imp 7124 4
imp 7119 7125
imp 7126 4
* 1996 11
s 7128
= 29 7129
imp 7130 4
all 7131
imp 7132 4
* 1 7129
+ 7134 27
= 0 7135
imp 7136 4
all 7137
imp 7138 4
imp 7139 4
imp 7133 7140
imp 7141 4
= 48 1091
imp 7143 4
all 7144
imp 7145 4
+ 3300 1
= 7147 194
imp 7148 4
all 7149
imp 7150 4
imp 7151 96
= 397 2008
imp 7153 4
all 7154
imp 7155 4
= 403 3752
v n43
= 55 7158
imp 7159 4
all 7160
imp 7161 4
imp 7162 160
all 7163
all 7164
s 6143
* 7166 11
s 7167
= 164 7168
imp 7169 4
all 7170
imp 7171 4
* 1 7168
+ 7173 49
= 0 7174
imp 7175 4
all 7176
imp 7177 4
imp 7178 4
imp 7172 7179
imp 7180 4
imp 7181 4
imp 7165 7182
imp 7183 4
imp 7184 4
imp 120 7185
imp 7186 4
imp 7187 4
all 7188
imp 7189 4
imp 7190 4
all 7191
imp 7192 4
imp 7193 480
imp 7194 4
imp 7195 4
imp 7157 7196
imp 7197 4
imp 7198 4
all 7199
imp 7200 4
imp 7201 4
all 7202
imp 7203 4
imp 7204 4
all 7205
imp 7206 4
imp 7207 4
all 7208
imp 7209 4
imp 7156 7210
imp 7211 4
imp 7152 7212
imp 7213 4
imp 7214 514
imp 7215 4
imp 7216 4
all 7217
imp 7218 4
imp 7219 634
imp 7220 4
imp 7221 4
all 7222
imp 7223 4
imp 7224 4
all 7225
imp 7226 4
* 71 2008
s 7228
= 48 7229
imp 7230 4
all 7231
imp 7232 4
* 1 7229
+ 7234 11
= 2551 7235
imp 7236 4
all 7237
imp 7238 4
imp 7239 4
imp 7233 7240
imp 7241 4
imp 7242 299
imp 7243 4
imp 7244 4
imp 7227 7245
imp 7246 4
imp 7247 4
all 7248
imp 7249 4
imp 7250 4
all 7251
imp 7252 4
imp 7253 330
imp 7254 4
imp 7255 4
imp 70 7256
imp 7257 4
imp 7258 4
all 7259
imp 7260 4
imp 7261 4
all 7262
imp 7263 4
imp 7146 7264
all 7265
imp 7266 4
imp 7142 7267
imp 7268 4
imp 7269 4
imp 26 7270
imp 7271 4
imp 7272 4
all 7273
imp 7274 4
imp 7275 4
all 7276
imp 7277 4
imp 7278 330
imp 7279 4
imp 7280 4
imp 70 7281
imp 7282 4
imp 7283 4
all 7284
imp 7285 4
imp 7286 4
all 7287
imp 7288 4
imp 3739 7289
all 7290
imp 7291 4
imp 7127 7292
imp 7293 4
imp 7294 4
imp 26 7295
imp 7296 4
imp 7297 4
all 7298
imp 7299 4
imp 7300 4
all 7301
imp 7302 4
= 1231 3722
imp 7304 4
all 7305
imp 7306 4
+ 3727 238
= 0 7308
imp 7309 4
all 7310
imp 7311 4
imp 7312 4
imp 7307 7313
imp 7314 4
imp 7227 6230
imp 7316 4
imp 7317 4
all 7318
imp 7319 4
imp 7320 4
all 7321
imp 7322 4
imp 7323 330
imp 7324 4
imp 7325 4
imp 70 7326
imp 7327 4
imp 7328 4
all 7329
imp 7330 4
imp 7331 4
all 7332
imp 7333 4
imp 7146 7334
all 7335
imp 7336 4
imp 7142 7337
imp 7338 4
imp 7339 4
imp 26 7340
imp 7341 4
imp 7342 4
all 7343
imp 7344 4
imp 7345 4
all 7346
imp 7347 4
imp 7348 330
imp 7349 4
imp 7350 4
imp 70 7351
imp 7352 4
imp 7353 4
all 7354
imp 7355 4
imp 7356 4
all 7357
imp 7358 4
imp 3739 7359
all 7360
imp 7361 4
imp 7315 7362
imp 7363 4
imp 7364 4
imp 26 7365
imp 7366 4
imp 7367 4
all 7368
imp 7369 4
imp 7370 4
all 7371
imp 7372 4
= 164 3722
imp 7374 4
all 7375
imp 7376 4
+ 3727 49
= 0 7378
imp 7379 4
all 7380
imp 7381 4
imp 7382 4
imp 7377 7383
imp 7384 4
= 2539 238
imp 7386 4
all 7387
imp 7388 4
imp 7389 96
= 1335 1091
imp 7391 4
all 7392
imp 7393 4
= 1340 2549
imp 2587 1413
imp 7396 4
imp 7397 4
imp 7395 7398
imp 7399 4
imp 7400 4
all 7401
imp 7402 4
imp 7403 4
all 7404
imp 7405 4
imp 7406 4
all 7407
imp 7408 4
imp 7409 4
all 7410
imp 7411 4
imp 7394 7412
imp 7413 4
imp 7390 7414
imp 7415 4
imp 7416 1445
imp 7417 4
imp 7418 4
all 7419
imp 7420 4
imp 7421 4634
imp 7422 4
imp 7423 4
all 7424
imp 7425 4
imp 7426 4
all 7427
imp 7428 4
imp 7429 330
imp 7430 4
imp 7431 4
imp 70 7432
imp 7433 4
imp 7434 4
all 7435
imp 7436 4
imp 7437 4
all 7438
imp 7439 4
imp 3739 7440
all 7441
imp 7442 4
imp 7385 7443
imp 7444 4
imp 7445 4
imp 26 7446
imp 7447 4
imp 7448 4
all 7449
imp 7450 4
imp 7451 4
all 7452
imp 7453 4
= 202 3722
imp 7455 4
all 7456
imp 7457 4
+ 3727 30
= 0 7459
imp 7460 4
all 7461
imp 7462 4
imp 7463 4
imp 7458 7464
imp 7465 4
imp 7421 2640
imp 7467 4
imp 7468 4
all 7469
imp 7470 4
imp 7471 4
all 7472
imp 7473 4
imp 7474 330
imp 7475 4
imp 7476 4
imp 70 7477
imp 7478 4
imp 7479 4
all 7480
imp 7481 4
imp 7482 4
all 7483
imp 7484 4
imp 3739 7485
all 7486
imp 7487 4
imp 7466 7488
imp 7489 4
imp 7490 4
imp 26 7491
imp 7492 4
imp 7493 4
all 7494
imp 7495 4
imp 7496 4
all 7497
imp 7498 4
imp 7421 1654
imp 7500 4
imp 7501 4
all 7502
imp 7503 4
imp 7504 4
all 7505
imp 7506 4
imp 7507 330
imp 7508 4
imp 7509 4
imp 70 7510
imp 7511 4
imp 7512 4
all 7513
imp 7514 4
imp 7515 4
all 7516
imp 7517 4
imp 3739 7518
all 7519
imp 7520 4
imp 3735 7521
imp 7522 4
imp 7523 4
imp 26 7524
imp 7525 4
imp 7526 4
all 7527
imp 7528 4
imp 7529 4
all 7530
imp 7531 4
imp 7532 1692
imp 7499 7533
imp 7454 7534
imp 7373 7535
imp 7303 7536
imp 7115 7537
all 7538
all 7539
all 7540
all 7541
all 7542
= 55 6745
imp 7544 4
all 7545
imp 7546 4
+ 6750 0
= 2008 7548
imp 7549 4
all 7550
imp 7551 4
imp 7552 4
imp 7547 7553
imp 7554 4
imp 7555 926
imp 7556 4
imp 7557 4
all 7558
imp 7559 4
imp 7560 4
all 7561
imp 7562 4
imp 7563 330
imp 7564 4
imp 7565 4
imp 70 7566
imp 7567 4
imp 7568 4
all 7569
imp 7570 4
imp 7571 4
all 7572
imp 7573 4
imp 840 7574
all 7575
imp 7576 4
imp 836 7577
imp 7578 4
imp 7579 4
imp 26 7580
imp 7581 4
imp 7582 4
all 7583
imp 7584 4
imp 7585 4
all 7586
imp 7587 4
imp 971 6603
imp 7589 4
imp 7590 4
imp 26 7591
imp 7592 4
imp 7593 4
all 7594
imp 7595 4
imp 7596 4
all 7597
imp 7598 4
imp 7599 1022
imp 7588 7600
imp 821 7601
all 7602
all 7603
all 7604
* 71 2551
s 7606
= 48 7607
imp 7608 4
all 7609
imp 7610 4
* 1 7607
+ 7612 11
= 3292 7613
imp 7614 4
all 7615
imp 7616 4
imp 7617 4
imp 7611 7618
imp 7619 4
imp 7620 299
imp 7621 4
imp 7622 4
imp 1153 7623
imp 7624 4
imp 7625 4
all 7626
imp 7627 4
imp 7628 4
all 7629
imp 7630 4
imp 7631 330
imp 7632 4
imp 7633 4
imp 70 7634
imp 7635 4
imp 7636 4
all 7637
imp 7638 4
imp 7639 4
all 7640
imp 7641 4
imp 1070 7642
all 7643
imp 7644 4
imp 1066 7645
imp 7646 4
imp 7647 4
imp 26 7648
imp 7649 4
imp 7650 4
all 7651
imp 7652 4
imp 7653 4
all 7654
imp 7655 4
imp 7656 330
imp 7657 4
imp 7658 4
imp 70 7659
imp 7660 4
imp 7661 4
all 7662
imp 7663 4
imp 7664 4
all 7665
imp 7666 4
imp 1049 7667
all 7668
imp 7669 4
imp 1045 7670
imp 7671 4
imp 7672 4
imp 26 7673
imp 7674 4
imp 7675 4
all 7676
imp 7677 4
imp 7678 4
all 7679
imp 7680 4
imp 1153 6761
imp 7682 4
imp 7683 4
all 7684
imp 7685 4
imp 7686 4
all 7687
imp 7688 4
imp 7689 330
imp 7690 4
imp 7691 4
imp 70 7692
imp 7693 4
imp 7694 4
all 7695
imp 7696 4
imp 7697 4
all 7698
imp 7699 4
imp 1070 7700
all 7701
imp 7702 4
imp 1066 7703
imp 7704 4
imp 7705 4
imp 26 7706
imp 7707 4
imp 7708 4
all 7709
imp 7710 4
imp 7711 4
all 7712
imp 7713 4
imp 7714 330
imp 7715 4
imp 7716 4
imp 70 7717
imp 7718 4
imp 7719 4
all 7720
imp 7721 4
imp 7722 4
all 7723
imp 7724 4
imp 1049 7725
all 7726
imp 7727 4
imp 1243 7728
imp 7729 4
imp 7730 4
imp 26 7731
imp 7732 4
imp 7733 4
all 7734
imp 7735 4
imp 7736 4
all 7737
imp 7738 4
imp 1450 5153
imp 7740 4
imp 7741 4
all 7742
imp 7743 4
imp 7744 4
all 7745
imp 7746 4
imp 7747 330
imp 7748 4
imp 7749 4
imp 70 7750
imp 7751 4
imp 7752 4
all 7753
imp 7754 4
imp 7755 4
all 7756
imp 7757 4
imp 1049 7758
all 7759
imp 7760 4
imp 1328 7761
imp 7762 4
imp 7763 4
imp 26 7764
imp 7765 4
imp 7766 4
all 7767
imp 7768 4
imp 7769 4
all 7770
imp 7771 4
imp 1450 2857
imp 7773 4
imp 7774 4
all 7775
imp 7776 4
imp 7777 4
all 7778
imp 7779 4
imp 7780 330
imp 7781 4
imp 7782 4
imp 70 7783
imp 7784 4
imp 7785 4
all 7786
imp 7787 4
imp 7788 4
all 7789
imp 7790 4
imp 1049 7791
all 7792
imp 7793 4
imp 1495 7794
imp 7795 4
imp 7796 4
imp 26 7797
imp 7798 4
imp 7799 4
all 7800
imp 7801 4
imp 7802 4
all 7803
imp 7804 4
imp 7805 1693
imp 7772 7806
imp 7739 7807
imp 7681 7808
imp 7605 7809
all 7810
all 7811
all 7812
all 7813
all 7814
all 7815
= 55 7229
imp 7817 4
all 7818
imp 7819 4
+ 7234 0
= 2551 7821
imp 7822 4
all 7823
imp 7824 4
imp 7825 4
imp 7820 7826
imp 7827 4
imp 7828 926
imp 7829 4
imp 7830 4
all 7831
imp 7832 4
imp 7833 4
all 7834
imp 7835 4
imp 7836 330
imp 7837 4
imp 7838 4
imp 70 7839
imp 7840 4
imp 7841 4
all 7842
imp 7843 4
imp 7844 4
all 7845
imp 7846 4
imp 840 7847
all 7848
imp 7849 4
imp 836 7850
imp 7851 4
imp 7852 4
imp 26 7853
imp 7854 4
imp 7855 4
all 7856
imp 7857 4
imp 7858 4
all 7859
imp 7860 4
= 2559 979
imp 7862 4
all 7863
imp 7864 4
imp 7865 4
imp 977 7866
imp 7867 4
imp 7868 926
imp 7869 4
imp 7870 4
all 7871
imp 7872 4
imp 7873 4
all 7874
imp 7875 4
imp 7876 330
imp 7877 4
imp 7878 4
imp 70 7879
imp 7880 4
imp 7881 4
all 7882
imp 7883 4
imp 7884 4
all 7885
imp 7886 4
imp 840 7887
all 7888
imp 7889 4
imp 971 7890
imp 7891 4
imp 7892 4
imp 26 7893
imp 7894 4
imp 7895 4
all 7896
imp 7897 4
imp 7898 4
all 7899
imp 7900 4
imp 7901 1022
imp 7861 7902
imp 821 7903
all 7904
all 7905
all 7906
* 71 3292
s 7908
= 48 7909
imp 7910 4
all 7911
imp 7912 4
* 1 7909
+ 7914 11
= 3752 7915
imp 7916 4
all 7917
imp 7918 4
imp 7919 4
imp 7913 7920
imp 7921 4
imp 7922 299
imp 7923 4
imp 7924 4
imp 1153 7925
imp 7926 4
imp 7927 4
all 7928
imp 7929 4
imp 7930 4
all 7931
imp 7932 4
imp 7933 330
imp 7934 4
imp 7935 4
imp 70 7936
imp 7937 4
imp 7938 4
all 7939
imp 7940 4
imp 7941 4
all 7942
imp 7943 4
imp 1070 7944
all 7945
imp 7946 4
imp 1066 7947
imp 7948 4
imp 7949 4
imp 26 7950
imp 7951 4
imp 7952 4
all 7953
imp 7954 4
imp 7955 4
all 7956
imp 7957 4
imp 7958 330
imp 7959 4
imp 7960 4
imp 70 7961
imp 7962 4
imp 7963 4
all 7964
imp 7965 4
imp 7966 4
all 7967
imp 7968 4
imp 1049 7969
all 7970
imp 7971 4
imp 1045 7972
imp 7973 4
imp 7974 4
imp 26 7975
imp 7976 4
imp 7977 4
all 7978
imp 7979 4
imp 7980 4
all 7981
imp 7982 4
= 2551 1248
imp 7984 4
all 7985
imp 7986 4
imp 7987 4
imp 1247 7988
imp 7989 4
imp 7990 299
imp 7991 4
imp 7992 4
imp 1153 7993
imp 7994 4
imp 7995 4
all 7996
imp 7997 4
imp 7998 4
all 7999
imp 8000 4
imp 8001 330
imp 8002 4
imp 8003 4
imp 70 8004
imp 8005 4
imp 8006 4
all 8007
imp 8008 4
imp 8009 4
all 8010
imp 8011 4
imp 1070 8012
all 8013
imp 8014 4
imp 1066 8015
imp 8016 4
imp 8017 4
imp 26 8018
imp 8019 4
imp 8020 4
all 8021
imp 8022 4
imp 8023 4
all 8024
imp 8025 4
imp 8026 330
imp 8027 4
imp 8028 4
imp 70 8029
imp 8030 4
imp 8031 4
all 8032
imp 8033 4
imp 8034 4
all 8035
imp 8036 4
imp 1049 8037
all 8038
imp 8039 4
imp 1243 8040
imp 8041 4
imp 8042 4
imp 26 8043
imp 8044 4
imp 8045 4
all 8046
imp 8047 4
imp 8048 4
all 8049
imp 8050 4
imp 1450 5711
imp 8052 4
imp 8053 4
all 8054
imp 8055 4
imp 8056 4
all 8057
imp 8058 4
imp 8059 330
imp 8060 4
imp 8061 4
imp 70 8062
imp 8063 4
imp 8064 4
all 8065
imp 8066 4
imp 8067 4
all 8068
imp 8069 4
imp 1049 8070
all 8071
imp 8072 4
imp 1328 8073
imp 8074 4
imp 8075 4
imp 26 8076
imp 8077 4
imp 8078 4
all 8079
imp 8080 4
imp 8081 4
all 8082
imp 8083 4
= 2549 1503
imp 8085 4
all 8086
imp 8087 4
imp 8088 4
imp 1501 8089
imp 8090 4
imp 8091 299
imp 8092 4
imp 8093 4
imp 1450 8094
imp 8095 4
imp 8096 4
all 8097
imp 8098 4
imp 8099 4
all 8100
imp 8101 4
imp 8102 330
imp 8103 4
imp 8104 4
imp 70 8105
imp 8106 4
imp 8107 4
all 8108
imp 8109 4
imp 8110 4
all 8111
imp 8112 4
imp 1049 8113
all 8114
imp 8115 4
imp 1495 8116
imp 8117 4
imp 8118 4
imp 26 8119
imp 8120 4
imp 8121 4
all 8122
imp 8123 4
imp 8124 4
all 8125
imp 8126 4
imp 8127 1693
imp 8084 8128
imp 8051 8129
imp 7983 8130
imp 7907 8131
all 8132
all 8133
all 8134
all 8135
all 8136
all 8137
all 8138
= 55 7607
imp 8140 4
all 8141
imp 8142 4
+ 7612 0
= 3292 8144
imp 8145 4
all 8146
imp 8147 4
imp 8148 4
imp 8143 8149
imp 8150 4
imp 8151 926
imp 8152 4
imp 8153 4
all 8154
imp 8155 4
imp 8156 4
all 8157
imp 8158 4
imp 8159 330
imp 8160 4
imp 8161 4
imp 70 8162
imp 8163 4
imp 8164 4
all 8165
imp 8166 4
imp 8167 4
all 8168
imp 8169 4
imp 840 8170
all 8171
imp 8172 4
imp 836 8173
imp 8174 4
imp 8175 4
imp 26 8176
imp 8177 4
imp 8178 4
all 8179
imp 8180 4
imp 8181 4
all 8182
imp 8183 4
imp 8184 1023
imp 821 8185
all 8186
all 8187
all 8188
* 71 3752
s 8190
= 48 8191
imp 8192 4
all 8193
imp 8194 4
* 1 8191
+ 8196 11
= 5066 8197
imp 8198 4
all 8199
imp 8200 4
imp 8201 4
imp 8195 8202
imp 8203 4
imp 8204 299
imp 8205 4
imp 8206 4
imp 1153 8207
imp 8208 4
imp 8209 4
all 8210
imp 8211 4
imp 8212 4
all 8213
imp 8214 4
imp 8215 330
imp 8216 4
imp 8217 4
imp 70 8218
imp 8219 4
imp 8220 4
all 8221
imp 8222 4
imp 8223 4
all 8224
imp 8225 4
imp 1070 8226
all 8227
imp 8228 4
imp 1066 8229
imp 8230 4
imp 8231 4
imp 26 8232
imp 8233 4
imp 8234 4
all 8235
imp 8236 4
imp 8237 4
all 8238
imp 8239 4
imp 8240 330
imp 8241 4
imp 8242 4
imp 70 8243
imp 8244 4
imp 8245 4
all 8246
imp 8247 4
imp 8248 4
all 8249
imp 8250 4
imp 1049 8251
all 8252
imp 8253 4
imp 1045 8254
imp 8255 4
imp 8256 4
imp 26 8257
imp 8258 4
imp 8259 4
all 8260
imp 8261 4
imp 8262 4
all 8263
imp 8264 4
imp 1450 6230
imp 8266 4
imp 8267 4
all 8268
imp 8269 4
imp 8270 4
all 8271
imp 8272 4
imp 8273 330
imp 8274 4
imp 8275 4
imp 70 8276
imp 8277 4
imp 8278 4
all 8279
imp 8280 4
imp 8281 4
all 8282
imp 8283 4
imp 1049 8284
all 8285
imp 8286 4
imp 1328 8287
imp 8288 4
imp 8289 4
imp 26 8290
imp 8291 4
imp 8292 4
all 8293
imp 8294 4
imp 8295 4
all 8296
imp 8297 4
imp 8298 1694
imp 1316 8299
imp 8265 8300
imp 8189 8301
all 8302
all 8303
all 8304
all 8305
all 8306
all 8307
all 8308
all 8309
= 3752 848
imp 8311 4
all 8312
imp 8313 4
imp 8314 4
imp 846 8315
imp 8316 4
imp 8317 926
imp 8318 4
imp 8319 4
all 8320
imp 8321 4
imp 8322 4
all 8323
imp 8324 4
imp 8325 330
imp 8326 4
imp 8327 4
imp 70 8328
imp 8329 4
imp 8330 4
all 8331
imp 8332 4
imp 8333 4
all 8334
imp 8335 4
imp 840 8336
all 8337
imp 8338 4
imp 836 8339
imp 8340 4
imp 8341 4
imp 26 8342
imp 8343 4
imp 8344 4
all 8345
imp 8346 4
imp 8347 4
all 8348
imp 8349 4
imp 8350 1023
imp 821 8351
all 8352
all 8353
all 8354
= 5624 1162
imp 8356 4
all 8357
imp 8358 4
imp 8359 4
imp 1159 8360
imp 8361 4
imp 8362 299
imp 8363 4
imp 8364 4
imp 1153 8365
imp 8366 4
imp 8367 4
all 8368
imp 8369 4
imp 8370 4
all 8371
imp 8372 4
imp 8373 330
imp 8374 4
imp 8375 4
imp 70 8376
imp 8377 4
imp 8378 4
all 8379
imp 8380 4
imp 8381 4
all 8382
imp 8383 4
imp 1070 8384
all 8385
imp 8386 4
imp 1066 8387
imp 8388 4
imp 8389 4
imp 26 8390
imp 8391 4
imp 8392 4
all 8393
imp 8394 4
imp 8395 4
all 8396
imp 8397 4
imp 8398 330
imp 8399 4
imp 8400 4
imp 70 8401
imp 8402 4
imp 8403 4
all 8404
imp 8405 4
imp 8406 4
all 8407
imp 8408 4
imp 1049 8409
all 8410
imp 8411 4
imp 1045 8412
imp 8413 4
imp 8414 4
imp 26 8415
imp 8416 4
imp 8417 4
all 8418
imp 8419 4
imp 8420 4
all 8421
imp 8422 4
= 2008 650
imp 8424 4
all 8425
imp 8426 4
imp 8427 4
imp 648 8428
imp 8429 4
imp 8430 299
imp 8431 4
imp 8432 4
imp 1450 8433
imp 8434 4
imp 8435 4
all 8436
imp 8437 4
imp 8438 4
all 8439
imp 8440 4
imp 8441 330
imp 8442 4
imp 8443 4
imp 70 8444
imp 8445 4
imp 8446 4
all 8447
imp 8448 4
imp 8449 4
all 8450
imp 8451 4
imp 1049 8452
all 8453
imp 8454 4
imp 1328 8455
imp 8456 4
imp 8457 4
imp 26 8458
imp 8459 4
imp 8460 4
all 8461
imp 8462 4
imp 8463 4
all 8464
imp 8465 4
imp 8466 1694
imp 1316 8467
imp 8423 8468
imp 8355 8469
all 8470
all 8471
all 8472
all 8473
all 8474
all 8475
all 8476
all 8477
all 8478
mp 1709 3169 3169
spec 1708 121 8480
spec 8479 402 8481
spec 8310 165 8482
spec 8139 1050 8483
spec 7816 194 8484
spec 7543 105 8485
spec 7049 27 8486
spec 6565 11 8487
spec 6034 79 8488
spec 5514 89 8489
spec 4952 49 8490
mp 4498 8491 3169
mp 4392 8492 3169
mp 3419 8493 3169
mp 4322 8494 3169
mp 4258 8495 3169
mp 4213 8496 3169
mp 4114 3169 8497
= 1030 877
imp 8499 4
all 8500
imp 8501 4
+ 882 368
= 0 8503
imp 8504 4
all 8505
imp 8506 4
imp 8507 4
imp 8502 8508
imp 8509 4
imp 4175 1845
imp 8511 4
imp 8512 4
all 8513
imp 8514 4
imp 8515 1654
imp 8516 4
imp 8517 4
all 8518
imp 8519 4
imp 8520 4
all 8521
imp 8522 4
imp 8523 330
imp 8524 4
imp 8525 4
imp 70 8526
imp 8527 4
imp 8528 4
all 8529
imp 8530 4
imp 8531 4
all 8532
imp 8533 4
imp 3262 8534
all 8535
imp 8536 4
imp 8510 8537
imp 8538 4
imp 8539 4
imp 26 8540
imp 8541 4
imp 8542 4
all 8543
imp 8544 4
imp 8545 4
all 8546
imp 8547 4
+ 203 1
= 8549 877
imp 8550 4
all 8551
imp 8552 4
+ 882 79
= 0 8554
imp 8555 4
all 8556
imp 8557 4
imp 8558 4
imp 8553 8559
imp 8560 4
imp 8515 1172
imp 8562 4
imp 8563 4
all 8564
imp 8565 4
imp 8566 4
all 8567
imp 8568 4
imp 8569 330
imp 8570 4
imp 8571 4
imp 70 8572
imp 8573 4
imp 8574 4
all 8575
imp 8576 4
imp 8577 4
all 8578
imp 8579 4
imp 3262 8580
all 8581
imp 8582 4
imp 8561 8583
imp 8584 4
imp 8585 4
imp 26 8586
imp 8587 4
imp 8588 4
all 8589
imp 8590 4
imp 8591 4
all 8592
imp 8593 4
= 4847 877
imp 8595 4
all 8596
imp 8597 4
+ 882 194
= 0 8599
imp 8600 4
all 8601
imp 8602 4
imp 8603 4
imp 8598 8604
imp 8605 4
imp 8515 4289
imp 8607 4
imp 8608 4
all 8609
imp 8610 4
imp 8611 4
all 8612
imp 8613 4
imp 8614 330
imp 8615 4
imp 8616 4
imp 70 8617
imp 8618 4
imp 8619 4
all 8620
imp 8621 4
imp 8622 4
all 8623
imp 8624 4
imp 3262 8625
all 8626
imp 8627 4
imp 8606 8628
imp 8629 4
imp 8630 4
imp 26 8631
imp 8632 4
imp 8633 4
all 8634
imp 8635 4
imp 8636 4
all 8637
imp 8638 4
imp 3444 2857
imp 8640 4
imp 8641 4
all 8642
imp 8643 4
imp 8644 4
all 8645
imp 8646 4
imp 8647 330
imp 8648 4
imp 8649 4
imp 70 8650
imp 8651 4
imp 8652 4
all 8653
imp 8654 4
imp 8655 4
all 8656
imp 8657 4
imp 3278 8658
all 8659
imp 8660 4
imp 3274 8661
imp 8662 4
imp 8663 4
imp 26 8664
imp 8665 4
imp 8666 4
all 8667
imp 8668 4
imp 8669 4
all 8670
imp 8671 4
imp 8672 330
imp 8673 4
imp 8674 4
imp 70 8675
imp 8676 4
imp 8677 4
all 8678
imp 8679 4
imp 8680 4
all 8681
imp 8682 4
imp 3262 8683
all 8684
imp 8685 4
imp 890 8686
imp 8687 4
imp 8688 4
imp 26 8689
imp 8690 4
imp 8691 4
all 8692
imp 8693 4
imp 8694 4
all 8695
imp 8696 4
= 1231 3703
imp 8698 4
all 8699
imp 8700 4
+ 3708 238
= 0 8702
imp 8703 4
all 8704
imp 8705 4
imp 8706 4
imp 8701 8707
imp 8708 4
imp 3904 4634
imp 8710 4
imp 8711 4
all 8712
imp 8713 4
imp 8714 4
all 8715
imp 8716 4
imp 8717 330
imp 8718 4
imp 8719 4
imp 70 8720
imp 8721 4
imp 8722 4
all 8723
imp 8724 4
imp 8725 4
all 8726
imp 8727 4
imp 3739 8728
all 8729
imp 8730 4
imp 3735 8731
imp 8732 4
imp 8733 4
imp 26 8734
imp 8735 4
imp 8736 4
all 8737
imp 8738 4
imp 8739 4
all 8740
imp 8741 4
imp 8742 330
imp 8743 4
imp 8744 4
imp 70 8745
imp 8746 4
imp 8747 4
all 8748
imp 8749 4
imp 8750 4
all 8751
imp 8752 4
imp 3720 8753
all 8754
imp 8755 4
imp 8709 8756
imp 8757 4
imp 8758 4
imp 26 8759
imp 8760 4
imp 8761 4
all 8762
imp 8763 4
imp 8764 4
all 8765
imp 8766 4
imp 3716 3951
imp 8768 4
imp 8769 4
imp 26 8770
imp 8771 4
imp 8772 4
all 8773
imp 8774 4
imp 8775 4
all 8776
imp 8777 4
= 4259 3703
imp 8779 4
all 8780
imp 8781 4
+ 3708 1050
= 0 8783
imp 8784 4
all 8785
imp 8786 4
imp 8787 4
imp 8782 8788
imp 8789 4
imp 4793 1845
imp 8791 4
imp 8792 4
all 8793
imp 8794 4
imp 8795 4813
imp 8796 4
imp 8797 4
all 8798
imp 8799 4
imp 8800 4
all 8801
imp 8802 4
imp 8803 330
imp 8804 4
imp 8805 4
imp 70 8806
imp 8807 4
imp 8808 4
all 8809
imp 8810 4
imp 8811 4
all 8812
imp 8813 4
imp 3720 8814
all 8815
imp 8816 4
imp 8790 8817
imp 8818 4
imp 8819 4
imp 26 8820
imp 8821 4
imp 8822 4
all 8823
imp 8824 4
imp 8825 4
all 8826
imp 8827 4
= 521 3703
imp 8829 4
all 8830
imp 8831 4
+ 3708 105
= 0 8833
imp 8834 4
all 8835
imp 8836 4
imp 8837 4
imp 8832 8838
imp 8839 4
imp 8795 4877
imp 8841 4
imp 8842 4
all 8843
imp 8844 4
imp 8845 4
all 8846
imp 8847 4
imp 8848 330
imp 8849 4
imp 8850 4
imp 70 8851
imp 8852 4
imp 8853 4
all 8854
imp 8855 4
imp 8856 4
all 8857
imp 8858 4
imp 3720 8859
all 8860
imp 8861 4
imp 8840 8862
imp 8863 4
imp 8864 4
imp 26 8865
imp 8866 4
imp 8867 4
all 8868
imp 8869 4
imp 8870 4
all 8871
imp 8872 4
imp 8795 1654
imp 8874 4
imp 8875 4
all 8876
imp 8877 4
imp 8878 4
all 8879
imp 8880 4
imp 8881 330
imp 8882 4
imp 8883 4
imp 70 8884
imp 8885 4
imp 8886 4
all 8887
imp 8888 4
imp 8889 4
all 8890
imp 8891 4
imp 3720 8892
all 8893
imp 8894 4
imp 3891 8895
imp 8896 4
imp 8897 4
imp 26 8898
imp 8899 4
imp 8900 4
all 8901
imp 8902 4
imp 8903 4
all 8904
imp 8905 4
+ 4111 4944
= 3222 8907
imp 8906 8908
imp 8873 8909
imp 8828 8910
imp 8778 8911
imp 8767 8912
imp 4604 8913
= 1030 545
imp 8915 4
all 8916
imp 8917 4
+ 550 368
= 0 8919
imp 8920 4
all 8921
imp 8922 4
imp 8923 4
imp 8918 8924
imp 8925 4
imp 5122 724
imp 8927 4
imp 8928 4
all 8929
imp 8930 4
imp 8931 634
imp 8932 4
imp 8933 4
all 8934
imp 8935 4
imp 8936 4
all 8937
imp 8938 4
imp 8939 5153
imp 8940 4
imp 8941 4
all 8942
imp 8943 4
imp 8944 4
all 8945
imp 8946 4
imp 8947 330
imp 8948 4
imp 8949 4
imp 70 8950
imp 8951 4
imp 8952 4
all 8953
imp 8954 4
imp 8955 4
all 8956
imp 8957 4
imp 5053 8958
all 8959
imp 8960 4
imp 5049 8961
imp 8962 4
imp 8963 4
imp 26 8964
imp 8965 4
imp 8966 4
all 8967
imp 8968 4
imp 8969 4
all 8970
imp 8971 4
imp 8972 330
imp 8973 4
imp 8974 4
imp 70 8975
imp 8976 4
imp 8977 4
all 8978
imp 8979 4
imp 8980 4
all 8981
imp 8982 4
imp 5037 8983
all 8984
imp 8985 4
imp 8926 8986
imp 8987 4
imp 8988 4
imp 26 8989
imp 8990 4
imp 8991 4
all 8992
imp 8993 4
imp 8994 4
all 8995
imp 8996 4
imp 8939 2857
imp 8998 4
imp 8999 4
all 9000
imp 9001 4
imp 9002 4
all 9003
imp 9004 4
imp 9005 330
imp 9006 4
imp 9007 4
imp 70 9008
imp 9009 4
imp 9010 4
all 9011
imp 9012 4
imp 9013 4
all 9014
imp 9015 4
imp 5053 9016
all 9017
imp 9018 4
imp 5049 9019
imp 9020 4
imp 9021 4
imp 26 9022
imp 9023 4
imp 9024 4
all 9025
imp 9026 4
imp 9027 4
all 9028
imp 9029 4
imp 9030 330
imp 9031 4
imp 9032 4
imp 70 9033
imp 9034 4
imp 9035 4
all 9036
imp 9037 4
imp 9038 4
all 9039
imp 9040 4
imp 5037 9041
all 9042
imp 9043 4
imp 558 9044
imp 9045 4
imp 9046 4
imp 26 9047
imp 9048 4
imp 9049 4
all 9050
imp 9051 4
imp 9052 4
all 9053
imp 9054 4
= 1329 545
imp 9056 4
all 9057
imp 9058 4
+ 550 165
= 0 9060
imp 9061 4
all 9062
imp 9063 4
imp 9064 4
imp 9059 9065
imp 9066 4
imp 5360 1845
imp 9068 4
imp 9069 4
all 9070
imp 9071 4
imp 9072 5380
imp 9073 4
imp 9074 4
all 9075
imp 9076 4
imp 9077 4
all 9078
imp 9079 4
imp 9080 330
imp 9081 4
imp 9082 4
imp 70 9083
imp 9084 4
imp 9085 4
all 9086
imp 9087 4
imp 9088 4
all 9089
imp 9090 4
imp 5037 9091
all 9092
imp 9093 4
imp 9067 9094
imp 9095 4
imp 9096 4
imp 26 9097
imp 9098 4
imp 9099 4
all 9100
imp 9101 4
imp 9102 4
all 9103
imp 9104 4
imp 9072 4289
imp 9106 4
imp 9107 4
all 9108
imp 9109 4
imp 9110 4
all 9111
imp 9112 4
imp 9113 330
imp 9114 4
imp 9115 4
imp 70 9116
imp 9117 4
imp 9118 4
all 9119
imp 9120 4
imp 9121 4
all 9122
imp 9123 4
imp 5037 9124
all 9125
imp 9126 4
imp 5425 9127
imp 9128 4
imp 9129 4
imp 26 9130
imp 9131 4
imp 9132 4
all 9133
imp 9134 4
imp 9135 4
all 9136
imp 9137 4
imp 9072 1654
imp 9139 4
imp 9140 4
all 9141
imp 9142 4
imp 9143 4
all 9144
imp 9145 4
imp 9146 330
imp 9147 4
imp 9148 4
imp 70 9149
imp 9150 4
imp 9151 4
all 9152
imp 9153 4
imp 9154 4
all 9155
imp 9156 4
imp 5037 9157
all 9158
imp 9159 4
imp 5470 9160
imp 9161 4
imp 9162 4
imp 26 9163
imp 9164 4
imp 9165 4
all 9166
imp 9167 4
imp 9168 4
all 9169
imp 9170 4
+ 4019 5505
= 1688 9172
imp 9171 9173
imp 9138 9174
imp 9105 9175
imp 9055 9176
imp 8997 9177
imp 5021 9178
all 9179
= 4132 452
imp 9181 4
all 9182
imp 9183 4
+ 457 103
= 0 9185
imp 9186 4
all 9187
imp 9188 4
imp 9189 4
imp 9184 9190
imp 9191 4
imp 5680 724
imp 9193 4
imp 9194 4
all 9195
imp 9196 4
imp 9197 634
imp 9198 4
imp 9199 4
all 9200
imp 9201 4
imp 9202 4
all 9203
imp 9204 4
imp 9205 5711
imp 9206 4
imp 9207 4
all 9208
imp 9209 4
imp 9210 4
all 9211
imp 9212 4
imp 9213 330
imp 9214 4
imp 9215 4
imp 70 9216
imp 9217 4
imp 9218 4
all 9219
imp 9220 4
imp 9221 4
all 9222
imp 9223 4
imp 5611 9224
all 9225
imp 9226 4
imp 5607 9227
imp 9228 4
imp 9229 4
imp 26 9230
imp 9231 4
imp 9232 4
all 9233
imp 9234 4
imp 9235 4
all 9236
imp 9237 4
imp 9238 330
imp 9239 4
imp 9240 4
imp 70 9241
imp 9242 4
imp 9243 4
all 9244
imp 9245 4
imp 9246 4
all 9247
imp 9248 4
imp 1995 9249
all 9250
imp 9251 4
imp 9192 9252
imp 9253 4
imp 9254 4
imp 26 9255
imp 9256 4
imp 9257 4
all 9258
imp 9259 4
imp 9260 4
all 9261
imp 9262 4
= 1231 452
imp 9264 4
all 9265
imp 9266 4
+ 457 238
= 0 9268
imp 9269 4
all 9270
imp 9271 4
imp 9272 4
imp 9267 9273
imp 9274 4
imp 9205 4634
imp 9276 4
imp 9277 4
all 9278
imp 9279 4
imp 9280 4
all 9281
imp 9282 4
imp 9283 330
imp 9284 4
imp 9285 4
imp 70 9286
imp 9287 4
imp 9288 4
all 9289
imp 9290 4
imp 9291 4
all 9292
imp 9293 4
imp 5611 9294
all 9295
imp 9296 4
imp 5607 9297
imp 9298 4
imp 9299 4
imp 26 9300
imp 9301 4
imp 9302 4
all 9303
imp 9304 4
imp 9305 4
all 9306
imp 9307 4
imp 9308 330
imp 9309 4
imp 9310 4
imp 70 9311
imp 9312 4
imp 9313 4
all 9314
imp 9315 4
imp 9316 4
all 9317
imp 9318 4
imp 1995 9319
all 9320
imp 9321 4
imp 9275 9322
imp 9323 4
imp 9324 4
imp 26 9325
imp 9326 4
imp 9327 4
all 9328
imp 9329 4
imp 9330 4
all 9331
imp 9332 4
imp 5917 1845
imp 9334 4
imp 9335 4
all 9336
imp 9337 4
imp 9338 2096
imp 9339 4
imp 9340 4
all 9341
imp 9342 4
imp 9343 4
all 9344
imp 9345 4
imp 9346 330
imp 9347 4
imp 9348 4
imp 70 9349
imp 9350 4
imp 9351 4
all 9352
imp 9353 4
imp 9354 4
all 9355
imp 9356 4
imp 1995 9357
all 9358
imp 9359 4
imp 5851 9360
imp 9361 4
imp 9362 4
imp 26 9363
imp 9364 4
imp 9365 4
all 9366
imp 9367 4
imp 9368 4
all 9369
imp 9370 4
imp 9338 4813
imp 9372 4
imp 9373 4
all 9374
imp 9375 4
imp 9376 4
all 9377
imp 9378 4
imp 9379 330
imp 9380 4
imp 9381 4
imp 70 9382
imp 9383 4
imp 9384 4
all 9385
imp 9386 4
imp 9387 4
all 9388
imp 9389 4
imp 1995 9390
all 9391
imp 9392 4
imp 465 9393
imp 9394 4
imp 9395 4
imp 26 9396
imp 9397 4
imp 9398 4
all 9399
imp 9400 4
imp 9401 4
all 9402
imp 9403 4
imp 9338 1654
imp 9405 4
imp 9406 4
all 9407
imp 9408 4
imp 9409 4
all 9410
imp 9411 4
imp 9412 330
imp 9413 4
imp 9414 4
imp 70 9415
imp 9416 4
imp 9417 4
all 9418
imp 9419 4
imp 9420 4
all 9421
imp 9422 4
imp 1995 9423
all 9424
imp 9425 4
imp 1991 9426
imp 9427 4
imp 9428 4
imp 26 9429
imp 9430 4
imp 9431 4
all 9432
imp 9433 4
imp 9434 4
all 9435
imp 9436 4
+ 1689 6024
= 5504 9438
imp 9437 9439
imp 9404 9440
imp 9371 9441
imp 9333 9442
imp 9263 9443
imp 5583 9444
all 9445
all 9446
= 91 2521
imp 9448 4
all 9449
imp 9450 4
+ 2526 89
= 0 9452
imp 9453 4
all 9454
imp 9455 4
imp 9456 4
imp 9451 9457
imp 9458 4
imp 6199 724
imp 9460 4
imp 9461 4
all 9462
imp 9463 4
imp 9464 634
imp 9465 4
imp 9466 4
all 9467
imp 9468 4
imp 9469 4
all 9470
imp 9471 4
imp 9472 6230
imp 9473 4
imp 9474 4
all 9475
imp 9476 4
imp 9477 4
all 9478
imp 9479 4
imp 9480 330
imp 9481 4
imp 9482 4
imp 70 9483
imp 9484 4
imp 9485 4
all 9486
imp 9487 4
imp 9488 4
all 9489
imp 9490 4
imp 6131 9491
all 9492
imp 9493 4
imp 6127 9494
imp 9495 4
imp 9496 4
imp 26 9497
imp 9498 4
imp 9499 4
all 9500
imp 9501 4
imp 9502 4
all 9503
imp 9504 4
imp 9505 330
imp 9506 4
imp 9507 4
imp 70 9508
imp 9509 4
imp 9510 4
all 9511
imp 9512 4
imp 9513 4
all 9514
imp 9515 4
imp 2538 9516
all 9517
imp 9518 4
imp 9459 9519
imp 9520 4
imp 9521 4
imp 26 9522
imp 9523 4
imp 9524 4
all 9525
imp 9526 4
imp 9527 4
all 9528
imp 9529 4
imp 9472 5153
imp 9531 4
imp 9532 4
all 9533
imp 9534 4
imp 9535 4
all 9536
imp 9537 4
imp 9538 330
imp 9539 4
imp 9540 4
imp 70 9541
imp 9542 4
imp 9543 4
all 9544
imp 9545 4
imp 9546 4
all 9547
imp 9548 4
imp 6131 9549
all 9550
imp 9551 4
imp 6127 9552
imp 9553 4
imp 9554 4
imp 26 9555
imp 9556 4
imp 9557 4
all 9558
imp 9559 4
imp 9560 4
all 9561
imp 9562 4
imp 9563 330
imp 9564 4
imp 9565 4
imp 70 9566
imp 9567 4
imp 9568 4
all 9569
imp 9570 4
imp 9571 4
all 9572
imp 9573 4
imp 2538 9574
all 9575
imp 9576 4
imp 6300 9577
imp 9578 4
imp 9579 4
imp 26 9580
imp 9581 4
imp 9582 4
all 9583
imp 9584 4
imp 9585 4
all 9586
imp 9587 4
imp 6436 1845
imp 9589 4
imp 9590 4
all 9591
imp 9592 4
imp 9593 2640
imp 9594 4
imp 9595 4
all 9596
imp 9597 4
imp 9598 4
all 9599
imp 9600 4
imp 9601 330
imp 9602 4
imp 9603 4
imp 70 9604
imp 9605 4
imp 9606 4
all 9607
imp 9608 4
imp 9609 4
all 9610
imp 9611 4
imp 2538 9612
all 9613
imp 9614 4
imp 6370 9615
imp 9616 4
imp 9617 4
imp 26 9618
imp 9619 4
imp 9620 4
all 9621
imp 9622 4
imp 9623 4
all 9624
imp 9625 4
imp 9593 5380
imp 9627 4
imp 9628 4
all 9629
imp 9630 4
imp 9631 4
all 9632
imp 9633 4
imp 9634 330
imp 9635 4
imp 9636 4
imp 70 9637
imp 9638 4
imp 9639 4
all 9640
imp 9641 4
imp 9642 4
all 9643
imp 9644 4
imp 2538 9645
all 9646
imp 9647 4
imp 6486 9648
imp 9649 4
imp 9650 4
imp 26 9651
imp 9652 4
imp 9653 4
all 9654
imp 9655 4
imp 9656 4
all 9657
imp 9658 4
imp 9593 1654
imp 9660 4
imp 9661 4
all 9662
imp 9663 4
imp 9664 4
all 9665
imp 9666 4
imp 9667 330
imp 9668 4
imp 9669 4
imp 70 9670
imp 9671 4
imp 9672 4
all 9673
imp 9674 4
imp 9675 4
all 9676
imp 9677 4
imp 2538 9678
all 9679
imp 9680 4
imp 2534 9681
imp 9682 4
imp 9683 4
imp 26 9684
imp 9685 4
imp 9686 4
all 9687
imp 9688 4
imp 9689 4
all 9690
imp 9691 4
= 6022 6555
imp 9692 9693
imp 9659 9694
imp 9626 9695
imp 9588 9696
imp 9530 9697
imp 6103 9698
all 9699
all 9700
all 9701
imp 6730 724
imp 9703 4
imp 9704 4
all 9705
imp 9706 4
imp 9707 634
imp 9708 4
imp 9709 4
all 9710
imp 9711 4
imp 9712 4
all 9713
imp 9714 4
imp 9715 6761
imp 9716 4
imp 9717 4
all 9718
imp 9719 4
imp 9720 4
all 9721
imp 9722 4
imp 9723 330
imp 9724 4
imp 9725 4
imp 70 9726
imp 9727 4
imp 9728 4
all 9729
imp 9730 4
imp 9731 4
all 9732
imp 9733 4
imp 6662 9734
all 9735
imp 9736 4
imp 6658 9737
imp 9738 4
imp 9739 4
imp 26 9740
imp 9741 4
imp 9742 4
all 9743
imp 9744 4
imp 9745 4
all 9746
imp 9747 4
imp 9748 330
imp 9749 4
imp 9750 4
imp 70 9751
imp 9752 4
imp 9753 4
all 9754
imp 9755 4
imp 9756 4
all 9757
imp 9758 4
imp 3278 9759
all 9760
imp 9761 4
imp 6646 9762
imp 9763 4
imp 9764 4
imp 26 9765
imp 9766 4
imp 9767 4
all 9768
imp 9769 4
imp 9770 4
all 9771
imp 9772 4
imp 9715 5711
imp 9774 4
imp 9775 4
all 9776
imp 9777 4
imp 9778 4
all 9779
imp 9780 4
imp 9781 330
imp 9782 4
imp 9783 4
imp 70 9784
imp 9785 4
imp 9786 4
all 9787
imp 9788 4
imp 9789 4
all 9790
imp 9791 4
imp 6662 9792
all 9793
imp 9794 4
imp 6658 9795
imp 9796 4
imp 9797 4
imp 26 9798
imp 9799 4
imp 9800 4
all 9801
imp 9802 4
imp 9803 4
all 9804
imp 9805 4
imp 9806 330
imp 9807 4
imp 9808 4
imp 70 9809
imp 9810 4
imp 9811 4
all 9812
imp 9813 4
imp 9814 4
all 9815
imp 9816 4
imp 3278 9817
all 9818
imp 9819 4
imp 6831 9820
imp 9821 4
imp 9822 4
imp 26 9823
imp 9824 4
imp 9825 4
all 9826
imp 9827 4
imp 9828 4
all 9829
imp 9830 4
imp 6920 1845
imp 9832 4
imp 9833 4
all 9834
imp 9835 4
imp 9836 2857
imp 9837 4
imp 9838 4
all 9839
imp 9840 4
imp 9841 4
all 9842
imp 9843 4
imp 9844 330
imp 9845 4
imp 9846 4
imp 70 9847
imp 9848 4
imp 9849 4
all 9850
imp 9851 4
imp 9852 4
all 9853
imp 9854 4
imp 3278 9855
all 9856
imp 9857 4
imp 1364 9858
imp 9859 4
imp 9860 4
imp 26 9861
imp 9862 4
imp 9863 4
all 9864
imp 9865 4
imp 9866 4
all 9867
imp 9868 4
imp 9836 2096
imp 9870 4
imp 9871 4
all 9872
imp 9873 4
imp 9874 4
all 9875
imp 9876 4
imp 9877 330
imp 9878 4
imp 9879 4
imp 70 9880
imp 9881 4
imp 9882 4
all 9883
imp 9884 4
imp 9885 4
all 9886
imp 9887 4
imp 3278 9888
all 9889
imp 9890 4
imp 6970 9891
imp 9892 4
imp 9893 4
imp 26 9894
imp 9895 4
imp 9896 4
all 9897
imp 9898 4
imp 9899 4
all 9900
imp 9901 4
imp 9836 1654
imp 9903 4
imp 9904 4
all 9905
imp 9906 4
imp 9907 4
all 9908
imp 9909 4
imp 9910 330
imp 9911 4
imp 9912 4
imp 70 9913
imp 9914 4
imp 9915 4
all 9916
imp 9917 4
imp 9918 4
all 9919
imp 9920 4
imp 3278 9921
all 9922
imp 9923 4
imp 3274 9924
imp 9925 4
imp 9926 4
imp 26 9927
imp 9928 4
imp 9929 4
all 9930
imp 9931 4
imp 9932 4
all 9933
imp 9934 4
imp 9935 7039
imp 9902 9936
imp 9869 9937
imp 9831 9938
imp 9773 9939
imp 6634 9940
all 9941
all 9942
all 9943
all 9944
imp 7214 724
imp 9946 4
imp 9947 4
all 9948
imp 9949 4
imp 9950 634
imp 9951 4
imp 9952 4
all 9953
imp 9954 4
imp 9955 4
all 9956
imp 9957 4
imp 9958 7245
imp 9959 4
imp 9960 4
all 9961
imp 9962 4
imp 9963 4
all 9964
imp 9965 4
imp 9966 330
imp 9967 4
imp 9968 4
imp 70 9969
imp 9970 4
imp 9971 4
all 9972
imp 9973 4
imp 9974 4
all 9975
imp 9976 4
imp 7146 9977
all 9978
imp 9979 4
imp 7142 9980
imp 9981 4
imp 9982 4
imp 26 9983
imp 9984 4
imp 9985 4
all 9986
imp 9987 4
imp 9988 4
all 9989
imp 9990 4
imp 9991 330
imp 9992 4
imp 9993 4
imp 70 9994
imp 9995 4
imp 9996 4
all 9997
imp 9998 4
imp 9999 4
all 10000
imp 10001 4
imp 3739 10002
all 10003
imp 10004 4
imp 7127 10005
imp 10006 4
imp 10007 4
imp 26 10008
imp 10009 4
imp 10010 4
all 10011
imp 10012 4
imp 10013 4
all 10014
imp 10015 4
imp 9958 6230
imp 10017 4
imp 10018 4
all 10019
imp 10020 4
imp 10021 4
all 10022
imp 10023 4
imp 10024 330
imp 10025 4
imp 10026 4
imp 70 10027
imp 10028 4
imp 10029 4
all 10030
imp 10031 4
imp 10032 4
all 10033
imp 10034 4
imp 7146 10035
all 10036
imp 10037 4
imp 7142 10038
imp 10039 4
imp 10040 4
imp 26 10041
imp 10042 4
imp 10043 4
all 10044
imp 10045 4
imp 10046 4
all 10047
imp 10048 4
imp 10049 330
imp 10050 4
imp 10051 4
imp 70 10052
imp 10053 4
imp 10054 4
all 10055
imp 10056 4
imp 10057 4
all 10058
imp 10059 4
imp 3739 10060
all 10061
imp 10062 4
imp 7315 10063
imp 10064 4
imp 10065 4
imp 26 10066
imp 10067 4
imp 10068 4
all 10069
imp 10070 4
imp 10071 4
all 10072
imp 10073 4
imp 7416 1845
imp 10075 4
imp 10076 4
all 10077
imp 10078 4
imp 10079 4634
imp 10080 4
imp 10081 4
all 10082
imp 10083 4
imp 10084 4
all 10085
imp 10086 4
imp 10087 330
imp 10088 4
imp 10089 4
imp 70 10090
imp 10091 4
imp 10092 4
all 10093
imp 10094 4
imp 10095 4
all 10096
imp 10097 4
imp 3739 10098
all 10099
imp 10100 4
imp 7385 10101
imp 10102 4
imp 10103 4
imp 26 10104
imp 10105 4
imp 10106 4
all 10107
imp 10108 4
imp 10109 4
all 10110
imp 10111 4
imp 10079 2640
imp 10113 4
imp 10114 4
all 10115
imp 10116 4
imp 10117 4
all 10118
imp 10119 4
imp 10120 330
imp 10121 4
imp 10122 4
imp 70 10123
imp 10124 4
imp 10125 4
all 10126
imp 10127 4
imp 10128 4
all 10129
imp 10130 4
imp 3739 10131
all 10132
imp 10133 4
imp 7466 10134
imp 10135 4
imp 10136 4
imp 26 10137
imp 10138 4
imp 10139 4
all 10140
imp 10141 4
imp 10142 4
all 10143
imp 10144 4
imp 10079 1654
imp 10146 4
imp 10147 4
all 10148
imp 10149 4
imp 10150 4
all 10151
imp 10152 4
imp 10153 330
imp 10154 4
imp 10155 4
imp 70 10156
imp 10157 4
imp 10158 4
all 10159
imp 10160 4
imp 10161 4
all 10162
imp 10163 4
imp 3739 10164
all 10165
imp 10166 4
imp 3735 10167
imp 10168 4
imp 10169 4
imp 26 10170
imp 10171 4
imp 10172 4
all 10173
imp 10174 4
imp 10175 4
all 10176
imp 10177 4
imp 10178 1692
imp 10145 10179
imp 10112 10180
imp 10074 10181
imp 10016 10182
imp 7115 10183
all 10184
all 10185
all 10186
all 10187
all 10188
imp 1723 7623
imp 10190 4
imp 10191 4
all 10192
imp 10193 4
imp 10194 4
all 10195
imp 10196 4
imp 10197 330
imp 10198 4
imp 10199 4
imp 70 10200
imp 10201 4
imp 10202 4
all 10203
imp 10204 4
imp 10205 4
all 10206
imp 10207 4
imp 1070 10208
all 10209
imp 10210 4
imp 1066 10211
imp 10212 4
imp 10213 4
imp 26 10214
imp 10215 4
imp 10216 4
all 10217
imp 10218 4
imp 10219 4
all 10220
imp 10221 4
imp 10222 330
imp 10223 4
imp 10224 4
imp 70 10225
imp 10226 4
imp 10227 4
all 10228
imp 10229 4
imp 10230 4
all 10231
imp 10232 4
imp 1049 10233
all 10234
imp 10235 4
imp 1045 10236
imp 10237 4
imp 10238 4
imp 26 10239
imp 10240 4
imp 10241 4
all 10242
imp 10243 4
imp 10244 4
all 10245
imp 10246 4
imp 1723 6761
imp 10248 4
imp 10249 4
all 10250
imp 10251 4
imp 10252 4
all 10253
imp 10254 4
imp 10255 330
imp 10256 4
imp 10257 4
imp 70 10258
imp 10259 4
imp 10260 4
all 10261
imp 10262 4
imp 10263 4
all 10264
imp 10265 4
imp 1070 10266
all 10267
imp 10268 4
imp 1066 10269
imp 10270 4
imp 10271 4
imp 26 10272
imp 10273 4
imp 10274 4
all 10275
imp 10276 4
imp 10277 4
all 10278
imp 10279 4
imp 10280 330
imp 10281 4
imp 10282 4
imp 70 10283
imp 10284 4
imp 10285 4
all 10286
imp 10287 4
imp 10288 4
all 10289
imp 10290 4
imp 1049 10291
all 10292
imp 10293 4
imp 1243 10294
imp 10295 4
imp 10296 4
imp 26 10297
imp 10298 4
imp 10299 4
all 10300
imp 10301 4
imp 10302 4
all 10303
imp 10304 4
imp 1850 5153
imp 10306 4
imp 10307 4
all 10308
imp 10309 4
imp 10310 4
all 10311
imp 10312 4
imp 10313 330
imp 10314 4
imp 10315 4
imp 70 10316
imp 10317 4
imp 10318 4
all 10319
imp 10320 4
imp 10321 4
all 10322
imp 10323 4
imp 1049 10324
all 10325
imp 10326 4
imp 1328 10327
imp 10328 4
imp 10329 4
imp 26 10330
imp 10331 4
imp 10332 4
all 10333
imp 10334 4
imp 10335 4
all 10336
imp 10337 4
imp 1850 2857
imp 10339 4
imp 10340 4
all 10341
imp 10342 4
imp 10343 4
all 10344
imp 10345 4
imp 10346 330
imp 10347 4
imp 10348 4
imp 70 10349
imp 10350 4
imp 10351 4
all 10352
imp 10353 4
imp 10354 4
all 10355
imp 10356 4
imp 1049 10357
all 10358
imp 10359 4
imp 1495 10360
imp 10361 4
imp 10362 4
imp 26 10363
imp 10364 4
imp 10365 4
all 10366
imp 10367 4
imp 10368 4
all 10369
imp 10370 4
imp 10371 1950
imp 10338 10372
imp 10305 10373
imp 10247 10374
imp 7605 10375
all 10376
all 10377
all 10378
all 10379
all 10380
all 10381
imp 1723 7925
imp 10383 4
imp 10384 4
all 10385
imp 10386 4
imp 10387 4
all 10388
imp 10389 4
imp 10390 330
imp 10391 4
imp 10392 4
imp 70 10393
imp 10394 4
imp 10395 4
all 10396
imp 10397 4
imp 10398 4
all 10399
imp 10400 4
imp 1070 10401
all 10402
imp 10403 4
imp 1066 10404
imp 10405 4
imp 10406 4
imp 26 10407
imp 10408 4
imp 10409 4
all 10410
imp 10411 4
imp 10412 4
all 10413
imp 10414 4
imp 10415 330
imp 10416 4
imp 10417 4
imp 70 10418
imp 10419 4
imp 10420 4
all 10421
imp 10422 4
imp 10423 4
all 10424
imp 10425 4
imp 1049 10426
all 10427
imp 10428 4
imp 1045 10429
imp 10430 4
imp 10431 4
imp 26 10432
imp 10433 4
imp 10434 4
all 10435
imp 10436 4
imp 10437 4
all 10438
imp 10439 4
imp 1723 7993
imp 10441 4
imp 10442 4
all 10443
imp 10444 4
imp 10445 4
all 10446
imp 10447 4
imp 10448 330
imp 10449 4
imp 10450 4
imp 70 10451
imp 10452 4
imp 10453 4
all 10454
imp 10455 4
imp 10456 4
all 10457
imp 10458 4
imp 1070 10459
all 10460
imp 10461 4
imp 1066 10462
imp 10463 4
imp 10464 4
imp 26 10465
imp 10466 4
imp 10467 4
all 10468
imp 10469 4
imp 10470 4
all 10471
imp 10472 4
imp 10473 330
imp 10474 4
imp 10475 4
imp 70 10476
imp 10477 4
imp 10478 4
all 10479
imp 10480 4
imp 10481 4
all 10482
imp 10483 4
imp 1049 10484
all 10485
imp 10486 4
imp 1243 10487
imp 10488 4
imp 10489 4
imp 26 10490
imp 10491 4
imp 10492 4
all 10493
imp 10494 4
imp 10495 4
all 10496
imp 10497 4
imp 1850 5711
imp 10499 4
imp 10500 4
all 10501
imp 10502 4
imp 10503 4
all 10504
imp 10505 4
imp 10506 330
imp 10507 4
imp 10508 4
imp 70 10509
imp 10510 4
imp 10511 4
all 10512
imp 10513 4
imp 10514 4
all 10515
imp 10516 4
imp 1049 10517
all 10518
imp 10519 4
imp 1328 10520
imp 10521 4
imp 10522 4
imp 26 10523
imp 10524 4
imp 10525 4
all 10526
imp 10527 4
imp 10528 4
all 10529
imp 10530 4
imp 1850 8094
imp 10532 4
imp 10533 4
all 10534
imp 10535 4
imp 10536 4
all 10537
imp 10538 4
imp 10539 330
imp 10540 4
imp 10541 4
imp 70 10542
imp 10543 4
imp 10544 4
all 10545
imp 10546 4
imp 10547 4
all 10548
imp 10549 4
imp 1049 10550
all 10551
imp 10552 4
imp 1495 10553
imp 10554 4
imp 10555 4
imp 26 10556
imp 10557 4
imp 10558 4
all 10559
imp 10560 4
imp 10561 4
all 10562
imp 10563 4
imp 10564 1950
imp 10531 10565
imp 10498 10566
imp 10440 10567
imp 7907 10568
all 10569
all 10570
all 10571
all 10572
all 10573
all 10574
all 10575
imp 1723 8207
imp 10577 4
imp 10578 4
all 10579
imp 10580 4
imp 10581 4
all 10582
imp 10583 4
imp 10584 330
imp 10585 4
imp 10586 4
imp 70 10587
imp 10588 4
imp 10589 4
all 10590
imp 10591 4
imp 10592 4
all 10593
imp 10594 4
imp 1070 10595
all 10596
imp 10597 4
imp 1066 10598
imp 10599 4
imp 10600 4
imp 26 10601
imp 10602 4
imp 10603 4
all 10604
imp 10605 4
imp 10606 4
all 10607
imp 10608 4
imp 10609 330
imp 10610 4
imp 10611 4
imp 70 10612
imp 10613 4
imp 10614 4
all 10615
imp 10616 4
imp 10617 4
all 10618
imp 10619 4
imp 1049 10620
all 10621
imp 10622 4
imp 1045 10623
imp 10624 4
imp 10625 4
imp 26 10626
imp 10627 4
imp 10628 4
all 10629
imp 10630 4
imp 10631 4
all 10632
imp 10633 4
imp 1850 6230
imp 10635 4
imp 10636 4
all 10637
imp 10638 4
imp 10639 4
all 10640
imp 10641 4
imp 10642 330
imp 10643 4
imp 10644 4
imp 70 10645
imp 10646 4
imp 10647 4
all 10648
imp 10649 4
imp 10650 4
all 10651
imp 10652 4
imp 1049 10653
all 10654
imp 10655 4
imp 1328 10656
imp 10657 4
imp 10658 4
imp 26 10659
imp 10660 4
imp 10661 4
all 10662
imp 10663 4
imp 10664 4
all 10665
imp 10666 4
imp 10667 1951
imp 1839 10668
imp 10634 10669
imp 8189 10670
all 10671
all 10672
all 10673
all 10674
all 10675
all 10676
all 10677
all 10678
imp 1723 8365
imp 10680 4
imp 10681 4
all 10682
imp 10683 4
imp 10684 4
all 10685
imp 10686 4
imp 10687 330
imp 10688 4
imp 10689 4
imp 70 10690
imp 10691 4
imp 10692 4
all 10693
imp 10694 4
imp 10695 4
all 10696
imp 10697 4
imp 1070 10698
all 10699
imp 10700 4
imp 1066 10701
imp 10702 4
imp 10703 4
imp 26 10704
imp 10705 4
imp 10706 4
all 10707
imp 10708 4
imp 10709 4
all 10710
imp 10711 4
imp 10712 330
imp 10713 4
imp 10714 4
imp 70 10715
imp 10716 4
imp 10717 4
all 10718
imp 10719 4
imp 10720 4
all 10721
imp 10722 4
imp 1049 10723
all 10724
imp 10725 4
imp 1045 10726
imp 10727 4
imp 10728 4
imp 26 10729
imp 10730 4
imp 10731 4
all 10732
imp 10733 4
imp 10734 4
all 10735
imp 10736 4
imp 1850 8433
imp 10738 4
imp 10739 4
all 10740
imp 10741 4
imp 10742 4
all 10743
imp 10744 4
imp 10745 330
imp 10746 4
imp 10747 4
imp 70 10748
imp 10749 4
imp 10750 4
all 10751
imp 10752 4
imp 10753 4
all 10754
imp 10755 4
imp 1049 10756
all 10757
imp 10758 4
imp 1328 10759
imp 10760 4
imp 10761 4
imp 26 10762
imp 10763 4
imp 10764 4
all 10765
imp 10766 4
imp 10767 4
all 10768
imp 10769 4
imp 10770 1951
imp 1839 10771
imp 10737 10772
imp 8355 10773
all 10774
all 10775
all 10776
all 10777
all 10778
all 10779
all 10780
all 10781
all 10782
mp 1966 3169 3169
spec 1965 121 10784
spec 10783 402 10785
spec 10679 165 10786
spec 10576 1050 10787
spec 10382 194 10788
spec 10189 105 10789
spec 9945 0 10790
spec 9702 1 10791
spec 9447 72 10792
spec 9180 103 10793
spec 8914 30 10794
mp 4498 10795 3169
mp 8697 10796 3169
mp 3502 10797 3169
mp 8639 10798 3169
mp 8594 10799 3169
mp 8548 10800 3169
mp 4119 3169 10801
mp 4121 3169 3169
mp 3504 10803 3169
intro 10804
mp 4123 10802 10805
intro 10806
mp 4126 8498 10807
intro 10808
mp 4129 4130 10809
intro 10810
mp 4109 4110 10811
intro 10812
mp 4089 4090 10813
intro 10814
mp 4068 4069 10815
intro 10816
intro 10817
mp 3504 3169 3169
intro 10819
intro 10820
mp 3506 3169 10821
intro 10822
dne 10823
mp 3504 10818 10824
intro 10825
mp 3502 3169 3169
intro 10827
intro 10828
mp 3506 3169 10829
intro 10830
dne 10831
mp 3502 10826 10832
intro 10833
mp 3507 3169 3169
intro 10835
intro 10836
mp 3509 3169 10837
intro 10838
dne 10839
mp 3507 10834 10840
intro 10841
mp 3419 3169 3169
intro 10843
intro 10844
mp 3509 3169 10845
intro 10846
dne 10847
mp 3419 10842 10848
intro 10849
mp 3510 10850 3169
mp 4047 3169 10851
intro 10852
gen 10853
mp 3512 3169 10854
intro 10855
dne 10856
mp 4013 3169 10857
intro 10858
gen 10859
mp 3515 3979 10860
intro 10861
dne 10862
intro 10863
mp 2227 3169 3169
intro 10865
intro 10866
mp 2229 3169 10867
intro 10868
dne 10869
mp 2227 10864 10870
intro 10871
mp 2225 3169 3169
intro 10873
intro 10874
mp 2229 3169 10875
intro 10876
dne 10877
mp 2225 10872 10878
intro 10879
mp 2230 3169 3169
intro 10881
intro 10882
mp 2232 3169 10883
intro 10884
dne 10885
mp 2230 10880 10886
intro 10887
mp 2154 3169 3169
intro 10889
intro 10890
mp 2232 3169 10891
intro 10892
dne 10893
mp 2154 10888 10894
intro 10895
mp 2233 10896 3169
mp 3246 3169 10897
intro 10898
gen 10899
mp 2235 3169 10900
intro 10901
dne 10902
mp 3211 3169 10903
intro 10904
gen 10905
mp 2238 3176 10906
intro 10907
dne 10908
intro 10909
intro 10910
intro 10911
intro 10912
intro 10913
intro 10914
intro 10915
intro 10916
intro 10917
intro 10918
gen 10919
gen 10920
gen 10921
gen 10922
gen 10923
gen 10924
gen 10925
gen 10926
gen 10927
gen 10928
gen 10929
gen 10930
gen 10931
gen 10932
intro 10933
intro 10934
intro 10935
intro 10936
intro 3169
mp 1967 10937 10938
intro 10939
mp 1710 10940 10938
intro 10941
mp 816 10942 10938"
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
