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
v n11
s 66
+ 67 2
v n6
= 68 69
imp 70 8
all 71
imp 72 8
= 2 0
imp 73 74
+ 69 2
= 76 66
imp 77 8
all 78
imp 79 8
v n9
+ 81 22
v n14
= 82 83
s 1
+ 85 2
= 86 6
imp 87 8
all 88
imp 89 8
+ 13 1
= 12 91
imp 92 8
all 93
imp 94 8
imp 95 8
imp 90 96
imp 97 8
v n19
= 50 99
imp 100 8
all 101
imp 102 8
* 49 22
s 104
= 43 105
imp 106 8
all 107
imp 108 8
* 2 105
+ 110 4
= 25 111
imp 112 8
all 113
imp 114 8
imp 115 8
imp 109 116
imp 117 8
* 49 4
s 119
+ 120 2
s 49
* 122 22
s 123
= 121 124
imp 125 8
all 126
imp 127 8
* 2 124
+ 129 119
= 25 130
imp 131 8
all 132
imp 133 8
imp 134 8
imp 128 135
imp 136 8
imp 118 137
imp 103 138
all 139
all 140
s 44
+ 142 2
v n17
s 144
* 145 4
s 146
= 143 147
imp 148 8
all 149
imp 150 8
* 2 147
+ 152 44
= 12 153
imp 154 8
all 155
imp 156 8
imp 157 8
imp 151 158
imp 159 8
imp 160 8
imp 141 161
imp 162 8
imp 163 8
imp 98 164
imp 165 8
imp 166 8
all 167
imp 168 8
imp 169 8
all 170
imp 171 8
= 50 83
imp 173 8
all 174
imp 175 8
imp 176 138
all 177
all 178
+ 26 2
v n12
s 181
* 182 4
s 183
= 180 184
imp 185 8
all 186
imp 187 8
* 2 184
+ 189 25
= 12 190
imp 191 8
all 192
imp 193 8
imp 194 8
imp 188 195
imp 196 8
imp 197 8
imp 179 198
imp 199 8
imp 200 8
imp 98 201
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
imp 214 138
all 215
all 216
s 69
* 218 4
s 219
= 24 220
imp 221 8
all 222
imp 223 8
* 2 220
+ 225 22
= 12 226
imp 227 8
all 228
imp 229 8
imp 230 8
imp 224 231
imp 232 8
imp 233 8
imp 217 234
imp 235 8
imp 236 8
imp 98 237
imp 238 8
imp 239 8
all 240
imp 241 8
imp 242 8
all 243
imp 244 8
* 4 2
* 246 25
= 247 12
imp 248 8
imp 245 249
imp 250 8
imp 251 8
imp 209 252
imp 253 8
imp 254 8
imp 172 255
imp 256 8
imp 257 8
imp 84 258
imp 259 8
imp 260 8
all 261
imp 262 8
imp 263 8
all 264
imp 265 8
imp 266 8
all 267
imp 268 8
imp 269 8
all 270
imp 271 8
imp 80 272
imp 273 8
imp 75 274
imp 275 8
+ 2 2
= 69 277
imp 278 8
all 279
imp 280 8
= 12 2
imp 281 282
imp 281 8
= 12 0
imp 284 285
imp 286 8
imp 283 287
imp 288 8
imp 289 8
imp 276 290
imp 291 8
imp 292 8
all 293
imp 294 8
* 142 66
s 296
= 43 297
imp 298 8
all 299
imp 300 8
* 2 297
+ 302 4
= 181 303
imp 304 8
all 305
imp 306 8
imp 307 8
imp 301 308
imp 309 8
= 12 246
imp 311 8
imp 310 312
imp 313 8
imp 314 8
imp 295 315
imp 316 8
imp 317 8
all 318
imp 319 8
imp 320 8
all 321
imp 322 8
+ 12 4
s 324
+ 325 2
s 23
* 327 25
s 328
= 326 329
imp 330 8
all 331
imp 332 8
* 2 329
+ 334 324
= 44 335
imp 336 8
all 337
imp 338 8
imp 339 8
imp 333 340
imp 341 8
imp 342 8
imp 323 343
imp 344 8
imp 345 8
imp 65 346
imp 347 8
imp 348 8
all 349
imp 350 8
imp 351 8
all 352
imp 353 8
imp 48 354
all 355
imp 356 8
imp 41 357
imp 358 8
imp 359 8
imp 21 360
imp 361 8
imp 362 8
all 363
imp 364 8
imp 365 8
all 366
imp 367 8
imp 368 8
all 369
imp 370 8
all 371
all 372
all 373
all 374
imp 284 282
imp 281 285
imp 377 8
imp 376 378
imp 379 8
imp 380 8
imp 276 381
imp 382 8
imp 383 8
all 384
imp 385 8
imp 386 315
imp 387 8
imp 388 8
all 389
imp 390 8
imp 391 8
all 392
imp 393 8
imp 394 343
imp 395 8
imp 396 8
imp 65 397
imp 398 8
imp 399 8
all 400
imp 401 8
imp 402 8
all 403
imp 404 8
imp 48 405
all 406
imp 407 8
imp 41 408
imp 409 8
imp 410 8
imp 21 411
imp 412 8
imp 413 8
all 414
imp 415 8
imp 416 8
all 417
imp 418 8
imp 419 8
all 420
imp 421 8
all 422
all 423
all 424
all 425
+ 25 2
= 427 210
imp 428 8
all 429
imp 430 8
v n10
= 50 432
imp 433 8
all 434
imp 435 8
* 49 210
s 437
= 43 438
imp 439 8
all 440
imp 441 8
* 2 438
+ 443 4
= 81 444
imp 445 8
all 446
imp 447 8
imp 448 8
imp 442 449
imp 450 8
v n15
* 26 452
s 453
= 50 454
imp 455 8
all 456
imp 457 8
v n16
* 2 454
+ 460 12
= 459 461
imp 462 8
all 463
imp 464 8
imp 465 8
imp 458 466
imp 467 8
v n13
* 26 469
s 470
= 43 471
imp 472 8
all 473
imp 474 8
* 2 471
+ 476 4
= 83 477
imp 478 8
all 479
imp 480 8
imp 481 8
imp 475 482
imp 483 8
= 25 277
imp 485 8
all 486
imp 487 8
= 12 4
imp 488 489
imp 488 8
imp 491 282
imp 492 8
imp 490 493
imp 494 8
imp 495 8
imp 484 496
imp 497 8
imp 498 8
imp 468 499
imp 500 8
imp 501 8
all 502
imp 503 8
imp 504 8
all 505
imp 506 8
imp 451 507
imp 436 508
all 509
all 510
= 143 220
imp 512 8
all 513
imp 514 8
+ 225 44
= 12 516
imp 517 8
all 518
imp 519 8
imp 520 8
imp 515 521
imp 522 8
v n7
= 43 524
imp 525 8
all 526
imp 527 8
* 142 469
s 529
= 50 530
imp 531 8
all 532
imp 533 8
* 2 530
+ 535 12
= 83 536
imp 537 8
all 538
imp 539 8
imp 540 8
imp 534 541
imp 542 8
+ 182 2
= 544 44
imp 545 8
all 546
imp 547 8
imp 548 74
+ 44 2
= 550 181
imp 551 8
all 552
imp 553 8
+ 210 22
= 555 452
v n20
= 50 557
imp 558 8
all 559
imp 560 8
imp 561 138
all 562
all 563
v n18
s 565
* 566 4
s 567
= 143 568
imp 569 8
all 570
imp 571 8
* 2 568
+ 573 44
= 12 574
imp 575 8
all 576
imp 577 8
imp 578 8
imp 572 579
imp 580 8
imp 581 8
imp 564 582
imp 583 8
imp 584 8
imp 98 585
imp 586 8
imp 587 8
all 588
imp 589 8
imp 590 8
all 591
imp 592 8
= 50 469
imp 594 8
all 595
imp 596 8
imp 597 138
all 598
all 599
* 67 4
s 601
= 180 602
imp 603 8
all 604
imp 605 8
* 2 602
+ 607 25
= 12 608
imp 609 8
all 610
imp 611 8
imp 612 8
imp 606 613
imp 614 8
imp 615 8
imp 600 616
imp 617 8
imp 618 8
imp 98 619
imp 620 8
imp 621 8
all 622
imp 623 8
imp 624 8
all 625
imp 626 8
imp 627 252
imp 628 8
imp 629 8
imp 593 630
imp 631 8
imp 632 8
imp 556 633
imp 634 8
imp 635 8
all 636
imp 637 8
imp 638 8
all 639
imp 640 8
imp 641 8
all 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 554 647
imp 648 8
imp 549 649
imp 650 8
imp 651 312
imp 652 8
imp 653 8
imp 543 654
imp 655 8
imp 656 8
all 657
imp 658 8
imp 659 8
all 660
imp 661 8
imp 662 343
imp 663 8
imp 664 8
imp 65 665
imp 666 8
imp 667 8
all 668
imp 669 8
imp 670 8
all 671
imp 672 8
imp 528 673
all 674
imp 675 8
imp 523 676
imp 677 8
imp 678 8
imp 21 679
imp 680 8
imp 681 8
all 682
imp 683 8
imp 684 8
all 685
imp 686 8
= 180 220
imp 688 8
all 689
imp 690 8
+ 225 25
= 12 692
imp 693 8
all 694
imp 695 8
imp 696 8
imp 691 697
imp 698 8
s 469
+ 700 2
= 701 69
imp 702 8
all 703
imp 704 8
imp 705 74
= 76 469
imp 707 8
all 708
imp 709 8
= 82 459
v n21
= 50 712
imp 713 8
all 714
imp 715 8
imp 716 138
all 717
all 718
s 99
* 720 4
s 721
= 143 722
imp 723 8
all 724
imp 725 8
* 2 722
+ 727 44
= 12 728
imp 729 8
all 730
imp 731 8
imp 732 8
imp 726 733
imp 734 8
imp 735 8
imp 719 736
imp 737 8
imp 738 8
imp 98 739
imp 740 8
imp 741 8
all 742
imp 743 8
imp 744 8
all 745
imp 746 8
imp 747 255
imp 748 8
imp 749 8
imp 711 750
imp 751 8
imp 752 8
all 753
imp 754 8
imp 755 8
all 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 8
all 762
imp 763 8
imp 710 764
imp 765 8
imp 706 766
imp 767 8
imp 768 290
imp 769 8
imp 770 8
all 771
imp 772 8
* 142 565
s 774
= 43 775
imp 776 8
all 777
imp 778 8
* 2 775
+ 780 4
= 99 781
imp 782 8
all 783
imp 784 8
imp 785 8
imp 779 786
imp 787 8
imp 788 312
imp 789 8
imp 790 8
imp 773 791
imp 792 8
imp 793 8
all 794
imp 795 8
imp 796 8
all 797
imp 798 8
imp 799 343
imp 800 8
imp 801 8
imp 65 802
imp 803 8
imp 804 8
all 805
imp 806 8
imp 807 8
all 808
imp 809 8
imp 528 810
all 811
imp 812 8
imp 699 813
imp 814 8
imp 815 8
imp 21 816
imp 817 8
imp 818 8
all 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 768 381
imp 825 8
imp 826 8
all 827
imp 828 8
* 142 459
s 830
= 43 831
imp 832 8
all 833
imp 834 8
* 2 831
+ 836 4
= 144 837
imp 838 8
all 839
imp 840 8
imp 841 8
imp 835 842
imp 843 8
imp 844 312
imp 845 8
imp 846 8
imp 829 847
imp 848 8
imp 849 8
all 850
imp 851 8
imp 852 8
all 853
imp 854 8
imp 855 343
imp 856 8
imp 857 8
imp 65 858
imp 859 8
imp 860 8
all 861
imp 862 8
imp 863 8
all 864
imp 865 8
imp 528 866
all 867
imp 868 8
imp 233 869
imp 870 8
imp 871 8
imp 21 872
imp 873 8
imp 874 8
all 875
imp 876 8
imp 877 8
all 878
imp 879 8
+ 4 2
= 12 881
imp 880 882
imp 824 883
imp 687 884
imp 511 885
imp 431 886
all 887
all 888
all 889
all 890
all 891
all 892
all 893
all 894
all 895
all 896
all 897
all 898
= 86 69
imp 900 8
all 901
imp 902 8
+ 22 2
= 904 81
imp 905 8
all 906
imp 907 8
* 142 4
s 909
= 180 910
imp 911 8
all 912
imp 913 8
* 2 910
+ 915 25
= 12 916
imp 917 8
all 918
imp 919 8
imp 920 8
imp 914 921
imp 922 8
= 43 69
imp 924 8
all 925
imp 926 8
* 142 99
s 928
= 50 929
imp 930 8
all 931
imp 932 8
* 2 929
+ 934 12
= 557 935
imp 936 8
all 937
imp 938 8
imp 939 8
imp 933 940
imp 941 8
s 432
+ 943 2
= 944 44
imp 945 8
all 946
imp 947 8
imp 948 74
= 550 432
imp 950 8
all 951
imp 952 8
= 555 469
= 50 565
imp 955 8
all 956
imp 957 8
imp 958 138
all 959
all 960
s 459
* 962 4
s 963
= 143 964
imp 965 8
all 966
imp 967 8
* 2 964
+ 969 44
= 12 970
imp 971 8
all 972
imp 973 8
imp 974 8
imp 968 975
imp 976 8
imp 977 8
imp 961 978
imp 979 8
imp 980 8
imp 98 981
imp 982 8
imp 983 8
all 984
imp 985 8
imp 986 8
all 987
imp 988 8
imp 989 630
imp 990 8
imp 991 8
imp 954 992
imp 993 8
imp 994 8
all 995
imp 996 8
imp 997 8
all 998
imp 999 8
imp 1000 8
all 1001
imp 1002 8
imp 1003 8
all 1004
imp 1005 8
imp 953 1006
imp 1007 8
imp 949 1008
imp 1009 8
imp 1010 312
imp 1011 8
imp 1012 8
imp 942 1013
imp 1014 8
imp 1015 8
all 1016
imp 1017 8
imp 1018 8
all 1019
imp 1020 8
imp 1021 343
imp 1022 8
imp 1023 8
imp 65 1024
imp 1025 8
imp 1026 8
all 1027
imp 1028 8
imp 1029 8
all 1030
imp 1031 8
imp 927 1032
all 1033
imp 1034 8
imp 923 1035
imp 1036 8
imp 1037 8
imp 21 1038
imp 1039 8
imp 1040 8
all 1041
imp 1042 8
imp 1043 8
all 1044
imp 1045 8
= 24 910
imp 1047 8
all 1048
imp 1049 8
+ 915 22
= 12 1051
imp 1052 8
all 1053
imp 1054 8
imp 1055 8
imp 1050 1056
imp 1057 8
* 142 144
s 1059
= 50 1060
imp 1061 8
all 1062
imp 1063 8
* 2 1060
+ 1065 12
= 565 1066
imp 1067 8
all 1068
imp 1069 8
imp 1070 8
imp 1064 1071
imp 1072 8
imp 1073 1013
imp 1074 8
imp 1075 8
all 1076
imp 1077 8
imp 1078 8
all 1079
imp 1080 8
imp 1081 343
imp 1082 8
imp 1083 8
imp 65 1084
imp 1085 8
imp 1086 8
all 1087
imp 1088 8
imp 1089 8
all 1090
imp 1091 8
imp 927 1092
all 1093
imp 1094 8
imp 1058 1095
imp 1096 8
imp 1097 8
imp 21 1098
imp 1099 8
imp 1100 8
all 1101
imp 1102 8
imp 1103 8
all 1104
imp 1105 8
* 12 524
+ 2 1107
= 4 1108
imp 1106 1109
imp 1046 1110
imp 908 1111
all 1112
all 1113
all 1114
+ 218 2
s 210
* 1117 4
s 1118
= 1116 1119
imp 1120 8
all 1121
imp 1122 8
* 2 1119
+ 1124 69
= 12 1125
imp 1126 8
all 1127
imp 1128 8
imp 1129 8
imp 1123 1130
imp 1131 8
= 43 81
imp 1133 8
all 1134
imp 1135 8
s 83
+ 1137 2
= 1138 69
imp 1139 8
all 1140
imp 1141 8
imp 1142 74
= 76 83
imp 1144 8
all 1145
imp 1146 8
= 82 144
v n22
= 50 1149
imp 1150 8
all 1151
imp 1152 8
imp 1153 138
all 1154
all 1155
s 557
* 1157 4
s 1158
= 143 1159
imp 1160 8
all 1161
imp 1162 8
* 2 1159
+ 1164 44
= 12 1165
imp 1166 8
all 1167
imp 1168 8
imp 1169 8
imp 1163 1170
imp 1171 8
imp 1172 8
imp 1156 1173
imp 1174 8
imp 1175 8
imp 98 1176
imp 1177 8
imp 1178 8
all 1179
imp 1180 8
imp 1181 8
all 1182
imp 1183 8
imp 1184 255
imp 1185 8
imp 1186 8
imp 1148 1187
imp 1188 8
imp 1189 8
all 1190
imp 1191 8
imp 1192 8
all 1193
imp 1194 8
imp 1195 8
all 1196
imp 1197 8
imp 1198 8
all 1199
imp 1200 8
imp 1147 1201
imp 1202 8
imp 1143 1203
imp 1204 8
imp 1205 290
imp 1206 8
imp 1207 8
all 1208
imp 1209 8
imp 1210 847
imp 1211 8
imp 1212 8
all 1213
imp 1214 8
imp 1215 8
all 1216
imp 1217 8
imp 1218 343
imp 1219 8
imp 1220 8
imp 65 1221
imp 1222 8
imp 1223 8
all 1224
imp 1225 8
imp 1226 8
all 1227
imp 1228 8
imp 1136 1229
all 1230
imp 1231 8
imp 1132 1232
imp 1233 8
imp 1234 8
imp 21 1235
imp 1236 8
imp 1237 8
all 1238
imp 1239 8
imp 1240 8
all 1241
imp 1242 8
= 143 1119
imp 1244 8
all 1245
imp 1246 8
+ 1124 44
= 12 1248
imp 1249 8
all 1250
imp 1251 8
imp 1252 8
imp 1247 1253
imp 1254 8
imp 1205 381
imp 1256 8
imp 1257 8
all 1258
imp 1259 8
imp 1260 847
imp 1261 8
imp 1262 8
all 1263
imp 1264 8
imp 1265 8
all 1266
imp 1267 8
imp 1268 343
imp 1269 8
imp 1270 8
imp 65 1271
imp 1272 8
imp 1273 8
all 1274
imp 1275 8
imp 1276 8
all 1277
imp 1278 8
imp 1136 1279
all 1280
imp 1281 8
imp 1255 1282
imp 1283 8
imp 1284 8
imp 21 1285
imp 1286 8
imp 1287 8
all 1288
imp 1289 8
imp 1290 8
all 1291
imp 1292 8
= 180 1119
imp 1294 8
all 1295
imp 1296 8
+ 1124 25
= 12 1298
imp 1299 8
all 1300
imp 1301 8
imp 1302 8
imp 1297 1303
imp 1304 8
* 142 83
s 1306
= 43 1307
imp 1308 8
all 1309
imp 1310 8
* 2 1307
+ 1312 4
= 452 1313
imp 1314 8
all 1315
imp 1316 8
imp 1317 8
imp 1311 1318
imp 1319 8
imp 1320 312
imp 1321 8
imp 1322 8
imp 1210 1323
imp 1324 8
imp 1325 8
all 1326
imp 1327 8
imp 1328 8
all 1329
imp 1330 8
imp 1331 343
imp 1332 8
imp 1333 8
imp 65 1334
imp 1335 8
imp 1336 8
all 1337
imp 1338 8
imp 1339 8
all 1340
imp 1341 8
imp 1136 1342
all 1343
imp 1344 8
imp 1305 1345
imp 1346 8
imp 1347 8
imp 21 1348
imp 1349 8
imp 1350 8
all 1351
imp 1352 8
imp 1353 8
all 1354
imp 1355 8
= 24 1119
imp 1357 8
all 1358
imp 1359 8
+ 1124 22
= 12 1361
imp 1362 8
all 1363
imp 1364 8
imp 1365 8
imp 1360 1366
imp 1367 8
imp 1260 1323
imp 1369 8
imp 1370 8
all 1371
imp 1372 8
imp 1373 8
all 1374
imp 1375 8
imp 1376 343
imp 1377 8
imp 1378 8
imp 65 1379
imp 1380 8
imp 1381 8
all 1382
imp 1383 8
imp 1384 8
all 1385
imp 1386 8
imp 1136 1387
all 1388
imp 1389 8
imp 1368 1390
imp 1391 8
imp 1392 8
imp 21 1393
imp 1394 8
imp 1395 8
all 1396
imp 1397 8
imp 1398 8
all 1399
imp 1400 8
+ 4 12
= 904 1402
imp 1401 1403
imp 1356 1404
imp 1293 1405
imp 1243 1406
imp 1115 1407
imp 284 1408
imp 903 1409
all 1410
all 1411
all 1412
all 1413
all 1414
all 1415
all 1416
all 1417
all 1418
all 1419
imp 281 1408
imp 903 1421
all 1422
all 1423
all 1424
all 1425
all 1426
all 1427
all 1428
all 1429
all 1430
all 1431
= 904 181
imp 1433 8
all 1434
imp 1435 8
* 142 1149
s 1437
= 50 1438
imp 1439 8
all 1440
imp 1441 8
v n23
* 2 1438
+ 1444 12
= 1443 1445
imp 1446 8
all 1447
imp 1448 8
imp 1449 8
imp 1442 1450
imp 1451 8
imp 1452 1013
imp 1453 8
imp 1454 8
all 1455
imp 1456 8
imp 1457 8
all 1458
imp 1459 8
imp 1460 343
imp 1461 8
imp 1462 8
imp 65 1463
imp 1464 8
imp 1465 8
all 1466
imp 1467 8
imp 1468 8
all 1469
imp 1470 8
imp 927 1471
all 1472
imp 1473 8
imp 923 1474
imp 1475 8
imp 1476 8
imp 21 1477
imp 1478 8
imp 1479 8
all 1480
imp 1481 8
imp 1482 8
all 1483
imp 1484 8
* 142 557
s 1486
= 50 1487
imp 1488 8
all 1489
imp 1490 8
* 2 1487
+ 1492 12
= 712 1493
imp 1494 8
all 1495
imp 1496 8
imp 1497 8
imp 1491 1498
imp 1499 8
imp 1500 1013
imp 1501 8
imp 1502 8
all 1503
imp 1504 8
imp 1505 8
all 1506
imp 1507 8
imp 1508 343
imp 1509 8
imp 1510 8
imp 65 1511
imp 1512 8
imp 1513 8
all 1514
imp 1515 8
imp 1516 8
all 1517
imp 1518 8
imp 927 1519
all 1520
imp 1521 8
imp 1058 1522
imp 1523 8
imp 1524 8
imp 21 1525
imp 1526 8
imp 1527 8
all 1528
imp 1529 8
imp 1530 8
all 1531
imp 1532 8
* 12 432
+ 2 1534
= 4 1535
imp 1533 1536
imp 1485 1537
imp 1436 1538
all 1539
all 1540
all 1541
= 50 66
imp 1543 8
all 1544
imp 1545 8
* 26 459
s 1547
= 50 1548
imp 1549 8
all 1550
imp 1551 8
* 2 1548
+ 1553 12
= 144 1554
imp 1555 8
all 1556
imp 1557 8
imp 1558 8
imp 1552 1559
imp 1560 8
* 26 83
s 1562
= 43 1563
imp 1564 8
all 1565
imp 1566 8
* 2 1563
+ 1568 4
= 452 1569
imp 1570 8
all 1571
imp 1572 8
imp 1573 8
imp 1567 1574
imp 1575 8
imp 1576 496
imp 1577 8
imp 1578 8
imp 1561 1579
imp 1580 8
imp 1581 8
all 1582
imp 1583 8
imp 1584 8
all 1585
imp 1586 8
imp 451 1587
imp 1546 1588
all 1589
all 1590
* 49 69
s 1592
= 43 1593
imp 1594 8
all 1595
imp 1596 8
* 2 1593
+ 1598 4
= 524 1599
imp 1600 8
all 1601
imp 1602 8
imp 1603 8
imp 1597 1604
imp 1605 8
= 50 1563
imp 1607 8
all 1608
imp 1609 8
+ 1568 12
= 452 1611
imp 1612 8
all 1613
imp 1614 8
imp 1615 8
imp 1610 1616
imp 1617 8
= 43 1548
imp 1619 8
all 1620
imp 1621 8
+ 1553 4
= 144 1623
imp 1624 8
all 1625
imp 1626 8
imp 1627 8
imp 1622 1628
imp 1629 8
imp 1630 496
imp 1631 8
imp 1632 8
imp 1618 1633
imp 1634 8
imp 1635 8
all 1636
imp 1637 8
imp 1638 8
all 1639
imp 1640 8
imp 1606 1641
imp 1546 1642
all 1643
all 1644
= 86 22
imp 1646 8
all 1647
imp 1648 8
imp 543 1013
imp 1650 8
imp 1651 8
all 1652
imp 1653 8
imp 1654 8
all 1655
imp 1656 8
imp 1657 343
imp 1658 8
imp 1659 8
imp 65 1660
imp 1661 8
imp 1662 8
all 1663
imp 1664 8
imp 1665 8
all 1666
imp 1667 8
imp 927 1668
all 1669
imp 1670 8
imp 923 1671
imp 1672 8
imp 1673 8
imp 21 1674
imp 1675 8
imp 1676 8
all 1677
imp 1678 8
imp 1679 8
all 1680
imp 1681 8
= 50 297
imp 1683 8
all 1684
imp 1685 8
+ 302 12
= 181 1687
imp 1688 8
all 1689
imp 1690 8
imp 1691 8
imp 1686 1692
imp 1693 8
imp 1694 1013
imp 1695 8
imp 1696 8
all 1697
imp 1698 8
imp 1699 8
all 1700
imp 1701 8
imp 1702 343
imp 1703 8
imp 1704 8
imp 65 1705
imp 1706 8
imp 1707 8
all 1708
imp 1709 8
imp 1710 8
all 1711
imp 1712 8
imp 927 1713
all 1714
imp 1715 8
imp 1058 1716
imp 1717 8
imp 1718 8
imp 21 1719
imp 1720 8
imp 1721 8
all 1722
imp 1723 8
imp 1724 8
all 1725
imp 1726 8
= 4 2
imp 1727 1728
imp 1682 1729
imp 908 1730
imp 1649 1731
imp 1645 1732
imp 1591 1733
imp 1542 1734
all 1735
all 1736
all 1737
all 1738
all 1739
all 1740
all 1741
all 1742
all 1743
all 1744
all 1745
all 1746
all 1747
imp 1432 1748
imp 1420 1749
imp 899 1750
imp 426 1751
imp 375 1752"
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
* 0 1
= 36 0
all 37
s 0
* 1 39
= 40 1
all 41
* 39 1
= 43 1
all 44
* 6 1
* 5 1
+ 47 1
= 46 48
all 49
all 50
* 1 5
= 47 52
all 53
all 54
* 17 8
* 17 5
* 17 1
+ 57 58
= 56 59
all 60
all 61
all 62
* 18 1
+ 58 47
= 64 65
all 66
all 67
all 68
* 57 1
* 17 47
= 70 71
all 72
all 73
all 74
v n3
+ 76 1
= 77 17
bot
imp 78 79
all 80
imp 81 79
= 25 5
imp 83 79
all 84
imp 85 79
= 77 5
imp 87 79
all 88
imp 89 79
imp 86 90
imp 82 91
all 92
all 93
all 94
+ 39 1
* 39 5
s 97
= 96 98
imp 99 79
all 100
imp 101 79
* 1 98
+ 103 0
= 17 104
imp 105 79
all 106
imp 107 79
imp 108 79
imp 102 109
imp 110 79
s 76
+ 112 1
v n4
s 114
* 115 5
s 116
= 113 117
imp 118 79
all 119
imp 120 79
* 1 117
+ 122 76
= 17 123
imp 124 79
all 125
imp 126 79
imp 127 79
imp 121 128
imp 129 79
v n5
= 7 131
imp 132 79
all 133
imp 134 79
s 17
+ 136 1
* 112 114
s 138
= 137 139
imp 140 79
all 141
imp 142 79
* 1 139
+ 144 17
= 131 145
imp 146 79
all 147
imp 148 79
imp 149 79
imp 143 150
imp 151 79
v n11
s 153
+ 154 1
v n6
= 155 156
imp 157 79
all 158
imp 159 79
= 1 0
imp 160 161
+ 156 1
= 163 153
imp 164 79
all 165
imp 166 79
v n9
+ 168 76
v n14
= 169 170
s 39
+ 172 1
= 173 98
imp 174 79
all 175
imp 176 79
+ 103 39
= 17 178
imp 179 79
all 180
imp 181 79
imp 182 79
imp 177 183
imp 184 79
v n19
= 137 186
imp 187 79
all 188
imp 189 79
* 136 76
s 191
= 7 192
imp 193 79
all 194
imp 195 79
* 1 192
+ 197 5
= 114 198
imp 199 79
all 200
imp 201 79
imp 202 79
imp 196 203
imp 204 79
* 136 5
s 206
+ 207 1
s 136
* 209 76
s 210
= 208 211
imp 212 79
all 213
imp 214 79
* 1 211
+ 216 206
= 114 217
imp 218 79
all 219
imp 220 79
imp 221 79
imp 215 222
imp 223 79
imp 205 224
imp 190 225
all 226
all 227
s 131
+ 229 1
v n17
s 231
* 232 5
s 233
= 230 234
imp 235 79
all 236
imp 237 79
* 1 234
+ 239 131
= 17 240
imp 241 79
all 242
imp 243 79
imp 244 79
imp 238 245
imp 246 79
imp 247 79
imp 228 248
imp 249 79
imp 250 79
imp 185 251
imp 252 79
imp 253 79
all 254
imp 255 79
imp 256 79
all 257
imp 258 79
= 137 170
imp 260 79
all 261
imp 262 79
imp 263 225
all 264
all 265
+ 115 1
v n12
s 268
* 269 5
s 270
= 267 271
imp 272 79
all 273
imp 274 79
* 1 271
+ 276 114
= 17 277
imp 278 79
all 279
imp 280 79
imp 281 79
imp 275 282
imp 283 79
imp 284 79
imp 266 285
imp 286 79
imp 287 79
imp 185 288
imp 289 79
imp 290 79
all 291
imp 292 79
imp 293 79
all 294
imp 295 79
v n8
= 137 297
imp 298 79
all 299
imp 300 79
imp 301 225
all 302
all 303
s 156
* 305 5
s 306
= 113 307
imp 308 79
all 309
imp 310 79
* 1 307
+ 312 76
= 17 313
imp 314 79
all 315
imp 316 79
imp 317 79
imp 311 318
imp 319 79
imp 320 79
imp 304 321
imp 322 79
imp 323 79
imp 185 324
imp 325 79
imp 326 79
all 327
imp 328 79
imp 329 79
all 330
imp 331 79
* 47 114
= 333 17
imp 334 79
imp 332 335
imp 336 79
imp 337 79
imp 296 338
imp 339 79
imp 340 79
imp 259 341
imp 342 79
imp 343 79
imp 171 344
imp 345 79
imp 346 79
all 347
imp 348 79
imp 349 79
all 350
imp 351 79
imp 352 79
all 353
imp 354 79
imp 355 79
all 356
imp 357 79
imp 167 358
imp 359 79
imp 162 360
imp 361 79
+ 1 1
= 156 363
imp 364 79
all 365
imp 366 79
= 17 1
imp 367 368
imp 367 79
= 17 0
imp 370 371
imp 372 79
imp 369 373
imp 374 79
imp 375 79
imp 362 376
imp 377 79
imp 378 79
all 379
imp 380 79
* 229 153
s 382
= 7 383
imp 384 79
all 385
imp 386 79
* 1 383
+ 388 5
= 268 389
imp 390 79
all 391
imp 392 79
imp 393 79
imp 387 394
imp 395 79
= 17 47
imp 397 79
imp 396 398
imp 399 79
imp 400 79
imp 381 401
imp 402 79
imp 403 79
all 404
imp 405 79
imp 406 79
all 407
imp 408 79
s 18
+ 410 1
s 112
* 412 114
s 413
= 411 414
imp 415 79
all 416
imp 417 79
* 1 414
+ 419 18
= 131 420
imp 421 79
all 422
imp 423 79
imp 424 79
imp 418 425
imp 426 79
imp 427 79
imp 409 428
imp 429 79
imp 430 79
imp 152 431
imp 432 79
imp 433 79
all 434
imp 435 79
imp 436 79
all 437
imp 438 79
imp 135 439
all 440
imp 441 79
imp 130 442
imp 443 79
imp 444 79
imp 111 445
imp 446 79
imp 447 79
all 448
imp 449 79
imp 450 79
all 451
imp 452 79
imp 453 79
all 454
imp 455 79
all 456
all 457
all 458
all 459
imp 460 460
imp 370 368
imp 367 371
imp 463 79
imp 462 464
imp 465 79
imp 466 79
imp 362 467
imp 468 79
imp 469 79
all 470
imp 471 79
imp 472 401
imp 473 79
imp 474 79
all 475
imp 476 79
imp 477 79
all 478
imp 479 79
imp 480 428
imp 481 79
imp 482 79
imp 152 483
imp 484 79
imp 485 79
all 486
imp 487 79
imp 488 79
all 489
imp 490 79
imp 135 491
all 492
imp 493 79
imp 130 494
imp 495 79
imp 496 79
imp 111 497
imp 498 79
imp 499 79
all 500
imp 501 79
imp 502 79
all 503
imp 504 79
imp 505 79
all 506
imp 507 79
all 508
all 509
all 510
all 511
imp 512 512
+ 114 1
= 514 297
imp 515 79
all 516
imp 517 79
v n10
= 137 519
imp 520 79
all 521
imp 522 79
* 136 297
s 524
= 7 525
imp 526 79
all 527
imp 528 79
* 1 525
+ 530 5
= 168 531
imp 532 79
all 533
imp 534 79
imp 535 79
imp 529 536
imp 537 79
v n15
* 115 539
s 540
= 137 541
imp 542 79
all 543
imp 544 79
v n16
* 1 541
+ 547 17
= 546 548
imp 549 79
all 550
imp 551 79
imp 552 79
imp 545 553
imp 554 79
v n13
* 115 556
s 557
= 7 558
imp 559 79
all 560
imp 561 79
* 1 558
+ 563 5
= 170 564
imp 565 79
all 566
imp 567 79
imp 568 79
imp 562 569
imp 570 79
= 114 363
imp 572 79
all 573
imp 574 79
= 17 5
imp 575 576
imp 575 79
imp 578 368
imp 579 79
imp 577 580
imp 581 79
imp 582 79
imp 571 583
imp 584 79
imp 585 79
imp 555 586
imp 587 79
imp 588 79
all 589
imp 590 79
imp 591 79
all 592
imp 593 79
imp 538 594
imp 523 595
all 596
all 597
= 230 307
imp 599 79
all 600
imp 601 79
+ 312 131
= 17 603
imp 604 79
all 605
imp 606 79
imp 607 79
imp 602 608
imp 609 79
v n7
= 7 611
imp 612 79
all 613
imp 614 79
* 229 556
s 616
= 137 617
imp 618 79
all 619
imp 620 79
* 1 617
+ 622 17
= 170 623
imp 624 79
all 625
imp 626 79
imp 627 79
imp 621 628
imp 629 79
+ 269 1
= 631 131
imp 632 79
all 633
imp 634 79
imp 635 161
+ 131 1
= 637 268
imp 638 79
all 639
imp 640 79
+ 297 76
= 642 539
v n20
= 137 644
imp 645 79
all 646
imp 647 79
imp 648 225
all 649
all 650
v n18
s 652
* 653 5
s 654
= 230 655
imp 656 79
all 657
imp 658 79
* 1 655
+ 660 131
= 17 661
imp 662 79
all 663
imp 664 79
imp 665 79
imp 659 666
imp 667 79
imp 668 79
imp 651 669
imp 670 79
imp 671 79
imp 185 672
imp 673 79
imp 674 79
all 675
imp 676 79
imp 677 79
all 678
imp 679 79
= 137 556
imp 681 79
all 682
imp 683 79
imp 684 225
all 685
all 686
* 154 5
s 688
= 267 689
imp 690 79
all 691
imp 692 79
* 1 689
+ 694 114
= 17 695
imp 696 79
all 697
imp 698 79
imp 699 79
imp 693 700
imp 701 79
imp 702 79
imp 687 703
imp 704 79
imp 705 79
imp 185 706
imp 707 79
imp 708 79
all 709
imp 710 79
imp 711 79
all 712
imp 713 79
imp 714 338
imp 715 79
imp 716 79
imp 680 717
imp 718 79
imp 719 79
imp 643 720
imp 721 79
imp 722 79
all 723
imp 724 79
imp 725 79
all 726
imp 727 79
imp 728 79
all 729
imp 730 79
imp 731 79
all 732
imp 733 79
imp 641 734
imp 735 79
imp 636 736
imp 737 79
imp 738 398
imp 739 79
imp 740 79
imp 630 741
imp 742 79
imp 743 79
all 744
imp 745 79
imp 746 79
all 747
imp 748 79
imp 749 428
imp 750 79
imp 751 79
imp 152 752
imp 753 79
imp 754 79
all 755
imp 756 79
imp 757 79
all 758
imp 759 79
imp 615 760
all 761
imp 762 79
imp 610 763
imp 764 79
imp 765 79
imp 111 766
imp 767 79
imp 768 79
all 769
imp 770 79
imp 771 79
all 772
imp 773 79
= 267 307
imp 775 79
all 776
imp 777 79
+ 312 114
= 17 779
imp 780 79
all 781
imp 782 79
imp 783 79
imp 778 784
imp 785 79
s 556
+ 787 1
= 788 156
imp 789 79
all 790
imp 791 79
imp 792 161
= 163 556
imp 794 79
all 795
imp 796 79
= 169 546
v n21
= 137 799
imp 800 79
all 801
imp 802 79
imp 803 225
all 804
all 805
s 186
* 807 5
s 808
= 230 809
imp 810 79
all 811
imp 812 79
* 1 809
+ 814 131
= 17 815
imp 816 79
all 817
imp 818 79
imp 819 79
imp 813 820
imp 821 79
imp 822 79
imp 806 823
imp 824 79
imp 825 79
imp 185 826
imp 827 79
imp 828 79
all 829
imp 830 79
imp 831 79
all 832
imp 833 79
imp 834 341
imp 835 79
imp 836 79
imp 798 837
imp 838 79
imp 839 79
all 840
imp 841 79
imp 842 79
all 843
imp 844 79
imp 845 79
all 846
imp 847 79
imp 848 79
all 849
imp 850 79
imp 797 851
imp 852 79
imp 793 853
imp 854 79
imp 855 376
imp 856 79
imp 857 79
all 858
imp 859 79
* 229 652
s 861
= 7 862
imp 863 79
all 864
imp 865 79
* 1 862
+ 867 5
= 186 868
imp 869 79
all 870
imp 871 79
imp 872 79
imp 866 873
imp 874 79
imp 875 398
imp 876 79
imp 877 79
imp 860 878
imp 879 79
imp 880 79
all 881
imp 882 79
imp 883 79
all 884
imp 885 79
imp 886 428
imp 887 79
imp 888 79
imp 152 889
imp 890 79
imp 891 79
all 892
imp 893 79
imp 894 79
all 895
imp 896 79
imp 615 897
all 898
imp 899 79
imp 786 900
imp 901 79
imp 902 79
imp 111 903
imp 904 79
imp 905 79
all 906
imp 907 79
imp 908 79
all 909
imp 910 79
imp 855 467
imp 912 79
imp 913 79
all 914
imp 915 79
* 229 546
s 917
= 7 918
imp 919 79
all 920
imp 921 79
* 1 918
+ 923 5
= 231 924
imp 925 79
all 926
imp 927 79
imp 928 79
imp 922 929
imp 930 79
imp 931 398
imp 932 79
imp 933 79
imp 916 934
imp 935 79
imp 936 79
all 937
imp 938 79
imp 939 79
all 940
imp 941 79
imp 942 428
imp 943 79
imp 944 79
imp 152 945
imp 946 79
imp 947 79
all 948
imp 949 79
imp 950 79
all 951
imp 952 79
imp 615 953
all 954
imp 955 79
imp 320 956
imp 957 79
imp 958 79
imp 111 959
imp 960 79
imp 961 79
all 962
imp 963 79
imp 964 79
all 965
imp 966 79
= 17 8
imp 967 968
imp 911 969
imp 774 970
imp 598 971
imp 518 972
all 973
all 974
all 975
all 976
all 977
all 978
all 979
all 980
all 981
all 982
all 983
all 984
imp 985 985
= 173 156
imp 987 79
all 988
imp 989 79
= 77 168
imp 991 79
all 992
imp 993 79
* 229 5
s 995
= 267 996
imp 997 79
all 998
imp 999 79
* 1 996
+ 1001 114
= 17 1002
imp 1003 79
all 1004
imp 1005 79
imp 1006 79
imp 1000 1007
imp 1008 79
= 7 156
imp 1010 79
all 1011
imp 1012 79
* 229 186
s 1014
= 137 1015
imp 1016 79
all 1017
imp 1018 79
* 1 1015
+ 1020 17
= 644 1021
imp 1022 79
all 1023
imp 1024 79
imp 1025 79
imp 1019 1026
imp 1027 79
s 519
+ 1029 1
= 1030 131
imp 1031 79
all 1032
imp 1033 79
imp 1034 161
= 637 519
imp 1036 79
all 1037
imp 1038 79
= 642 556
= 137 652
imp 1041 79
all 1042
imp 1043 79
imp 1044 225
all 1045
all 1046
s 546
* 1048 5
s 1049
= 230 1050
imp 1051 79
all 1052
imp 1053 79
* 1 1050
+ 1055 131
= 17 1056
imp 1057 79
all 1058
imp 1059 79
imp 1060 79
imp 1054 1061
imp 1062 79
imp 1063 79
imp 1047 1064
imp 1065 79
imp 1066 79
imp 185 1067
imp 1068 79
imp 1069 79
all 1070
imp 1071 79
imp 1072 79
all 1073
imp 1074 79
imp 1075 717
imp 1076 79
imp 1077 79
imp 1040 1078
imp 1079 79
imp 1080 79
all 1081
imp 1082 79
imp 1083 79
all 1084
imp 1085 79
imp 1086 79
all 1087
imp 1088 79
imp 1089 79
all 1090
imp 1091 79
imp 1039 1092
imp 1093 79
imp 1035 1094
imp 1095 79
imp 1096 398
imp 1097 79
imp 1098 79
imp 1028 1099
imp 1100 79
imp 1101 79
all 1102
imp 1103 79
imp 1104 79
all 1105
imp 1106 79
imp 1107 428
imp 1108 79
imp 1109 79
imp 152 1110
imp 1111 79
imp 1112 79
all 1113
imp 1114 79
imp 1115 79
all 1116
imp 1117 79
imp 1013 1118
all 1119
imp 1120 79
imp 1009 1121
imp 1122 79
imp 1123 79
imp 111 1124
imp 1125 79
imp 1126 79
all 1127
imp 1128 79
imp 1129 79
all 1130
imp 1131 79
= 113 996
imp 1133 79
all 1134
imp 1135 79
+ 1001 76
= 17 1137
imp 1138 79
all 1139
imp 1140 79
imp 1141 79
imp 1136 1142
imp 1143 79
* 229 231
s 1145
= 137 1146
imp 1147 79
all 1148
imp 1149 79
* 1 1146
+ 1151 17
= 652 1152
imp 1153 79
all 1154
imp 1155 79
imp 1156 79
imp 1150 1157
imp 1158 79
imp 1159 1099
imp 1160 79
imp 1161 79
all 1162
imp 1163 79
imp 1164 79
all 1165
imp 1166 79
imp 1167 428
imp 1168 79
imp 1169 79
imp 152 1170
imp 1171 79
imp 1172 79
all 1173
imp 1174 79
imp 1175 79
all 1176
imp 1177 79
imp 1013 1178
all 1179
imp 1180 79
imp 1144 1181
imp 1182 79
imp 1183 79
imp 111 1184
imp 1185 79
imp 1186 79
all 1187
imp 1188 79
imp 1189 79
all 1190
imp 1191 79
* 17 611
+ 1 1193
= 5 1194
imp 1192 1195
imp 1132 1196
imp 994 1197
all 1198
all 1199
all 1200
+ 305 1
s 297
* 1203 5
s 1204
= 1202 1205
imp 1206 79
all 1207
imp 1208 79
* 1 1205
+ 1210 156
= 17 1211
imp 1212 79
all 1213
imp 1214 79
imp 1215 79
imp 1209 1216
imp 1217 79
= 7 168
imp 1219 79
all 1220
imp 1221 79
s 170
+ 1223 1
= 1224 156
imp 1225 79
all 1226
imp 1227 79
imp 1228 161
= 163 170
imp 1230 79
all 1231
imp 1232 79
= 169 231
v n22
= 137 1235
imp 1236 79
all 1237
imp 1238 79
imp 1239 225
all 1240
all 1241
s 644
* 1243 5
s 1244
= 230 1245
imp 1246 79
all 1247
imp 1248 79
* 1 1245
+ 1250 131
= 17 1251
imp 1252 79
all 1253
imp 1254 79
imp 1255 79
imp 1249 1256
imp 1257 79
imp 1258 79
imp 1242 1259
imp 1260 79
imp 1261 79
imp 185 1262
imp 1263 79
imp 1264 79
all 1265
imp 1266 79
imp 1267 79
all 1268
imp 1269 79
imp 1270 341
imp 1271 79
imp 1272 79
imp 1234 1273
imp 1274 79
imp 1275 79
all 1276
imp 1277 79
imp 1278 79
all 1279
imp 1280 79
imp 1281 79
all 1282
imp 1283 79
imp 1284 79
all 1285
imp 1286 79
imp 1233 1287
imp 1288 79
imp 1229 1289
imp 1290 79
imp 1291 376
imp 1292 79
imp 1293 79
all 1294
imp 1295 79
imp 1296 934
imp 1297 79
imp 1298 79
all 1299
imp 1300 79
imp 1301 79
all 1302
imp 1303 79
imp 1304 428
imp 1305 79
imp 1306 79
imp 152 1307
imp 1308 79
imp 1309 79
all 1310
imp 1311 79
imp 1312 79
all 1313
imp 1314 79
imp 1222 1315
all 1316
imp 1317 79
imp 1218 1318
imp 1319 79
imp 1320 79
imp 111 1321
imp 1322 79
imp 1323 79
all 1324
imp 1325 79
imp 1326 79
all 1327
imp 1328 79
= 230 1205
imp 1330 79
all 1331
imp 1332 79
+ 1210 131
= 17 1334
imp 1335 79
all 1336
imp 1337 79
imp 1338 79
imp 1333 1339
imp 1340 79
imp 1291 467
imp 1342 79
imp 1343 79
all 1344
imp 1345 79
imp 1346 934
imp 1347 79
imp 1348 79
all 1349
imp 1350 79
imp 1351 79
all 1352
imp 1353 79
imp 1354 428
imp 1355 79
imp 1356 79
imp 152 1357
imp 1358 79
imp 1359 79
all 1360
imp 1361 79
imp 1362 79
all 1363
imp 1364 79
imp 1222 1365
all 1366
imp 1367 79
imp 1341 1368
imp 1369 79
imp 1370 79
imp 111 1371
imp 1372 79
imp 1373 79
all 1374
imp 1375 79
imp 1376 79
all 1377
imp 1378 79
= 267 1205
imp 1380 79
all 1381
imp 1382 79
+ 1210 114
= 17 1384
imp 1385 79
all 1386
imp 1387 79
imp 1388 79
imp 1383 1389
imp 1390 79
* 229 170
s 1392
= 7 1393
imp 1394 79
all 1395
imp 1396 79
* 1 1393
+ 1398 5
= 539 1399
imp 1400 79
all 1401
imp 1402 79
imp 1403 79
imp 1397 1404
imp 1405 79
imp 1406 398
imp 1407 79
imp 1408 79
imp 1296 1409
imp 1410 79
imp 1411 79
all 1412
imp 1413 79
imp 1414 79
all 1415
imp 1416 79
imp 1417 428
imp 1418 79
imp 1419 79
imp 152 1420
imp 1421 79
imp 1422 79
all 1423
imp 1424 79
imp 1425 79
all 1426
imp 1427 79
imp 1222 1428
all 1429
imp 1430 79
imp 1391 1431
imp 1432 79
imp 1433 79
imp 111 1434
imp 1435 79
imp 1436 79
all 1437
imp 1438 79
imp 1439 79
all 1440
imp 1441 79
= 113 1205
imp 1443 79
all 1444
imp 1445 79
+ 1210 76
= 17 1447
imp 1448 79
all 1449
imp 1450 79
imp 1451 79
imp 1446 1452
imp 1453 79
imp 1346 1409
imp 1455 79
imp 1456 79
all 1457
imp 1458 79
imp 1459 79
all 1460
imp 1461 79
imp 1462 428
imp 1463 79
imp 1464 79
imp 152 1465
imp 1466 79
imp 1467 79
all 1468
imp 1469 79
imp 1470 79
all 1471
imp 1472 79
imp 1222 1473
all 1474
imp 1475 79
imp 1454 1476
imp 1477 79
imp 1478 79
imp 111 1479
imp 1480 79
imp 1481 79
all 1482
imp 1483 79
imp 1484 79
all 1485
imp 1486 79
+ 5 17
= 77 1488
imp 1487 1489
imp 1442 1490
imp 1379 1491
imp 1329 1492
imp 1201 1493
imp 370 1494
imp 990 1495
all 1496
all 1497
all 1498
all 1499
all 1500
all 1501
all 1502
all 1503
all 1504
all 1505
imp 1506 1506
imp 367 1494
imp 990 1508
all 1509
all 1510
all 1511
all 1512
all 1513
all 1514
all 1515
all 1516
all 1517
all 1518
imp 1519 1519
= 631 156
imp 1521 79
all 1522
imp 1523 79
imp 1524 161
= 163 268
imp 1526 79
all 1527
imp 1528 79
= 169 539
imp 680 341
imp 1531 79
imp 1532 79
imp 1530 1533
imp 1534 79
imp 1535 79
all 1536
imp 1537 79
imp 1538 79
all 1539
imp 1540 79
imp 1541 79
all 1542
imp 1543 79
imp 1544 79
all 1545
imp 1546 79
imp 1529 1547
imp 1548 79
imp 1525 1549
imp 1550 79
imp 1551 376
imp 1552 79
imp 1553 79
all 1554
imp 1555 79
* 229 644
s 1557
= 7 1558
imp 1559 79
all 1560
imp 1561 79
* 1 1558
+ 1563 5
= 799 1564
imp 1565 79
all 1566
imp 1567 79
imp 1568 79
imp 1562 1569
imp 1570 79
imp 1571 398
imp 1572 79
imp 1573 79
imp 1556 1574
imp 1575 79
imp 1576 79
all 1577
imp 1578 79
imp 1579 79
all 1580
imp 1581 79
imp 1582 428
imp 1583 79
imp 1584 79
imp 152 1585
imp 1586 79
imp 1587 79
all 1588
imp 1589 79
imp 1590 79
all 1591
imp 1592 79
imp 615 1593
all 1594
imp 1595 79
imp 320 1596
imp 1597 79
imp 1598 79
imp 111 1599
imp 1600 79
imp 1601 79
all 1602
imp 1603 79
imp 1604 79
all 1605
imp 1606 79
imp 1607 79
all 1608
* 229 799
s 1610
= 7 1611
imp 1612 79
all 1613
imp 1614 79
* 1 1611
+ 1616 5
= 1235 1617
imp 1618 79
all 1619
imp 1620 79
imp 1621 79
imp 1615 1622
imp 1623 79
imp 1624 398
imp 1625 79
imp 1626 79
imp 860 1627
imp 1628 79
imp 1629 79
all 1630
imp 1631 79
imp 1632 79
all 1633
imp 1634 79
imp 1635 428
imp 1636 79
imp 1637 79
imp 152 1638
imp 1639 79
imp 1640 79
all 1641
imp 1642 79
imp 1643 79
all 1644
imp 1645 79
imp 135 1646
all 1647
imp 1648 79
imp 130 1649
imp 1650 79
imp 1651 79
imp 111 1652
imp 1653 79
imp 1654 79
all 1655
imp 1656 79
imp 1657 79
all 1658
imp 1659 79
imp 1660 79
all 1661
imp 1662 79
* 229 1235
s 1664
= 7 1665
imp 1666 79
all 1667
imp 1668 79
v n23
* 1 1665
+ 1671 5
= 1670 1672
imp 1673 79
all 1674
imp 1675 79
imp 1676 79
imp 1669 1677
imp 1678 79
imp 1679 398
imp 1680 79
imp 1681 79
imp 381 1682
imp 1683 79
imp 1684 79
all 1685
imp 1686 79
imp 1687 79
all 1688
imp 1689 79
imp 1690 428
imp 1691 79
imp 1692 79
imp 152 1693
imp 1694 79
imp 1695 79
all 1696
imp 1697 79
imp 1698 79
all 1699
imp 1700 79
imp 135 1701
all 1702
imp 1703 79
imp 130 1704
imp 1705 79
imp 1706 79
imp 111 1707
imp 1708 79
imp 1709 79
all 1710
imp 1711 79
imp 1712 79
all 1713
imp 1714 79
imp 1715 79
all 1716
imp 1717 79
all 1718
v n24
= 1720 389
imp 1721 79
all 1722
imp 1723 79
imp 1724 79
imp 387 1725
imp 1726 79
imp 1727 398
imp 1728 79
imp 1729 79
imp 381 1730
imp 1731 79
imp 1732 79
all 1733
imp 1734 79
imp 1735 79
all 1736
imp 1737 79
imp 1738 428
imp 1739 79
imp 1740 79
imp 152 1741
imp 1742 79
imp 1743 79
all 1744
imp 1745 79
imp 1746 79
all 1747
imp 1748 79
imp 135 1749
all 1750
imp 1751 79
imp 130 1752
imp 1753 79
imp 1754 79
imp 111 1755
imp 1756 79
imp 1757 79
all 1758
imp 1759 79
imp 1760 79
all 1761
imp 1762 79
imp 1763 79
all 1764
imp 1765 79
all 1766
all 1767
hyp
mp 460 1769 1769
spec 459 268 1770
spec 1768 153 1771
spec 1719 17 1772
spec 1663 17 1773
s 611
* 1775 5
s 1776
= 113 1777
imp 1778 79
all 1779
imp 1780 79
* 1 1777
+ 1782 76
= 17 1783
imp 1784 79
all 1785
imp 1786 79
imp 1787 79
imp 1781 1788
imp 1789 79
= 7 297
imp 1791 79
all 1792
imp 1793 79
imp 916 1627
imp 1795 79
imp 1796 79
all 1797
imp 1798 79
imp 1799 79
all 1800
imp 1801 79
imp 1802 428
imp 1803 79
imp 1804 79
imp 152 1805
imp 1806 79
imp 1807 79
all 1808
imp 1809 79
imp 1810 79
all 1811
imp 1812 79
imp 1794 1813
all 1814
imp 1815 79
imp 1790 1816
imp 1817 79
imp 1818 79
imp 111 1819
imp 1820 79
imp 1821 79
all 1822
imp 1823 79
imp 1824 79
all 1825
imp 1826 79
imp 1827 79
all 1828
imp 1346 1682
imp 1830 79
imp 1831 79
all 1832
imp 1833 79
imp 1834 79
all 1835
imp 1836 79
imp 1837 428
imp 1838 79
imp 1839 79
imp 152 1840
imp 1841 79
imp 1842 79
all 1843
imp 1844 79
imp 1845 79
all 1846
imp 1847 79
imp 135 1848
all 1849
imp 1850 79
imp 130 1851
imp 1852 79
imp 1853 79
imp 111 1854
imp 1855 79
imp 1856 79
all 1857
imp 1858 79
imp 1859 79
all 1860
imp 1861 79
imp 1862 79
all 1863
imp 1864 79
* 229 1670
s 1866
= 7 1867
imp 1868 79
all 1869
imp 1870 79
* 1 1867
+ 1872 5
= 1720 1873
imp 1874 79
all 1875
imp 1876 79
imp 1877 79
imp 1871 1878
imp 1879 79
imp 1880 398
imp 1881 79
imp 1882 79
imp 472 1883
imp 1884 79
imp 1885 79
all 1886
imp 1887 79
imp 1888 79
all 1889
imp 1890 79
imp 1891 428
imp 1892 79
imp 1893 79
imp 152 1894
imp 1895 79
imp 1896 79
all 1897
imp 1898 79
imp 1899 79
all 1900
imp 1901 79
imp 135 1902
all 1903
imp 1904 79
imp 130 1905
imp 1906 79
imp 1907 79
imp 111 1908
imp 1909 79
imp 1910 79
all 1911
imp 1912 79
imp 1913 79
all 1914
imp 1915 79
imp 1916 79
all 1917
imp 1918 79
all 1919
v n25
= 1921 389
imp 1922 79
all 1923
imp 1924 79
imp 1925 79
imp 387 1926
imp 1927 79
imp 1928 398
imp 1929 79
imp 1930 79
imp 472 1931
imp 1932 79
imp 1933 79
all 1934
imp 1935 79
imp 1936 79
all 1937
imp 1938 79
imp 1939 428
imp 1940 79
imp 1941 79
imp 152 1942
imp 1943 79
imp 1944 79
all 1945
imp 1946 79
imp 1947 79
all 1948
imp 1949 79
imp 135 1950
all 1951
imp 1952 79
imp 130 1953
imp 1954 79
imp 1955 79
imp 111 1956
imp 1957 79
imp 1958 79
all 1959
imp 1960 79
imp 1961 79
all 1962
imp 1963 79
imp 1964 79
all 1965
imp 1966 79
all 1967
all 1968
mp 512 1769 1769
spec 511 556 1970
spec 1969 268 1971
spec 1920 76 1972
spec 1865 76 1973
= 76 17
imp 1296 1574
imp 1976 79
imp 1977 79
all 1978
imp 1979 79
imp 1980 79
all 1981
imp 1982 79
imp 1983 428
imp 1984 79
imp 1985 79
imp 152 1986
imp 1987 79
imp 1988 79
all 1989
imp 1990 79
imp 1991 79
all 1992
imp 1993 79
imp 1222 1994
all 1995
imp 1996 79
imp 1454 1997
imp 1998 79
imp 1999 79
imp 111 2000
imp 2001 79
imp 2002 79
all 2003
imp 2004 79
imp 2005 79
all 2006
imp 2007 79
imp 2008 79
all 2009
s 539
+ 2011 1
= 2012 156
imp 2013 79
all 2014
imp 2015 79
imp 2016 161
= 163 539
imp 2018 79
all 2019
imp 2020 79
= 169 652
= 137 1670
imp 2023 79
all 2024
imp 2025 79
imp 2026 225
all 2027
all 2028
s 799
* 2030 5
s 2031
= 230 2032
imp 2033 79
all 2034
imp 2035 79
* 1 2032
+ 2037 131
= 17 2038
imp 2039 79
all 2040
imp 2041 79
imp 2042 79
imp 2036 2043
imp 2044 79
imp 2045 79
imp 2029 2046
imp 2047 79
imp 2048 79
imp 185 2049
imp 2050 79
imp 2051 79
all 2052
imp 2053 79
imp 2054 79
all 2055
imp 2056 79
imp 2057 341
imp 2058 79
imp 2059 79
imp 2022 2060
imp 2061 79
imp 2062 79
all 2063
imp 2064 79
imp 2065 79
all 2066
imp 2067 79
imp 2068 79
all 2069
imp 2070 79
imp 2071 79
all 2072
imp 2073 79
imp 2021 2074
imp 2075 79
imp 2017 2076
imp 2077 79
imp 2078 376
imp 2079 79
imp 2080 79
all 2081
imp 2082 79
imp 2083 1627
imp 2084 79
imp 2085 79
all 2086
imp 2087 79
imp 2088 79
all 2089
imp 2090 79
imp 2091 428
imp 2092 79
imp 2093 79
imp 152 2094
imp 2095 79
imp 2096 79
all 2097
imp 2098 79
imp 2099 79
all 2100
imp 2101 79
imp 135 2102
all 2103
imp 2104 79
imp 130 2105
imp 2106 79
imp 2107 79
imp 111 2108
imp 2109 79
imp 2110 79
all 2111
imp 2112 79
imp 2113 79
all 2114
imp 2115 79
imp 2116 79
all 2117
imp 2118 79
spec 1719 114 1772
spec 2119 114 2120
= 114 76
s 168
* 2123 5
s 2124
= 113 2125
imp 2126 79
all 2127
imp 2128 79
* 1 2125
+ 2130 76
= 17 2131
imp 2132 79
all 2133
imp 2134 79
imp 2135 79
imp 2129 2136
imp 2137 79
= 7 519
imp 2139 79
all 2140
imp 2141 79
imp 2078 467
imp 2143 79
imp 2144 79
all 2145
imp 2146 79
imp 2147 1627
imp 2148 79
imp 2149 79
all 2150
imp 2151 79
imp 2152 79
all 2153
imp 2154 79
imp 2155 428
imp 2156 79
imp 2157 79
imp 152 2158
imp 2159 79
imp 2160 79
all 2161
imp 2162 79
imp 2163 79
all 2164
imp 2165 79
imp 2142 2166
all 2167
imp 2168 79
imp 2138 2169
imp 2170 79
imp 2171 79
imp 111 2172
imp 2173 79
imp 2174 79
all 2175
imp 2176 79
imp 2177 79
all 2178
imp 2179 79
imp 2180 79
all 2181
+ 1048 1
= 2183 156
imp 2184 79
all 2185
imp 2186 79
imp 2187 161
= 163 546
imp 2189 79
all 2190
imp 2191 79
= 169 186
= 137 1720
imp 2194 79
all 2195
imp 2196 79
imp 2197 225
all 2198
all 2199
s 1235
* 2201 5
s 2202
= 230 2203
imp 2204 79
all 2205
imp 2206 79
* 1 2203
+ 2208 131
= 17 2209
imp 2210 79
all 2211
imp 2212 79
imp 2213 79
imp 2207 2214
imp 2215 79
imp 2216 79
imp 2200 2217
imp 2218 79
imp 2219 79
imp 185 2220
imp 2221 79
imp 2222 79
all 2223
imp 2224 79
imp 2225 79
all 2226
imp 2227 79
imp 2228 341
imp 2229 79
imp 2230 79
imp 2193 2231
imp 2232 79
imp 2233 79
all 2234
imp 2235 79
imp 2236 79
all 2237
imp 2238 79
imp 2239 79
all 2240
imp 2241 79
imp 2242 79
all 2243
imp 2244 79
imp 2192 2245
imp 2246 79
imp 2188 2247
imp 2248 79
imp 2249 467
imp 2250 79
imp 2251 79
all 2252
imp 2253 79
imp 2254 1682
imp 2255 79
imp 2256 79
all 2257
imp 2258 79
imp 2259 79
all 2260
imp 2261 79
imp 2262 428
imp 2263 79
imp 2264 79
imp 152 2265
imp 2266 79
imp 2267 79
all 2268
imp 2269 79
imp 2270 79
all 2271
imp 2272 79
imp 135 2273
all 2274
imp 2275 79
imp 130 2276
imp 2277 79
imp 2278 79
imp 111 2279
imp 2280 79
imp 2281 79
all 2282
imp 2283 79
imp 2284 79
all 2285
imp 2286 79
imp 2287 79
all 2288
imp 2289 79
spec 1920 131 1972
spec 2290 131 2291
= 131 114
= 156 1
+ 114 5
= 2295 1
= 1 131
= 230 2125
imp 2298 79
all 2299
imp 2300 79
+ 2130 131
= 17 2302
imp 2303 79
all 2304
imp 2305 79
imp 2306 79
imp 2301 2307
imp 2308 79
imp 2147 1883
imp 2310 79
imp 2311 79
all 2312
imp 2313 79
imp 2314 79
all 2315
imp 2316 79
imp 2317 428
imp 2318 79
imp 2319 79
imp 152 2320
imp 2321 79
imp 2322 79
all 2323
imp 2324 79
imp 2325 79
all 2326
imp 2327 79
imp 2142 2328
all 2329
imp 2330 79
imp 2309 2331
imp 2332 79
imp 2333 79
imp 111 2334
imp 2335 79
imp 2336 79
all 2337
imp 2338 79
imp 2339 79
all 2340
imp 2341 79
= 267 2125
imp 2343 79
all 2344
imp 2345 79
+ 2130 114
= 17 2347
imp 2348 79
all 2349
imp 2350 79
imp 2351 79
imp 2346 2352
imp 2353 79
imp 2142 2102
all 2355
imp 2356 79
imp 2354 2357
imp 2358 79
imp 2359 79
imp 111 2360
imp 2361 79
imp 2362 79
all 2363
imp 2364 79
imp 2365 79
all 2366
imp 2367 79
+ 1775 1
= 2369 2125
imp 2370 79
all 2371
imp 2372 79
+ 2130 611
= 17 2374
imp 2375 79
all 2376
imp 2377 79
imp 2378 79
imp 2373 2379
imp 2380 79
* 229 539
s 2382
= 137 2383
imp 2384 79
all 2385
imp 2386 79
* 1 2383
+ 2388 17
= 546 2389
imp 2390 79
all 2391
imp 2392 79
imp 2393 79
imp 2387 2394
imp 2395 79
= 1224 131
imp 2397 79
all 2398
imp 2399 79
imp 2400 161
= 637 170
imp 2402 79
all 2403
imp 2404 79
= 642 231
imp 1270 717
imp 2407 79
imp 2408 79
imp 2406 2409
imp 2410 79
imp 2411 79
all 2412
imp 2413 79
imp 2414 79
all 2415
imp 2416 79
imp 2417 79
all 2418
imp 2419 79
imp 2420 79
all 2421
imp 2422 79
imp 2405 2423
imp 2424 79
imp 2401 2425
imp 2426 79
imp 2427 398
imp 2428 79
imp 2429 79
imp 2396 2430
imp 2431 79
imp 2432 79
all 2433
imp 2434 79
imp 2435 79
all 2436
imp 2437 79
imp 2438 428
imp 2439 79
imp 2440 79
imp 152 2441
imp 2442 79
imp 2443 79
all 2444
imp 2445 79
imp 2446 79
all 2447
imp 2448 79
imp 2142 2449
all 2450
imp 2451 79
imp 2381 2452
imp 2453 79
imp 2454 79
imp 111 2455
imp 2456 79
imp 2457 79
all 2458
imp 2459 79
imp 2460 79
all 2461
imp 2462 79
= 137 539
imp 2464 79
all 2465
imp 2466 79
* 136 519
s 2468
= 7 2469
imp 2470 79
all 2471
imp 2472 79
* 1 2469
+ 2474 5
= 153 2475
imp 2476 79
all 2477
imp 2478 79
imp 2479 79
imp 2473 2480
imp 2481 79
* 115 652
s 2483
= 137 2484
imp 2485 79
all 2486
imp 2487 79
* 1 2484
+ 2489 17
= 186 2490
imp 2491 79
all 2492
imp 2493 79
imp 2494 79
imp 2488 2495
imp 2496 79
* 115 644
s 2498
= 7 2499
imp 2500 79
all 2501
imp 2502 79
* 1 2499
+ 2504 5
= 799 2505
imp 2506 79
all 2507
imp 2508 79
imp 2509 79
imp 2503 2510
imp 2511 79
imp 2512 583
imp 2513 79
imp 2514 79
imp 2497 2515
imp 2516 79
imp 2517 79
all 2518
imp 2519 79
imp 2520 79
all 2521
imp 2522 79
imp 2482 2523
imp 2467 2524
all 2525
all 2526
+ 611 1
= 2528 556
imp 2529 79
all 2530
imp 2531 79
+ 297 1
= 2533 170
imp 2534 79
all 2535
imp 2536 79
= 137 546
imp 2538 79
all 2539
imp 2540 79
* 136 153
s 2542
= 7 2543
imp 2544 79
all 2545
imp 2546 79
* 1 2543
+ 2548 5
= 268 2549
imp 2550 79
all 2551
imp 2552 79
imp 2553 79
imp 2547 2554
imp 2555 79
* 115 186
s 2557
= 137 2558
imp 2559 79
all 2560
imp 2561 79
* 1 2558
+ 2563 17
= 644 2564
imp 2565 79
all 2566
imp 2567 79
imp 2568 79
imp 2562 2569
imp 2570 79
* 115 799
s 2572
= 7 2573
imp 2574 79
all 2575
imp 2576 79
* 1 2573
+ 2578 5
= 1235 2579
imp 2580 79
all 2581
imp 2582 79
imp 2583 79
imp 2577 2584
imp 2585 79
imp 2586 583
imp 2587 79
imp 2588 79
imp 2571 2589
imp 2590 79
imp 2591 79
all 2592
imp 2593 79
imp 2594 79
all 2595
imp 2596 79
imp 2556 2597
imp 2541 2598
all 2599
all 2600
+ 1203 1
* 1029 5
s 2603
= 2602 2604
imp 2605 79
all 2606
imp 2607 79
* 1 2604
+ 2609 297
= 17 2610
imp 2611 79
all 2612
imp 2613 79
imp 2614 79
imp 2608 2615
imp 2616 79
= 7 153
imp 2618 79
all 2619
imp 2620 79
= 137 918
imp 2622 79
all 2623
imp 2624 79
+ 923 17
= 231 2626
imp 2627 79
all 2628
imp 2629 79
imp 2630 79
imp 2625 2631
imp 2632 79
= 2012 131
imp 2634 79
all 2635
imp 2636 79
imp 2637 161
= 637 539
imp 2639 79
all 2640
imp 2641 79
= 642 652
imp 2057 717
imp 2644 79
imp 2645 79
imp 2643 2646
imp 2647 79
imp 2648 79
all 2649
imp 2650 79
imp 2651 79
all 2652
imp 2653 79
imp 2654 79
all 2655
imp 2656 79
imp 2657 79
all 2658
imp 2659 79
imp 2642 2660
imp 2661 79
imp 2638 2662
imp 2663 79
imp 2664 398
imp 2665 79
imp 2666 79
imp 2633 2667
imp 2668 79
imp 2669 79
all 2670
imp 2671 79
imp 2672 79
all 2673
imp 2674 79
imp 2675 428
imp 2676 79
imp 2677 79
imp 152 2678
imp 2679 79
imp 2680 79
all 2681
imp 2682 79
imp 2683 79
all 2684
imp 2685 79
imp 2621 2686
all 2687
imp 2688 79
imp 2617 2689
imp 2690 79
imp 2691 79
imp 111 2692
imp 2693 79
imp 2694 79
all 2695
imp 2696 79
imp 2697 79
all 2698
imp 2699 79
= 230 2604
imp 2701 79
all 2702
imp 2703 79
+ 2609 131
= 17 2705
imp 2706 79
all 2707
imp 2708 79
imp 2709 79
imp 2704 2710
imp 2711 79
imp 2249 376
imp 2713 79
imp 2714 79
all 2715
imp 2716 79
imp 2717 1682
imp 2718 79
imp 2719 79
all 2720
imp 2721 79
imp 2722 79
all 2723
imp 2724 79
imp 2725 428
imp 2726 79
imp 2727 79
imp 152 2728
imp 2729 79
imp 2730 79
all 2731
imp 2732 79
imp 2733 79
all 2734
imp 2735 79
imp 2621 2736
all 2737
imp 2738 79
imp 2712 2739
imp 2740 79
imp 2741 79
imp 111 2742
imp 2743 79
imp 2744 79
all 2745
imp 2746 79
imp 2747 79
all 2748
imp 2749 79
= 113 2604
imp 2751 79
all 2752
imp 2753 79
+ 2609 76
= 17 2755
imp 2756 79
all 2757
imp 2758 79
imp 2759 79
imp 2754 2760
imp 2761 79
* 229 1720
s 2763
= 7 2764
imp 2765 79
all 2766
imp 2767 79
* 1 2764
+ 2769 5
= 1921 2770
imp 2771 79
all 2772
imp 2773 79
imp 2774 79
imp 2768 2775
imp 2776 79
imp 2777 398
imp 2778 79
imp 2779 79
imp 2254 2780
imp 2781 79
imp 2782 79
all 2783
imp 2784 79
imp 2785 79
all 2786
imp 2787 79
imp 2788 428
imp 2789 79
imp 2790 79
imp 152 2791
imp 2792 79
imp 2793 79
all 2794
imp 2795 79
imp 2796 79
all 2797
imp 2798 79
imp 2621 2799
all 2800
imp 2801 79
imp 2762 2802
imp 2803 79
imp 2804 79
imp 111 2805
imp 2806 79
imp 2807 79
all 2808
imp 2809 79
imp 2810 79
all 2811
imp 2812 79
= 131 25
imp 2813 2814
imp 2750 2815
imp 2700 2816
imp 2601 2817
imp 2537 2818
+ 168 1
= 2820 539
imp 2821 79
all 2822
imp 2823 79
= 137 231
imp 2825 79
all 2826
imp 2827 79
* 136 268
s 2829
= 7 2830
imp 2831 79
all 2832
imp 2833 79
* 1 2830
+ 2835 5
= 556 2836
imp 2837 79
all 2838
imp 2839 79
imp 2840 79
imp 2834 2841
imp 2842 79
= 137 2499
imp 2844 79
all 2845
imp 2846 79
+ 2504 17
= 799 2848
imp 2849 79
all 2850
imp 2851 79
imp 2852 79
imp 2847 2853
imp 2854 79
* 115 1235
s 2856
= 7 2857
imp 2858 79
all 2859
imp 2860 79
* 1 2857
+ 2862 5
= 1670 2863
imp 2864 79
all 2865
imp 2866 79
imp 2867 79
imp 2861 2868
imp 2869 79
imp 2870 583
imp 2871 79
imp 2872 79
imp 2855 2873
imp 2874 79
imp 2875 79
all 2876
imp 2877 79
imp 2878 79
all 2879
imp 2880 79
imp 2843 2881
imp 2828 2882
all 2883
all 2884
+ 2123 1
= 2886 689
imp 2887 79
all 2888
imp 2889 79
+ 694 168
= 17 2891
imp 2892 79
all 2893
imp 2894 79
imp 2895 79
imp 2890 2896
imp 2897 79
= 7 268
imp 2899 79
all 2900
imp 2901 79
= 2183 131
imp 2903 79
all 2904
imp 2905 79
imp 2906 161
= 637 546
imp 2908 79
all 2909
imp 2910 79
= 642 186
imp 2228 717
imp 2913 79
imp 2914 79
imp 2912 2915
imp 2916 79
imp 2917 79
all 2918
imp 2919 79
imp 2920 79
all 2921
imp 2922 79
imp 2923 79
all 2924
imp 2925 79
imp 2926 79
all 2927
imp 2928 79
imp 2911 2929
imp 2930 79
imp 2907 2931
imp 2932 79
imp 2933 398
imp 2934 79
imp 2935 79
imp 1159 2936
imp 2937 79
imp 2938 79
all 2939
imp 2940 79
imp 2941 79
all 2942
imp 2943 79
imp 2944 428
imp 2945 79
imp 2946 79
imp 152 2947
imp 2948 79
imp 2949 79
all 2950
imp 2951 79
imp 2952 79
all 2953
imp 2954 79
imp 2902 2955
all 2956
imp 2957 79
imp 2898 2958
imp 2959 79
imp 2960 79
imp 111 2961
imp 2962 79
imp 2963 79
all 2964
imp 2965 79
imp 2966 79
all 2967
imp 2968 79
+ 232 1
= 2970 156
imp 2971 79
all 2972
imp 2973 79
imp 2974 161
= 163 231
imp 2976 79
all 2977
imp 2978 79
= 169 644
= 137 1921
imp 2981 79
all 2982
imp 2983 79
imp 2984 225
all 2985
all 2986
s 1670
* 2988 5
s 2989
= 230 2990
imp 2991 79
all 2992
imp 2993 79
* 1 2990
+ 2995 131
= 17 2996
imp 2997 79
all 2998
imp 2999 79
imp 3000 79
imp 2994 3001
imp 3002 79
imp 3003 79
imp 2987 3004
imp 3005 79
imp 3006 79
imp 185 3007
imp 3008 79
imp 3009 79
all 3010
imp 3011 79
imp 3012 79
all 3013
imp 3014 79
imp 3015 341
imp 3016 79
imp 3017 79
imp 2980 3018
imp 3019 79
imp 3020 79
all 3021
imp 3022 79
imp 3023 79
all 3024
imp 3025 79
imp 3026 79
all 3027
imp 3028 79
imp 3029 79
all 3030
imp 3031 79
imp 2979 3032
imp 3033 79
imp 2975 3034
imp 3035 79
imp 3036 376
imp 3037 79
imp 3038 79
all 3039
imp 3040 79
imp 3041 1883
imp 3042 79
imp 3043 79
all 3044
imp 3045 79
imp 3046 79
all 3047
imp 3048 79
imp 3049 428
imp 3050 79
imp 3051 79
imp 152 3052
imp 3053 79
imp 3054 79
all 3055
imp 3056 79
imp 3057 79
all 3058
imp 3059 79
imp 2902 3060
all 3061
imp 3062 79
imp 702 3063
imp 3064 79
imp 3065 79
imp 111 3066
imp 3067 79
imp 3068 79
all 3069
imp 3070 79
imp 3071 79
all 3072
imp 3073 79
= 113 689
imp 3075 79
all 3076
imp 3077 79
+ 694 76
= 17 3079
imp 3080 79
all 3081
imp 3082 79
imp 3083 79
imp 3078 3084
imp 3085 79
imp 3036 467
imp 3087 79
imp 3088 79
all 3089
imp 3090 79
* 229 1921
s 3092
= 7 3093
imp 3094 79
all 3095
imp 3096 79
v n26
* 1 3093
+ 3099 5
= 3098 3100
imp 3101 79
all 3102
imp 3103 79
imp 3104 79
imp 3097 3105
imp 3106 79
imp 3107 398
imp 3108 79
imp 3109 79
imp 3091 3110
imp 3111 79
imp 3112 79
all 3113
imp 3114 79
imp 3115 79
all 3116
imp 3117 79
imp 3118 428
imp 3119 79
imp 3120 79
imp 152 3121
imp 3122 79
imp 3123 79
all 3124
imp 3125 79
imp 3126 79
all 3127
imp 3128 79
imp 2902 3129
all 3130
imp 3131 79
imp 3086 3132
imp 3133 79
imp 3134 79
imp 111 3135
imp 3136 79
imp 3137 79
all 3138
imp 3139 79
imp 3140 79
all 3141
imp 3142 79
= 156 8
imp 3143 3144
imp 3074 3145
imp 2969 3146
imp 2885 3147
imp 2824 3148
all 3149
+ 519 1
= 3151 546
imp 3152 79
all 3153
imp 3154 79
* 136 556
s 3156
= 7 3157
imp 3158 79
all 3159
imp 3160 79
* 1 3157
+ 3162 5
= 170 3163
imp 3164 79
all 3165
imp 3166 79
imp 3167 79
imp 3161 3168
imp 3169 79
= 137 2573
imp 3171 79
all 3172
imp 3173 79
+ 2578 17
= 1235 3175
imp 3176 79
all 3177
imp 3178 79
imp 3179 79
imp 3174 3180
imp 3181 79
* 115 1670
s 3183
= 7 3184
imp 3185 79
all 3186
imp 3187 79
* 1 3184
+ 3189 5
= 1720 3190
imp 3191 79
all 3192
imp 3193 79
imp 3194 79
imp 3188 3195
imp 3196 79
imp 3197 583
imp 3198 79
imp 3199 79
imp 3182 3200
imp 3201 79
imp 3202 79
all 3203
imp 3204 79
imp 3205 79
all 3206
imp 3207 79
imp 3170 3208
imp 1044 3209
all 3210
all 3211
= 230 271
imp 3213 79
all 3214
imp 3215 79
+ 276 131
= 17 3217
imp 3218 79
all 3219
imp 3220 79
imp 3221 79
imp 3216 3222
imp 3223 79
= 7 556
imp 3225 79
all 3226
imp 3227 79
= 137 862
imp 3229 79
all 3230
imp 3231 79
+ 867 17
= 186 3233
imp 3234 79
all 3235
imp 3236 79
imp 3237 79
imp 3232 3238
imp 3239 79
= 2970 131
imp 3241 79
all 3242
imp 3243 79
imp 3244 161
= 637 231
imp 3246 79
all 3247
imp 3248 79
= 642 644
imp 3015 717
imp 3251 79
imp 3252 79
imp 3250 3253
imp 3254 79
imp 3255 79
all 3256
imp 3257 79
imp 3258 79
all 3259
imp 3260 79
imp 3261 79
all 3262
imp 3263 79
imp 3264 79
all 3265
imp 3266 79
imp 3249 3267
imp 3268 79
imp 3245 3269
imp 3270 79
imp 3271 398
imp 3272 79
imp 3273 79
imp 3240 3274
imp 3275 79
imp 3276 79
all 3277
imp 3278 79
imp 3279 79
all 3280
imp 3281 79
imp 3282 428
imp 3283 79
imp 3284 79
imp 152 3285
imp 3286 79
imp 3287 79
all 3288
imp 3289 79
imp 3290 79
all 3291
imp 3292 79
imp 3228 3293
all 3294
imp 3295 79
imp 3224 3296
imp 3297 79
imp 3298 79
imp 111 3299
imp 3300 79
imp 3301 79
all 3302
imp 3303 79
imp 3304 79
all 3305
imp 3306 79
+ 653 1
= 3308 156
imp 3309 79
all 3310
imp 3311 79
imp 3312 161
= 163 652
imp 3314 79
all 3315
imp 3316 79
= 169 799
= 137 3098
imp 3319 79
all 3320
imp 3321 79
imp 3322 225
all 3323
all 3324
s 1720
* 3326 5
s 3327
= 230 3328
imp 3329 79
all 3330
imp 3331 79
* 1 3328
+ 3333 131
= 17 3334
imp 3335 79
all 3336
imp 3337 79
imp 3338 79
imp 3332 3339
imp 3340 79
imp 3341 79
imp 3325 3342
imp 3343 79
imp 3344 79
imp 185 3345
imp 3346 79
imp 3347 79
all 3348
imp 3349 79
imp 3350 79
all 3351
imp 3352 79
imp 3353 341
imp 3354 79
imp 3355 79
imp 3318 3356
imp 3357 79
imp 3358 79
all 3359
imp 3360 79
imp 3361 79
all 3362
imp 3363 79
imp 3364 79
all 3365
imp 3366 79
imp 3367 79
all 3368
imp 3369 79
imp 3317 3370
imp 3371 79
imp 3313 3372
imp 3373 79
imp 3374 376
imp 3375 79
imp 3376 79
all 3377
imp 3378 79
imp 3379 2780
imp 3380 79
imp 3381 79
all 3382
imp 3383 79
imp 3384 79
all 3385
imp 3386 79
imp 3387 428
imp 3388 79
imp 3389 79
imp 152 3390
imp 3391 79
imp 3392 79
all 3393
imp 3394 79
imp 3395 79
all 3396
imp 3397 79
imp 3228 3398
all 3399
imp 3400 79
imp 284 3401
imp 3402 79
imp 3403 79
imp 111 3404
imp 3405 79
imp 3406 79
all 3407
imp 3408 79
imp 3409 79
all 3410
imp 3411 79
= 113 271
imp 3413 79
all 3414
imp 3415 79
+ 276 76
= 17 3417
imp 3418 79
all 3419
imp 3420 79
imp 3421 79
imp 3416 3422
imp 3423 79
imp 3374 467
imp 3425 79
imp 3426 79
all 3427
imp 3428 79
* 229 3098
s 3430
= 7 3431
imp 3432 79
all 3433
imp 3434 79
v n27
* 1 3431
+ 3437 5
= 3436 3438
imp 3439 79
all 3440
imp 3441 79
imp 3442 79
imp 3435 3443
imp 3444 79
imp 3445 398
imp 3446 79
imp 3447 79
imp 3429 3448
imp 3449 79
imp 3450 79
all 3451
imp 3452 79
imp 3453 79
all 3454
imp 3455 79
imp 3456 428
imp 3457 79
imp 3458 79
imp 152 3459
imp 3460 79
imp 3461 79
all 3462
imp 3463 79
imp 3464 79
all 3465
imp 3466 79
imp 3228 3467
all 3468
imp 3469 79
imp 3424 3470
imp 3471 79
imp 3472 79
imp 111 3473
imp 3474 79
imp 3475 79
all 3476
imp 3477 79
imp 3478 79
all 3479
imp 3480 79
imp 3481 968
imp 3412 3482
imp 3307 3483
imp 3212 3484
imp 3155 3485
all 3486
all 3487
= 514 231
imp 3489 79
all 3490
imp 3491 79
* 136 170
s 3493
= 7 3494
imp 3495 79
all 3496
imp 3497 79
* 1 3494
+ 3499 5
= 539 3500
imp 3501 79
all 3502
imp 3503 79
imp 3504 79
imp 3498 3505
imp 3506 79
= 137 2857
imp 3508 79
all 3509
imp 3510 79
+ 2862 17
= 1670 3512
imp 3513 79
all 3514
imp 3515 79
imp 3516 79
imp 3511 3517
imp 3518 79
* 115 1720
s 3520
= 7 3521
imp 3522 79
all 3523
imp 3524 79
* 1 3521
+ 3526 5
= 1921 3527
imp 3528 79
all 3529
imp 3530 79
imp 3531 79
imp 3525 3532
imp 3533 79
imp 3534 583
imp 3535 79
imp 3536 79
imp 3519 3537
imp 3538 79
imp 3539 79
all 3540
imp 3541 79
imp 3542 79
all 3543
imp 3544 79
imp 3507 3545
imp 190 3546
all 3547
all 3548
= 3308 131
imp 3550 79
all 3551
imp 3552 79
imp 3553 161
= 637 652
imp 3555 79
all 3556
imp 3557 79
= 642 799
imp 3353 717
imp 3560 79
imp 3561 79
imp 3559 3562
imp 3563 79
imp 3564 79
all 3565
imp 3566 79
imp 3567 79
all 3568
imp 3569 79
imp 3570 79
all 3571
imp 3572 79
imp 3573 79
all 3574
imp 3575 79
imp 3558 3576
imp 3577 79
imp 3554 3578
imp 3579 79
imp 3580 398
imp 3581 79
imp 3582 79
imp 1028 3583
imp 3584 79
imp 3585 79
all 3586
imp 3587 79
imp 3588 79
all 3589
imp 3590 79
imp 3591 428
imp 3592 79
imp 3593 79
imp 152 3594
imp 3595 79
imp 3596 79
all 3597
imp 3598 79
imp 3599 79
all 3600
imp 3601 79
imp 615 3602
all 3603
imp 3604 79
imp 610 3605
imp 3606 79
imp 3607 79
imp 111 3608
imp 3609 79
imp 3610 79
all 3611
imp 3612 79
imp 3613 79
all 3614
imp 3615 79
+ 807 1
= 3617 156
imp 3618 79
all 3619
imp 3620 79
imp 3621 161
= 163 186
imp 3623 79
all 3624
imp 3625 79
= 169 1235
= 137 3436
imp 3628 79
all 3629
imp 3630 79
imp 3631 225
all 3632
all 3633
s 1921
* 3635 5
s 3636
= 230 3637
imp 3638 79
all 3639
imp 3640 79
* 1 3637
+ 3642 131
= 17 3643
imp 3644 79
all 3645
imp 3646 79
imp 3647 79
imp 3641 3648
imp 3649 79
imp 3650 79
imp 3634 3651
imp 3652 79
imp 3653 79
imp 185 3654
imp 3655 79
imp 3656 79
all 3657
imp 3658 79
imp 3659 79
all 3660
imp 3661 79
imp 3662 341
imp 3663 79
imp 3664 79
imp 3627 3665
imp 3666 79
imp 3667 79
all 3668
imp 3669 79
imp 3670 79
all 3671
imp 3672 79
imp 3673 79
all 3674
imp 3675 79
imp 3676 79
all 3677
imp 3678 79
imp 3626 3679
imp 3680 79
imp 3622 3681
imp 3682 79
imp 3683 376
imp 3684 79
imp 3685 79
all 3686
imp 3687 79
imp 3688 3110
imp 3689 79
imp 3690 79
all 3691
imp 3692 79
imp 3693 79
all 3694
imp 3695 79
imp 3696 428
imp 3697 79
imp 3698 79
imp 152 3699
imp 3700 79
imp 3701 79
all 3702
imp 3703 79
imp 3704 79
all 3705
imp 3706 79
imp 615 3707
all 3708
imp 3709 79
imp 786 3710
imp 3711 79
imp 3712 79
imp 111 3713
imp 3714 79
imp 3715 79
all 3716
imp 3717 79
imp 3718 79
all 3719
imp 3720 79
imp 3683 467
imp 3722 79
imp 3723 79
all 3724
imp 3725 79
* 229 3436
s 3727
= 7 3728
imp 3729 79
all 3730
imp 3731 79
v n28
* 1 3728
+ 3734 5
= 3733 3735
imp 3736 79
all 3737
imp 3738 79
imp 3739 79
imp 3732 3740
imp 3741 79
imp 3742 398
imp 3743 79
imp 3744 79
imp 3726 3745
imp 3746 79
imp 3747 79
all 3748
imp 3749 79
imp 3750 79
all 3751
imp 3752 79
imp 3753 428
imp 3754 79
imp 3755 79
imp 152 3756
imp 3757 79
imp 3758 79
all 3759
imp 3760 79
imp 3761 79
all 3762
imp 3763 79
imp 615 3764
all 3765
imp 3766 79
imp 320 3767
imp 3768 79
imp 3769 79
imp 111 3770
imp 3771 79
imp 3772 79
all 3773
imp 3774 79
imp 3775 79
all 3776
imp 3777 79
imp 3778 968
imp 3721 3779
imp 3616 3780
imp 3549 3781
imp 3492 3782
all 3783
all 3784
all 3785
= 514 652
imp 3787 79
all 3788
imp 3789 79
* 136 539
s 3791
= 7 3792
imp 3793 79
all 3794
imp 3795 79
* 1 3792
+ 3797 5
= 546 3798
imp 3799 79
all 3800
imp 3801 79
imp 3802 79
imp 3796 3803
imp 3804 79
= 137 3184
imp 3806 79
all 3807
imp 3808 79
+ 3189 17
= 1720 3810
imp 3811 79
all 3812
imp 3813 79
imp 3814 79
imp 3809 3815
imp 3816 79
* 115 1921
s 3818
= 7 3819
imp 3820 79
all 3821
imp 3822 79
* 1 3819
+ 3824 5
= 3098 3825
imp 3826 79
all 3827
imp 3828 79
imp 3829 79
imp 3823 3830
imp 3831 79
imp 3832 583
imp 3833 79
imp 3834 79
imp 3817 3835
imp 3836 79
imp 3837 79
all 3838
imp 3839 79
imp 3840 79
all 3841
imp 3842 79
imp 3805 3843
imp 648 3844
all 3845
all 3846
= 137 1558
imp 3848 79
all 3849
imp 3850 79
+ 1563 17
= 799 3852
imp 3853 79
all 3854
imp 3855 79
imp 3856 79
imp 3851 3857
imp 3858 79
imp 3859 741
imp 3860 79
imp 3861 79
all 3862
imp 3863 79
imp 3864 79
all 3865
imp 3866 79
imp 3867 428
imp 3868 79
imp 3869 79
imp 152 3870
imp 3871 79
imp 3872 79
all 3873
imp 3874 79
imp 3875 79
all 3876
imp 3877 79
imp 615 3878
all 3879
imp 3880 79
imp 610 3881
imp 3882 79
imp 3883 79
imp 111 3884
imp 3885 79
imp 3886 79
all 3887
imp 3888 79
imp 3889 79
all 3890
imp 3891 79
imp 860 3448
imp 3893 79
imp 3894 79
all 3895
imp 3896 79
imp 3897 79
all 3898
imp 3899 79
imp 3900 428
imp 3901 79
imp 3902 79
imp 152 3903
imp 3904 79
imp 3905 79
all 3906
imp 3907 79
imp 3908 79
all 3909
imp 3910 79
imp 615 3911
all 3912
imp 3913 79
imp 786 3914
imp 3915 79
imp 3916 79
imp 111 3917
imp 3918 79
imp 3919 79
all 3920
imp 3921 79
imp 3922 79
all 3923
imp 3924 79
* 229 3733
s 3926
= 7 3927
imp 3928 79
all 3929
imp 3930 79
v n29
* 1 3927
+ 3933 5
= 3932 3934
imp 3935 79
all 3936
imp 3937 79
imp 3938 79
imp 3931 3939
imp 3940 79
imp 3941 398
imp 3942 79
imp 3943 79
imp 916 3944
imp 3945 79
imp 3946 79
all 3947
imp 3948 79
imp 3949 79
all 3950
imp 3951 79
imp 3952 428
imp 3953 79
imp 3954 79
imp 152 3955
imp 3956 79
imp 3957 79
all 3958
imp 3959 79
imp 3960 79
all 3961
imp 3962 79
imp 615 3963
all 3964
imp 3965 79
imp 320 3966
imp 3967 79
imp 3968 79
imp 111 3969
imp 3970 79
imp 3971 79
all 3972
imp 3973 79
imp 3974 79
all 3975
imp 3976 79
imp 3977 968
imp 3925 3978
imp 3892 3979
imp 3847 3980
imp 3790 3981
all 3982
all 3983
all 3984
all 3985
= 514 186
imp 3987 79
all 3988
imp 3989 79
= 231 531
imp 3991 79
all 3992
imp 3993 79
imp 3994 79
imp 529 3995
imp 3996 79
= 137 3521
imp 3998 79
all 3999
imp 4000 79
+ 3526 17
= 1921 4002
imp 4003 79
all 4004
imp 4005 79
imp 4006 79
imp 4001 4007
imp 4008 79
* 115 3098
s 4010
= 7 4011
imp 4012 79
all 4013
imp 4014 79
* 1 4011
+ 4016 5
= 3436 4017
imp 4018 79
all 4019
imp 4020 79
imp 4021 79
imp 4015 4022
imp 4023 79
imp 4024 583
imp 4025 79
imp 4026 79
imp 4009 4027
imp 4028 79
imp 4029 79
all 4030
imp 4031 79
imp 4032 79
all 4033
imp 4034 79
imp 3997 4035
imp 803 4036
all 4037
all 4038
= 1235 623
imp 4040 79
all 4041
imp 4042 79
imp 4043 79
imp 621 4044
imp 4045 79
imp 4046 741
imp 4047 79
imp 4048 79
all 4049
imp 4050 79
imp 4051 79
all 4052
imp 4053 79
imp 4054 428
imp 4055 79
imp 4056 79
imp 152 4057
imp 4058 79
imp 4059 79
all 4060
imp 4061 79
imp 4062 79
all 4063
imp 4064 79
imp 615 4065
all 4066
imp 4067 79
imp 610 4068
imp 4069 79
imp 4070 79
imp 111 4071
imp 4072 79
imp 4073 79
all 4074
imp 4075 79
imp 4076 79
all 4077
imp 4078 79
imp 860 3745
imp 4080 79
imp 4081 79
all 4082
imp 4083 79
imp 4084 79
all 4085
imp 4086 79
imp 4087 428
imp 4088 79
imp 4089 79
imp 152 4090
imp 4091 79
imp 4092 79
all 4093
imp 4094 79
imp 4095 79
all 4096
imp 4097 79
imp 615 4098
all 4099
imp 4100 79
imp 786 4101
imp 4102 79
imp 4103 79
imp 111 4104
imp 4105 79
imp 4106 79
all 4107
imp 4108 79
imp 4109 79
all 4110
imp 4111 79
* 229 3932
s 4113
= 7 4114
imp 4115 79
all 4116
imp 4117 79
v n30
* 1 4114
+ 4120 5
= 4119 4121
imp 4122 79
all 4123
imp 4124 79
imp 4125 79
imp 4118 4126
imp 4127 79
imp 4128 398
imp 4129 79
imp 4130 79
imp 916 4131
imp 4132 79
imp 4133 79
all 4134
imp 4135 79
imp 4136 79
all 4137
imp 4138 79
imp 4139 428
imp 4140 79
imp 4141 79
imp 152 4142
imp 4143 79
imp 4144 79
all 4145
imp 4146 79
imp 4147 79
all 4148
imp 4149 79
imp 615 4150
all 4151
imp 4152 79
imp 320 4153
imp 4154 79
imp 4155 79
imp 111 4156
imp 4157 79
imp 4158 79
all 4159
imp 4160 79
imp 4161 79
all 4162
imp 4163 79
imp 4164 968
imp 4112 4165
imp 4079 4166
imp 4039 4167
imp 3990 4168
all 4169
all 4170
all 4171
all 4172
all 4173
= 514 644
imp 4175 79
all 4176
imp 4177 79
= 137 3819
imp 4179 79
all 4180
imp 4181 79
+ 3824 17
= 3098 4183
imp 4184 79
all 4185
imp 4186 79
imp 4187 79
imp 4182 4188
imp 4189 79
* 115 3436
s 4191
= 7 4192
imp 4193 79
all 4194
imp 4195 79
* 1 4192
+ 4197 5
= 3733 4198
imp 4199 79
all 4200
imp 4201 79
imp 4202 79
imp 4196 4203
imp 4204 79
imp 4205 583
imp 4206 79
imp 4207 79
imp 4190 4208
imp 4209 79
imp 4210 79
all 4211
imp 4212 79
imp 4213 79
all 4214
imp 4215 79
imp 538 4216
imp 1239 4217
all 4218
all 4219
imp 860 3944
imp 4221 79
imp 4222 79
all 4223
imp 4224 79
imp 4225 79
all 4226
imp 4227 79
imp 4228 428
imp 4229 79
imp 4230 79
imp 152 4231
imp 4232 79
imp 4233 79
all 4234
imp 4235 79
imp 4236 79
all 4237
imp 4238 79
imp 615 4239
all 4240
imp 4241 79
imp 786 4242
imp 4243 79
imp 4244 79
imp 111 4245
imp 4246 79
imp 4247 79
all 4248
imp 4249 79
imp 4250 79
all 4251
imp 4252 79
* 229 4119
s 4254
= 7 4255
imp 4256 79
all 4257
imp 4258 79
v n31
* 1 4255
+ 4261 5
= 4260 4262
imp 4263 79
all 4264
imp 4265 79
imp 4266 79
imp 4259 4267
imp 4268 79
imp 4269 398
imp 4270 79
imp 4271 79
imp 916 4272
imp 4273 79
imp 4274 79
all 4275
imp 4276 79
imp 4277 79
all 4278
imp 4279 79
imp 4280 428
imp 4281 79
imp 4282 79
imp 152 4283
imp 4284 79
imp 4285 79
all 4286
imp 4287 79
imp 4288 79
all 4289
imp 4290 79
imp 615 4291
all 4292
imp 4293 79
imp 320 4294
imp 4295 79
imp 4296 79
imp 111 4297
imp 4298 79
imp 4299 79
all 4300
imp 4301 79
imp 4302 79
all 4303
imp 4304 79
imp 4305 968
imp 4253 4306
imp 774 4307
imp 4220 4308
imp 4178 4309
all 4310
all 4311
all 4312
all 4313
all 4314
all 4315
= 137 4011
imp 4317 79
all 4318
imp 4319 79
+ 4016 17
= 3436 4321
imp 4322 79
all 4323
imp 4324 79
imp 4325 79
imp 4320 4326
imp 4327 79
* 115 3733
s 4329
= 7 4330
imp 4331 79
all 4332
imp 4333 79
* 1 4330
+ 4335 5
= 3932 4336
imp 4337 79
all 4338
imp 4339 79
imp 4340 79
imp 4334 4341
imp 4342 79
imp 4343 583
imp 4344 79
imp 4345 79
imp 4328 4346
imp 4347 79
imp 4348 79
all 4349
imp 4350 79
imp 4351 79
all 4352
imp 4353 79
imp 538 4354
imp 523 4355
all 4356
all 4357
imp 860 4131
imp 4359 79
imp 4360 79
all 4361
imp 4362 79
imp 4363 79
all 4364
imp 4365 79
imp 4366 428
imp 4367 79
imp 4368 79
imp 152 4369
imp 4370 79
imp 4371 79
all 4372
imp 4373 79
imp 4374 79
all 4375
imp 4376 79
imp 615 4377
all 4378
imp 4379 79
imp 786 4380
imp 4381 79
imp 4382 79
imp 111 4383
imp 4384 79
imp 4385 79
all 4386
imp 4387 79
imp 4388 79
all 4389
imp 4390 79
* 229 4260
s 4392
= 7 4393
imp 4394 79
all 4395
imp 4396 79
v n32
* 1 4393
+ 4399 5
= 4398 4400
imp 4401 79
all 4402
imp 4403 79
imp 4404 79
imp 4397 4405
imp 4406 79
imp 4407 398
imp 4408 79
imp 4409 79
imp 916 4410
imp 4411 79
imp 4412 79
all 4413
imp 4414 79
imp 4415 79
all 4416
imp 4417 79
imp 4418 428
imp 4419 79
imp 4420 79
imp 152 4421
imp 4422 79
imp 4423 79
all 4424
imp 4425 79
imp 4426 79
all 4427
imp 4428 79
imp 615 4429
all 4430
imp 4431 79
imp 320 4432
imp 4433 79
imp 4434 79
imp 111 4435
imp 4436 79
imp 4437 79
all 4438
imp 4439 79
imp 4440 79
all 4441
imp 4442 79
imp 4443 968
imp 4391 4444
imp 774 4445
imp 4358 4446
imp 518 4447
all 4448
all 4449
all 4450
all 4451
all 4452
all 4453
all 4454
= 137 4192
imp 4456 79
all 4457
imp 4458 79
+ 4197 17
= 3733 4460
imp 4461 79
all 4462
imp 4463 79
imp 4464 79
imp 4459 4465
imp 4466 79
= 4119 564
imp 4468 79
all 4469
imp 4470 79
imp 4471 79
imp 562 4472
imp 4473 79
imp 4474 583
imp 4475 79
imp 4476 79
imp 4467 4477
imp 4478 79
imp 4479 79
all 4480
imp 4481 79
imp 4482 79
all 4483
imp 4484 79
imp 538 4485
imp 523 4486
all 4487
all 4488
imp 860 4272
imp 4490 79
imp 4491 79
all 4492
imp 4493 79
imp 4494 79
all 4495
imp 4496 79
imp 4497 428
imp 4498 79
imp 4499 79
imp 152 4500
imp 4501 79
imp 4502 79
all 4503
imp 4504 79
imp 4505 79
all 4506
imp 4507 79
imp 615 4508
all 4509
imp 4510 79
imp 786 4511
imp 4512 79
imp 4513 79
imp 111 4514
imp 4515 79
imp 4516 79
all 4517
imp 4518 79
imp 4519 79
all 4520
imp 4521 79
v n33
= 4523 924
imp 4524 79
all 4525
imp 4526 79
imp 4527 79
imp 922 4528
imp 4529 79
imp 4530 398
imp 4531 79
imp 4532 79
imp 916 4533
imp 4534 79
imp 4535 79
all 4536
imp 4537 79
imp 4538 79
all 4539
imp 4540 79
imp 4541 428
imp 4542 79
imp 4543 79
imp 152 4544
imp 4545 79
imp 4546 79
all 4547
imp 4548 79
imp 4549 79
all 4550
imp 4551 79
imp 615 4552
all 4553
imp 4554 79
imp 320 4555
imp 4556 79
imp 4557 79
imp 111 4558
imp 4559 79
imp 4560 79
all 4561
imp 4562 79
imp 4563 79
all 4564
imp 4565 79
imp 4566 968
imp 4522 4567
imp 774 4568
imp 4489 4569
imp 518 4570
all 4571
all 4572
all 4573
all 4574
all 4575
all 4576
all 4577
all 4578
= 137 4330
imp 4580 79
all 4581
imp 4582 79
+ 4335 17
= 3932 4584
imp 4585 79
all 4586
imp 4587 79
imp 4588 79
imp 4583 4589
imp 4590 79
imp 4591 586
imp 4592 79
imp 4593 79
all 4594
imp 4595 79
imp 4596 79
all 4597
imp 4598 79
imp 538 4599
imp 523 4600
all 4601
all 4602
imp 860 4410
imp 4604 79
imp 4605 79
all 4606
imp 4607 79
imp 4608 79
all 4609
imp 4610 79
imp 4611 428
imp 4612 79
imp 4613 79
imp 152 4614
imp 4615 79
imp 4616 79
all 4617
imp 4618 79
imp 4619 79
all 4620
imp 4621 79
imp 615 4622
all 4623
imp 4624 79
imp 786 4625
imp 4626 79
imp 4627 79
imp 111 4628
imp 4629 79
imp 4630 79
all 4631
imp 4632 79
imp 4633 79
all 4634
imp 4635 79
imp 4636 969
imp 774 4637
imp 4603 4638
imp 518 4639
all 4640
all 4641
all 4642
all 4643
all 4644
all 4645
all 4646
all 4647
all 4648
= 4119 548
imp 4650 79
all 4651
imp 4652 79
imp 4653 79
imp 545 4654
imp 4655 79
imp 4656 586
imp 4657 79
imp 4658 79
all 4659
imp 4660 79
imp 4661 79
all 4662
imp 4663 79
imp 538 4664
imp 523 4665
all 4666
all 4667
= 4523 868
imp 4669 79
all 4670
imp 4671 79
imp 4672 79
imp 866 4673
imp 4674 79
imp 4675 398
imp 4676 79
imp 4677 79
imp 860 4678
imp 4679 79
imp 4680 79
all 4681
imp 4682 79
imp 4683 79
all 4684
imp 4685 79
imp 4686 428
imp 4687 79
imp 4688 79
imp 152 4689
imp 4690 79
imp 4691 79
all 4692
imp 4693 79
imp 4694 79
all 4695
imp 4696 79
imp 615 4697
all 4698
imp 4699 79
imp 786 4700
imp 4701 79
imp 4702 79
imp 111 4703
imp 4704 79
imp 4705 79
all 4706
imp 4707 79
imp 4708 79
all 4709
imp 4710 79
imp 4711 969
imp 774 4712
imp 4668 4713
imp 518 4714
all 4715
all 4716
all 4717
all 4718
all 4719
all 4720
all 4721
all 4722
all 4723
all 4724
mp 985 1769 1769
spec 984 170 4726
spec 4725 556 4727
spec 4649 546 4728
spec 4579 539 4729
spec 4455 268 4730
spec 4316 297 4731
spec 4174 611 4732
spec 3986 156 4733
spec 3786 156 4734
spec 3488 114 4735
spec 3150 5 4736
spec 2819 17 4737
mp 2532 4738 1769
mp 2527 4739 1769
mp 2463 4740 1769
mp 2368 4741 1769
mp 2342 4742 1769
refl 114
law 4744
subst 2297 114 1488 4743 4745
= 611 363
imp 4747 79
all 4748
imp 4749 79
imp 4750 79
= 1202 2125
imp 4752 79
all 4753
imp 4754 79
+ 2130 156
= 17 4756
imp 4757 79
all 4758
imp 4759 79
imp 4760 79
imp 4755 4761
imp 4762 79
imp 2083 1883
imp 4764 79
imp 4765 79
all 4766
imp 4767 79
imp 4768 79
all 4769
imp 4770 79
imp 4771 428
imp 4772 79
imp 4773 79
imp 152 4774
imp 4775 79
imp 4776 79
all 4777
imp 4778 79
imp 4779 79
all 4780
imp 4781 79
imp 2142 4782
all 4783
imp 4784 79
imp 4763 4785
imp 4786 79
imp 4787 79
imp 111 4788
imp 4789 79
imp 4790 79
all 4791
imp 4792 79
imp 4793 79
all 4794
imp 4795 79
= 77 519
imp 4797 79
all 4798
imp 4799 79
= 137 3431
imp 4801 79
all 4802
imp 4803 79
+ 3437 17
= 3436 4805
imp 4806 79
all 4807
imp 4808 79
imp 4809 79
imp 4804 4810
imp 4811 79
imp 4812 1099
imp 4813 79
imp 4814 79
all 4815
imp 4816 79
imp 4817 79
all 4818
imp 4819 79
imp 4820 428
imp 4821 79
imp 4822 79
imp 152 4823
imp 4824 79
imp 4825 79
all 4826
imp 4827 79
imp 4828 79
all 4829
imp 4830 79
imp 1013 4831
all 4832
imp 4833 79
imp 1009 4834
imp 4835 79
imp 4836 79
imp 111 4837
imp 4838 79
imp 4839 79
all 4840
imp 4841 79
imp 4842 79
all 4843
imp 4844 79
= 137 2764
imp 4846 79
all 4847
imp 4848 79
+ 2769 17
= 1921 4850
imp 4851 79
all 4852
imp 4853 79
imp 4854 79
imp 4849 4855
imp 4856 79
imp 4857 1099
imp 4858 79
imp 4859 79
all 4860
imp 4861 79
imp 4862 79
all 4863
imp 4864 79
imp 4865 428
imp 4866 79
imp 4867 79
imp 152 4868
imp 4869 79
imp 4870 79
all 4871
imp 4872 79
imp 4873 79
all 4874
imp 4875 79
imp 1013 4876
all 4877
imp 4878 79
imp 1144 4879
imp 4880 79
imp 4881 79
imp 111 4882
imp 4883 79
imp 4884 79
all 4885
imp 4886 79
imp 4887 79
all 4888
imp 4889 79
* 17 170
+ 1 4891
= 5 4892
imp 4890 4893
imp 4845 4894
imp 4800 4895
all 4896
all 4897
all 4898
= 173 611
imp 4900 79
all 4901
imp 4902 79
= 173 297
imp 4904 79
all 4905
imp 4906 79
= 297 363
imp 4908 79
all 4909
imp 4910 79
imp 4911 79
= 77 153
imp 4913 79
all 4914
imp 4915 79
= 137 3728
imp 4917 79
all 4918
imp 4919 79
+ 3734 17
= 3733 4921
imp 4922 79
all 4923
imp 4924 79
imp 4925 79
imp 4920 4926
imp 4927 79
imp 4928 1099
imp 4929 79
imp 4930 79
all 4931
imp 4932 79
imp 4933 79
all 4934
imp 4935 79
imp 4936 428
imp 4937 79
imp 4938 79
imp 152 4939
imp 4940 79
imp 4941 79
all 4942
imp 4943 79
imp 4944 79
all 4945
imp 4946 79
imp 1013 4947
all 4948
imp 4949 79
imp 1009 4950
imp 4951 79
imp 4952 79
imp 111 4953
imp 4954 79
imp 4955 79
all 4956
imp 4957 79
imp 4958 79
all 4959
imp 4960 79
= 137 3093
imp 4962 79
all 4963
imp 4964 79
+ 3099 17
= 3098 4966
imp 4967 79
all 4968
imp 4969 79
imp 4970 79
imp 4965 4971
imp 4972 79
imp 4973 1099
imp 4974 79
imp 4975 79
all 4976
imp 4977 79
imp 4978 79
all 4979
imp 4980 79
imp 4981 428
imp 4982 79
imp 4983 79
imp 152 4984
imp 4985 79
imp 4986 79
all 4987
imp 4988 79
imp 4989 79
all 4990
imp 4991 79
imp 1013 4992
all 4993
imp 4994 79
imp 1144 4995
imp 4996 79
imp 4997 79
imp 111 4998
imp 4999 79
imp 5000 79
all 5001
imp 5002 79
imp 5003 79
all 5004
imp 5005 79
* 17 539
+ 1 5007
= 5 5008
imp 5006 5009
imp 4961 5010
imp 4916 5011
all 5012
all 5013
all 5014
= 2369 2604
imp 5016 79
all 5017
imp 5018 79
+ 2609 611
= 17 5020
imp 5021 79
all 5022
imp 5023 79
imp 5024 79
imp 5019 5025
imp 5026 79
imp 2717 2780
imp 5028 79
imp 5029 79
all 5030
imp 5031 79
imp 5032 79
all 5033
imp 5034 79
imp 5035 428
imp 5036 79
imp 5037 79
imp 152 5038
imp 5039 79
imp 5040 79
all 5041
imp 5042 79
imp 5043 79
all 5044
imp 5045 79
imp 2621 5046
all 5047
imp 5048 79
imp 5027 5049
imp 5050 79
imp 5051 79
imp 111 5052
imp 5053 79
imp 5054 79
all 5055
imp 5056 79
imp 5057 79
all 5058
imp 5059 79
= 1202 2604
imp 5061 79
all 5062
imp 5063 79
+ 2609 156
= 17 5065
imp 5066 79
all 5067
imp 5068 79
imp 5069 79
imp 5064 5070
imp 5071 79
imp 5072 2802
imp 5073 79
imp 5074 79
imp 111 5075
imp 5076 79
imp 5077 79
all 5078
imp 5079 79
imp 5080 79
all 5081
imp 5082 79
imp 2621 2273
all 5084
imp 5085 79
imp 2762 5086
imp 5087 79
imp 5088 79
imp 111 5089
imp 5090 79
imp 5091 79
all 5092
imp 5093 79
imp 5094 79
all 5095
imp 5096 79
+ 17 76
= 514 5098
imp 5097 5099
imp 2750 5100
imp 5083 5101
imp 5060 5102
imp 5015 5103
imp 4912 5104
imp 4907 5105
= 173 168
imp 5107 79
all 5108
imp 5109 79
= 168 363
imp 5111 79
all 5112
imp 5113 79
imp 5114 79
= 77 268
imp 5116 79
all 5117
imp 5118 79
= 137 3927
imp 5120 79
all 5121
imp 5122 79
+ 3933 17
= 3932 5124
imp 5125 79
all 5126
imp 5127 79
imp 5128 79
imp 5123 5129
imp 5130 79
imp 5131 1099
imp 5132 79
imp 5133 79
all 5134
imp 5135 79
imp 5136 79
all 5137
imp 5138 79
imp 5139 428
imp 5140 79
imp 5141 79
imp 152 5142
imp 5143 79
imp 5144 79
all 5145
imp 5146 79
imp 5147 79
all 5148
imp 5149 79
imp 1013 5150
all 5151
imp 5152 79
imp 1009 5153
imp 5154 79
imp 5155 79
imp 111 5156
imp 5157 79
imp 5158 79
all 5159
imp 5160 79
imp 5161 79
all 5162
imp 5163 79
imp 1144 4834
imp 5165 79
imp 5166 79
imp 111 5167
imp 5168 79
imp 5169 79
all 5170
imp 5171 79
imp 5172 79
all 5173
imp 5174 79
* 17 546
+ 1 5176
= 5 5177
imp 5175 5178
imp 5164 5179
imp 5119 5180
all 5181
all 5182
all 5183
= 2602 689
imp 5185 79
all 5186
imp 5187 79
+ 694 297
= 17 5189
imp 5190 79
all 5191
imp 5192 79
imp 5193 79
imp 5188 5194
imp 5195 79
imp 3041 3110
imp 5197 79
imp 5198 79
all 5199
imp 5200 79
imp 5201 79
all 5202
imp 5203 79
imp 5204 428
imp 5205 79
imp 5206 79
imp 152 5207
imp 5208 79
imp 5209 79
all 5210
imp 5211 79
imp 5212 79
all 5213
imp 5214 79
imp 2902 5215
all 5216
imp 5217 79
imp 5196 5218
imp 5219 79
imp 5220 79
imp 111 5221
imp 5222 79
imp 5223 79
all 5224
imp 5225 79
imp 5226 79
all 5227
imp 5228 79
= 2369 689
imp 5230 79
all 5231
imp 5232 79
+ 694 611
= 17 5234
imp 5235 79
all 5236
imp 5237 79
imp 5238 79
imp 5233 5239
imp 5240 79
imp 5241 3132
imp 5242 79
imp 5243 79
imp 111 5244
imp 5245 79
imp 5246 79
all 5247
imp 5248 79
imp 5249 79
all 5250
imp 5251 79
imp 3091 1883
imp 5253 79
imp 5254 79
all 5255
imp 5256 79
imp 5257 79
all 5258
imp 5259 79
imp 5260 428
imp 5261 79
imp 5262 79
imp 152 5263
imp 5264 79
imp 5265 79
all 5266
imp 5267 79
imp 5268 79
all 5269
imp 5270 79
imp 2902 5271
all 5272
imp 5273 79
imp 3086 5274
imp 5275 79
imp 5276 79
imp 111 5277
imp 5278 79
imp 5279 79
all 5280
imp 5281 79
imp 5282 79
all 5283
imp 5284 79
+ 5 114
= 637 5286
imp 5285 5287
imp 3074 5288
imp 5252 5289
imp 5229 5290
imp 5184 5291
imp 5115 5292
imp 5110 5293
all 5294
= 173 519
imp 5296 79
all 5297
imp 5298 79
= 519 363
imp 5300 79
all 5301
imp 5302 79
imp 5303 79
= 77 556
imp 5305 79
all 5306
imp 5307 79
= 137 4114
imp 5309 79
all 5310
imp 5311 79
+ 4120 17
= 4119 5313
imp 5314 79
all 5315
imp 5316 79
imp 5317 79
imp 5312 5318
imp 5319 79
imp 5320 1099
imp 5321 79
imp 5322 79
all 5323
imp 5324 79
imp 5325 79
all 5326
imp 5327 79
imp 5328 428
imp 5329 79
imp 5330 79
imp 152 5331
imp 5332 79
imp 5333 79
all 5334
imp 5335 79
imp 5336 79
all 5337
imp 5338 79
imp 1013 5339
all 5340
imp 5341 79
imp 1009 5342
imp 5343 79
imp 5344 79
imp 111 5345
imp 5346 79
imp 5347 79
all 5348
imp 5349 79
imp 5350 79
all 5351
imp 5352 79
imp 1144 4950
imp 5354 79
imp 5355 79
imp 111 5356
imp 5357 79
imp 5358 79
all 5359
imp 5360 79
imp 5361 79
all 5362
imp 5363 79
* 17 231
+ 1 5365
= 5 5366
imp 5364 5367
imp 5353 5368
imp 5308 5369
all 5370
all 5371
all 5372
= 2886 271
imp 5374 79
all 5375
imp 5376 79
+ 276 168
= 17 5378
imp 5379 79
all 5380
imp 5381 79
imp 5382 79
imp 5377 5383
imp 5384 79
imp 3379 3448
imp 5386 79
imp 5387 79
all 5388
imp 5389 79
imp 5390 79
all 5391
imp 5392 79
imp 5393 428
imp 5394 79
imp 5395 79
imp 152 5396
imp 5397 79
imp 5398 79
all 5399
imp 5400 79
imp 5401 79
all 5402
imp 5403 79
imp 3228 5404
all 5405
imp 5406 79
imp 5385 5407
imp 5408 79
imp 5409 79
imp 111 5410
imp 5411 79
imp 5412 79
all 5413
imp 5414 79
imp 5415 79
all 5416
imp 5417 79
imp 3224 3470
imp 5419 79
imp 5420 79
imp 111 5421
imp 5422 79
imp 5423 79
all 5424
imp 5425 79
imp 5426 79
all 5427
imp 5428 79
imp 3429 2780
imp 5430 79
imp 5431 79
all 5432
imp 5433 79
imp 5434 79
all 5435
imp 5436 79
imp 5437 428
imp 5438 79
imp 5439 79
imp 152 5440
imp 5441 79
imp 5442 79
all 5443
imp 5444 79
imp 5445 79
all 5446
imp 5447 79
imp 3228 5448
all 5449
imp 5450 79
imp 3424 5451
imp 5452 79
imp 5453 79
imp 111 5454
imp 5455 79
imp 5456 79
all 5457
imp 5458 79
imp 5459 79
all 5460
imp 5461 79
= 163 1488
imp 5462 5463
imp 3412 5464
imp 5429 5465
imp 5418 5466
imp 5373 5467
imp 5304 5468
imp 5299 5469
all 5470
all 5471
= 173 153
imp 5473 79
all 5474
imp 5475 79
= 153 363
imp 5477 79
all 5478
imp 5479 79
imp 5480 79
= 77 170
imp 5482 79
all 5483
imp 5484 79
= 137 4255
imp 5486 79
all 5487
imp 5488 79
+ 4261 17
= 4260 5490
imp 5491 79
all 5492
imp 5493 79
imp 5494 79
imp 5489 5495
imp 5496 79
imp 5497 1099
imp 5498 79
imp 5499 79
all 5500
imp 5501 79
imp 5502 79
all 5503
imp 5504 79
imp 5505 428
imp 5506 79
imp 5507 79
imp 152 5508
imp 5509 79
imp 5510 79
all 5511
imp 5512 79
imp 5513 79
all 5514
imp 5515 79
imp 1013 5516
all 5517
imp 5518 79
imp 1009 5519
imp 5520 79
imp 5521 79
imp 111 5522
imp 5523 79
imp 5524 79
all 5525
imp 5526 79
imp 5527 79
all 5528
imp 5529 79
imp 1144 5153
imp 5531 79
imp 5532 79
imp 111 5533
imp 5534 79
imp 5535 79
all 5536
imp 5537 79
imp 5538 79
all 5539
imp 5540 79
* 17 652
+ 1 5542
= 5 5543
imp 5541 5544
imp 5530 5545
imp 5485 5546
all 5547
all 5548
all 5549
* 787 5
s 5551
= 1202 5552
imp 5553 79
all 5554
imp 5555 79
* 1 5552
+ 5557 156
= 17 5558
imp 5559 79
all 5560
imp 5561 79
imp 5562 79
imp 5556 5563
imp 5564 79
= 7 170
imp 5566 79
all 5567
imp 5568 79
imp 3688 3745
imp 5570 79
imp 5571 79
all 5572
imp 5573 79
imp 5574 79
all 5575
imp 5576 79
imp 5577 428
imp 5578 79
imp 5579 79
imp 152 5580
imp 5581 79
imp 5582 79
all 5583
imp 5584 79
imp 5585 79
all 5586
imp 5587 79
imp 5569 5588
all 5589
imp 5590 79
imp 5565 5591
imp 5592 79
imp 5593 79
imp 111 5594
imp 5595 79
imp 5596 79
all 5597
imp 5598 79
imp 5599 79
all 5600
imp 5601 79
= 230 5552
imp 5603 79
all 5604
imp 5605 79
+ 5557 131
= 17 5607
imp 5608 79
all 5609
imp 5610 79
imp 5611 79
imp 5606 5612
imp 5613 79
imp 5569 3764
all 5615
imp 5616 79
imp 5614 5617
imp 5618 79
imp 5619 79
imp 111 5620
imp 5621 79
imp 5622 79
all 5623
imp 5624 79
imp 5625 79
all 5626
imp 5627 79
= 267 5552
imp 5629 79
all 5630
imp 5631 79
+ 5557 114
= 17 5633
imp 5634 79
all 5635
imp 5636 79
imp 5637 79
imp 5632 5638
imp 5639 79
imp 5569 3707
all 5641
imp 5642 79
imp 5640 5643
imp 5644 79
imp 5645 79
imp 111 5646
imp 5647 79
imp 5648 79
all 5649
imp 5650 79
imp 5651 79
all 5652
imp 5653 79
= 113 5552
imp 5655 79
all 5656
imp 5657 79
+ 5557 76
= 17 5659
imp 5660 79
all 5661
imp 5662 79
imp 5663 79
imp 5658 5664
imp 5665 79
imp 3726 3110
imp 5667 79
imp 5668 79
all 5669
imp 5670 79
imp 5671 79
all 5672
imp 5673 79
imp 5674 428
imp 5675 79
imp 5676 79
imp 152 5677
imp 5678 79
imp 5679 79
all 5680
imp 5681 79
imp 5682 79
all 5683
imp 5684 79
imp 5569 5685
all 5686
imp 5687 79
imp 5666 5688
imp 5689 79
imp 5690 79
imp 111 5691
imp 5692 79
imp 5693 79
all 5694
imp 5695 79
imp 5696 79
all 5697
imp 5698 79
imp 5699 1489
imp 5654 5700
imp 5628 5701
imp 5602 5702
imp 5550 5703
imp 5481 5704
imp 5476 5705
all 5706
all 5707
all 5708
= 173 268
imp 5710 79
all 5711
imp 5712 79
= 268 363
imp 5714 79
all 5715
imp 5716 79
imp 5717 79
= 77 539
imp 5719 79
all 5720
imp 5721 79
= 137 4393
imp 5723 79
all 5724
imp 5725 79
+ 4399 17
= 4398 5727
imp 5728 79
all 5729
imp 5730 79
imp 5731 79
imp 5726 5732
imp 5733 79
imp 5734 1099
imp 5735 79
imp 5736 79
all 5737
imp 5738 79
imp 5739 79
all 5740
imp 5741 79
imp 5742 428
imp 5743 79
imp 5744 79
imp 152 5745
imp 5746 79
imp 5747 79
all 5748
imp 5749 79
imp 5750 79
all 5751
imp 5752 79
imp 1013 5753
all 5754
imp 5755 79
imp 1009 5756
imp 5757 79
imp 5758 79
imp 111 5759
imp 5760 79
imp 5761 79
all 5762
imp 5763 79
imp 5764 79
all 5765
imp 5766 79
imp 1144 5342
imp 5768 79
imp 5769 79
imp 111 5770
imp 5771 79
imp 5772 79
all 5773
imp 5774 79
imp 5775 79
all 5776
imp 5777 79
imp 5778 1195
imp 5767 5779
imp 5722 5780
all 5781
all 5782
all 5783
* 1223 5
s 5785
= 1202 5786
imp 5787 79
all 5788
imp 5789 79
* 1 5786
+ 5791 156
= 17 5792
imp 5793 79
all 5794
imp 5795 79
imp 5796 79
imp 5790 5797
imp 5798 79
= 7 539
imp 5800 79
all 5801
imp 5802 79
+ 1243 1
= 5804 156
imp 5805 79
all 5806
imp 5807 79
imp 5808 161
= 163 644
imp 5810 79
all 5811
imp 5812 79
= 169 1670
= 137 3733
imp 5815 79
all 5816
imp 5817 79
imp 5818 225
all 5819
all 5820
s 3098
* 5822 5
s 5823
= 230 5824
imp 5825 79
all 5826
imp 5827 79
* 1 5824
+ 5829 131
= 17 5830
imp 5831 79
all 5832
imp 5833 79
imp 5834 79
imp 5828 5835
imp 5836 79
imp 5837 79
imp 5821 5838
imp 5839 79
imp 5840 79
imp 185 5841
imp 5842 79
imp 5843 79
all 5844
imp 5845 79
imp 5846 79
all 5847
imp 5848 79
imp 5849 341
imp 5850 79
imp 5851 79
imp 5814 5852
imp 5853 79
imp 5854 79
all 5855
imp 5856 79
imp 5857 79
all 5858
imp 5859 79
imp 5860 79
all 5861
imp 5862 79
imp 5863 79
all 5864
imp 5865 79
imp 5813 5866
imp 5867 79
imp 5809 5868
imp 5869 79
imp 5870 376
imp 5871 79
imp 5872 79
all 5873
imp 5874 79
imp 5875 3944
imp 5876 79
imp 5877 79
all 5878
imp 5879 79
imp 5880 79
all 5881
imp 5882 79
imp 5883 428
imp 5884 79
imp 5885 79
imp 152 5886
imp 5887 79
imp 5888 79
all 5889
imp 5890 79
imp 5891 79
all 5892
imp 5893 79
imp 5803 5894
all 5895
imp 5896 79
imp 5799 5897
imp 5898 79
imp 5899 79
imp 111 5900
imp 5901 79
imp 5902 79
all 5903
imp 5904 79
imp 5905 79
all 5906
imp 5907 79
= 230 5786
imp 5909 79
all 5910
imp 5911 79
+ 5791 131
= 17 5913
imp 5914 79
all 5915
imp 5916 79
imp 5917 79
imp 5912 5918
imp 5919 79
imp 5870 467
imp 5921 79
imp 5922 79
all 5923
imp 5924 79
imp 5925 3944
imp 5926 79
imp 5927 79
all 5928
imp 5929 79
imp 5930 79
all 5931
imp 5932 79
imp 5933 428
imp 5934 79
imp 5935 79
imp 152 5936
imp 5937 79
imp 5938 79
all 5939
imp 5940 79
imp 5941 79
all 5942
imp 5943 79
imp 5803 5944
all 5945
imp 5946 79
imp 5920 5947
imp 5948 79
imp 5949 79
imp 111 5950
imp 5951 79
imp 5952 79
all 5953
imp 5954 79
imp 5955 79
all 5956
imp 5957 79
= 267 5786
imp 5959 79
all 5960
imp 5961 79
+ 5791 114
= 17 5963
imp 5964 79
all 5965
imp 5966 79
imp 5967 79
imp 5962 5968
imp 5969 79
imp 5875 3448
imp 5971 79
imp 5972 79
all 5973
imp 5974 79
imp 5975 79
all 5976
imp 5977 79
imp 5978 428
imp 5979 79
imp 5980 79
imp 152 5981
imp 5982 79
imp 5983 79
all 5984
imp 5985 79
imp 5986 79
all 5987
imp 5988 79
imp 5803 5989
all 5990
imp 5991 79
imp 5970 5992
imp 5993 79
imp 5994 79
imp 111 5995
imp 5996 79
imp 5997 79
all 5998
imp 5999 79
imp 6000 79
all 6001
imp 6002 79
= 113 5786
imp 6004 79
all 6005
imp 6006 79
+ 5791 76
= 17 6008
imp 6009 79
all 6010
imp 6011 79
imp 6012 79
imp 6007 6013
imp 6014 79
imp 5925 3448
imp 6016 79
imp 6017 79
all 6018
imp 6019 79
imp 6020 79
all 6021
imp 6022 79
imp 6023 428
imp 6024 79
imp 6025 79
imp 152 6026
imp 6027 79
imp 6028 79
all 6029
imp 6030 79
imp 6031 79
all 6032
imp 6033 79
imp 5803 6034
all 6035
imp 6036 79
imp 6015 6037
imp 6038 79
imp 6039 79
imp 111 6040
imp 6041 79
imp 6042 79
all 6043
imp 6044 79
imp 6045 79
all 6046
imp 6047 79
imp 6048 1489
imp 6003 6049
imp 5958 6050
imp 5908 6051
imp 5784 6052
imp 5718 6053
imp 5713 6054
all 6055
all 6056
all 6057
all 6058
* 229 4398
s 6060
= 137 6061
imp 6062 79
all 6063
imp 6064 79
* 1 6061
+ 6066 17
= 4523 6067
imp 6068 79
all 6069
imp 6070 79
imp 6071 79
imp 6065 6072
imp 6073 79
imp 6074 1099
imp 6075 79
imp 6076 79
all 6077
imp 6078 79
imp 6079 79
all 6080
imp 6081 79
imp 6082 428
imp 6083 79
imp 6084 79
imp 152 6085
imp 6086 79
imp 6087 79
all 6088
imp 6089 79
imp 6090 79
all 6091
imp 6092 79
imp 1013 6093
all 6094
imp 6095 79
imp 1009 6096
imp 6097 79
imp 6098 79
imp 111 6099
imp 6100 79
imp 6101 79
all 6102
imp 6103 79
imp 6104 79
all 6105
imp 6106 79
imp 1144 5519
imp 6108 79
imp 6109 79
imp 111 6110
imp 6111 79
imp 6112 79
all 6113
imp 6114 79
imp 6115 79
all 6116
imp 6117 79
imp 6118 1195
imp 6107 6119
imp 994 6120
all 6121
all 6122
all 6123
imp 1296 4131
imp 6125 79
imp 6126 79
all 6127
imp 6128 79
imp 6129 79
all 6130
imp 6131 79
imp 6132 428
imp 6133 79
imp 6134 79
imp 152 6135
imp 6136 79
imp 6137 79
all 6138
imp 6139 79
imp 6140 79
all 6141
imp 6142 79
imp 1222 6143
all 6144
imp 6145 79
imp 1218 6146
imp 6147 79
imp 6148 79
imp 111 6149
imp 6150 79
imp 6151 79
all 6152
imp 6153 79
imp 6154 79
all 6155
imp 6156 79
imp 1346 4131
imp 6158 79
imp 6159 79
all 6160
imp 6161 79
imp 6162 79
all 6163
imp 6164 79
imp 6165 428
imp 6166 79
imp 6167 79
imp 152 6168
imp 6169 79
imp 6170 79
all 6171
imp 6172 79
imp 6173 79
all 6174
imp 6175 79
imp 1222 6176
all 6177
imp 6178 79
imp 1341 6179
imp 6180 79
imp 6181 79
imp 111 6182
imp 6183 79
imp 6184 79
all 6185
imp 6186 79
imp 6187 79
all 6188
imp 6189 79
imp 1296 3745
imp 6191 79
imp 6192 79
all 6193
imp 6194 79
imp 6195 79
all 6196
imp 6197 79
imp 6198 428
imp 6199 79
imp 6200 79
imp 152 6201
imp 6202 79
imp 6203 79
all 6204
imp 6205 79
imp 6206 79
all 6207
imp 6208 79
imp 1222 6209
all 6210
imp 6211 79
imp 1391 6212
imp 6213 79
imp 6214 79
imp 111 6215
imp 6216 79
imp 6217 79
all 6218
imp 6219 79
imp 6220 79
all 6221
imp 6222 79
imp 1346 3745
imp 6224 79
imp 6225 79
all 6226
imp 6227 79
imp 6228 79
all 6229
imp 6230 79
imp 6231 428
imp 6232 79
imp 6233 79
imp 152 6234
imp 6235 79
imp 6236 79
all 6237
imp 6238 79
imp 6239 79
all 6240
imp 6241 79
imp 1222 6242
all 6243
imp 6244 79
imp 1454 6245
imp 6246 79
imp 6247 79
imp 111 6248
imp 6249 79
imp 6250 79
all 6251
imp 6252 79
imp 6253 79
all 6254
imp 6255 79
imp 6256 1489
imp 6223 6257
imp 6190 6258
imp 6157 6259
imp 6124 6260
imp 370 6261
imp 990 6262
all 6263
all 6264
all 6265
all 6266
all 6267
* 229 4523
s 6269
= 137 6270
imp 6271 79
all 6272
imp 6273 79
v n34
* 1 6270
+ 6276 17
= 6275 6277
imp 6278 79
all 6279
imp 6280 79
imp 6281 79
imp 6274 6282
imp 6283 79
imp 6284 1099
imp 6285 79
imp 6286 79
all 6287
imp 6288 79
imp 6289 79
all 6290
imp 6291 79
imp 6292 428
imp 6293 79
imp 6294 79
imp 152 6295
imp 6296 79
imp 6297 79
all 6298
imp 6299 79
imp 6300 79
all 6301
imp 6302 79
imp 1013 6303
all 6304
imp 6305 79
imp 1009 6306
imp 6307 79
imp 6308 79
imp 111 6309
imp 6310 79
imp 6311 79
all 6312
imp 6313 79
imp 6314 79
all 6315
imp 6316 79
= 4398 1152
imp 6318 79
all 6319
imp 6320 79
imp 6321 79
imp 1150 6322
imp 6323 79
imp 6324 1099
imp 6325 79
imp 6326 79
all 6327
imp 6328 79
imp 6329 79
all 6330
imp 6331 79
imp 6332 428
imp 6333 79
imp 6334 79
imp 152 6335
imp 6336 79
imp 6337 79
all 6338
imp 6339 79
imp 6340 79
all 6341
imp 6342 79
imp 1013 6343
all 6344
imp 6345 79
imp 1144 6346
imp 6347 79
imp 6348 79
imp 111 6349
imp 6350 79
imp 6351 79
all 6352
imp 6353 79
imp 6354 79
all 6355
imp 6356 79
imp 6357 1195
imp 6317 6358
imp 994 6359
all 6360
all 6361
all 6362
imp 1296 4272
imp 6364 79
imp 6365 79
all 6366
imp 6367 79
imp 6368 79
all 6369
imp 6370 79
imp 6371 428
imp 6372 79
imp 6373 79
imp 152 6374
imp 6375 79
imp 6376 79
all 6377
imp 6378 79
imp 6379 79
all 6380
imp 6381 79
imp 1222 6382
all 6383
imp 6384 79
imp 1218 6385
imp 6386 79
imp 6387 79
imp 111 6388
imp 6389 79
imp 6390 79
all 6391
imp 6392 79
imp 6393 79
all 6394
imp 6395 79
imp 1346 4272
imp 6397 79
imp 6398 79
all 6399
imp 6400 79
imp 6401 79
all 6402
imp 6403 79
imp 6404 428
imp 6405 79
imp 6406 79
imp 152 6407
imp 6408 79
imp 6409 79
all 6410
imp 6411 79
imp 6412 79
all 6413
imp 6414 79
imp 1222 6415
all 6416
imp 6417 79
imp 1341 6418
imp 6419 79
imp 6420 79
imp 111 6421
imp 6422 79
imp 6423 79
all 6424
imp 6425 79
imp 6426 79
all 6427
imp 6428 79
= 3932 1399
imp 6430 79
all 6431
imp 6432 79
imp 6433 79
imp 1397 6434
imp 6435 79
imp 6436 398
imp 6437 79
imp 6438 79
imp 1296 6439
imp 6440 79
imp 6441 79
all 6442
imp 6443 79
imp 6444 79
all 6445
imp 6446 79
imp 6447 428
imp 6448 79
imp 6449 79
imp 152 6450
imp 6451 79
imp 6452 79
all 6453
imp 6454 79
imp 6455 79
all 6456
imp 6457 79
imp 1222 6458
all 6459
imp 6460 79
imp 1391 6461
imp 6462 79
imp 6463 79
imp 111 6464
imp 6465 79
imp 6466 79
all 6467
imp 6468 79
imp 6469 79
all 6470
imp 6471 79
imp 1346 6439
imp 6473 79
imp 6474 79
all 6475
imp 6476 79
imp 6477 79
all 6478
imp 6479 79
imp 6480 428
imp 6481 79
imp 6482 79
imp 152 6483
imp 6484 79
imp 6485 79
all 6486
imp 6487 79
imp 6488 79
all 6489
imp 6490 79
imp 1222 6491
all 6492
imp 6493 79
imp 1454 6494
imp 6495 79
imp 6496 79
imp 111 6497
imp 6498 79
imp 6499 79
all 6500
imp 6501 79
imp 6502 79
all 6503
imp 6504 79
imp 6505 1489
imp 6472 6506
imp 6429 6507
imp 6396 6508
imp 6363 6509
imp 370 6510
imp 990 6511
all 6512
all 6513
all 6514
all 6515
all 6516
all 6517
* 229 6275
s 6519
= 137 6520
imp 6521 79
all 6522
imp 6523 79
v n35
* 1 6520
+ 6526 17
= 6525 6527
imp 6528 79
all 6529
imp 6530 79
imp 6531 79
imp 6524 6532
imp 6533 79
imp 6534 1099
imp 6535 79
imp 6536 79
all 6537
imp 6538 79
imp 6539 79
all 6540
imp 6541 79
imp 6542 428
imp 6543 79
imp 6544 79
imp 152 6545
imp 6546 79
imp 6547 79
all 6548
imp 6549 79
imp 6550 79
all 6551
imp 6552 79
imp 1013 6553
all 6554
imp 6555 79
imp 1009 6556
imp 6557 79
imp 6558 79
imp 111 6559
imp 6560 79
imp 6561 79
all 6562
imp 6563 79
imp 6564 79
all 6565
imp 6566 79
imp 6567 1196
imp 994 6568
all 6569
all 6570
all 6571
imp 1296 4410
imp 6573 79
imp 6574 79
all 6575
imp 6576 79
imp 6577 79
all 6578
imp 6579 79
imp 6580 428
imp 6581 79
imp 6582 79
imp 152 6583
imp 6584 79
imp 6585 79
all 6586
imp 6587 79
imp 6588 79
all 6589
imp 6590 79
imp 1222 6591
all 6592
imp 6593 79
imp 1218 6594
imp 6595 79
imp 6596 79
imp 111 6597
imp 6598 79
imp 6599 79
all 6600
imp 6601 79
imp 6602 79
all 6603
imp 6604 79
imp 1346 4410
imp 6606 79
imp 6607 79
all 6608
imp 6609 79
imp 6610 79
all 6611
imp 6612 79
imp 6613 428
imp 6614 79
imp 6615 79
imp 152 6616
imp 6617 79
imp 6618 79
all 6619
imp 6620 79
imp 6621 79
all 6622
imp 6623 79
imp 1222 6624
all 6625
imp 6626 79
imp 1341 6627
imp 6628 79
imp 6629 79
imp 111 6630
imp 6631 79
imp 6632 79
all 6633
imp 6634 79
imp 6635 79
all 6636
imp 6637 79
imp 6638 1491
imp 6605 6639
imp 6572 6640
imp 370 6641
imp 990 6642
all 6643
all 6644
all 6645
all 6646
all 6647
all 6648
all 6649
v n36
= 6651 1021
imp 6652 79
all 6653
imp 6654 79
imp 6655 79
imp 1019 6656
imp 6657 79
imp 6658 1099
imp 6659 79
imp 6660 79
all 6661
imp 6662 79
imp 6663 79
all 6664
imp 6665 79
imp 6666 428
imp 6667 79
imp 6668 79
imp 152 6669
imp 6670 79
imp 6671 79
all 6672
imp 6673 79
imp 6674 79
all 6675
imp 6676 79
imp 1013 6677
all 6678
imp 6679 79
imp 1009 6680
imp 6681 79
imp 6682 79
imp 111 6683
imp 6684 79
imp 6685 79
all 6686
imp 6687 79
imp 6688 79
all 6689
imp 6690 79
imp 6691 1196
imp 994 6692
all 6693
all 6694
all 6695
imp 1296 4533
imp 6697 79
imp 6698 79
all 6699
imp 6700 79
imp 6701 79
all 6702
imp 6703 79
imp 6704 428
imp 6705 79
imp 6706 79
imp 152 6707
imp 6708 79
imp 6709 79
all 6710
imp 6711 79
imp 6712 79
all 6713
imp 6714 79
imp 1222 6715
all 6716
imp 6717 79
imp 1218 6718
imp 6719 79
imp 6720 79
imp 111 6721
imp 6722 79
imp 6723 79
all 6724
imp 6725 79
imp 6726 79
all 6727
imp 6728 79
imp 1346 4533
imp 6730 79
imp 6731 79
all 6732
imp 6733 79
imp 6734 79
all 6735
imp 6736 79
imp 6737 428
imp 6738 79
imp 6739 79
imp 152 6740
imp 6741 79
imp 6742 79
all 6743
imp 6744 79
imp 6745 79
all 6746
imp 6747 79
imp 1222 6748
all 6749
imp 6750 79
imp 1341 6751
imp 6752 79
imp 6753 79
imp 111 6754
imp 6755 79
imp 6756 79
all 6757
imp 6758 79
imp 6759 79
all 6760
imp 6761 79
imp 6762 1491
imp 6729 6763
imp 6696 6764
imp 370 6765
imp 990 6766
all 6767
all 6768
all 6769
all 6770
all 6771
all 6772
all 6773
all 6774
mp 1506 1769 1769
spec 1505 546 6776
spec 6775 539 6777
spec 6650 170 6778
spec 6518 556 6779
spec 6268 156 6780
spec 6059 153 6781
spec 5709 76 6782
spec 5472 17 6783
spec 5295 5 6784
spec 5106 1 6785
mp 4903 6786 1769
mp 4751 6787 1769
= 77 546
imp 6789 79
all 6790
imp 6791 79
= 155 131
imp 6793 79
all 6794
imp 6795 79
imp 6796 161
= 637 153
imp 6798 79
all 6799
imp 6800 79
= 642 170
imp 259 717
imp 6803 79
imp 6804 79
imp 6802 6805
imp 6806 79
imp 6807 79
all 6808
imp 6809 79
imp 6810 79
all 6811
imp 6812 79
imp 6813 79
all 6814
imp 6815 79
imp 6816 79
all 6817
imp 6818 79
imp 6801 6819
imp 6820 79
imp 6797 6821
imp 6822 79
imp 6823 398
imp 6824 79
imp 6825 79
imp 4928 6826
imp 6827 79
imp 6828 79
all 6829
imp 6830 79
imp 6831 79
all 6832
imp 6833 79
imp 6834 428
imp 6835 79
imp 6836 79
imp 152 6837
imp 6838 79
imp 6839 79
all 6840
imp 6841 79
imp 6842 79
all 6843
imp 6844 79
imp 615 6845
all 6846
imp 6847 79
imp 610 6848
imp 6849 79
imp 6850 79
imp 111 6851
imp 6852 79
imp 6853 79
all 6854
imp 6855 79
imp 6856 79
all 6857
imp 6858 79
imp 4973 6826
imp 6860 79
imp 6861 79
all 6862
imp 6863 79
imp 6864 79
all 6865
imp 6866 79
imp 6867 428
imp 6868 79
imp 6869 79
imp 152 6870
imp 6871 79
imp 6872 79
all 6873
imp 6874 79
imp 6875 79
all 6876
imp 6877 79
imp 615 6878
all 6879
imp 6880 79
imp 320 6881
imp 6882 79
imp 6883 79
imp 111 6884
imp 6885 79
imp 6886 79
all 6887
imp 6888 79
imp 6889 79
all 6890
imp 6891 79
* 76 539
+ 1 6893
= 17 6894
imp 6892 6895
imp 6859 6896
imp 3492 6897
= 267 1777
imp 6899 79
all 6900
imp 6901 79
+ 1782 114
= 17 6903
imp 6904 79
all 6905
imp 6906 79
imp 6907 79
imp 6902 6908
imp 6909 79
imp 5131 741
imp 6911 79
imp 6912 79
all 6913
imp 6914 79
imp 6915 79
all 6916
imp 6917 79
imp 6918 428
imp 6919 79
imp 6920 79
imp 152 6921
imp 6922 79
imp 6923 79
all 6924
imp 6925 79
imp 6926 79
all 6927
imp 6928 79
imp 1794 6929
all 6930
imp 6931 79
imp 6910 6932
imp 6933 79
imp 6934 79
imp 111 6935
imp 6936 79
imp 6937 79
all 6938
imp 6939 79
imp 6940 79
all 6941
imp 6942 79
imp 4812 741
imp 6944 79
imp 6945 79
all 6946
imp 6947 79
imp 6948 79
all 6949
imp 6950 79
imp 6951 428
imp 6952 79
imp 6953 79
imp 152 6954
imp 6955 79
imp 6956 79
all 6957
imp 6958 79
imp 6959 79
all 6960
imp 6961 79
imp 1794 6962
all 6963
imp 6964 79
imp 1790 6965
imp 6966 79
imp 6967 79
imp 111 6968
imp 6969 79
imp 6970 79
all 6971
imp 6972 79
imp 6973 79
all 6974
imp 6975 79
* 114 546
+ 1 6977
= 5 6978
imp 6976 6979
imp 6943 6980
imp 3558 6981
all 6982
= 77 186
imp 6984 79
all 6985
imp 6986 79
imp 6987 5369
all 6988
all 6989
spec 6990 17 1769
spec 6983 5 6991
spec 6898 1 6992
= 514 153
imp 6994 79
all 6995
imp 6996 79
+ 153 1
= 6998 5
imp 6999 79
all 7000
imp 7001 79
= 514 5
imp 7003 79
all 7004
imp 7005 79
imp 7002 7006
imp 6997 7007
= 637 17
imp 7009 79
all 7010
imp 7011 79
= 637 5
imp 7013 79
all 7014
imp 7015 79
imp 86 7016
imp 7012 7017
all 7018
spec 94 17 1769
spec 7019 168 7020
spec 7008 539 7021
mp 4800 7022 1769
mp 3155 7023 1769
mp 6792 6993 7024
mp 4845 7025 1769
mp 4890 7026 1769
intro 7027
intro 7028
intro 7029
gen 7030
gen 7031
gen 7032
mp 4899 6788 7033
mp 4796 7034 1769
mp 2342 7035 1769
mp 2368 7036 1769
mp 2180 7037 1769
mp 1489 1769 7038
intro 7039
imp 4911 5104
imp 4907 7041
imp 5114 5292
imp 5110 7043
all 7044
imp 5303 5468
imp 5299 7046
all 7047
all 7048
imp 5480 5704
imp 5476 7050
all 7051
all 7052
all 7053
imp 5717 6053
imp 5713 7055
all 7056
all 7057
all 7058
all 7059
imp 367 6261
imp 990 7061
all 7062
all 7063
all 7064
all 7065
all 7066
imp 367 6510
imp 990 7068
all 7069
all 7070
all 7071
all 7072
all 7073
all 7074
imp 367 6641
imp 990 7076
all 7077
all 7078
all 7079
all 7080
all 7081
all 7082
all 7083
imp 367 6765
imp 990 7085
all 7086
all 7087
all 7088
all 7089
all 7090
all 7091
all 7092
all 7093
mp 1519 1769 1769
spec 1518 546 7095
spec 7094 539 7096
spec 7084 170 7097
spec 7075 556 7098
spec 7067 156 7099
spec 7060 153 7100
spec 7054 76 7101
spec 7049 17 7102
spec 7045 5 7103
spec 7042 1 7104
mp 4903 7105 1769
mp 4750 7106 1769
mp 4899 7107 7033
mp 4796 7108 1769
mp 2342 7109 1769
mp 2368 7110 1769
mp 2180 7111 1769
mp 1489 1769 7112
intro 7113
mp 4751 7040 7114
intro 7115
dne 7116
subst 2296 1488 114 4746 7117
= 2602 2125
imp 7119 79
all 7120
imp 7121 79
+ 2130 297
= 17 7123
imp 7124 79
all 7125
imp 7126 79
imp 7127 79
imp 7122 7128
imp 7129 79
imp 1159 2430
imp 7131 79
imp 7132 79
all 7133
imp 7134 79
imp 7135 79
all 7136
imp 7137 79
imp 7138 428
imp 7139 79
imp 7140 79
imp 152 7141
imp 7142 79
imp 7143 79
all 7144
imp 7145 79
imp 7146 79
all 7147
imp 7148 79
imp 2142 7149
all 7150
imp 7151 79
imp 7130 7152
imp 7153 79
imp 7154 79
imp 111 7155
imp 7156 79
imp 7157 79
all 7158
imp 7159 79
imp 7160 79
all 7161
imp 7162 79
= 7 2484
imp 7164 79
all 7165
imp 7166 79
+ 2489 5
= 186 7168
imp 7169 79
all 7170
imp 7171 79
imp 7172 79
imp 7167 7173
imp 7174 79
imp 7175 583
imp 7176 79
imp 7177 79
imp 2855 7178
imp 7179 79
imp 7180 79
all 7181
imp 7182 79
imp 7183 79
all 7184
imp 7185 79
imp 2843 7186
imp 2467 7187
all 7188
all 7189
= 7 2558
imp 7191 79
all 7192
imp 7193 79
+ 2563 5
= 644 7195
imp 7196 79
all 7197
imp 7198 79
imp 7199 79
imp 7194 7200
imp 7201 79
imp 7202 583
imp 7203 79
imp 7204 79
imp 3182 7205
imp 7206 79
imp 7207 79
all 7208
imp 7209 79
imp 7210 79
all 7211
imp 7212 79
imp 3170 7213
imp 2541 7214
all 7215
all 7216
= 2886 2604
imp 7218 79
all 7219
imp 7220 79
+ 2609 168
= 17 7222
imp 7223 79
all 7224
imp 7225 79
imp 7226 79
imp 7221 7227
imp 7228 79
imp 3240 2667
imp 7230 79
imp 7231 79
all 7232
imp 7233 79
imp 7234 79
all 7235
imp 7236 79
imp 7237 428
imp 7238 79
imp 7239 79
imp 152 7240
imp 7241 79
imp 7242 79
all 7243
imp 7244 79
imp 7245 79
all 7246
imp 7247 79
imp 2621 7248
all 7249
imp 7250 79
imp 7229 7251
imp 7252 79
imp 7253 79
imp 111 7254
imp 7255 79
imp 7256 79
all 7257
imp 7258 79
imp 7259 79
all 7260
imp 7261 79
= 156 514
imp 5097 7263
imp 5060 7264
imp 7262 7265
imp 7217 7266
imp 2537 7267
imp 3519 2515
imp 7269 79
imp 7270 79
all 7271
imp 7272 79
imp 7273 79
all 7274
imp 7275 79
imp 3507 7276
imp 2828 7277
all 7278
all 7279
= 1030 689
imp 7281 79
all 7282
imp 7283 79
+ 694 519
= 17 7285
imp 7286 79
all 7287
imp 7288 79
imp 7289 79
imp 7284 7290
imp 7291 79
imp 1028 2936
imp 7293 79
imp 7294 79
all 7295
imp 7296 79
imp 7297 79
all 7298
imp 7299 79
imp 7300 428
imp 7301 79
imp 7302 79
imp 152 7303
imp 7304 79
imp 7305 79
all 7306
imp 7307 79
imp 7308 79
all 7309
imp 7310 79
imp 2902 7311
all 7312
imp 7313 79
imp 7292 7314
imp 7315 79
imp 7316 79
imp 111 7317
imp 7318 79
imp 7319 79
all 7320
imp 7321 79
imp 7322 79
all 7323
imp 7324 79
imp 702 5218
imp 7326 79
imp 7327 79
imp 111 7328
imp 7329 79
imp 7330 79
all 7331
imp 7332 79
imp 7333 79
all 7334
imp 7335 79
= 611 8
imp 5285 7337
imp 7336 7338
imp 7325 7339
imp 7280 7340
imp 2824 7341
all 7342
imp 3817 2589
imp 7344 79
imp 7345 79
all 7346
imp 7347 79
imp 7348 79
all 7349
imp 7350 79
imp 3805 7351
imp 1044 7352
all 7353
all 7354
imp 3859 3274
imp 7356 79
imp 7357 79
all 7358
imp 7359 79
imp 7360 79
all 7361
imp 7362 79
imp 7363 428
imp 7364 79
imp 7365 79
imp 152 7366
imp 7367 79
imp 7368 79
all 7369
imp 7370 79
imp 7371 79
all 7372
imp 7373 79
imp 3228 7374
all 7375
imp 7376 79
imp 3224 7377
imp 7378 79
imp 7379 79
imp 111 7380
imp 7381 79
imp 7382 79
all 7383
imp 7384 79
imp 7385 79
all 7386
imp 7387 79
imp 284 5407
imp 7389 79
imp 7390 79
imp 111 7391
imp 7392 79
imp 7393 79
all 7394
imp 7395 79
imp 7396 79
all 7397
imp 7398 79
imp 5462 968
imp 7399 7400
imp 7388 7401
imp 7355 7402
imp 3155 7403
all 7404
all 7405
* 136 546
s 7407
= 7 7408
imp 7409 79
all 7410
imp 7411 79
* 1 7408
+ 7413 5
= 231 7414
imp 7415 79
all 7416
imp 7417 79
imp 7418 79
imp 7412 7419
imp 7420 79
imp 4009 2873
imp 7422 79
imp 7423 79
all 7424
imp 7425 79
imp 7426 79
all 7427
imp 7428 79
imp 7421 7429
imp 190 7430
all 7431
all 7432
= 137 1611
imp 7434 79
all 7435
imp 7436 79
+ 1616 17
= 1235 7438
imp 7439 79
all 7440
imp 7441 79
imp 7442 79
imp 7437 7443
imp 7444 79
imp 7445 3583
imp 7446 79
imp 7447 79
all 7448
imp 7449 79
imp 7450 79
all 7451
imp 7452 79
imp 7453 428
imp 7454 79
imp 7455 79
imp 152 7456
imp 7457 79
imp 7458 79
all 7459
imp 7460 79
imp 7461 79
all 7462
imp 7463 79
imp 615 7464
all 7465
imp 7466 79
imp 610 7467
imp 7468 79
imp 7469 79
imp 111 7470
imp 7471 79
imp 7472 79
all 7473
imp 7474 79
imp 7475 79
all 7476
imp 7477 79
imp 615 5588
all 7479
imp 7480 79
imp 786 7481
imp 7482 79
imp 7483 79
imp 111 7484
imp 7485 79
imp 7486 79
all 7487
imp 7488 79
imp 7489 79
all 7490
imp 7491 79
imp 615 5685
all 7493
imp 7494 79
imp 320 7495
imp 7496 79
imp 7497 79
imp 111 7498
imp 7499 79
imp 7500 79
all 7501
imp 7502 79
imp 7503 79
all 7504
imp 7505 79
imp 7506 968
imp 7492 7507
imp 7478 7508
imp 7433 7509
imp 3492 7510
all 7511
all 7512
all 7513
* 136 231
s 7515
= 7 7516
imp 7517 79
all 7518
imp 7519 79
* 1 7516
+ 7521 5
= 652 7522
imp 7523 79
all 7524
imp 7525 79
imp 7526 79
imp 7520 7527
imp 7528 79
imp 4190 3200
imp 7530 79
imp 7531 79
all 7532
imp 7533 79
imp 7534 79
all 7535
imp 7536 79
imp 7529 7537
imp 648 7538
all 7539
all 7540
= 137 1665
imp 7542 79
all 7543
imp 7544 79
+ 1671 17
= 1670 7546
imp 7547 79
all 7548
imp 7549 79
imp 7550 79
imp 7545 7551
imp 7552 79
imp 7553 741
imp 7554 79
imp 7555 79
all 7556
imp 7557 79
imp 7558 79
all 7559
imp 7560 79
imp 7561 428
imp 7562 79
imp 7563 79
imp 152 7564
imp 7565 79
imp 7566 79
all 7567
imp 7568 79
imp 7569 79
all 7570
imp 7571 79
imp 615 7572
all 7573
imp 7574 79
imp 610 7575
imp 7576 79
imp 7577 79
imp 111 7578
imp 7579 79
imp 7580 79
all 7581
imp 7582 79
imp 7583 79
all 7584
imp 7585 79
imp 916 3448
imp 7587 79
imp 7588 79
all 7589
imp 7590 79
imp 7591 79
all 7592
imp 7593 79
imp 7594 428
imp 7595 79
imp 7596 79
imp 152 7597
imp 7598 79
imp 7599 79
all 7600
imp 7601 79
imp 7602 79
all 7603
imp 7604 79
imp 615 7605
all 7606
imp 7607 79
imp 320 7608
imp 7609 79
imp 7610 79
imp 111 7611
imp 7612 79
imp 7613 79
all 7614
imp 7615 79
imp 7616 79
all 7617
imp 7618 79
imp 7619 968
imp 4253 7620
imp 7586 7621
imp 7541 7622
imp 3790 7623
all 7624
all 7625
all 7626
all 7627
= 186 531
imp 7629 79
all 7630
imp 7631 79
imp 7632 79
imp 529 7633
imp 7634 79
imp 4328 3537
imp 7636 79
imp 7637 79
all 7638
imp 7639 79
imp 7640 79
all 7641
imp 7642 79
imp 7635 7643
imp 803 7644
all 7645
all 7646
= 1720 623
imp 7648 79
all 7649
imp 7650 79
imp 7651 79
imp 621 7652
imp 7653 79
imp 7654 741
imp 7655 79
imp 7656 79
all 7657
imp 7658 79
imp 7659 79
all 7660
imp 7661 79
imp 7662 428
imp 7663 79
imp 7664 79
imp 152 7665
imp 7666 79
imp 7667 79
all 7668
imp 7669 79
imp 7670 79
all 7671
imp 7672 79
imp 615 7673
all 7674
imp 7675 79
imp 610 7676
imp 7677 79
imp 7678 79
imp 111 7679
imp 7680 79
imp 7681 79
all 7682
imp 7683 79
imp 7684 79
all 7685
imp 7686 79
imp 916 3745
imp 7688 79
imp 7689 79
all 7690
imp 7691 79
imp 7692 79
all 7693
imp 7694 79
imp 7695 428
imp 7696 79
imp 7697 79
imp 152 7698
imp 7699 79
imp 7700 79
all 7701
imp 7702 79
imp 7703 79
all 7704
imp 7705 79
imp 615 7706
all 7707
imp 7708 79
imp 320 7709
imp 7710 79
imp 7711 79
imp 111 7712
imp 7713 79
imp 7714 79
all 7715
imp 7716 79
imp 7717 79
all 7718
imp 7719 79
imp 7720 968
imp 4391 7721
imp 7687 7722
imp 7647 7723
imp 3990 7724
all 7725
all 7726
all 7727
all 7728
all 7729
imp 4467 3835
imp 7731 79
imp 7732 79
all 7733
imp 7734 79
imp 7735 79
all 7736
imp 7737 79
imp 538 7738
imp 1239 7739
all 7740
all 7741
imp 4522 3978
imp 774 7743
imp 7742 7744
imp 4178 7745
all 7746
all 7747
all 7748
all 7749
all 7750
all 7751
imp 4591 4027
imp 7753 79
imp 7754 79
all 7755
imp 7756 79
imp 7757 79
all 7758
imp 7759 79
imp 538 7760
imp 523 7761
all 7762
all 7763
imp 4636 4165
imp 774 7765
imp 7764 7766
imp 518 7767
all 7768
all 7769
all 7770
all 7771
all 7772
all 7773
all 7774
* 115 3932
s 7776
= 137 7777
imp 7778 79
all 7779
imp 7780 79
* 1 7777
+ 7782 17
= 4119 7783
imp 7784 79
all 7785
imp 7786 79
imp 7787 79
imp 7781 7788
imp 7789 79
= 3733 564
imp 7791 79
all 7792
imp 7793 79
imp 7794 79
imp 562 7795
imp 7796 79
imp 7797 583
imp 7798 79
imp 7799 79
imp 7790 7800
imp 7801 79
imp 7802 79
all 7803
imp 7804 79
imp 7805 79
all 7806
imp 7807 79
imp 538 7808
imp 523 7809
all 7810
all 7811
= 7 6061
imp 7813 79
all 7814
imp 7815 79
+ 6066 5
= 4523 7817
imp 7818 79
all 7819
imp 7820 79
imp 7821 79
imp 7816 7822
imp 7823 79
imp 7824 398
imp 7825 79
imp 7826 79
imp 860 7827
imp 7828 79
imp 7829 79
all 7830
imp 7831 79
imp 7832 79
all 7833
imp 7834 79
imp 7835 428
imp 7836 79
imp 7837 79
imp 152 7838
imp 7839 79
imp 7840 79
all 7841
imp 7842 79
imp 7843 79
all 7844
imp 7845 79
imp 615 7846
all 7847
imp 7848 79
imp 786 7849
imp 7850 79
imp 7851 79
imp 111 7852
imp 7853 79
imp 7854 79
all 7855
imp 7856 79
imp 7857 79
all 7858
imp 7859 79
= 4260 924
imp 7861 79
all 7862
imp 7863 79
imp 7864 79
imp 922 7865
imp 7866 79
imp 7867 398
imp 7868 79
imp 7869 79
imp 916 7870
imp 7871 79
imp 7872 79
all 7873
imp 7874 79
imp 7875 79
all 7876
imp 7877 79
imp 7878 428
imp 7879 79
imp 7880 79
imp 152 7881
imp 7882 79
imp 7883 79
all 7884
imp 7885 79
imp 7886 79
all 7887
imp 7888 79
imp 615 7889
all 7890
imp 7891 79
imp 320 7892
imp 7893 79
imp 7894 79
imp 111 7895
imp 7896 79
imp 7897 79
all 7898
imp 7899 79
imp 7900 79
all 7901
imp 7902 79
imp 7903 968
imp 7860 7904
imp 774 7905
imp 7812 7906
imp 518 7907
all 7908
all 7909
all 7910
all 7911
all 7912
all 7913
all 7914
all 7915
* 115 4119
s 7917
= 137 7918
imp 7919 79
all 7920
imp 7921 79
* 1 7918
+ 7923 17
= 4260 7924
imp 7925 79
all 7926
imp 7927 79
imp 7928 79
imp 7922 7929
imp 7930 79
imp 7931 586
imp 7932 79
imp 7933 79
all 7934
imp 7935 79
imp 7936 79
all 7937
imp 7938 79
imp 538 7939
imp 523 7940
all 7941
all 7942
= 7 6270
imp 7944 79
all 7945
imp 7946 79
+ 6276 5
= 6275 7948
imp 7949 79
all 7950
imp 7951 79
imp 7952 79
imp 7947 7953
imp 7954 79
imp 7955 398
imp 7956 79
imp 7957 79
imp 860 7958
imp 7959 79
imp 7960 79
all 7961
imp 7962 79
imp 7963 79
all 7964
imp 7965 79
imp 7966 428
imp 7967 79
imp 7968 79
imp 152 7969
imp 7970 79
imp 7971 79
all 7972
imp 7973 79
imp 7974 79
all 7975
imp 7976 79
imp 615 7977
all 7978
imp 7979 79
imp 786 7980
imp 7981 79
imp 7982 79
imp 111 7983
imp 7984 79
imp 7985 79
all 7986
imp 7987 79
imp 7988 79
all 7989
imp 7990 79
imp 7991 969
imp 774 7992
imp 7943 7993
imp 518 7994
all 7995
all 7996
all 7997
all 7998
all 7999
all 8000
all 8001
all 8002
all 8003
= 4398 548
imp 8005 79
all 8006
imp 8007 79
imp 8008 79
imp 545 8009
imp 8010 79
imp 8011 586
imp 8012 79
imp 8013 79
all 8014
imp 8015 79
imp 8016 79
all 8017
imp 8018 79
imp 538 8019
imp 523 8020
all 8021
all 8022
= 6525 868
imp 8024 79
all 8025
imp 8026 79
imp 8027 79
imp 866 8028
imp 8029 79
imp 8030 398
imp 8031 79
imp 8032 79
imp 860 8033
imp 8034 79
imp 8035 79
all 8036
imp 8037 79
imp 8038 79
all 8039
imp 8040 79
imp 8041 428
imp 8042 79
imp 8043 79
imp 152 8044
imp 8045 79
imp 8046 79
all 8047
imp 8048 79
imp 8049 79
all 8050
imp 8051 79
imp 615 8052
all 8053
imp 8054 79
imp 786 8055
imp 8056 79
imp 8057 79
imp 111 8058
imp 8059 79
imp 8060 79
all 8061
imp 8062 79
imp 8063 79
all 8064
imp 8065 79
imp 8066 969
imp 774 8067
imp 8023 8068
imp 518 8069
all 8070
all 8071
all 8072
all 8073
all 8074
all 8075
all 8076
all 8077
all 8078
all 8079
spec 984 546 4726
spec 8080 539 8081
spec 8004 170 8082
spec 7916 556 8083
spec 7775 268 8084
spec 7752 519 8085
spec 7730 168 8086
spec 7628 156 8087
spec 7514 156 8088
spec 7406 131 8089
spec 7343 76 8090
spec 7268 1 8091
mp 2532 8092 1769
mp 7190 8093 1769
mp 7163 8094 1769
mp 4796 8095 1769
mp 2180 8096 1769
subst 2294 77 114 7118 8097
mp 2293 1769 8098
intro 8099
gen 8100
mp 2182 2292 8101
intro 8102
dne 8103
mp 2122 1769 8104
intro 8105
gen 8106
mp 2010 2121 8107
intro 8108
dne 8109
mp 1975 1769 8110
intro 8111
gen 8112
mp 1829 1974 8113
intro 8114
dne 8115
mp 576 1769 8116
intro 8117
gen 8118
mp 1609 1774 8119
intro 8120
dne 8121
intro 8122
intro 8123
intro 8124
intro 8125
intro 8126
intro 8127
intro 8128
gen 8129
gen 8130
gen 8131
gen 8132
gen 8133
gen 8134
gen 8135
gen 8136
gen 8137
gen 8138
gen 8139
gen 8140
gen 8141
intro 8142
intro 8143
intro 8144
intro 8145
intro 8146
intro 8147
intro 1769
mp 1520 8148 8149
intro 8150
mp 1507 8151 8149
intro 8152
mp 986 8153 8149
intro 8154
mp 513 8155 8149
intro 8156
mp 461 8157 8149
intro 8158
= 514 17
imp 8160 79
all 8161
imp 8162 79
= 637 76
imp 8164 79
all 8165
imp 8166 79
+ 114 8
= 8168 17
spec 8165 8 1769
+ 131 18
= 8171 1
= 1 76
= 1 2295
refl 77
law 8175
subst 8174 77 17 1769 8176
refl 17
law 8178
subst 8173 17 77 8177 8179
= 8171 13
= 1 114
+ 131 17
= 1 8183
refl 2295
law 8185
subst 8184 2295 76 1769 8186
refl 76
law 8188
subst 8182 76 2295 8187 8189
+ 1 5286
+ 2295 1
+ 8183 5
= 1 8193
= 8193 1
+ 5286 1
+ 17 131
+ 8197 5
= 8198 1
+ 1 114
+ 5 8200
+ 76 8
+ 5 77
= 8202 8203
all 8204
spec 34 5 1769
spec 8205 1 8206
spec 32 114 8207
+ 5 514
+ 131 5
+ 17 8210
= 8211 25
+ 1 131
= 637 8213
spec 15 114 1769
spec 8214 1 8215
refl 8209
law 8217
subst 8212 514 8200 8216 8218
+ 8197 1
+ 17 637
= 8220 8221
+ 76 5
+ 8223 1
= 8224 8202
all 8225
spec 23 5 1769
spec 8226 114 8227
spec 8222 1 8228
subst 8199 8209 8201 8219 8229
subst 8199 8201 8191 8208 8230
= 8193 13
spec 8214 5 8215
refl 8192
law 8234
subst 8232 2295 5286 8233 8235
subst 8195 8196 8191 8231 8236
subst 8194 8192 8191 8237 8235
+ 114 13
+ 131 1488
= 8240 1
+ 1 2295
+ 5 8183
= 8243 8
refl 8242
law 8245
subst 8244 2295 5286 8233 8246
+ 131 8
+ 5 637
= 8248 8249
+ 156 8
+ 5 163
= 8251 8252
all 8253
spec 34 114 1769
spec 8254 1 8255
spec 8250 5 8256
subst 8241 8242 8191 8247 8257
= 8171 637
+ 1 17
= 25 8260
spec 15 5 1769
spec 8261 1 8262
refl 8168
law 8264
subst 8259 8 13 8263 8265
subst 8172 8239 8191 8258 8266
subst 8172 8191 8192 8238 8267
subst 8181 2295 76 8190 8268
subst 8172 77 17 8180 8269
mp 8169 8170 8270
intro 8271
mp 8167 1769 8272
intro 8273
gen 8274
mp 81 1769 8275
intro 8276
dne 8277
mp 8163 1769 8278
intro 8279
gen 8280
mp 81 1769 8281
intro 8282
dne 8283
intro 8284
intro 8285
gen 8286
gen 8287
gen 8288
mp 95 8159 8289
intro 8290
s 1
* 57 8292
* 5 8292
* 17 8294
= 8293 8295
imp 72 8296
all 8297
* 47 0
* 1 0
* 5 8300
= 8299 8301
ind 72
* 57 0
= 8304 1
= 0 1
* 5 0
* 17 0
= 8308 58
= 1 8307
mul0 1
law 8311
refl 8300
law 8313
subst 8310 8300 0 8312 8314
refl 8307
law 8316
subst 8309 0 8300 8315 8317
= 1 8308
mul0 5
law 8320
subst 8319 8307 0 8321 8317
subst 8306 8307 8301 8318 8322
mul0 47
law 8324
subst 8305 0 8301 8323 8325
mp 8302 8303 8326
* 76 17
* 8328 6
= 8329 1
+ 70 57
* 8328 5
+ 8332 8328
= 8333 1
+ 71 57
* 76 57
+ 8336 8328
= 8337 1
+ 47 5
* 17 8339
+ 57 17
* 76 8341
* 76 1
= 8342 8343
* 17 6
= 1 8345
mulS 5 1
law 8347
refl 8294
law 8349
subst 8346 8294 8339 8348 8350
refl 8340
law 8352
subst 8344 8339 8294 8351 8353
= 1 8342
+ 57 1
* 76 8356
+ 8336 8343
= 8357 8358
* 114 8
* 114 5
* 114 1
+ 8361 8362
= 8360 8363
all 8364
spec 62 17 1769
spec 8365 47 8366
spec 8359 5 8367
subst 8355 8340 8335 8368 8353
subst 8338 8340 8295 8354 8369
+ 1 8328
= 8333 8371
refl 8331
law 8373
subst 8372 70 71 1769 8374
subst 8334 8335 8295 8370 8375
mulS 57 1
law 8377
subst 8330 8331 8295 8376 8378
intro 8379
gen 8380
mp 8298 8327 8381
gen 8382
gen 8383
mp 75 8291 8384
intro 8385
+ 76 17
* 8387 5
= 8388 1
* 1 18
* 5 8387
= 8391 1
* 1 17
+ 8393 52
* 5 76
* 5 17
+ 8395 8396
= 8397 1
+ 58 52
* 76 5
+ 8400 8396
+ 8400 1
= 8401 8402
spec 54 1 1769
spec 53 5 8404
refl 8399
law 8406
subst 8403 52 47 8405 8407
+ 1 8396
= 8397 8409
spec 53 17 8404
refl 8394
law 8412
subst 8410 8393 58 8411 8413
subst 8398 8399 65 8408 8414
* 5 77
+ 8395 47
= 8416 8417
spec 62 1 1769
spec 61 17 8419
spec 8418 5 8420
subst 8392 8394 65 8415 8421
* 8387 1
* 1 8387
= 8423 8424
spec 54 18 1769
spec 8425 1 8426
subst 8389 8390 65 8422 8427
gen 8428
gen 8429
gen 8430
mp 69 8386 8431
intro 8432
+ 5 8292
* 17 8434
* 17 8292
+ 57 8436
= 8435 8437
imp 60 8438
all 8439
+ 1 0
* 5 8441
+ 47 8307
= 8442 8443
ind 60
+ 5 0
* 17 8446
= 8447 1
= 57 1
+ 47 0
+ 57 0
= 8451 8356
refl 8450
law 8453
subst 8452 0 8307 8322 8454
= 1 8451
add0 47
law 8457
subst 8456 8450 47 8458 8454
subst 8449 8450 8443 8455 8459
= 8447 58
add0 1
law 8462
refl 8442
law 8464
subst 8461 8441 1 8463 8465
subst 8448 47 8443 8460 8466
mp 8444 8445 8467
+ 17 6
* 76 8469
= 8470 1
* 17 9
* 76 410
= 8473 1
+ 56 17
* 76 18
+ 8476 76
= 8477 1
+ 59 17
+ 8328 8400
+ 8480 76
= 8481 1
+ 58 17
+ 57 8483
+ 8400 76
+ 8328 8485
+ 8328 1
= 8486 8487
* 76 6
= 1 8489
mulS 17 1
law 8491
refl 8436
law 8493
subst 8490 8436 8483 8492 8494
refl 8484
law 8496
subst 8488 8483 8436 8495 8497
+ 8480 1
+ 8328 8402
= 8499 8500
* 114 76
+ 8502 5
+ 8503 1
+ 8502 8
= 8504 8505
all 8506
spec 23 57 1769
spec 8507 58 8508
spec 8501 17 8509
subst 8482 8484 8437 8498 8510
+ 1 76
= 8477 8512
refl 8475
law 8514
subst 8513 56 59 1769 8515
subst 8478 8479 8437 8511 8516
mulS 17 8
law 8518
subst 8474 8475 8437 8517 8519
= 8470 8343
addS 5 1
law 8522
refl 8435
law 8524
subst 8521 8434 9 8523 8525
subst 8471 8472 8437 8520 8526
intro 8527
gen 8528
mp 8440 8468 8529
gen 8530
gen 8531
mp 63 8433 8532
intro 8533
* 8292 5
= 8294 8535
imp 53 8536
all 8537
= 8300 36
ind 53
= 8307 1
* 0 5
= 1 8542
spec 37 1 1769
refl 36
law 8545
subst 8543 36 0 8544 8546
subst 8541 0 36 8547 8312
mp 8539 8540 8548
= 8345 1
= 8341 1
+ 52 5
* 6 17
= 1 8553
spec 50 1 1769
spec 49 5 8555
refl 8535
law 8557
subst 8554 8535 8552 8556 8558
= 8341 8260
refl 8339
law 8561
subst 8560 47 52 1769 8562
subst 8551 8552 8535 8559 8563
subst 8550 8339 8535 8564 8348
intro 8565
gen 8566
mp 8538 8549 8567
gen 8568
mp 55 8534 8569
intro 8570
* 6 8292
+ 8294 8292
= 8572 8573
imp 49 8574
all 8575
* 8292 0
+ 8300 0
= 8577 8578
ind 49
* 6 0
= 8581 1
+ 8307 0
= 1 8583
add0 8300
law 8585
refl 8578
law 8587
subst 8584 8578 8300 8586 8588
subst 8306 8300 8578 8589 8315
mul0 8292
law 8591
subst 8582 0 8578 8590 8592
mp 8579 8580 8593
* 136 6
= 8595 1
+ 46 6
+ 206 136
= 8598 1
+ 48 6
+ 57 5
+ 8601 136
= 8602 1
+ 48 5
s 8604
+ 8601 17
s 8606
= 8607 1
+ 8339 1
s 8609
+ 8341 5
s 8611
= 8612 1
+ 8339 8292
+ 8341 6
+ 1 6
= 8615 8616
refl 8614
law 8618
subst 8617 8339 8294 8351 8619
= 1 8615
addS 8339 1
law 8622
subst 8621 8614 8610 8623 8619
subst 8613 8614 8573 8620 8624
= 8607 8292
+ 8601 1
+ 8356 5
= 8627 8628
+ 8328 5
+ 8630 1
+ 8487 5
= 8631 8632
all 8633
spec 29 47 1769
spec 8634 1 8635
spec 8629 5 8636
refl 8605
law 8638
subst 8626 8604 8609 8637 8639
subst 8608 8610 8573 8625 8640
addS 48 5
law 8642
subst 8603 8605 8573 8641 8643
+ 1 136
= 8598 8645
refl 8597
law 8647
subst 8646 46 48 1769 8648
subst 8599 8600 8573 8644 8649
mulS 6 1
law 8651
subst 8596 8597 8573 8650 8652
intro 8653
gen 8654
mp 8576 8594 8655
gen 8656
mp 51 8571 8657
intro 8658
* 39 8292
= 8660 8292
imp 44 8661
all 8662
* 39 0
= 8664 0
ind 44
mul0 39
law 8667
mp 8665 8666 8668
* 39 6
= 8670 1
+ 43 39
+ 97 39
= 8673 1
+ 43 0
s 8675
+ 97 0
s 8677
= 8678 1
s 43
= 98 8292
refl 8680
law 8682
subst 8681 43 1 1769 8683
= 8678 8292
add0 43
law 8686
refl 8676
law 8688
subst 8685 8675 43 8687 8689
subst 8679 8680 8292 8684 8690
addS 43 0
law 8692
subst 8674 8676 8292 8691 8693
mulS 39 1
law 8695
subst 8671 8672 8292 8694 8696
intro 8697
gen 8698
mp 8663 8669 8699
mp 45 8659 8700
intro 8701
* 5 39
= 8703 1
+ 8300 1
+ 8307 5
= 8706 1
spec 3 1 1769
= 8706 13
refl 8705
law 8710
subst 8709 8300 0 8312 8711
subst 8707 2 1 8708 8712
mulS 1 0
law 8714
subst 8704 8705 1 8713 8715
gen 8716
mp 42 8702 8717
intro 8718
* 0 8292
= 8720 0
imp 37 8721
all 8722
* 0 0
= 8724 0
ind 37
mul0 0
law 8727
mp 8725 8726 8728
* 0 6
= 8730 1
+ 36 0
+ 8542 0
= 8733 1
add0 36
law 8735
subst 8734 36 0 1769 8736
mulS 0 1
law 8738
subst 8731 8732 0 8737 8739
intro 8740
gen 8741
mp 8723 8729 8742
mp 38 8719 8743
intro 8744
+ 76 18
= 8746 1
+ 8387 5
= 8748 1
+ 1488 1
+ 5098 1
+ 17 77
= 8751 8752
spec 8226 17 8227
spec 8753 1 8754
= 8748 13
= 77 8512
spec 15 17 1769
spec 8757 5 8758
refl 19
law 8760
subst 8756 18 1488 8759 8761
subst 8749 8750 31 8755 8762
= 1 8748
+ 8387 1
+ 76 25
= 8765 8766
= 8192 8168
all 8768
spec 23 17 1769
spec 8769 5 8770
spec 8767 1 8771
subst 8764 19 20 8772 8761
subst 8747 19 31 8763 8773
gen 8774
gen 8775
gen 8776
mp 35 8745 8777
intro 8778
+ 17 13
+ 8223 17
= 1 8781
spec 8769 1 8770
spec 8225 5 8783
refl 26
law 8785
subst 8782 26 8780 8784 8786
= 8746 77
refl 20
law 8789
subst 8788 8 13 8263 8790
subst 8747 8780 26 8787 8791
subst 8749 20 26 8792 8772
gen 8793
gen 8794
gen 8795
mp 30 8779 8796
intro 8797
+ 18 8292
+ 17 8434
= 8799 8800
imp 21 8801
all 8802
+ 8 0
+ 5 8441
= 8804 8805
ind 21
+ 18 0
= 8808 1
= 18 25
= 1 8446
refl 8441
law 8812
subst 8811 8441 1 8463 8813
refl 8
law 8815
subst 8810 1 8441 8814 8816
add0 8
law 8818
subst 8809 8 8805 8817 8819
mp 8806 8807 8820
+ 8387 6
= 8822 1
s 19
s 8748
= 8825 1
s 20
s 8746
= 8828 1
+ 17 9
+ 76 410
= 8831 77
= 1 8469
refl 8434
law 8834
subst 8833 8434 9 8523 8835
refl 8830
law 8837
subst 8832 9 8434 8836 8838
= 1 8831
addS 17 8
law 8841
subst 8840 8830 8827 8842 8838
subst 8829 8830 8800 8839 8843
= 8825 8292
refl 8824
law 8846
subst 8845 19 20 1769 8847
subst 8826 8827 8800 8844 8848
addS 18 1
law 8850
subst 8823 8824 8800 8849 8851
intro 8852
gen 8853
mp 8803 8821 8854
gen 8855
gen 8856
mp 24 8798 8857
intro 8858
+ 8292 5
= 8434 8860
imp 14 8861
all 8862
= 8441 2
ind 14
= 8446 1
+ 0 5
= 1 8867
refl 2
law 8869
subst 8868 2 1 8708 8870
subst 8866 1 2 8871 8463
mp 8864 8865 8872
= 8469 1
= 410 1
s 13
+ 6 17
= 1 8877
spec 11 1 1769
spec 10 5 8879
refl 8860
law 8881
subst 8878 8860 8876 8880 8882
= 410 8292
refl 9
law 8885
subst 8884 8 13 1769 8886
subst 8875 8876 8860 8883 8887
subst 8874 9 8860 8888 8523
intro 8889
gen 8890
mp 8863 8873 8891
gen 8892
mp 16 8859 8893
intro 8894
+ 6 8292
s 8434
= 8896 8897
imp 10 8898
all 8899
+ 8292 0
s 8441
= 8901 8902
ind 10
+ 6 0
= 8905 1
= 6 8292
refl 8292
law 8908
subst 8907 1 8441 8814 8909
add0 8292
law 8911
subst 8906 8292 8902 8910 8912
mp 8903 8904 8913
+ 136 6
= 8915 1
s 7
+ 136 5
s 8918
= 8919 1
s 9
s 410
= 8922 8292
refl 8921
law 8924
subst 8923 9 8434 8836 8925
= 8919 8292
refl 8917
law 8928
subst 8927 7 9 1769 8929
subst 8920 8921 8897 8926 8930
addS 6 1
law 8932
subst 8916 8917 8897 8931 8933
intro 8934
gen 8935
mp 8900 8914 8936
gen 8937
mp 12 8895 8938
intro 8939
+ 0 8292
= 8941 8292
imp 3 8942
all 8943
+ 0 0
= 8945 0
ind 3
add0 0
law 8948
mp 8946 8947 8949
+ 0 6
= 8951 1
s 2
s 8867
= 8954 8292
refl 8953
law 8956
subst 8955 2 1 1769 8957
addS 0 1
law 8959
subst 8952 8953 8292 8958 8960
intro 8961
gen 8962
mp 8944 8950 8963
mp 4 8940 8964"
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
