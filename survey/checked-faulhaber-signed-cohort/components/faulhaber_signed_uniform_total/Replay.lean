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
s 0
v n0
+ 1 2
v n13
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 201
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 249 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 210 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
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
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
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
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
all 1292
= 12 40
imp 1294 6
all 1295
imp 1296 6
* 160 71
s 1298
= 12 1299
imp 1300 6
all 1301
imp 1302 6
* 2 1299
+ 1304 10
= 258 1305
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
imp 1303 1310
imp 1311 6
* 160 117
s 1313
= 32 1314
imp 1315 6
all 1316
imp 1317 6
* 2 1314
+ 1319 30
= 177 1320
imp 1321 6
all 1322
imp 1323 6
imp 1324 6
imp 1318 1325
imp 1326 6
+ 2 2
= 33 1328
imp 1329 6
all 1330
imp 1331 6
= 10 30
imp 1332 1333
imp 1332 6
= 10 2
imp 1335 1336
imp 1337 6
imp 1334 1338
imp 1339 6
imp 1340 6
imp 1327 1341
imp 1342 6
imp 1343 6
imp 1312 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 91 1352
imp 1297 1353
all 1354
all 1355
imp 1356 6
all 1357
imp 1358 6
imp 1359 6
all 1360
imp 1361 6
all 1362
all 1363
all 1364
all 1365
all 1366
= 1001 177
imp 1368 6
all 1369
imp 1370 6
* 115 221
s 1372
= 12 1373
imp 1374 6
all 1375
imp 1376 6
* 2 1373
+ 1378 10
= 328 1379
imp 1380 6
all 1381
imp 1382 6
imp 1383 6
imp 1377 1384
imp 1385 6
imp 1386 1151
imp 1387 6
imp 1388 6
all 1389
imp 1390 6
imp 1391 6
all 1392
imp 1393 6
imp 1394 528
imp 1395 6
imp 1396 6
imp 193 1397
imp 1398 6
imp 1399 6
all 1400
imp 1401 6
imp 1402 6
all 1403
imp 1404 6
imp 1024 1405
all 1406
imp 1407 6
imp 1020 1408
imp 1409 6
imp 1410 6
imp 159 1411
imp 1412 6
imp 1413 6
all 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1196 1173
imp 1420 6
imp 1421 6
imp 159 1422
imp 1423 6
imp 1424 6
all 1425
imp 1426 6
imp 1427 6
all 1428
imp 1429 6
* 10 20
+ 2 1431
= 30 1432
imp 1430 1433
imp 1419 1434
imp 1371 1435
all 1436
all 1437
all 1438
* 11 40
s 1440
= 32 1441
imp 1442 6
all 1443
imp 1444 6
* 2 1441
+ 1446 30
= 13 1447
imp 1448 6
all 1449
imp 1450 6
imp 1451 6
imp 1445 1452
imp 1453 6
* 160 4
s 1455
= 12 1456
imp 1457 6
all 1458
imp 1459 6
* 2 1456
+ 1461 10
= 566 1462
imp 1463 6
all 1464
imp 1465 6
imp 1466 6
imp 1460 1467
imp 1468 6
* 160 258
s 1470
= 32 1471
imp 1472 6
all 1473
imp 1474 6
* 2 1471
+ 1476 30
= 326 1477
imp 1478 6
all 1479
imp 1480 6
imp 1481 6
imp 1475 1482
imp 1483 6
imp 1484 1341
imp 1485 6
imp 1486 6
imp 1469 1487
imp 1488 6
imp 1489 6
all 1490
imp 1491 6
imp 1492 6
all 1493
imp 1494 6
imp 1454 1495
imp 409 1496
all 1497
all 1498
= 12 1471
imp 1500 6
all 1501
imp 1502 6
+ 1476 10
= 326 1504
imp 1505 6
all 1506
imp 1507 6
imp 1508 6
imp 1503 1509
imp 1510 6
= 32 1456
imp 1512 6
all 1513
imp 1514 6
+ 1461 30
= 566 1516
imp 1517 6
all 1518
imp 1519 6
imp 1520 6
imp 1515 1521
imp 1522 6
imp 1523 1341
imp 1524 6
imp 1525 6
imp 1511 1526
imp 1527 6
imp 1528 6
all 1529
imp 1530 6
imp 1531 6
all 1532
imp 1533 6
imp 91 1534
imp 409 1535
all 1536
all 1537
* 115 4
s 1539
= 12 1540
imp 1541 6
all 1542
imp 1543 6
* 2 1540
+ 1545 10
= 566 1546
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
imp 1544 1551
imp 1552 6
imp 1553 1151
imp 1554 6
imp 1555 6
all 1556
imp 1557 6
imp 1558 6
all 1559
imp 1560 6
imp 1561 528
imp 1562 6
imp 1563 6
imp 193 1564
imp 1565 6
imp 1566 6
all 1567
imp 1568 6
imp 1569 6
all 1570
imp 1571 6
imp 1024 1572
all 1573
imp 1574 6
imp 1020 1575
imp 1576 6
imp 1577 6
imp 159 1578
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 1583 6
all 1584
imp 1585 6
* 115 258
s 1587
= 12 1588
imp 1589 6
all 1590
imp 1591 6
* 2 1588
+ 1593 10
= 326 1594
imp 1595 6
all 1596
imp 1597 6
imp 1598 6
imp 1592 1599
imp 1600 6
imp 1601 1151
imp 1602 6
imp 1603 6
all 1604
imp 1605 6
imp 1606 6
all 1607
imp 1608 6
imp 1609 528
imp 1610 6
imp 1611 6
imp 193 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
imp 1617 6
all 1618
imp 1619 6
imp 1024 1620
all 1621
imp 1622 6
imp 1196 1623
imp 1624 6
imp 1625 6
imp 159 1626
imp 1627 6
imp 1628 6
all 1629
imp 1630 6
imp 1631 6
all 1632
imp 1633 6
= 10 53
+ 2 20
= 30 1636
imp 1635 1637
imp 1635 6
= 30 2
imp 1639 1640
imp 1641 6
imp 1638 1642
imp 1643 6
imp 1634 1644
imp 1586 1645
imp 1371 1646
all 1647
all 1648
all 1649
imp 1538 1650
imp 1499 1651
imp 1439 1652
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
imp 1634 1433
imp 1586 1664
imp 1371 1665
all 1666
all 1667
all 1668
imp 1277 1669
all 1670
all 1671
all 1672
all 1673
all 1674
all 1675
= 3 201
imp 1677 6
all 1678
imp 1679 6
imp 1680 641
all 1681
all 1682
all 1683
= 12 194
imp 1685 6
all 1686
imp 1687 6
= 12 331
imp 1689 6
all 1690
imp 1691 6
imp 1692 111
all 1693
all 1694
* 341 30
s 1696
= 666 1697
imp 1698 6
all 1699
imp 1700 6
* 2 1697
+ 1702 20
= 10 1703
imp 1704 6
all 1705
imp 1706 6
imp 1707 6
imp 1701 1708
imp 1709 6
imp 1710 6
imp 1695 1711
imp 1712 6
imp 1713 6
imp 70 1714
imp 1715 6
imp 1716 6
all 1717
imp 1718 6
imp 1719 6
all 1720
imp 1721 6
imp 1722 880
imp 1723 6
imp 1724 6
all 1725
imp 1726 6
imp 1727 6
all 1728
imp 1729 6
imp 1730 6
all 1731
imp 1732 6
imp 1733 6
all 1734
imp 1735 6
imp 1736 6
all 1737
imp 1738 6
imp 664 1739
imp 1688 1740
all 1741
all 1742
imp 1722 943
imp 1744 6
imp 1745 6
all 1746
imp 1747 6
imp 1748 6
all 1749
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
imp 1754 6
all 1755
imp 1756 6
imp 1757 6
all 1758
imp 1759 6
imp 916 1760
imp 1688 1761
all 1762
all 1763
+ 378 2
= 1765 1063
imp 1766 6
all 1767
imp 1768 6
+ 1068 377
= 10 1770
imp 1771 6
all 1772
imp 1773 6
imp 1774 6
imp 1769 1775
imp 1776 6
imp 1777 6
imp 1060 1778
imp 1779 6
imp 1780 6
imp 70 1781
imp 1782 6
imp 1783 6
all 1784
imp 1785 6
imp 1786 6
all 1787
imp 1788 6
= 1001 201
imp 1790 6
all 1791
imp 1792 6
* 10 377
+ 2 1794
= 30 1795
imp 1244 1796
imp 1184 1797
imp 1793 1798
all 1799
all 1800
all 1801
imp 1802 6
imp 1789 1803
imp 1804 6
imp 1805 6
imp 1764 1806
imp 1807 6
imp 1808 6
imp 1743 1809
imp 1810 6
imp 1811 6
imp 1684 1812
imp 1813 6
imp 1814 6
all 1815
imp 1816 6
imp 1817 6
all 1818
imp 1819 6
imp 1820 6
all 1821
imp 1822 6
imp 1823 6
all 1824
imp 1825 6
* 160 20
s 1827
= 12 1828
imp 1829 6
all 1830
imp 1831 6
* 2 1828
+ 1833 10
= 117 1834
imp 1835 6
all 1836
imp 1837 6
imp 1838 6
imp 1832 1839
imp 1840 6
* 160 40
s 1842
= 32 1843
imp 1844 6
all 1845
imp 1846 6
* 2 1843
+ 1848 30
= 13 1849
imp 1850 6
all 1851
imp 1852 6
imp 1853 6
imp 1847 1854
imp 1855 6
imp 1856 1341
imp 1857 6
imp 1858 6
imp 1841 1859
imp 1860 6
imp 1861 6
all 1862
imp 1863 6
imp 1864 6
all 1865
imp 1866 6
imp 664 1867
imp 649 1868
all 1869
all 1870
= 12 1843
imp 1872 6
all 1873
imp 1874 6
+ 1848 10
= 13 1876
imp 1877 6
all 1878
imp 1879 6
imp 1880 6
imp 1875 1881
imp 1882 6
= 32 1828
imp 1884 6
all 1885
imp 1886 6
+ 1833 30
= 117 1888
imp 1889 6
all 1890
imp 1891 6
imp 1892 6
imp 1887 1893
imp 1894 6
imp 1895 1341
imp 1896 6
imp 1897 6
imp 1883 1898
imp 1899 6
imp 1900 6
all 1901
imp 1902 6
imp 1903 6
all 1904
imp 1905 6
imp 916 1906
imp 649 1907
all 1908
all 1909
+ 2 258
= 30 1911
imp 1635 1912
imp 1913 1642
imp 1914 6
imp 1244 1915
imp 1184 1916
imp 1005 1917
all 1918
all 1919
all 1920
imp 1921 6
imp 1910 1922
imp 1923 6
imp 1924 6
imp 1871 1925
imp 1926 6
imp 1927 6
imp 1826 1928
imp 1929 6
imp 1930 6
all 1931
imp 1932 6
imp 1933 6
all 1934
imp 1935 6
imp 1936 6
all 1937
imp 1938 6
imp 1939 6
all 1940
imp 1941 6
imp 1942 6
all 1943
imp 1944 6
imp 1945 6
all 1946
imp 1947 6
imp 1948 6
all 1949
imp 1950 6
imp 1951 6
all 1952
imp 1953 6
imp 1954 6
all 1955
imp 1956 6
all 1957
imp 1676 1958
imp 1663 1959
imp 1367 1960
imp 1293 1961"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n3
s 0
v n0
+ 1 2
v n13
= 3 4
bot
imp 5 6
all 7
imp 8 6
v n2
s 10
+ 11 2
v n6
* 1 13
s 14
= 12 15
imp 16 6
all 17
imp 18 6
v n7
* 2 15
+ 21 10
= 20 22
imp 23 6
all 24
imp 25 6
imp 26 6
imp 19 27
imp 28 6
v n1
s 30
+ 31 2
v n4
* 1 33
s 34
= 32 35
imp 36 6
all 37
imp 38 6
v n5
* 2 35
+ 41 30
= 40 42
imp 43 6
all 44
imp 45 6
imp 46 6
imp 39 47
imp 48 6
* 30 2
z
= 50 51
s 51
s 53
+ 54 2
* 53 30
s 56
= 55 57
imp 58 6
all 59
imp 60 6
* 2 57
+ 62 53
= 10 63
imp 64 6
all 65
imp 66 6
imp 67 6
imp 61 68
imp 69 6
v n10
s 71
= 12 72
imp 73 6
all 74
imp 75 6
* 11 0
s 77
= 32 78
imp 79 6
all 80
imp 81 6
* 2 78
+ 83 30
= 33 84
imp 85 6
all 86
imp 87 6
imp 88 6
imp 82 89
imp 90 6
* 11 30
s 92
+ 93 2
s 11
* 95 0
s 96
= 94 97
imp 98 6
all 99
imp 100 6
* 2 97
+ 102 92
= 33 103
imp 104 6
all 105
imp 106 6
imp 107 6
imp 101 108
imp 109 6
imp 91 110
imp 76 111
all 112
all 113
s 40
+ 115 2
v n8
s 117
s 118
* 119 30
s 120
= 116 121
imp 122 6
all 123
imp 124 6
* 2 121
+ 126 40
= 10 127
imp 128 6
all 129
imp 130 6
imp 131 6
imp 125 132
imp 133 6
imp 134 6
imp 114 135
imp 136 6
imp 137 6
imp 70 138
imp 139 6
imp 140 6
all 141
imp 142 6
imp 143 6
all 144
imp 145 6
+ 53 2
= 147 57
imp 148 6
all 149
imp 150 6
+ 62 51
= 10 152
imp 153 6
all 154
imp 155 6
imp 156 6
imp 151 157
imp 158 6
s 33
+ 160 2
* 118 30
s 162
= 161 163
imp 164 6
all 165
imp 166 6
* 2 163
+ 168 33
= 10 169
imp 170 6
all 171
imp 172 6
imp 173 6
imp 167 174
imp 175 6
v n9
= 32 177
imp 178 6
all 179
imp 180 6
= 12 35
imp 182 6
all 183
imp 184 6
+ 41 10
= 40 186
imp 187 6
all 188
imp 189 6
imp 190 6
imp 185 191
imp 192 6
v n16
* 115 194
s 195
= 12 196
imp 197 6
all 198
imp 199 6
v n17
* 2 196
+ 202 10
= 201 203
imp 204 6
all 205
imp 206 6
imp 207 6
imp 200 208
imp 209 6
v n21
= 12 211
imp 212 6
all 213
imp 214 6
imp 215 111
all 216
all 217
s 13
+ 219 2
v n19
s 221
* 222 30
s 223
= 220 224
imp 225 6
all 226
imp 227 6
* 2 224
+ 229 13
= 10 230
imp 231 6
all 232
imp 233 6
imp 234 6
imp 228 235
imp 236 6
imp 237 6
imp 218 238
imp 239 6
imp 240 6
imp 70 241
imp 242 6
imp 243 6
all 244
imp 245 6
imp 246 6
all 247
imp 248 6
s 4
= 12 250
imp 251 6
all 252
imp 253 6
imp 254 111
all 255
all 256
v n11
s 258
s 259
* 260 30
s 261
= 116 262
imp 263 6
all 264
imp 265 6
* 2 262
+ 267 40
= 10 268
imp 269 6
all 270
imp 271 6
imp 272 6
imp 266 273
imp 274 6
imp 275 6
imp 257 276
imp 277 6
imp 278 6
imp 70 279
imp 280 6
imp 281 6
all 282
imp 283 6
imp 284 6
all 285
imp 286 6
= 10 51
= 30 51
imp 288 289
= 147 0
imp 291 6
all 292
imp 293 6
= 32 33
imp 295 6
all 296
imp 297 6
* 0 10
+ 299 2
= 300 33
imp 301 6
imp 298 302
imp 303 6
imp 304 6
all 305
imp 306 6
imp 294 307
imp 308 6
imp 290 309
imp 310 6
s 201
s 312
+ 313 2
= 314 177
imp 315 6
all 316
imp 317 6
= 2 51
imp 318 319
+ 177 2
= 321 312
imp 322 6
all 323
imp 324 6
v n12
+ 326 0
v n20
s 328
= 327 329
v n25
s 331
= 12 332
imp 333 6
all 334
imp 335 6
imp 336 111
all 337
all 338
v n23
s 340
s 341
* 342 30
s 343
= 116 344
imp 345 6
all 346
imp 347 6
* 2 344
+ 349 40
= 10 350
imp 351 6
all 352
imp 353 6
imp 354 6
imp 348 355
imp 356 6
imp 357 6
imp 339 358
imp 359 6
imp 360 6
imp 70 361
imp 362 6
imp 363 6
all 364
imp 365 6
imp 366 6
all 367
imp 368 6
= 12 201
imp 370 6
all 371
imp 372 6
imp 373 111
all 374
all 375
v n15
s 377
* 378 30
s 379
= 161 380
imp 381 6
all 382
imp 383 6
* 2 380
+ 385 33
= 10 386
imp 387 6
all 388
imp 389 6
imp 390 6
imp 384 391
imp 392 6
imp 393 6
imp 376 394
imp 395 6
imp 396 6
imp 70 397
imp 398 6
imp 399 6
all 400
imp 401 6
imp 402 6
all 403
imp 404 6
= 12 117
imp 406 6
all 407
imp 408 6
imp 409 111
all 410
all 411
* 219 30
s 413
= 3 414
imp 415 6
all 416
imp 417 6
* 2 414
+ 419 0
= 10 420
imp 421 6
all 422
imp 423 6
imp 424 6
imp 418 425
imp 426 6
imp 427 6
imp 412 428
imp 429 6
imp 430 6
imp 70 431
imp 432 6
imp 433 6
all 434
imp 435 6
imp 436 6
all 437
imp 438 6
* 50 33
= 440 10
imp 441 6
imp 439 442
imp 443 6
imp 444 6
imp 405 445
imp 446 6
imp 447 6
imp 369 448
imp 449 6
imp 450 6
imp 330 451
imp 452 6
imp 453 6
all 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
imp 462 6
all 463
imp 464 6
imp 325 465
imp 466 6
imp 320 467
imp 468 6
= 33 50
imp 470 6
imp 469 471
imp 472 6
imp 473 6
imp 311 474
imp 475 6
imp 476 6
imp 287 477
imp 478 6
imp 479 6
imp 249 480
imp 481 6
imp 482 6
all 483
imp 484 6
imp 485 6
all 486
imp 487 6
imp 488 6
all 489
imp 490 6
imp 491 6
all 492
imp 493 6
* 2 30
= 10 495
imp 496 6
imp 494 497
imp 498 6
imp 499 6
imp 210 500
imp 501 6
imp 502 6
all 503
imp 504 6
imp 505 6
all 506
imp 507 6
+ 10 30
s 509
+ 510 2
s 1
* 512 33
s 513
= 511 514
imp 515 6
all 516
imp 517 6
* 2 514
+ 519 509
= 40 520
imp 521 6
all 522
imp 523 6
imp 524 6
imp 518 525
imp 526 6
imp 527 6
imp 508 528
imp 529 6
imp 530 6
imp 193 531
imp 532 6
imp 533 6
all 534
imp 535 6
imp 536 6
all 537
imp 538 6
imp 181 539
all 540
imp 541 6
imp 176 542
imp 543 6
imp 544 6
imp 159 545
imp 546 6
imp 547 6
all 548
imp 549 6
imp 550 6
all 551
imp 552 6
= 3 163
imp 554 6
all 555
imp 556 6
+ 168 0
= 10 558
imp 559 6
all 560
imp 561 6
imp 562 6
imp 557 563
imp 564 6
v n14
* 115 566
s 567
= 12 568
imp 569 6
all 570
imp 571 6
* 2 568
+ 573 10
= 377 574
imp 575 6
all 576
imp 577 6
imp 578 6
imp 572 579
imp 580 6
imp 581 500
imp 582 6
imp 583 6
all 584
imp 585 6
imp 586 6
all 587
imp 588 6
imp 589 528
imp 590 6
imp 591 6
imp 193 592
imp 593 6
imp 594 6
all 595
imp 596 6
imp 597 6
all 598
imp 599 6
imp 181 600
all 601
imp 602 6
imp 565 603
imp 604 6
imp 605 6
imp 159 606
imp 607 6
imp 608 6
all 609
imp 610 6
imp 611 6
all 612
imp 613 6
+ 33 30
+ 10 2
+ 0 616
= 615 617
imp 618 6
imp 614 619
imp 620 6
imp 621 6
imp 553 622
imp 623 6
imp 624 6
imp 146 625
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
imp 52 637
imp 638 6
imp 49 639
imp 29 640
imp 9 641
all 642
all 643
all 644
= 12 326
imp 646 6
all 647
imp 648 6
* 11 177
s 650
= 32 651
imp 652 6
all 653
imp 654 6
* 2 651
+ 656 30
= 71 657
imp 658 6
all 659
imp 660 6
imp 661 6
imp 655 662
imp 663 6
s 20
+ 665 2
= 666 224
imp 667 6
all 668
imp 669 6
+ 229 20
= 10 671
imp 672 6
all 673
imp 674 6
imp 675 6
imp 670 676
imp 677 6
imp 678 6
imp 218 679
imp 680 6
imp 681 6
imp 70 682
imp 683 6
imp 684 6
all 685
imp 686 6
imp 687 6
all 688
imp 689 6
= 12 259
imp 691 6
all 692
imp 693 6
imp 694 111
all 695
all 696
s 177
s 698
* 699 30
s 700
= 220 701
imp 702 6
all 703
imp 704 6
* 2 701
+ 706 13
= 10 707
imp 708 6
all 709
imp 710 6
imp 711 6
imp 705 712
imp 713 6
imp 714 6
imp 697 715
imp 716 6
imp 717 6
imp 70 718
imp 719 6
imp 720 6
all 721
imp 722 6
imp 723 6
all 724
imp 725 6
= 0 51
imp 727 288
= 147 33
imp 729 6
all 730
imp 731 6
= 32 40
imp 733 6
all 734
imp 735 6
* 33 0
+ 737 2
= 738 40
imp 739 6
imp 736 740
imp 741 6
imp 742 6
all 743
imp 744 6
imp 732 745
imp 746 6
imp 728 747
imp 748 6
= 666 20
imp 750 6
all 751
imp 752 6
imp 753 289
+ 20 2
= 755 20
imp 756 6
all 757
imp 758 6
+ 71 0
= 760 71
= 12 377
imp 762 6
all 763
imp 764 6
imp 765 111
all 766
all 767
* 250 30
s 769
= 116 770
imp 771 6
all 772
imp 773 6
* 2 770
+ 775 40
= 10 776
imp 777 6
all 778
imp 779 6
imp 780 6
imp 774 781
imp 782 6
imp 783 6
imp 768 784
imp 785 6
imp 786 6
imp 70 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
= 161 770
imp 796 6
all 797
imp 798 6
+ 775 33
= 10 800
imp 801 6
all 802
imp 803 6
imp 804 6
imp 799 805
imp 806 6
imp 807 6
imp 768 808
imp 809 6
imp 810 6
imp 70 811
imp 812 6
imp 813 6
all 814
imp 815 6
imp 816 6
all 817
imp 818 6
* 50 40
= 820 10
imp 821 6
imp 439 822
imp 823 6
imp 824 6
imp 819 825
imp 826 6
imp 827 6
imp 795 828
imp 829 6
imp 830 6
imp 761 831
imp 832 6
imp 833 6
all 834
imp 835 6
imp 836 6
all 837
imp 838 6
imp 839 6
all 840
imp 841 6
imp 842 6
all 843
imp 844 6
imp 759 845
imp 846 6
imp 754 847
imp 848 6
* 665 71
s 850
= 32 851
imp 852 6
all 853
imp 854 6
* 2 851
+ 856 30
= 258 857
imp 858 6
all 859
imp 860 6
imp 861 6
imp 855 862
imp 863 6
* 10 30
* 865 2
= 40 866
imp 867 6
imp 864 868
imp 869 6
imp 870 6
imp 849 871
imp 872 6
imp 873 6
imp 749 874
imp 875 6
imp 876 6
imp 726 877
imp 878 6
imp 879 6
imp 690 880
imp 881 6
imp 882 6
all 883
imp 884 6
imp 885 6
all 886
imp 887 6
imp 888 6
all 889
imp 890 6
imp 891 6
all 892
imp 893 6
imp 894 6
all 895
imp 896 6
imp 664 897
imp 649 898
all 899
all 900
* 11 20
s 902
= 32 903
imp 904 6
all 905
imp 906 6
* 2 903
+ 908 30
= 117 909
imp 910 6
all 911
imp 912 6
imp 913 6
imp 907 914
imp 915 6
* 665 117
s 917
= 32 918
imp 919 6
all 920
imp 921 6
* 2 918
+ 923 30
= 177 924
imp 925 6
all 926
imp 927 6
imp 928 6
imp 922 929
imp 930 6
imp 931 868
imp 932 6
imp 933 6
imp 849 934
imp 935 6
imp 936 6
imp 749 937
imp 938 6
imp 939 6
imp 726 940
imp 941 6
imp 942 6
imp 690 943
imp 944 6
imp 945 6
all 946
imp 947 6
imp 948 6
all 949
imp 950 6
imp 951 6
all 952
imp 953 6
imp 954 6
all 955
imp 956 6
imp 957 6
all 958
imp 959 6
imp 916 960
imp 649 961
all 962
all 963
= 12 566
imp 965 6
all 966
imp 967 6
imp 968 111
all 969
all 970
+ 259 2
s 326
* 973 30
s 974
= 972 975
imp 976 6
all 977
imp 978 6
* 2 975
+ 980 258
= 10 981
imp 982 6
all 983
imp 984 6
imp 985 6
imp 979 986
imp 987 6
imp 988 6
imp 971 989
imp 990 6
imp 991 6
imp 70 992
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
+ 0 2
= 1001 4
imp 1002 6
all 1003
imp 1004 6
* 115 30
s 1006
= 161 1007
imp 1008 6
all 1009
imp 1010 6
* 2 1007
+ 1012 33
= 10 1013
imp 1014 6
all 1015
imp 1016 6
imp 1017 6
imp 1011 1018
imp 1019 6
= 32 13
imp 1021 6
all 1022
imp 1023 6
* 115 201
s 1025
= 12 1026
imp 1027 6
all 1028
imp 1029 6
v n18
* 2 1026
+ 1032 10
= 1031 1033
imp 1034 6
all 1035
imp 1036 6
imp 1037 6
imp 1030 1038
imp 1039 6
+ 72 2
= 1041 40
imp 1042 6
all 1043
imp 1044 6
imp 1045 319
+ 40 2
= 1047 71
imp 1048 6
all 1049
imp 1050 6
+ 117 0
= 1052 4
= 12 1031
imp 1054 6
all 1055
imp 1056 6
imp 1057 111
all 1058
all 1059
s 194
* 1061 30
s 1062
= 116 1063
imp 1064 6
all 1065
imp 1066 6
* 2 1063
+ 1068 40
= 10 1069
imp 1070 6
all 1071
imp 1072 6
imp 1073 6
imp 1067 1074
imp 1075 6
imp 1076 6
imp 1060 1077
imp 1078 6
imp 1079 6
imp 70 1080
imp 1081 6
imp 1082 6
all 1083
imp 1084 6
imp 1085 6
all 1086
imp 1087 6
= 12 4
imp 1089 6
all 1090
imp 1091 6
imp 1092 111
all 1093
all 1094
* 259 30
s 1096
= 161 1097
imp 1098 6
all 1099
imp 1100 6
* 2 1097
+ 1102 33
= 10 1103
imp 1104 6
all 1105
imp 1106 6
imp 1107 6
imp 1101 1108
imp 1109 6
imp 1110 6
imp 1095 1111
imp 1112 6
imp 1113 6
imp 70 1114
imp 1115 6
imp 1116 6
all 1117
imp 1118 6
imp 1119 6
all 1120
imp 1121 6
imp 1122 445
imp 1123 6
imp 1124 6
imp 1088 1125
imp 1126 6
imp 1127 6
imp 1053 1128
imp 1129 6
imp 1130 6
all 1131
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
imp 1051 1142
imp 1143 6
imp 1046 1144
imp 1145 6
= 10 50
imp 1147 6
imp 1146 1148
imp 1149 6
imp 1150 6
imp 1040 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1156 6
all 1157
imp 1158 6
imp 1159 528
imp 1160 6
imp 1161 6
imp 193 1162
imp 1163 6
imp 1164 6
all 1165
imp 1166 6
imp 1167 6
all 1168
imp 1169 6
imp 1024 1170
all 1171
imp 1172 6
imp 1020 1173
imp 1174 6
imp 1175 6
imp 159 1176
imp 1177 6
imp 1178 6
all 1179
imp 1180 6
imp 1181 6
all 1182
imp 1183 6
= 3 1007
imp 1185 6
all 1186
imp 1187 6
+ 1012 0
= 10 1189
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
imp 1188 1194
imp 1195 6
* 115 377
s 1197
= 12 1198
imp 1199 6
all 1200
imp 1201 6
* 2 1198
+ 1203 10
= 194 1204
imp 1205 6
all 1206
imp 1207 6
imp 1208 6
imp 1202 1209
imp 1210 6
imp 1211 1151
imp 1212 6
imp 1213 6
all 1214
imp 1215 6
imp 1216 6
all 1217
imp 1218 6
imp 1219 528
imp 1220 6
imp 1221 6
imp 193 1222
imp 1223 6
imp 1224 6
all 1225
imp 1226 6
imp 1227 6
all 1228
imp 1229 6
imp 1024 1230
all 1231
imp 1232 6
imp 1196 1233
imp 1234 6
imp 1235 6
imp 159 1236
imp 1237 6
imp 1238 6
all 1239
imp 1240 6
imp 1241 6
all 1242
imp 1243 6
* 10 258
+ 2 1245
= 30 1246
imp 1244 1247
imp 1184 1248
imp 1005 1249
all 1250
all 1251
all 1252
imp 1253 6
imp 1000 1254
imp 1255 6
imp 1256 6
imp 964 1257
imp 1258 6
imp 1259 6
imp 901 1260
imp 1261 6
imp 1262 6
imp 645 1263
imp 1264 6
imp 1265 6
all 1266
imp 1267 6
imp 1268 6
all 1269
imp 1270 6
imp 1271 6
all 1272
imp 1273 6
imp 1274 6
all 1275
imp 1276 6
imp 1277 6
all 1278
imp 1279 6
imp 1280 6
all 1281
imp 1282 6
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
all 1287
imp 1288 6
imp 1289 6
all 1290
imp 1291 6
all 1292
imp 1293 1293
= 12 40
imp 1295 6
all 1296
imp 1297 6
* 160 71
s 1299
= 12 1300
imp 1301 6
all 1302
imp 1303 6
* 2 1300
+ 1305 10
= 258 1306
imp 1307 6
all 1308
imp 1309 6
imp 1310 6
imp 1304 1311
imp 1312 6
* 160 117
s 1314
= 32 1315
imp 1316 6
all 1317
imp 1318 6
* 2 1315
+ 1320 30
= 177 1321
imp 1322 6
all 1323
imp 1324 6
imp 1325 6
imp 1319 1326
imp 1327 6
+ 2 2
= 33 1329
imp 1330 6
all 1331
imp 1332 6
= 10 30
imp 1333 1334
imp 1333 6
= 10 2
imp 1336 1337
imp 1338 6
imp 1335 1339
imp 1340 6
imp 1341 6
imp 1328 1342
imp 1343 6
imp 1344 6
imp 1313 1345
imp 1346 6
imp 1347 6
all 1348
imp 1349 6
imp 1350 6
all 1351
imp 1352 6
imp 91 1353
imp 1298 1354
all 1355
all 1356
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
all 1361
imp 1362 6
all 1363
all 1364
all 1365
all 1366
all 1367
imp 1368 1368
= 1001 177
imp 1370 6
all 1371
imp 1372 6
* 115 221
s 1374
= 12 1375
imp 1376 6
all 1377
imp 1378 6
* 2 1375
+ 1380 10
= 328 1381
imp 1382 6
all 1383
imp 1384 6
imp 1385 6
imp 1379 1386
imp 1387 6
imp 1388 1151
imp 1389 6
imp 1390 6
all 1391
imp 1392 6
imp 1393 6
all 1394
imp 1395 6
imp 1396 528
imp 1397 6
imp 1398 6
imp 193 1399
imp 1400 6
imp 1401 6
all 1402
imp 1403 6
imp 1404 6
all 1405
imp 1406 6
imp 1024 1407
all 1408
imp 1409 6
imp 1020 1410
imp 1411 6
imp 1412 6
imp 159 1413
imp 1414 6
imp 1415 6
all 1416
imp 1417 6
imp 1418 6
all 1419
imp 1420 6
imp 1196 1173
imp 1422 6
imp 1423 6
imp 159 1424
imp 1425 6
imp 1426 6
all 1427
imp 1428 6
imp 1429 6
all 1430
imp 1431 6
* 10 20
+ 2 1433
= 30 1434
imp 1432 1435
imp 1421 1436
imp 1373 1437
all 1438
all 1439
all 1440
* 11 40
s 1442
= 32 1443
imp 1444 6
all 1445
imp 1446 6
* 2 1443
+ 1448 30
= 13 1449
imp 1450 6
all 1451
imp 1452 6
imp 1453 6
imp 1447 1454
imp 1455 6
* 160 4
s 1457
= 12 1458
imp 1459 6
all 1460
imp 1461 6
* 2 1458
+ 1463 10
= 566 1464
imp 1465 6
all 1466
imp 1467 6
imp 1468 6
imp 1462 1469
imp 1470 6
* 160 258
s 1472
= 32 1473
imp 1474 6
all 1475
imp 1476 6
* 2 1473
+ 1478 30
= 326 1479
imp 1480 6
all 1481
imp 1482 6
imp 1483 6
imp 1477 1484
imp 1485 6
imp 1486 1342
imp 1487 6
imp 1488 6
imp 1471 1489
imp 1490 6
imp 1491 6
all 1492
imp 1493 6
imp 1494 6
all 1495
imp 1496 6
imp 1456 1497
imp 409 1498
all 1499
all 1500
= 12 1473
imp 1502 6
all 1503
imp 1504 6
+ 1478 10
= 326 1506
imp 1507 6
all 1508
imp 1509 6
imp 1510 6
imp 1505 1511
imp 1512 6
= 32 1458
imp 1514 6
all 1515
imp 1516 6
+ 1463 30
= 566 1518
imp 1519 6
all 1520
imp 1521 6
imp 1522 6
imp 1517 1523
imp 1524 6
imp 1525 1342
imp 1526 6
imp 1527 6
imp 1513 1528
imp 1529 6
imp 1530 6
all 1531
imp 1532 6
imp 1533 6
all 1534
imp 1535 6
imp 91 1536
imp 409 1537
all 1538
all 1539
* 115 4
s 1541
= 12 1542
imp 1543 6
all 1544
imp 1545 6
* 2 1542
+ 1547 10
= 566 1548
imp 1549 6
all 1550
imp 1551 6
imp 1552 6
imp 1546 1553
imp 1554 6
imp 1555 1151
imp 1556 6
imp 1557 6
all 1558
imp 1559 6
imp 1560 6
all 1561
imp 1562 6
imp 1563 528
imp 1564 6
imp 1565 6
imp 193 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1024 1574
all 1575
imp 1576 6
imp 1020 1577
imp 1578 6
imp 1579 6
imp 159 1580
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 1585 6
all 1586
imp 1587 6
* 115 258
s 1589
= 12 1590
imp 1591 6
all 1592
imp 1593 6
* 2 1590
+ 1595 10
= 326 1596
imp 1597 6
all 1598
imp 1599 6
imp 1600 6
imp 1594 1601
imp 1602 6
imp 1603 1151
imp 1604 6
imp 1605 6
all 1606
imp 1607 6
imp 1608 6
all 1609
imp 1610 6
imp 1611 528
imp 1612 6
imp 1613 6
imp 193 1614
imp 1615 6
imp 1616 6
all 1617
imp 1618 6
imp 1619 6
all 1620
imp 1621 6
imp 1024 1622
all 1623
imp 1624 6
imp 1196 1625
imp 1626 6
imp 1627 6
imp 159 1628
imp 1629 6
imp 1630 6
all 1631
imp 1632 6
imp 1633 6
all 1634
imp 1635 6
= 10 53
+ 2 20
= 30 1638
imp 1637 1639
imp 1637 6
= 30 2
imp 1641 1642
imp 1643 6
imp 1640 1644
imp 1645 6
imp 1636 1646
imp 1588 1647
imp 1373 1648
all 1649
all 1650
all 1651
imp 1540 1652
imp 1501 1653
imp 1441 1654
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
imp 1665 1665
imp 1636 1435
imp 1588 1667
imp 1373 1668
all 1669
all 1670
all 1671
imp 1277 1672
all 1673
all 1674
all 1675
all 1676
all 1677
all 1678
imp 1679 1679
hyp
mp 1293 1681 1681
spec 1292 2 1682
= 3 1031
imp 1684 6
all 1685
imp 1686 6
imp 1687 641
all 1688
all 1689
all 1690
v n26
= 12 1692
imp 1693 6
all 1694
imp 1695 6
imp 1696 111
all 1697
all 1698
v n24
s 1700
* 1701 30
s 1702
= 666 1703
imp 1704 6
all 1705
imp 1706 6
* 2 1703
+ 1708 20
= 10 1709
imp 1710 6
all 1711
imp 1712 6
imp 1713 6
imp 1707 1714
imp 1715 6
imp 1716 6
imp 1699 1717
imp 1718 6
imp 1719 6
imp 70 1720
imp 1721 6
imp 1722 6
all 1723
imp 1724 6
imp 1725 6
all 1726
imp 1727 6
imp 1728 880
imp 1729 6
imp 1730 6
all 1731
imp 1732 6
imp 1733 6
all 1734
imp 1735 6
imp 1736 6
all 1737
imp 1738 6
imp 1739 6
all 1740
imp 1741 6
imp 1742 6
all 1743
imp 1744 6
imp 664 1745
imp 373 1746
all 1747
all 1748
imp 1728 943
imp 1750 6
imp 1751 6
all 1752
imp 1753 6
imp 1754 6
all 1755
imp 1756 6
imp 1757 6
all 1758
imp 1759 6
imp 1760 6
all 1761
imp 1762 6
imp 1763 6
all 1764
imp 1765 6
imp 916 1766
imp 373 1767
all 1768
all 1769
= 12 221
imp 1771 6
all 1772
imp 1773 6
imp 1774 111
all 1775
all 1776
+ 378 2
* 312 30
s 1779
= 1778 1780
imp 1781 6
all 1782
imp 1783 6
* 2 1780
+ 1785 377
= 10 1786
imp 1787 6
all 1788
imp 1789 6
imp 1790 6
imp 1784 1791
imp 1792 6
imp 1793 6
imp 1777 1794
imp 1795 6
imp 1796 6
imp 70 1797
imp 1798 6
imp 1799 6
all 1800
imp 1801 6
imp 1802 6
all 1803
imp 1804 6
= 1001 1031
imp 1806 6
all 1807
imp 1808 6
* 10 377
+ 2 1810
= 30 1811
imp 1244 1812
imp 1184 1813
imp 1809 1814
all 1815
all 1816
all 1817
imp 1818 6
imp 1805 1819
imp 1820 6
imp 1821 6
imp 1770 1822
imp 1823 6
imp 1824 6
imp 1749 1825
imp 1826 6
imp 1827 6
imp 1691 1828
imp 1829 6
imp 1830 6
all 1831
imp 1832 6
imp 1833 6
all 1834
imp 1835 6
imp 1836 6
all 1837
imp 1838 6
imp 1839 6
all 1840
imp 1841 6
* 160 20
s 1843
= 12 1844
imp 1845 6
all 1846
imp 1847 6
* 2 1844
+ 1849 10
= 117 1850
imp 1851 6
all 1852
imp 1853 6
imp 1854 6
imp 1848 1855
imp 1856 6
* 160 40
s 1858
= 32 1859
imp 1860 6
all 1861
imp 1862 6
* 2 1859
+ 1864 30
= 13 1865
imp 1866 6
all 1867
imp 1868 6
imp 1869 6
imp 1863 1870
imp 1871 6
imp 1872 1342
imp 1873 6
imp 1874 6
imp 1857 1875
imp 1876 6
imp 1877 6
all 1878
imp 1879 6
imp 1880 6
all 1881
imp 1882 6
imp 664 1883
imp 1092 1884
all 1885
all 1886
= 12 1859
imp 1888 6
all 1889
imp 1890 6
+ 1864 10
= 13 1892
imp 1893 6
all 1894
imp 1895 6
imp 1896 6
imp 1891 1897
imp 1898 6
= 32 1844
imp 1900 6
all 1901
imp 1902 6
+ 1849 30
= 117 1904
imp 1905 6
all 1906
imp 1907 6
imp 1908 6
imp 1903 1909
imp 1910 6
imp 1911 1342
imp 1912 6
imp 1913 6
imp 1899 1914
imp 1915 6
imp 1916 6
all 1917
imp 1918 6
imp 1919 6
all 1920
imp 1921 6
imp 916 1922
imp 1092 1923
all 1924
all 1925
= 1001 566
imp 1927 6
all 1928
imp 1929 6
+ 2 258
= 30 1931
imp 1637 1932
imp 1933 1644
imp 1934 6
imp 1244 1935
imp 1184 1936
imp 1930 1937
all 1938
all 1939
all 1940
imp 1941 6
imp 1926 1942
imp 1943 6
imp 1944 6
imp 1887 1945
imp 1946 6
imp 1947 6
imp 1842 1948
imp 1949 6
imp 1950 6
all 1951
imp 1952 6
imp 1953 6
all 1954
imp 1955 6
imp 1956 6
all 1957
imp 1958 6
imp 1959 6
all 1960
imp 1961 6
imp 1962 6
all 1963
imp 1964 6
imp 1965 6
all 1966
imp 1967 6
imp 1968 6
all 1969
imp 1970 6
imp 1971 6
all 1972
imp 1973 6
imp 1974 6
all 1975
imp 1976 6
= 3 221
imp 1978 6
all 1979
imp 1980 6
imp 1981 641
all 1982
all 1983
all 1984
v n27
= 12 1986
imp 1987 6
all 1988
imp 1989 6
imp 1990 111
all 1991
all 1992
* 332 30
s 1994
= 666 1995
imp 1996 6
all 1997
imp 1998 6
* 2 1995
+ 2000 20
= 10 2001
imp 2002 6
all 2003
imp 2004 6
imp 2005 6
imp 1999 2006
imp 2007 6
imp 2008 6
imp 1993 2009
imp 2010 6
imp 2011 6
imp 70 2012
imp 2013 6
imp 2014 6
all 2015
imp 2016 6
imp 2017 6
all 2018
imp 2019 6
imp 2020 880
imp 2021 6
imp 2022 6
all 2023
imp 2024 6
imp 2025 6
all 2026
imp 2027 6
imp 2028 6
all 2029
imp 2030 6
imp 2031 6
all 2032
imp 2033 6
imp 2034 6
all 2035
imp 2036 6
imp 664 2037
imp 1057 2038
all 2039
all 2040
imp 2020 943
imp 2042 6
imp 2043 6
all 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
all 2050
imp 2051 6
imp 2052 6
all 2053
imp 2054 6
imp 2055 6
all 2056
imp 2057 6
imp 916 2058
imp 1057 2059
all 2060
all 2061
= 12 328
imp 2063 6
all 2064
imp 2065 6
imp 2066 111
all 2067
all 2068
s 1031
* 2070 30
s 2071
= 1778 2072
imp 2073 6
all 2074
imp 2075 6
* 2 2072
+ 2077 377
= 10 2078
imp 2079 6
all 2080
imp 2081 6
imp 2082 6
imp 2076 2083
imp 2084 6
imp 2085 6
imp 2069 2086
imp 2087 6
imp 2088 6
imp 70 2089
imp 2090 6
imp 2091 6
all 2092
imp 2093 6
imp 2094 6
all 2095
imp 2096 6
= 1001 221
imp 2098 6
all 2099
imp 2100 6
imp 2101 1814
all 2102
all 2103
all 2104
imp 2105 6
imp 2097 2106
imp 2107 6
imp 2108 6
imp 2062 2109
imp 2110 6
imp 2111 6
imp 2041 2112
imp 2113 6
imp 2114 6
imp 1985 2115
imp 2116 6
imp 2117 6
all 2118
imp 2119 6
imp 2120 6
all 2121
imp 2122 6
imp 2123 6
all 2124
imp 2125 6
imp 2126 6
all 2127
imp 2128 6
imp 968 1884
all 2130
all 2131
imp 968 1923
all 2133
all 2134
= 1001 377
imp 2136 6
all 2137
imp 2138 6
imp 2139 1937
all 2140
all 2141
all 2142
imp 2143 6
imp 2135 2144
imp 2145 6
imp 2146 6
imp 2132 2147
imp 2148 6
imp 2149 6
imp 2129 2150
imp 2151 6
imp 2152 6
all 2153
imp 2154 6
imp 2155 6
all 2156
imp 2157 6
imp 2158 6
all 2159
imp 2160 6
imp 2161 6
all 2162
imp 2163 6
imp 2164 6
all 2165
imp 2166 6
imp 2167 6
all 2168
imp 2169 6
imp 2170 6
all 2171
imp 2172 6
imp 2173 6
all 2174
imp 2175 6
imp 2176 6
all 2177
imp 2178 6
= 3 328
imp 2180 6
all 2181
imp 2182 6
imp 2183 641
all 2184
all 2185
all 2186
v n28
= 12 2188
imp 2189 6
all 2190
imp 2191 6
imp 2192 111
all 2193
all 2194
s 1692
* 2196 30
s 2197
= 666 2198
imp 2199 6
all 2200
imp 2201 6
* 2 2198
+ 2203 20
= 10 2204
imp 2205 6
all 2206
imp 2207 6
imp 2208 6
imp 2202 2209
imp 2210 6
imp 2211 6
imp 2195 2212
imp 2213 6
imp 2214 6
imp 70 2215
imp 2216 6
imp 2217 6
all 2218
imp 2219 6
imp 2220 6
all 2221
imp 2222 6
imp 2223 880
imp 2224 6
imp 2225 6
all 2226
imp 2227 6
imp 2228 6
all 2229
imp 2230 6
imp 2231 6
all 2232
imp 2233 6
imp 2234 6
all 2235
imp 2236 6
imp 2237 6
all 2238
imp 2239 6
imp 664 2240
imp 1774 2241
all 2242
all 2243
imp 2223 943
imp 2245 6
imp 2246 6
all 2247
imp 2248 6
imp 2249 6
all 2250
imp 2251 6
imp 2252 6
all 2253
imp 2254 6
imp 2255 6
all 2256
imp 2257 6
imp 2258 6
all 2259
imp 2260 6
imp 916 2261
imp 1774 2262
all 2263
all 2264
= 1778 224
imp 2266 6
all 2267
imp 2268 6
+ 229 377
= 10 2270
imp 2271 6
all 2272
imp 2273 6
imp 2274 6
imp 2269 2275
imp 2276 6
imp 2277 6
imp 218 2278
imp 2279 6
imp 2280 6
imp 70 2281
imp 2282 6
imp 2283 6
all 2284
imp 2285 6
imp 2286 6
all 2287
imp 2288 6
= 1001 328
imp 2290 6
all 2291
imp 2292 6
imp 2293 1814
all 2294
all 2295
all 2296
imp 2297 6
imp 2289 2298
imp 2299 6
imp 2300 6
imp 2265 2301
imp 2302 6
imp 2303 6
imp 2244 2304
imp 2305 6
imp 2306 6
imp 2187 2307
imp 2308 6
imp 2309 6
all 2310
imp 2311 6
imp 2312 6
all 2313
imp 2314 6
imp 2315 6
all 2316
imp 2317 6
imp 2318 6
all 2319
imp 2320 6
imp 765 1884
all 2322
all 2323
imp 765 1923
all 2325
all 2326
= 1001 194
imp 2328 6
all 2329
imp 2330 6
imp 2331 1937
all 2332
all 2333
all 2334
imp 2335 6
imp 2327 2336
imp 2337 6
imp 2338 6
imp 2324 2339
imp 2340 6
imp 2341 6
imp 2321 2342
imp 2343 6
imp 2344 6
all 2345
imp 2346 6
imp 2347 6
all 2348
imp 2349 6
imp 2350 6
all 2351
imp 2352 6
imp 2353 6
all 2354
imp 2355 6
imp 2356 6
all 2357
imp 2358 6
imp 2359 6
all 2360
imp 2361 6
imp 2362 6
all 2363
imp 2364 6
imp 2365 6
all 2366
imp 2367 6
imp 2368 6
all 2369
imp 2370 6
= 3 211
imp 2372 6
all 2373
imp 2374 6
imp 2375 641
all 2376
all 2377
all 2378
v n29
= 12 2380
imp 2381 6
all 2382
imp 2383 6
imp 2384 111
all 2385
all 2386
s 1986
* 2388 30
s 2389
= 666 2390
imp 2391 6
all 2392
imp 2393 6
* 2 2390
+ 2395 20
= 10 2396
imp 2397 6
all 2398
imp 2399 6
imp 2400 6
imp 2394 2401
imp 2402 6
imp 2403 6
imp 2387 2404
imp 2405 6
imp 2406 6
imp 70 2407
imp 2408 6
imp 2409 6
all 2410
imp 2411 6
imp 2412 6
all 2413
imp 2414 6
imp 2415 880
imp 2416 6
imp 2417 6
all 2418
imp 2419 6
imp 2420 6
all 2421
imp 2422 6
imp 2423 6
all 2424
imp 2425 6
imp 2426 6
all 2427
imp 2428 6
imp 2429 6
all 2430
imp 2431 6
imp 664 2432
imp 2066 2433
all 2434
all 2435
imp 2415 943
imp 2437 6
imp 2438 6
all 2439
imp 2440 6
imp 2441 6
all 2442
imp 2443 6
imp 2444 6
all 2445
imp 2446 6
imp 2447 6
all 2448
imp 2449 6
imp 2450 6
all 2451
imp 2452 6
imp 916 2453
imp 2066 2454
all 2455
all 2456
v n22
= 12 2458
imp 2459 6
all 2460
imp 2461 6
imp 2462 111
all 2463
all 2464
* 329 30
s 2466
= 1778 2467
imp 2468 6
all 2469
imp 2470 6
* 2 2467
+ 2472 377
= 10 2473
imp 2474 6
all 2475
imp 2476 6
imp 2477 6
imp 2471 2478
imp 2479 6
imp 2480 6
imp 2465 2481
imp 2482 6
imp 2483 6
imp 70 2484
imp 2485 6
imp 2486 6
all 2487
imp 2488 6
imp 2489 6
all 2490
imp 2491 6
= 1001 211
imp 2493 6
all 2494
imp 2495 6
imp 2496 1814
all 2497
all 2498
all 2499
imp 2500 6
imp 2492 2501
imp 2502 6
imp 2503 6
imp 2457 2504
imp 2505 6
imp 2506 6
imp 2436 2507
imp 2508 6
imp 2509 6
imp 2379 2510
imp 2511 6
imp 2512 6
all 2513
imp 2514 6
imp 2515 6
all 2516
imp 2517 6
imp 2518 6
all 2519
imp 2520 6
imp 2521 6
all 2522
imp 2523 6
= 12 194
imp 2525 6
all 2526
imp 2527 6
imp 2528 1884
all 2529
all 2530
imp 2528 1923
all 2532
all 2533
= 1001 201
imp 2535 6
all 2536
imp 2537 6
imp 2538 1937
all 2539
all 2540
all 2541
imp 2542 6
imp 2534 2543
imp 2544 6
imp 2545 6
imp 2531 2546
imp 2547 6
imp 2548 6
imp 2524 2549
imp 2550 6
imp 2551 6
all 2552
imp 2553 6
imp 2554 6
all 2555
imp 2556 6
imp 2557 6
all 2558
imp 2559 6
imp 2560 6
all 2561
imp 2562 6
imp 2563 6
all 2564
imp 2565 6
imp 2566 6
all 2567
imp 2568 6
imp 2569 6
all 2570
imp 2571 6
imp 2572 6
all 2573
imp 2574 6
imp 2575 6
all 2576
imp 2577 6
= 3 2458
imp 2579 6
all 2580
imp 2581 6
imp 2582 641
all 2583
all 2584
all 2585
v n30
= 12 2587
imp 2588 6
all 2589
imp 2590 6
imp 2591 111
all 2592
all 2593
s 2188
* 2595 30
s 2596
= 666 2597
imp 2598 6
all 2599
imp 2600 6
* 2 2597
+ 2602 20
= 10 2603
imp 2604 6
all 2605
imp 2606 6
imp 2607 6
imp 2601 2608
imp 2609 6
imp 2610 6
imp 2594 2611
imp 2612 6
imp 2613 6
imp 70 2614
imp 2615 6
imp 2616 6
all 2617
imp 2618 6
imp 2619 6
all 2620
imp 2621 6
imp 2622 880
imp 2623 6
imp 2624 6
all 2625
imp 2626 6
imp 2627 6
all 2628
imp 2629 6
imp 2630 6
all 2631
imp 2632 6
imp 2633 6
all 2634
imp 2635 6
imp 2636 6
all 2637
imp 2638 6
imp 664 2639
imp 215 2640
all 2641
all 2642
imp 2622 943
imp 2644 6
imp 2645 6
all 2646
imp 2647 6
imp 2648 6
all 2649
imp 2650 6
imp 2651 6
all 2652
imp 2653 6
imp 2654 6
all 2655
imp 2656 6
imp 2657 6
all 2658
imp 2659 6
imp 916 2660
imp 215 2661
all 2662
all 2663
= 12 340
imp 2665 6
all 2666
imp 2667 6
imp 2668 111
all 2669
all 2670
s 211
* 2672 30
s 2673
= 1778 2674
imp 2675 6
all 2676
imp 2677 6
* 2 2674
+ 2679 377
= 10 2680
imp 2681 6
all 2682
imp 2683 6
imp 2684 6
imp 2678 2685
imp 2686 6
imp 2687 6
imp 2671 2688
imp 2689 6
imp 2690 6
imp 70 2691
imp 2692 6
imp 2693 6
all 2694
imp 2695 6
imp 2696 6
all 2697
imp 2698 6
= 1001 2458
imp 2700 6
all 2701
imp 2702 6
imp 2703 1814
all 2704
all 2705
all 2706
imp 2707 6
imp 2699 2708
imp 2709 6
imp 2710 6
imp 2664 2711
imp 2712 6
imp 2713 6
imp 2643 2714
imp 2715 6
imp 2716 6
imp 2586 2717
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
imp 2728 6
all 2729
imp 2730 6
imp 373 1884
all 2732
all 2733
imp 373 1923
all 2735
all 2736
imp 1809 1937
all 2738
all 2739
all 2740
imp 2741 6
imp 2737 2742
imp 2743 6
imp 2744 6
imp 2734 2745
imp 2746 6
imp 2747 6
imp 2731 2748
imp 2749 6
imp 2750 6
all 2751
imp 2752 6
imp 2753 6
all 2754
imp 2755 6
imp 2756 6
all 2757
imp 2758 6
imp 2759 6
all 2760
imp 2761 6
imp 2762 6
all 2763
imp 2764 6
imp 2765 6
all 2766
imp 2767 6
imp 2768 6
all 2769
imp 2770 6
imp 2771 6
all 2772
imp 2773 6
imp 2774 6
all 2775
imp 2776 6
= 12 71
imp 2778 6
all 2779
imp 2780 6
* 160 177
s 2782
= 12 2783
imp 2784 6
all 2785
imp 2786 6
* 2 2783
+ 2788 10
= 71 2789
imp 2790 6
all 2791
imp 2792 6
imp 2793 6
imp 2787 2794
imp 2795 6
imp 2796 1914
imp 2797 6
imp 2798 6
all 2799
imp 2800 6
imp 2801 6
all 2802
imp 2803 6
imp 91 2804
imp 2781 2805
all 2806
all 2807
imp 2808 6
all 2809
imp 2810 6
imp 2811 6
all 2812
= 71 1321
imp 2814 6
all 2815
imp 2816 6
imp 2817 6
imp 1319 2818
imp 2819 6
imp 2820 1342
imp 2821 6
imp 2822 6
imp 1513 2823
imp 2824 6
imp 2825 6
all 2826
imp 2827 6
imp 2828 6
all 2829
imp 2830 6
imp 91 2831
imp 1298 2832
all 2833
all 2834
imp 2835 6
all 2836
imp 2837 6
imp 2838 6
all 2839
imp 2840 6
all 2841
* 160 326
s 2843
= 12 2844
imp 2845 6
all 2846
imp 2847 6
* 2 2844
+ 2849 10
= 4 2850
imp 2851 6
all 2852
imp 2853 6
imp 2854 6
imp 2848 2855
imp 2856 6
imp 2857 1345
imp 2858 6
imp 2859 6
all 2860
imp 2861 6
imp 2862 6
all 2863
imp 2864 6
imp 91 2865
imp 1298 2866
all 2867
all 2868
imp 2869 6
all 2870
imp 2871 6
imp 2872 6
all 2873
imp 2874 6
all 2875
all 2876
= 566 1306
imp 2878 6
all 2879
imp 2880 6
imp 2881 6
imp 1304 2882
imp 2883 6
imp 2884 1345
imp 2885 6
imp 2886 6
all 2887
imp 2888 6
imp 2889 6
all 2890
imp 2891 6
imp 91 2892
imp 1298 2893
all 2894
all 2895
imp 2896 6
all 2897
imp 2898 6
imp 2899 6
all 2900
imp 2901 6
all 2902
all 2903
all 2904
mp 1368 1681 1681
spec 1367 0 2906
spec 2905 10 2907
spec 2877 30 2908
spec 2842 2 2909
spec 1363 40 2910
= 3 340
imp 2912 6
all 2913
imp 2914 6
imp 2915 641
all 2916
all 2917
all 2918
v n31
= 12 2920
imp 2921 6
all 2922
imp 2923 6
imp 2924 111
all 2925
all 2926
s 2380
* 2928 30
s 2929
= 666 2930
imp 2931 6
all 2932
imp 2933 6
* 2 2930
+ 2935 20
= 10 2936
imp 2937 6
all 2938
imp 2939 6
imp 2940 6
imp 2934 2941
imp 2942 6
imp 2943 6
imp 2927 2944
imp 2945 6
imp 2946 6
imp 70 2947
imp 2948 6
imp 2949 6
all 2950
imp 2951 6
imp 2952 6
all 2953
imp 2954 6
imp 2955 880
imp 2956 6
imp 2957 6
all 2958
imp 2959 6
imp 2960 6
all 2961
imp 2962 6
imp 2963 6
all 2964
imp 2965 6
imp 2966 6
all 2967
imp 2968 6
imp 2969 6
all 2970
imp 2971 6
imp 664 2972
imp 2462 2973
all 2974
all 2975
imp 2955 943
imp 2977 6
imp 2978 6
all 2979
imp 2980 6
imp 2981 6
all 2982
imp 2983 6
imp 2984 6
all 2985
imp 2986 6
imp 2987 6
all 2988
imp 2989 6
imp 2990 6
all 2991
imp 2992 6
imp 916 2993
imp 2462 2994
all 2995
all 2996
= 12 1700
imp 2998 6
all 2999
imp 3000 6
imp 3001 111
all 3002
all 3003
s 2458
* 3005 30
s 3006
= 1778 3007
imp 3008 6
all 3009
imp 3010 6
* 2 3007
+ 3012 377
= 10 3013
imp 3014 6
all 3015
imp 3016 6
imp 3017 6
imp 3011 3018
imp 3019 6
imp 3020 6
imp 3004 3021
imp 3022 6
imp 3023 6
imp 70 3024
imp 3025 6
imp 3026 6
all 3027
imp 3028 6
imp 3029 6
all 3030
imp 3031 6
= 1001 340
imp 3033 6
all 3034
imp 3035 6
imp 3036 1814
all 3037
all 3038
all 3039
imp 3040 6
imp 3032 3041
imp 3042 6
imp 3043 6
imp 2997 3044
imp 3045 6
imp 3046 6
imp 2976 3047
imp 3048 6
imp 3049 6
imp 2919 3050
imp 3051 6
imp 3052 6
all 3053
imp 3054 6
imp 3055 6
all 3056
imp 3057 6
imp 3058 6
all 3059
imp 3060 6
imp 3061 6
all 3062
imp 3063 6
imp 1057 1884
all 3065
all 3066
imp 1057 1923
all 3068
all 3069
imp 2101 1937
all 3071
all 3072
all 3073
imp 3074 6
imp 3070 3075
imp 3076 6
imp 3077 6
imp 3067 3078
imp 3079 6
imp 3080 6
imp 3064 3081
imp 3082 6
imp 3083 6
all 3084
imp 3085 6
imp 3086 6
all 3087
imp 3088 6
imp 3089 6
all 3090
imp 3091 6
imp 3092 6
all 3093
imp 3094 6
imp 3095 6
all 3096
imp 3097 6
imp 3098 6
all 3099
imp 3100 6
imp 3101 6
all 3102
imp 3103 6
imp 3104 6
all 3105
imp 3106 6
imp 3107 6
all 3108
imp 3109 6
= 3 1700
imp 3111 6
all 3112
imp 3113 6
imp 3114 641
all 3115
all 3116
all 3117
v n32
= 12 3119
imp 3120 6
all 3121
imp 3122 6
imp 3123 111
all 3124
all 3125
s 2587
* 3127 30
s 3128
= 666 3129
imp 3130 6
all 3131
imp 3132 6
* 2 3129
+ 3134 20
= 10 3135
imp 3136 6
all 3137
imp 3138 6
imp 3139 6
imp 3133 3140
imp 3141 6
imp 3142 6
imp 3126 3143
imp 3144 6
imp 3145 6
imp 70 3146
imp 3147 6
imp 3148 6
all 3149
imp 3150 6
imp 3151 6
all 3152
imp 3153 6
imp 3154 880
imp 3155 6
imp 3156 6
all 3157
imp 3158 6
imp 3159 6
all 3160
imp 3161 6
imp 3162 6
all 3163
imp 3164 6
imp 3165 6
all 3166
imp 3167 6
imp 3168 6
all 3169
imp 3170 6
imp 664 3171
imp 2668 3172
all 3173
all 3174
imp 3154 943
imp 3176 6
imp 3177 6
all 3178
imp 3179 6
imp 3180 6
all 3181
imp 3182 6
imp 3183 6
all 3184
imp 3185 6
imp 3186 6
all 3187
imp 3188 6
imp 3189 6
all 3190
imp 3191 6
imp 916 3192
imp 2668 3193
all 3194
all 3195
= 12 331
imp 3197 6
all 3198
imp 3199 6
imp 3200 111
all 3201
all 3202
* 341 30
s 3204
= 1778 3205
imp 3206 6
all 3207
imp 3208 6
* 2 3205
+ 3210 377
= 10 3211
imp 3212 6
all 3213
imp 3214 6
imp 3215 6
imp 3209 3216
imp 3217 6
imp 3218 6
imp 3203 3219
imp 3220 6
imp 3221 6
imp 70 3222
imp 3223 6
imp 3224 6
all 3225
imp 3226 6
imp 3227 6
all 3228
imp 3229 6
= 1001 1700
imp 3231 6
all 3232
imp 3233 6
imp 3234 1814
all 3235
all 3236
all 3237
imp 3238 6
imp 3230 3239
imp 3240 6
imp 3241 6
imp 3196 3242
imp 3243 6
imp 3244 6
imp 3175 3245
imp 3246 6
imp 3247 6
imp 3118 3248
imp 3249 6
imp 3250 6
all 3251
imp 3252 6
imp 3253 6
all 3254
imp 3255 6
imp 3256 6
all 3257
imp 3258 6
imp 3259 6
all 3260
imp 3261 6
imp 1774 1884
all 3263
all 3264
imp 1774 1923
all 3266
all 3267
imp 2293 1937
all 3269
all 3270
all 3271
imp 3272 6
imp 3268 3273
imp 3274 6
imp 3275 6
imp 3265 3276
imp 3277 6
imp 3278 6
imp 3262 3279
imp 3280 6
imp 3281 6
all 3282
imp 3283 6
imp 3284 6
all 3285
imp 3286 6
imp 3287 6
all 3288
imp 3289 6
imp 3290 6
all 3291
imp 3292 6
imp 3293 6
all 3294
imp 3295 6
imp 3296 6
all 3297
imp 3298 6
imp 3299 6
all 3300
imp 3301 6
imp 3302 6
all 3303
imp 3304 6
imp 3305 6
all 3306
imp 3307 6
imp 2796 1489
imp 3309 6
imp 3310 6
all 3311
imp 3312 6
imp 3313 6
all 3314
imp 3315 6
imp 91 3316
imp 649 3317
all 3318
all 3319
imp 3320 6
all 3321
imp 3322 6
imp 3323 6
all 3324
= 32 2844
imp 3326 6
all 3327
imp 3328 6
+ 2849 30
= 4 3330
imp 3331 6
all 3332
imp 3333 6
imp 3334 6
imp 3329 3335
imp 3336 6
imp 3337 1342
imp 3338 6
imp 3339 6
imp 1313 3340
imp 3341 6
imp 3342 6
all 3343
imp 3344 6
imp 3345 6
all 3346
imp 3347 6
imp 91 3348
imp 1298 3349
all 3350
all 3351
imp 3352 6
all 3353
imp 3354 6
imp 3355 6
all 3356
imp 3357 6
= 566 1321
imp 3359 6
all 3360
imp 3361 6
imp 3362 6
imp 1319 3363
imp 3364 6
imp 3365 1342
imp 3366 6
imp 3367 6
imp 1513 3368
imp 3369 6
imp 3370 6
all 3371
imp 3372 6
imp 3373 6
all 3374
imp 3375 6
imp 91 3376
imp 1298 3377
all 3378
all 3379
imp 3380 6
all 3381
imp 3382 6
imp 3383 6
all 3384
imp 3385 6
all 3386
spec 2877 40 2908
spec 3387 33 3388
spec 3358 20 3389
= 3 331
imp 3391 6
all 3392
imp 3393 6
imp 3394 641
all 3395
all 3396
all 3397
v n33
= 12 3399
imp 3400 6
all 3401
imp 3402 6
imp 3403 111
all 3404
all 3405
s 2920
* 3407 30
s 3408
= 666 3409
imp 3410 6
all 3411
imp 3412 6
* 2 3409
+ 3414 20
= 10 3415
imp 3416 6
all 3417
imp 3418 6
imp 3419 6
imp 3413 3420
imp 3421 6
imp 3422 6
imp 3406 3423
imp 3424 6
imp 3425 6
imp 70 3426
imp 3427 6
imp 3428 6
all 3429
imp 3430 6
imp 3431 6
all 3432
imp 3433 6
imp 3434 880
imp 3435 6
imp 3436 6
all 3437
imp 3438 6
imp 3439 6
all 3440
imp 3441 6
imp 3442 6
all 3443
imp 3444 6
imp 3445 6
all 3446
imp 3447 6
imp 3448 6
all 3449
imp 3450 6
imp 664 3451
imp 3001 3452
all 3453
all 3454
imp 3434 943
imp 3456 6
imp 3457 6
all 3458
imp 3459 6
imp 3460 6
all 3461
imp 3462 6
imp 3463 6
all 3464
imp 3465 6
imp 3466 6
all 3467
imp 3468 6
imp 3469 6
all 3470
imp 3471 6
imp 916 3472
imp 3001 3473
all 3474
all 3475
= 1778 1703
imp 3477 6
all 3478
imp 3479 6
+ 1708 377
= 10 3481
imp 3482 6
all 3483
imp 3484 6
imp 3485 6
imp 3480 3486
imp 3487 6
imp 3488 6
imp 1699 3489
imp 3490 6
imp 3491 6
imp 70 3492
imp 3493 6
imp 3494 6
all 3495
imp 3496 6
imp 3497 6
all 3498
imp 3499 6
= 1001 331
imp 3501 6
all 3502
imp 3503 6
imp 3504 1814
all 3505
all 3506
all 3507
imp 3508 6
imp 3500 3509
imp 3510 6
imp 3511 6
imp 3476 3512
imp 3513 6
imp 3514 6
imp 3455 3515
imp 3516 6
imp 3517 6
imp 3398 3518
imp 3519 6
imp 3520 6
all 3521
imp 3522 6
imp 3523 6
all 3524
imp 3525 6
imp 3526 6
all 3527
imp 3528 6
imp 3529 6
all 3530
imp 3531 6
imp 2066 1884
all 3533
all 3534
imp 2066 1923
all 3536
all 3537
imp 2496 1937
all 3539
all 3540
all 3541
imp 3542 6
imp 3538 3543
imp 3544 6
imp 3545 6
imp 3535 3546
imp 3547 6
imp 3548 6
imp 3532 3549
imp 3550 6
imp 3551 6
all 3552
imp 3553 6
imp 3554 6
all 3555
imp 3556 6
imp 3557 6
all 3558
imp 3559 6
imp 3560 6
all 3561
imp 3562 6
imp 3563 6
all 3564
imp 3565 6
imp 3566 6
all 3567
imp 3568 6
imp 3569 6
all 3570
imp 3571 6
imp 3572 6
all 3573
imp 3574 6
imp 3575 6
all 3576
imp 3577 6
= 3 1692
imp 3579 6
all 3580
imp 3581 6
imp 3582 641
all 3583
all 3584
all 3585
v n34
= 12 3587
imp 3588 6
all 3589
imp 3590 6
imp 3591 111
all 3592
all 3593
s 3119
* 3595 30
s 3596
= 666 3597
imp 3598 6
all 3599
imp 3600 6
* 2 3597
+ 3602 20
= 10 3603
imp 3604 6
all 3605
imp 3606 6
imp 3607 6
imp 3601 3608
imp 3609 6
imp 3610 6
imp 3594 3611
imp 3612 6
imp 3613 6
imp 70 3614
imp 3615 6
imp 3616 6
all 3617
imp 3618 6
imp 3619 6
all 3620
imp 3621 6
imp 3622 880
imp 3623 6
imp 3624 6
all 3625
imp 3626 6
imp 3627 6
all 3628
imp 3629 6
imp 3630 6
all 3631
imp 3632 6
imp 3633 6
all 3634
imp 3635 6
imp 3636 6
all 3637
imp 3638 6
imp 664 3639
imp 3200 3640
all 3641
all 3642
imp 3622 943
imp 3644 6
imp 3645 6
all 3646
imp 3647 6
imp 3648 6
all 3649
imp 3650 6
imp 3651 6
all 3652
imp 3653 6
imp 3654 6
all 3655
imp 3656 6
imp 3657 6
all 3658
imp 3659 6
imp 916 3660
imp 3200 3661
all 3662
all 3663
= 1778 1995
imp 3665 6
all 3666
imp 3667 6
+ 2000 377
= 10 3669
imp 3670 6
all 3671
imp 3672 6
imp 3673 6
imp 3668 3674
imp 3675 6
imp 3676 6
imp 1993 3677
imp 3678 6
imp 3679 6
imp 70 3680
imp 3681 6
imp 3682 6
all 3683
imp 3684 6
imp 3685 6
all 3686
imp 3687 6
= 1001 1692
imp 3689 6
all 3690
imp 3691 6
imp 3692 1814
all 3693
all 3694
all 3695
imp 3696 6
imp 3688 3697
imp 3698 6
imp 3699 6
imp 3664 3700
imp 3701 6
imp 3702 6
imp 3643 3703
imp 3704 6
imp 3705 6
imp 3586 3706
imp 3707 6
imp 3708 6
all 3709
imp 3710 6
imp 3711 6
all 3712
imp 3713 6
imp 3714 6
all 3715
imp 3716 6
imp 3717 6
all 3718
imp 3719 6
imp 215 1884
all 3721
all 3722
imp 215 1923
all 3724
all 3725
imp 2703 1937
all 3727
all 3728
all 3729
imp 3730 6
imp 3726 3731
imp 3732 6
imp 3733 6
imp 3723 3734
imp 3735 6
imp 3736 6
imp 3720 3737
imp 3738 6
imp 3739 6
all 3740
imp 3741 6
imp 3742 6
all 3743
imp 3744 6
imp 3745 6
all 3746
imp 3747 6
imp 3748 6
all 3749
imp 3750 6
imp 3751 6
all 3752
imp 3753 6
imp 3754 6
all 3755
imp 3756 6
imp 3757 6
all 3758
imp 3759 6
imp 3760 6
all 3761
imp 3762 6
imp 3763 6
all 3764
imp 3765 6
+ 341 2
= 3767 1703
imp 3768 6
all 3769
imp 3770 6
+ 1708 340
= 10 3772
imp 3773 6
all 3774
imp 3775 6
imp 3776 6
imp 3771 3777
imp 3778 6
imp 3779 6
imp 1699 3780
imp 3781 6
imp 3782 6
imp 70 3783
imp 3784 6
imp 3785 6
all 3786
imp 3787 6
imp 3788 6
all 3789
imp 3790 6
* 10 340
+ 2 3792
= 30 3793
imp 1244 3794
imp 1184 3795
imp 3504 3796
all 3797
all 3798
all 3799
imp 3800 6
imp 3791 3801
imp 3802 6
imp 3803 6
imp 3476 3804
imp 3805 6
imp 3806 6
imp 3455 3807
imp 3808 6
imp 3809 6
imp 3398 3810
imp 3811 6
imp 3812 6
all 3813
imp 3814 6
imp 3815 6
all 3816
imp 3817 6
imp 3818 6
all 3819
imp 3820 6
imp 3821 6
all 3822
imp 3823 6
+ 2 221
= 30 3825
imp 1637 3826
imp 3827 1644
imp 3828 6
imp 1244 3829
imp 1184 3830
imp 2496 3831
all 3832
all 3833
all 3834
imp 3835 6
imp 3538 3836
imp 3837 6
imp 3838 6
imp 3535 3839
imp 3840 6
imp 3841 6
imp 3824 3842
imp 3843 6
imp 3844 6
all 3845
imp 3846 6
imp 3847 6
all 3848
imp 3849 6
imp 3850 6
all 3851
imp 3852 6
imp 3853 6
all 3854
imp 3855 6
imp 3856 6
all 3857
imp 3858 6
imp 3859 6
all 3860
imp 3861 6
imp 3862 6
all 3863
imp 3864 6
imp 3865 6
all 3866
imp 3867 6
spec 3764 117 1681
+ 3005 2
= 3870 3205
imp 3871 6
all 3872
imp 3873 6
+ 3210 2458
= 10 3875
imp 3876 6
all 3877
imp 3878 6
imp 3879 6
imp 3874 3880
imp 3881 6
imp 3882 6
imp 3203 3883
imp 3884 6
imp 3885 6
imp 70 3886
imp 3887 6
imp 3888 6
all 3889
imp 3890 6
imp 3891 6
all 3892
imp 3893 6
* 10 2458
+ 2 3895
= 30 3896
imp 1244 3897
imp 1184 3898
imp 3234 3899
all 3900
all 3901
all 3902
imp 3903 6
imp 3894 3904
imp 3905 6
imp 3906 6
imp 3196 3907
imp 3908 6
imp 3909 6
imp 3175 3910
imp 3911 6
imp 3912 6
imp 3118 3913
imp 3914 6
imp 3915 6
all 3916
imp 3917 6
imp 3918 6
all 3919
imp 3920 6
imp 3921 6
all 3922
imp 3923 6
imp 3924 6
all 3925
imp 3926 6
= 4 657
imp 3928 6
all 3929
imp 3930 6
imp 3931 6
imp 655 3932
imp 3933 6
imp 3934 1883
imp 1774 3935
all 3936
all 3937
= 211 1033
imp 3939 6
all 3940
imp 3941 6
imp 3942 6
imp 1030 3943
imp 3944 6
imp 3945 1151
imp 3946 6
imp 3947 6
all 3948
imp 3949 6
imp 3950 6
all 3951
imp 3952 6
imp 3953 528
imp 3954 6
imp 3955 6
imp 193 3956
imp 3957 6
imp 3958 6
all 3959
imp 3960 6
imp 3961 6
all 3962
imp 3963 6
imp 1024 3964
all 3965
imp 3966 6
imp 1020 3967
imp 3968 6
imp 3969 6
imp 159 3970
imp 3971 6
imp 3972 6
all 3973
imp 3974 6
imp 3975 6
all 3976
imp 3977 6
+ 2 1031
= 30 3979
imp 1637 3980
imp 3981 1644
imp 3982 6
imp 1244 3983
imp 3978 3984
imp 2293 3985
all 3986
all 3987
all 3988
imp 3989 6
imp 3268 3990
imp 3991 6
imp 3992 6
imp 3938 3993
imp 3994 6
imp 3995 6
imp 3927 3996
imp 3997 6
imp 3998 6
all 3999
imp 4000 6
imp 4001 6
all 4002
imp 4003 6
imp 4004 6
all 4005
imp 4006 6
imp 4007 6
all 4008
imp 4009 6
imp 4010 6
all 4011
imp 4012 6
imp 4013 6
all 4014
imp 4015 6
imp 4016 6
all 4017
imp 4018 6
spec 3866 0 1681
+ 2672 2
= 4021 3007
imp 4022 6
all 4023
imp 4024 6
+ 3012 211
= 10 4026
imp 4027 6
all 4028
imp 4029 6
imp 4030 6
imp 4025 4031
imp 4032 6
imp 4033 6
imp 3004 4034
imp 4035 6
imp 4036 6
imp 70 4037
imp 4038 6
imp 4039 6
all 4040
imp 4041 6
imp 4042 6
all 4043
imp 4044 6
* 10 211
+ 2 4046
= 30 4047
imp 1244 4048
imp 1184 4049
imp 3036 4050
all 4051
all 4052
all 4053
imp 4054 6
imp 4045 4055
imp 4056 6
imp 4057 6
imp 2997 4058
imp 4059 6
imp 4060 6
imp 2976 4061
imp 4062 6
imp 4063 6
imp 2919 4064
imp 4065 6
imp 4066 6
all 4067
imp 4068 6
imp 4069 6
all 4070
imp 4071 6
imp 4072 6
all 4073
imp 4074 6
imp 4075 6
all 4076
imp 4077 6
* 11 258
s 4079
= 32 4080
imp 4081 6
all 4082
imp 4083 6
* 2 4080
+ 4085 30
= 326 4086
imp 4087 6
all 4088
imp 4089 6
imp 4090 6
imp 4084 4091
imp 4092 6
imp 4093 1883
imp 1057 4094
all 4095
all 4096
+ 2 201
= 30 4098
imp 1637 4099
imp 4100 1644
imp 4101 6
imp 1244 4102
imp 1421 4103
imp 2101 4104
all 4105
all 4106
all 4107
imp 4108 6
imp 3070 4109
imp 4110 6
imp 4111 6
imp 4097 4112
imp 4113 6
imp 4114 6
imp 4078 4115
imp 4116 6
imp 4117 6
all 4118
imp 4119 6
imp 4120 6
all 4121
imp 4122 6
imp 4123 6
all 4124
imp 4125 6
imp 4126 6
all 4127
imp 4128 6
imp 4129 6
all 4130
imp 4131 6
imp 4132 6
all 4133
imp 4134 6
spec 4017 10 1681
+ 329 2
= 4137 2674
imp 4138 6
all 4139
imp 4140 6
+ 2679 328
= 10 4142
imp 4143 6
all 4144
imp 4145 6
imp 4146 6
imp 4141 4147
imp 4148 6
imp 4149 6
imp 2671 4150
imp 4151 6
imp 4152 6
imp 70 4153
imp 4154 6
imp 4155 6
all 4156
imp 4157 6
imp 4158 6
all 4159
imp 4160 6
* 10 328
+ 2 4162
= 30 4163
imp 1244 4164
imp 1184 4165
imp 2703 4166
all 4167
all 4168
all 4169
imp 4170 6
imp 4161 4171
imp 4172 6
imp 4173 6
imp 2664 4174
imp 4175 6
imp 4176 6
imp 2643 4177
imp 4178 6
imp 4179 6
imp 2586 4180
imp 4181 6
imp 4182 6
all 4183
imp 4184 6
imp 4185 6
all 4186
imp 4187 6
imp 4188 6
all 4189
imp 4190 6
imp 4191 6
all 4192
imp 4193 6
* 11 71
s 4195
= 32 4196
imp 4197 6
all 4198
imp 4199 6
* 2 4196
+ 4201 30
= 258 4202
imp 4203 6
all 4204
imp 4205 6
imp 4206 6
imp 4200 4207
imp 4208 6
imp 4209 1883
imp 373 4210
all 4211
all 4212
= 177 909
imp 4214 6
all 4215
imp 4216 6
imp 4217 6
imp 907 4218
imp 4219 6
imp 4220 1922
imp 373 4221
all 4222
all 4223
* 115 1031
s 4225
= 12 4226
imp 4227 6
all 4228
imp 4229 6
* 2 4226
+ 4231 10
= 221 4232
imp 4233 6
all 4234
imp 4235 6
imp 4236 6
imp 4230 4237
imp 4238 6
imp 4239 1151
imp 4240 6
imp 4241 6
all 4242
imp 4243 6
imp 4244 6
all 4245
imp 4246 6
imp 4247 528
imp 4248 6
imp 4249 6
imp 193 4250
imp 4251 6
imp 4252 6
all 4253
imp 4254 6
imp 4255 6
all 4256
imp 4257 6
imp 1024 4258
all 4259
imp 4260 6
imp 1020 4261
imp 4262 6
imp 4263 6
imp 159 4264
imp 4265 6
imp 4266 6
all 4267
imp 4268 6
imp 4269 6
all 4270
imp 4271 6
= 201 1204
imp 4273 6
all 4274
imp 4275 6
imp 4276 6
imp 1202 4277
imp 4278 6
imp 4279 1151
imp 4280 6
imp 4281 6
all 4282
imp 4283 6
imp 4284 6
all 4285
imp 4286 6
imp 4287 528
imp 4288 6
imp 4289 6
imp 193 4290
imp 4291 6
imp 4292 6
all 4293
imp 4294 6
imp 4295 6
all 4296
imp 4297 6
imp 1024 4298
all 4299
imp 4300 6
imp 1196 4301
imp 4302 6
imp 4303 6
imp 159 4304
imp 4305 6
imp 4306 6
all 4307
imp 4308 6
imp 4309 6
all 4310
imp 4311 6
+ 2 194
= 30 4313
imp 1637 4314
imp 4315 1644
imp 4316 6
imp 4312 4317
imp 4272 4318
imp 1809 4319
all 4320
all 4321
all 4322
imp 4323 6
imp 4224 4324
imp 4325 6
imp 4326 6
imp 4213 4327
imp 4328 6
imp 4329 6
imp 4194 4330
imp 4331 6
imp 4332 6
all 4333
imp 4334 6
imp 4335 6
all 4336
imp 4337 6
imp 4338 6
all 4339
imp 4340 6
imp 4341 6
all 4342
imp 4343 6
imp 4344 6
all 4345
imp 4346 6
spec 4133 30 1681
+ 222 2
= 4349 2467
imp 4350 6
all 4351
imp 4352 6
+ 2472 221
= 10 4354
imp 4355 6
all 4356
imp 4357 6
imp 4358 6
imp 4353 4359
imp 4360 6
imp 4361 6
imp 2465 4362
imp 4363 6
imp 4364 6
imp 70 4365
imp 4366 6
imp 4367 6
all 4368
imp 4369 6
imp 4370 6
all 4371
imp 4372 6
* 10 221
+ 2 4374
= 30 4375
imp 1244 4376
imp 1184 4377
imp 2496 4378
all 4379
all 4380
all 4381
imp 4382 6
imp 4373 4383
imp 4384 6
imp 4385 6
imp 2457 4386
imp 4387 6
imp 4388 6
imp 2436 4389
imp 4390 6
imp 4391 6
imp 2379 4392
imp 4393 6
imp 4394 6
all 4395
imp 4396 6
imp 4397 6
all 4398
imp 4399 6
imp 4400 6
all 4401
imp 4402 6
imp 4403 6
all 4404
imp 4405 6
+ 2 377
= 30 4407
imp 1637 4408
imp 4409 1644
imp 4410 6
imp 1244 4411
imp 1184 4412
imp 2538 4413
all 4414
all 4415
all 4416
imp 4417 6
imp 2534 4418
imp 4419 6
imp 4420 6
imp 2531 4421
imp 4422 6
imp 4423 6
imp 4406 4424
imp 4425 6
imp 4426 6
all 4427
imp 4428 6
imp 4429 6
all 4430
imp 4431 6
imp 4432 6
all 4433
imp 4434 6
imp 4435 6
all 4436
imp 4437 6
spec 4345 2 1681
= 201 657
imp 4440 6
all 4441
imp 4442 6
imp 4443 6
imp 655 4444
imp 4445 6
imp 4446 2240
imp 1774 4447
all 4448
all 4449
+ 2070 2
= 4451 224
imp 4452 6
all 4453
imp 4454 6
+ 229 1031
= 10 4456
imp 4457 6
all 4458
imp 4459 6
imp 4460 6
imp 4455 4461
imp 4462 6
imp 4463 6
imp 218 4464
imp 4465 6
imp 4466 6
imp 70 4467
imp 4468 6
imp 4469 6
all 4470
imp 4471 6
imp 4472 6
all 4473
imp 4474 6
= 331 1033
imp 4476 6
all 4477
imp 4478 6
imp 4479 6
imp 1030 4480
imp 4481 6
imp 4482 1151
imp 4483 6
imp 4484 6
all 4485
imp 4486 6
imp 4487 6
all 4488
imp 4489 6
imp 4490 528
imp 4491 6
imp 4492 6
imp 193 4493
imp 4494 6
imp 4495 6
all 4496
imp 4497 6
imp 4498 6
all 4499
imp 4500 6
imp 1024 4501
all 4502
imp 4503 6
imp 1020 4504
imp 4505 6
imp 4506 6
imp 159 4507
imp 4508 6
imp 4509 6
all 4510
imp 4511 6
imp 4512 6
all 4513
imp 4514 6
* 10 1031
+ 2 4516
= 30 4517
imp 1244 4518
imp 4515 4519
imp 2293 4520
all 4521
all 4522
all 4523
imp 4524 6
imp 4475 4525
imp 4526 6
imp 4527 6
imp 2265 4528
imp 4529 6
imp 4530 6
imp 4450 4531
imp 4532 6
imp 4533 6
imp 2187 4534
imp 4535 6
imp 4536 6
all 4537
imp 4538 6
imp 4539 6
all 4540
imp 4541 6
imp 4542 6
all 4543
imp 4544 6
imp 4545 6
all 4546
imp 4547 6
* 11 117
s 4549
= 32 4550
imp 4551 6
all 4552
imp 4553 6
* 2 4550
+ 4555 30
= 177 4556
imp 4557 6
all 4558
imp 4559 6
imp 4560 6
imp 4554 4561
imp 4562 6
= 377 1850
imp 4564 6
all 4565
imp 4566 6
imp 4567 6
imp 1848 4568
imp 4569 6
imp 4570 1875
imp 4571 6
imp 4572 6
all 4573
imp 4574 6
imp 4575 6
all 4576
imp 4577 6
imp 4563 4578
imp 765 4579
all 4580
all 4581
* 11 13
s 4583
= 32 4584
imp 4585 6
all 4586
imp 4587 6
* 2 4584
+ 4589 30
= 20 4590
imp 4591 6
all 4592
imp 4593 6
imp 4594 6
imp 4588 4595
imp 4596 6
= 377 1904
imp 4598 6
all 4599
imp 4600 6
imp 4601 6
imp 1903 4602
imp 4603 6
imp 4604 1342
imp 4605 6
imp 4606 6
imp 1899 4607
imp 4608 6
imp 4609 6
all 4610
imp 4611 6
imp 4612 6
all 4613
imp 4614 6
imp 4597 4615
imp 765 4616
all 4617
all 4618
imp 210 1151
imp 4620 6
imp 4621 6
all 4622
imp 4623 6
imp 4624 6
all 4625
imp 4626 6
imp 4627 528
imp 4628 6
imp 4629 6
imp 193 4630
imp 4631 6
imp 4632 6
all 4633
imp 4634 6
imp 4635 6
all 4636
imp 4637 6
imp 1024 4638
all 4639
imp 4640 6
imp 1020 4641
imp 4642 6
imp 4643 6
imp 159 4644
imp 4645 6
imp 4646 6
all 4647
imp 4648 6
imp 4649 6
all 4650
imp 4651 6
imp 581 1151
imp 4653 6
imp 4654 6
all 4655
imp 4656 6
imp 4657 6
all 4658
imp 4659 6
imp 4660 528
imp 4661 6
imp 4662 6
imp 193 4663
imp 4664 6
imp 4665 6
all 4666
imp 4667 6
imp 4668 6
all 4669
imp 4670 6
imp 1024 4671
all 4672
imp 4673 6
imp 1196 4674
imp 4675 6
imp 4676 6
imp 159 4677
imp 4678 6
imp 4679 6
all 4680
imp 4681 6
imp 4682 6
all 4683
imp 4684 6
+ 2 566
= 30 4686
imp 1637 4687
imp 4688 1644
imp 4689 6
imp 4685 4690
imp 4652 4691
imp 2331 4692
all 4693
all 4694
all 4695
imp 4696 6
imp 4619 4697
imp 4698 6
imp 4699 6
imp 4582 4700
imp 4701 6
imp 4702 6
imp 4548 4703
imp 4704 6
imp 4705 6
all 4706
imp 4707 6
imp 4708 6
all 4709
imp 4710 6
imp 4711 6
all 4712
imp 4713 6
spec 4436 20 1681
* 11 377
s 4716
= 32 4717
imp 4718 6
all 4719
imp 4720 6
* 2 4717
+ 4722 30
= 194 4723
imp 4724 6
all 4725
imp 4726 6
imp 4727 6
imp 4721 4728
imp 4729 6
imp 4730 2037
imp 1057 4731
all 4732
all 4733
+ 312 2
= 4735 2072
imp 4736 6
all 4737
imp 4738 6
+ 2077 201
= 10 4740
imp 4741 6
all 4742
imp 4743 6
imp 4744 6
imp 4739 4745
imp 4746 6
imp 4747 6
imp 2069 4748
imp 4749 6
imp 4750 6
imp 70 4751
imp 4752 6
imp 4753 6
all 4754
imp 4755 6
imp 4756 6
all 4757
imp 4758 6
* 115 340
s 4760
= 12 4761
imp 4762 6
all 4763
imp 4764 6
* 2 4761
+ 4766 10
= 1700 4767
imp 4768 6
all 4769
imp 4770 6
imp 4771 6
imp 4765 4772
imp 4773 6
imp 4774 1151
imp 4775 6
imp 4776 6
all 4777
imp 4778 6
imp 4779 6
all 4780
imp 4781 6
imp 4782 528
imp 4783 6
imp 4784 6
imp 193 4785
imp 4786 6
imp 4787 6
all 4788
imp 4789 6
imp 4790 6
all 4791
imp 4792 6
imp 1024 4793
all 4794
imp 4795 6
imp 1020 4796
imp 4797 6
imp 4798 6
imp 159 4799
imp 4800 6
imp 4801 6
all 4802
imp 4803 6
imp 4804 6
all 4805
imp 4806 6
* 10 201
+ 2 4808
= 30 4809
imp 1244 4810
imp 4807 4811
imp 2101 4812
all 4813
all 4814
all 4815
imp 4816 6
imp 4759 4817
imp 4818 6
imp 4819 6
imp 2062 4820
imp 4821 6
imp 4822 6
imp 4734 4823
imp 4824 6
imp 4825 6
imp 1985 4826
imp 4827 6
imp 4828 6
all 4829
imp 4830 6
imp 4831 6
all 4832
imp 4833 6
imp 4834 6
all 4835
imp 4836 6
imp 4837 6
all 4838
imp 4839 6
imp 1471 1875
imp 4841 6
imp 4842 6
all 4843
imp 4844 6
imp 4845 6
all 4846
imp 4847 6
imp 916 4848
imp 968 4849
all 4850
all 4851
imp 1899 1528
imp 4853 6
imp 4854 6
all 4855
imp 4856 6
imp 4857 6
all 4858
imp 4859 6
imp 1456 4860
imp 968 4861
all 4862
all 4863
imp 1020 1233
imp 4865 6
imp 4866 6
imp 159 4867
imp 4868 6
imp 4869 6
all 4870
imp 4871 6
imp 4872 6
all 4873
imp 4874 6
imp 1196 1577
imp 4876 6
imp 4877 6
imp 159 4878
imp 4879 6
imp 4880 6
all 4881
imp 4882 6
imp 4883 6
all 4884
imp 4885 6
+ 2 4
= 30 4887
imp 1637 4888
imp 4889 1644
imp 4890 6
imp 4886 4891
imp 4875 4892
imp 2139 4893
all 4894
all 4895
all 4896
imp 4897 6
imp 4864 4898
imp 4899 6
imp 4900 6
imp 4852 4901
imp 4902 6
imp 4903 6
imp 4840 4904
imp 4905 6
imp 4906 6
all 4907
imp 4908 6
imp 4909 6
all 4910
imp 4911 6
spec 4712 13 1681
* 11 566
s 4914
= 32 4915
imp 4916 6
all 4917
imp 4918 6
* 2 4915
+ 4920 30
= 377 4921
imp 4922 6
all 4923
imp 4924 6
imp 4925 6
imp 4919 4926
imp 4927 6
imp 4928 1745
imp 373 4929
all 4930
all 4931
= 4 909
imp 4933 6
all 4934
imp 4935 6
imp 4936 6
imp 907 4937
imp 4938 6
imp 4939 1766
imp 373 4940
all 4941
all 4942
+ 1061 2
= 4944 1780
imp 4945 6
all 4946
imp 4947 6
+ 1785 194
= 10 4949
imp 4950 6
all 4951
imp 4952 6
imp 4953 6
imp 4948 4954
imp 4955 6
imp 4956 6
imp 1777 4957
imp 4958 6
imp 4959 6
imp 70 4960
imp 4961 6
imp 4962 6
all 4963
imp 4964 6
imp 4965 6
all 4966
imp 4967 6
* 115 2458
s 4969
= 12 4970
imp 4971 6
all 4972
imp 4973 6
* 2 4970
+ 4975 10
= 340 4976
imp 4977 6
all 4978
imp 4979 6
imp 4980 6
imp 4974 4981
imp 4982 6
imp 4983 1151
imp 4984 6
imp 4985 6
all 4986
imp 4987 6
imp 4988 6
all 4989
imp 4990 6
imp 4991 528
imp 4992 6
imp 4993 6
imp 193 4994
imp 4995 6
imp 4996 6
all 4997
imp 4998 6
imp 4999 6
all 5000
imp 5001 6
imp 1024 5002
all 5003
imp 5004 6
imp 1020 5005
imp 5006 6
imp 5007 6
imp 159 5008
imp 5009 6
imp 5010 6
all 5011
imp 5012 6
imp 5013 6
all 5014
imp 5015 6
= 211 1204
imp 5017 6
all 5018
imp 5019 6
imp 5020 6
imp 1202 5021
imp 5022 6
imp 5023 1151
imp 5024 6
imp 5025 6
all 5026
imp 5027 6
imp 5028 6
all 5029
imp 5030 6
imp 5031 528
imp 5032 6
imp 5033 6
imp 193 5034
imp 5035 6
imp 5036 6
all 5037
imp 5038 6
imp 5039 6
all 5040
imp 5041 6
imp 1024 5042
all 5043
imp 5044 6
imp 1196 5045
imp 5046 6
imp 5047 6
imp 159 5048
imp 5049 6
imp 5050 6
all 5051
imp 5052 6
imp 5053 6
all 5054
imp 5055 6
* 10 194
+ 2 5057
= 30 5058
imp 5056 5059
imp 5016 5060
imp 1809 5061
all 5062
all 5063
all 5064
imp 5065 6
imp 4968 5066
imp 5067 6
imp 5068 6
imp 4943 5069
imp 5070 6
imp 5071 6
imp 4932 5072
imp 5073 6
imp 5074 6
imp 1691 5075
imp 5076 6
imp 5077 6
all 5078
imp 5079 6
imp 5080 6
all 5081
imp 5082 6
imp 5083 6
all 5084
imp 5085 6
imp 5086 6
all 5087
imp 5088 6
= 258 1865
imp 5090 6
all 5091
imp 5092 6
imp 5093 6
imp 1863 5094
imp 5095 6
imp 5096 1342
imp 5097 6
imp 5098 6
imp 2857 5099
imp 5100 6
imp 5101 6
all 5102
imp 5103 6
imp 5104 6
all 5105
imp 5106 6
imp 4597 5107
imp 1092 5108
all 5109
all 5110
* 11 33
s 5112
= 32 5113
imp 5114 6
all 5115
imp 5116 6
* 2 5113
+ 5118 30
= 40 5119
imp 5120 6
all 5121
imp 5122 6
imp 5123 6
imp 5117 5124
imp 5125 6
= 258 1892
imp 5127 6
all 5128
imp 5129 6
imp 5130 6
imp 1891 5131
imp 5132 6
imp 5133 3340
imp 5134 6
imp 5135 6
all 5136
imp 5137 6
imp 5138 6
all 5139
imp 5140 6
imp 5126 5141
imp 1092 5142
all 5143
all 5144
imp 1020 4674
imp 5146 6
imp 5147 6
imp 159 5148
imp 5149 6
imp 5150 6
all 5151
imp 5152 6
imp 5153 6
all 5154
imp 5155 6
* 115 326
s 5157
= 12 5158
imp 5159 6
all 5160
imp 5161 6
* 2 5158
+ 5163 10
= 4 5164
imp 5165 6
all 5166
imp 5167 6
imp 5168 6
imp 5162 5169
imp 5170 6
imp 5171 1151
imp 5172 6
imp 5173 6
all 5174
imp 5175 6
imp 5176 6
all 5177
imp 5178 6
imp 5179 528
imp 5180 6
imp 5181 6
imp 193 5182
imp 5183 6
imp 5184 6
all 5185
imp 5186 6
imp 5187 6
all 5188
imp 5189 6
imp 1024 5190
all 5191
imp 5192 6
imp 1196 5193
imp 5194 6
imp 5195 6
imp 159 5196
imp 5197 6
imp 5198 6
all 5199
imp 5200 6
imp 5201 6
all 5202
imp 5203 6
+ 2 326
= 30 5205
imp 1637 5206
imp 5207 1644
imp 5208 6
imp 5204 5209
imp 5156 5210
imp 1930 5211
all 5212
all 5213
all 5214
imp 5215 6
imp 5145 5216
imp 5217 6
imp 5218 6
imp 5111 5219
imp 5220 6
imp 5221 6
imp 5089 5222
imp 5223 6
imp 5224 6
all 5225
imp 5226 6
spec 4910 40 1681
= 3 201
imp 5229 6
all 5230
imp 5231 6
imp 5232 641
all 5233
all 5234
all 5235
* 11 4
s 5237
= 32 5238
imp 5239 6
all 5240
imp 5241 6
* 2 5238
+ 5243 30
= 566 5244
imp 5245 6
all 5246
imp 5247 6
imp 5248 6
imp 5242 5249
imp 5250 6
= 666 3205
imp 5252 6
all 5253
imp 5254 6
+ 3210 20
= 10 5256
imp 5257 6
all 5258
imp 5259 6
imp 5260 6
imp 5255 5261
imp 5262 6
imp 5263 6
imp 3203 5264
imp 5265 6
imp 5266 6
imp 70 5267
imp 5268 6
imp 5269 6
all 5270
imp 5271 6
imp 5272 6
all 5273
imp 5274 6
imp 5275 880
imp 5276 6
imp 5277 6
all 5278
imp 5279 6
imp 5280 6
all 5281
imp 5282 6
imp 5283 6
all 5284
imp 5285 6
imp 5286 6
all 5287
imp 5288 6
imp 5289 6
all 5290
imp 5291 6
imp 5251 5292
imp 2528 5293
all 5294
all 5295
imp 5275 943
imp 5297 6
imp 5298 6
all 5299
imp 5300 6
imp 5301 6
all 5302
imp 5303 6
imp 5304 6
all 5305
imp 5306 6
imp 5307 6
all 5308
imp 5309 6
imp 5310 6
all 5311
imp 5312 6
imp 4093 5313
imp 2528 5314
all 5315
all 5316
= 1778 1063
imp 5318 6
all 5319
imp 5320 6
+ 1068 377
= 10 5322
imp 5323 6
all 5324
imp 5325 6
imp 5326 6
imp 5321 5327
imp 5328 6
imp 5329 6
imp 1060 5330
imp 5331 6
imp 5332 6
imp 70 5333
imp 5334 6
imp 5335 6
all 5336
imp 5337 6
imp 5338 6
all 5339
imp 5340 6
* 115 211
s 5342
= 12 5343
imp 5344 6
all 5345
imp 5346 6
* 2 5343
+ 5348 10
= 2458 5349
imp 5350 6
all 5351
imp 5352 6
imp 5353 6
imp 5347 5354
imp 5355 6
imp 5356 1151
imp 5357 6
imp 5358 6
all 5359
imp 5360 6
imp 5361 6
all 5362
imp 5363 6
imp 5364 528
imp 5365 6
imp 5366 6
imp 193 5367
imp 5368 6
imp 5369 6
all 5370
imp 5371 6
imp 5372 6
all 5373
imp 5374 6
imp 1024 5375
all 5376
imp 5377 6
imp 1020 5378
imp 5379 6
imp 5380 6
imp 159 5381
imp 5382 6
imp 5383 6
all 5384
imp 5385 6
imp 5386 6
all 5387
imp 5388 6
imp 1196 1410
imp 5390 6
imp 5391 6
imp 159 5392
imp 5393 6
imp 5394 6
all 5395
imp 5396 6
imp 5397 6
all 5398
imp 5399 6
imp 5400 1812
imp 5389 5401
imp 2538 5402
all 5403
all 5404
all 5405
imp 5406 6
imp 5341 5407
imp 5408 6
imp 5409 6
imp 5317 5410
imp 5411 6
imp 5412 6
imp 5296 5413
imp 5414 6
imp 5415 6
imp 5236 5416
imp 5417 6
imp 5418 6
all 5419
imp 5420 6
imp 5421 6
all 5422
imp 5423 6
imp 5424 6
all 5425
imp 5426 6
imp 5427 6
all 5428
imp 5429 6
= 32 2783
imp 5431 6
all 5432
imp 5433 6
+ 2788 30
= 71 5435
imp 5436 6
all 5437
imp 5438 6
imp 5439 6
imp 5434 5440
imp 5441 6
imp 5442 1342
imp 5443 6
imp 5444 6
imp 1513 5445
imp 5446 6
imp 5447 6
all 5448
imp 5449 6
imp 5450 6
all 5451
imp 5452 6
imp 1456 5453
imp 649 5454
all 5455
all 5456
imp 1636 1935
imp 1588 5458
imp 1005 5459
all 5460
all 5461
all 5462
imp 5463 6
imp 3320 5464
imp 5465 6
imp 5466 6
imp 5457 5467
imp 5468 6
imp 5469 6
imp 5430 5470
imp 5471 6
spec 5225 33 1681
mp 5430 1681 1681
mp 5457 1681 1681
mp 3320 1681 1681
imp 1196 4641
imp 5477 6
imp 5478 6
imp 159 5479
imp 5480 6
imp 5481 6
all 5482
imp 5483 6
imp 5484 6
all 5485
imp 5486 6
* 10 326
+ 2 5488
= 30 5489
imp 5487 5490
imp 4272 5491
imp 1930 5492
all 5493
all 5494
all 5495
= 32 1300
imp 5497 6
all 5498
imp 5499 6
+ 1305 30
= 258 5501
imp 5502 6
all 5503
imp 5504 6
imp 5505 6
imp 5500 5506
imp 5507 6
imp 5508 1342
imp 5509 6
imp 5510 6
imp 2857 5511
imp 5512 6
imp 5513 6
all 5514
imp 5515 6
imp 5516 6
all 5517
imp 5518 6
imp 4597 5519
imp 1092 5520
all 5521
all 5522
= 40 84
imp 5524 6
all 5525
imp 5526 6
imp 5527 6
imp 82 5528
imp 5529 6
imp 5530 3348
imp 1092 5531
all 5532
all 5533
= 4 1596
imp 5535 6
all 5536
imp 5537 6
imp 5538 6
imp 1594 5539
imp 5540 6
imp 5541 1151
imp 5542 6
imp 5543 6
all 5544
imp 5545 6
imp 5546 6
all 5547
imp 5548 6
imp 5549 528
imp 5550 6
imp 5551 6
imp 193 5552
imp 5553 6
imp 5554 6
all 5555
imp 5556 6
imp 5557 6
all 5558
imp 5559 6
imp 1024 5560
all 5561
imp 5562 6
imp 1196 5563
imp 5564 6
imp 5565 6
imp 159 5566
imp 5567 6
imp 5568 6
all 5569
imp 5570 6
imp 5571 6
all 5572
imp 5573 6
imp 5574 5209
imp 5156 5575
imp 1930 5576
all 5577
all 5578
all 5579
imp 5534 5580
imp 5523 5581
imp 5496 5582
* 10 4
+ 2 5584
= 30 5585
imp 1432 5586
imp 1421 5587
imp 2139 5588
all 5589
all 5590
all 5591
imp 916 1497
imp 968 5593
all 5594
all 5595
imp 968 1537
all 5597
all 5598
imp 1636 4891
imp 4875 5600
imp 2139 5601
all 5602
all 5603
all 5604
imp 5599 5605
imp 5596 5606
imp 5592 5607
all 5608
* 115 328
s 5610
= 12 5611
imp 5612 6
all 5613
imp 5614 6
* 2 5611
+ 5616 10
= 211 5617
imp 5618 6
all 5619
imp 5620 6
imp 5621 6
imp 5615 5622
imp 5623 6
imp 5624 1151
imp 5625 6
imp 5626 6
all 5627
imp 5628 6
imp 5629 6
all 5630
imp 5631 6
imp 5632 528
imp 5633 6
imp 5634 6
imp 193 5635
imp 5636 6
imp 5637 6
all 5638
imp 5639 6
imp 5640 6
all 5641
imp 5642 6
imp 1024 5643
all 5644
imp 5645 6
imp 1020 5646
imp 5647 6
imp 5648 6
imp 159 5649
imp 5650 6
imp 5651 6
all 5652
imp 5653 6
imp 5654 6
all 5655
imp 5656 6
imp 1196 4261
imp 5658 6
imp 5659 6
imp 159 5660
imp 5661 6
imp 5662 6
all 5663
imp 5664 6
imp 5665 6
all 5666
imp 5667 6
* 10 566
+ 2 5669
= 30 5670
imp 5668 5671
imp 5657 5672
imp 2331 5673
all 5674
all 5675
all 5676
= 177 1449
imp 5678 6
all 5679
imp 5680 6
imp 5681 6
imp 1447 5682
imp 5683 6
* 160 566
s 5685
= 12 5686
imp 5687 6
all 5688
imp 5689 6
* 2 5686
+ 5691 10
= 377 5692
imp 5693 6
all 5694
imp 5695 6
imp 5696 6
imp 5690 5697
imp 5698 6
imp 5699 3340
imp 5700 6
imp 5701 6
all 5702
imp 5703 6
imp 5704 6
all 5705
imp 5706 6
imp 5684 5707
imp 765 5708
all 5709
all 5710
= 32 5686
imp 5712 6
all 5713
imp 5714 6
+ 5691 30
= 377 5716
imp 5717 6
all 5718
imp 5719 6
imp 5720 6
imp 5715 5721
imp 5722 6
imp 5723 1342
imp 5724 6
imp 5725 6
imp 2857 5726
imp 5727 6
imp 5728 6
all 5729
imp 5730 6
imp 5731 6
all 5732
imp 5733 6
imp 91 5734
imp 765 5735
all 5736
all 5737
= 201 1548
imp 5739 6
all 5740
imp 5741 6
imp 5742 6
imp 1546 5743
imp 5744 6
imp 5745 1151
imp 5746 6
imp 5747 6
all 5748
imp 5749 6
imp 5750 6
all 5751
imp 5752 6
imp 5753 528
imp 5754 6
imp 5755 6
imp 193 5756
imp 5757 6
imp 5758 6
all 5759
imp 5760 6
imp 5761 6
all 5762
imp 5763 6
imp 1024 5764
all 5765
imp 5766 6
imp 1020 5767
imp 5768 6
imp 5769 6
imp 159 5770
imp 5771 6
imp 5772 6
all 5773
imp 5774 6
imp 5775 6
all 5776
imp 5777 6
imp 1636 4690
imp 5778 5779
imp 2331 5780
all 5781
all 5782
all 5783
imp 5738 5784
imp 5711 5785
imp 5677 5786
all 5787
all 5788
* 160 377
s 5790
= 12 5791
imp 5792 6
all 5793
imp 5794 6
* 2 5791
+ 5796 10
= 194 5797
imp 5798 6
all 5799
imp 5800 6
imp 5801 6
imp 5795 5802
imp 5803 6
imp 5804 1528
imp 5805 6
imp 5806 6
all 5807
imp 5808 6
imp 5809 6
all 5810
imp 5811 6
imp 1456 5812
imp 2528 5813
all 5814
all 5815
= 32 5791
imp 5817 6
all 5818
imp 5819 6
+ 5796 30
= 194 5821
imp 5822 6
all 5823
imp 5824 6
imp 5825 6
imp 5820 5826
imp 5827 6
imp 5828 1342
imp 5829 6
imp 5830 6
imp 1471 5831
imp 5832 6
imp 5833 6
all 5834
imp 5835 6
imp 5836 6
all 5837
imp 5838 6
imp 91 5839
imp 2528 5840
all 5841
all 5842
imp 1636 4411
imp 1588 5844
imp 2538 5845
all 5846
all 5847
all 5848
imp 5843 5849
imp 5816 5850
imp 5406 5851
all 5852
all 5853
all 5854
imp 1196 5646
imp 5856 6
imp 5857 6
imp 159 5858
imp 5859 6
imp 5860 6
all 5861
imp 5862 6
imp 5863 6
all 5864
imp 5865 6
imp 5866 1435
imp 5016 5867
imp 1809 5868
all 5869
all 5870
all 5871
* 160 194
s 5873
= 12 5874
imp 5875 6
all 5876
imp 5877 6
* 2 5874
+ 5879 10
= 201 5880
imp 5881 6
all 5882
imp 5883 6
imp 5884 6
imp 5878 5885
imp 5886 6
imp 5887 5726
imp 5888 6
imp 5889 6
all 5890
imp 5891 6
imp 5892 6
all 5893
imp 5894 6
imp 1456 5895
imp 373 5896
all 5897
all 5898
= 32 5874
imp 5900 6
all 5901
imp 5902 6
+ 5879 30
= 201 5904
imp 5905 6
all 5906
imp 5907 6
imp 5908 6
imp 5903 5909
imp 5910 6
imp 5911 1342
imp 5912 6
imp 5913 6
imp 5699 5914
imp 5915 6
imp 5916 6
all 5917
imp 5918 6
imp 5919 6
all 5920
imp 5921 6
imp 91 5922
imp 373 5923
all 5924
all 5925
imp 1809 1648
all 5927
all 5928
all 5929
imp 5926 5930
imp 5899 5931
imp 5872 5932
all 5933
all 5934
all 5935
all 5936
imp 1196 5378
imp 5938 6
imp 5939 6
imp 159 5940
imp 5941 6
imp 5942 6
all 5943
imp 5944 6
imp 5945 6
all 5946
imp 5947 6
imp 5948 1435
imp 4807 5949
imp 1373 5950
all 5951
all 5952
all 5953
* 160 201
s 5955
= 12 5956
imp 5957 6
all 5958
imp 5959 6
* 2 5956
+ 5961 10
= 1031 5962
imp 5963 6
all 5964
imp 5965 6
imp 5966 6
imp 5960 5967
imp 5968 6
imp 5969 5831
imp 5970 6
imp 5971 6
all 5972
imp 5973 6
imp 5974 6
all 5975
imp 5976 6
imp 1456 5977
imp 409 5978
all 5979
all 5980
= 32 5956
imp 5982 6
all 5983
imp 5984 6
+ 5961 30
= 1031 5986
imp 5987 6
all 5988
imp 5989 6
imp 5990 6
imp 5985 5991
imp 5992 6
imp 5993 1342
imp 5994 6
imp 5995 6
imp 5804 5996
imp 5997 6
imp 5998 6
all 5999
imp 6000 6
imp 6001 6
all 6002
imp 6003 6
imp 91 6004
imp 409 6005
all 6006
all 6007
imp 6008 1652
imp 5981 6009
imp 5954 6010
all 6011
all 6012
all 6013
all 6014
all 6015
* 115 1700
s 6017
= 12 6018
imp 6019 6
all 6020
imp 6021 6
* 2 6018
+ 6023 10
= 331 6024
imp 6025 6
all 6026
imp 6027 6
imp 6028 6
imp 6022 6029
imp 6030 6
imp 6031 1151
imp 6032 6
imp 6033 6
all 6034
imp 6035 6
imp 6036 6
all 6037
imp 6038 6
imp 6039 528
imp 6040 6
imp 6041 6
imp 193 6042
imp 6043 6
imp 6044 6
all 6045
imp 6046 6
imp 6047 6
all 6048
imp 6049 6
imp 1024 6050
all 6051
imp 6052 6
imp 1020 6053
imp 6054 6
imp 6055 6
imp 159 6056
imp 6057 6
imp 6058 6
all 6059
imp 6060 6
imp 6061 6
all 6062
imp 6063 6
= 340 1033
imp 6065 6
all 6066
imp 6067 6
imp 6068 6
imp 1030 6069
imp 6070 6
imp 6071 1151
imp 6072 6
imp 6073 6
all 6074
imp 6075 6
imp 6076 6
all 6077
imp 6078 6
imp 6079 528
imp 6080 6
imp 6081 6
imp 193 6082
imp 6083 6
imp 6084 6
all 6085
imp 6086 6
imp 6087 6
all 6088
imp 6089 6
imp 1024 6090
all 6091
imp 6092 6
imp 1196 6093
imp 6094 6
imp 6095 6
imp 159 6096
imp 6097 6
imp 6098 6
all 6099
imp 6100 6
imp 6101 6
all 6102
imp 6103 6
imp 6104 1435
imp 6064 6105
imp 1373 6106
all 6107
all 6108
all 6109
* 160 1031
s 6111
= 12 6112
imp 6113 6
all 6114
imp 6115 6
* 2 6112
+ 6117 10
= 221 6118
imp 6119 6
all 6120
imp 6121 6
imp 6122 6
imp 6116 6123
imp 6124 6
= 201 1479
imp 6126 6
all 6127
imp 6128 6
imp 6129 6
imp 1477 6130
imp 6131 6
imp 6132 1342
imp 6133 6
imp 6134 6
imp 6125 6135
imp 6136 6
imp 6137 6
all 6138
imp 6139 6
imp 6140 6
all 6141
imp 6142 6
imp 1456 6143
imp 409 6144
all 6145
all 6146
= 201 1506
imp 6148 6
all 6149
imp 6150 6
imp 6151 6
imp 1505 6152
imp 6153 6
= 32 6112
imp 6155 6
all 6156
imp 6157 6
+ 6117 30
= 221 6159
imp 6160 6
all 6161
imp 6162 6
imp 6163 6
imp 6158 6164
imp 6165 6
imp 6166 1342
imp 6167 6
imp 6168 6
imp 6154 6169
imp 6170 6
imp 6171 6
all 6172
imp 6173 6
imp 6174 6
all 6175
imp 6176 6
imp 91 6177
imp 409 6178
all 6179
all 6180
imp 6181 1652
imp 6147 6182
imp 6110 6183
all 6184
all 6185
all 6186
all 6187
all 6188
all 6189
* 115 331
s 6191
= 12 6192
imp 6193 6
all 6194
imp 6195 6
* 2 6192
+ 6197 10
= 1692 6198
imp 6199 6
all 6200
imp 6201 6
imp 6202 6
imp 6196 6203
imp 6204 6
imp 6205 1151
imp 6206 6
imp 6207 6
all 6208
imp 6209 6
imp 6210 6
all 6211
imp 6212 6
imp 6213 528
imp 6214 6
imp 6215 6
imp 193 6216
imp 6217 6
imp 6218 6
all 6219
imp 6220 6
imp 6221 6
all 6222
imp 6223 6
imp 1024 6224
all 6225
imp 6226 6
imp 1020 6227
imp 6228 6
imp 6229 6
imp 159 6230
imp 6231 6
imp 6232 6
all 6233
imp 6234 6
imp 6235 6
all 6236
imp 6237 6
imp 6238 1436
imp 1373 6239
all 6240
all 6241
all 6242
* 160 221
s 6244
= 12 6245
imp 6246 6
all 6247
imp 6248 6
* 2 6245
+ 6250 10
= 328 6251
imp 6252 6
all 6253
imp 6254 6
imp 6255 6
imp 6249 6256
imp 6257 6
imp 6258 1489
imp 6259 6
imp 6260 6
all 6261
imp 6262 6
imp 6263 6
all 6264
imp 6265 6
imp 1456 6266
imp 409 6267
all 6268
all 6269
= 32 6245
imp 6271 6
all 6272
imp 6273 6
+ 6250 30
= 328 6275
imp 6276 6
all 6277
imp 6278 6
imp 6279 6
imp 6274 6280
imp 6281 6
imp 6282 1342
imp 6283 6
imp 6284 6
imp 1513 6285
imp 6286 6
imp 6287 6
all 6288
imp 6289 6
imp 6290 6
all 6291
imp 6292 6
imp 91 6293
imp 409 6294
all 6295
all 6296
imp 6297 1652
imp 6270 6298
imp 6243 6299
all 6300
all 6301
all 6302
all 6303
all 6304
all 6305
all 6306
= 1986 1381
imp 6308 6
all 6309
imp 6310 6
imp 6311 6
imp 1379 6312
imp 6313 6
imp 6314 1151
imp 6315 6
imp 6316 6
all 6317
imp 6318 6
imp 6319 6
all 6320
imp 6321 6
imp 6322 528
imp 6323 6
imp 6324 6
imp 193 6325
imp 6326 6
imp 6327 6
all 6328
imp 6329 6
imp 6330 6
all 6331
imp 6332 6
imp 1024 6333
all 6334
imp 6335 6
imp 1020 6336
imp 6337 6
imp 6338 6
imp 159 6339
imp 6340 6
imp 6341 6
all 6342
imp 6343 6
imp 6344 6
all 6345
imp 6346 6
imp 6347 1436
imp 1373 6348
all 6349
all 6350
all 6351
= 211 1464
imp 6353 6
all 6354
imp 6355 6
imp 6356 6
imp 1462 6357
imp 6358 6
imp 6359 1489
imp 6360 6
imp 6361 6
all 6362
imp 6363 6
imp 6364 6
all 6365
imp 6366 6
imp 1456 6367
imp 409 6368
all 6369
all 6370
= 211 1518
imp 6372 6
all 6373
imp 6374 6
imp 6375 6
imp 1517 6376
imp 6377 6
imp 6378 1342
imp 6379 6
imp 6380 6
imp 1513 6381
imp 6382 6
imp 6383 6
all 6384
imp 6385 6
imp 6386 6
all 6387
imp 6388 6
imp 91 6389
imp 409 6390
all 6391
all 6392
imp 6393 1652
imp 6371 6394
imp 6352 6395
all 6396
all 6397
all 6398
all 6399
all 6400
all 6401
all 6402
all 6403
mp 1665 1681 1681
spec 1664 20 6405
spec 6404 13 6406
spec 6307 40 6407
spec 6190 33 6408
spec 6016 177 6409
spec 5937 117 6410
spec 5855 0 6411
spec 5789 10 6412
spec 5609 30 6413
spec 5583 2 6414
= 201 1596
imp 6416 6
all 6417
imp 6418 6
imp 6419 6
imp 1594 6420
imp 6421 6
imp 6422 1151
imp 6423 6
imp 6424 6
all 6425
imp 6426 6
imp 6427 6
all 6428
imp 6429 6
imp 6430 528
imp 6431 6
imp 6432 6
imp 193 6433
imp 6434 6
imp 6435 6
all 6436
imp 6437 6
imp 6438 6
all 6439
imp 6440 6
imp 1024 6441
all 6442
imp 6443 6
imp 1196 6444
imp 6445 6
imp 6446 6
imp 159 6447
imp 6448 6
imp 6449 6
all 6450
imp 6451 6
imp 6452 6
all 6453
imp 6454 6
imp 6455 5490
imp 4272 6456
imp 1930 6457
all 6458
all 6459
all 6460
imp 5089 6461
imp 1636 5586
imp 1421 6463
imp 2139 6464
all 6465
all 6466
all 6467
imp 4840 6468
all 6469
= 211 1548
imp 6471 6
all 6472
imp 6473 6
imp 6474 6
imp 1546 6475
imp 6476 6
imp 6477 1151
imp 6478 6
imp 6479 6
all 6480
imp 6481 6
imp 6482 6
all 6483
imp 6484 6
imp 6485 528
imp 6486 6
imp 6487 6
imp 193 6488
imp 6489 6
imp 6490 6
all 6491
imp 6492 6
imp 6493 6
all 6494
imp 6495 6
imp 1024 6496
all 6497
imp 6498 6
imp 1020 6499
imp 6500 6
imp 6501 6
imp 159 6502
imp 6503 6
imp 6504 6
all 6505
imp 6506 6
imp 6507 6
all 6508
imp 6509 6
imp 1636 5671
imp 6510 6511
imp 2331 6512
all 6513
all 6514
all 6515
imp 4548 6516
all 6517
all 6518
imp 1636 1812
imp 1588 6520
imp 2538 6521
all 6522
all 6523
all 6524
imp 4406 6525
all 6526
all 6527
all 6528
= 972 2674
imp 6530 6
all 6531
imp 6532 6
+ 2679 258
= 10 6534
imp 6535 6
all 6536
imp 6537 6
imp 6538 6
imp 6533 6539
imp 6540 6
imp 6541 6
imp 2671 6542
imp 6543 6
imp 6544 6
imp 70 6545
imp 6546 6
imp 6547 6
all 6548
imp 6549 6
imp 6550 6
all 6551
imp 6552 6
imp 2703 1249
all 6554
all 6555
all 6556
imp 6557 6
imp 6553 6558
imp 6559 6
imp 6560 6
imp 2664 6561
imp 6562 6
imp 6563 6
imp 2643 6564
imp 6565 6
imp 6566 6
imp 2586 6567
imp 6568 6
imp 6569 6
all 6570
imp 6571 6
imp 6572 6
all 6573
imp 6574 6
imp 6575 6
all 6576
imp 6577 6
imp 6578 6
all 6579
imp 6580 6
imp 1809 1668
all 6582
all 6583
all 6584
imp 6581 6585
all 6586
all 6587
all 6588
all 6589
mp 1679 1681 1681
spec 1678 177 6591
spec 6590 117 6592
spec 6529 20 6593
spec 6519 13 6594
spec 6470 40 6595
spec 6462 33 6596
mp 5430 6597 1681
mp 1253 6415 6598
mp 5457 6599 1681
mp 3320 6600 1681
mp 5463 5476 6601
intro 6602
mp 5466 5475 6603
intro 6604
mp 5469 5474 6605
intro 6606
mp 5472 5473 6607
intro 6608
mp 5227 5228 6609
intro 6610
mp 4912 4913 6611
intro 6612
mp 4714 4715 6613
intro 6614
mp 4438 4439 6615
intro 6616
mp 4347 4348 6617
intro 6618
mp 4135 4136 6619
intro 6620
mp 4019 4020 6621
intro 6622
mp 3868 3869 6623
intro 6624
mp 3766 1681 6625
intro 6626
gen 6627
mp 3322 1681 6628
intro 6629
dne 6630
mp 3578 1681 6631
intro 6632
gen 6633
mp 3325 3390 6634
intro 6635
dne 6636
mp 3308 1681 6637
intro 6638
gen 6639
mp 2810 1681 6640
intro 6641
dne 6642
mp 3110 1681 6643
intro 6644
gen 6645
mp 2813 2911 6646
intro 6647
dne 6648
mp 2777 1681 6649
intro 6650
gen 6651
mp 1279 1681 6652
intro 6653
dne 6654
mp 2578 1681 6655
intro 6656
gen 6657
mp 1282 1681 6658
intro 6659
dne 6660
mp 2371 1681 6661
intro 6662
gen 6663
mp 1285 1681 6664
intro 6665
dne 6666
mp 2179 1681 6667
intro 6668
gen 6669
mp 1288 1681 6670
intro 6671
dne 6672
mp 1977 1681 6673
intro 6674
gen 6675
mp 1291 1683 6676
intro 6677
dne 6678
gen 6679
intro 6680
intro 6681
intro 6682
intro 6683
intro 6684
intro 1681
mp 1680 6685 6686
intro 6687
mp 1666 6688 6686
intro 6689
mp 1369 6690 6686
intro 6691
mp 1294 6692 6686"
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
