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
v n12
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
v n15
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
v n20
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
v n18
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
v n14
= 50 173
imp 174 8
all 175
imp 176 8
imp 177 138
all 178
all 179
+ 26 2
* 67 4
s 182
= 181 183
imp 184 8
all 185
imp 186 8
* 2 183
+ 188 25
= 12 189
imp 190 8
all 191
imp 192 8
imp 193 8
imp 187 194
imp 195 8
imp 196 8
imp 180 197
imp 198 8
imp 199 8
imp 98 200
imp 201 8
imp 202 8
all 203
imp 204 8
imp 205 8
all 206
imp 207 8
v n8
= 50 209
imp 210 8
all 211
imp 212 8
imp 213 138
all 214
all 215
s 69
* 217 4
s 218
= 24 219
imp 220 8
all 221
imp 222 8
* 2 219
+ 224 22
= 12 225
imp 226 8
all 227
imp 228 8
imp 229 8
imp 223 230
imp 231 8
imp 232 8
imp 216 233
imp 234 8
imp 235 8
imp 98 236
imp 237 8
imp 238 8
all 239
imp 240 8
imp 241 8
all 242
imp 243 8
* 4 2
* 245 25
= 246 12
imp 247 8
imp 244 248
imp 249 8
imp 250 8
imp 208 251
imp 252 8
imp 253 8
imp 172 254
imp 255 8
imp 256 8
imp 84 257
imp 258 8
imp 259 8
all 260
imp 261 8
imp 262 8
all 263
imp 264 8
imp 265 8
all 266
imp 267 8
imp 268 8
all 269
imp 270 8
imp 80 271
imp 272 8
imp 75 273
imp 274 8
+ 2 2
= 69 276
imp 277 8
all 278
imp 279 8
= 12 2
imp 280 281
imp 280 8
= 12 0
imp 283 284
imp 285 8
imp 282 286
imp 287 8
imp 288 8
imp 275 289
imp 290 8
imp 291 8
all 292
imp 293 8
v n10
= 143 295
imp 296 8
all 297
imp 298 8
imp 299 74
+ 295 2
= 301 44
imp 302 8
all 303
imp 304 8
v n13
+ 306 22
= 307 209
= 50 306
imp 309 8
all 310
imp 311 8
imp 312 138
all 313
all 314
v n11
s 316
* 317 4
s 318
= 143 319
imp 320 8
all 321
imp 322 8
* 2 319
+ 324 44
= 12 325
imp 326 8
all 327
imp 328 8
imp 329 8
imp 323 330
imp 331 8
imp 332 8
imp 315 333
imp 334 8
imp 335 8
imp 98 336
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
imp 348 138
all 349
all 350
v n16
s 352
* 353 4
s 354
= 181 355
imp 356 8
all 357
imp 358 8
* 2 355
+ 360 25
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
imp 98 372
imp 373 8
imp 374 8
all 375
imp 376 8
imp 377 8
all 378
imp 379 8
imp 380 251
imp 381 8
imp 382 8
imp 344 383
imp 384 8
imp 385 8
imp 308 386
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
imp 305 400
imp 401 8
imp 300 402
imp 403 8
= 12 245
imp 405 8
imp 404 406
imp 407 8
imp 408 8
imp 294 409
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
s 23
* 421 25
s 422
= 420 423
imp 424 8
all 425
imp 426 8
* 2 423
+ 428 418
= 44 429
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
imp 65 440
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
imp 462 8
all 463
imp 464 8
all 465
all 466
all 467
imp 283 281
imp 280 284
imp 470 8
imp 469 471
imp 472 8
imp 473 8
imp 275 474
imp 475 8
imp 476 8
all 477
imp 478 8
imp 479 409
imp 480 8
imp 481 8
all 482
imp 483 8
imp 484 8
all 485
imp 486 8
imp 487 437
imp 488 8
imp 489 8
imp 65 490
imp 491 8
imp 492 8
all 493
imp 494 8
imp 495 8
all 496
imp 497 8
imp 48 498
all 499
imp 500 8
imp 41 501
imp 502 8
imp 503 8
imp 21 504
imp 505 8
imp 506 8
all 507
imp 508 8
imp 509 8
all 510
imp 511 8
imp 512 8
all 513
imp 514 8
all 515
all 516
all 517
v n7
* 142 519
s 520
= 24 521
imp 522 8
all 523
imp 524 8
* 2 521
+ 526 22
= 209 527
imp 528 8
all 529
imp 530 8
imp 531 8
imp 525 532
imp 533 8
= 181 219
imp 535 8
all 536
imp 537 8
+ 224 25
= 12 539
imp 540 8
all 541
imp 542 8
imp 543 8
imp 538 544
imp 545 8
= 43 519
imp 547 8
all 548
imp 549 8
+ 353 2
= 551 209
imp 552 8
all 553
imp 554 8
imp 555 74
+ 209 2
= 557 352
imp 558 8
all 559
imp 560 8
+ 316 22
v n19
= 562 563
v n24
= 50 565
imp 566 8
all 567
imp 568 8
imp 569 138
all 570
all 571
v n22
s 573
* 574 4
s 575
= 143 576
imp 577 8
all 578
imp 579 8
* 2 576
+ 581 44
= 12 582
imp 583 8
all 584
imp 585 8
imp 586 8
imp 580 587
imp 588 8
imp 589 8
imp 572 590
imp 591 8
imp 592 8
imp 98 593
imp 594 8
imp 595 8
all 596
imp 597 8
imp 598 8
all 599
imp 600 8
= 50 352
imp 602 8
all 603
imp 604 8
imp 605 138
all 606
all 607
s 173
* 609 4
s 610
= 181 611
imp 612 8
all 613
imp 614 8
* 2 611
+ 616 25
= 12 617
imp 618 8
all 619
imp 620 8
imp 621 8
imp 615 622
imp 623 8
imp 624 8
imp 608 625
imp 626 8
imp 627 8
imp 98 628
imp 629 8
imp 630 8
all 631
imp 632 8
imp 633 8
all 634
imp 635 8
imp 636 251
imp 637 8
imp 638 8
imp 601 639
imp 640 8
imp 641 8
imp 564 642
imp 643 8
imp 644 8
all 645
imp 646 8
imp 647 8
all 648
imp 649 8
imp 650 8
all 651
imp 652 8
imp 653 8
all 654
imp 655 8
imp 561 656
imp 657 8
imp 556 658
imp 659 8
= 209 276
imp 661 8
all 662
imp 663 8
imp 664 281
imp 664 8
imp 666 284
imp 667 8
imp 665 668
imp 669 8
imp 670 8
imp 660 671
imp 672 8
imp 673 8
all 674
imp 675 8
s 519
+ 677 2
= 678 173
imp 679 8
all 680
imp 681 8
imp 682 74
+ 173 2
= 684 519
imp 685 8
all 686
imp 687 8
v n17
+ 689 22
= 690 295
= 50 83
imp 692 8
all 693
imp 694 8
imp 695 138
all 696
all 697
s 306
* 699 4
s 700
= 143 701
imp 702 8
all 703
imp 704 8
* 2 701
+ 706 44
= 12 707
imp 708 8
all 709
imp 710 8
imp 711 8
imp 705 712
imp 713 8
imp 714 8
imp 698 715
imp 716 8
imp 717 8
imp 98 718
imp 719 8
imp 720 8
all 721
imp 722 8
imp 723 8
all 724
imp 725 8
= 50 573
imp 727 8
all 728
imp 729 8
imp 730 138
all 731
all 732
s 99
* 734 4
s 735
= 181 736
imp 737 8
all 738
imp 739 8
* 2 736
+ 741 25
= 12 742
imp 743 8
all 744
imp 745 8
imp 746 8
imp 740 747
imp 748 8
imp 749 8
imp 733 750
imp 751 8
imp 752 8
imp 98 753
imp 754 8
imp 755 8
all 756
imp 757 8
imp 758 8
all 759
imp 760 8
imp 761 251
imp 762 8
imp 763 8
imp 726 764
imp 765 8
imp 766 8
imp 691 767
imp 768 8
imp 769 8
all 770
imp 771 8
imp 772 8
all 773
imp 774 8
imp 775 8
all 776
imp 777 8
imp 778 8
all 779
imp 780 8
imp 688 781
imp 782 8
imp 683 783
imp 784 8
= 22 245
imp 786 8
imp 785 787
imp 788 8
imp 789 8
imp 676 790
imp 791 8
imp 792 8
all 793
imp 794 8
imp 795 8
all 796
imp 797 8
* 67 173
s 799
= 43 800
imp 801 8
all 802
imp 803 8
* 2 800
+ 805 4
= 83 806
imp 807 8
all 808
imp 809 8
imp 810 8
imp 804 811
imp 812 8
imp 813 406
imp 814 8
imp 815 8
imp 798 816
imp 817 8
imp 818 8
all 819
imp 820 8
imp 821 8
all 822
imp 823 8
imp 824 437
imp 825 8
imp 826 8
imp 65 827
imp 828 8
imp 829 8
all 830
imp 831 8
imp 832 8
all 833
imp 834 8
imp 550 835
all 836
imp 837 8
imp 546 838
imp 839 8
imp 840 8
imp 21 841
imp 842 8
imp 843 8
all 844
imp 845 8
imp 846 8
all 847
imp 848 8
+ 609 2
= 850 69
imp 851 8
all 852
imp 853 8
imp 854 74
= 76 173
imp 856 8
all 857
imp 858 8
= 82 689
= 143 736
imp 861 8
all 862
imp 863 8
+ 741 44
= 12 865
imp 866 8
all 867
imp 868 8
imp 869 8
imp 864 870
imp 871 8
imp 872 8
imp 733 873
imp 874 8
imp 875 8
imp 98 876
imp 877 8
imp 878 8
all 879
imp 880 8
imp 881 8
all 882
imp 883 8
imp 884 254
imp 885 8
imp 886 8
imp 860 887
imp 888 8
imp 889 8
all 890
imp 891 8
imp 892 8
all 893
imp 894 8
imp 895 8
all 896
imp 897 8
imp 898 8
all 899
imp 900 8
imp 859 901
imp 902 8
imp 855 903
imp 904 8
imp 905 289
imp 906 8
imp 907 8
all 908
imp 909 8
= 143 66
imp 911 8
all 912
imp 913 8
imp 914 74
+ 66 2
= 916 44
imp 917 8
all 918
imp 919 8
+ 83 22
= 921 209
= 181 147
imp 923 8
all 924
imp 925 8
+ 152 25
= 12 927
imp 928 8
all 929
imp 930 8
imp 931 8
imp 926 932
imp 933 8
imp 934 8
imp 141 935
imp 936 8
imp 937 8
imp 98 938
imp 939 8
imp 940 8
all 941
imp 942 8
imp 943 8
all 944
imp 945 8
imp 946 251
imp 947 8
imp 948 8
imp 344 949
imp 950 8
imp 951 8
imp 922 952
imp 953 8
imp 954 8
all 955
imp 956 8
imp 957 8
all 958
imp 959 8
imp 960 8
all 961
imp 962 8
imp 963 8
all 964
imp 965 8
imp 920 966
imp 967 8
imp 915 968
imp 969 8
imp 970 406
imp 971 8
imp 972 8
imp 910 973
imp 974 8
imp 975 8
all 976
imp 977 8
imp 978 8
all 979
imp 980 8
imp 981 437
imp 982 8
imp 983 8
imp 65 984
imp 985 8
imp 986 8
all 987
imp 988 8
imp 989 8
all 990
imp 991 8
imp 550 992
all 993
imp 994 8
imp 232 995
imp 996 8
imp 997 8
imp 21 998
imp 999 8
imp 1000 8
all 1001
imp 1002 8
imp 1003 8
all 1004
imp 1005 8
* 12 2
= 4 1007
imp 1006 1008
imp 849 1009
imp 534 1010
all 1011
all 1012
all 1013
all 1014
all 1015
all 1016
all 1017
all 1018
= 181 44
imp 1020 8
all 1021
imp 1022 8
= 44 276
imp 1024 8
all 1025
imp 1026 8
= 143 25
imp 1028 8
all 1029
imp 1030 8
imp 1031 284
+ 25 2
= 1033 44
imp 1034 8
all 1035
imp 1036 8
+ 519 22
= 1038 209
= 50 66
imp 1040 8
all 1041
imp 1042 8
imp 1043 138
all 1044
all 1045
s 295
* 1047 4
s 1048
= 181 1049
imp 1050 8
all 1051
imp 1052 8
* 2 1049
+ 1054 25
= 12 1055
imp 1056 8
all 1057
imp 1058 8
imp 1059 8
imp 1053 1060
imp 1061 8
imp 1062 8
imp 1046 1063
imp 1064 8
imp 1065 8
imp 98 1066
imp 1067 8
imp 1068 8
all 1069
imp 1070 8
imp 1071 8
all 1072
imp 1073 8
* 245 69
= 1075 12
imp 1076 8
imp 244 1077
imp 1078 8
imp 1079 8
imp 1074 1080
imp 1081 8
imp 1082 8
imp 344 1083
imp 1084 8
imp 1085 8
imp 1039 1086
imp 1087 8
imp 1088 8
all 1089
imp 1090 8
imp 1091 8
all 1092
imp 1093 8
imp 1094 8
all 1095
imp 1096 8
imp 1097 8
all 1098
imp 1099 8
imp 1037 1100
imp 1101 8
imp 1032 1102
imp 1103 8
* 677 4
s 1105
= 181 1106
imp 1107 8
all 1108
imp 1109 8
* 2 1106
+ 1111 25
= 12 1112
imp 1113 8
all 1114
imp 1115 8
imp 1116 8
imp 1110 1117
imp 1118 8
= 43 209
imp 1120 8
all 1121
imp 1122 8
+ 699 2
= 1124 69
imp 1125 8
all 1126
imp 1127 8
imp 1128 74
= 76 306
imp 1130 8
all 1131
imp 1132 8
= 82 352
v n21
= 50 1135
imp 1136 8
all 1137
imp 1138 8
imp 1139 138
all 1140
all 1141
s 563
* 1143 4
s 1144
= 143 1145
imp 1146 8
all 1147
imp 1148 8
* 2 1145
+ 1150 44
= 12 1151
imp 1152 8
all 1153
imp 1154 8
imp 1155 8
imp 1149 1156
imp 1157 8
imp 1158 8
imp 1142 1159
imp 1160 8
imp 1161 8
imp 98 1162
imp 1163 8
imp 1164 8
all 1165
imp 1166 8
imp 1167 8
all 1168
imp 1169 8
imp 1170 254
imp 1171 8
imp 1172 8
imp 1134 1173
imp 1174 8
imp 1175 8
all 1176
imp 1177 8
imp 1178 8
all 1179
imp 1180 8
imp 1181 8
all 1182
imp 1183 8
imp 1184 8
all 1185
imp 1186 8
imp 1133 1187
imp 1188 8
imp 1129 1189
imp 1190 8
imp 1191 289
imp 1192 8
imp 1193 8
all 1194
imp 1195 8
= 143 316
imp 1197 8
all 1198
imp 1199 8
imp 1200 74
+ 316 2
= 1202 44
imp 1203 8
all 1204
imp 1205 8
+ 173 22
= 1207 209
= 50 563
imp 1209 8
all 1210
imp 1211 8
imp 1212 138
all 1213
all 1214
s 689
* 1216 4
s 1217
= 181 1218
imp 1219 8
all 1220
imp 1221 8
* 2 1218
+ 1223 25
= 12 1224
imp 1225 8
all 1226
imp 1227 8
imp 1228 8
imp 1222 1229
imp 1230 8
imp 1231 8
imp 1215 1232
imp 1233 8
imp 1234 8
imp 98 1235
imp 1236 8
imp 1237 8
all 1238
imp 1239 8
imp 1240 8
all 1241
imp 1242 8
imp 1243 251
imp 1244 8
imp 1245 8
imp 344 1246
imp 1247 8
imp 1248 8
imp 1208 1249
imp 1250 8
imp 1251 8
all 1252
imp 1253 8
imp 1254 8
all 1255
imp 1256 8
imp 1257 8
all 1258
imp 1259 8
imp 1260 8
all 1261
imp 1262 8
imp 1206 1263
imp 1264 8
imp 1201 1265
imp 1266 8
imp 1267 406
imp 1268 8
imp 1269 8
imp 1196 1270
imp 1271 8
imp 1272 8
all 1273
imp 1274 8
imp 1275 8
all 1276
imp 1277 8
imp 1278 437
imp 1279 8
imp 1280 8
imp 65 1281
imp 1282 8
imp 1283 8
all 1284
imp 1285 8
imp 1286 8
all 1287
imp 1288 8
imp 1123 1289
all 1290
imp 1291 8
imp 1119 1292
imp 1293 8
imp 1294 8
imp 21 1295
imp 1296 8
imp 1297 8
all 1298
imp 1299 8
imp 1300 8
all 1301
imp 1302 8
= 24 1106
imp 1304 8
all 1305
imp 1306 8
+ 1111 22
= 12 1308
imp 1309 8
all 1310
imp 1311 8
imp 1312 8
imp 1307 1313
imp 1314 8
imp 1191 474
imp 1316 8
imp 1317 8
all 1318
imp 1319 8
imp 1320 1270
imp 1321 8
imp 1322 8
all 1323
imp 1324 8
imp 1325 8
all 1326
imp 1327 8
imp 1328 437
imp 1329 8
imp 1330 8
imp 65 1331
imp 1332 8
imp 1333 8
all 1334
imp 1335 8
imp 1336 8
all 1337
imp 1338 8
imp 1123 1339
all 1340
imp 1341 8
imp 1315 1342
imp 1343 8
imp 1344 8
imp 21 1345
imp 1346 8
imp 1347 8
all 1348
imp 1349 8
imp 1350 8
all 1351
imp 1352 8
+ 4 12
= 1354 2
imp 1353 1355
imp 1303 1356
imp 1104 1357
imp 1027 1358
imp 1023 1359
all 1360
all 1361
all 1362
all 1363
all 1364
imp 666 281
imp 664 284
imp 1367 8
imp 1366 1368
imp 1369 8
imp 1370 8
imp 660 1371
imp 1372 8
imp 1373 8
all 1374
imp 1375 8
imp 1376 790
imp 1377 8
imp 1378 8
all 1379
imp 1380 8
imp 1381 8
all 1382
imp 1383 8
imp 1384 816
imp 1385 8
imp 1386 8
all 1387
imp 1388 8
imp 1389 8
all 1390
imp 1391 8
imp 1392 437
imp 1393 8
imp 1394 8
imp 65 1395
imp 1396 8
imp 1397 8
all 1398
imp 1399 8
imp 1400 8
all 1401
imp 1402 8
imp 550 1403
all 1404
imp 1405 8
imp 546 1406
imp 1407 8
imp 1408 8
imp 21 1409
imp 1410 8
imp 1411 8
all 1412
imp 1413 8
imp 1414 8
all 1415
imp 1416 8
imp 905 474
imp 1418 8
imp 1419 8
all 1420
imp 1421 8
imp 1422 973
imp 1423 8
imp 1424 8
all 1425
imp 1426 8
imp 1427 8
all 1428
imp 1429 8
imp 1430 437
imp 1431 8
imp 1432 8
imp 65 1433
imp 1434 8
imp 1435 8
all 1436
imp 1437 8
imp 1438 8
all 1439
imp 1440 8
imp 550 1441
all 1442
imp 1443 8
imp 232 1444
imp 1445 8
imp 1446 8
imp 21 1447
imp 1448 8
imp 1449 8
all 1450
imp 1451 8
imp 1452 8
all 1453
imp 1454 8
imp 1455 1008
imp 1417 1456
imp 534 1457
all 1458
all 1459
all 1460
all 1461
all 1462
all 1463
all 1464
all 1465
= 143 1106
imp 1467 8
all 1468
imp 1469 8
+ 1111 44
= 12 1471
imp 1472 8
all 1473
imp 1474 8
imp 1475 8
imp 1470 1476
imp 1477 8
s 83
+ 1479 2
= 1480 209
imp 1481 8
all 1482
imp 1483 8
imp 1484 74
= 557 83
imp 1486 8
all 1487
imp 1488 8
= 562 144
v n23
= 50 1491
imp 1492 8
all 1493
imp 1494 8
imp 1495 138
all 1496
all 1497
s 1135
* 1499 4
s 1500
= 143 1501
imp 1502 8
all 1503
imp 1504 8
* 2 1501
+ 1506 44
= 12 1507
imp 1508 8
all 1509
imp 1510 8
imp 1511 8
imp 1505 1512
imp 1513 8
imp 1514 8
imp 1498 1515
imp 1516 8
imp 1517 8
imp 98 1518
imp 1519 8
imp 1520 8
all 1521
imp 1522 8
imp 1523 8
all 1524
imp 1525 8
imp 1526 639
imp 1527 8
imp 1528 8
imp 1490 1529
imp 1530 8
imp 1531 8
all 1532
imp 1533 8
imp 1534 8
all 1535
imp 1536 8
imp 1537 8
all 1538
imp 1539 8
imp 1540 8
all 1541
imp 1542 8
imp 1489 1543
imp 1544 8
imp 1485 1545
imp 1546 8
imp 1547 671
imp 1548 8
imp 1549 8
all 1550
imp 1551 8
= 678 306
imp 1553 8
all 1554
imp 1555 8
imp 1556 74
+ 306 2
= 1558 519
imp 1559 8
all 1560
imp 1561 8
+ 352 22
= 1563 295
= 181 1145
imp 1565 8
all 1566
imp 1567 8
+ 1150 25
= 12 1569
imp 1570 8
all 1571
imp 1572 8
imp 1573 8
imp 1568 1574
imp 1575 8
imp 1576 8
imp 1142 1577
imp 1578 8
imp 1579 8
imp 98 1580
imp 1581 8
imp 1582 8
all 1583
imp 1584 8
imp 1585 8
all 1586
imp 1587 8
imp 1588 251
imp 1589 8
imp 1590 8
imp 726 1591
imp 1592 8
imp 1593 8
imp 1564 1594
imp 1595 8
imp 1596 8
all 1597
imp 1598 8
imp 1599 8
all 1600
imp 1601 8
imp 1602 8
all 1603
imp 1604 8
imp 1605 8
all 1606
imp 1607 8
imp 1562 1608
imp 1609 8
imp 1557 1610
imp 1611 8
imp 1612 787
imp 1613 8
imp 1614 8
imp 1552 1615
imp 1616 8
imp 1617 8
all 1618
imp 1619 8
imp 1620 8
all 1621
imp 1622 8
* 317 306
s 1624
= 43 1625
imp 1626 8
all 1627
imp 1628 8
* 2 1625
+ 1630 4
= 173 1631
imp 1632 8
all 1633
imp 1634 8
imp 1635 8
imp 1629 1636
imp 1637 8
imp 1638 406
imp 1639 8
imp 1640 8
imp 1623 1641
imp 1642 8
imp 1643 8
all 1644
imp 1645 8
imp 1646 8
all 1647
imp 1648 8
imp 1649 437
imp 1650 8
imp 1651 8
imp 65 1652
imp 1653 8
imp 1654 8
all 1655
imp 1656 8
imp 1657 8
all 1658
imp 1659 8
imp 1123 1660
all 1661
imp 1662 8
imp 1478 1663
imp 1664 8
imp 1665 8
imp 21 1666
imp 1667 8
imp 1668 8
all 1669
imp 1670 8
imp 1671 8
all 1672
imp 1673 8
imp 1547 1371
imp 1675 8
imp 1676 8
all 1677
imp 1678 8
imp 1679 1615
imp 1680 8
imp 1681 8
all 1682
imp 1683 8
imp 1684 8
all 1685
imp 1686 8
imp 1687 1641
imp 1688 8
imp 1689 8
all 1690
imp 1691 8
imp 1692 8
all 1693
imp 1694 8
imp 1695 437
imp 1696 8
imp 1697 8
imp 65 1698
imp 1699 8
imp 1700 8
all 1701
imp 1702 8
imp 1703 8
all 1704
imp 1705 8
imp 1123 1706
all 1707
imp 1708 8
imp 1119 1709
imp 1710 8
imp 1711 8
imp 21 1712
imp 1713 8
imp 1714 8
all 1715
imp 1716 8
imp 1717 8
all 1718
imp 1719 8
* 217 209
s 1721
= 50 1722
imp 1723 8
all 1724
imp 1725 8
* 2 1722
+ 1727 12
= 81 1728
imp 1729 8
all 1730
imp 1731 8
imp 1732 8
imp 1726 1733
imp 1734 8
= 678 69
imp 1736 8
all 1737
imp 1738 8
imp 1739 74
= 76 519
imp 1741 8
all 1742
imp 1743 8
= 82 295
imp 726 254
imp 1746 8
imp 1747 8
imp 1745 1748
imp 1749 8
imp 1750 8
all 1751
imp 1752 8
imp 1753 8
all 1754
imp 1755 8
imp 1756 8
all 1757
imp 1758 8
imp 1759 8
all 1760
imp 1761 8
imp 1744 1762
imp 1763 8
imp 1740 1764
imp 1765 8
imp 1766 406
imp 1767 8
imp 1768 8
imp 1735 1769
imp 1770 8
imp 1771 8
all 1772
imp 1773 8
imp 1774 8
all 1775
imp 1776 8
+ 12 2
= 1778 4
imp 1777 1779
imp 1720 1780
imp 1674 1781
imp 1027 1782
imp 1023 1783
all 1784
all 1785
all 1786
all 1787
all 1788
all 1789
all 1790
imp 1466 1791
imp 1365 1792
imp 1019 1793
imp 518 1794
imp 468 1795"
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
* 0 1
= 31 0
all 32
* 6 1
* 5 1
+ 35 1
= 34 36
all 37
all 38
* 1 5
= 35 40
all 41
all 42
* 17 8
* 17 5
* 17 1
+ 45 46
= 44 47
all 48
all 49
all 50
s 0
+ 52 1
* 52 5
s 54
= 53 55
bot
imp 56 57
all 58
imp 59 57
* 1 55
+ 61 0
= 17 62
imp 63 57
all 64
imp 65 57
imp 66 57
imp 60 67
imp 68 57
v n3
s 70
+ 71 1
v n4
s 73
* 74 5
s 75
= 72 76
imp 77 57
all 78
imp 79 57
* 1 76
+ 81 70
= 17 82
imp 83 57
all 84
imp 85 57
imp 86 57
imp 80 87
imp 88 57
v n5
= 7 90
imp 91 57
all 92
imp 93 57
s 17
+ 95 1
* 71 73
s 97
= 96 98
imp 99 57
all 100
imp 101 57
* 1 98
+ 103 17
= 90 104
imp 105 57
all 106
imp 107 57
imp 108 57
imp 102 109
imp 110 57
v n12
s 112
+ 113 1
v n6
= 114 115
imp 116 57
all 117
imp 118 57
= 1 0
imp 119 120
+ 115 1
= 122 112
imp 123 57
all 124
imp 125 57
v n9
+ 127 70
v n15
= 128 129
s 52
+ 131 1
= 132 55
imp 133 57
all 134
imp 135 57
+ 61 52
= 17 137
imp 138 57
all 139
imp 140 57
imp 141 57
imp 136 142
imp 143 57
v n20
= 96 145
imp 146 57
all 147
imp 148 57
* 95 70
s 150
= 7 151
imp 152 57
all 153
imp 154 57
* 1 151
+ 156 5
= 73 157
imp 158 57
all 159
imp 160 57
imp 161 57
imp 155 162
imp 163 57
* 95 5
s 165
+ 166 1
s 95
* 168 70
s 169
= 167 170
imp 171 57
all 172
imp 173 57
* 1 170
+ 175 165
= 73 176
imp 177 57
all 178
imp 179 57
imp 180 57
imp 174 181
imp 182 57
imp 164 183
imp 149 184
all 185
all 186
s 90
+ 188 1
v n18
s 190
* 191 5
s 192
= 189 193
imp 194 57
all 195
imp 196 57
* 1 193
+ 198 90
= 17 199
imp 200 57
all 201
imp 202 57
imp 203 57
imp 197 204
imp 205 57
imp 206 57
imp 187 207
imp 208 57
imp 209 57
imp 144 210
imp 211 57
imp 212 57
all 213
imp 214 57
imp 215 57
all 216
imp 217 57
v n14
= 96 219
imp 220 57
all 221
imp 222 57
imp 223 184
all 224
all 225
+ 74 1
* 113 5
s 228
= 227 229
imp 230 57
all 231
imp 232 57
* 1 229
+ 234 73
= 17 235
imp 236 57
all 237
imp 238 57
imp 239 57
imp 233 240
imp 241 57
imp 242 57
imp 226 243
imp 244 57
imp 245 57
imp 144 246
imp 247 57
imp 248 57
all 249
imp 250 57
imp 251 57
all 252
imp 253 57
v n8
= 96 255
imp 256 57
all 257
imp 258 57
imp 259 184
all 260
all 261
s 115
* 263 5
s 264
= 72 265
imp 266 57
all 267
imp 268 57
* 1 265
+ 270 70
= 17 271
imp 272 57
all 273
imp 274 57
imp 275 57
imp 269 276
imp 277 57
imp 278 57
imp 262 279
imp 280 57
imp 281 57
imp 144 282
imp 283 57
imp 284 57
all 285
imp 286 57
imp 287 57
all 288
imp 289 57
* 35 73
= 291 17
imp 292 57
imp 290 293
imp 294 57
imp 295 57
imp 254 296
imp 297 57
imp 298 57
imp 218 299
imp 300 57
imp 301 57
imp 130 302
imp 303 57
imp 304 57
all 305
imp 306 57
imp 307 57
all 308
imp 309 57
imp 310 57
all 311
imp 312 57
imp 313 57
all 314
imp 315 57
imp 126 316
imp 317 57
imp 121 318
imp 319 57
+ 1 1
= 115 321
imp 322 57
all 323
imp 324 57
= 17 1
imp 325 326
imp 325 57
= 17 0
imp 328 329
imp 330 57
imp 327 331
imp 332 57
imp 333 57
imp 320 334
imp 335 57
imp 336 57
all 337
imp 338 57
v n10
= 189 340
imp 341 57
all 342
imp 343 57
imp 344 120
+ 340 1
= 346 90
imp 347 57
all 348
imp 349 57
v n13
+ 351 70
= 352 255
= 96 351
imp 354 57
all 355
imp 356 57
imp 357 184
all 358
all 359
v n11
s 361
* 362 5
s 363
= 189 364
imp 365 57
all 366
imp 367 57
* 1 364
+ 369 90
= 17 370
imp 371 57
all 372
imp 373 57
imp 374 57
imp 368 375
imp 376 57
imp 377 57
imp 360 378
imp 379 57
imp 380 57
imp 144 381
imp 382 57
imp 383 57
all 384
imp 385 57
imp 386 57
all 387
imp 388 57
= 96 190
imp 390 57
all 391
imp 392 57
imp 393 184
all 394
all 395
v n16
s 397
* 398 5
s 399
= 227 400
imp 401 57
all 402
imp 403 57
* 1 400
+ 405 73
= 17 406
imp 407 57
all 408
imp 409 57
imp 410 57
imp 404 411
imp 412 57
imp 413 57
imp 396 414
imp 415 57
imp 416 57
imp 144 417
imp 418 57
imp 419 57
all 420
imp 421 57
imp 422 57
all 423
imp 424 57
imp 425 296
imp 426 57
imp 427 57
imp 389 428
imp 429 57
imp 430 57
imp 353 431
imp 432 57
imp 433 57
all 434
imp 435 57
imp 436 57
all 437
imp 438 57
imp 439 57
all 440
imp 441 57
imp 442 57
all 443
imp 444 57
imp 350 445
imp 446 57
imp 345 447
imp 448 57
= 17 35
imp 450 57
imp 449 451
imp 452 57
imp 453 57
imp 339 454
imp 455 57
imp 456 57
all 457
imp 458 57
imp 459 57
all 460
imp 461 57
s 18
+ 463 1
s 71
* 465 73
s 466
= 464 467
imp 468 57
all 469
imp 470 57
* 1 467
+ 472 18
= 90 473
imp 474 57
all 475
imp 476 57
imp 477 57
imp 471 478
imp 479 57
imp 480 57
imp 462 481
imp 482 57
imp 483 57
imp 111 484
imp 485 57
imp 486 57
all 487
imp 488 57
imp 489 57
all 490
imp 491 57
imp 94 492
all 493
imp 494 57
imp 89 495
imp 496 57
imp 497 57
imp 69 498
imp 499 57
imp 500 57
all 501
imp 502 57
imp 503 57
all 504
imp 505 57
imp 506 57
all 507
imp 508 57
all 509
all 510
all 511
imp 512 512
imp 328 326
imp 325 329
imp 515 57
imp 514 516
imp 517 57
imp 518 57
imp 320 519
imp 520 57
imp 521 57
all 522
imp 523 57
imp 524 454
imp 525 57
imp 526 57
all 527
imp 528 57
imp 529 57
all 530
imp 531 57
imp 532 481
imp 533 57
imp 534 57
imp 111 535
imp 536 57
imp 537 57
all 538
imp 539 57
imp 540 57
all 541
imp 542 57
imp 94 543
all 544
imp 545 57
imp 89 546
imp 547 57
imp 548 57
imp 69 549
imp 550 57
imp 551 57
all 552
imp 553 57
imp 554 57
all 555
imp 556 57
imp 557 57
all 558
imp 559 57
all 560
all 561
all 562
imp 563 563
v n7
* 188 565
s 566
= 72 567
imp 568 57
all 569
imp 570 57
* 1 567
+ 572 70
= 255 573
imp 574 57
all 575
imp 576 57
imp 577 57
imp 571 578
imp 579 57
= 227 265
imp 581 57
all 582
imp 583 57
+ 270 73
= 17 585
imp 586 57
all 587
imp 588 57
imp 589 57
imp 584 590
imp 591 57
= 7 565
imp 593 57
all 594
imp 595 57
+ 398 1
= 597 255
imp 598 57
all 599
imp 600 57
imp 601 120
+ 255 1
= 603 397
imp 604 57
all 605
imp 606 57
+ 361 70
v n19
= 608 609
v n24
= 96 611
imp 612 57
all 613
imp 614 57
imp 615 184
all 616
all 617
v n22
s 619
* 620 5
s 621
= 189 622
imp 623 57
all 624
imp 625 57
* 1 622
+ 627 90
= 17 628
imp 629 57
all 630
imp 631 57
imp 632 57
imp 626 633
imp 634 57
imp 635 57
imp 618 636
imp 637 57
imp 638 57
imp 144 639
imp 640 57
imp 641 57
all 642
imp 643 57
imp 644 57
all 645
imp 646 57
= 96 397
imp 648 57
all 649
imp 650 57
imp 651 184
all 652
all 653
s 219
* 655 5
s 656
= 227 657
imp 658 57
all 659
imp 660 57
* 1 657
+ 662 73
= 17 663
imp 664 57
all 665
imp 666 57
imp 667 57
imp 661 668
imp 669 57
imp 670 57
imp 654 671
imp 672 57
imp 673 57
imp 144 674
imp 675 57
imp 676 57
all 677
imp 678 57
imp 679 57
all 680
imp 681 57
imp 682 296
imp 683 57
imp 684 57
imp 647 685
imp 686 57
imp 687 57
imp 610 688
imp 689 57
imp 690 57
all 691
imp 692 57
imp 693 57
all 694
imp 695 57
imp 696 57
all 697
imp 698 57
imp 699 57
all 700
imp 701 57
imp 607 702
imp 703 57
imp 602 704
imp 705 57
= 255 321
imp 707 57
all 708
imp 709 57
imp 710 326
imp 710 57
imp 712 329
imp 713 57
imp 711 714
imp 715 57
imp 716 57
imp 706 717
imp 718 57
imp 719 57
all 720
imp 721 57
s 565
+ 723 1
= 724 219
imp 725 57
all 726
imp 727 57
imp 728 120
+ 219 1
= 730 565
imp 731 57
all 732
imp 733 57
v n17
+ 735 70
= 736 340
= 96 129
imp 738 57
all 739
imp 740 57
imp 741 184
all 742
all 743
s 351
* 745 5
s 746
= 189 747
imp 748 57
all 749
imp 750 57
* 1 747
+ 752 90
= 17 753
imp 754 57
all 755
imp 756 57
imp 757 57
imp 751 758
imp 759 57
imp 760 57
imp 744 761
imp 762 57
imp 763 57
imp 144 764
imp 765 57
imp 766 57
all 767
imp 768 57
imp 769 57
all 770
imp 771 57
= 96 619
imp 773 57
all 774
imp 775 57
imp 776 184
all 777
all 778
s 145
* 780 5
s 781
= 227 782
imp 783 57
all 784
imp 785 57
* 1 782
+ 787 73
= 17 788
imp 789 57
all 790
imp 791 57
imp 792 57
imp 786 793
imp 794 57
imp 795 57
imp 779 796
imp 797 57
imp 798 57
imp 144 799
imp 800 57
imp 801 57
all 802
imp 803 57
imp 804 57
all 805
imp 806 57
imp 807 296
imp 808 57
imp 809 57
imp 772 810
imp 811 57
imp 812 57
imp 737 813
imp 814 57
imp 815 57
all 816
imp 817 57
imp 818 57
all 819
imp 820 57
imp 821 57
all 822
imp 823 57
imp 824 57
all 825
imp 826 57
imp 734 827
imp 828 57
imp 729 829
imp 830 57
= 70 35
imp 832 57
imp 831 833
imp 834 57
imp 835 57
imp 722 836
imp 837 57
imp 838 57
all 839
imp 840 57
imp 841 57
all 842
imp 843 57
* 113 219
s 845
= 7 846
imp 847 57
all 848
imp 849 57
* 1 846
+ 851 5
= 129 852
imp 853 57
all 854
imp 855 57
imp 856 57
imp 850 857
imp 858 57
imp 859 451
imp 860 57
imp 861 57
imp 844 862
imp 863 57
imp 864 57
all 865
imp 866 57
imp 867 57
all 868
imp 869 57
imp 870 481
imp 871 57
imp 872 57
imp 111 873
imp 874 57
imp 875 57
all 876
imp 877 57
imp 878 57
all 879
imp 880 57
imp 596 881
all 882
imp 883 57
imp 592 884
imp 885 57
imp 886 57
imp 69 887
imp 888 57
imp 889 57
all 890
imp 891 57
imp 892 57
all 893
imp 894 57
+ 655 1
= 896 115
imp 897 57
all 898
imp 899 57
imp 900 120
= 122 219
imp 902 57
all 903
imp 904 57
= 128 735
= 189 782
imp 907 57
all 908
imp 909 57
+ 787 90
= 17 911
imp 912 57
all 913
imp 914 57
imp 915 57
imp 910 916
imp 917 57
imp 918 57
imp 779 919
imp 920 57
imp 921 57
imp 144 922
imp 923 57
imp 924 57
all 925
imp 926 57
imp 927 57
all 928
imp 929 57
imp 930 299
imp 931 57
imp 932 57
imp 906 933
imp 934 57
imp 935 57
all 936
imp 937 57
imp 938 57
all 939
imp 940 57
imp 941 57
all 942
imp 943 57
imp 944 57
all 945
imp 946 57
imp 905 947
imp 948 57
imp 901 949
imp 950 57
imp 951 334
imp 952 57
imp 953 57
all 954
imp 955 57
= 189 112
imp 957 57
all 958
imp 959 57
imp 960 120
+ 112 1
= 962 90
imp 963 57
all 964
imp 965 57
+ 129 70
= 967 255
= 227 193
imp 969 57
all 970
imp 971 57
+ 198 73
= 17 973
imp 974 57
all 975
imp 976 57
imp 977 57
imp 972 978
imp 979 57
imp 980 57
imp 187 981
imp 982 57
imp 983 57
imp 144 984
imp 985 57
imp 986 57
all 987
imp 988 57
imp 989 57
all 990
imp 991 57
imp 992 296
imp 993 57
imp 994 57
imp 389 995
imp 996 57
imp 997 57
imp 968 998
imp 999 57
imp 1000 57
all 1001
imp 1002 57
imp 1003 57
all 1004
imp 1005 57
imp 1006 57
all 1007
imp 1008 57
imp 1009 57
all 1010
imp 1011 57
imp 966 1012
imp 1013 57
imp 961 1014
imp 1015 57
imp 1016 451
imp 1017 57
imp 1018 57
imp 956 1019
imp 1020 57
imp 1021 57
all 1022
imp 1023 57
imp 1024 57
all 1025
imp 1026 57
imp 1027 481
imp 1028 57
imp 1029 57
imp 111 1030
imp 1031 57
imp 1032 57
all 1033
imp 1034 57
imp 1035 57
all 1036
imp 1037 57
imp 596 1038
all 1039
imp 1040 57
imp 278 1041
imp 1042 57
imp 1043 57
imp 69 1044
imp 1045 57
imp 1046 57
all 1047
imp 1048 57
imp 1049 57
all 1050
imp 1051 57
= 5 46
imp 1052 1053
imp 895 1054
imp 580 1055
all 1056
all 1057
all 1058
all 1059
all 1060
all 1061
all 1062
all 1063
imp 1064 1064
= 227 90
imp 1066 57
all 1067
imp 1068 57
= 90 321
imp 1070 57
all 1071
imp 1072 57
= 189 73
imp 1074 57
all 1075
imp 1076 57
imp 1077 329
+ 73 1
= 1079 90
imp 1080 57
all 1081
imp 1082 57
+ 565 70
= 1084 255
= 96 112
imp 1086 57
all 1087
imp 1088 57
imp 1089 184
all 1090
all 1091
s 340
* 1093 5
s 1094
= 227 1095
imp 1096 57
all 1097
imp 1098 57
* 1 1095
+ 1100 73
= 17 1101
imp 1102 57
all 1103
imp 1104 57
imp 1105 57
imp 1099 1106
imp 1107 57
imp 1108 57
imp 1092 1109
imp 1110 57
imp 1111 57
imp 144 1112
imp 1113 57
imp 1114 57
all 1115
imp 1116 57
imp 1117 57
all 1118
imp 1119 57
* 35 115
= 1121 17
imp 1122 57
imp 290 1123
imp 1124 57
imp 1125 57
imp 1120 1126
imp 1127 57
imp 1128 57
imp 389 1129
imp 1130 57
imp 1131 57
imp 1085 1132
imp 1133 57
imp 1134 57
all 1135
imp 1136 57
imp 1137 57
all 1138
imp 1139 57
imp 1140 57
all 1141
imp 1142 57
imp 1143 57
all 1144
imp 1145 57
imp 1083 1146
imp 1147 57
imp 1078 1148
imp 1149 57
* 723 5
s 1151
= 227 1152
imp 1153 57
all 1154
imp 1155 57
* 1 1152
+ 1157 73
= 17 1158
imp 1159 57
all 1160
imp 1161 57
imp 1162 57
imp 1156 1163
imp 1164 57
= 7 255
imp 1166 57
all 1167
imp 1168 57
+ 745 1
= 1170 115
imp 1171 57
all 1172
imp 1173 57
imp 1174 120
= 122 351
imp 1176 57
all 1177
imp 1178 57
= 128 397
v n21
= 96 1181
imp 1182 57
all 1183
imp 1184 57
imp 1185 184
all 1186
all 1187
s 609
* 1189 5
s 1190
= 189 1191
imp 1192 57
all 1193
imp 1194 57
* 1 1191
+ 1196 90
= 17 1197
imp 1198 57
all 1199
imp 1200 57
imp 1201 57
imp 1195 1202
imp 1203 57
imp 1204 57
imp 1188 1205
imp 1206 57
imp 1207 57
imp 144 1208
imp 1209 57
imp 1210 57
all 1211
imp 1212 57
imp 1213 57
all 1214
imp 1215 57
imp 1216 299
imp 1217 57
imp 1218 57
imp 1180 1219
imp 1220 57
imp 1221 57
all 1222
imp 1223 57
imp 1224 57
all 1225
imp 1226 57
imp 1227 57
all 1228
imp 1229 57
imp 1230 57
all 1231
imp 1232 57
imp 1179 1233
imp 1234 57
imp 1175 1235
imp 1236 57
imp 1237 334
imp 1238 57
imp 1239 57
all 1240
imp 1241 57
= 189 361
imp 1243 57
all 1244
imp 1245 57
imp 1246 120
+ 361 1
= 1248 90
imp 1249 57
all 1250
imp 1251 57
+ 219 70
= 1253 255
= 96 609
imp 1255 57
all 1256
imp 1257 57
imp 1258 184
all 1259
all 1260
s 735
* 1262 5
s 1263
= 227 1264
imp 1265 57
all 1266
imp 1267 57
* 1 1264
+ 1269 73
= 17 1270
imp 1271 57
all 1272
imp 1273 57
imp 1274 57
imp 1268 1275
imp 1276 57
imp 1277 57
imp 1261 1278
imp 1279 57
imp 1280 57
imp 144 1281
imp 1282 57
imp 1283 57
all 1284
imp 1285 57
imp 1286 57
all 1287
imp 1288 57
imp 1289 296
imp 1290 57
imp 1291 57
imp 389 1292
imp 1293 57
imp 1294 57
imp 1254 1295
imp 1296 57
imp 1297 57
all 1298
imp 1299 57
imp 1300 57
all 1301
imp 1302 57
imp 1303 57
all 1304
imp 1305 57
imp 1306 57
all 1307
imp 1308 57
imp 1252 1309
imp 1310 57
imp 1247 1311
imp 1312 57
imp 1313 451
imp 1314 57
imp 1315 57
imp 1242 1316
imp 1317 57
imp 1318 57
all 1319
imp 1320 57
imp 1321 57
all 1322
imp 1323 57
imp 1324 481
imp 1325 57
imp 1326 57
imp 111 1327
imp 1328 57
imp 1329 57
all 1330
imp 1331 57
imp 1332 57
all 1333
imp 1334 57
imp 1169 1335
all 1336
imp 1337 57
imp 1165 1338
imp 1339 57
imp 1340 57
imp 69 1341
imp 1342 57
imp 1343 57
all 1344
imp 1345 57
imp 1346 57
all 1347
imp 1348 57
= 72 1152
imp 1350 57
all 1351
imp 1352 57
+ 1157 70
= 17 1354
imp 1355 57
all 1356
imp 1357 57
imp 1358 57
imp 1353 1359
imp 1360 57
imp 1237 519
imp 1362 57
imp 1363 57
all 1364
imp 1365 57
imp 1366 1316
imp 1367 57
imp 1368 57
all 1369
imp 1370 57
imp 1371 57
all 1372
imp 1373 57
imp 1374 481
imp 1375 57
imp 1376 57
imp 111 1377
imp 1378 57
imp 1379 57
all 1380
imp 1381 57
imp 1382 57
all 1383
imp 1384 57
imp 1169 1385
all 1386
imp 1387 57
imp 1361 1388
imp 1389 57
imp 1390 57
imp 69 1391
imp 1392 57
imp 1393 57
all 1394
imp 1395 57
imp 1396 57
all 1397
imp 1398 57
+ 5 17
= 1400 1
imp 1399 1401
imp 1349 1402
imp 1150 1403
imp 1073 1404
imp 1069 1405
all 1406
all 1407
all 1408
all 1409
all 1410
imp 1411 1411
imp 712 326
imp 710 329
imp 1414 57
imp 1413 1415
imp 1416 57
imp 1417 57
imp 706 1418
imp 1419 57
imp 1420 57
all 1421
imp 1422 57
imp 1423 836
imp 1424 57
imp 1425 57
all 1426
imp 1427 57
imp 1428 57
all 1429
imp 1430 57
imp 1431 862
imp 1432 57
imp 1433 57
all 1434
imp 1435 57
imp 1436 57
all 1437
imp 1438 57
imp 1439 481
imp 1440 57
imp 1441 57
imp 111 1442
imp 1443 57
imp 1444 57
all 1445
imp 1446 57
imp 1447 57
all 1448
imp 1449 57
imp 596 1450
all 1451
imp 1452 57
imp 592 1453
imp 1454 57
imp 1455 57
imp 69 1456
imp 1457 57
imp 1458 57
all 1459
imp 1460 57
imp 1461 57
all 1462
imp 1463 57
imp 951 519
imp 1465 57
imp 1466 57
all 1467
imp 1468 57
imp 1469 1019
imp 1470 57
imp 1471 57
all 1472
imp 1473 57
imp 1474 57
all 1475
imp 1476 57
imp 1477 481
imp 1478 57
imp 1479 57
imp 111 1480
imp 1481 57
imp 1482 57
all 1483
imp 1484 57
imp 1485 57
all 1486
imp 1487 57
imp 596 1488
all 1489
imp 1490 57
imp 278 1491
imp 1492 57
imp 1493 57
imp 69 1494
imp 1495 57
imp 1496 57
all 1497
imp 1498 57
imp 1499 57
all 1500
imp 1501 57
imp 1502 1053
imp 1464 1503
imp 580 1504
all 1505
all 1506
all 1507
all 1508
all 1509
all 1510
all 1511
all 1512
imp 1513 1513
* 263 255
s 1515
= 96 1516
imp 1517 57
all 1518
imp 1519 57
* 1 1516
+ 1521 17
= 127 1522
imp 1523 57
all 1524
imp 1525 57
imp 1526 57
imp 1520 1527
imp 1528 57
= 724 115
imp 1530 57
all 1531
imp 1532 57
imp 1533 120
= 122 565
imp 1535 57
all 1536
imp 1537 57
= 128 340
imp 772 299
imp 1540 57
imp 1541 57
imp 1539 1542
imp 1543 57
imp 1544 57
all 1545
imp 1546 57
imp 1547 57
all 1548
imp 1549 57
imp 1550 57
all 1551
imp 1552 57
imp 1553 57
all 1554
imp 1555 57
imp 1538 1556
imp 1557 57
imp 1534 1558
imp 1559 57
imp 1560 451
imp 1561 57
imp 1562 57
imp 1529 1563
imp 1564 57
imp 1565 57
all 1566
imp 1567 57
imp 1568 57
all 1569
hyp
+ 70 5
= 1572 17
+ 73 17
= 1574 70
= 72 1095
imp 1576 57
all 1577
imp 1578 57
+ 1100 70
= 17 1580
imp 1581 57
all 1582
imp 1583 57
imp 1584 57
imp 1579 1585
imp 1586 57
= 7 361
imp 1588 57
all 1589
imp 1590 57
= 597 115
imp 1592 57
all 1593
imp 1594 57
imp 1595 120
= 122 397
imp 1597 57
all 1598
imp 1599 57
= 128 609
imp 647 299
imp 1602 57
imp 1603 57
imp 1601 1604
imp 1605 57
imp 1606 57
all 1607
imp 1608 57
imp 1609 57
all 1610
imp 1611 57
imp 1612 57
all 1613
imp 1614 57
imp 1615 57
all 1616
imp 1617 57
imp 1600 1618
imp 1619 57
imp 1596 1620
imp 1621 57
imp 1622 334
imp 1623 57
imp 1624 57
all 1625
imp 1626 57
= 189 219
imp 1628 57
all 1629
imp 1630 57
imp 1631 120
= 730 90
imp 1633 57
all 1634
imp 1635 57
= 736 255
imp 389 810
imp 1638 57
imp 1639 57
imp 1637 1640
imp 1641 57
imp 1642 57
all 1643
imp 1644 57
imp 1645 57
all 1646
imp 1647 57
imp 1648 57
all 1649
imp 1650 57
imp 1651 57
all 1652
imp 1653 57
imp 1636 1654
imp 1655 57
imp 1632 1656
imp 1657 57
imp 1658 451
imp 1659 57
imp 1660 57
imp 1627 1661
imp 1662 57
imp 1663 57
all 1664
imp 1665 57
imp 1666 57
all 1667
imp 1668 57
imp 1669 481
imp 1670 57
imp 1671 57
imp 111 1672
imp 1673 57
imp 1674 57
all 1675
imp 1676 57
imp 1677 57
all 1678
imp 1679 57
imp 1591 1680
all 1681
imp 1682 57
imp 1587 1683
imp 1684 57
imp 1685 57
imp 69 1686
imp 1687 57
imp 1688 57
all 1689
imp 1690 57
imp 1691 57
all 1692
imp 1693 57
imp 1694 57
all 1695
+ 1262 1
= 1697 115
imp 1698 57
all 1699
imp 1700 57
imp 1701 120
= 122 735
imp 1703 57
all 1704
imp 1705 57
= 128 145
v n25
= 96 1708
imp 1709 57
all 1710
imp 1711 57
imp 1712 184
all 1713
all 1714
v n23
s 1716
* 1717 5
s 1718
= 189 1719
imp 1720 57
all 1721
imp 1722 57
* 1 1719
+ 1724 90
= 17 1725
imp 1726 57
all 1727
imp 1728 57
imp 1729 57
imp 1723 1730
imp 1731 57
imp 1732 57
imp 1715 1733
imp 1734 57
imp 1735 57
imp 144 1736
imp 1737 57
imp 1738 57
all 1739
imp 1740 57
imp 1741 57
all 1742
imp 1743 57
imp 1744 299
imp 1745 57
imp 1746 57
imp 1707 1747
imp 1748 57
imp 1749 57
all 1750
imp 1751 57
imp 1752 57
all 1753
imp 1754 57
imp 1755 57
all 1756
imp 1757 57
imp 1758 57
all 1759
imp 1760 57
imp 1706 1761
imp 1762 57
imp 1702 1763
imp 1764 57
imp 1765 334
imp 1766 57
imp 1767 57
all 1768
imp 1769 57
= 189 129
imp 1771 57
all 1772
imp 1773 57
imp 1774 120
+ 129 1
= 1776 90
imp 1777 57
all 1778
imp 1779 57
+ 190 70
= 1781 255
= 96 1716
imp 1783 57
all 1784
imp 1785 57
imp 1786 184
all 1787
all 1788
s 1181
* 1790 5
s 1791
= 227 1792
imp 1793 57
all 1794
imp 1795 57
* 1 1792
+ 1797 73
= 17 1798
imp 1799 57
all 1800
imp 1801 57
imp 1802 57
imp 1796 1803
imp 1804 57
imp 1805 57
imp 1789 1806
imp 1807 57
imp 1808 57
imp 144 1809
imp 1810 57
imp 1811 57
all 1812
imp 1813 57
imp 1814 57
all 1815
imp 1816 57
imp 1817 296
imp 1818 57
imp 1819 57
imp 389 1820
imp 1821 57
imp 1822 57
imp 1782 1823
imp 1824 57
imp 1825 57
all 1826
imp 1827 57
imp 1828 57
all 1829
imp 1830 57
imp 1831 57
all 1832
imp 1833 57
imp 1834 57
all 1835
imp 1836 57
imp 1780 1837
imp 1838 57
imp 1775 1839
imp 1840 57
imp 1841 451
imp 1842 57
imp 1843 57
imp 1770 1844
imp 1845 57
imp 1846 57
all 1847
imp 1848 57
imp 1849 57
all 1850
imp 1851 57
imp 1852 481
imp 1853 57
imp 1854 57
imp 111 1855
imp 1856 57
imp 1857 57
all 1858
imp 1859 57
imp 1860 57
all 1861
imp 1862 57
imp 94 1863
all 1864
imp 1865 57
imp 89 1866
imp 1867 57
imp 1868 57
imp 69 1869
imp 1870 57
imp 1871 57
all 1872
imp 1873 57
imp 1874 57
all 1875
imp 1876 57
imp 1877 57
all 1878
imp 1879 57
+ 191 1
= 1881 115
imp 1882 57
all 1883
imp 1884 57
imp 1885 120
= 122 190
imp 1887 57
all 1888
imp 1889 57
= 128 1181
v n26
= 96 1892
imp 1893 57
all 1894
imp 1895 57
imp 1896 184
all 1897
all 1898
s 611
* 1900 5
s 1901
= 189 1902
imp 1903 57
all 1904
imp 1905 57
* 1 1902
+ 1907 90
= 17 1908
imp 1909 57
all 1910
imp 1911 57
imp 1912 57
imp 1906 1913
imp 1914 57
imp 1915 57
imp 1899 1916
imp 1917 57
imp 1918 57
imp 144 1919
imp 1920 57
imp 1921 57
all 1922
imp 1923 57
imp 1924 57
all 1925
imp 1926 57
imp 1927 299
imp 1928 57
imp 1929 57
imp 1891 1930
imp 1931 57
imp 1932 57
all 1933
imp 1934 57
imp 1935 57
all 1936
imp 1937 57
imp 1938 57
all 1939
imp 1940 57
imp 1941 57
all 1942
imp 1943 57
imp 1890 1944
imp 1945 57
imp 1886 1946
imp 1947 57
imp 1948 334
imp 1949 57
imp 1950 57
all 1951
imp 1952 57
imp 1953 454
imp 1954 57
imp 1955 57
all 1956
imp 1957 57
imp 1958 57
all 1959
imp 1960 57
imp 1961 481
imp 1962 57
imp 1963 57
imp 111 1964
imp 1965 57
imp 1966 57
all 1967
imp 1968 57
imp 1969 57
all 1970
imp 1971 57
imp 94 1972
all 1973
imp 1974 57
imp 89 1975
imp 1976 57
imp 1977 57
imp 69 1978
imp 1979 57
imp 1980 57
all 1981
imp 1982 57
imp 1983 57
all 1984
imp 1985 57
imp 1986 57
all 1987
imp 1988 57
all 1989
mp 512 1571 1571
spec 511 115 1991
spec 1990 90 1992
spec 1880 115 1993
+ 90 70
= 1995 73
= 72 364
imp 1997 57
all 1998
imp 1999 57
+ 369 70
= 17 2001
imp 2002 57
all 2003
imp 2004 57
imp 2005 57
imp 2000 2006
imp 2007 57
= 7 112
imp 2009 57
all 2010
imp 2011 57
imp 1765 519
imp 2013 57
imp 2014 57
all 2015
imp 2016 57
imp 2017 1844
imp 2018 57
imp 2019 57
all 2020
imp 2021 57
imp 2022 57
all 2023
imp 2024 57
imp 2025 481
imp 2026 57
imp 2027 57
imp 111 2028
imp 2029 57
imp 2030 57
all 2031
imp 2032 57
imp 2033 57
all 2034
imp 2035 57
imp 2012 2036
all 2037
imp 2038 57
imp 2008 2039
imp 2040 57
imp 2041 57
imp 69 2042
imp 2043 57
imp 2044 57
all 2045
imp 2046 57
imp 2047 57
all 2048
imp 2049 57
imp 2050 57
all 2051
imp 1948 519
imp 2053 57
imp 2054 57
all 2055
imp 2056 57
= 189 397
imp 2058 57
all 2059
imp 2060 57
imp 2061 120
+ 397 1
= 2063 90
imp 2064 57
all 2065
imp 2066 57
+ 609 70
= 2068 255
= 227 622
imp 2070 57
all 2071
imp 2072 57
+ 627 73
= 17 2074
imp 2075 57
all 2076
imp 2077 57
imp 2078 57
imp 2073 2079
imp 2080 57
imp 2081 57
imp 618 2082
imp 2083 57
imp 2084 57
imp 144 2085
imp 2086 57
imp 2087 57
all 2088
imp 2089 57
imp 2090 57
all 2091
imp 2092 57
imp 2093 296
imp 2094 57
imp 2095 57
imp 389 2096
imp 2097 57
imp 2098 57
imp 2069 2099
imp 2100 57
imp 2101 57
all 2102
imp 2103 57
imp 2104 57
all 2105
imp 2106 57
imp 2107 57
all 2108
imp 2109 57
imp 2110 57
all 2111
imp 2112 57
imp 2067 2113
imp 2114 57
imp 2062 2115
imp 2116 57
imp 2117 451
imp 2118 57
imp 2119 57
imp 2057 2120
imp 2121 57
imp 2122 57
all 2123
imp 2124 57
imp 2125 57
all 2126
imp 2127 57
imp 2128 481
imp 2129 57
imp 2130 57
imp 111 2131
imp 2132 57
imp 2133 57
all 2134
imp 2135 57
imp 2136 57
all 2137
imp 2138 57
imp 94 2139
all 2140
imp 2141 57
imp 89 2142
imp 2143 57
imp 2144 57
imp 69 2145
imp 2146 57
imp 2147 57
all 2148
imp 2149 57
imp 2150 57
all 2151
imp 2152 57
imp 2153 57
all 2154
imp 2155 57
+ 1189 1
= 2157 115
imp 2158 57
all 2159
imp 2160 57
imp 2161 120
= 122 609
imp 2163 57
all 2164
imp 2165 57
= 128 619
v n27
= 96 2168
imp 2169 57
all 2170
imp 2171 57
imp 2172 184
all 2173
all 2174
s 1708
* 2176 5
s 2177
= 189 2178
imp 2179 57
all 2180
imp 2181 57
* 1 2178
+ 2183 90
= 17 2184
imp 2185 57
all 2186
imp 2187 57
imp 2188 57
imp 2182 2189
imp 2190 57
imp 2191 57
imp 2175 2192
imp 2193 57
imp 2194 57
imp 144 2195
imp 2196 57
imp 2197 57
all 2198
imp 2199 57
imp 2200 57
all 2201
imp 2202 57
imp 2203 299
imp 2204 57
imp 2205 57
imp 2167 2206
imp 2207 57
imp 2208 57
all 2209
imp 2210 57
imp 2211 57
all 2212
imp 2213 57
imp 2214 57
all 2215
imp 2216 57
imp 2217 57
all 2218
imp 2219 57
imp 2166 2220
imp 2221 57
imp 2162 2222
imp 2223 57
imp 2224 519
imp 2225 57
imp 2226 57
all 2227
imp 2228 57
imp 2229 454
imp 2230 57
imp 2231 57
all 2232
imp 2233 57
imp 2234 57
all 2235
imp 2236 57
imp 2237 481
imp 2238 57
imp 2239 57
imp 111 2240
imp 2241 57
imp 2242 57
all 2243
imp 2244 57
imp 2245 57
all 2246
imp 2247 57
imp 94 2248
all 2249
imp 2250 57
imp 89 2251
imp 2252 57
imp 2253 57
imp 69 2254
imp 2255 57
imp 2256 57
all 2257
imp 2258 57
imp 2259 57
all 2260
imp 2261 57
imp 2262 57
all 2263
imp 2264 57
all 2265
mp 563 1571 1571
spec 562 565 2267
spec 2266 115 2268
spec 2156 565 2269
+ 115 73
= 2271 90
+ 565 90
= 2273 1
* 70 5
* 70 17
+ 2275 2276
* 73 17
* 73 70
+ 2278 2279
= 2280 1
* 70 1400
+ 17 70
* 73 2283
= 2284 1
* 70 1
= 1 115
s 255
+ 2288 1
= 2289 364
imp 2290 57
all 2291
imp 2292 57
+ 369 255
= 17 2294
imp 2295 57
all 2296
imp 2297 57
imp 2298 57
imp 2293 2299
imp 2300 57
= 2157 255
imp 2302 57
all 2303
imp 2304 57
imp 2305 120
= 603 609
imp 2307 57
all 2308
imp 2309 57
= 608 619
imp 2203 685
imp 2312 57
imp 2313 57
imp 2311 2314
imp 2315 57
imp 2316 57
all 2317
imp 2318 57
imp 2319 57
all 2320
imp 2321 57
imp 2322 57
all 2323
imp 2324 57
imp 2325 57
all 2326
imp 2327 57
imp 2310 2328
imp 2329 57
imp 2306 2330
imp 2331 57
imp 2332 1418
imp 2333 57
imp 2334 57
all 2335
imp 2336 57
= 724 735
imp 2338 57
all 2339
imp 2340 57
imp 2341 120
+ 735 1
= 2343 565
imp 2344 57
all 2345
imp 2346 57
+ 145 70
= 2348 340
= 227 1719
imp 2350 57
all 2351
imp 2352 57
+ 1724 73
= 17 2354
imp 2355 57
all 2356
imp 2357 57
imp 2358 57
imp 2353 2359
imp 2360 57
imp 2361 57
imp 1715 2362
imp 2363 57
imp 2364 57
imp 144 2365
imp 2366 57
imp 2367 57
all 2368
imp 2369 57
imp 2370 57
all 2371
imp 2372 57
imp 2373 296
imp 2374 57
imp 2375 57
imp 772 2376
imp 2377 57
imp 2378 57
imp 2349 2379
imp 2380 57
imp 2381 57
all 2382
imp 2383 57
imp 2384 57
all 2385
imp 2386 57
imp 2387 57
all 2388
imp 2389 57
imp 2390 57
all 2391
imp 2392 57
imp 2347 2393
imp 2394 57
imp 2342 2395
imp 2396 57
imp 2397 833
imp 2398 57
imp 2399 57
imp 2337 2400
imp 2401 57
imp 2402 57
all 2403
imp 2404 57
imp 2405 57
all 2406
imp 2407 57
s 129
* 2409 735
s 2410
= 7 2411
imp 2412 57
all 2413
imp 2414 57
* 1 2411
+ 2416 5
= 190 2417
imp 2418 57
all 2419
imp 2420 57
imp 2421 57
imp 2415 2422
imp 2423 57
imp 2424 451
imp 2425 57
imp 2426 57
imp 2408 2427
imp 2428 57
imp 2429 57
all 2430
imp 2431 57
imp 2432 57
all 2433
imp 2434 57
imp 2435 481
imp 2436 57
imp 2437 57
imp 111 2438
imp 2439 57
imp 2440 57
all 2441
imp 2442 57
imp 2443 57
all 2444
imp 2445 57
imp 2012 2446
all 2447
imp 2448 57
imp 2301 2449
imp 2450 57
imp 2451 57
imp 69 2452
imp 2453 57
imp 2454 57
all 2455
imp 2456 57
imp 2457 57
all 2458
imp 2459 57
* 2288 340
s 2461
= 227 2462
imp 2463 57
all 2464
imp 2465 57
* 1 2462
+ 2467 73
= 361 2468
imp 2469 57
all 2470
imp 2471 57
imp 2472 57
imp 2466 2473
imp 2474 57
s 127
* 2476 361
s 2477
= 189 2478
imp 2479 57
all 2480
imp 2481 57
* 1 2478
+ 2483 90
= 112 2484
imp 2485 57
all 2486
imp 2487 57
imp 2488 57
imp 2482 2489
imp 2490 57
+ 2476 1
= 2492 229
imp 2493 57
all 2494
imp 2495 57
+ 234 127
= 17 2497
imp 2498 57
all 2499
imp 2500 57
imp 2501 57
imp 2496 2502
imp 2503 57
= 7 351
imp 2505 57
all 2506
imp 2507 57
+ 780 1
= 2509 255
imp 2510 57
all 2511
imp 2512 57
imp 2513 120
= 603 145
imp 2515 57
all 2516
imp 2517 57
= 608 1716
v n28
= 96 2520
imp 2521 57
all 2522
imp 2523 57
imp 2524 184
all 2525
all 2526
s 1892
* 2528 5
s 2529
= 189 2530
imp 2531 57
all 2532
imp 2533 57
* 1 2530
+ 2535 90
= 17 2536
imp 2537 57
all 2538
imp 2539 57
imp 2540 57
imp 2534 2541
imp 2542 57
imp 2543 57
imp 2527 2544
imp 2545 57
imp 2546 57
imp 144 2547
imp 2548 57
imp 2549 57
all 2550
imp 2551 57
imp 2552 57
all 2553
imp 2554 57
imp 2555 685
imp 2556 57
imp 2557 57
imp 2519 2558
imp 2559 57
imp 2560 57
all 2561
imp 2562 57
imp 2563 57
all 2564
imp 2565 57
imp 2566 57
all 2567
imp 2568 57
imp 2569 57
all 2570
imp 2571 57
imp 2518 2572
imp 2573 57
imp 2514 2574
imp 2575 57
imp 2576 1418
imp 2577 57
imp 2578 57
all 2579
imp 2580 57
= 724 190
imp 2582 57
all 2583
imp 2584 57
imp 2585 120
+ 190 1
= 2587 565
imp 2588 57
all 2589
imp 2590 57
+ 1181 70
= 2592 340
= 227 1902
imp 2594 57
all 2595
imp 2596 57
+ 1907 73
= 17 2598
imp 2599 57
all 2600
imp 2601 57
imp 2602 57
imp 2597 2603
imp 2604 57
imp 2605 57
imp 1899 2606
imp 2607 57
imp 2608 57
imp 144 2609
imp 2610 57
imp 2611 57
all 2612
imp 2613 57
imp 2614 57
all 2615
imp 2616 57
imp 2617 296
imp 2618 57
imp 2619 57
imp 772 2620
imp 2621 57
imp 2622 57
imp 2593 2623
imp 2624 57
imp 2625 57
all 2626
imp 2627 57
imp 2628 57
all 2629
imp 2630 57
imp 2631 57
all 2632
imp 2633 57
imp 2634 57
all 2635
imp 2636 57
imp 2591 2637
imp 2638 57
imp 2586 2639
imp 2640 57
imp 2641 833
imp 2642 57
imp 2643 57
imp 2581 2644
imp 2645 57
imp 2646 57
all 2647
imp 2648 57
imp 2649 57
all 2650
imp 2651 57
* 398 190
s 2653
= 7 2654
imp 2655 57
all 2656
imp 2657 57
* 1 2654
+ 2659 5
= 609 2660
imp 2661 57
all 2662
imp 2663 57
imp 2664 57
imp 2658 2665
imp 2666 57
imp 2667 451
imp 2668 57
imp 2669 57
imp 2652 2670
imp 2671 57
imp 2672 57
all 2673
imp 2674 57
imp 2675 57
all 2676
imp 2677 57
imp 2678 481
imp 2679 57
imp 2680 57
imp 111 2681
imp 2682 57
imp 2683 57
all 2684
imp 2685 57
imp 2686 57
all 2687
imp 2688 57
imp 2508 2689
all 2690
imp 2691 57
imp 2504 2692
imp 2693 57
imp 2694 57
imp 69 2695
imp 2696 57
imp 2697 57
all 2698
imp 2699 57
imp 2700 57
all 2701
imp 2702 57
= 72 229
imp 2704 57
all 2705
imp 2706 57
+ 234 70
= 17 2708
imp 2709 57
all 2710
imp 2711 57
imp 2712 57
imp 2707 2713
imp 2714 57
imp 2508 2139
all 2716
imp 2717 57
imp 2715 2718
imp 2719 57
imp 2720 57
imp 69 2721
imp 2722 57
imp 2723 57
all 2724
imp 2725 57
imp 2726 57
all 2727
imp 2728 57
* 73 1
= 115 2730
imp 2729 2731
imp 2703 2732
imp 2491 2733
+ 263 1
* 1093 112
s 2736
= 2735 2737
imp 2738 57
all 2739
imp 2740 57
* 1 2737
+ 2742 115
= 351 2743
imp 2744 57
all 2745
imp 2746 57
imp 2747 57
imp 2741 2748
imp 2749 57
= 227 747
imp 2751 57
all 2752
imp 2753 57
+ 752 73
= 17 2755
imp 2756 57
all 2757
imp 2758 57
imp 2759 57
imp 2754 2760
imp 2761 57
= 7 219
imp 2763 57
all 2764
imp 2765 57
+ 1790 1
= 2767 255
imp 2768 57
all 2769
imp 2770 57
imp 2771 120
= 603 1181
imp 2773 57
all 2774
imp 2775 57
= 608 611
v n29
= 96 2778
imp 2779 57
all 2780
imp 2781 57
imp 2782 184
all 2783
all 2784
s 2168
* 2786 5
s 2787
= 189 2788
imp 2789 57
all 2790
imp 2791 57
* 1 2788
+ 2793 90
= 17 2794
imp 2795 57
all 2796
imp 2797 57
imp 2798 57
imp 2792 2799
imp 2800 57
imp 2801 57
imp 2785 2802
imp 2803 57
imp 2804 57
imp 144 2805
imp 2806 57
imp 2807 57
all 2808
imp 2809 57
imp 2810 57
all 2811
imp 2812 57
imp 2813 685
imp 2814 57
imp 2815 57
imp 2777 2816
imp 2817 57
imp 2818 57
all 2819
imp 2820 57
imp 2821 57
all 2822
imp 2823 57
imp 2824 57
all 2825
imp 2826 57
imp 2827 57
all 2828
imp 2829 57
imp 2776 2830
imp 2831 57
imp 2772 2832
imp 2833 57
imp 2834 1418
imp 2835 57
imp 2836 57
all 2837
imp 2838 57
= 724 609
imp 2840 57
all 2841
imp 2842 57
imp 2843 120
+ 609 1
= 2845 565
imp 2846 57
all 2847
imp 2848 57
+ 619 70
= 2850 340
= 227 2178
imp 2852 57
all 2853
imp 2854 57
+ 2183 73
= 17 2856
imp 2857 57
all 2858
imp 2859 57
imp 2860 57
imp 2855 2861
imp 2862 57
imp 2863 57
imp 2175 2864
imp 2865 57
imp 2866 57
imp 144 2867
imp 2868 57
imp 2869 57
all 2870
imp 2871 57
imp 2872 57
all 2873
imp 2874 57
imp 2875 296
imp 2876 57
imp 2877 57
imp 772 2878
imp 2879 57
imp 2880 57
imp 2851 2881
imp 2882 57
imp 2883 57
all 2884
imp 2885 57
imp 2886 57
all 2887
imp 2888 57
imp 2889 57
all 2890
imp 2891 57
imp 2892 57
all 2893
imp 2894 57
imp 2849 2895
imp 2896 57
imp 2844 2897
imp 2898 57
imp 2899 833
imp 2900 57
imp 2901 57
imp 2839 2902
imp 2903 57
imp 2904 57
all 2905
imp 2906 57
imp 2907 57
all 2908
imp 2909 57
* 1262 609
s 2911
= 7 2912
imp 2913 57
all 2914
imp 2915 57
* 1 2912
+ 2917 5
= 145 2918
imp 2919 57
all 2920
imp 2921 57
imp 2922 57
imp 2916 2923
imp 2924 57
imp 2925 451
imp 2926 57
imp 2927 57
imp 2910 2928
imp 2929 57
imp 2930 57
all 2931
imp 2932 57
imp 2933 57
all 2934
imp 2935 57
imp 2936 481
imp 2937 57
imp 2938 57
imp 111 2939
imp 2940 57
imp 2941 57
all 2942
imp 2943 57
imp 2944 57
all 2945
imp 2946 57
imp 2766 2947
all 2948
imp 2949 57
imp 2762 2950
imp 2951 57
imp 2952 57
imp 69 2953
imp 2954 57
imp 2955 57
all 2956
imp 2957 57
imp 2958 57
all 2959
imp 2960 57
= 72 747
imp 2962 57
all 2963
imp 2964 57
+ 752 70
= 17 2966
imp 2967 57
all 2968
imp 2969 57
imp 2970 57
imp 2965 2971
imp 2972 57
= 189 735
imp 2974 57
all 2975
imp 2976 57
imp 2977 120
= 2343 90
imp 2979 57
all 2980
imp 2981 57
= 2348 255
imp 389 2376
imp 2984 57
imp 2985 57
imp 2983 2986
imp 2987 57
imp 2988 57
all 2989
imp 2990 57
imp 2991 57
all 2992
imp 2993 57
imp 2994 57
all 2995
imp 2996 57
imp 2997 57
all 2998
imp 2999 57
imp 2982 3000
imp 3001 57
imp 2978 3002
imp 3003 57
imp 3004 451
imp 3005 57
imp 3006 57
imp 2229 3007
imp 3008 57
imp 3009 57
all 3010
imp 3011 57
imp 3012 57
all 3013
imp 3014 57
imp 3015 481
imp 3016 57
imp 3017 57
imp 111 3018
imp 3019 57
imp 3020 57
all 3021
imp 3022 57
imp 3023 57
all 3024
imp 3025 57
imp 2766 3026
all 3027
imp 3028 57
imp 2973 3029
imp 3030 57
imp 3031 57
imp 69 3032
imp 3033 57
imp 3034 57
all 3035
imp 3036 57
imp 3037 57
all 3038
imp 3039 57
* 90 1
= 5 3041
imp 3040 3042
imp 2961 3043
imp 2750 3044
all 3045
* 362 351
s 3047
= 72 3048
imp 3049 57
all 3050
imp 3051 57
* 1 3048
+ 3053 70
= 219 3054
imp 3055 57
all 3056
imp 3057 57
imp 3058 57
imp 3052 3059
imp 3060 57
= 7 129
imp 3062 57
all 3063
imp 3064 57
+ 620 1
= 3066 255
imp 3067 57
all 3068
imp 3069 57
imp 3070 120
= 603 619
imp 3072 57
all 3073
imp 3074 57
= 608 1708
v n30
= 96 3077
imp 3078 57
all 3079
imp 3080 57
imp 3081 184
all 3082
all 3083
s 2520
* 3085 5
s 3086
= 189 3087
imp 3088 57
all 3089
imp 3090 57
* 1 3087
+ 3092 90
= 17 3093
imp 3094 57
all 3095
imp 3096 57
imp 3097 57
imp 3091 3098
imp 3099 57
imp 3100 57
imp 3084 3101
imp 3102 57
imp 3103 57
imp 144 3104
imp 3105 57
imp 3106 57
all 3107
imp 3108 57
imp 3109 57
all 3110
imp 3111 57
imp 3112 685
imp 3113 57
imp 3114 57
imp 3076 3115
imp 3116 57
imp 3117 57
all 3118
imp 3119 57
imp 3120 57
all 3121
imp 3122 57
imp 3123 57
all 3124
imp 3125 57
imp 3126 57
all 3127
imp 3128 57
imp 3075 3129
imp 3130 57
imp 3071 3131
imp 3132 57
imp 3133 1418
imp 3134 57
imp 3135 57
all 3136
imp 3137 57
= 724 145
imp 3139 57
all 3140
imp 3141 57
imp 3142 120
+ 145 1
= 3144 565
imp 3145 57
all 3146
imp 3147 57
+ 1716 70
= 3149 340
= 227 2530
imp 3151 57
all 3152
imp 3153 57
+ 2535 73
= 17 3155
imp 3156 57
all 3157
imp 3158 57
imp 3159 57
imp 3154 3160
imp 3161 57
imp 3162 57
imp 2527 3163
imp 3164 57
imp 3165 57
imp 144 3166
imp 3167 57
imp 3168 57
all 3169
imp 3170 57
imp 3171 57
all 3172
imp 3173 57
imp 3174 296
imp 3175 57
imp 3176 57
imp 772 3177
imp 3178 57
imp 3179 57
imp 3150 3180
imp 3181 57
imp 3182 57
all 3183
imp 3184 57
imp 3185 57
all 3186
imp 3187 57
imp 3188 57
all 3189
imp 3190 57
imp 3191 57
all 3192
imp 3193 57
imp 3148 3194
imp 3195 57
imp 3143 3196
imp 3197 57
imp 3198 833
imp 3199 57
imp 3200 57
imp 3138 3201
imp 3202 57
imp 3203 57
all 3204
imp 3205 57
imp 3206 57
all 3207
imp 3208 57
* 191 145
s 3210
= 7 3211
imp 3212 57
all 3213
imp 3214 57
* 1 3211
+ 3216 5
= 1181 3217
imp 3218 57
all 3219
imp 3220 57
imp 3221 57
imp 3215 3222
imp 3223 57
imp 3224 451
imp 3225 57
imp 3226 57
imp 3209 3227
imp 3228 57
imp 3229 57
all 3230
imp 3231 57
imp 3232 57
all 3233
imp 3234 57
imp 3235 481
imp 3236 57
imp 3237 57
imp 111 3238
imp 3239 57
imp 3240 57
all 3241
imp 3242 57
imp 3243 57
all 3244
imp 3245 57
imp 3065 3246
all 3247
imp 3248 57
imp 670 3249
imp 3250 57
imp 3251 57
imp 69 3252
imp 3253 57
imp 3254 57
all 3255
imp 3256 57
imp 3257 57
all 3258
imp 3259 57
= 72 657
imp 3261 57
all 3262
imp 3263 57
+ 662 70
= 17 3265
imp 3266 57
all 3267
imp 3268 57
imp 3269 57
imp 3264 3270
imp 3271 57
= 2509 115
imp 3273 57
all 3274
imp 3275 57
imp 3276 120
= 122 145
imp 3278 57
all 3279
imp 3280 57
= 128 1716
imp 2555 299
imp 3283 57
imp 3284 57
imp 3282 3285
imp 3286 57
imp 3287 57
all 3288
imp 3289 57
imp 3290 57
all 3291
imp 3292 57
imp 3293 57
all 3294
imp 3295 57
imp 3296 57
all 3297
imp 3298 57
imp 3281 3299
imp 3300 57
imp 3277 3301
imp 3302 57
imp 3303 519
imp 3304 57
imp 3305 57
all 3306
imp 3307 57
= 189 190
imp 3309 57
all 3310
imp 3311 57
imp 3312 120
= 2587 90
imp 3314 57
all 3315
imp 3316 57
= 2592 255
imp 389 2620
imp 3319 57
imp 3320 57
imp 3318 3321
imp 3322 57
imp 3323 57
all 3324
imp 3325 57
imp 3326 57
all 3327
imp 3328 57
imp 3329 57
all 3330
imp 3331 57
imp 3332 57
all 3333
imp 3334 57
imp 3317 3335
imp 3336 57
imp 3313 3337
imp 3338 57
imp 3339 451
imp 3340 57
imp 3341 57
imp 3308 3342
imp 3343 57
imp 3344 57
all 3345
imp 3346 57
imp 3347 57
all 3348
imp 3349 57
imp 3350 481
imp 3351 57
imp 3352 57
imp 111 3353
imp 3354 57
imp 3355 57
all 3356
imp 3357 57
imp 3358 57
all 3359
imp 3360 57
imp 3065 3361
all 3362
imp 3363 57
imp 3272 3364
imp 3365 57
imp 3366 57
imp 69 3367
imp 3368 57
imp 3369 57
all 3370
imp 3371 57
imp 3372 57
all 3373
imp 3374 57
imp 3375 1053
imp 3260 3376
imp 3061 3377
all 3378
all 3379
= 72 846
imp 3381 57
all 3382
imp 3383 57
+ 851 70
= 129 3385
imp 3386 57
all 3387
imp 3388 57
imp 3389 57
imp 3384 3390
imp 3391 57
+ 1717 1
= 3393 255
imp 3394 57
all 3395
imp 3396 57
imp 3397 120
= 603 1716
imp 3399 57
all 3400
imp 3401 57
= 608 1892
v n31
= 96 3404
imp 3405 57
all 3406
imp 3407 57
imp 3408 184
all 3409
all 3410
s 2778
* 3412 5
s 3413
= 189 3414
imp 3415 57
all 3416
imp 3417 57
* 1 3414
+ 3419 90
= 17 3420
imp 3421 57
all 3422
imp 3423 57
imp 3424 57
imp 3418 3425
imp 3426 57
imp 3427 57
imp 3411 3428
imp 3429 57
imp 3430 57
imp 144 3431
imp 3432 57
imp 3433 57
all 3434
imp 3435 57
imp 3436 57
all 3437
imp 3438 57
imp 3439 685
imp 3440 57
imp 3441 57
imp 3403 3442
imp 3443 57
imp 3444 57
all 3445
imp 3446 57
imp 3447 57
all 3448
imp 3449 57
imp 3450 57
all 3451
imp 3452 57
imp 3453 57
all 3454
imp 3455 57
imp 3402 3456
imp 3457 57
imp 3398 3458
imp 3459 57
imp 3460 1418
imp 3461 57
imp 3462 57
all 3463
imp 3464 57
= 724 1181
imp 3466 57
all 3467
imp 3468 57
imp 3469 120
+ 1181 1
= 3471 565
imp 3472 57
all 3473
imp 3474 57
+ 611 70
= 3476 340
= 227 2788
imp 3478 57
all 3479
imp 3480 57
+ 2793 73
= 17 3482
imp 3483 57
all 3484
imp 3485 57
imp 3486 57
imp 3481 3487
imp 3488 57
imp 3489 57
imp 2785 3490
imp 3491 57
imp 3492 57
imp 144 3493
imp 3494 57
imp 3495 57
all 3496
imp 3497 57
imp 3498 57
all 3499
imp 3500 57
imp 3501 296
imp 3502 57
imp 3503 57
imp 772 3504
imp 3505 57
imp 3506 57
imp 3477 3507
imp 3508 57
imp 3509 57
all 3510
imp 3511 57
imp 3512 57
all 3513
imp 3514 57
imp 3515 57
all 3516
imp 3517 57
imp 3518 57
all 3519
imp 3520 57
imp 3475 3521
imp 3522 57
imp 3470 3523
imp 3524 57
imp 3525 833
imp 3526 57
imp 3527 57
imp 3465 3528
imp 3529 57
imp 3530 57
all 3531
imp 3532 57
imp 3533 57
all 3534
imp 3535 57
* 1189 1181
s 3537
= 7 3538
imp 3539 57
all 3540
imp 3541 57
* 1 3538
+ 3543 5
= 619 3544
imp 3545 57
all 3546
imp 3547 57
imp 3548 57
imp 3542 3549
imp 3550 57
imp 3551 451
imp 3552 57
imp 3553 57
imp 3536 3554
imp 3555 57
imp 3556 57
all 3557
imp 3558 57
imp 3559 57
all 3560
imp 3561 57
imp 3562 481
imp 3563 57
imp 3564 57
imp 111 3565
imp 3566 57
imp 3567 57
all 3568
imp 3569 57
imp 3570 57
all 3571
imp 3572 57
imp 596 3573
all 3574
imp 3575 57
imp 592 3576
imp 3577 57
imp 3578 57
imp 69 3579
imp 3580 57
imp 3581 57
all 3582
imp 3583 57
imp 3584 57
all 3585
imp 3586 57
= 2767 115
imp 3588 57
all 3589
imp 3590 57
imp 3591 120
= 122 1181
imp 3593 57
all 3594
imp 3595 57
= 128 611
imp 2813 299
imp 3598 57
imp 3599 57
imp 3597 3600
imp 3601 57
imp 3602 57
all 3603
imp 3604 57
imp 3605 57
all 3606
imp 3607 57
imp 3608 57
all 3609
imp 3610 57
imp 3611 57
all 3612
imp 3613 57
imp 3596 3614
imp 3615 57
imp 3592 3616
imp 3617 57
imp 3618 519
imp 3619 57
imp 3620 57
all 3621
imp 3622 57
= 189 609
imp 3624 57
all 3625
imp 3626 57
imp 3627 120
= 2845 90
imp 3629 57
all 3630
imp 3631 57
= 2850 255
imp 389 2878
imp 3634 57
imp 3635 57
imp 3633 3636
imp 3637 57
imp 3638 57
all 3639
imp 3640 57
imp 3641 57
all 3642
imp 3643 57
imp 3644 57
all 3645
imp 3646 57
imp 3647 57
all 3648
imp 3649 57
imp 3632 3650
imp 3651 57
imp 3628 3652
imp 3653 57
imp 3654 451
imp 3655 57
imp 3656 57
imp 3623 3657
imp 3658 57
imp 3659 57
all 3660
imp 3661 57
imp 3662 57
all 3663
imp 3664 57
imp 3665 481
imp 3666 57
imp 3667 57
imp 111 3668
imp 3669 57
imp 3670 57
all 3671
imp 3672 57
imp 3673 57
all 3674
imp 3675 57
imp 596 3676
all 3677
imp 3678 57
imp 278 3679
imp 3680 57
imp 3681 57
imp 69 3682
imp 3683 57
imp 3684 57
all 3685
imp 3686 57
imp 3687 57
all 3688
imp 3689 57
imp 3690 1053
imp 3587 3691
imp 3392 3692
all 3693
all 3694
all 3695
* 188 129
s 3697
= 72 3698
imp 3699 57
all 3700
imp 3701 57
* 1 3698
+ 3703 70
= 397 3704
imp 3705 57
all 3706
imp 3707 57
imp 3708 57
imp 3702 3709
imp 3710 57
+ 1900 1
= 3712 255
imp 3713 57
all 3714
imp 3715 57
imp 3716 120
= 603 611
imp 3718 57
all 3719
imp 3720 57
= 608 2168
v n32
= 96 3723
imp 3724 57
all 3725
imp 3726 57
imp 3727 184
all 3728
all 3729
s 3077
* 3731 5
s 3732
= 189 3733
imp 3734 57
all 3735
imp 3736 57
* 1 3733
+ 3738 90
= 17 3739
imp 3740 57
all 3741
imp 3742 57
imp 3743 57
imp 3737 3744
imp 3745 57
imp 3746 57
imp 3730 3747
imp 3748 57
imp 3749 57
imp 144 3750
imp 3751 57
imp 3752 57
all 3753
imp 3754 57
imp 3755 57
all 3756
imp 3757 57
imp 3758 685
imp 3759 57
imp 3760 57
imp 3722 3761
imp 3762 57
imp 3763 57
all 3764
imp 3765 57
imp 3766 57
all 3767
imp 3768 57
imp 3769 57
all 3770
imp 3771 57
imp 3772 57
all 3773
imp 3774 57
imp 3721 3775
imp 3776 57
imp 3717 3777
imp 3778 57
imp 3779 1418
imp 3780 57
imp 3781 57
all 3782
imp 3783 57
imp 3784 836
imp 3785 57
imp 3786 57
all 3787
imp 3788 57
imp 3789 57
all 3790
imp 3791 57
* 113 619
s 3793
= 7 3794
imp 3795 57
all 3796
imp 3797 57
* 1 3794
+ 3799 5
= 1716 3800
imp 3801 57
all 3802
imp 3803 57
imp 3804 57
imp 3798 3805
imp 3806 57
imp 3807 451
imp 3808 57
imp 3809 57
imp 3792 3810
imp 3811 57
imp 3812 57
all 3813
imp 3814 57
imp 3815 57
all 3816
imp 3817 57
imp 3818 481
imp 3819 57
imp 3820 57
imp 111 3821
imp 3822 57
imp 3823 57
all 3824
imp 3825 57
imp 3826 57
all 3827
imp 3828 57
imp 596 3829
all 3830
imp 3831 57
imp 592 3832
imp 3833 57
imp 3834 57
imp 69 3835
imp 3836 57
imp 3837 57
all 3838
imp 3839 57
imp 3840 57
all 3841
imp 3842 57
= 3066 115
imp 3844 57
all 3845
imp 3846 57
imp 3847 120
= 122 619
imp 3849 57
all 3850
imp 3851 57
= 128 1708
imp 3112 299
imp 3854 57
imp 3855 57
imp 3853 3856
imp 3857 57
imp 3858 57
all 3859
imp 3860 57
imp 3861 57
all 3862
imp 3863 57
imp 3864 57
all 3865
imp 3866 57
imp 3867 57
all 3868
imp 3869 57
imp 3852 3870
imp 3871 57
imp 3848 3872
imp 3873 57
imp 3874 519
imp 3875 57
imp 3876 57
all 3877
imp 3878 57
imp 3879 1019
imp 3880 57
imp 3881 57
all 3882
imp 3883 57
imp 3884 57
all 3885
imp 3886 57
imp 3887 481
imp 3888 57
imp 3889 57
imp 111 3890
imp 3891 57
imp 3892 57
all 3893
imp 3894 57
imp 3895 57
all 3896
imp 3897 57
imp 596 3898
all 3899
imp 3900 57
imp 278 3901
imp 3902 57
imp 3903 57
imp 69 3904
imp 3905 57
imp 3906 57
all 3907
imp 3908 57
imp 3909 57
all 3910
imp 3911 57
imp 3912 1053
imp 3843 3913
imp 3711 3914
all 3915
all 3916
all 3917
all 3918
* 188 397
s 3920
= 72 3921
imp 3922 57
all 3923
imp 3924 57
* 1 3921
+ 3926 70
= 735 3927
imp 3928 57
all 3929
imp 3930 57
imp 3931 57
imp 3925 3932
imp 3933 57
* 113 1716
s 3935
= 7 3936
imp 3937 57
all 3938
imp 3939 57
* 1 3936
+ 3941 5
= 611 3942
imp 3943 57
all 3944
imp 3945 57
imp 3946 57
imp 3940 3947
imp 3948 57
imp 3949 451
imp 3950 57
imp 3951 57
imp 1431 3952
imp 3953 57
imp 3954 57
all 3955
imp 3956 57
imp 3957 57
all 3958
imp 3959 57
imp 3960 481
imp 3961 57
imp 3962 57
imp 111 3963
imp 3964 57
imp 3965 57
all 3966
imp 3967 57
imp 3968 57
all 3969
imp 3970 57
imp 596 3971
all 3972
imp 3973 57
imp 592 3974
imp 3975 57
imp 3976 57
imp 69 3977
imp 3978 57
imp 3979 57
all 3980
imp 3981 57
imp 3982 57
all 3983
imp 3984 57
imp 3985 1503
imp 3934 3986
all 3987
all 3988
all 3989
all 3990
all 3991
= 190 573
imp 3993 57
all 3994
imp 3995 57
imp 3996 57
imp 571 3997
imp 3998 57
= 1708 852
imp 4000 57
all 4001
imp 4002 57
imp 4003 57
imp 850 4004
imp 4005 57
imp 4006 451
imp 4007 57
imp 4008 57
imp 1431 4009
imp 4010 57
imp 4011 57
all 4012
imp 4013 57
imp 4014 57
all 4015
imp 4016 57
imp 4017 481
imp 4018 57
imp 4019 57
imp 111 4020
imp 4021 57
imp 4022 57
all 4023
imp 4024 57
imp 4025 57
all 4026
imp 4027 57
imp 596 4028
all 4029
imp 4030 57
imp 592 4031
imp 4032 57
imp 4033 57
imp 69 4034
imp 4035 57
imp 4036 57
all 4037
imp 4038 57
imp 4039 57
all 4040
imp 4041 57
imp 4042 1503
imp 3999 4043
all 4044
all 4045
all 4046
all 4047
all 4048
all 4049
mp 1513 1571 1571
spec 1512 340 4051
spec 4050 127 4052
spec 3992 255 4053
spec 3919 565 4054
spec 3696 255 4055
spec 3380 70 4056
spec 3046 90 4057
spec 2734 1 4058
mp 2475 4059 1571
mp 2460 4060 1571
mp 2050 4061 1571
refl 90
law 4063
subst 2287 90 2286 4062 4064
* 73 5
= 2730 4066
= 1 2283
= 227 364
imp 4069 57
all 4070
imp 4071 57
+ 369 73
= 17 4073
imp 4074 57
all 4075
imp 4076 57
imp 4077 57
imp 4072 4078
imp 4079 57
imp 2012 1863
all 4081
imp 4082 57
imp 4080 4083
imp 4084 57
imp 4085 57
imp 69 4086
imp 4087 57
imp 4088 57
all 4089
imp 4090 57
imp 4091 57
all 4092
imp 4093 57
= 2492 255
imp 4095 57
all 4096
imp 4097 57
imp 4098 329
= 603 127
imp 4100 57
all 4101
imp 4102 57
= 608 112
= 96 735
imp 4105 57
all 4106
imp 4107 57
imp 4108 184
all 4109
all 4110
* 2409 5
s 4112
= 189 4113
imp 4114 57
all 4115
imp 4116 57
* 1 4113
+ 4118 90
= 17 4119
imp 4120 57
all 4121
imp 4122 57
imp 4123 57
imp 4117 4124
imp 4125 57
imp 4126 57
imp 4111 4127
imp 4128 57
imp 4129 57
imp 144 4130
imp 4131 57
imp 4132 57
all 4133
imp 4134 57
imp 4135 57
all 4136
imp 4137 57
imp 682 1126
imp 4139 57
imp 4140 57
imp 4138 4141
imp 4142 57
imp 4143 57
imp 4104 4144
imp 4145 57
imp 4146 57
all 4147
imp 4148 57
imp 4149 57
all 4150
imp 4151 57
imp 4152 57
all 4153
imp 4154 57
imp 4155 57
all 4156
imp 4157 57
imp 4103 4158
imp 4159 57
imp 4099 4160
imp 4161 57
= 127 321
imp 4163 57
all 4164
imp 4165 57
= 2289 127
imp 4167 57
all 4168
imp 4169 57
= 2492 340
imp 4171 57
all 4172
imp 4173 57
= 340 321
imp 4175 57
all 4176
imp 4177 57
+ 1093 1
= 4179 127
imp 4180 57
all 4181
imp 4182 57
= 70 0
imp 4183 4184
+ 127 1
= 4186 340
imp 4187 57
all 4188
imp 4189 57
+ 112 70
= 4191 351
= 189 400
imp 4193 57
all 4194
imp 4195 57
+ 405 90
= 17 4197
imp 4198 57
all 4199
imp 4200 57
imp 4201 57
imp 4196 4202
imp 4203 57
imp 4204 57
imp 396 4205
imp 4206 57
imp 4207 57
imp 144 4208
imp 4209 57
imp 4210 57
all 4211
imp 4212 57
imp 4213 57
all 4214
imp 4215 57
= 227 4113
imp 4217 57
all 4218
imp 4219 57
+ 4118 73
= 17 4221
imp 4222 57
all 4223
imp 4224 57
imp 4225 57
imp 4220 4226
imp 4227 57
imp 4228 57
imp 4111 4229
imp 4230 57
imp 4231 57
imp 144 4232
imp 4233 57
imp 4234 57
all 4235
imp 4236 57
imp 4237 57
all 4238
imp 4239 57
* 35 565
= 4241 17
imp 4242 57
imp 290 4243
imp 4244 57
imp 4245 57
imp 4240 4246
imp 4247 57
imp 4248 57
imp 4216 4249
imp 4250 57
imp 4251 57
imp 4192 4252
imp 4253 57
imp 4254 57
all 4255
imp 4256 57
imp 4257 57
all 4258
imp 4259 57
imp 4260 57
all 4261
imp 4262 57
imp 4263 57
all 4264
imp 4265 57
imp 4190 4266
imp 4267 57
imp 4185 4268
imp 4269 57
= 189 229
imp 4271 57
all 4272
imp 4273 57
+ 234 90
= 17 4275
imp 4276 57
all 4277
imp 4278 57
imp 4279 57
imp 4274 4280
imp 4281 57
imp 1953 2120
imp 4283 57
imp 4284 57
all 4285
imp 4286 57
imp 4287 57
all 4288
imp 4289 57
imp 4290 481
imp 4291 57
imp 4292 57
imp 111 4293
imp 4294 57
imp 4295 57
all 4296
imp 4297 57
imp 4298 57
all 4299
imp 4300 57
imp 2508 4301
all 4302
imp 4303 57
imp 4282 4304
imp 4305 57
imp 4306 57
imp 69 4307
imp 4308 57
imp 4309 57
all 4310
imp 4311 57
imp 4312 57
all 4313
imp 4314 57
= 2283 1
imp 2729 4316
imp 4315 4317
imp 4270 4318
imp 4178 4319
imp 4174 4320
= 4179 361
imp 4322 57
all 4323
imp 4324 57
= 361 321
imp 4326 57
all 4327
imp 4328 57
+ 362 1
= 4330 340
imp 4331 57
all 4332
imp 4333 57
= 73 0
imp 4334 4335
= 346 361
imp 4337 57
all 4338
imp 4339 57
= 352 219
= 189 1264
imp 4342 57
all 4343
imp 4344 57
+ 1269 90
= 17 4346
imp 4347 57
all 4348
imp 4349 57
imp 4350 57
imp 4345 4351
imp 4352 57
imp 4353 57
imp 1261 4354
imp 4355 57
imp 4356 57
imp 144 4357
imp 4358 57
imp 4359 57
all 4360
imp 4361 57
imp 4362 57
all 4363
imp 4364 57
* 35 255
= 4366 17
imp 4367 57
imp 290 4368
imp 4369 57
imp 4370 57
imp 425 4371
imp 4372 57
imp 4373 57
imp 4365 4374
imp 4375 57
imp 4376 57
imp 4341 4377
imp 4378 57
imp 4379 57
all 4380
imp 4381 57
imp 4382 57
all 4383
imp 4384 57
imp 4385 57
all 4386
imp 4387 57
imp 4388 57
all 4389
imp 4390 57
imp 4340 4391
imp 4392 57
imp 4336 4393
imp 4394 57
imp 2224 334
imp 4396 57
imp 4397 57
all 4398
imp 4399 57
imp 4400 3007
imp 4401 57
imp 4402 57
all 4403
imp 4404 57
imp 4405 57
all 4406
imp 4407 57
imp 4408 481
imp 4409 57
imp 4410 57
imp 111 4411
imp 4412 57
imp 4413 57
all 4414
imp 4415 57
imp 4416 57
all 4417
imp 4418 57
imp 2766 4419
all 4420
imp 4421 57
imp 2762 4422
imp 4423 57
imp 4424 57
imp 69 4425
imp 4426 57
imp 4427 57
all 4428
imp 4429 57
imp 4430 57
all 4431
imp 4432 57
+ 5 73
= 4434 1
imp 3040 4435
imp 4433 4436
imp 4395 4437
imp 4329 4438
imp 4325 4439
all 4440
= 4330 112
imp 4442 57
all 4443
imp 4444 57
= 112 321
imp 4446 57
all 4447
imp 4448 57
= 114 361
imp 4450 57
all 4451
imp 4452 57
imp 4453 329
= 1248 112
imp 4455 57
all 4456
imp 4457 57
= 1253 129
imp 1289 1126
imp 4460 57
imp 4461 57
imp 218 4462
imp 4463 57
imp 4464 57
imp 4459 4465
imp 4466 57
imp 4467 57
all 4468
imp 4469 57
imp 4470 57
all 4471
imp 4472 57
imp 4473 57
all 4474
imp 4475 57
imp 4476 57
all 4477
imp 4478 57
imp 4458 4479
imp 4480 57
imp 4454 4481
imp 4482 57
imp 3303 334
imp 4484 57
imp 4485 57
all 4486
imp 4487 57
imp 4488 3342
imp 4489 57
imp 4490 57
all 4491
imp 4492 57
imp 4493 57
all 4494
imp 4495 57
imp 4496 481
imp 4497 57
imp 4498 57
imp 111 4499
imp 4500 57
imp 4501 57
all 4502
imp 4503 57
imp 4504 57
all 4505
imp 4506 57
imp 3065 4507
all 4508
imp 4509 57
imp 670 4510
imp 4511 57
imp 4512 57
imp 69 4513
imp 4514 57
imp 4515 57
all 4516
imp 4517 57
imp 4518 57
all 4519
imp 4520 57
imp 3375 1401
imp 4521 4522
imp 4483 4523
imp 4449 4524
imp 4445 4525
all 4526
all 4527
= 227 351
imp 4529 57
all 4530
imp 4531 57
= 351 321
imp 4533 57
all 4534
imp 4535 57
= 1170 73
imp 4537 57
all 4538
imp 4539 57
imp 4540 329
= 1079 351
imp 4542 57
all 4543
imp 4544 57
= 1084 397
imp 1216 1129
imp 4547 57
imp 4548 57
imp 4546 4549
imp 4550 57
imp 4551 57
all 4552
imp 4553 57
imp 4554 57
all 4555
imp 4556 57
imp 4557 57
all 4558
imp 4559 57
imp 4560 57
all 4561
imp 4562 57
imp 4545 4563
imp 4564 57
imp 4541 4565
imp 4566 57
= 7 397
imp 4568 57
all 4569
imp 4570 57
imp 3618 334
imp 4572 57
imp 4573 57
all 4574
imp 4575 57
imp 4576 1316
imp 4577 57
imp 4578 57
all 4579
imp 4580 57
imp 4581 57
all 4582
imp 4583 57
imp 4584 481
imp 4585 57
imp 4586 57
imp 111 4587
imp 4588 57
imp 4589 57
all 4590
imp 4591 57
imp 4592 57
all 4593
imp 4594 57
imp 4571 4595
all 4596
imp 4597 57
imp 4228 4598
imp 4599 57
imp 4600 57
imp 69 4601
imp 4602 57
imp 4603 57
all 4604
imp 4605 57
imp 4606 57
all 4607
imp 4608 57
= 72 4113
imp 4610 57
all 4611
imp 4612 57
+ 4118 70
= 17 4614
imp 4615 57
all 4616
imp 4617 57
imp 4618 57
imp 4613 4619
imp 4620 57
imp 3623 1316
imp 4622 57
imp 4623 57
all 4624
imp 4625 57
imp 4626 57
all 4627
imp 4628 57
imp 4629 481
imp 4630 57
imp 4631 57
imp 111 4632
imp 4633 57
imp 4634 57
all 4635
imp 4636 57
imp 4637 57
all 4638
imp 4639 57
imp 4571 4640
all 4641
imp 4642 57
imp 4621 4643
imp 4644 57
imp 4645 57
imp 69 4646
imp 4647 57
imp 4648 57
all 4649
imp 4650 57
imp 4651 57
all 4652
imp 4653 57
imp 4654 1401
imp 4609 4655
imp 4567 4656
imp 4536 4657
imp 4532 4658
all 4659
all 4660
all 4661
mp 1411 1571 1571
spec 1410 255 4663
spec 4662 565 4664
spec 4528 17 4665
spec 4441 5 4666
spec 4321 1 4667
mp 4170 4668 1571
mp 4166 4669 1571
mp 4162 4670 1571
mp 4094 4671 1571
mp 2050 4672 1571
refl 1400
law 4674
subst 4068 1400 1 4673 4675
refl 2286
law 4677
subst 4067 1 1400 4676 4678
subst 2285 2286 90 4065 4679
* 5 70
* 17 70
+ 4681 4682
= 1 2284
+ 4681 2276
* 17 73
+ 4686 2279
+ 4686 1
= 4687 4688
* 1 73
= 2730 4690
spec 42 70 1571
spec 4691 17 4692
refl 4685
law 4694
subst 4689 2276 4682 4693 4695
+ 1 2279
= 2280 4697
spec 4691 5 4692
refl 2277
law 4700
subst 4698 2275 4681 4699 4701
subst 2281 4685 4683 4696 4702
* 73 25
+ 2278 2730
= 4704 4705
* 90 8
* 90 5
+ 4708 3041
= 4707 4709
all 4710
spec 50 70 1571
spec 4711 5 4712
spec 4706 17 4713
subst 2285 2277 4683 4703 4714
refl 2282
law 4716
subst 4684 2282 4683 4715 4717
subst 2281 4683 2282 4718 4703
subst 2281 2282 90 4680 4719
+ 1 90
= 4721 2280
= 1 565
= 2492 364
imp 4724 57
all 4725
imp 4726 57
+ 369 127
= 17 4728
imp 4729 57
all 4730
imp 4731 57
imp 4732 57
imp 4727 4733
imp 4734 57
imp 2332 717
imp 4736 57
imp 4737 57
all 4738
imp 4739 57
imp 4740 2400
imp 4741 57
imp 4742 57
all 4743
imp 4744 57
imp 4745 57
all 4746
imp 4747 57
imp 4748 2427
imp 4749 57
imp 4750 57
all 4751
imp 4752 57
imp 4753 57
all 4754
imp 4755 57
imp 4756 481
imp 4757 57
imp 4758 57
imp 111 4759
imp 4760 57
imp 4761 57
all 4762
imp 4763 57
imp 4764 57
all 4765
imp 4766 57
imp 2012 4767
all 4768
imp 4769 57
imp 4735 4770
imp 4771 57
imp 4772 57
imp 69 4773
imp 4774 57
imp 4775 57
all 4776
imp 4777 57
imp 4778 57
all 4779
imp 4780 57
= 4179 229
imp 4782 57
all 4783
imp 4784 57
+ 234 340
= 17 4786
imp 4787 57
all 4788
imp 4789 57
imp 4790 57
imp 4785 4791
imp 4792 57
imp 2576 717
imp 4794 57
imp 4795 57
all 4796
imp 4797 57
imp 4798 2644
imp 4799 57
imp 4800 57
all 4801
imp 4802 57
imp 4803 57
all 4804
imp 4805 57
imp 4806 2670
imp 4807 57
imp 4808 57
all 4809
imp 4810 57
imp 4811 57
all 4812
imp 4813 57
imp 4814 481
imp 4815 57
imp 4816 57
imp 111 4817
imp 4818 57
imp 4819 57
all 4820
imp 4821 57
imp 4822 57
all 4823
imp 4824 57
imp 2508 4825
all 4826
imp 4827 57
imp 4793 4828
imp 4829 57
imp 4830 57
imp 69 4831
imp 4832 57
imp 4833 57
all 4834
imp 4835 57
imp 4836 57
all 4837
imp 4838 57
imp 2715 4304
imp 4840 57
imp 4841 57
imp 69 4842
imp 4843 57
imp 4844 57
all 4845
imp 4846 57
imp 4847 57
all 4848
imp 4849 57
= 565 2730
imp 4850 4851
imp 4839 4852
imp 2491 4853
imp 2834 717
imp 4855 57
imp 4856 57
all 4857
imp 4858 57
imp 4859 2902
imp 4860 57
imp 4861 57
all 4862
imp 4863 57
imp 4864 57
all 4865
imp 4866 57
imp 4867 2928
imp 4868 57
imp 4869 57
all 4870
imp 4871 57
imp 4872 57
all 4873
imp 4874 57
imp 4875 481
imp 4876 57
imp 4877 57
imp 111 4878
imp 4879 57
imp 4880 57
all 4881
imp 4882 57
imp 4883 57
all 4884
imp 4885 57
imp 2766 4886
all 4887
imp 4888 57
imp 2762 4889
imp 4890 57
imp 4891 57
imp 69 4892
imp 4893 57
imp 4894 57
all 4895
imp 4896 57
imp 4897 57
all 4898
imp 4899 57
imp 2973 4422
imp 4901 57
imp 4902 57
imp 69 4903
imp 4904 57
imp 4905 57
all 4906
imp 4907 57
imp 4908 57
all 4909
imp 4910 57
imp 4911 3042
imp 4900 4912
imp 2750 4913
all 4914
imp 3133 717
imp 4916 57
imp 4917 57
all 4918
imp 4919 57
imp 4920 3201
imp 4921 57
imp 4922 57
all 4923
imp 4924 57
imp 4925 57
all 4926
imp 4927 57
imp 4928 3227
imp 4929 57
imp 4930 57
all 4931
imp 4932 57
imp 4933 57
all 4934
imp 4935 57
imp 4936 481
imp 4937 57
imp 4938 57
imp 111 4939
imp 4940 57
imp 4941 57
all 4942
imp 4943 57
imp 4944 57
all 4945
imp 4946 57
imp 3065 4947
all 4948
imp 4949 57
imp 670 4950
imp 4951 57
imp 4952 57
imp 69 4953
imp 4954 57
imp 4955 57
all 4956
imp 4957 57
imp 4958 57
all 4959
imp 4960 57
imp 3272 4510
imp 4962 57
imp 4963 57
imp 69 4964
imp 4965 57
imp 4966 57
all 4967
imp 4968 57
imp 4969 57
all 4970
imp 4971 57
imp 4972 1053
imp 4961 4973
imp 3061 4974
all 4975
all 4976
imp 3460 717
imp 4978 57
imp 4979 57
all 4980
imp 4981 57
imp 4982 3528
imp 4983 57
imp 4984 57
all 4985
imp 4986 57
imp 4987 57
all 4988
imp 4989 57
imp 4990 3554
imp 4991 57
imp 4992 57
all 4993
imp 4994 57
imp 4995 57
all 4996
imp 4997 57
imp 4998 481
imp 4999 57
imp 5000 57
imp 111 5001
imp 5002 57
imp 5003 57
all 5004
imp 5005 57
imp 5006 57
all 5007
imp 5008 57
imp 596 5009
all 5010
imp 5011 57
imp 592 5012
imp 5013 57
imp 5014 57
imp 69 5015
imp 5016 57
imp 5017 57
all 5018
imp 5019 57
imp 5020 57
all 5021
imp 5022 57
imp 4576 3657
imp 5024 57
imp 5025 57
all 5026
imp 5027 57
imp 5028 57
all 5029
imp 5030 57
imp 5031 481
imp 5032 57
imp 5033 57
imp 111 5034
imp 5035 57
imp 5036 57
all 5037
imp 5038 57
imp 5039 57
all 5040
imp 5041 57
imp 596 5042
all 5043
imp 5044 57
imp 278 5045
imp 5046 57
imp 5047 57
imp 69 5048
imp 5049 57
imp 5050 57
all 5051
imp 5052 57
imp 5053 57
all 5054
imp 5055 57
imp 5056 1053
imp 5023 5057
imp 3392 5058
all 5059
all 5060
all 5061
imp 3779 717
imp 5063 57
imp 5064 57
all 5065
imp 5066 57
imp 5067 836
imp 5068 57
imp 5069 57
all 5070
imp 5071 57
imp 5072 57
all 5073
imp 5074 57
imp 5075 3810
imp 5076 57
imp 5077 57
all 5078
imp 5079 57
imp 5080 57
all 5081
imp 5082 57
imp 5083 481
imp 5084 57
imp 5085 57
imp 111 5086
imp 5087 57
imp 5088 57
all 5089
imp 5090 57
imp 5091 57
all 5092
imp 5093 57
imp 596 5094
all 5095
imp 5096 57
imp 592 5097
imp 5098 57
imp 5099 57
imp 69 5100
imp 5101 57
imp 5102 57
all 5103
imp 5104 57
imp 5105 57
all 5106
imp 5107 57
imp 3874 334
imp 5109 57
imp 5110 57
all 5111
imp 5112 57
imp 5113 1019
imp 5114 57
imp 5115 57
all 5116
imp 5117 57
imp 5118 57
all 5119
imp 5120 57
imp 5121 481
imp 5122 57
imp 5123 57
imp 111 5124
imp 5125 57
imp 5126 57
all 5127
imp 5128 57
imp 5129 57
all 5130
imp 5131 57
imp 596 5132
all 5133
imp 5134 57
imp 278 5135
imp 5136 57
imp 5137 57
imp 69 5138
imp 5139 57
imp 5140 57
all 5141
imp 5142 57
imp 5143 57
all 5144
imp 5145 57
imp 5146 1053
imp 5108 5147
imp 3711 5148
all 5149
all 5150
all 5151
all 5152
imp 844 3952
imp 5154 57
imp 5155 57
all 5156
imp 5157 57
imp 5158 57
all 5159
imp 5160 57
imp 5161 481
imp 5162 57
imp 5163 57
imp 111 5164
imp 5165 57
imp 5166 57
all 5167
imp 5168 57
imp 5169 57
all 5170
imp 5171 57
imp 596 5172
all 5173
imp 5174 57
imp 592 5175
imp 5176 57
imp 5177 57
imp 69 5178
imp 5179 57
imp 5180 57
all 5181
imp 5182 57
imp 5183 57
all 5184
imp 5185 57
imp 5186 1054
imp 3934 5187
all 5188
all 5189
all 5190
all 5191
all 5192
imp 844 4009
imp 5194 57
imp 5195 57
all 5196
imp 5197 57
imp 5198 57
all 5199
imp 5200 57
imp 5201 481
imp 5202 57
imp 5203 57
imp 111 5204
imp 5205 57
imp 5206 57
all 5207
imp 5208 57
imp 5209 57
all 5210
imp 5211 57
imp 596 5212
all 5213
imp 5214 57
imp 592 5215
imp 5216 57
imp 5217 57
imp 69 5218
imp 5219 57
imp 5220 57
all 5221
imp 5222 57
imp 5223 57
all 5224
imp 5225 57
imp 5226 1054
imp 3999 5227
all 5228
all 5229
all 5230
all 5231
all 5232
all 5233
mp 1064 1571 1571
spec 1063 340 5235
spec 5234 127 5236
spec 5193 255 5237
spec 5153 565 5238
spec 5062 255 5239
spec 4977 70 5240
spec 4915 115 5241
spec 4854 5 5242
mp 2475 5243 1571
mp 4781 5244 1571
mp 4094 5245 1571
refl 115
law 5247
subst 4723 115 2275 5246 5248
+ 2278 1
= 5250 2280
= 1 90
refl 73
law 5253
subst 5252 73 2276 1571 5254
subst 5251 2276 73 5255 4701
subst 4722 2275 115 5249 5256
subst 2274 2277 90 4720 5257
mp 2272 1571 5258
intro 5259
gen 5260
mp 2052 2270 5261
intro 5262
dne 5263
mp 1996 1571 5264
intro 5265
gen 5266
mp 1696 1994 5267
intro 5268
dne 5269
intro 5270
mp 450 1571 1571
intro 5272
intro 5273
mp 1561 1571 5274
intro 5275
dne 5276
mp 450 5271 5277
intro 5278
mp 1560 1571 1571
intro 5280
intro 5281
mp 1561 1571 5282
intro 5283
dne 5284
mp 1560 5279 5285
intro 5286
mp 1562 1571 1571
intro 5288
intro 5289
mp 1564 1571 5290
intro 5291
dne 5292
mp 1562 5287 5293
intro 5294
mp 1529 1571 1571
intro 5296
intro 5297
mp 1564 1571 5298
intro 5299
dne 5300
mp 1529 5295 5301
intro 5302
mp 1565 5303 1571
mp 1575 1571 5304
intro 5305
gen 5306
mp 1567 1571 5307
intro 5308
dne 5309
mp 1573 1571 5310
intro 5311
gen 5312
mp 1570 1571 5313
intro 5314
dne 5315
intro 5316
intro 5317
intro 5318
intro 5319
intro 5320
gen 5321
gen 5322
gen 5323
gen 5324
gen 5325
gen 5326
gen 5327
intro 5328
intro 5329
intro 5330
intro 5331
intro 5332
intro 5333
intro 1571
mp 1514 5334 5335
intro 5336
mp 1412 5337 5335
intro 5338
mp 1065 5339 5335
intro 5340
mp 564 5341 5335
intro 5342
mp 513 5343 5335
intro 5344
s 1
+ 5 5346
* 17 5347
* 17 5346
+ 45 5349
= 5348 5350
imp 48 5351
all 5352
+ 1 0
* 5 5354
* 5 0
+ 35 5356
= 5355 5357
ind 48
+ 5 0
* 17 5360
= 5361 1
= 45 1
+ 35 0
+ 45 0
+ 45 1
= 5365 5366
* 17 0
= 1 5368
mul0 5
law 5370
refl 5356
law 5372
subst 5369 5356 0 5371 5373
refl 5364
law 5375
subst 5367 0 5356 5374 5376
= 1 5365
add0 35
law 5379
subst 5378 5364 35 5380 5376
subst 5363 5364 5357 5377 5381
= 5361 46
add0 1
law 5384
refl 5355
law 5386
subst 5383 5354 1 5385 5387
subst 5362 35 5357 5382 5388
mp 5358 5359 5389
+ 17 6
* 70 5391
= 5392 1
* 17 9
* 70 463
= 5395 1
+ 44 17
* 70 18
+ 5398 70
= 5399 1
+ 47 17
+ 2276 2275
+ 5402 70
= 5403 1
+ 46 17
+ 45 5405
+ 2275 70
+ 2276 5407
+ 2276 1
= 5408 5409
* 70 6
= 1 5411
mulS 17 1
law 5413
refl 5349
law 5415
subst 5412 5349 5405 5414 5416
refl 5406
law 5418
subst 5410 5405 5349 5417 5419
+ 5402 1
+ 2275 1
+ 2276 5422
= 5421 5423
+ 2279 5
+ 5425 1
+ 2279 8
= 5426 5427
all 5428
spec 23 45 1571
spec 5429 46 5430
spec 5424 17 5431
subst 5404 5406 5350 5420 5432
+ 1 70
= 5399 5434
refl 5397
law 5436
subst 5435 44 47 1571 5437
subst 5400 5401 5350 5433 5438
mulS 17 8
law 5440
subst 5396 5397 5350 5439 5441
= 5392 2286
addS 5 1
law 5444
refl 5348
law 5446
subst 5443 5347 9 5445 5447
subst 5393 5394 5350 5442 5448
intro 5449
gen 5450
mp 5353 5390 5451
gen 5452
gen 5453
mp 51 5345 5454
intro 5455
* 5 5346
* 5346 5
= 5457 5458
imp 41 5459
all 5460
* 1 0
= 5462 31
ind 41
= 5356 1
* 0 5
= 1 5466
spec 32 1 1571
refl 31
law 5469
subst 5467 31 0 5468 5470
mul0 1
law 5472
subst 5465 0 31 5471 5473
mp 5463 5464 5474
* 17 6
= 5476 1
+ 35 5
+ 45 17
= 5479 1
+ 40 5
* 6 17
= 1 5482
spec 38 1 1571
spec 37 5 5484
refl 5458
law 5486
subst 5483 5458 5481 5485 5487
+ 1 17
= 5479 5489
refl 5478
law 5491
subst 5490 35 40 1571 5492
subst 5480 5481 5458 5488 5493
mulS 5 1
law 5495
subst 5477 5478 5458 5494 5496
intro 5497
gen 5498
mp 5461 5475 5499
gen 5500
mp 43 5456 5501
intro 5502
* 6 5346
+ 5457 5346
= 5504 5505
imp 37 5506
all 5507
* 5346 0
+ 5462 0
= 5509 5510
ind 37
* 6 0
= 5513 1
= 0 1
+ 5356 0
= 1 5516
add0 5462
law 5518
refl 5510
law 5520
subst 5517 5510 5462 5519 5521
= 1 5356
refl 5462
law 5524
subst 5523 5462 0 5473 5525
subst 5515 5462 5510 5522 5526
mul0 5346
law 5528
subst 5514 0 5510 5527 5529
mp 5511 5512 5530
* 95 6
= 5532 1
+ 34 6
+ 165 95
= 5535 1
+ 36 6
+ 45 5
+ 5538 95
= 5539 1
+ 36 5
s 5541
+ 5538 17
s 5543
= 5544 1
+ 5478 1
s 5546
+ 5479 5
s 5548
= 5549 1
+ 5478 5346
+ 5479 6
+ 1 6
= 5552 5553
= 1 5476
refl 5457
law 5556
subst 5555 5457 5478 5496 5557
refl 5551
law 5559
subst 5554 5478 5457 5558 5560
= 1 5552
addS 5478 1
law 5563
subst 5562 5551 5547 5564 5560
subst 5550 5551 5505 5561 5565
= 5544 5346
+ 5538 1
+ 5366 5
= 5568 5569
+ 2276 5
+ 5571 1
+ 5409 5
= 5572 5573
all 5574
spec 29 35 1571
spec 5575 1 5576
spec 5570 5 5577
refl 5542
law 5579
subst 5567 5541 5546 5578 5580
subst 5545 5547 5505 5566 5581
addS 36 5
law 5583
subst 5540 5542 5505 5582 5584
+ 1 95
= 5535 5586
refl 5534
law 5588
subst 5587 34 36 1571 5589
subst 5536 5537 5505 5585 5590
mulS 6 1
law 5592
subst 5533 5534 5505 5591 5593
intro 5594
gen 5595
mp 5508 5531 5596
gen 5597
mp 39 5503 5598
intro 5599
* 0 5346
= 5601 0
imp 32 5602
all 5603
* 0 0
= 5605 0
ind 32
mul0 0
law 5608
mp 5606 5607 5609
* 0 6
= 5611 1
+ 31 0
+ 5466 0
= 5614 1
add0 31
law 5616
subst 5615 31 0 1571 5617
mulS 0 1
law 5619
subst 5612 5613 0 5618 5620
intro 5621
gen 5622
mp 5604 5610 5623
mp 33 5600 5624
intro 5625
+ 70 17
+ 5627 5
= 5628 1
+ 70 18
= 5630 1
+ 17 13
+ 1572 17
= 1 5633
+ 1572 1
+ 70 8
= 5635 5636
+ 73 5
+ 5638 1
+ 73 8
= 5639 5640
all 5641
spec 23 17 1571
spec 5642 1 5643
spec 5637 5 5644
refl 26
law 5646
subst 5634 26 5632 5645 5647
+ 70 1
= 5630 5649
= 25 5489
spec 15 5 1571
spec 5651 1 5652
refl 20
law 5654
subst 5650 8 13 5653 5655
subst 5631 5632 26 5648 5656
+ 5627 1
+ 70 25
= 5658 5659
spec 5642 5 5643
spec 5660 1 5661
subst 5629 20 26 5657 5662
gen 5663
gen 5664
gen 5665
mp 30 5626 5666
intro 5667
+ 18 5346
+ 17 5347
= 5669 5670
imp 21 5671
all 5672
+ 8 0
+ 5 5354
= 5674 5675
ind 21
+ 18 0
= 5678 1
= 18 25
= 1 5360
refl 5354
law 5682
subst 5681 5354 1 5385 5683
refl 8
law 5685
subst 5680 1 5354 5684 5686
add0 8
law 5688
subst 5679 8 5675 5687 5689
mp 5676 5677 5690
+ 5627 6
= 5692 1
s 19
s 5628
= 5695 1
s 20
s 5630
= 5698 1
+ 17 9
+ 70 463
= 5701 5649
= 1 5391
refl 5347
law 5704
subst 5703 5347 9 5445 5705
refl 5700
law 5707
subst 5702 9 5347 5706 5708
= 1 5701
addS 17 8
law 5711
subst 5710 5700 5697 5712 5708
subst 5699 5700 5670 5709 5713
= 5695 5346
refl 5694
law 5716
subst 5715 19 20 1571 5717
subst 5696 5697 5670 5714 5718
addS 18 1
law 5720
subst 5693 5694 5670 5719 5721
intro 5722
gen 5723
mp 5673 5691 5724
gen 5725
gen 5726
mp 24 5668 5727
intro 5728
+ 5346 5
= 5347 5730
imp 14 5731
all 5732
= 5354 2
ind 14
= 5360 1
+ 0 5
= 1 5737
spec 3 1 1571
refl 2
law 5740
subst 5738 2 1 5739 5741
subst 5736 1 2 5742 5385
mp 5734 5735 5743
= 5391 1
= 463 1
s 13
+ 6 17
= 1 5748
spec 11 1 1571
spec 10 5 5750
refl 5730
law 5752
subst 5749 5730 5747 5751 5753
= 463 5346
refl 9
law 5756
subst 5755 8 13 1571 5757
subst 5746 5747 5730 5754 5758
subst 5745 9 5730 5759 5445
intro 5760
gen 5761
mp 5733 5744 5762
gen 5763
mp 16 5729 5764
intro 5765
+ 6 5346
s 5347
= 5767 5768
imp 10 5769
all 5770
+ 5346 0
s 5354
= 5772 5773
ind 10
+ 6 0
= 5776 1
= 6 5346
refl 5346
law 5779
subst 5778 1 5354 5684 5780
add0 5346
law 5782
subst 5777 5346 5773 5781 5783
mp 5774 5775 5784
+ 95 6
= 5786 1
s 7
+ 95 5
s 5789
= 5790 1
s 9
s 463
= 5793 5346
refl 5792
law 5795
subst 5794 9 5347 5706 5796
= 5790 5346
refl 5788
law 5799
subst 5798 7 9 1571 5800
subst 5791 5792 5768 5797 5801
addS 6 1
law 5803
subst 5787 5788 5768 5802 5804
intro 5805
gen 5806
mp 5771 5785 5807
gen 5808
mp 12 5766 5809
intro 5810
+ 0 5346
= 5812 5346
imp 3 5813
all 5814
+ 0 0
= 5816 0
ind 3
add0 0
law 5819
mp 5817 5818 5820
+ 0 6
= 5822 1
s 2
s 5737
= 5825 5346
refl 5824
law 5827
subst 5826 2 1 1571 5828
addS 0 1
law 5830
subst 5823 5824 5346 5829 5831
intro 5832
gen 5833
mp 5815 5821 5834
mp 4 5811 5835"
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
