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
v n8
s 32
* 33 13
s 34
= 31 35
imp 36 6
all 37
imp 38 6
* 2 35
+ 40 4
= 20 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 39 46
imp 47 6
s 13
+ 49 2
v n9
= 50 51
imp 52 6
all 53
imp 54 6
s 20
+ 56 2
v n3
s 58
* 59 0
s 60
= 57 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 20
= 4 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
v n16
s 75
+ 76 2
= 77 32
imp 78 6
all 79
imp 80 6
= 2 10
imp 81 82
+ 32 2
= 84 75
imp 85 6
all 86
imp 87 6
v n11
+ 89 58
v n19
= 90 91
s 11
+ 93 2
= 94 15
imp 95 6
all 96
imp 97 6
+ 21 11
= 20 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 98 104
imp 105 6
v n24
= 57 107
imp 108 6
all 109
imp 110 6
* 56 58
s 112
= 50 113
imp 114 6
all 115
imp 116 6
* 2 113
+ 118 13
= 0 119
imp 120 6
all 121
imp 122 6
imp 123 6
imp 117 124
imp 125 6
* 56 13
s 127
+ 128 2
s 56
* 130 58
s 131
= 129 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 127
= 0 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 126 145
imp 111 146
all 147
all 148
v n22
s 150
* 151 13
s 152
= 31 153
imp 154 6
all 155
imp 156 6
* 2 153
+ 158 4
= 20 159
imp 160 6
all 161
imp 162 6
imp 163 6
imp 157 164
imp 165 6
imp 166 6
imp 149 167
imp 168 6
imp 169 6
imp 106 170
imp 171 6
imp 172 6
all 173
imp 174 6
imp 175 6
all 176
imp 177 6
= 57 75
imp 179 6
all 180
imp 181 6
imp 182 146
all 183
all 184
v n14
s 186
* 187 13
s 188
= 3 189
imp 190 6
all 191
imp 192 6
* 2 189
+ 194 0
= 20 195
imp 196 6
all 197
imp 198 6
imp 199 6
imp 193 200
imp 201 6
imp 202 6
imp 185 203
imp 204 6
imp 205 6
imp 106 206
imp 207 6
imp 208 6
all 209
imp 210 6
imp 211 6
all 212
imp 213 6
= 57 32
imp 215 6
all 216
imp 217 6
imp 218 146
all 219
all 220
+ 59 2
v n6
s 223
* 224 13
s 225
= 222 226
imp 227 6
all 228
imp 229 6
* 2 226
+ 231 58
= 20 232
imp 233 6
all 234
imp 235 6
imp 236 6
imp 230 237
imp 238 6
imp 239 6
imp 221 240
imp 241 6
imp 242 6
imp 106 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
* 13 2
* 252 0
= 253 20
imp 254 6
imp 251 255
imp 256 6
imp 257 6
imp 214 258
imp 259 6
imp 260 6
imp 178 261
imp 262 6
imp 263 6
imp 92 264
imp 265 6
imp 266 6
all 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 88 278
imp 279 6
imp 83 280
imp 281 6
+ 2 2
= 32 283
imp 284 6
all 285
imp 286 6
= 20 2
imp 287 288
imp 287 6
= 20 10
imp 290 291
imp 292 6
imp 289 293
imp 294 6
imp 295 6
imp 282 296
imp 297 6
imp 298 6
all 299
imp 300 6
v n7
s 302
+ 303 2
v n13
= 304 305
imp 306 6
all 307
imp 308 6
imp 309 82
+ 305 2
= 311 302
imp 312 6
all 313
imp 314 6
+ 75 58
v n10
= 316 317
v n15
= 57 319
imp 320 6
all 321
imp 322 6
imp 323 146
all 324
all 325
s 305
* 327 13
s 328
= 31 329
imp 330 6
all 331
imp 332 6
* 2 329
+ 334 4
= 20 335
imp 336 6
all 337
imp 338 6
imp 339 6
imp 333 340
imp 341 6
imp 342 6
imp 326 343
imp 344 6
imp 345 6
imp 106 346
imp 347 6
imp 348 6
all 349
imp 350 6
imp 351 6
all 352
imp 353 6
v n21
= 57 355
imp 356 6
all 357
imp 358 6
imp 359 146
all 360
all 361
s 91
* 363 13
s 364
= 3 365
imp 366 6
all 367
imp 368 6
* 2 365
+ 370 0
= 20 371
imp 372 6
all 373
imp 374 6
imp 375 6
imp 369 376
imp 377 6
imp 378 6
imp 362 379
imp 380 6
imp 381 6
imp 106 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 390 258
imp 391 6
imp 392 6
imp 354 393
imp 394 6
imp 395 6
imp 318 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 315 410
imp 411 6
imp 310 412
imp 413 6
= 58 252
imp 415 6
imp 414 416
imp 417 6
imp 418 6
imp 301 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
s 89
* 428 186
s 429
= 50 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 13
= 319 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
= 20 252
imp 444 6
imp 443 445
imp 446 6
imp 447 6
imp 427 448
imp 449 6
imp 450 6
all 451
imp 452 6
imp 453 6
all 454
imp 455 6
+ 20 13
s 457
+ 458 2
s 59
* 460 0
s 461
= 459 462
imp 463 6
all 464
imp 465 6
* 2 462
+ 467 457
= 4 468
imp 469 6
all 470
imp 471 6
imp 472 6
imp 466 473
imp 474 6
imp 475 6
imp 456 476
imp 477 6
imp 478 6
imp 74 479
imp 480 6
imp 481 6
all 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 55 487
all 488
imp 489 6
imp 48 490
imp 491 6
imp 492 6
imp 29 493
imp 494 6
imp 495 6
all 496
imp 497 6
imp 498 6
all 499
imp 500 6
= 3 35
imp 502 6
all 503
imp 504 6
+ 40 0
= 20 506
imp 507 6
all 508
imp 509 6
imp 510 6
imp 505 511
imp 512 6
imp 290 288
imp 287 291
imp 515 6
imp 514 516
imp 517 6
imp 518 6
imp 282 519
imp 520 6
imp 521 6
all 522
imp 523 6
imp 524 419
imp 525 6
imp 526 6
all 527
imp 528 6
imp 529 6
all 530
imp 531 6
imp 532 448
imp 533 6
imp 534 6
all 535
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 476
imp 541 6
imp 542 6
imp 74 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 6
all 549
imp 550 6
imp 55 551
all 552
imp 553 6
imp 513 554
imp 555 6
imp 556 6
imp 29 557
imp 558 6
imp 559 6
all 560
imp 561 6
imp 562 6
all 563
imp 564 6
* 224 51
s 566
= 57 567
imp 568 6
all 569
imp 570 6
* 2 567
+ 572 20
= 317 573
imp 574 6
all 575
imp 576 6
imp 577 6
imp 571 578
imp 579 6
+ 33 2
= 581 223
imp 582 6
all 583
imp 584 6
imp 585 82
+ 223 2
= 587 32
imp 588 6
all 589
imp 590 6
+ 51 58
= 592 89
= 31 189
imp 594 6
all 595
imp 596 6
+ 194 4
= 20 598
imp 599 6
all 600
imp 601 6
imp 602 6
imp 597 603
imp 604 6
imp 605 6
imp 185 606
imp 607 6
imp 608 6
imp 106 609
imp 610 6
imp 611 6
all 612
imp 613 6
imp 614 6
all 615
imp 616 6
= 57 186
imp 618 6
all 619
imp 620 6
imp 621 146
all 622
all 623
v n12
s 625
* 626 13
s 627
= 3 628
imp 629 6
all 630
imp 631 6
* 2 628
+ 633 0
= 20 634
imp 635 6
all 636
imp 637 6
imp 638 6
imp 632 639
imp 640 6
imp 641 6
imp 624 642
imp 643 6
imp 644 6
imp 106 645
imp 646 6
imp 647 6
all 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 653 258
imp 654 6
imp 655 6
imp 617 656
imp 657 6
imp 658 6
imp 593 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
imp 667 6
all 668
imp 669 6
imp 670 6
all 671
imp 672 6
imp 591 673
imp 674 6
imp 586 675
imp 676 6
imp 677 445
imp 678 6
imp 679 6
imp 580 680
imp 681 6
imp 682 6
all 683
imp 684 6
imp 685 6
all 686
imp 687 6
+ 13 2
= 20 689
imp 688 690
imp 565 691
imp 501 692
imp 9 693
all 694
all 695
all 696
all 697
= 31 226
imp 699 6
all 700
imp 701 6
+ 231 4
= 20 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 702 708
imp 709 6
= 50 302
imp 711 6
all 712
imp 713 6
= 222 628
imp 715 6
all 716
imp 717 6
+ 633 58
= 20 719
imp 720 6
all 721
imp 722 6
imp 723 6
imp 718 724
imp 725 6
= 50 305
imp 727 6
all 728
imp 729 6
v n20
s 731
+ 732 2
= 733 32
imp 734 6
all 735
imp 736 6
imp 737 82
= 84 731
imp 739 6
all 740
imp 741 6
v n23
= 90 743
v n28
= 57 745
imp 746 6
all 747
imp 748 6
imp 749 146
all 750
all 751
v n26
s 753
* 754 13
s 755
= 31 756
imp 757 6
all 758
imp 759 6
* 2 756
+ 761 4
= 20 762
imp 763 6
all 764
imp 765 6
imp 766 6
imp 760 767
imp 768 6
imp 769 6
imp 752 770
imp 771 6
imp 772 6
imp 106 773
imp 774 6
imp 775 6
all 776
imp 777 6
imp 778 6
all 779
imp 780 6
imp 781 261
imp 782 6
imp 783 6
imp 744 784
imp 785 6
imp 786 6
all 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 6
all 796
imp 797 6
imp 742 798
imp 799 6
imp 738 800
imp 801 6
imp 802 296
imp 803 6
imp 804 6
all 805
imp 806 6
= 304 625
imp 808 6
all 809
imp 810 6
imp 811 82
+ 625 2
= 813 302
imp 814 6
all 815
imp 816 6
+ 319 58
= 818 317
= 57 731
imp 820 6
all 821
imp 822 6
imp 823 146
all 824
all 825
v n18
s 827
* 828 13
s 829
= 3 830
imp 831 6
all 832
imp 833 6
* 2 830
+ 835 0
= 20 836
imp 837 6
all 838
imp 839 6
imp 840 6
imp 834 841
imp 842 6
imp 843 6
imp 826 844
imp 845 6
imp 846 6
imp 106 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 258
imp 856 6
imp 857 6
imp 354 858
imp 859 6
imp 860 6
imp 819 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 6
all 870
imp 871 6
imp 872 6
all 873
imp 874 6
imp 817 875
imp 876 6
imp 812 877
imp 878 6
imp 879 416
imp 880 6
imp 881 6
imp 807 882
imp 883 6
imp 884 6
all 885
imp 886 6
imp 887 6
all 888
imp 889 6
s 317
* 891 827
s 892
= 50 893
imp 894 6
all 895
imp 896 6
* 2 893
+ 898 13
= 91 899
imp 900 6
all 901
imp 902 6
imp 903 6
imp 897 904
imp 905 6
imp 906 445
imp 907 6
imp 908 6
imp 890 909
imp 910 6
imp 911 6
all 912
imp 913 6
imp 914 6
all 915
imp 916 6
imp 917 476
imp 918 6
imp 919 6
imp 74 920
imp 921 6
imp 922 6
all 923
imp 924 6
imp 925 6
all 926
imp 927 6
imp 730 928
all 929
imp 930 6
imp 726 931
imp 932 6
imp 933 6
imp 29 934
imp 935 6
imp 936 6
all 937
imp 938 6
imp 939 6
all 940
imp 941 6
imp 942 476
imp 943 6
imp 944 6
imp 74 945
imp 946 6
imp 947 6
all 948
imp 949 6
imp 950 6
all 951
imp 952 6
imp 714 953
all 954
imp 955 6
imp 710 956
imp 957 6
imp 958 6
imp 29 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
= 3 226
imp 968 6
all 969
imp 970 6
+ 231 0
= 20 972
imp 973 6
all 974
imp 975 6
imp 976 6
imp 971 977
imp 978 6
imp 802 519
imp 980 6
imp 981 6
all 982
imp 983 6
imp 984 882
imp 985 6
imp 986 6
all 987
imp 988 6
imp 989 6
all 990
imp 991 6
imp 992 909
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
imp 1000 476
imp 1001 6
imp 1002 6
imp 74 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
imp 730 1011
all 1012
imp 1013 6
imp 726 1014
imp 1015 6
imp 1016 6
imp 29 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 1022 6
all 1023
imp 1024 6
imp 1025 476
imp 1026 6
imp 1027 6
imp 74 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 1033 6
all 1034
imp 1035 6
imp 714 1036
all 1037
imp 1038 6
imp 979 1039
imp 1040 6
imp 1041 6
imp 29 1042
imp 1043 6
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
all 1048
imp 1049 6
* 30 305
s 1051
= 57 1052
imp 1053 6
all 1054
imp 1055 6
* 2 1052
+ 1057 20
= 186 1058
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
imp 1056 1063
imp 1064 6
+ 626 2
= 1066 4
imp 1067 6
all 1068
imp 1069 6
imp 1070 82
+ 4 2
= 1072 625
imp 1073 6
all 1074
imp 1075 6
+ 32 58
= 1077 319
= 31 830
imp 1079 6
all 1080
imp 1081 6
+ 835 4
= 20 1083
imp 1084 6
all 1085
imp 1086 6
imp 1087 6
imp 1082 1088
imp 1089 6
imp 1090 6
imp 826 1091
imp 1092 6
imp 1093 6
imp 106 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
= 57 305
imp 1103 6
all 1104
imp 1105 6
imp 1106 146
all 1107
all 1108
* 428 13
s 1110
= 3 1111
imp 1112 6
all 1113
imp 1114 6
* 2 1111
+ 1116 0
= 20 1117
imp 1118 6
all 1119
imp 1120 6
imp 1121 6
imp 1115 1122
imp 1123 6
imp 1124 6
imp 1109 1125
imp 1126 6
imp 1127 6
imp 106 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 258
imp 1137 6
imp 1138 6
imp 1102 1139
imp 1140 6
imp 1141 6
imp 1078 1142
imp 1143 6
imp 1144 6
all 1145
imp 1146 6
imp 1147 6
all 1148
imp 1149 6
imp 1150 6
all 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1076 1156
imp 1157 6
imp 1071 1158
imp 1159 6
imp 1160 445
imp 1161 6
imp 1162 6
imp 1065 1163
imp 1164 6
imp 1165 6
all 1166
imp 1167 6
imp 1168 6
all 1169
imp 1170 6
imp 1171 476
imp 1172 6
imp 1173 6
imp 74 1174
imp 1175 6
imp 1176 6
all 1177
imp 1178 6
imp 1179 6
all 1180
imp 1181 6
imp 714 1182
all 1183
imp 1184 6
imp 239 1185
imp 1186 6
imp 1187 6
imp 29 1188
imp 1189 6
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
all 1194
imp 1195 6
imp 1196 690
imp 1050 1197
imp 967 1198
all 1199
all 1200
all 1201
imp 698 1202
all 1203
all 1204
all 1205
all 1206
= 4 283
imp 1208 6
all 1209
imp 1210 6
imp 1211 6
* 303 13
s 1213
= 31 1214
imp 1215 6
all 1216
imp 1217 6
* 2 1214
+ 1219 4
= 20 1220
imp 1221 6
all 1222
imp 1223 6
imp 1224 6
imp 1218 1225
imp 1226 6
= 50 32
imp 1228 6
all 1229
imp 1230 6
s 319
+ 1232 2
= 1233 32
imp 1234 6
all 1235
imp 1236 6
imp 1237 82
= 84 319
imp 1239 6
all 1240
imp 1241 6
= 90 827
= 57 743
imp 1244 6
all 1245
imp 1246 6
imp 1247 146
all 1248
all 1249
s 355
* 1251 13
s 1252
= 31 1253
imp 1254 6
all 1255
imp 1256 6
* 2 1253
+ 1258 4
= 20 1259
imp 1260 6
all 1261
imp 1262 6
imp 1263 6
imp 1257 1264
imp 1265 6
imp 1266 6
imp 1250 1267
imp 1268 6
imp 1269 6
imp 106 1270
imp 1271 6
imp 1272 6
all 1273
imp 1274 6
imp 1275 6
all 1276
imp 1277 6
imp 1278 261
imp 1279 6
imp 1280 6
imp 1243 1281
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
imp 1292 6
all 1293
imp 1294 6
imp 1242 1295
imp 1296 6
imp 1238 1297
imp 1298 6
imp 1299 296
imp 1300 6
imp 1301 6
all 1302
imp 1303 6
imp 1304 419
imp 1305 6
imp 1306 6
all 1307
imp 1308 6
imp 1309 6
all 1310
imp 1311 6
* 428 305
s 1313
= 50 1314
imp 1315 6
all 1316
imp 1317 6
* 2 1314
+ 1319 13
= 186 1320
imp 1321 6
all 1322
imp 1323 6
imp 1324 6
imp 1318 1325
imp 1326 6
imp 1327 445
imp 1328 6
imp 1329 6
imp 1312 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 1335 6
all 1336
imp 1337 6
imp 1338 476
imp 1339 6
imp 1340 6
imp 74 1341
imp 1342 6
imp 1343 6
all 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1231 1349
all 1350
imp 1351 6
imp 1227 1352
imp 1353 6
imp 1354 6
imp 29 1355
imp 1356 6
imp 1357 6
all 1358
imp 1359 6
imp 1360 6
all 1361
imp 1362 6
= 3 1214
imp 1364 6
all 1365
imp 1366 6
+ 1219 0
= 20 1368
imp 1369 6
all 1370
imp 1371 6
imp 1372 6
imp 1367 1373
imp 1374 6
imp 1299 519
imp 1376 6
imp 1377 6
all 1378
imp 1379 6
imp 1380 419
imp 1381 6
imp 1382 6
all 1383
imp 1384 6
imp 1385 6
all 1386
imp 1387 6
imp 1388 1330
imp 1389 6
imp 1390 6
all 1391
imp 1392 6
imp 1393 6
all 1394
imp 1395 6
imp 1396 476
imp 1397 6
imp 1398 6
imp 74 1399
imp 1400 6
imp 1401 6
all 1402
imp 1403 6
imp 1404 6
all 1405
imp 1406 6
imp 1231 1407
all 1408
imp 1409 6
imp 1375 1410
imp 1411 6
imp 1412 6
imp 29 1413
imp 1414 6
imp 1415 6
all 1416
imp 1417 6
imp 1418 6
all 1419
imp 1420 6
* 224 32
s 1422
= 57 1423
imp 1424 6
all 1425
imp 1426 6
* 2 1423
+ 1428 20
= 51 1429
imp 1430 6
all 1431
imp 1432 6
imp 1433 6
imp 1427 1434
imp 1435 6
= 304 223
imp 1437 6
all 1438
imp 1439 6
imp 1440 82
= 587 302
imp 1442 6
all 1443
imp 1444 6
= 592 317
imp 354 656
imp 1447 6
imp 1448 6
imp 1446 1449
imp 1450 6
imp 1451 6
all 1452
imp 1453 6
imp 1454 6
all 1455
imp 1456 6
imp 1457 6
all 1458
imp 1459 6
imp 1460 6
all 1461
imp 1462 6
imp 1445 1463
imp 1464 6
imp 1441 1465
imp 1466 6
imp 1467 445
imp 1468 6
imp 1469 6
imp 1436 1470
imp 1471 6
imp 1472 6
all 1473
imp 1474 6
imp 1475 6
all 1476
imp 1477 6
imp 1478 690
imp 1421 1479
imp 1363 1480
imp 1212 1481
imp 9 1482
all 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
= 0 283
imp 1491 6
all 1492
imp 1493 6
imp 1494 6
= 222 1111
imp 1496 6
all 1497
imp 1498 6
+ 1116 58
= 20 1500
imp 1501 6
all 1502
imp 1503 6
imp 1504 6
imp 1499 1505
imp 1506 6
= 50 625
imp 1508 6
all 1509
imp 1510 6
+ 363 2
= 1512 32
imp 1513 6
all 1514
imp 1515 6
imp 1516 82
= 84 91
imp 1518 6
all 1519
imp 1520 6
= 90 150
v n27
= 57 1523
imp 1524 6
all 1525
imp 1526 6
imp 1527 146
all 1528
all 1529
v n25
s 1531
* 1532 13
s 1533
= 31 1534
imp 1535 6
all 1536
imp 1537 6
* 2 1534
+ 1539 4
= 20 1540
imp 1541 6
all 1542
imp 1543 6
imp 1544 6
imp 1538 1545
imp 1546 6
imp 1547 6
imp 1530 1548
imp 1549 6
imp 1550 6
imp 106 1551
imp 1552 6
imp 1553 6
all 1554
imp 1555 6
imp 1556 6
all 1557
imp 1558 6
imp 1559 261
imp 1560 6
imp 1561 6
imp 1522 1562
imp 1563 6
imp 1564 6
all 1565
imp 1566 6
imp 1567 6
all 1568
imp 1569 6
imp 1570 6
all 1571
imp 1572 6
imp 1573 6
all 1574
imp 1575 6
imp 1521 1576
imp 1577 6
imp 1517 1578
imp 1579 6
imp 1580 296
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 1585 882
imp 1586 6
imp 1587 6
all 1588
imp 1589 6
imp 1590 6
all 1591
imp 1592 6
v n17
* 891 1594
s 1595
= 50 1596
imp 1597 6
all 1598
imp 1599 6
* 2 1596
+ 1601 13
= 827 1602
imp 1603 6
all 1604
imp 1605 6
imp 1606 6
imp 1600 1607
imp 1608 6
imp 1609 445
imp 1610 6
imp 1611 6
imp 1593 1612
imp 1613 6
imp 1614 6
all 1615
imp 1616 6
imp 1617 6
all 1618
imp 1619 6
imp 1620 476
imp 1621 6
imp 1622 6
imp 74 1623
imp 1624 6
imp 1625 6
all 1626
imp 1627 6
imp 1628 6
all 1629
imp 1630 6
imp 1511 1631
all 1632
imp 1633 6
imp 1507 1634
imp 1635 6
imp 1636 6
imp 29 1637
imp 1638 6
imp 1639 6
all 1640
imp 1641 6
imp 1642 6
all 1643
imp 1644 6
imp 1645 476
imp 1646 6
imp 1647 6
imp 74 1648
imp 1649 6
imp 1650 6
all 1651
imp 1652 6
imp 1653 6
all 1654
imp 1655 6
imp 714 1656
all 1657
imp 1658 6
imp 710 1659
imp 1660 6
imp 1661 6
imp 29 1662
imp 1663 6
imp 1664 6
all 1665
imp 1666 6
imp 1667 6
all 1668
imp 1669 6
imp 1580 519
imp 1671 6
imp 1672 6
all 1673
imp 1674 6
imp 1675 882
imp 1676 6
imp 1677 6
all 1678
imp 1679 6
imp 1680 6
all 1681
imp 1682 6
imp 1683 1612
imp 1684 6
imp 1685 6
all 1686
imp 1687 6
imp 1688 6
all 1689
imp 1690 6
imp 1691 476
imp 1692 6
imp 1693 6
imp 74 1694
imp 1695 6
imp 1696 6
all 1697
imp 1698 6
imp 1699 6
all 1700
imp 1701 6
imp 1511 1702
all 1703
imp 1704 6
imp 1507 1705
imp 1706 6
imp 1707 6
imp 29 1708
imp 1709 6
imp 1710 6
all 1711
imp 1712 6
imp 1713 6
all 1714
imp 1715 6
imp 1716 476
imp 1717 6
imp 1718 6
imp 74 1719
imp 1720 6
imp 1721 6
all 1722
imp 1723 6
imp 1724 6
all 1725
imp 1726 6
imp 714 1727
all 1728
imp 1729 6
imp 979 1730
imp 1731 6
imp 1732 6
imp 29 1733
imp 1734 6
imp 1735 6
all 1736
imp 1737 6
imp 1738 6
all 1739
imp 1740 6
* 30 625
s 1742
= 57 1743
imp 1744 6
all 1745
imp 1746 6
* 2 1743
+ 1748 20
= 305 1749
imp 1750 6
all 1751
imp 1752 6
imp 1753 6
imp 1747 1754
imp 1755 6
+ 428 2
= 1757 4
imp 1758 6
all 1759
imp 1760 6
imp 1761 82
= 1072 89
imp 1763 6
all 1764
imp 1765 6
= 1077 186
= 57 91
imp 1768 6
all 1769
imp 1770 6
imp 1771 146
all 1772
all 1773
s 1594
* 1775 13
s 1776
= 31 1777
imp 1778 6
all 1779
imp 1780 6
* 2 1777
+ 1782 4
= 20 1783
imp 1784 6
all 1785
imp 1786 6
imp 1787 6
imp 1781 1788
imp 1789 6
imp 1790 6
imp 1774 1791
imp 1792 6
imp 1793 6
imp 106 1794
imp 1795 6
imp 1796 6
all 1797
imp 1798 6
imp 1799 6
all 1800
imp 1801 6
imp 1802 1139
imp 1803 6
imp 1804 6
imp 1767 1805
imp 1806 6
imp 1807 6
all 1808
imp 1809 6
imp 1810 6
all 1811
imp 1812 6
imp 1813 6
all 1814
imp 1815 6
imp 1816 6
all 1817
imp 1818 6
imp 1766 1819
imp 1820 6
imp 1762 1821
imp 1822 6
imp 1823 445
imp 1824 6
imp 1825 6
imp 1756 1826
imp 1827 6
imp 1828 6
all 1829
imp 1830 6
imp 1831 6
all 1832
imp 1833 6
imp 1834 476
imp 1835 6
imp 1836 6
imp 74 1837
imp 1838 6
imp 1839 6
all 1840
imp 1841 6
imp 1842 6
all 1843
imp 1844 6
imp 714 1845
all 1846
imp 1847 6
imp 239 1848
imp 1849 6
imp 1850 6
imp 29 1851
imp 1852 6
imp 1853 6
all 1854
imp 1855 6
imp 1856 6
all 1857
imp 1858 6
imp 1859 690
imp 1741 1860
imp 1670 1861
imp 1495 1862
all 1863
all 1864
all 1865
all 1866
all 1867
all 1868
imp 1490 1869
imp 1207 1870"
noncomputable def certificate : Peanis.Proof :=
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
v n8
s 32
* 33 13
s 34
= 31 35
imp 36 6
all 37
imp 38 6
* 2 35
+ 40 4
= 20 41
imp 42 6
all 43
imp 44 6
imp 45 6
imp 39 46
imp 47 6
s 13
+ 49 2
v n9
= 50 51
imp 52 6
all 53
imp 54 6
s 20
+ 56 2
v n3
s 58
* 59 0
s 60
= 57 61
imp 62 6
all 63
imp 64 6
* 2 61
+ 66 20
= 4 67
imp 68 6
all 69
imp 70 6
imp 71 6
imp 65 72
imp 73 6
v n16
s 75
+ 76 2
= 77 32
imp 78 6
all 79
imp 80 6
= 2 10
imp 81 82
+ 32 2
= 84 75
imp 85 6
all 86
imp 87 6
v n11
+ 89 58
v n19
= 90 91
s 11
+ 93 2
= 94 15
imp 95 6
all 96
imp 97 6
+ 21 11
= 20 99
imp 100 6
all 101
imp 102 6
imp 103 6
imp 98 104
imp 105 6
v n24
= 57 107
imp 108 6
all 109
imp 110 6
* 56 58
s 112
= 50 113
imp 114 6
all 115
imp 116 6
* 2 113
+ 118 13
= 0 119
imp 120 6
all 121
imp 122 6
imp 123 6
imp 117 124
imp 125 6
* 56 13
s 127
+ 128 2
s 56
* 130 58
s 131
= 129 132
imp 133 6
all 134
imp 135 6
* 2 132
+ 137 127
= 0 138
imp 139 6
all 140
imp 141 6
imp 142 6
imp 136 143
imp 144 6
imp 126 145
imp 111 146
all 147
all 148
v n22
s 150
* 151 13
s 152
= 31 153
imp 154 6
all 155
imp 156 6
* 2 153
+ 158 4
= 20 159
imp 160 6
all 161
imp 162 6
imp 163 6
imp 157 164
imp 165 6
imp 166 6
imp 149 167
imp 168 6
imp 169 6
imp 106 170
imp 171 6
imp 172 6
all 173
imp 174 6
imp 175 6
all 176
imp 177 6
= 57 75
imp 179 6
all 180
imp 181 6
imp 182 146
all 183
all 184
v n14
s 186
* 187 13
s 188
= 3 189
imp 190 6
all 191
imp 192 6
* 2 189
+ 194 0
= 20 195
imp 196 6
all 197
imp 198 6
imp 199 6
imp 193 200
imp 201 6
imp 202 6
imp 185 203
imp 204 6
imp 205 6
imp 106 206
imp 207 6
imp 208 6
all 209
imp 210 6
imp 211 6
all 212
imp 213 6
= 57 32
imp 215 6
all 216
imp 217 6
imp 218 146
all 219
all 220
+ 59 2
v n6
s 223
* 224 13
s 225
= 222 226
imp 227 6
all 228
imp 229 6
* 2 226
+ 231 58
= 20 232
imp 233 6
all 234
imp 235 6
imp 236 6
imp 230 237
imp 238 6
imp 239 6
imp 221 240
imp 241 6
imp 242 6
imp 106 243
imp 244 6
imp 245 6
all 246
imp 247 6
imp 248 6
all 249
imp 250 6
* 13 2
* 252 0
= 253 20
imp 254 6
imp 251 255
imp 256 6
imp 257 6
imp 214 258
imp 259 6
imp 260 6
imp 178 261
imp 262 6
imp 263 6
imp 92 264
imp 265 6
imp 266 6
all 267
imp 268 6
imp 269 6
all 270
imp 271 6
imp 272 6
all 273
imp 274 6
imp 275 6
all 276
imp 277 6
imp 88 278
imp 279 6
imp 83 280
imp 281 6
+ 2 2
= 32 283
imp 284 6
all 285
imp 286 6
= 20 2
imp 287 288
imp 287 6
= 20 10
imp 290 291
imp 292 6
imp 289 293
imp 294 6
imp 295 6
imp 282 296
imp 297 6
imp 298 6
all 299
imp 300 6
v n7
s 302
+ 303 2
v n13
= 304 305
imp 306 6
all 307
imp 308 6
imp 309 82
+ 305 2
= 311 302
imp 312 6
all 313
imp 314 6
+ 75 58
v n10
= 316 317
v n15
= 57 319
imp 320 6
all 321
imp 322 6
imp 323 146
all 324
all 325
s 305
* 327 13
s 328
= 31 329
imp 330 6
all 331
imp 332 6
* 2 329
+ 334 4
= 20 335
imp 336 6
all 337
imp 338 6
imp 339 6
imp 333 340
imp 341 6
imp 342 6
imp 326 343
imp 344 6
imp 345 6
imp 106 346
imp 347 6
imp 348 6
all 349
imp 350 6
imp 351 6
all 352
imp 353 6
v n21
= 57 355
imp 356 6
all 357
imp 358 6
imp 359 146
all 360
all 361
s 91
* 363 13
s 364
= 3 365
imp 366 6
all 367
imp 368 6
* 2 365
+ 370 0
= 20 371
imp 372 6
all 373
imp 374 6
imp 375 6
imp 369 376
imp 377 6
imp 378 6
imp 362 379
imp 380 6
imp 381 6
imp 106 382
imp 383 6
imp 384 6
all 385
imp 386 6
imp 387 6
all 388
imp 389 6
imp 390 258
imp 391 6
imp 392 6
imp 354 393
imp 394 6
imp 395 6
imp 318 396
imp 397 6
imp 398 6
all 399
imp 400 6
imp 401 6
all 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 315 410
imp 411 6
imp 310 412
imp 413 6
= 58 252
imp 415 6
imp 414 416
imp 417 6
imp 418 6
imp 301 419
imp 420 6
imp 421 6
all 422
imp 423 6
imp 424 6
all 425
imp 426 6
s 89
* 428 186
s 429
= 50 430
imp 431 6
all 432
imp 433 6
* 2 430
+ 435 13
= 319 436
imp 437 6
all 438
imp 439 6
imp 440 6
imp 434 441
imp 442 6
= 20 252
imp 444 6
imp 443 445
imp 446 6
imp 447 6
imp 427 448
imp 449 6
imp 450 6
all 451
imp 452 6
imp 453 6
all 454
imp 455 6
+ 20 13
s 457
+ 458 2
s 59
* 460 0
s 461
= 459 462
imp 463 6
all 464
imp 465 6
* 2 462
+ 467 457
= 4 468
imp 469 6
all 470
imp 471 6
imp 472 6
imp 466 473
imp 474 6
imp 475 6
imp 456 476
imp 477 6
imp 478 6
imp 74 479
imp 480 6
imp 481 6
all 482
imp 483 6
imp 484 6
all 485
imp 486 6
imp 55 487
all 488
imp 489 6
imp 48 490
imp 491 6
imp 492 6
imp 29 493
imp 494 6
imp 495 6
all 496
imp 497 6
imp 498 6
all 499
imp 500 6
= 3 35
imp 502 6
all 503
imp 504 6
+ 40 0
= 20 506
imp 507 6
all 508
imp 509 6
imp 510 6
imp 505 511
imp 512 6
imp 290 288
imp 287 291
imp 515 6
imp 514 516
imp 517 6
imp 518 6
imp 282 519
imp 520 6
imp 521 6
all 522
imp 523 6
imp 524 419
imp 525 6
imp 526 6
all 527
imp 528 6
imp 529 6
all 530
imp 531 6
imp 532 448
imp 533 6
imp 534 6
all 535
imp 536 6
imp 537 6
all 538
imp 539 6
imp 540 476
imp 541 6
imp 542 6
imp 74 543
imp 544 6
imp 545 6
all 546
imp 547 6
imp 548 6
all 549
imp 550 6
imp 55 551
all 552
imp 553 6
imp 513 554
imp 555 6
imp 556 6
imp 29 557
imp 558 6
imp 559 6
all 560
imp 561 6
imp 562 6
all 563
imp 564 6
* 224 51
s 566
= 57 567
imp 568 6
all 569
imp 570 6
* 2 567
+ 572 20
= 317 573
imp 574 6
all 575
imp 576 6
imp 577 6
imp 571 578
imp 579 6
+ 33 2
= 581 223
imp 582 6
all 583
imp 584 6
imp 585 82
+ 223 2
= 587 32
imp 588 6
all 589
imp 590 6
+ 51 58
= 592 89
= 31 189
imp 594 6
all 595
imp 596 6
+ 194 4
= 20 598
imp 599 6
all 600
imp 601 6
imp 602 6
imp 597 603
imp 604 6
imp 605 6
imp 185 606
imp 607 6
imp 608 6
imp 106 609
imp 610 6
imp 611 6
all 612
imp 613 6
imp 614 6
all 615
imp 616 6
= 57 186
imp 618 6
all 619
imp 620 6
imp 621 146
all 622
all 623
v n12
s 625
* 626 13
s 627
= 3 628
imp 629 6
all 630
imp 631 6
* 2 628
+ 633 0
= 20 634
imp 635 6
all 636
imp 637 6
imp 638 6
imp 632 639
imp 640 6
imp 641 6
imp 624 642
imp 643 6
imp 644 6
imp 106 645
imp 646 6
imp 647 6
all 648
imp 649 6
imp 650 6
all 651
imp 652 6
imp 653 258
imp 654 6
imp 655 6
imp 617 656
imp 657 6
imp 658 6
imp 593 659
imp 660 6
imp 661 6
all 662
imp 663 6
imp 664 6
all 665
imp 666 6
imp 667 6
all 668
imp 669 6
imp 670 6
all 671
imp 672 6
imp 591 673
imp 674 6
imp 586 675
imp 676 6
imp 677 445
imp 678 6
imp 679 6
imp 580 680
imp 681 6
imp 682 6
all 683
imp 684 6
imp 685 6
all 686
imp 687 6
+ 13 2
= 20 689
imp 688 690
imp 565 691
imp 501 692
imp 9 693
all 694
all 695
all 696
all 697
= 31 226
imp 699 6
all 700
imp 701 6
+ 231 4
= 20 703
imp 704 6
all 705
imp 706 6
imp 707 6
imp 702 708
imp 709 6
= 50 302
imp 711 6
all 712
imp 713 6
= 222 628
imp 715 6
all 716
imp 717 6
+ 633 58
= 20 719
imp 720 6
all 721
imp 722 6
imp 723 6
imp 718 724
imp 725 6
= 50 305
imp 727 6
all 728
imp 729 6
v n20
s 731
+ 732 2
= 733 32
imp 734 6
all 735
imp 736 6
imp 737 82
= 84 731
imp 739 6
all 740
imp 741 6
v n23
= 90 743
v n28
= 57 745
imp 746 6
all 747
imp 748 6
imp 749 146
all 750
all 751
v n26
s 753
* 754 13
s 755
= 31 756
imp 757 6
all 758
imp 759 6
* 2 756
+ 761 4
= 20 762
imp 763 6
all 764
imp 765 6
imp 766 6
imp 760 767
imp 768 6
imp 769 6
imp 752 770
imp 771 6
imp 772 6
imp 106 773
imp 774 6
imp 775 6
all 776
imp 777 6
imp 778 6
all 779
imp 780 6
imp 781 261
imp 782 6
imp 783 6
imp 744 784
imp 785 6
imp 786 6
all 787
imp 788 6
imp 789 6
all 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 6
all 796
imp 797 6
imp 742 798
imp 799 6
imp 738 800
imp 801 6
imp 802 296
imp 803 6
imp 804 6
all 805
imp 806 6
= 304 625
imp 808 6
all 809
imp 810 6
imp 811 82
+ 625 2
= 813 302
imp 814 6
all 815
imp 816 6
+ 319 58
= 818 317
= 57 731
imp 820 6
all 821
imp 822 6
imp 823 146
all 824
all 825
v n18
s 827
* 828 13
s 829
= 3 830
imp 831 6
all 832
imp 833 6
* 2 830
+ 835 0
= 20 836
imp 837 6
all 838
imp 839 6
imp 840 6
imp 834 841
imp 842 6
imp 843 6
imp 826 844
imp 845 6
imp 846 6
imp 106 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 852 6
all 853
imp 854 6
imp 855 258
imp 856 6
imp 857 6
imp 354 858
imp 859 6
imp 860 6
imp 819 861
imp 862 6
imp 863 6
all 864
imp 865 6
imp 866 6
all 867
imp 868 6
imp 869 6
all 870
imp 871 6
imp 872 6
all 873
imp 874 6
imp 817 875
imp 876 6
imp 812 877
imp 878 6
imp 879 416
imp 880 6
imp 881 6
imp 807 882
imp 883 6
imp 884 6
all 885
imp 886 6
imp 887 6
all 888
imp 889 6
s 317
* 891 827
s 892
= 50 893
imp 894 6
all 895
imp 896 6
* 2 893
+ 898 13
= 91 899
imp 900 6
all 901
imp 902 6
imp 903 6
imp 897 904
imp 905 6
imp 906 445
imp 907 6
imp 908 6
imp 890 909
imp 910 6
imp 911 6
all 912
imp 913 6
imp 914 6
all 915
imp 916 6
imp 917 476
imp 918 6
imp 919 6
imp 74 920
imp 921 6
imp 922 6
all 923
imp 924 6
imp 925 6
all 926
imp 927 6
imp 730 928
all 929
imp 930 6
imp 726 931
imp 932 6
imp 933 6
imp 29 934
imp 935 6
imp 936 6
all 937
imp 938 6
imp 939 6
all 940
imp 941 6
imp 942 476
imp 943 6
imp 944 6
imp 74 945
imp 946 6
imp 947 6
all 948
imp 949 6
imp 950 6
all 951
imp 952 6
imp 714 953
all 954
imp 955 6
imp 710 956
imp 957 6
imp 958 6
imp 29 959
imp 960 6
imp 961 6
all 962
imp 963 6
imp 964 6
all 965
imp 966 6
= 3 226
imp 968 6
all 969
imp 970 6
+ 231 0
= 20 972
imp 973 6
all 974
imp 975 6
imp 976 6
imp 971 977
imp 978 6
imp 802 519
imp 980 6
imp 981 6
all 982
imp 983 6
imp 984 882
imp 985 6
imp 986 6
all 987
imp 988 6
imp 989 6
all 990
imp 991 6
imp 992 909
imp 993 6
imp 994 6
all 995
imp 996 6
imp 997 6
all 998
imp 999 6
imp 1000 476
imp 1001 6
imp 1002 6
imp 74 1003
imp 1004 6
imp 1005 6
all 1006
imp 1007 6
imp 1008 6
all 1009
imp 1010 6
imp 730 1011
all 1012
imp 1013 6
imp 726 1014
imp 1015 6
imp 1016 6
imp 29 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 1022 6
all 1023
imp 1024 6
imp 1025 476
imp 1026 6
imp 1027 6
imp 74 1028
imp 1029 6
imp 1030 6
all 1031
imp 1032 6
imp 1033 6
all 1034
imp 1035 6
imp 714 1036
all 1037
imp 1038 6
imp 979 1039
imp 1040 6
imp 1041 6
imp 29 1042
imp 1043 6
imp 1044 6
all 1045
imp 1046 6
imp 1047 6
all 1048
imp 1049 6
* 30 305
s 1051
= 57 1052
imp 1053 6
all 1054
imp 1055 6
* 2 1052
+ 1057 20
= 186 1058
imp 1059 6
all 1060
imp 1061 6
imp 1062 6
imp 1056 1063
imp 1064 6
+ 626 2
= 1066 4
imp 1067 6
all 1068
imp 1069 6
imp 1070 82
+ 4 2
= 1072 625
imp 1073 6
all 1074
imp 1075 6
+ 32 58
= 1077 319
= 31 830
imp 1079 6
all 1080
imp 1081 6
+ 835 4
= 20 1083
imp 1084 6
all 1085
imp 1086 6
imp 1087 6
imp 1082 1088
imp 1089 6
imp 1090 6
imp 826 1091
imp 1092 6
imp 1093 6
imp 106 1094
imp 1095 6
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
all 1100
imp 1101 6
= 57 305
imp 1103 6
all 1104
imp 1105 6
imp 1106 146
all 1107
all 1108
* 428 13
s 1110
= 3 1111
imp 1112 6
all 1113
imp 1114 6
* 2 1111
+ 1116 0
= 20 1117
imp 1118 6
all 1119
imp 1120 6
imp 1121 6
imp 1115 1122
imp 1123 6
imp 1124 6
imp 1109 1125
imp 1126 6
imp 1127 6
imp 106 1128
imp 1129 6
imp 1130 6
all 1131
imp 1132 6
imp 1133 6
all 1134
imp 1135 6
imp 1136 258
imp 1137 6
imp 1138 6
imp 1102 1139
imp 1140 6
imp 1141 6
imp 1078 1142
imp 1143 6
imp 1144 6
all 1145
imp 1146 6
imp 1147 6
all 1148
imp 1149 6
imp 1150 6
all 1151
imp 1152 6
imp 1153 6
all 1154
imp 1155 6
imp 1076 1156
imp 1157 6
imp 1071 1158
imp 1159 6
imp 1160 445
imp 1161 6
imp 1162 6
imp 1065 1163
imp 1164 6
imp 1165 6
all 1166
imp 1167 6
imp 1168 6
all 1169
imp 1170 6
imp 1171 476
imp 1172 6
imp 1173 6
imp 74 1174
imp 1175 6
imp 1176 6
all 1177
imp 1178 6
imp 1179 6
all 1180
imp 1181 6
imp 714 1182
all 1183
imp 1184 6
imp 239 1185
imp 1186 6
imp 1187 6
imp 29 1188
imp 1189 6
imp 1190 6
all 1191
imp 1192 6
imp 1193 6
all 1194
imp 1195 6
imp 1196 690
imp 1050 1197
imp 967 1198
all 1199
all 1200
all 1201
imp 698 1202
all 1203
all 1204
all 1205
all 1206
imp 1207 1207
= 4 283
imp 1209 6
all 1210
imp 1211 6
imp 1212 6
* 303 13
s 1214
= 31 1215
imp 1216 6
all 1217
imp 1218 6
* 2 1215
+ 1220 4
= 20 1221
imp 1222 6
all 1223
imp 1224 6
imp 1225 6
imp 1219 1226
imp 1227 6
= 50 32
imp 1229 6
all 1230
imp 1231 6
s 319
+ 1233 2
= 1234 32
imp 1235 6
all 1236
imp 1237 6
imp 1238 82
= 84 319
imp 1240 6
all 1241
imp 1242 6
= 90 827
= 57 743
imp 1245 6
all 1246
imp 1247 6
imp 1248 146
all 1249
all 1250
s 355
* 1252 13
s 1253
= 31 1254
imp 1255 6
all 1256
imp 1257 6
* 2 1254
+ 1259 4
= 20 1260
imp 1261 6
all 1262
imp 1263 6
imp 1264 6
imp 1258 1265
imp 1266 6
imp 1267 6
imp 1251 1268
imp 1269 6
imp 1270 6
imp 106 1271
imp 1272 6
imp 1273 6
all 1274
imp 1275 6
imp 1276 6
all 1277
imp 1278 6
imp 1279 261
imp 1280 6
imp 1281 6
imp 1244 1282
imp 1283 6
imp 1284 6
all 1285
imp 1286 6
imp 1287 6
all 1288
imp 1289 6
imp 1290 6
all 1291
imp 1292 6
imp 1293 6
all 1294
imp 1295 6
imp 1243 1296
imp 1297 6
imp 1239 1298
imp 1299 6
imp 1300 296
imp 1301 6
imp 1302 6
all 1303
imp 1304 6
imp 1305 419
imp 1306 6
imp 1307 6
all 1308
imp 1309 6
imp 1310 6
all 1311
imp 1312 6
* 428 305
s 1314
= 50 1315
imp 1316 6
all 1317
imp 1318 6
* 2 1315
+ 1320 13
= 186 1321
imp 1322 6
all 1323
imp 1324 6
imp 1325 6
imp 1319 1326
imp 1327 6
imp 1328 445
imp 1329 6
imp 1330 6
imp 1313 1331
imp 1332 6
imp 1333 6
all 1334
imp 1335 6
imp 1336 6
all 1337
imp 1338 6
imp 1339 476
imp 1340 6
imp 1341 6
imp 74 1342
imp 1343 6
imp 1344 6
all 1345
imp 1346 6
imp 1347 6
all 1348
imp 1349 6
imp 1232 1350
all 1351
imp 1352 6
imp 1228 1353
imp 1354 6
imp 1355 6
imp 29 1356
imp 1357 6
imp 1358 6
all 1359
imp 1360 6
imp 1361 6
all 1362
imp 1363 6
= 3 1215
imp 1365 6
all 1366
imp 1367 6
+ 1220 0
= 20 1369
imp 1370 6
all 1371
imp 1372 6
imp 1373 6
imp 1368 1374
imp 1375 6
imp 1300 519
imp 1377 6
imp 1378 6
all 1379
imp 1380 6
imp 1381 419
imp 1382 6
imp 1383 6
all 1384
imp 1385 6
imp 1386 6
all 1387
imp 1388 6
imp 1389 1331
imp 1390 6
imp 1391 6
all 1392
imp 1393 6
imp 1394 6
all 1395
imp 1396 6
imp 1397 476
imp 1398 6
imp 1399 6
imp 74 1400
imp 1401 6
imp 1402 6
all 1403
imp 1404 6
imp 1405 6
all 1406
imp 1407 6
imp 1232 1408
all 1409
imp 1410 6
imp 1376 1411
imp 1412 6
imp 1413 6
imp 29 1414
imp 1415 6
imp 1416 6
all 1417
imp 1418 6
imp 1419 6
all 1420
imp 1421 6
* 224 32
s 1423
= 57 1424
imp 1425 6
all 1426
imp 1427 6
* 2 1424
+ 1429 20
= 51 1430
imp 1431 6
all 1432
imp 1433 6
imp 1434 6
imp 1428 1435
imp 1436 6
= 304 223
imp 1438 6
all 1439
imp 1440 6
imp 1441 82
= 587 302
imp 1443 6
all 1444
imp 1445 6
= 592 317
imp 354 656
imp 1448 6
imp 1449 6
imp 1447 1450
imp 1451 6
imp 1452 6
all 1453
imp 1454 6
imp 1455 6
all 1456
imp 1457 6
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
all 1462
imp 1463 6
imp 1446 1464
imp 1465 6
imp 1442 1466
imp 1467 6
imp 1468 445
imp 1469 6
imp 1470 6
imp 1437 1471
imp 1472 6
imp 1473 6
all 1474
imp 1475 6
imp 1476 6
all 1477
imp 1478 6
imp 1479 690
imp 1422 1480
imp 1364 1481
imp 1213 1482
imp 9 1483
all 1484
all 1485
all 1486
all 1487
all 1488
all 1489
all 1490
imp 1491 1491
* 30 625
s 1493
= 57 1494
imp 1495 6
all 1496
imp 1497 6
* 2 1494
+ 1499 20
= 305 1500
imp 1501 6
all 1502
imp 1503 6
imp 1504 6
imp 1498 1505
imp 1506 6
+ 428 2
= 1508 4
imp 1509 6
all 1510
imp 1511 6
imp 1512 82
= 1072 89
imp 1514 6
all 1515
imp 1516 6
= 1077 186
= 57 91
imp 1519 6
all 1520
imp 1521 6
imp 1522 146
all 1523
all 1524
v n17
s 1526
* 1527 13
s 1528
= 31 1529
imp 1530 6
all 1531
imp 1532 6
* 2 1529
+ 1534 4
= 20 1535
imp 1536 6
all 1537
imp 1538 6
imp 1539 6
imp 1533 1540
imp 1541 6
imp 1542 6
imp 1525 1543
imp 1544 6
imp 1545 6
imp 106 1546
imp 1547 6
imp 1548 6
all 1549
imp 1550 6
imp 1551 6
all 1552
imp 1553 6
imp 1554 1139
imp 1555 6
imp 1556 6
imp 1518 1557
imp 1558 6
imp 1559 6
all 1560
imp 1561 6
imp 1562 6
all 1563
imp 1564 6
imp 1565 6
all 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1517 1571
imp 1572 6
imp 1513 1573
imp 1574 6
imp 1575 445
imp 1576 6
imp 1577 6
imp 1507 1578
imp 1579 6
imp 1580 6
all 1581
imp 1582 6
imp 1583 6
all 1584
imp 1585 6
imp 1586 476
imp 1587 6
imp 1588 6
imp 74 1589
imp 1590 6
imp 1591 6
all 1592
imp 1593 6
imp 1594 6
all 1595
imp 1596 6
imp 714 1597
all 1598
imp 1599 6
imp 239 1600
imp 1601 6
imp 1602 6
imp 29 1603
imp 1604 6
imp 1605 6
all 1606
imp 1607 6
imp 1608 6
all 1609
imp 1610 6
= 222 1111
imp 1612 6
all 1613
imp 1614 6
+ 1116 58
= 20 1616
imp 1617 6
all 1618
imp 1619 6
imp 1620 6
imp 1615 1621
imp 1622 6
= 50 625
imp 1624 6
all 1625
imp 1626 6
+ 363 2
= 1628 32
imp 1629 6
all 1630
imp 1631 6
imp 1632 82
= 84 91
imp 1634 6
all 1635
imp 1636 6
= 90 150
v n27
= 57 1639
imp 1640 6
all 1641
imp 1642 6
imp 1643 146
all 1644
all 1645
v n25
s 1647
* 1648 13
s 1649
= 31 1650
imp 1651 6
all 1652
imp 1653 6
* 2 1650
+ 1655 4
= 20 1656
imp 1657 6
all 1658
imp 1659 6
imp 1660 6
imp 1654 1661
imp 1662 6
imp 1663 6
imp 1646 1664
imp 1665 6
imp 1666 6
imp 106 1667
imp 1668 6
imp 1669 6
all 1670
imp 1671 6
imp 1672 6
all 1673
imp 1674 6
imp 1675 261
imp 1676 6
imp 1677 6
imp 1638 1678
imp 1679 6
imp 1680 6
all 1681
imp 1682 6
imp 1683 6
all 1684
imp 1685 6
imp 1686 6
all 1687
imp 1688 6
imp 1689 6
all 1690
imp 1691 6
imp 1637 1692
imp 1693 6
imp 1633 1694
imp 1695 6
imp 1696 519
imp 1697 6
imp 1698 6
all 1699
imp 1700 6
imp 1701 882
imp 1702 6
imp 1703 6
all 1704
imp 1705 6
imp 1706 6
all 1707
imp 1708 6
* 891 1526
s 1710
= 50 1711
imp 1712 6
all 1713
imp 1714 6
* 2 1711
+ 1716 13
= 827 1717
imp 1718 6
all 1719
imp 1720 6
imp 1721 6
imp 1715 1722
imp 1723 6
imp 1724 445
imp 1725 6
imp 1726 6
imp 1709 1727
imp 1728 6
imp 1729 6
all 1730
imp 1731 6
imp 1732 6
all 1733
imp 1734 6
imp 1735 476
imp 1736 6
imp 1737 6
imp 74 1738
imp 1739 6
imp 1740 6
all 1741
imp 1742 6
imp 1743 6
all 1744
imp 1745 6
imp 1627 1746
all 1747
imp 1748 6
imp 1623 1749
imp 1750 6
imp 1751 6
imp 29 1752
imp 1753 6
imp 1754 6
all 1755
imp 1756 6
imp 1757 6
all 1758
imp 1759 6
imp 1760 476
imp 1761 6
imp 1762 6
imp 74 1763
imp 1764 6
imp 1765 6
all 1766
imp 1767 6
imp 1768 6
all 1769
imp 1770 6
imp 714 1771
all 1772
imp 1773 6
imp 979 1774
imp 1775 6
imp 1776 6
imp 29 1777
imp 1778 6
imp 1779 6
all 1780
imp 1781 6
imp 1782 6
all 1783
imp 1784 6
imp 1696 296
imp 1786 6
imp 1787 6
all 1788
imp 1789 6
imp 1790 882
imp 1791 6
imp 1792 6
all 1793
imp 1794 6
imp 1795 6
all 1796
imp 1797 6
imp 1798 1727
imp 1799 6
imp 1800 6
all 1801
imp 1802 6
imp 1803 6
all 1804
imp 1805 6
imp 1806 476
imp 1807 6
imp 1808 6
imp 74 1809
imp 1810 6
imp 1811 6
all 1812
imp 1813 6
imp 1814 6
all 1815
imp 1816 6
imp 1627 1817
all 1818
imp 1819 6
imp 1623 1820
imp 1821 6
imp 1822 6
imp 29 1823
imp 1824 6
imp 1825 6
all 1826
imp 1827 6
imp 1828 6
all 1829
imp 1830 6
imp 1831 476
imp 1832 6
imp 1833 6
imp 74 1834
imp 1835 6
imp 1836 6
all 1837
imp 1838 6
imp 1839 6
all 1840
imp 1841 6
imp 714 1842
all 1843
imp 1844 6
imp 710 1845
imp 1846 6
imp 1847 6
imp 29 1848
imp 1849 6
imp 1850 6
all 1851
imp 1852 6
imp 1853 6
all 1854
imp 1855 6
+ 224 2
= 1857 1215
imp 1858 6
all 1859
imp 1860 6
+ 1220 223
= 20 1862
imp 1863 6
all 1864
imp 1865 6
imp 1866 6
imp 1861 1867
imp 1868 6
imp 1232 953
all 1870
imp 1871 6
imp 1869 1872
imp 1873 6
imp 1874 6
imp 29 1875
imp 1876 6
imp 1877 6
all 1878
imp 1879 6
imp 1880 6
all 1881
imp 1882 6
imp 1232 1036
all 1884
imp 1885 6
imp 1228 1886
imp 1887 6
imp 1888 6
imp 29 1889
imp 1890 6
imp 1891 6
all 1892
imp 1893 6
imp 1894 6
all 1895
imp 1896 6
= 222 1215
imp 1898 6
all 1899
imp 1900 6
+ 1220 58
= 20 1902
imp 1903 6
all 1904
imp 1905 6
imp 1906 6
imp 1901 1907
imp 1908 6
imp 1232 1182
all 1910
imp 1911 6
imp 1909 1912
imp 1913 6
imp 1914 6
imp 29 1915
imp 1916 6
imp 1917 6
all 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
+ 20 2
= 58 1924
imp 1923 1925
imp 1897 1926
imp 1883 1927
= 304 35
imp 1929 6
all 1930
imp 1931 6
+ 40 302
= 20 1933
imp 1934 6
all 1935
imp 1936 6
imp 1937 6
imp 1932 1938
imp 1939 6
= 222 329
imp 1941 6
all 1942
imp 1943 6
+ 334 58
= 20 1945
imp 1946 6
all 1947
imp 1948 6
imp 1949 6
imp 1944 1950
imp 1951 6
= 50 186
imp 1953 6
all 1954
imp 1955 6
+ 1252 2
= 1957 32
imp 1958 6
all 1959
imp 1960 6
imp 1961 82
= 84 355
imp 1963 6
all 1964
imp 1965 6
= 90 107
v n29
= 57 1968
imp 1969 6
all 1970
imp 1971 6
imp 1972 146
all 1973
all 1974
s 1639
* 1976 13
s 1977
= 31 1978
imp 1979 6
all 1980
imp 1981 6
* 2 1978
+ 1983 4
= 20 1984
imp 1985 6
all 1986
imp 1987 6
imp 1988 6
imp 1982 1989
imp 1990 6
imp 1991 6
imp 1975 1992
imp 1993 6
imp 1994 6
imp 106 1995
imp 1996 6
imp 1997 6
all 1998
imp 1999 6
imp 2000 6
all 2001
imp 2002 6
imp 2003 261
imp 2004 6
imp 2005 6
imp 1967 2006
imp 2007 6
imp 2008 6
all 2009
imp 2010 6
imp 2011 6
all 2012
imp 2013 6
imp 2014 6
all 2015
imp 2016 6
imp 2017 6
all 2018
imp 2019 6
imp 1966 2020
imp 2021 6
imp 1962 2022
imp 2023 6
imp 2024 296
imp 2025 6
imp 2026 6
all 2027
imp 2028 6
imp 2029 882
imp 2030 6
imp 2031 6
all 2032
imp 2033 6
imp 2034 6
all 2035
imp 2036 6
* 891 91
s 2038
= 50 2039
imp 2040 6
all 2041
imp 2042 6
* 2 2039
+ 2044 13
= 731 2045
imp 2046 6
all 2047
imp 2048 6
imp 2049 6
imp 2043 2050
imp 2051 6
imp 2052 445
imp 2053 6
imp 2054 6
imp 2037 2055
imp 2056 6
imp 2057 6
all 2058
imp 2059 6
imp 2060 6
all 2061
imp 2062 6
imp 2063 476
imp 2064 6
imp 2065 6
imp 74 2066
imp 2067 6
imp 2068 6
all 2069
imp 2070 6
imp 2071 6
all 2072
imp 2073 6
imp 1956 2074
all 2075
imp 2076 6
imp 1952 2077
imp 2078 6
imp 2079 6
imp 29 2080
imp 2081 6
imp 2082 6
all 2083
imp 2084 6
imp 2085 6
all 2086
imp 2087 6
imp 2088 476
imp 2089 6
imp 2090 6
imp 74 2091
imp 2092 6
imp 2093 6
all 2094
imp 2095 6
imp 2096 6
all 2097
imp 2098 6
imp 55 2099
all 2100
imp 2101 6
imp 1940 2102
imp 2103 6
imp 2104 6
imp 29 2105
imp 2106 6
imp 2107 6
all 2108
imp 2109 6
imp 2110 6
all 2111
imp 2112 6
imp 2024 519
imp 2114 6
imp 2115 6
all 2116
imp 2117 6
imp 2118 882
imp 2119 6
imp 2120 6
all 2121
imp 2122 6
imp 2123 6
all 2124
imp 2125 6
imp 2126 2055
imp 2127 6
imp 2128 6
all 2129
imp 2130 6
imp 2131 6
all 2132
imp 2133 6
imp 2134 476
imp 2135 6
imp 2136 6
imp 74 2137
imp 2138 6
imp 2139 6
all 2140
imp 2141 6
imp 2142 6
all 2143
imp 2144 6
imp 1956 2145
all 2146
imp 2147 6
imp 1952 2148
imp 2149 6
imp 2150 6
imp 29 2151
imp 2152 6
imp 2153 6
all 2154
imp 2155 6
imp 2156 6
all 2157
imp 2158 6
imp 2159 476
imp 2160 6
imp 2161 6
imp 74 2162
imp 2163 6
imp 2164 6
all 2165
imp 2166 6
imp 2167 6
all 2168
imp 2169 6
imp 55 2170
all 2171
imp 2172 6
imp 513 2173
imp 2174 6
imp 2175 6
imp 29 2176
imp 2177 6
imp 2178 6
all 2179
imp 2180 6
imp 2181 6
all 2182
imp 2183 6
= 222 35
imp 2185 6
all 2186
imp 2187 6
+ 40 58
= 20 2189
imp 2190 6
all 2191
imp 2192 6
imp 2193 6
imp 2188 2194
imp 2195 6
* 30 186
s 2197
= 57 2198
imp 2199 6
all 2200
imp 2201 6
* 2 2198
+ 2203 20
= 319 2204
imp 2205 6
all 2206
imp 2207 6
imp 2208 6
imp 2202 2209
imp 2210 6
+ 327 2
= 2212 4
imp 2213 6
all 2214
imp 2215 6
imp 2216 82
= 1072 305
imp 2218 6
all 2219
imp 2220 6
= 1077 75
= 31 365
imp 2223 6
all 2224
imp 2225 6
+ 370 4
= 20 2227
imp 2228 6
all 2229
imp 2230 6
imp 2231 6
imp 2226 2232
imp 2233 6
imp 2234 6
imp 362 2235
imp 2236 6
imp 2237 6
imp 106 2238
imp 2239 6
imp 2240 6
all 2241
imp 2242 6
imp 2243 6
all 2244
imp 2245 6
imp 2246 1139
imp 2247 6
imp 2248 6
imp 2222 2249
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
imp 2260 6
all 2261
imp 2262 6
imp 2221 2263
imp 2264 6
imp 2217 2265
imp 2266 6
imp 2267 445
imp 2268 6
imp 2269 6
imp 2211 2270
imp 2271 6
imp 2272 6
all 2273
imp 2274 6
imp 2275 6
all 2276
imp 2277 6
imp 2278 476
imp 2279 6
imp 2280 6
imp 74 2281
imp 2282 6
imp 2283 6
all 2284
imp 2285 6
imp 2286 6
all 2287
imp 2288 6
imp 55 2289
all 2290
imp 2291 6
imp 2196 2292
imp 2293 6
imp 2294 6
imp 29 2295
imp 2296 6
imp 2297 6
all 2298
imp 2299 6
imp 2300 6
all 2301
imp 2302 6
= 0 689
imp 2303 2304
imp 2184 2305
imp 2113 2306
all 2307
s 51
* 2309 13
s 2310
= 31 2311
imp 2312 6
all 2313
imp 2314 6
* 2 2311
+ 2316 4
= 20 2317
imp 2318 6
all 2319
imp 2320 6
imp 2321 6
imp 2315 2322
imp 2323 6
= 50 317
imp 2325 6
all 2326
imp 2327 6
= 222 189
imp 2329 6
all 2330
imp 2331 6
+ 194 58
= 20 2333
imp 2334 6
all 2335
imp 2336 6
imp 2337 6
imp 2332 2338
imp 2339 6
= 50 319
imp 2341 6
all 2342
imp 2343 6
+ 151 2
= 2345 32
imp 2346 6
all 2347
imp 2348 6
imp 2349 82
= 84 150
imp 2351 6
all 2352
imp 2353 6
= 90 1647
v n30
= 57 2356
imp 2357 6
all 2358
imp 2359 6
imp 2360 146
all 2361
all 2362
s 745
* 2364 13
s 2365
= 31 2366
imp 2367 6
all 2368
imp 2369 6
* 2 2366
+ 2371 4
= 20 2372
imp 2373 6
all 2374
imp 2375 6
imp 2376 6
imp 2370 2377
imp 2378 6
imp 2379 6
imp 2363 2380
imp 2381 6
imp 2382 6
imp 106 2383
imp 2384 6
imp 2385 6
all 2386
imp 2387 6
imp 2388 6
all 2389
imp 2390 6
imp 2391 261
imp 2392 6
imp 2393 6
imp 2355 2394
imp 2395 6
imp 2396 6
all 2397
imp 2398 6
imp 2399 6
all 2400
imp 2401 6
imp 2402 6
all 2403
imp 2404 6
imp 2405 6
all 2406
imp 2407 6
imp 2354 2408
imp 2409 6
imp 2350 2410
imp 2411 6
imp 2412 296
imp 2413 6
imp 2414 6
all 2415
imp 2416 6
imp 2417 882
imp 2418 6
imp 2419 6
all 2420
imp 2421 6
imp 2422 6
all 2423
imp 2424 6
* 891 731
s 2426
= 50 2427
imp 2428 6
all 2429
imp 2430 6
* 2 2427
+ 2432 13
= 355 2433
imp 2434 6
all 2435
imp 2436 6
imp 2437 6
imp 2431 2438
imp 2439 6
imp 2440 445
imp 2441 6
imp 2442 6
imp 2425 2443
imp 2444 6
imp 2445 6
all 2446
imp 2447 6
imp 2448 6
all 2449
imp 2450 6
imp 2451 476
imp 2452 6
imp 2453 6
imp 74 2454
imp 2455 6
imp 2456 6
all 2457
imp 2458 6
imp 2459 6
all 2460
imp 2461 6
imp 2344 2462
all 2463
imp 2464 6
imp 2340 2465
imp 2466 6
imp 2467 6
imp 29 2468
imp 2469 6
imp 2470 6
all 2471
imp 2472 6
imp 2473 6
all 2474
imp 2475 6
imp 2476 476
imp 2477 6
imp 2478 6
imp 74 2479
imp 2480 6
imp 2481 6
all 2482
imp 2483 6
imp 2484 6
all 2485
imp 2486 6
imp 2328 2487
all 2488
imp 2489 6
imp 2324 2490
imp 2491 6
imp 2492 6
imp 29 2493
imp 2494 6
imp 2495 6
all 2496
imp 2497 6
imp 2498 6
all 2499
imp 2500 6
= 3 2311
imp 2502 6
all 2503
imp 2504 6
+ 2316 0
= 20 2506
imp 2507 6
all 2508
imp 2509 6
imp 2510 6
imp 2505 2511
imp 2512 6
imp 2412 519
imp 2514 6
imp 2515 6
all 2516
imp 2517 6
imp 2518 882
imp 2519 6
imp 2520 6
all 2521
imp 2522 6
imp 2523 6
all 2524
imp 2525 6
imp 2526 2443
imp 2527 6
imp 2528 6
all 2529
imp 2530 6
imp 2531 6
all 2532
imp 2533 6
imp 2534 476
imp 2535 6
imp 2536 6
imp 74 2537
imp 2538 6
imp 2539 6
all 2540
imp 2541 6
imp 2542 6
all 2543
imp 2544 6
imp 2344 2545
all 2546
imp 2547 6
imp 2340 2548
imp 2549 6
imp 2550 6
imp 29 2551
imp 2552 6
imp 2553 6
all 2554
imp 2555 6
imp 2556 6
all 2557
imp 2558 6
imp 2559 476
imp 2560 6
imp 2561 6
imp 74 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
imp 2567 6
all 2568
imp 2569 6
imp 2328 2570
all 2571
imp 2572 6
imp 2513 2573
imp 2574 6
imp 2575 6
imp 29 2576
imp 2577 6
imp 2578 6
all 2579
imp 2580 6
imp 2581 6
all 2582
imp 2583 6
= 222 2311
imp 2585 6
all 2586
imp 2587 6
+ 2316 58
= 20 2589
imp 2590 6
all 2591
imp 2592 6
imp 2593 6
imp 2588 2594
imp 2595 6
* 30 319
s 2597
= 57 2598
imp 2599 6
all 2600
imp 2601 6
* 2 2598
+ 2603 20
= 75 2604
imp 2605 6
all 2606
imp 2607 6
imp 2608 6
imp 2602 2609
imp 2610 6
+ 187 2
= 2612 4
imp 2613 6
all 2614
imp 2615 6
imp 2616 82
= 1072 186
imp 2618 6
all 2619
imp 2620 6
= 1077 1526
= 57 150
imp 2623 6
all 2624
imp 2625 6
imp 2626 146
all 2627
all 2628
* 732 13
s 2630
= 31 2631
imp 2632 6
all 2633
imp 2634 6
* 2 2631
+ 2636 4
= 20 2637
imp 2638 6
all 2639
imp 2640 6
imp 2641 6
imp 2635 2642
imp 2643 6
imp 2644 6
imp 2629 2645
imp 2646 6
imp 2647 6
imp 106 2648
imp 2649 6
imp 2650 6
all 2651
imp 2652 6
imp 2653 6
all 2654
imp 2655 6
imp 2656 1139
imp 2657 6
imp 2658 6
imp 2622 2659
imp 2660 6
imp 2661 6
all 2662
imp 2663 6
imp 2664 6
all 2665
imp 2666 6
imp 2667 6
all 2668
imp 2669 6
imp 2670 6
all 2671
imp 2672 6
imp 2621 2673
imp 2674 6
imp 2617 2675
imp 2676 6
imp 2677 445
imp 2678 6
imp 2679 6
imp 2611 2680
imp 2681 6
imp 2682 6
all 2683
imp 2684 6
imp 2685 6
all 2686
imp 2687 6
imp 2688 476
imp 2689 6
imp 2690 6
imp 74 2691
imp 2692 6
imp 2693 6
all 2694
imp 2695 6
imp 2696 6
all 2697
imp 2698 6
imp 2328 2699
all 2700
imp 2701 6
imp 2596 2702
imp 2703 6
imp 2704 6
imp 29 2705
imp 2706 6
imp 2707 6
all 2708
imp 2709 6
imp 2710 6
all 2711
imp 2712 6
imp 2713 690
imp 2584 2714
imp 2501 2715
all 2716
all 2717
= 3 32
imp 2719 6
all 2720
imp 2721 6
* 891 13
s 2723
= 31 2724
imp 2725 6
all 2726
imp 2727 6
* 2 2724
+ 2729 4
= 20 2730
imp 2731 6
all 2732
imp 2733 6
imp 2734 6
imp 2728 2735
imp 2736 6
= 50 89
imp 2738 6
all 2739
imp 2740 6
+ 828 2
= 2742 32
imp 2743 6
all 2744
imp 2745 6
imp 2746 82
= 84 827
imp 2748 6
all 2749
imp 2750 6
= 90 355
= 57 753
imp 2753 6
all 2754
imp 2755 6
imp 2756 146
all 2757
all 2758
s 107
* 2760 13
s 2761
= 31 2762
imp 2763 6
all 2764
imp 2765 6
* 2 2762
+ 2767 4
= 20 2768
imp 2769 6
all 2770
imp 2771 6
imp 2772 6
imp 2766 2773
imp 2774 6
imp 2775 6
imp 2759 2776
imp 2777 6
imp 2778 6
imp 106 2779
imp 2780 6
imp 2781 6
all 2782
imp 2783 6
imp 2784 6
all 2785
imp 2786 6
imp 2787 261
imp 2788 6
imp 2789 6
imp 2752 2790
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
imp 2751 2804
imp 2805 6
imp 2747 2806
imp 2807 6
imp 2808 296
imp 2809 6
imp 2810 6
all 2811
imp 2812 6
imp 2813 419
imp 2814 6
imp 2815 6
all 2816
imp 2817 6
imp 2818 6
all 2819
imp 2820 6
* 428 75
s 2822
= 50 2823
imp 2824 6
all 2825
imp 2826 6
* 2 2823
+ 2828 13
= 1526 2829
imp 2830 6
all 2831
imp 2832 6
imp 2833 6
imp 2827 2834
imp 2835 6
imp 2836 445
imp 2837 6
imp 2838 6
imp 2821 2839
imp 2840 6
imp 2841 6
all 2842
imp 2843 6
imp 2844 6
all 2845
imp 2846 6
imp 2847 476
imp 2848 6
imp 2849 6
imp 74 2850
imp 2851 6
imp 2852 6
all 2853
imp 2854 6
imp 2855 6
all 2856
imp 2857 6
imp 2741 2858
all 2859
imp 2860 6
imp 2737 2861
imp 2862 6
imp 2863 6
imp 29 2864
imp 2865 6
imp 2866 6
all 2867
imp 2868 6
imp 2869 6
all 2870
imp 2871 6
= 3 2724
imp 2873 6
all 2874
imp 2875 6
+ 2729 0
= 20 2877
imp 2878 6
all 2879
imp 2880 6
imp 2881 6
imp 2876 2882
imp 2883 6
imp 2808 519
imp 2885 6
imp 2886 6
all 2887
imp 2888 6
imp 2889 419
imp 2890 6
imp 2891 6
all 2892
imp 2893 6
imp 2894 6
all 2895
imp 2896 6
imp 2897 2839
imp 2898 6
imp 2899 6
all 2900
imp 2901 6
imp 2902 6
all 2903
imp 2904 6
imp 2905 476
imp 2906 6
imp 2907 6
imp 74 2908
imp 2909 6
imp 2910 6
all 2911
imp 2912 6
imp 2913 6
all 2914
imp 2915 6
imp 2741 2916
all 2917
imp 2918 6
imp 2884 2919
imp 2920 6
imp 2921 6
imp 29 2922
imp 2923 6
imp 2924 6
all 2925
imp 2926 6
imp 2927 6
all 2928
imp 2929 6
* 224 89
s 2931
= 57 2932
imp 2933 6
all 2934
imp 2935 6
* 2 2932
+ 2937 20
= 625 2938
imp 2939 6
all 2940
imp 2941 6
imp 2942 6
imp 2936 2943
imp 2944 6
+ 891 2
= 2946 223
imp 2947 6
all 2948
imp 2949 6
imp 2950 82
= 587 317
imp 2952 6
all 2953
imp 2954 6
= 592 305
= 57 827
imp 2957 6
all 2958
imp 2959 6
imp 2960 146
all 2961
all 2962
* 76 13
s 2964
= 31 2965
imp 2966 6
all 2967
imp 2968 6
* 2 2965
+ 2970 4
= 20 2971
imp 2972 6
all 2973
imp 2974 6
imp 2975 6
imp 2969 2976
imp 2977 6
imp 2978 6
imp 2963 2979
imp 2980 6
imp 2981 6
imp 106 2982
imp 2983 6
imp 2984 6
all 2985
imp 2986 6
imp 2987 6
all 2988
imp 2989 6
imp 2990 656
imp 2991 6
imp 2992 6
imp 2956 2993
imp 2994 6
imp 2995 6
all 2996
imp 2997 6
imp 2998 6
all 2999
imp 3000 6
imp 3001 6
all 3002
imp 3003 6
imp 3004 6
all 3005
imp 3006 6
imp 2955 3007
imp 3008 6
imp 2951 3009
imp 3010 6
imp 3011 445
imp 3012 6
imp 3013 6
imp 2945 3014
imp 3015 6
imp 3016 6
all 3017
imp 3018 6
imp 3019 6
all 3020
imp 3021 6
imp 3022 690
imp 2930 3023
imp 2872 3024
imp 2722 3025
all 3026
all 3027
all 3028
all 3029
= 31 1111
imp 3031 6
all 3032
imp 3033 6
+ 1116 4
= 20 3035
imp 3036 6
all 3037
imp 3038 6
imp 3039 6
imp 3034 3040
imp 3041 6
imp 1790 419
imp 3043 6
imp 3044 6
all 3045
imp 3046 6
imp 3047 6
all 3048
imp 3049 6
* 428 1526
s 3051
= 50 3052
imp 3053 6
all 3054
imp 3055 6
* 2 3052
+ 3057 13
= 827 3058
imp 3059 6
all 3060
imp 3061 6
imp 3062 6
imp 3056 3063
imp 3064 6
imp 3065 445
imp 3066 6
imp 3067 6
imp 3050 3068
imp 3069 6
imp 3070 6
all 3071
imp 3072 6
imp 3073 6
all 3074
imp 3075 6
imp 3076 476
imp 3077 6
imp 3078 6
imp 74 3079
imp 3080 6
imp 3081 6
all 3082
imp 3083 6
imp 3084 6
all 3085
imp 3086 6
imp 1627 3087
all 3088
imp 3089 6
imp 3042 3090
imp 3091 6
imp 3092 6
imp 29 3093
imp 3094 6
imp 3095 6
all 3096
imp 3097 6
imp 3098 6
all 3099
imp 3100 6
imp 1701 419
imp 3102 6
imp 3103 6
all 3104
imp 3105 6
imp 3106 6
all 3107
imp 3108 6
imp 3109 3068
imp 3110 6
imp 3111 6
all 3112
imp 3113 6
imp 3114 6
all 3115
imp 3116 6
imp 3117 476
imp 3118 6
imp 3119 6
imp 74 3120
imp 3121 6
imp 3122 6
all 3123
imp 3124 6
imp 3125 6
all 3126
imp 3127 6
imp 1627 3128
all 3129
imp 3130 6
imp 1124 3131
imp 3132 6
imp 3133 6
imp 29 3134
imp 3135 6
imp 3136 6
all 3137
imp 3138 6
imp 3139 6
all 3140
imp 3141 6
* 224 625
s 3143
= 57 3144
imp 3145 6
all 3146
imp 3147 6
* 2 3144
+ 3149 20
= 305 3150
imp 3151 6
all 3152
imp 3153 6
imp 3154 6
imp 3148 3155
imp 3156 6
= 1508 223
imp 3158 6
all 3159
imp 3160 6
imp 3161 82
= 587 89
imp 3163 6
all 3164
imp 3165 6
= 592 186
imp 1554 656
imp 3168 6
imp 3169 6
imp 3167 3170
imp 3171 6
imp 3172 6
all 3173
imp 3174 6
imp 3175 6
all 3176
imp 3177 6
imp 3178 6
all 3179
imp 3180 6
imp 3181 6
all 3182
imp 3183 6
imp 3166 3184
imp 3185 6
imp 3162 3186
imp 3187 6
imp 3188 445
imp 3189 6
imp 3190 6
imp 3157 3191
imp 3192 6
imp 3193 6
all 3194
imp 3195 6
imp 3196 6
all 3197
imp 3198 6
imp 3199 690
imp 3142 3200
imp 3101 3201
imp 9 3202
all 3203
all 3204
all 3205
all 3206
* 1233 13
s 3208
= 222 3209
imp 3210 6
all 3211
imp 3212 6
* 2 3209
+ 3214 58
= 20 3215
imp 3216 6
all 3217
imp 3218 6
imp 3219 6
imp 3213 3220
imp 3221 6
= 50 75
imp 3223 6
all 3224
imp 3225 6
s 743
+ 3227 2
= 3228 32
imp 3229 6
all 3230
imp 3231 6
imp 3232 82
= 84 743
imp 3234 6
all 3235
imp 3236 6
= 90 753
v n31
= 57 3239
imp 3240 6
all 3241
imp 3242 6
imp 3243 146
all 3244
all 3245
s 1968
* 3247 13
s 3248
= 31 3249
imp 3250 6
all 3251
imp 3252 6
* 2 3249
+ 3254 4
= 20 3255
imp 3256 6
all 3257
imp 3258 6
imp 3259 6
imp 3253 3260
imp 3261 6
imp 3262 6
imp 3246 3263
imp 3264 6
imp 3265 6
imp 106 3266
imp 3267 6
imp 3268 6
all 3269
imp 3270 6
imp 3271 6
all 3272
imp 3273 6
imp 3274 261
imp 3275 6
imp 3276 6
imp 3238 3277
imp 3278 6
imp 3279 6
all 3280
imp 3281 6
imp 3282 6
all 3283
imp 3284 6
imp 3285 6
all 3286
imp 3287 6
imp 3288 6
all 3289
imp 3290 6
imp 3237 3291
imp 3292 6
imp 3233 3293
imp 3294 6
imp 3295 296
imp 3296 6
imp 3297 6
all 3298
imp 3299 6
imp 3300 882
imp 3301 6
imp 3302 6
all 3303
imp 3304 6
imp 3305 6
all 3306
imp 3307 6
* 891 355
s 3309
= 50 3310
imp 3311 6
all 3312
imp 3313 6
* 2 3310
+ 3315 13
= 150 3316
imp 3317 6
all 3318
imp 3319 6
imp 3320 6
imp 3314 3321
imp 3322 6
imp 3323 445
imp 3324 6
imp 3325 6
imp 3308 3326
imp 3327 6
imp 3328 6
all 3329
imp 3330 6
imp 3331 6
all 3332
imp 3333 6
imp 3334 476
imp 3335 6
imp 3336 6
imp 74 3337
imp 3338 6
imp 3339 6
all 3340
imp 3341 6
imp 3342 6
all 3343
imp 3344 6
imp 3226 3345
all 3346
imp 3347 6
imp 3222 3348
imp 3349 6
imp 3350 6
imp 29 3351
imp 3352 6
imp 3353 6
all 3354
imp 3355 6
imp 3356 6
all 3357
imp 3358 6
imp 3359 476
imp 3360 6
imp 3361 6
imp 74 3362
imp 3363 6
imp 3364 6
all 3365
imp 3366 6
imp 3367 6
all 3368
imp 3369 6
imp 714 3370
all 3371
imp 3372 6
imp 710 3373
imp 3374 6
imp 3375 6
imp 29 3376
imp 3377 6
imp 3378 6
all 3379
imp 3380 6
imp 3381 6
all 3382
imp 3383 6
imp 3295 519
imp 3385 6
imp 3386 6
all 3387
imp 3388 6
imp 3389 882
imp 3390 6
imp 3391 6
all 3392
imp 3393 6
imp 3394 6
all 3395
imp 3396 6
imp 3397 3326
imp 3398 6
imp 3399 6
all 3400
imp 3401 6
imp 3402 6
all 3403
imp 3404 6
imp 3405 476
imp 3406 6
imp 3407 6
imp 74 3408
imp 3409 6
imp 3410 6
all 3411
imp 3412 6
imp 3413 6
all 3414
imp 3415 6
imp 3226 3416
all 3417
imp 3418 6
imp 3222 3419
imp 3420 6
imp 3421 6
imp 29 3422
imp 3423 6
imp 3424 6
all 3425
imp 3426 6
imp 3427 6
all 3428
imp 3429 6
imp 3430 476
imp 3431 6
imp 3432 6
imp 74 3433
imp 3434 6
imp 3435 6
all 3436
imp 3437 6
imp 3438 6
all 3439
imp 3440 6
imp 714 3441
all 3442
imp 3443 6
imp 979 3444
imp 3445 6
imp 3446 6
imp 29 3447
imp 3448 6
imp 3449 6
all 3450
imp 3451 6
imp 3452 6
all 3453
imp 3454 6
* 30 75
s 3456
= 57 3457
imp 3458 6
all 3459
imp 3460 6
* 2 3457
+ 3462 20
= 1526 3463
imp 3464 6
all 3465
imp 3466 6
imp 3467 6
imp 3461 3468
imp 3469 6
= 1234 4
imp 3471 6
all 3472
imp 3473 6
imp 3474 82
= 1072 319
imp 3476 6
all 3477
imp 3478 6
= 1077 827
imp 1279 1139
imp 3481 6
imp 3482 6
imp 3480 3483
imp 3484 6
imp 3485 6
all 3486
imp 3487 6
imp 3488 6
all 3489
imp 3490 6
imp 3491 6
all 3492
imp 3493 6
imp 3494 6
all 3495
imp 3496 6
imp 3479 3497
imp 3498 6
imp 3475 3499
imp 3500 6
imp 3501 445
imp 3502 6
imp 3503 6
imp 3470 3504
imp 3505 6
imp 3506 6
all 3507
imp 3508 6
imp 3509 6
all 3510
imp 3511 6
imp 3512 476
imp 3513 6
imp 3514 6
imp 74 3515
imp 3516 6
imp 3517 6
all 3518
imp 3519 6
imp 3520 6
all 3521
imp 3522 6
imp 714 3523
all 3524
imp 3525 6
imp 239 3526
imp 3527 6
imp 3528 6
imp 29 3529
imp 3530 6
imp 3531 6
all 3532
imp 3533 6
imp 3534 6
all 3535
imp 3536 6
imp 3537 690
imp 3455 3538
imp 3384 3539
all 3540
all 3541
all 3542
imp 3207 3543
* 428 827
s 3545
= 50 3546
imp 3547 6
all 3548
imp 3549 6
* 2 3546
+ 3551 13
= 91 3552
imp 3553 6
all 3554
imp 3555 6
imp 3556 6
imp 3550 3557
imp 3558 6
imp 3559 445
imp 3560 6
imp 3561 6
imp 427 3562
imp 3563 6
imp 3564 6
all 3565
imp 3566 6
imp 3567 6
all 3568
imp 3569 6
imp 3570 476
imp 3571 6
imp 3572 6
imp 74 3573
imp 3574 6
imp 3575 6
all 3576
imp 3577 6
imp 3578 6
all 3579
imp 3580 6
imp 55 3581
all 3582
imp 3583 6
imp 48 3584
imp 3585 6
imp 3586 6
imp 29 3587
imp 3588 6
imp 3589 6
all 3590
imp 3591 6
imp 3592 6
all 3593
imp 3594 6
imp 532 3562
imp 3596 6
imp 3597 6
all 3598
imp 3599 6
imp 3600 6
all 3601
imp 3602 6
imp 3603 476
imp 3604 6
imp 3605 6
imp 74 3606
imp 3607 6
imp 3608 6
all 3609
imp 3610 6
imp 3611 6
all 3612
imp 3613 6
imp 55 3614
all 3615
imp 3616 6
imp 513 3617
imp 3618 6
imp 3619 6
imp 29 3620
imp 3621 6
imp 3622 6
all 3623
imp 3624 6
imp 3625 6
all 3626
imp 3627 6
* 224 305
s 3629
= 57 3630
imp 3631 6
all 3632
imp 3633 6
* 2 3630
+ 3635 20
= 186 3636
imp 3637 6
all 3638
imp 3639 6
imp 3640 6
imp 3634 3641
imp 3642 6
imp 3643 680
imp 3644 6
imp 3645 6
all 3646
imp 3647 6
imp 3648 6
all 3649
imp 3650 6
imp 3651 690
imp 3628 3652
imp 3595 3653
imp 9 3654
all 3655
all 3656
all 3657
all 3658
* 891 150
s 3660
= 50 3661
imp 3662 6
all 3663
imp 3664 6
* 2 3661
+ 3666 13
= 743 3667
imp 3668 6
all 3669
imp 3670 6
imp 3671 6
imp 3665 3672
imp 3673 6
imp 3674 445
imp 3675 6
imp 3676 6
imp 890 3677
imp 3678 6
imp 3679 6
all 3680
imp 3681 6
imp 3682 6
all 3683
imp 3684 6
imp 3685 476
imp 3686 6
imp 3687 6
imp 74 3688
imp 3689 6
imp 3690 6
all 3691
imp 3692 6
imp 3693 6
all 3694
imp 3695 6
imp 730 3696
all 3697
imp 3698 6
imp 726 3699
imp 3700 6
imp 3701 6
imp 29 3702
imp 3703 6
imp 3704 6
all 3705
imp 3706 6
imp 3707 6
all 3708
imp 3709 6
imp 3710 476
imp 3711 6
imp 3712 6
imp 74 3713
imp 3714 6
imp 3715 6
all 3716
imp 3717 6
imp 3718 6
all 3719
imp 3720 6
imp 714 3721
all 3722
imp 3723 6
imp 710 3724
imp 3725 6
imp 3726 6
imp 29 3727
imp 3728 6
imp 3729 6
all 3730
imp 3731 6
imp 3732 6
all 3733
imp 3734 6
imp 992 3677
imp 3736 6
imp 3737 6
all 3738
imp 3739 6
imp 3740 6
all 3741
imp 3742 6
imp 3743 476
imp 3744 6
imp 3745 6
imp 74 3746
imp 3747 6
imp 3748 6
all 3749
imp 3750 6
imp 3751 6
all 3752
imp 3753 6
imp 730 3754
all 3755
imp 3756 6
imp 726 3757
imp 3758 6
imp 3759 6
imp 29 3760
imp 3761 6
imp 3762 6
all 3763
imp 3764 6
imp 3765 6
all 3766
imp 3767 6
imp 3768 476
imp 3769 6
imp 3770 6
imp 74 3771
imp 3772 6
imp 3773 6
all 3774
imp 3775 6
imp 3776 6
all 3777
imp 3778 6
imp 714 3779
all 3780
imp 3781 6
imp 979 3782
imp 3783 6
imp 3784 6
imp 29 3785
imp 3786 6
imp 3787 6
all 3788
imp 3789 6
imp 3790 6
all 3791
imp 3792 6
* 30 1526
s 3794
= 57 3795
imp 3796 6
all 3797
imp 3798 6
* 2 3795
+ 3800 20
= 827 3801
imp 3802 6
all 3803
imp 3804 6
imp 3805 6
imp 3799 3806
imp 3807 6
imp 3808 1163
imp 3809 6
imp 3810 6
all 3811
imp 3812 6
imp 3813 6
all 3814
imp 3815 6
imp 3816 476
imp 3817 6
imp 3818 6
imp 74 3819
imp 3820 6
imp 3821 6
all 3822
imp 3823 6
imp 3824 6
all 3825
imp 3826 6
imp 714 3827
all 3828
imp 3829 6
imp 239 3830
imp 3831 6
imp 3832 6
imp 29 3833
imp 3834 6
imp 3835 6
all 3836
imp 3837 6
imp 3838 6
all 3839
imp 3840 6
imp 3841 690
imp 3793 3842
imp 3735 3843
all 3844
all 3845
all 3846
imp 3659 3847
all 3848
= 731 436
imp 3850 6
all 3851
imp 3852 6
imp 3853 6
imp 434 3854
imp 3855 6
imp 3856 445
imp 3857 6
imp 3858 6
imp 427 3859
imp 3860 6
imp 3861 6
all 3862
imp 3863 6
imp 3864 6
all 3865
imp 3866 6
imp 3867 476
imp 3868 6
imp 3869 6
imp 74 3870
imp 3871 6
imp 3872 6
all 3873
imp 3874 6
imp 3875 6
all 3876
imp 3877 6
imp 55 3878
all 3879
imp 3880 6
imp 48 3881
imp 3882 6
imp 3883 6
imp 29 3884
imp 3885 6
imp 3886 6
all 3887
imp 3888 6
imp 3889 6
all 3890
imp 3891 6
imp 532 3859
imp 3893 6
imp 3894 6
all 3895
imp 3896 6
imp 3897 6
all 3898
imp 3899 6
imp 3900 476
imp 3901 6
imp 3902 6
imp 74 3903
imp 3904 6
imp 3905 6
all 3906
imp 3907 6
imp 3908 6
all 3909
imp 3910 6
imp 55 3911
all 3912
imp 3913 6
imp 513 3914
imp 3915 6
imp 3916 6
imp 29 3917
imp 3918 6
imp 3919 6
all 3920
imp 3921 6
imp 3922 6
all 3923
imp 3924 6
= 319 573
imp 3926 6
all 3927
imp 3928 6
imp 3929 6
imp 571 3930
imp 3931 6
imp 3932 680
imp 3933 6
imp 3934 6
all 3935
imp 3936 6
imp 3937 6
all 3938
imp 3939 6
imp 3940 690
imp 3925 3941
imp 3892 3942
imp 9 3943
all 3944
all 3945
all 3946
all 3947
= 107 899
imp 3949 6
all 3950
imp 3951 6
imp 3952 6
imp 897 3953
imp 3954 6
imp 3955 445
imp 3956 6
imp 3957 6
imp 890 3958
imp 3959 6
imp 3960 6
all 3961
imp 3962 6
imp 3963 6
all 3964
imp 3965 6
imp 3966 476
imp 3967 6
imp 3968 6
imp 74 3969
imp 3970 6
imp 3971 6
all 3972
imp 3973 6
imp 3974 6
all 3975
imp 3976 6
imp 730 3977
all 3978
imp 3979 6
imp 726 3980
imp 3981 6
imp 3982 6
imp 29 3983
imp 3984 6
imp 3985 6
all 3986
imp 3987 6
imp 3988 6
all 3989
imp 3990 6
imp 3991 476
imp 3992 6
imp 3993 6
imp 74 3994
imp 3995 6
imp 3996 6
all 3997
imp 3998 6
imp 3999 6
all 4000
imp 4001 6
imp 714 4002
all 4003
imp 4004 6
imp 710 4005
imp 4006 6
imp 4007 6
imp 29 4008
imp 4009 6
imp 4010 6
all 4011
imp 4012 6
imp 4013 6
all 4014
imp 4015 6
imp 992 3958
imp 4017 6
imp 4018 6
all 4019
imp 4020 6
imp 4021 6
all 4022
imp 4023 6
imp 4024 476
imp 4025 6
imp 4026 6
imp 74 4027
imp 4028 6
imp 4029 6
all 4030
imp 4031 6
imp 4032 6
all 4033
imp 4034 6
imp 730 4035
all 4036
imp 4037 6
imp 726 4038
imp 4039 6
imp 4040 6
imp 29 4041
imp 4042 6
imp 4043 6
all 4044
imp 4045 6
imp 4046 6
all 4047
imp 4048 6
imp 4049 476
imp 4050 6
imp 4051 6
imp 74 4052
imp 4053 6
imp 4054 6
all 4055
imp 4056 6
imp 4057 6
all 4058
imp 4059 6
imp 714 4060
all 4061
imp 4062 6
imp 979 4063
imp 4064 6
imp 4065 6
imp 29 4066
imp 4067 6
imp 4068 6
all 4069
imp 4070 6
imp 4071 6
all 4072
imp 4073 6
= 91 1058
imp 4075 6
all 4076
imp 4077 6
imp 4078 6
imp 1056 4079
imp 4080 6
imp 4081 1163
imp 4082 6
imp 4083 6
all 4084
imp 4085 6
imp 4086 6
all 4087
imp 4088 6
imp 4089 476
imp 4090 6
imp 4091 6
imp 74 4092
imp 4093 6
imp 4094 6
all 4095
imp 4096 6
imp 4097 6
all 4098
imp 4099 6
imp 714 4100
all 4101
imp 4102 6
imp 239 4103
imp 4104 6
imp 4105 6
imp 29 4106
imp 4107 6
imp 4108 6
all 4109
imp 4110 6
imp 4111 6
all 4112
imp 4113 6
imp 4114 690
imp 4074 4115
imp 4016 4116
all 4117
all 4118
all 4119
imp 3948 4120
all 4121
all 4122
hyp
mp 1207 4124 4124
spec 1206 4 4125
spec 4123 0 4126
spec 3849 58 4127
spec 3544 58 4128
= 31 51
imp 4130 6
all 4131
imp 4132 6
= 51 283
imp 4134 6
all 4135
imp 4136 6
imp 4137 6
= 1857 1111
imp 4139 6
all 4140
imp 4141 6
+ 1116 223
= 20 4143
imp 4144 6
all 4145
imp 4146 6
imp 4147 6
imp 4142 4148
imp 4149 6
= 304 186
imp 4151 6
all 4152
imp 4153 6
imp 4154 82
+ 186 2
= 4156 302
imp 4157 6
all 4158
imp 4159 6
+ 1526 58
= 4161 317
= 3 2631
imp 4163 6
all 4164
imp 4165 6
+ 2636 0
= 20 4167
imp 4168 6
all 4169
imp 4170 6
imp 4171 6
imp 4166 4172
imp 4173 6
imp 4174 6
imp 2629 4175
imp 4176 6
imp 4177 6
imp 106 4178
imp 4179 6
imp 4180 6
all 4181
imp 4182 6
imp 4183 6
all 4184
imp 4185 6
imp 4186 258
imp 4187 6
imp 4188 6
imp 354 4189
imp 4190 6
imp 4191 6
imp 4162 4192
imp 4193 6
imp 4194 6
all 4195
imp 4196 6
imp 4197 6
all 4198
imp 4199 6
imp 4200 6
all 4201
imp 4202 6
imp 4203 6
all 4204
imp 4205 6
imp 4160 4206
imp 4207 6
imp 4155 4208
imp 4209 6
imp 4210 416
imp 4211 6
imp 4212 6
imp 1790 4213
imp 4214 6
imp 4215 6
all 4216
imp 4217 6
imp 4218 6
all 4219
imp 4220 6
* 626 1526
s 4222
= 50 4223
imp 4224 6
all 4225
imp 4226 6
* 2 4223
+ 4228 13
= 827 4229
imp 4230 6
all 4231
imp 4232 6
imp 4233 6
imp 4227 4234
imp 4235 6
imp 4236 445
imp 4237 6
imp 4238 6
imp 4221 4239
imp 4240 6
imp 4241 6
all 4242
imp 4243 6
imp 4244 6
all 4245
imp 4246 6
imp 4247 476
imp 4248 6
imp 4249 6
imp 74 4250
imp 4251 6
imp 4252 6
all 4253
imp 4254 6
imp 4255 6
all 4256
imp 4257 6
imp 1627 4258
all 4259
imp 4260 6
imp 4150 4261
imp 4262 6
imp 4263 6
imp 29 4264
imp 4265 6
imp 4266 6
all 4267
imp 4268 6
imp 4269 6
all 4270
imp 4271 6
imp 1701 4213
imp 4273 6
imp 4274 6
all 4275
imp 4276 6
imp 4277 6
all 4278
imp 4279 6
imp 4280 4239
imp 4281 6
imp 4282 6
all 4283
imp 4284 6
imp 4285 6
all 4286
imp 4287 6
imp 4288 476
imp 4289 6
imp 4290 6
imp 74 4291
imp 4292 6
imp 4293 6
all 4294
imp 4295 6
imp 4296 6
all 4297
imp 4298 6
imp 1627 4299
all 4300
imp 4301 6
imp 3042 4302
imp 4303 6
imp 4304 6
imp 29 4305
imp 4306 6
imp 4307 6
all 4308
imp 4309 6
imp 4310 6
all 4311
imp 4312 6
* 303 625
s 4314
= 57 4315
imp 4316 6
all 4317
imp 4318 6
* 2 4315
+ 4320 20
= 305 4321
imp 4322 6
all 4323
imp 4324 6
imp 4325 6
imp 4319 4326
imp 4327 6
= 1508 302
imp 4329 6
all 4330
imp 4331 6
imp 4332 82
+ 302 2
= 4334 89
imp 4335 6
all 4336
imp 4337 6
+ 317 58
= 4339 186
= 3 329
imp 4341 6
all 4342
imp 4343 6
+ 334 0
= 20 4345
imp 4346 6
all 4347
imp 4348 6
imp 4349 6
imp 4344 4350
imp 4351 6
imp 4352 6
imp 326 4353
imp 4354 6
imp 4355 6
imp 106 4356
imp 4357 6
imp 4358 6
all 4359
imp 4360 6
imp 4361 6
all 4362
imp 4363 6
imp 4364 258
imp 4365 6
imp 4366 6
imp 1554 4367
imp 4368 6
imp 4369 6
imp 4340 4370
imp 4371 6
imp 4372 6
all 4373
imp 4374 6
imp 4375 6
all 4376
imp 4377 6
imp 4378 6
all 4379
imp 4380 6
imp 4381 6
all 4382
imp 4383 6
imp 4338 4384
imp 4385 6
imp 4333 4386
imp 4387 6
imp 4388 445
imp 4389 6
imp 4390 6
imp 4328 4391
imp 4392 6
imp 4393 6
all 4394
imp 4395 6
imp 4396 6
all 4397
imp 4398 6
imp 4399 1925
imp 4313 4400
imp 4272 4401
imp 4138 4402
imp 4133 4403
= 1857 317
imp 4405 6
all 4406
imp 4407 6
= 317 283
imp 4409 6
all 4410
imp 4411 6
imp 4412 6
= 304 628
imp 4414 6
all 4415
imp 4416 6
+ 633 302
= 20 4418
imp 4419 6
all 4420
imp 4421 6
imp 4422 6
imp 4417 4423
imp 4424 6
= 304 319
imp 4426 6
all 4427
imp 4428 6
imp 4429 82
+ 319 2
= 4431 302
imp 4432 6
all 4433
imp 4434 6
+ 827 58
= 4436 317
= 3 1254
imp 4438 6
all 4439
imp 4440 6
+ 1259 0
= 20 4442
imp 4443 6
all 4444
imp 4445 6
imp 4446 6
imp 4441 4447
imp 4448 6
imp 4449 6
imp 1251 4450
imp 4451 6
imp 4452 6
imp 106 4453
imp 4454 6
imp 4455 6
all 4456
imp 4457 6
imp 4458 6
all 4459
imp 4460 6
imp 4461 258
imp 4462 6
imp 4463 6
imp 354 4464
imp 4465 6
imp 4466 6
imp 4437 4467
imp 4468 6
imp 4469 6
all 4470
imp 4471 6
imp 4472 6
all 4473
imp 4474 6
imp 4475 6
all 4476
imp 4477 6
imp 4478 6
all 4479
imp 4480 6
imp 4435 4481
imp 4482 6
imp 4430 4483
imp 4484 6
imp 4485 416
imp 4486 6
imp 4487 6
imp 807 4488
imp 4489 6
imp 4490 6
all 4491
imp 4492 6
imp 4493 6
all 4494
imp 4495 6
* 327 827
s 4497
= 50 4498
imp 4499 6
all 4500
imp 4501 6
* 2 4498
+ 4503 13
= 91 4504
imp 4505 6
all 4506
imp 4507 6
imp 4508 6
imp 4502 4509
imp 4510 6
imp 4511 445
imp 4512 6
imp 4513 6
imp 4496 4514
imp 4515 6
imp 4516 6
all 4517
imp 4518 6
imp 4519 6
all 4520
imp 4521 6
imp 4522 476
imp 4523 6
imp 4524 6
imp 74 4525
imp 4526 6
imp 4527 6
all 4528
imp 4529 6
imp 4530 6
all 4531
imp 4532 6
imp 730 4533
all 4534
imp 4535 6
imp 4425 4536
imp 4537 6
imp 4538 6
imp 29 4539
imp 4540 6
imp 4541 6
all 4542
imp 4543 6
imp 4544 6
all 4545
imp 4546 6
imp 984 4488
imp 4548 6
imp 4549 6
all 4550
imp 4551 6
imp 4552 6
all 4553
imp 4554 6
imp 4555 4514
imp 4556 6
imp 4557 6
all 4558
imp 4559 6
imp 4560 6
all 4561
imp 4562 6
imp 4563 476
imp 4564 6
imp 4565 6
imp 74 4566
imp 4567 6
imp 4568 6
all 4569
imp 4570 6
imp 4571 6
all 4572
imp 4573 6
imp 730 4574
all 4575
imp 4576 6
imp 641 4577
imp 4578 6
imp 4579 6
imp 29 4580
imp 4581 6
imp 4582 6
all 4583
imp 4584 6
imp 4585 6
all 4586
imp 4587 6
* 33 305
s 4589
= 57 4590
imp 4591 6
all 4592
imp 4593 6
* 2 4590
+ 4595 20
= 186 4596
imp 4597 6
all 4598
imp 4599 6
imp 4600 6
imp 4594 4601
imp 4602 6
= 1066 32
imp 4604 6
all 4605
imp 4606 6
imp 4607 82
= 84 625
imp 4609 6
all 4610
imp 4611 6
= 90 319
imp 1102 261
imp 4614 6
imp 4615 6
imp 4613 4616
imp 4617 6
imp 4618 6
all 4619
imp 4620 6
imp 4621 6
all 4622
imp 4623 6
imp 4624 6
all 4625
imp 4626 6
imp 4627 6
all 4628
imp 4629 6
imp 4612 4630
imp 4631 6
imp 4608 4632
imp 4633 6
imp 4634 445
imp 4635 6
imp 4636 6
imp 4603 4637
imp 4638 6
imp 4639 6
all 4640
imp 4641 6
imp 4642 6
all 4643
imp 4644 6
imp 4645 2304
imp 4588 4646
imp 4547 4647
imp 4413 4648
imp 4408 4649
all 4650
= 304 89
imp 4652 6
all 4653
imp 4654 6
= 89 283
imp 4656 6
all 4657
imp 4658 6
imp 4659 6
= 304 75
imp 4661 6
all 4662
imp 4663 6
imp 4664 82
+ 75 2
= 4666 302
imp 4667 6
all 4668
imp 4669 6
+ 91 58
= 4671 317
= 3 153
imp 4673 6
all 4674
imp 4675 6
+ 158 0
= 20 4677
imp 4678 6
all 4679
imp 4680 6
imp 4681 6
imp 4676 4682
imp 4683 6
imp 4684 6
imp 149 4685
imp 4686 6
imp 4687 6
imp 106 4688
imp 4689 6
imp 4690 6
all 4691
imp 4692 6
imp 4693 6
all 4694
imp 4695 6
imp 4696 258
imp 4697 6
imp 4698 6
imp 354 4699
imp 4700 6
imp 4701 6
imp 4672 4702
imp 4703 6
imp 4704 6
all 4705
imp 4706 6
imp 4707 6
all 4708
imp 4709 6
imp 4710 6
all 4711
imp 4712 6
imp 4713 6
all 4714
imp 4715 6
imp 4670 4716
imp 4717 6
imp 4665 4718
imp 4719 6
imp 4720 416
imp 4721 6
imp 4722 6
imp 2029 4723
imp 4724 6
imp 4725 6
all 4726
imp 4727 6
imp 4728 6
all 4729
imp 4730 6
* 187 91
s 4732
= 50 4733
imp 4734 6
all 4735
imp 4736 6
* 2 4733
+ 4738 13
= 731 4739
imp 4740 6
all 4741
imp 4742 6
imp 4743 6
imp 4737 4744
imp 4745 6
imp 4746 445
imp 4747 6
imp 4748 6
imp 4731 4749
imp 4750 6
imp 4751 6
all 4752
imp 4753 6
imp 4754 6
all 4755
imp 4756 6
imp 4757 476
imp 4758 6
imp 4759 6
imp 74 4760
imp 4761 6
imp 4762 6
all 4763
imp 4764 6
imp 4765 6
all 4766
imp 4767 6
imp 1956 4768
all 4769
imp 4770 6
imp 342 4771
imp 4772 6
imp 4773 6
imp 29 4774
imp 4775 6
imp 4776 6
all 4777
imp 4778 6
imp 4779 6
all 4780
imp 4781 6
imp 2118 4723
imp 4783 6
imp 4784 6
all 4785
imp 4786 6
imp 4787 6
all 4788
imp 4789 6
imp 4790 4749
imp 4791 6
imp 4792 6
all 4793
imp 4794 6
imp 4795 6
all 4796
imp 4797 6
imp 4798 476
imp 4799 6
imp 4800 6
imp 74 4801
imp 4802 6
imp 4803 6
all 4804
imp 4805 6
imp 4806 6
all 4807
imp 4808 6
imp 1956 4809
all 4810
imp 4811 6
imp 4352 4812
imp 4813 6
imp 4814 6
imp 29 4815
imp 4816 6
imp 4817 6
all 4818
imp 4819 6
imp 4820 6
all 4821
imp 4822 6
* 2309 186
s 4824
= 57 4825
imp 4826 6
all 4827
imp 4828 6
* 2 4825
+ 4830 20
= 319 4831
imp 4832 6
all 4833
imp 4834 6
imp 4835 6
imp 4829 4836
imp 4837 6
= 2212 51
imp 4839 6
all 4840
imp 4841 6
imp 4842 82
+ 51 2
= 4844 305
imp 4845 6
all 4846
imp 4847 6
+ 625 58
= 4849 75
= 57 1526
imp 4851 6
all 4852
imp 4853 6
imp 4854 146
all 4855
all 4856
= 3 3209
imp 4858 6
all 4859
imp 4860 6
+ 3214 0
= 20 4862
imp 4863 6
all 4864
imp 4865 6
imp 4866 6
imp 4861 4867
imp 4868 6
imp 4869 6
imp 4857 4870
imp 4871 6
imp 4872 6
imp 106 4873
imp 4874 6
imp 4875 6
all 4876
imp 4877 6
imp 4878 6
all 4879
imp 4880 6
imp 4881 258
imp 4882 6
imp 4883 6
imp 2246 4884
imp 4885 6
imp 4886 6
imp 4850 4887
imp 4888 6
imp 4889 6
all 4890
imp 4891 6
imp 4892 6
all 4893
imp 4894 6
imp 4895 6
all 4896
imp 4897 6
imp 4898 6
all 4899
imp 4900 6
imp 4848 4901
imp 4902 6
imp 4843 4903
imp 4904 6
imp 4905 445
imp 4906 6
imp 4907 6
imp 4838 4908
imp 4909 6
imp 4910 6
all 4911
imp 4912 6
imp 4913 6
all 4914
imp 4915 6
imp 4916 690
imp 4823 4917
imp 4782 4918
imp 4660 4919
imp 4655 4920
all 4921
all 4922
= 3 625
imp 4924 6
all 4925
imp 4926 6
= 625 283
imp 4928 6
all 4929
imp 4930 6
imp 4931 6
imp 2417 419
imp 4933 6
imp 4934 6
all 4935
imp 4936 6
imp 4937 6
all 4938
imp 4939 6
* 428 731
s 4941
= 50 4942
imp 4943 6
all 4944
imp 4945 6
* 2 4942
+ 4947 13
= 355 4948
imp 4949 6
all 4950
imp 4951 6
imp 4952 6
imp 4946 4953
imp 4954 6
imp 4955 445
imp 4956 6
imp 4957 6
imp 4940 4958
imp 4959 6
imp 4960 6
all 4961
imp 4962 6
imp 4963 6
all 4964
imp 4965 6
imp 4966 476
imp 4967 6
imp 4968 6
imp 74 4969
imp 4970 6
imp 4971 6
all 4972
imp 4973 6
imp 4974 6
all 4975
imp 4976 6
imp 2344 4977
all 4978
imp 4979 6
imp 605 4980
imp 4981 6
imp 4982 6
imp 29 4983
imp 4984 6
imp 4985 6
all 4986
imp 4987 6
imp 4988 6
all 4989
imp 4990 6
imp 2518 419
imp 4992 6
imp 4993 6
all 4994
imp 4995 6
imp 4996 6
all 4997
imp 4998 6
imp 4999 4958
imp 5000 6
imp 5001 6
all 5002
imp 5003 6
imp 5004 6
all 5005
imp 5006 6
imp 5007 476
imp 5008 6
imp 5009 6
imp 74 5010
imp 5011 6
imp 5012 6
all 5013
imp 5014 6
imp 5015 6
all 5016
imp 5017 6
imp 2344 5018
all 5019
imp 5020 6
imp 202 5021
imp 5022 6
imp 5023 6
imp 29 5024
imp 5025 6
imp 5026 6
all 5027
imp 5028 6
imp 5029 6
all 5030
imp 5031 6
* 224 319
s 5033
= 57 5034
imp 5035 6
all 5036
imp 5037 6
* 2 5034
+ 5039 20
= 75 5040
imp 5041 6
all 5042
imp 5043 6
imp 5044 6
imp 5038 5045
imp 5046 6
= 2612 223
imp 5048 6
all 5049
imp 5050 6
imp 5051 82
= 587 186
imp 5053 6
all 5054
imp 5055 6
= 592 1526
imp 2656 656
imp 5058 6
imp 5059 6
imp 5057 5060
imp 5061 6
imp 5062 6
all 5063
imp 5064 6
imp 5065 6
all 5066
imp 5067 6
imp 5068 6
all 5069
imp 5070 6
imp 5071 6
all 5072
imp 5073 6
imp 5056 5074
imp 5075 6
imp 5052 5076
imp 5077 6
imp 5078 445
imp 5079 6
imp 5080 6
imp 5047 5081
imp 5082 6
imp 5083 6
all 5084
imp 5085 6
imp 5086 6
all 5087
imp 5088 6
imp 5089 690
imp 5032 5090
imp 4991 5091
imp 4932 5092
imp 4927 5093
all 5094
all 5095
all 5096
* 428 355
s 5098
= 50 5099
imp 5100 6
all 5101
imp 5102 6
* 2 5099
+ 5104 13
= 150 5105
imp 5106 6
all 5107
imp 5108 6
imp 5109 6
imp 5103 5110
imp 5111 6
imp 5112 445
imp 5113 6
imp 5114 6
imp 1313 5115
imp 5116 6
imp 5117 6
all 5118
imp 5119 6
imp 5120 6
all 5121
imp 5122 6
imp 5123 476
imp 5124 6
imp 5125 6
imp 74 5126
imp 5127 6
imp 5128 6
all 5129
imp 5130 6
imp 5131 6
all 5132
imp 5133 6
imp 1232 5134
all 5135
imp 5136 6
imp 1228 5137
imp 5138 6
imp 5139 6
imp 29 5140
imp 5141 6
imp 5142 6
all 5143
imp 5144 6
imp 5145 6
all 5146
imp 5147 6
imp 1389 5115
imp 5149 6
imp 5150 6
all 5151
imp 5152 6
imp 5153 6
all 5154
imp 5155 6
imp 5156 476
imp 5157 6
imp 5158 6
imp 74 5159
imp 5160 6
imp 5161 6
all 5162
imp 5163 6
imp 5164 6
all 5165
imp 5166 6
imp 1232 5167
all 5168
imp 5169 6
imp 1376 5170
imp 5171 6
imp 5172 6
imp 29 5173
imp 5174 6
imp 5175 6
all 5176
imp 5177 6
imp 5178 6
all 5179
imp 5180 6
* 224 75
s 5182
= 57 5183
imp 5184 6
all 5185
imp 5186 6
* 2 5183
+ 5188 20
= 1526 5189
imp 5190 6
all 5191
imp 5192 6
imp 5193 6
imp 5187 5194
imp 5195 6
imp 5196 1471
imp 5197 6
imp 5198 6
all 5199
imp 5200 6
imp 5201 6
all 5202
imp 5203 6
imp 5204 690
imp 5181 5205
imp 5148 5206
imp 1213 5207
imp 9 5208
all 5209
all 5210
all 5211
all 5212
= 743 1321
imp 5214 6
all 5215
imp 5216 6
imp 5217 6
imp 1319 5218
imp 5219 6
imp 5220 445
imp 5221 6
imp 5222 6
imp 1313 5223
imp 5224 6
imp 5225 6
all 5226
imp 5227 6
imp 5228 6
all 5229
imp 5230 6
imp 5231 476
imp 5232 6
imp 5233 6
imp 74 5234
imp 5235 6
imp 5236 6
all 5237
imp 5238 6
imp 5239 6
all 5240
imp 5241 6
imp 1232 5242
all 5243
imp 5244 6
imp 1228 5245
imp 5246 6
imp 5247 6
imp 29 5248
imp 5249 6
imp 5250 6
all 5251
imp 5252 6
imp 5253 6
all 5254
imp 5255 6
imp 1389 5223
imp 5257 6
imp 5258 6
all 5259
imp 5260 6
imp 5261 6
all 5262
imp 5263 6
imp 5264 476
imp 5265 6
imp 5266 6
imp 74 5267
imp 5268 6
imp 5269 6
all 5270
imp 5271 6
imp 5272 6
all 5273
imp 5274 6
imp 1232 5275
all 5276
imp 5277 6
imp 1376 5278
imp 5279 6
imp 5280 6
imp 29 5281
imp 5282 6
imp 5283 6
all 5284
imp 5285 6
imp 5286 6
all 5287
imp 5288 6
= 827 1430
imp 5290 6
all 5291
imp 5292 6
imp 5293 6
imp 1428 5294
imp 5295 6
imp 5296 1471
imp 5297 6
imp 5298 6
all 5299
imp 5300 6
imp 5301 6
all 5302
imp 5303 6
imp 5304 690
imp 5289 5305
imp 5256 5306
imp 1213 5307
imp 9 5308
all 5309
all 5310
all 5311
all 5312
all 5313
mp 1491 4124 4124
spec 1490 51 5315
spec 5314 32 5316
spec 5213 302 5317
spec 5097 58 5318
spec 4923 20 5319
spec 4651 13 5320
spec 4404 2 5321
mp 2722 5322 4124
mp 290 5323 4124
mp 2872 5324 4124
mp 2930 5325 4124
mp 3022 5326 4124
intro 5327
intro 5328
intro 5329
intro 5330
gen 5331
gen 5332
gen 5333
gen 5334
mp 3030 4129 5335
spec 2718 20 5336
spec 2308 13 5337
spec 1928 2 5338
mp 1856 5339 4124
mp 1785 5340 4124
mp 1611 5341 4124
intro 5342
intro 5343
intro 5344
intro 5345
gen 5346
gen 5347
gen 5348
gen 5349
gen 5350
gen 5351
intro 5352
intro 5353
intro 5354
intro 4124
mp 1492 5355 5356
intro 5357
mp 1208 5358 5356"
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
