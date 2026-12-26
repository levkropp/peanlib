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
all 1206"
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
v n18
s 372
+ 373 1
v n8
= 374 375
imp 376 76
all 377
imp 378 76
imp 379 161
+ 375 1
= 381 372
imp 382 76
all 383
imp 384 76
v n11
+ 386 99
v n21
= 387 388
s 316
+ 390 1
= 391 319
imp 392 76
all 393
imp 394 76
+ 324 316
= 17 396
imp 397 76
all 398
imp 399 76
imp 400 76
imp 395 401
imp 402 76
v n26
= 147 404
imp 405 76
all 406
imp 407 76
* 146 5
s 409
+ 410 1
s 146
* 412 99
s 413
= 411 414
imp 415 76
all 416
imp 417 76
* 1 414
+ 419 409
= 114 420
imp 421 76
all 422
imp 423 76
imp 424 76
imp 418 425
imp 426 76
imp 267 427
imp 408 428
all 429
all 430
+ 201 1
v n24
s 433
* 434 5
s 435
= 432 436
imp 437 76
all 438
imp 439 76
* 1 436
+ 441 200
= 17 442
imp 443 76
all 444
imp 445 76
imp 446 76
imp 440 447
imp 448 76
imp 449 76
imp 431 450
imp 451 76
imp 452 76
imp 403 453
imp 454 76
imp 455 76
all 456
imp 457 76
imp 458 76
all 459
imp 460 76
v n16
= 147 462
imp 463 76
all 464
imp 465 76
imp 466 428
all 467
all 468
v n14
s 470
* 471 5
s 472
= 199 473
imp 474 76
all 475
imp 476 76
* 1 473
+ 478 114
= 17 479
imp 480 76
all 481
imp 482 76
imp 483 76
imp 477 484
imp 485 76
imp 486 76
imp 469 487
imp 488 76
imp 489 76
imp 403 490
imp 491 76
imp 492 76
all 493
imp 494 76
imp 495 76
all 496
imp 497 76
= 147 375
imp 499 76
all 500
imp 501 76
imp 502 428
all 503
all 504
v n6
s 506
* 507 5
s 508
= 333 509
imp 510 76
all 511
imp 512 76
* 1 509
+ 514 99
= 17 515
imp 516 76
all 517
imp 518 76
imp 519 76
imp 513 520
imp 521 76
imp 522 76
imp 505 523
imp 524 76
imp 525 76
imp 403 526
imp 527 76
imp 528 76
all 529
imp 530 76
imp 531 76
all 532
imp 533 76
* 52 114
= 535 17
imp 536 76
imp 534 537
imp 538 76
imp 539 76
imp 498 540
imp 541 76
imp 542 76
imp 461 543
imp 544 76
imp 545 76
imp 389 546
imp 547 76
imp 548 76
all 549
imp 550 76
imp 551 76
all 552
imp 553 76
imp 554 76
all 555
imp 556 76
imp 557 76
all 558
imp 559 76
imp 385 560
imp 561 76
imp 380 562
imp 563 76
+ 1 1
= 375 565
imp 566 76
all 567
imp 568 76
= 17 1
imp 569 570
imp 569 76
= 17 0
imp 572 573
imp 574 76
imp 571 575
imp 576 76
imp 577 76
imp 564 578
imp 579 76
imp 580 76
all 581
imp 582 76
v n7
s 584
+ 585 1
v n12
= 586 587
imp 588 76
all 589
imp 590 76
imp 591 161
+ 587 1
= 593 584
imp 594 76
all 595
imp 596 76
v n15
+ 598 99
= 599 367
= 147 598
imp 601 76
all 602
imp 603 76
imp 604 428
all 605
all 606
v n13
s 608
* 609 5
s 610
= 432 611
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
imp 607 625
imp 626 76
imp 627 76
imp 403 628
imp 629 76
imp 630 76
all 631
imp 632 76
imp 633 76
all 634
imp 635 76
v n20
= 147 637
imp 638 76
all 639
imp 640 76
imp 641 428
all 642
all 643
* 373 5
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
imp 403 663
imp 664 76
imp 665 76
all 666
imp 667 76
imp 668 76
all 669
imp 670 76
imp 671 540
imp 672 76
imp 673 76
imp 636 674
imp 675 76
imp 676 76
imp 600 677
imp 678 76
imp 679 76
all 680
imp 681 76
imp 682 76
all 683
imp 684 76
imp 685 76
all 686
imp 687 76
imp 688 76
all 689
imp 690 76
imp 597 691
imp 692 76
imp 592 693
imp 694 76
= 99 52
imp 696 76
imp 695 697
imp 698 76
imp 699 76
imp 583 700
imp 701 76
imp 702 76
all 703
imp 704 76
imp 705 76
all 706
imp 707 76
s 367
* 709 462
s 710
= 7 711
imp 712 76
all 713
imp 714 76
v n17
* 1 711
+ 717 5
= 716 718
imp 719 76
all 720
imp 721 76
imp 722 76
imp 715 723
imp 724 76
= 17 52
imp 726 76
imp 725 727
imp 728 76
imp 729 76
imp 708 730
imp 731 76
imp 732 76
all 733
imp 734 76
imp 735 76
all 736
imp 737 76
s 18
+ 739 1
s 221
* 741 114
s 742
= 740 743
imp 744 76
all 745
imp 746 76
* 1 743
+ 748 18
= 200 749
imp 750 76
all 751
imp 752 76
imp 753 76
imp 747 754
imp 755 76
imp 756 76
imp 738 757
imp 758 76
imp 759 76
imp 296 760
imp 761 76
imp 762 76
all 763
imp 764 76
imp 765 76
all 766
imp 767 76
imp 371 768
all 769
imp 770 76
imp 366 771
imp 772 76
imp 773 76
imp 332 774
imp 775 76
imp 776 76
all 777
imp 778 76
imp 779 76
all 780
imp 781 76
imp 782 757
imp 783 76
imp 784 76
imp 296 785
imp 786 76
imp 787 76
all 788
imp 789 76
imp 790 76
all 791
imp 792 76
imp 349 793
all 794
imp 795 76
imp 345 796
imp 797 76
imp 798 76
imp 332 799
imp 800 76
imp 801 76
all 802
imp 803 76
imp 804 76
all 805
imp 806 76
imp 807 161
all 808
all 809
all 810
all 811
all 812
imp 572 570
imp 569 573
imp 815 76
imp 814 816
imp 817 76
imp 818 76
imp 564 819
imp 820 76
imp 821 76
all 822
imp 823 76
imp 824 700
imp 825 76
imp 826 76
all 827
imp 828 76
imp 829 76
all 830
imp 831 76
imp 832 730
imp 833 76
imp 834 76
all 835
imp 836 76
imp 837 76
all 838
imp 839 76
imp 840 757
imp 841 76
imp 842 76
imp 296 843
imp 844 76
imp 845 76
all 846
imp 847 76
imp 848 76
all 849
imp 850 76
imp 371 851
all 852
imp 853 76
imp 366 854
imp 855 76
imp 856 76
imp 332 857
imp 858 76
imp 859 76
all 860
imp 861 76
imp 862 76
all 863
imp 864 76
imp 865 757
imp 866 76
imp 867 76
imp 296 868
imp 869 76
imp 870 76
all 871
imp 872 76
imp 873 76
all 874
imp 875 76
imp 349 876
all 877
imp 878 76
imp 345 879
imp 880 76
imp 881 76
imp 332 882
imp 883 76
imp 884 76
all 885
imp 886 76
imp 887 76
all 888
imp 889 76
imp 890 161
all 891
all 892
all 893
all 894
all 895
* 201 367
s 897
= 147 898
imp 899 76
all 900
imp 901 76
* 1 898
+ 903 17
= 386 904
imp 905 76
all 906
imp 907 76
imp 908 76
imp 902 909
imp 910 76
+ 351 1
= 912 200
imp 913 76
all 914
imp 915 76
imp 916 161
+ 200 1
= 918 350
imp 919 76
all 920
imp 921 76
+ 375 99
= 923 587
= 147 716
imp 925 76
all 926
imp 927 76
imp 928 428
all 929
all 930
s 598
* 932 5
s 933
= 432 934
imp 935 76
all 936
imp 937 76
* 1 934
+ 939 200
= 17 940
imp 941 76
all 942
imp 943 76
imp 944 76
imp 938 945
imp 946 76
imp 947 76
imp 931 948
imp 949 76
imp 950 76
imp 403 951
imp 952 76
imp 953 76
all 954
imp 955 76
imp 956 76
all 957
imp 958 76
= 147 608
imp 960 76
all 961
imp 962 76
imp 963 428
all 964
all 965
s 386
* 967 5
s 968
= 199 969
imp 970 76
all 971
imp 972 76
* 1 969
+ 974 114
= 17 975
imp 976 76
all 977
imp 978 76
imp 979 76
imp 973 980
imp 981 76
imp 982 76
imp 966 983
imp 984 76
imp 985 76
imp 403 986
imp 987 76
imp 988 76
all 989
imp 990 76
imp 991 76
all 992
imp 993 76
imp 994 540
imp 995 76
imp 996 76
imp 959 997
imp 998 76
imp 999 76
imp 924 1000
imp 1001 76
imp 1002 76
all 1003
imp 1004 76
imp 1005 76
all 1006
imp 1007 76
imp 1008 76
all 1009
imp 1010 76
imp 1011 76
all 1012
imp 1013 76
imp 922 1014
imp 1015 76
imp 917 1016
imp 1017 76
imp 1018 727
imp 1019 76
imp 1020 76
imp 911 1021
imp 1022 76
imp 1023 76
all 1024
imp 1025 76
imp 1026 76
all 1027
imp 1028 76
imp 1029 757
imp 1030 76
imp 1031 76
imp 296 1032
imp 1033 76
imp 1034 76
all 1035
imp 1036 76
imp 1037 76
all 1038
imp 1039 76
imp 349 1040
all 1041
imp 1042 76
imp 345 1043
imp 1044 76
imp 1045 76
imp 332 1046
imp 1047 76
imp 1048 76
all 1049
imp 1050 76
imp 1051 76
all 1052
imp 1053 76
imp 1054 161
all 1055
all 1056
all 1057
all 1058
s 198
* 1060 5
s 1061
= 333 1062
imp 1063 76
all 1064
imp 1065 76
* 1 1062
+ 1067 99
= 17 1068
imp 1069 76
all 1070
imp 1071 76
imp 1072 76
imp 1066 1073
imp 1074 76
= 7 201
imp 1076 76
all 1077
imp 1078 76
* 709 5
s 1080
= 333 1081
imp 1082 76
all 1083
imp 1084 76
* 1 1081
+ 1086 99
= 17 1087
imp 1088 76
all 1089
imp 1090 76
imp 1091 76
imp 1085 1092
imp 1093 76
= 7 386
imp 1095 76
all 1096
imp 1097 76
v n19
s 1099
+ 1100 1
= 1101 375
imp 1102 76
all 1103
imp 1104 76
imp 1105 161
= 381 1099
imp 1107 76
all 1108
imp 1109 76
v n22
= 387 1111
v n27
= 147 1113
imp 1114 76
all 1115
imp 1116 76
imp 1117 428
all 1118
all 1119
v n25
s 1121
* 1122 5
s 1123
= 432 1124
imp 1125 76
all 1126
imp 1127 76
* 1 1124
+ 1129 200
= 17 1130
imp 1131 76
all 1132
imp 1133 76
imp 1134 76
imp 1128 1135
imp 1136 76
imp 1137 76
imp 1120 1138
imp 1139 76
imp 1140 76
imp 403 1141
imp 1142 76
imp 1143 76
all 1144
imp 1145 76
imp 1146 76
all 1147
imp 1148 76
imp 1149 543
imp 1150 76
imp 1151 76
imp 1112 1152
imp 1153 76
imp 1154 76
all 1155
imp 1156 76
imp 1157 76
all 1158
imp 1159 76
imp 1160 76
all 1161
imp 1162 76
imp 1163 76
all 1164
imp 1165 76
imp 1110 1166
imp 1167 76
imp 1106 1168
imp 1169 76
imp 1170 578
imp 1171 76
imp 1172 76
all 1173
imp 1174 76
imp 1175 700
imp 1176 76
imp 1177 76
all 1178
imp 1179 76
imp 1180 76
all 1181
imp 1182 76
* 709 716
s 1184
= 7 1185
imp 1186 76
all 1187
imp 1188 76
* 1 1185
+ 1190 5
= 372 1191
imp 1192 76
all 1193
imp 1194 76
imp 1195 76
imp 1189 1196
imp 1197 76
imp 1198 727
imp 1199 76
imp 1200 76
imp 1183 1201
imp 1202 76
imp 1203 76
all 1204
imp 1205 76
imp 1206 76
all 1207
imp 1208 76
imp 1209 757
imp 1210 76
imp 1211 76
imp 296 1212
imp 1213 76
imp 1214 76
all 1215
imp 1216 76
imp 1217 76
all 1218
imp 1219 76
imp 1098 1220
all 1221
imp 1222 76
imp 1094 1223
imp 1224 76
imp 1225 76
imp 332 1226
imp 1227 76
imp 1228 76
all 1229
imp 1230 76
imp 1231 76
all 1232
imp 1233 76
imp 1234 757
imp 1235 76
imp 1236 76
imp 296 1237
imp 1238 76
imp 1239 76
all 1240
imp 1241 76
imp 1242 76
all 1243
imp 1244 76
imp 1079 1245
all 1246
imp 1247 76
imp 1075 1248
imp 1249 76
imp 1250 76
imp 332 1251
imp 1252 76
imp 1253 76
all 1254
imp 1255 76
imp 1256 76
all 1257
imp 1258 76
= 199 509
imp 1260 76
all 1261
imp 1262 76
+ 514 114
= 17 1264
imp 1265 76
all 1266
imp 1267 76
imp 1268 76
imp 1263 1269
imp 1270 76
= 7 584
imp 1272 76
all 1273
imp 1274 76
s 587
* 1276 5
s 1277
= 333 1278
imp 1279 76
all 1280
imp 1281 76
* 1 1278
+ 1283 99
= 17 1284
imp 1285 76
all 1286
imp 1287 76
imp 1288 76
imp 1282 1289
imp 1290 76
= 7 608
imp 1292 76
all 1293
imp 1294 76
s 388
+ 1296 1
= 1297 375
imp 1298 76
all 1299
imp 1300 76
imp 1301 161
= 381 388
imp 1303 76
all 1304
imp 1305 76
= 387 433
v n29
= 147 1308
imp 1309 76
all 1310
imp 1311 76
imp 1312 428
all 1313
all 1314
s 1113
* 1316 5
s 1317
= 432 1318
imp 1319 76
all 1320
imp 1321 76
* 1 1318
+ 1323 200
= 17 1324
imp 1325 76
all 1326
imp 1327 76
imp 1328 76
imp 1322 1329
imp 1330 76
imp 1331 76
imp 1315 1332
imp 1333 76
imp 1334 76
imp 403 1335
imp 1336 76
imp 1337 76
all 1338
imp 1339 76
imp 1340 76
all 1341
imp 1342 76
imp 1343 543
imp 1344 76
imp 1345 76
imp 1307 1346
imp 1347 76
imp 1348 76
all 1349
imp 1350 76
imp 1351 76
all 1352
imp 1353 76
imp 1354 76
all 1355
imp 1356 76
imp 1357 76
all 1358
imp 1359 76
imp 1306 1360
imp 1361 76
imp 1302 1362
imp 1363 76
imp 1364 578
imp 1365 76
imp 1366 76
all 1367
imp 1368 76
imp 1369 700
imp 1370 76
imp 1371 76
all 1372
imp 1373 76
imp 1374 76
all 1375
imp 1376 76
* 709 1099
s 1378
= 7 1379
imp 1380 76
all 1381
imp 1382 76
* 1 1379
+ 1384 5
= 637 1385
imp 1386 76
all 1387
imp 1388 76
imp 1389 76
imp 1383 1390
imp 1391 76
imp 1392 727
imp 1393 76
imp 1394 76
imp 1377 1395
imp 1396 76
imp 1397 76
all 1398
imp 1399 76
imp 1400 76
all 1401
imp 1402 76
imp 1403 757
imp 1404 76
imp 1405 76
imp 296 1406
imp 1407 76
imp 1408 76
all 1409
imp 1410 76
imp 1411 76
all 1412
imp 1413 76
imp 1295 1414
all 1415
imp 1416 76
imp 1291 1417
imp 1418 76
imp 1419 76
imp 332 1420
imp 1421 76
imp 1422 76
all 1423
imp 1424 76
imp 1425 76
all 1426
imp 1427 76
imp 1428 757
imp 1429 76
imp 1430 76
imp 296 1431
imp 1432 76
imp 1433 76
all 1434
imp 1435 76
imp 1436 76
all 1437
imp 1438 76
imp 1275 1439
all 1440
imp 1441 76
imp 1271 1442
imp 1443 76
imp 1444 76
imp 332 1445
imp 1446 76
imp 1447 76
all 1448
imp 1449 76
imp 1450 76
all 1451
imp 1452 76
* 585 5
s 1454
= 333 1455
imp 1456 76
all 1457
imp 1458 76
* 1 1455
+ 1460 99
= 17 1461
imp 1462 76
all 1463
imp 1464 76
imp 1465 76
imp 1459 1466
imp 1467 76
= 7 375
imp 1469 76
all 1470
imp 1471 76
s 462
+ 1473 1
= 1474 375
imp 1475 76
all 1476
imp 1477 76
imp 1478 161
= 381 462
imp 1480 76
all 1481
imp 1482 76
= 387 1099
= 147 433
imp 1485 76
all 1486
imp 1487 76
imp 1488 428
all 1489
all 1490
s 1111
* 1492 5
s 1493
= 432 1494
imp 1495 76
all 1496
imp 1497 76
* 1 1494
+ 1499 200
= 17 1500
imp 1501 76
all 1502
imp 1503 76
imp 1504 76
imp 1498 1505
imp 1506 76
imp 1507 76
imp 1491 1508
imp 1509 76
imp 1510 76
imp 403 1511
imp 1512 76
imp 1513 76
all 1514
imp 1515 76
imp 1516 76
all 1517
imp 1518 76
imp 1519 543
imp 1520 76
imp 1521 76
imp 1484 1522
imp 1523 76
imp 1524 76
all 1525
imp 1526 76
imp 1527 76
all 1528
imp 1529 76
imp 1530 76
all 1531
imp 1532 76
imp 1533 76
all 1534
imp 1535 76
imp 1483 1536
imp 1537 76
imp 1479 1538
imp 1539 76
imp 1540 578
imp 1541 76
imp 1542 76
all 1543
imp 1544 76
= 586 608
imp 1546 76
all 1547
imp 1548 76
imp 1549 161
+ 608 1
= 1551 584
imp 1552 76
all 1553
imp 1554 76
+ 462 99
= 1556 367
= 147 388
imp 1558 76
all 1559
imp 1560 76
imp 1561 428
all 1562
all 1563
* 1100 5
s 1565
= 199 1566
imp 1567 76
all 1568
imp 1569 76
* 1 1566
+ 1571 114
= 17 1572
imp 1573 76
all 1574
imp 1575 76
imp 1576 76
imp 1570 1577
imp 1578 76
imp 1579 76
imp 1564 1580
imp 1581 76
imp 1582 76
imp 403 1583
imp 1584 76
imp 1585 76
all 1586
imp 1587 76
imp 1588 76
all 1589
imp 1590 76
imp 1591 540
imp 1592 76
imp 1593 76
imp 636 1594
imp 1595 76
imp 1596 76
imp 1557 1597
imp 1598 76
imp 1599 76
all 1600
imp 1601 76
imp 1602 76
all 1603
imp 1604 76
imp 1605 76
all 1606
imp 1607 76
imp 1608 76
all 1609
imp 1610 76
imp 1555 1611
imp 1612 76
imp 1550 1613
imp 1614 76
imp 1615 697
imp 1616 76
imp 1617 76
imp 1545 1618
imp 1619 76
imp 1620 76
all 1621
imp 1622 76
imp 1623 76
all 1624
imp 1625 76
* 967 470
s 1627
= 7 1628
imp 1629 76
all 1630
imp 1631 76
* 1 1628
+ 1633 5
= 598 1634
imp 1635 76
all 1636
imp 1637 76
imp 1638 76
imp 1632 1639
imp 1640 76
imp 1641 727
imp 1642 76
imp 1643 76
imp 1626 1644
imp 1645 76
imp 1646 76
all 1647
imp 1648 76
imp 1649 76
all 1650
imp 1651 76
imp 1652 757
imp 1653 76
imp 1654 76
imp 296 1655
imp 1656 76
imp 1657 76
all 1658
imp 1659 76
imp 1660 76
all 1661
imp 1662 76
imp 1472 1663
all 1664
imp 1665 76
imp 1468 1666
imp 1667 76
imp 1668 76
imp 332 1669
imp 1670 76
imp 1671 76
all 1672
imp 1673 76
imp 1674 76
all 1675
imp 1676 76
= 17 8
imp 1678 76
imp 1677 1679
imp 1680 76
imp 1681 76
imp 1453 1682
imp 1683 76
imp 1684 76
all 1685
imp 1686 76
imp 1687 76
all 1688
imp 1689 76
imp 1259 1690
all 1691
all 1692
all 1693
all 1694
all 1695
all 1696
imp 1170 819
imp 1698 76
imp 1699 76
all 1700
imp 1701 76
imp 1702 700
imp 1703 76
imp 1704 76
all 1705
imp 1706 76
imp 1707 76
all 1708
imp 1709 76
imp 1710 1201
imp 1711 76
imp 1712 76
all 1713
imp 1714 76
imp 1715 76
all 1716
imp 1717 76
imp 1718 757
imp 1719 76
imp 1720 76
imp 296 1721
imp 1722 76
imp 1723 76
all 1724
imp 1725 76
imp 1726 76
all 1727
imp 1728 76
imp 1098 1729
all 1730
imp 1731 76
imp 1094 1732
imp 1733 76
imp 1734 76
imp 332 1735
imp 1736 76
imp 1737 76
all 1738
imp 1739 76
imp 1740 76
all 1741
imp 1742 76
imp 1743 757
imp 1744 76
imp 1745 76
imp 296 1746
imp 1747 76
imp 1748 76
all 1749
imp 1750 76
imp 1751 76
all 1752
imp 1753 76
imp 1079 1754
all 1755
imp 1756 76
imp 1075 1757
imp 1758 76
imp 1759 76
imp 332 1760
imp 1761 76
imp 1762 76
all 1763
imp 1764 76
imp 1765 76
all 1766
imp 1767 76
imp 1364 819
imp 1769 76
imp 1770 76
all 1771
imp 1772 76
imp 1773 700
imp 1774 76
imp 1775 76
all 1776
imp 1777 76
imp 1778 76
all 1779
imp 1780 76
imp 1781 1395
imp 1782 76
imp 1783 76
all 1784
imp 1785 76
imp 1786 76
all 1787
imp 1788 76
imp 1789 757
imp 1790 76
imp 1791 76
imp 296 1792
imp 1793 76
imp 1794 76
all 1795
imp 1796 76
imp 1797 76
all 1798
imp 1799 76
imp 1295 1800
all 1801
imp 1802 76
imp 1291 1803
imp 1804 76
imp 1805 76
imp 332 1806
imp 1807 76
imp 1808 76
all 1809
imp 1810 76
imp 1811 76
all 1812
imp 1813 76
imp 1814 757
imp 1815 76
imp 1816 76
imp 296 1817
imp 1818 76
imp 1819 76
all 1820
imp 1821 76
imp 1822 76
all 1823
imp 1824 76
imp 1275 1825
all 1826
imp 1827 76
imp 1271 1828
imp 1829 76
imp 1830 76
imp 332 1831
imp 1832 76
imp 1833 76
all 1834
imp 1835 76
imp 1836 76
all 1837
imp 1838 76
imp 1540 819
imp 1840 76
imp 1841 76
all 1842
imp 1843 76
imp 1844 1618
imp 1845 76
imp 1846 76
all 1847
imp 1848 76
imp 1849 76
all 1850
imp 1851 76
imp 1852 1644
imp 1853 76
imp 1854 76
all 1855
imp 1856 76
imp 1857 76
all 1858
imp 1859 76
imp 1860 757
imp 1861 76
imp 1862 76
imp 296 1863
imp 1864 76
imp 1865 76
all 1866
imp 1867 76
imp 1868 76
all 1869
imp 1870 76
imp 1472 1871
all 1872
imp 1873 76
imp 1468 1874
imp 1875 76
imp 1876 76
imp 332 1877
imp 1878 76
imp 1879 76
all 1880
imp 1881 76
imp 1882 76
all 1883
imp 1884 76
imp 1885 1679
imp 1886 76
imp 1887 76
imp 1839 1888
imp 1889 76
imp 1890 76
all 1891
imp 1892 76
imp 1893 76
all 1894
imp 1895 76
imp 1768 1896
all 1897
all 1898
all 1899
all 1900
all 1901
all 1902
* 201 386
s 1904
= 147 1905
imp 1906 76
all 1907
imp 1908 76
* 1 1905
+ 1910 17
= 587 1911
imp 1912 76
all 1913
imp 1914 76
imp 1915 76
imp 1909 1916
imp 1917 76
+ 709 1
= 1919 200
imp 1920 76
all 1921
imp 1922 76
imp 1923 161
= 918 367
imp 1925 76
all 1926
imp 1927 76
= 923 608
= 147 372
imp 1930 76
all 1931
imp 1932 76
imp 1933 428
all 1934
all 1935
* 1473 5
s 1937
= 432 1938
imp 1939 76
all 1940
imp 1941 76
* 1 1938
+ 1943 200
= 17 1944
imp 1945 76
all 1946
imp 1947 76
imp 1948 76
imp 1942 1949
imp 1950 76
imp 1951 76
imp 1936 1952
imp 1953 76
imp 1954 76
imp 403 1955
imp 1956 76
imp 1957 76
all 1958
imp 1959 76
imp 1960 76
all 1961
imp 1962 76
imp 1963 997
imp 1964 76
imp 1965 76
imp 1929 1966
imp 1967 76
imp 1968 76
all 1969
imp 1970 76
imp 1971 76
all 1972
imp 1973 76
imp 1974 76
all 1975
imp 1976 76
imp 1977 76
all 1978
imp 1979 76
imp 1928 1980
imp 1981 76
imp 1924 1982
imp 1983 76
imp 1984 727
imp 1985 76
imp 1986 76
imp 1918 1987
imp 1988 76
imp 1989 76
all 1990
imp 1991 76
imp 1992 76
all 1993
imp 1994 76
imp 1995 757
imp 1996 76
imp 1997 76
imp 296 1998
imp 1999 76
imp 2000 76
all 2001
imp 2002 76
imp 2003 76
all 2004
imp 2005 76
imp 1079 2006
all 2007
imp 2008 76
imp 1075 2009
imp 2010 76
imp 2011 76
imp 332 2012
imp 2013 76
imp 2014 76
all 2015
imp 2016 76
imp 2017 76
all 2018
imp 2019 76
* 201 608
s 2021
= 147 2022
imp 2023 76
all 2024
imp 2025 76
* 1 2022
+ 2027 17
= 470 2028
imp 2029 76
all 2030
imp 2031 76
imp 2032 76
imp 2026 2033
imp 2034 76
+ 1276 1
= 2036 200
imp 2037 76
all 2038
imp 2039 76
imp 2040 161
= 918 587
imp 2042 76
all 2043
imp 2044 76
= 923 598
= 432 646
imp 2047 76
all 2048
imp 2049 76
+ 651 200
= 17 2051
imp 2052 76
all 2053
imp 2054 76
imp 2055 76
imp 2050 2056
imp 2057 76
imp 2058 76
imp 644 2059
imp 2060 76
imp 2061 76
imp 403 2062
imp 2063 76
imp 2064 76
all 2065
imp 2066 76
imp 2067 76
all 2068
imp 2069 76
imp 2070 997
imp 2071 76
imp 2072 76
imp 2046 2073
imp 2074 76
imp 2075 76
all 2076
imp 2077 76
imp 2078 76
all 2079
imp 2080 76
imp 2081 76
all 2082
imp 2083 76
imp 2084 76
all 2085
imp 2086 76
imp 2045 2087
imp 2088 76
imp 2041 2089
imp 2090 76
imp 2091 727
imp 2092 76
imp 2093 76
imp 2035 2094
imp 2095 76
imp 2096 76
all 2097
imp 2098 76
imp 2099 76
all 2100
imp 2101 76
imp 2102 757
imp 2103 76
imp 2104 76
imp 296 2105
imp 2106 76
imp 2107 76
all 2108
imp 2109 76
imp 2110 76
all 2111
imp 2112 76
imp 1275 2113
all 2114
imp 2115 76
imp 1271 2116
imp 2117 76
imp 2118 76
imp 332 2119
imp 2120 76
imp 2121 76
all 2122
imp 2123 76
imp 2124 76
all 2125
imp 2126 76
* 507 375
s 2128
= 147 2129
imp 2130 76
all 2131
imp 2132 76
* 1 2129
+ 2134 17
= 350 2135
imp 2136 76
all 2137
imp 2138 76
imp 2139 76
imp 2133 2140
imp 2141 76
= 586 506
imp 2143 76
all 2144
imp 2145 76
imp 2146 161
+ 506 1
= 2148 584
imp 2149 76
all 2150
imp 2151 76
+ 350 99
= 2153 367
= 147 470
imp 2155 76
all 2156
imp 2157 76
imp 2158 428
all 2159
all 2160
= 199 1278
imp 2162 76
all 2163
imp 2164 76
+ 1283 114
= 17 2166
imp 2167 76
all 2168
imp 2169 76
imp 2170 76
imp 2165 2171
imp 2172 76
imp 2173 76
imp 2161 2174
imp 2175 76
imp 2176 76
imp 403 2177
imp 2178 76
imp 2179 76
all 2180
imp 2181 76
imp 2182 76
all 2183
imp 2184 76
imp 2185 540
imp 2186 76
imp 2187 76
imp 636 2188
imp 2189 76
imp 2190 76
imp 2154 2191
imp 2192 76
imp 2193 76
all 2194
imp 2195 76
imp 2196 76
all 2197
imp 2198 76
imp 2199 76
all 2200
imp 2201 76
imp 2202 76
all 2203
imp 2204 76
imp 2152 2205
imp 2206 76
imp 2147 2207
imp 2208 76
imp 2209 727
imp 2210 76
imp 2211 76
imp 2142 2212
imp 2213 76
imp 2214 76
all 2215
imp 2216 76
imp 2217 76
all 2218
imp 2219 76
imp 2220 1679
imp 2221 76
imp 2222 76
imp 2127 2223
imp 2224 76
imp 2225 76
all 2226
imp 2227 76
imp 2228 76
all 2229
imp 2230 76
imp 2020 2231
all 2232
all 2233
all 2234
all 2235
all 2236
= 199 200
imp 2238 76
all 2239
imp 2240 76
s 375
* 2242 5
s 2243
= 432 2244
imp 2245 76
all 2246
imp 2247 76
* 1 2244
+ 2249 200
= 17 2250
imp 2251 76
all 2252
imp 2253 76
imp 2254 76
imp 2248 2255
imp 2256 76
= 7 350
imp 2258 76
all 2259
imp 2260 76
imp 2261 1663
all 2262
imp 2263 76
imp 2257 2264
imp 2265 76
imp 2266 76
imp 332 2267
imp 2268 76
imp 2269 76
all 2270
imp 2271 76
imp 2272 76
all 2273
imp 2274 76
= 199 2244
imp 2276 76
all 2277
imp 2278 76
+ 2249 114
= 17 2280
imp 2281 76
all 2282
imp 2283 76
imp 2284 76
imp 2279 2285
imp 2286 76
imp 2261 1871
all 2288
imp 2289 76
imp 2287 2290
imp 2291 76
imp 2292 76
imp 332 2293
imp 2294 76
imp 2295 76
all 2296
imp 2297 76
imp 2298 76
all 2299
imp 2300 76
* 507 350
s 2302
= 147 2303
imp 2304 76
all 2305
imp 2306 76
* 1 2303
+ 2308 17
= 367 2309
imp 2310 76
all 2311
imp 2312 76
imp 2313 76
imp 2307 2314
imp 2315 76
+ 2242 1
= 2317 506
imp 2318 76
all 2319
imp 2320 76
imp 2321 161
= 2148 375
imp 2323 76
all 2324
imp 2325 76
= 2153 386
= 432 473
imp 2328 76
all 2329
imp 2330 76
+ 478 200
= 17 2332
imp 2333 76
all 2334
imp 2335 76
imp 2336 76
imp 2331 2337
imp 2338 76
imp 2339 76
imp 469 2340
imp 2341 76
imp 2342 76
imp 403 2343
imp 2344 76
imp 2345 76
all 2346
imp 2347 76
imp 2348 76
all 2349
imp 2350 76
imp 2351 2188
imp 2352 76
imp 2353 76
imp 2327 2354
imp 2355 76
imp 2356 76
all 2357
imp 2358 76
imp 2359 76
all 2360
imp 2361 76
imp 2362 76
all 2363
imp 2364 76
imp 2365 76
all 2366
imp 2367 76
imp 2326 2368
imp 2369 76
imp 2322 2370
imp 2371 76
imp 2372 727
imp 2373 76
imp 2374 76
imp 2316 2375
imp 2376 76
imp 2377 76
all 2378
imp 2379 76
imp 2380 76
all 2381
imp 2382 76
imp 2383 1678
imp 2301 2384
imp 2275 2385
imp 2241 2386
all 2387
all 2388
all 2389
all 2390
= 432 509
imp 2392 76
all 2393
imp 2394 76
+ 514 200
= 17 2396
imp 2397 76
all 2398
imp 2399 76
imp 2400 76
imp 2395 2401
imp 2402 76
s 637
+ 2404 1
= 2405 375
imp 2406 76
all 2407
imp 2408 76
imp 2409 161
= 381 637
imp 2411 76
all 2412
imp 2413 76
v n23
= 387 2415
v n28
= 147 2417
imp 2418 76
all 2419
imp 2420 76
imp 2421 428
all 2422
all 2423
s 404
* 2425 5
s 2426
= 432 2427
imp 2428 76
all 2429
imp 2430 76
* 1 2427
+ 2432 200
= 17 2433
imp 2434 76
all 2435
imp 2436 76
imp 2437 76
imp 2431 2438
imp 2439 76
imp 2440 76
imp 2424 2441
imp 2442 76
imp 2443 76
imp 403 2444
imp 2445 76
imp 2446 76
all 2447
imp 2448 76
imp 2449 76
all 2450
imp 2451 76
imp 2452 543
imp 2453 76
imp 2454 76
imp 2416 2455
imp 2456 76
imp 2457 76
all 2458
imp 2459 76
imp 2460 76
all 2461
imp 2462 76
imp 2463 76
all 2464
imp 2465 76
imp 2466 76
all 2467
imp 2468 76
imp 2414 2469
imp 2470 76
imp 2410 2471
imp 2472 76
imp 2473 578
imp 2474 76
imp 2475 76
all 2476
imp 2477 76
imp 2478 700
imp 2479 76
imp 2480 76
all 2481
imp 2482 76
imp 2483 76
all 2484
imp 2485 76
* 709 372
s 2487
= 7 2488
imp 2489 76
all 2490
imp 2491 76
* 1 2488
+ 2493 5
= 1099 2494
imp 2495 76
all 2496
imp 2497 76
imp 2498 76
imp 2492 2499
imp 2500 76
imp 2501 727
imp 2502 76
imp 2503 76
imp 2486 2504
imp 2505 76
imp 2506 76
all 2507
imp 2508 76
imp 2509 76
all 2510
imp 2511 76
imp 2512 757
imp 2513 76
imp 2514 76
imp 296 2515
imp 2516 76
imp 2517 76
all 2518
imp 2519 76
imp 2520 76
all 2521
imp 2522 76
imp 1295 2523
all 2524
imp 2525 76
imp 1291 2526
imp 2527 76
imp 2528 76
imp 332 2529
imp 2530 76
imp 2531 76
all 2532
imp 2533 76
imp 2534 76
all 2535
imp 2536 76
imp 2537 757
imp 2538 76
imp 2539 76
imp 296 2540
imp 2541 76
imp 2542 76
all 2543
imp 2544 76
imp 2545 76
all 2546
imp 2547 76
imp 1275 2548
all 2549
imp 2550 76
imp 2403 2551
imp 2552 76
imp 2553 76
imp 332 2554
imp 2555 76
imp 2556 76
all 2557
imp 2558 76
imp 2559 76
all 2560
imp 2561 76
imp 2473 819
imp 2563 76
imp 2564 76
all 2565
imp 2566 76
imp 2567 700
imp 2568 76
imp 2569 76
all 2570
imp 2571 76
imp 2572 76
all 2573
imp 2574 76
imp 2575 2504
imp 2576 76
imp 2577 76
all 2578
imp 2579 76
imp 2580 76
all 2581
imp 2582 76
imp 2583 757
imp 2584 76
imp 2585 76
imp 296 2586
imp 2587 76
imp 2588 76
all 2589
imp 2590 76
imp 2591 76
all 2592
imp 2593 76
imp 1295 2594
all 2595
imp 2596 76
imp 1291 2597
imp 2598 76
imp 2599 76
imp 332 2600
imp 2601 76
imp 2602 76
all 2603
imp 2604 76
imp 2605 76
all 2606
imp 2607 76
imp 2608 757
imp 2609 76
imp 2610 76
imp 296 2611
imp 2612 76
imp 2613 76
all 2614
imp 2615 76
imp 2616 76
all 2617
imp 2618 76
imp 1275 2619
all 2620
imp 2621 76
imp 1271 2622
imp 2623 76
imp 2624 76
imp 332 2625
imp 2626 76
imp 2627 76
all 2628
imp 2629 76
imp 2630 76
all 2631
imp 2632 76
imp 522 2116
imp 2634 76
imp 2635 76
imp 332 2636
imp 2637 76
imp 2638 76
all 2639
imp 2640 76
imp 2641 76
all 2642
imp 2643 76
imp 2644 1678
imp 2633 2645
imp 2562 2646
all 2647
all 2648
all 2649
imp 2391 2650
imp 205 2386
all 2652
all 2653
all 2654
all 2655
s 507
* 2657 5
s 2658
= 432 2659
imp 2660 76
all 2661
imp 2662 76
* 1 2659
+ 2664 200
= 17 2665
imp 2666 76
all 2667
imp 2668 76
imp 2669 76
imp 2663 2670
imp 2671 76
= 7 585
imp 2673 76
all 2674
imp 2675 76
imp 2676 2548
all 2677
imp 2678 76
imp 2672 2679
imp 2680 76
imp 2681 76
imp 332 2682
imp 2683 76
imp 2684 76
all 2685
imp 2686 76
imp 2687 76
all 2688
imp 2689 76
= 199 2659
imp 2691 76
all 2692
imp 2693 76
+ 2664 114
= 17 2695
imp 2696 76
all 2697
imp 2698 76
imp 2699 76
imp 2694 2700
imp 2701 76
imp 2676 2619
all 2703
imp 2704 76
imp 2702 2705
imp 2706 76
imp 2707 76
imp 332 2708
imp 2709 76
imp 2710 76
all 2711
imp 2712 76
imp 2713 76
all 2714
imp 2715 76
= 333 2659
imp 2717 76
all 2718
imp 2719 76
+ 2664 99
= 17 2721
imp 2722 76
all 2723
imp 2724 76
imp 2725 76
imp 2720 2726
imp 2727 76
imp 2676 2113
all 2729
imp 2730 76
imp 2728 2731
imp 2732 76
imp 2733 76
imp 332 2734
imp 2735 76
imp 2736 76
all 2737
imp 2738 76
imp 2739 76
all 2740
imp 2741 76
imp 2742 1678
imp 2716 2743
imp 2690 2744
all 2745
all 2746
all 2747
imp 2656 2748
imp 2651 2749
all 2750
= 199 0
imp 2752 76
all 2753
imp 2754 76
= 432 1455
imp 2756 76
all 2757
imp 2758 76
+ 1460 200
= 17 2760
imp 2761 76
all 2762
imp 2763 76
imp 2764 76
imp 2759 2765
imp 2766 76
+ 932 1
= 2768 375
imp 2769 76
all 2770
imp 2771 76
imp 2772 161
= 381 598
imp 2774 76
all 2775
imp 2776 76
= 387 372
= 147 2415
imp 2779 76
all 2780
imp 2781 76
imp 2782 428
all 2783
all 2784
* 1296 5
s 2786
= 432 2787
imp 2788 76
all 2789
imp 2790 76
* 1 2787
+ 2792 200
= 17 2793
imp 2794 76
all 2795
imp 2796 76
imp 2797 76
imp 2791 2798
imp 2799 76
imp 2800 76
imp 2785 2801
imp 2802 76
imp 2803 76
imp 403 2804
imp 2805 76
imp 2806 76
all 2807
imp 2808 76
imp 2809 76
all 2810
imp 2811 76
imp 2812 543
imp 2813 76
imp 2814 76
imp 2778 2815
imp 2816 76
imp 2817 76
all 2818
imp 2819 76
imp 2820 76
all 2821
imp 2822 76
imp 2823 76
all 2824
imp 2825 76
imp 2826 76
all 2827
imp 2828 76
imp 2777 2829
imp 2830 76
imp 2773 2831
imp 2832 76
imp 2833 578
imp 2834 76
imp 2835 76
all 2836
imp 2837 76
imp 2838 1618
imp 2839 76
imp 2840 76
all 2841
imp 2842 76
imp 2843 76
all 2844
imp 2845 76
* 967 608
s 2847
= 7 2848
imp 2849 76
all 2850
imp 2851 76
* 1 2848
+ 2853 5
= 470 2854
imp 2855 76
all 2856
imp 2857 76
imp 2858 76
imp 2852 2859
imp 2860 76
imp 2861 727
imp 2862 76
imp 2863 76
imp 2846 2864
imp 2865 76
imp 2866 76
all 2867
imp 2868 76
imp 2869 76
all 2870
imp 2871 76
imp 2872 757
imp 2873 76
imp 2874 76
imp 296 2875
imp 2876 76
imp 2877 76
all 2878
imp 2879 76
imp 2880 76
all 2881
imp 2882 76
imp 1472 2883
all 2884
imp 2885 76
imp 2767 2886
imp 2887 76
imp 2888 76
imp 332 2889
imp 2890 76
imp 2891 76
all 2892
imp 2893 76
imp 2894 76
all 2895
imp 2896 76
= 199 1455
imp 2898 76
all 2899
imp 2900 76
+ 1460 114
= 17 2902
imp 2903 76
all 2904
imp 2905 76
imp 2906 76
imp 2901 2907
imp 2908 76
imp 2833 819
imp 2910 76
imp 2911 76
all 2912
imp 2913 76
imp 2914 1618
imp 2915 76
imp 2916 76
all 2917
imp 2918 76
imp 2919 76
all 2920
imp 2921 76
imp 2922 2864
imp 2923 76
imp 2924 76
all 2925
imp 2926 76
imp 2927 76
all 2928
imp 2929 76
imp 2930 757
imp 2931 76
imp 2932 76
imp 296 2933
imp 2934 76
imp 2935 76
all 2936
imp 2937 76
imp 2938 76
all 2939
imp 2940 76
imp 1472 2941
all 2942
imp 2943 76
imp 2909 2944
imp 2945 76
imp 2946 76
imp 332 2947
imp 2948 76
imp 2949 76
all 2950
imp 2951 76
imp 2952 76
all 2953
imp 2954 76
imp 2220 1678
imp 2955 2956
imp 2897 2957
imp 2755 2958
all 2959
all 2960
all 2961
all 2962
= 432 319
imp 2964 76
all 2965
imp 2966 76
+ 324 200
= 17 2968
imp 2969 76
all 2970
imp 2971 76
imp 2972 76
imp 2967 2973
imp 2974 76
= 333 969
imp 2976 76
all 2977
imp 2978 76
+ 974 99
= 17 2980
imp 2981 76
all 2982
imp 2983 76
imp 2984 76
imp 2979 2985
imp 2986 76
= 7 587
imp 2988 76
all 2989
imp 2990 76
imp 2991 1220
all 2992
imp 2993 76
imp 2987 2994
imp 2995 76
imp 2996 76
imp 332 2997
imp 2998 76
imp 2999 76
all 3000
imp 3001 76
imp 3002 76
all 3003
imp 3004 76
imp 3005 757
imp 3006 76
imp 3007 76
imp 296 3008
imp 3009 76
imp 3010 76
all 3011
imp 3012 76
imp 3013 76
all 3014
imp 3015 76
imp 349 3016
all 3017
imp 3018 76
imp 2975 3019
imp 3020 76
imp 3021 76
imp 332 3022
imp 3023 76
imp 3024 76
all 3025
imp 3026 76
imp 3027 76
all 3028
imp 3029 76
= 199 319
imp 3031 76
all 3032
imp 3033 76
+ 324 114
= 17 3035
imp 3036 76
all 3037
imp 3038 76
imp 3039 76
imp 3034 3040
imp 3041 76
imp 2991 1729
all 3043
imp 3044 76
imp 2987 3045
imp 3046 76
imp 3047 76
imp 332 3048
imp 3049 76
imp 3050 76
all 3051
imp 3052 76
imp 3053 76
all 3054
imp 3055 76
imp 3056 757
imp 3057 76
imp 3058 76
imp 296 3059
imp 3060 76
imp 3061 76
all 3062
imp 3063 76
imp 3064 76
all 3065
imp 3066 76
imp 349 3067
all 3068
imp 3069 76
imp 3042 3070
imp 3071 76
imp 3072 76
imp 332 3073
imp 3074 76
imp 3075 76
all 3076
imp 3077 76
imp 3078 76
all 3079
imp 3080 76
* 201 587
s 3082
= 147 3083
imp 3084 76
all 3085
imp 3086 76
* 1 3083
+ 3088 17
= 608 3089
imp 3090 76
all 3091
imp 3092 76
imp 3093 76
imp 3087 3094
imp 3095 76
+ 967 1
= 3097 200
imp 3098 76
all 3099
imp 3100 76
imp 3101 161
= 918 386
imp 3103 76
all 3104
imp 3105 76
= 923 470
= 147 1099
imp 3108 76
all 3109
imp 3110 76
imp 3111 428
all 3112
all 3113
s 716
* 3115 5
s 3116
= 432 3117
imp 3118 76
all 3119
imp 3120 76
* 1 3117
+ 3122 200
= 17 3123
imp 3124 76
all 3125
imp 3126 76
imp 3127 76
imp 3121 3128
imp 3129 76
imp 3130 76
imp 3114 3131
imp 3132 76
imp 3133 76
imp 403 3134
imp 3135 76
imp 3136 76
all 3137
imp 3138 76
imp 3139 76
all 3140
imp 3141 76
imp 3142 997
imp 3143 76
imp 3144 76
imp 3107 3145
imp 3146 76
imp 3147 76
all 3148
imp 3149 76
imp 3150 76
all 3151
imp 3152 76
imp 3153 76
all 3154
imp 3155 76
imp 3156 76
all 3157
imp 3158 76
imp 3106 3159
imp 3160 76
imp 3102 3161
imp 3162 76
imp 3163 727
imp 3164 76
imp 3165 76
imp 3096 3166
imp 3167 76
imp 3168 76
all 3169
imp 3170 76
imp 3171 76
all 3172
imp 3173 76
imp 3174 757
imp 3175 76
imp 3176 76
imp 296 3177
imp 3178 76
imp 3179 76
all 3180
imp 3181 76
imp 3182 76
all 3183
imp 3184 76
imp 349 3185
all 3186
imp 3187 76
imp 345 3188
imp 3189 76
imp 3190 76
imp 332 3191
imp 3192 76
imp 3193 76
all 3194
imp 3195 76
imp 3196 76
all 3197
imp 3198 76
imp 3199 1678
imp 3081 3200
imp 3030 3201
all 3202
all 3203
all 3204
imp 2963 3205
ind 2651
= 1 18
= 1 99
imp 349 2548
all 3210
imp 3211 76
imp 345 3212
imp 3213 76
imp 3214 76
imp 332 3215
imp 3216 76
imp 3217 76
all 3218
imp 3219 76
imp 3220 76
all 3221
imp 3222 76
imp 3223 161
imp 371 1414
all 3225
imp 3226 76
imp 366 3227
imp 3228 76
imp 3229 76
imp 332 3230
imp 3231 76
imp 3232 76
all 3233
imp 3234 76
imp 3235 76
all 3236
imp 3237 76
imp 3238 757
imp 3239 76
imp 3240 76
imp 296 3241
imp 3242 76
imp 3243 76
all 3244
imp 3245 76
imp 3246 76
all 3247
imp 3248 76
imp 349 3249
all 3250
imp 3251 76
imp 345 3252
imp 3253 76
imp 3254 76
imp 332 3255
imp 3256 76
imp 3257 76
all 3258
imp 3259 76
imp 3260 76
all 3261
imp 3262 76
imp 3263 161
all 3264
* 709 637
s 3266
= 7 3267
imp 3268 76
all 3269
imp 3270 76
* 1 3267
+ 3272 5
= 388 3273
imp 3274 76
all 3275
imp 3276 76
imp 3277 76
imp 3271 3278
imp 3279 76
imp 3280 727
imp 3281 76
imp 3282 76
imp 708 3283
imp 3284 76
imp 3285 76
all 3286
imp 3287 76
imp 3288 76
all 3289
imp 3290 76
imp 3291 757
imp 3292 76
imp 3293 76
imp 296 3294
imp 3295 76
imp 3296 76
all 3297
imp 3298 76
imp 3299 76
all 3300
imp 3301 76
imp 371 3302
all 3303
imp 3304 76
imp 366 3305
imp 3306 76
imp 3307 76
imp 332 3308
imp 3309 76
imp 3310 76
all 3311
imp 3312 76
imp 3313 76
all 3314
imp 3315 76
imp 3316 757
imp 3317 76
imp 3318 76
imp 296 3319
imp 3320 76
imp 3321 76
all 3322
imp 3323 76
imp 3324 76
all 3325
imp 3326 76
imp 349 3327
all 3328
imp 3329 76
imp 345 3330
imp 3331 76
imp 3332 76
imp 332 3333
imp 3334 76
imp 3335 76
all 3336
imp 3337 76
imp 3338 76
all 3339
imp 3340 76
imp 3341 161
all 3342
all 3343
= 1111 718
imp 3345 76
all 3346
imp 3347 76
imp 3348 76
imp 715 3349
imp 3350 76
imp 3351 727
imp 3352 76
imp 3353 76
imp 708 3354
imp 3355 76
imp 3356 76
all 3357
imp 3358 76
imp 3359 76
all 3360
imp 3361 76
imp 3362 757
imp 3363 76
imp 3364 76
imp 296 3365
imp 3366 76
imp 3367 76
all 3368
imp 3369 76
imp 3370 76
all 3371
imp 3372 76
imp 371 3373
all 3374
imp 3375 76
imp 366 3376
imp 3377 76
imp 3378 76
imp 332 3379
imp 3380 76
imp 3381 76
all 3382
imp 3383 76
imp 3384 76
all 3385
imp 3386 76
imp 3387 757
imp 3388 76
imp 3389 76
imp 296 3390
imp 3391 76
imp 3392 76
all 3393
imp 3394 76
imp 3395 76
all 3396
imp 3397 76
imp 349 3398
all 3399
imp 3400 76
imp 345 3401
imp 3402 76
imp 3403 76
imp 332 3404
imp 3405 76
imp 3406 76
all 3407
imp 3408 76
imp 3409 76
all 3410
imp 3411 76
imp 3412 161
all 3413
all 3414
all 3415
hyp
spec 812 200 3417
spec 3416 114 3418
spec 3344 99 3419
spec 3265 99 3420
spec 3224 17 3421
mp 3030 3422 3417
refl 17
law 3424
subst 3209 17 0 3423 3425
= 0 13
= 1 17
imp 349 2619
all 3429
imp 3430 76
imp 345 3431
imp 3432 76
imp 3433 76
imp 332 3434
imp 3435 76
imp 3436 76
all 3437
imp 3438 76
imp 3439 76
all 3440
imp 3441 76
imp 3442 161
imp 371 1800
all 3444
imp 3445 76
imp 366 3446
imp 3447 76
imp 3448 76
imp 332 3449
imp 3450 76
imp 3451 76
all 3452
imp 3453 76
imp 3454 76
all 3455
imp 3456 76
imp 3457 757
imp 3458 76
imp 3459 76
imp 296 3460
imp 3461 76
imp 3462 76
all 3463
imp 3464 76
imp 3465 76
all 3466
imp 3467 76
imp 349 3468
all 3469
imp 3470 76
imp 345 3471
imp 3472 76
imp 3473 76
imp 332 3474
imp 3475 76
imp 3476 76
all 3477
imp 3478 76
imp 3479 76
all 3480
imp 3481 76
imp 3482 161
all 3483
imp 832 3283
imp 3485 76
imp 3486 76
all 3487
imp 3488 76
imp 3489 76
all 3490
imp 3491 76
imp 3492 757
imp 3493 76
imp 3494 76
imp 296 3495
imp 3496 76
imp 3497 76
all 3498
imp 3499 76
imp 3500 76
all 3501
imp 3502 76
imp 371 3503
all 3504
imp 3505 76
imp 366 3506
imp 3507 76
imp 3508 76
imp 332 3509
imp 3510 76
imp 3511 76
all 3512
imp 3513 76
imp 3514 76
all 3515
imp 3516 76
imp 3517 757
imp 3518 76
imp 3519 76
imp 296 3520
imp 3521 76
imp 3522 76
all 3523
imp 3524 76
imp 3525 76
all 3526
imp 3527 76
imp 349 3528
all 3529
imp 3530 76
imp 345 3531
imp 3532 76
imp 3533 76
imp 332 3534
imp 3535 76
imp 3536 76
all 3537
imp 3538 76
imp 3539 76
all 3540
imp 3541 76
imp 3542 161
all 3543
all 3544
imp 832 3354
imp 3546 76
imp 3547 76
all 3548
imp 3549 76
imp 3550 76
all 3551
imp 3552 76
imp 3553 757
imp 3554 76
imp 3555 76
imp 296 3556
imp 3557 76
imp 3558 76
all 3559
imp 3560 76
imp 3561 76
all 3562
imp 3563 76
imp 371 3564
all 3565
imp 3566 76
imp 366 3567
imp 3568 76
imp 3569 76
imp 332 3570
imp 3571 76
imp 3572 76
all 3573
imp 3574 76
imp 3575 76
all 3576
imp 3577 76
imp 3578 757
imp 3579 76
imp 3580 76
imp 296 3581
imp 3582 76
imp 3583 76
all 3584
imp 3585 76
imp 3586 76
all 3587
imp 3588 76
imp 349 3589
all 3590
imp 3591 76
imp 345 3592
imp 3593 76
imp 3594 76
imp 332 3595
imp 3596 76
imp 3597 76
all 3598
imp 3599 76
imp 3600 76
all 3601
imp 3602 76
imp 3603 161
all 3604
all 3605
all 3606
spec 895 200 3417
spec 3607 114 3608
spec 3545 99 3609
spec 3484 99 3610
spec 3443 5 3611
mp 3081 3612 3417
refl 5
law 3614
subst 3428 5 0 3613 3615
= 0 2
= 1 5
imp 349 2113
all 3619
imp 3620 76
imp 345 3621
imp 3622 76
imp 3623 76
imp 332 3624
imp 3625 76
imp 3626 76
all 3627
imp 3628 76
imp 3629 76
all 3630
imp 3631 76
imp 3632 161
* 201 470
s 3634
= 147 3635
imp 3636 76
all 3637
imp 3638 76
* 1 3635
+ 3640 17
= 598 3641
imp 3642 76
all 3643
imp 3644 76
imp 3645 76
imp 3639 3646
imp 3647 76
imp 3648 1021
imp 3649 76
imp 3650 76
all 3651
imp 3652 76
imp 3653 76
all 3654
imp 3655 76
imp 3656 757
imp 3657 76
imp 3658 76
imp 296 3659
imp 3660 76
imp 3661 76
all 3662
imp 3663 76
imp 3664 76
all 3665
imp 3666 76
imp 349 3667
all 3668
imp 3669 76
imp 345 3670
imp 3671 76
imp 3672 76
imp 332 3673
imp 3674 76
imp 3675 76
all 3676
imp 3677 76
imp 3678 76
all 3679
imp 3680 76
imp 3681 161
all 3682
= 462 904
imp 3684 76
all 3685
imp 3686 76
imp 3687 76
imp 902 3688
imp 3689 76
imp 3690 1021
imp 3691 76
imp 3692 76
all 3693
imp 3694 76
imp 3695 76
all 3696
imp 3697 76
imp 3698 757
imp 3699 76
imp 3700 76
imp 296 3701
imp 3702 76
imp 3703 76
all 3704
imp 3705 76
imp 3706 76
all 3707
imp 3708 76
imp 349 3709
all 3710
imp 3711 76
imp 345 3712
imp 3713 76
imp 3714 76
imp 332 3715
imp 3716 76
imp 3717 76
all 3718
imp 3719 76
imp 3720 76
all 3721
imp 3722 76
imp 3723 161
all 3724
all 3725
spec 1058 200 3417
spec 3726 114 3727
spec 3683 99 3728
spec 3633 1 3729
mp 3199 3730 3417
refl 1
law 3732
subst 3618 1 0 3731 3733
+ 0 0
= 1 3735
add0 0
law 3737
refl 3735
law 3739
subst 3736 3735 0 3738 3740
subst 3617 0 1 3734 3741
subst 3427 0 5 3616 3742
subst 3208 0 17 3426 3743
intro 3744
intro 3745
intro 3746
gen 3747
gen 3748
gen 3749
intro 3750
mp 3206 3207 3751
= 333 473
imp 3753 76
all 3754
imp 3755 76
+ 478 99
= 17 3757
imp 3758 76
all 3759
imp 3760 76
imp 3761 76
imp 3756 3762
imp 3763 76
= 7 598
imp 3765 76
all 3766
imp 3767 76
+ 1492 1
= 3769 375
imp 3770 76
all 3771
imp 3772 76
imp 3773 161
= 381 1111
imp 3775 76
all 3776
imp 3777 76
= 387 1121
v n30
= 147 3780
imp 3781 76
all 3782
imp 3783 76
imp 3784 428
all 3785
all 3786
s 2417
* 3788 5
s 3789
= 432 3790
imp 3791 76
all 3792
imp 3793 76
* 1 3790
+ 3795 200
= 17 3796
imp 3797 76
all 3798
imp 3799 76
imp 3800 76
imp 3794 3801
imp 3802 76
imp 3803 76
imp 3787 3804
imp 3805 76
imp 3806 76
imp 403 3807
imp 3808 76
imp 3809 76
all 3810
imp 3811 76
imp 3812 76
all 3813
imp 3814 76
imp 3815 543
imp 3816 76
imp 3817 76
imp 3779 3818
imp 3819 76
imp 3820 76
all 3821
imp 3822 76
imp 3823 76
all 3824
imp 3825 76
imp 3826 76
all 3827
imp 3828 76
imp 3829 76
all 3830
imp 3831 76
imp 3778 3832
imp 3833 76
imp 3774 3834
imp 3835 76
imp 3836 578
imp 3837 76
imp 3838 76
all 3839
imp 3840 76
imp 3841 700
imp 3842 76
imp 3843 76
all 3844
imp 3845 76
imp 3846 76
all 3847
imp 3848 76
imp 3849 3283
imp 3850 76
imp 3851 76
all 3852
imp 3853 76
imp 3854 76
all 3855
imp 3856 76
imp 3857 757
imp 3858 76
imp 3859 76
imp 296 3860
imp 3861 76
imp 3862 76
all 3863
imp 3864 76
imp 3865 76
all 3866
imp 3867 76
imp 3768 3868
all 3869
imp 3870 76
imp 3764 3871
imp 3872 76
imp 3873 76
imp 332 3874
imp 3875 76
imp 3876 76
all 3877
imp 3878 76
imp 3879 76
all 3880
imp 3881 76
imp 3882 757
imp 3883 76
imp 3884 76
imp 296 3885
imp 3886 76
imp 3887 76
all 3888
imp 3889 76
imp 3890 76
all 3891
imp 3892 76
imp 2261 3893
all 3894
imp 3895 76
imp 2287 3896
imp 3897 76
imp 3898 76
imp 332 3899
imp 3900 76
imp 3901 76
all 3902
imp 3903 76
imp 3904 76
all 3905
imp 3906 76
+ 3115 1
= 3908 375
imp 3909 76
all 3910
imp 3911 76
imp 3912 161
= 381 716
imp 3914 76
all 3915
imp 3916 76
= 387 637
= 147 1121
imp 3919 76
all 3920
imp 3921 76
imp 3922 428
all 3923
all 3924
s 2415
* 3926 5
s 3927
= 432 3928
imp 3929 76
all 3930
imp 3931 76
* 1 3928
+ 3933 200
= 17 3934
imp 3935 76
all 3936
imp 3937 76
imp 3938 76
imp 3932 3939
imp 3940 76
imp 3941 76
imp 3925 3942
imp 3943 76
imp 3944 76
imp 403 3945
imp 3946 76
imp 3947 76
all 3948
imp 3949 76
imp 3950 76
all 3951
imp 3952 76
imp 3953 543
imp 3954 76
imp 3955 76
imp 3918 3956
imp 3957 76
imp 3958 76
all 3959
imp 3960 76
imp 3961 76
all 3962
imp 3963 76
imp 3964 76
all 3965
imp 3966 76
imp 3967 76
all 3968
imp 3969 76
imp 3917 3970
imp 3971 76
imp 3913 3972
imp 3973 76
imp 3974 578
imp 3975 76
imp 3976 76
all 3977
imp 3978 76
= 586 598
imp 3980 76
all 3981
imp 3982 76
imp 3983 161
+ 598 1
= 3985 584
imp 3986 76
all 3987
imp 3988 76
+ 372 99
= 3990 367
= 199 2787
imp 3992 76
all 3993
imp 3994 76
+ 2792 114
= 17 3996
imp 3997 76
all 3998
imp 3999 76
imp 4000 76
imp 3995 4001
imp 4002 76
imp 4003 76
imp 2785 4004
imp 4005 76
imp 4006 76
imp 403 4007
imp 4008 76
imp 4009 76
all 4010
imp 4011 76
imp 4012 76
all 4013
imp 4014 76
imp 4015 540
imp 4016 76
imp 4017 76
imp 636 4018
imp 4019 76
imp 4020 76
imp 3991 4021
imp 4022 76
imp 4023 76
all 4024
imp 4025 76
imp 4026 76
all 4027
imp 4028 76
imp 4029 76
all 4030
imp 4031 76
imp 4032 76
all 4033
imp 4034 76
imp 3989 4035
imp 4036 76
imp 3984 4037
imp 4038 76
imp 4039 697
imp 4040 76
imp 4041 76
imp 3979 4042
imp 4043 76
imp 4044 76
all 4045
imp 4046 76
imp 4047 76
all 4048
imp 4049 76
* 609 598
s 4051
= 7 4052
imp 4053 76
all 4054
imp 4055 76
* 1 4052
+ 4057 5
= 462 4058
imp 4059 76
all 4060
imp 4061 76
imp 4062 76
imp 4056 4063
imp 4064 76
imp 4065 727
imp 4066 76
imp 4067 76
imp 4050 4068
imp 4069 76
imp 4070 76
all 4071
imp 4072 76
imp 4073 76
all 4074
imp 4075 76
imp 4076 757
imp 4077 76
imp 4078 76
imp 296 4079
imp 4080 76
imp 4081 76
all 4082
imp 4083 76
imp 4084 76
all 4085
imp 4086 76
imp 371 4087
all 4088
imp 4089 76
imp 366 4090
imp 4091 76
imp 4092 76
imp 332 4093
imp 4094 76
imp 4095 76
all 4096
imp 4097 76
imp 4098 76
all 4099
imp 4100 76
= 114 8
imp 4102 76
imp 4101 4103
imp 4104 76
imp 4105 76
imp 3907 4106
imp 4107 76
imp 4108 76
all 4109
imp 4110 76
imp 4111 76
all 4112
s 585
* 4114 5
s 4115
= 333 4116
imp 4117 76
all 4118
imp 4119 76
* 1 4116
+ 4121 99
= 17 4122
imp 4123 76
all 4124
imp 4125 76
imp 4126 76
imp 4120 4127
imp 4128 76
= 7 2242
imp 4130 76
all 4131
imp 4132 76
= 333 611
imp 4134 76
all 4135
imp 4136 76
+ 616 99
= 17 4138
imp 4139 76
all 4140
imp 4141 76
imp 4142 76
imp 4137 4143
imp 4144 76
= 7 470
imp 4146 76
all 4147
imp 4148 76
imp 4149 1414
all 4150
imp 4151 76
imp 4145 4152
imp 4153 76
imp 4154 76
imp 332 4155
imp 4156 76
imp 4157 76
all 4158
imp 4159 76
imp 4160 76
all 4161
imp 4162 76
imp 4163 757
imp 4164 76
imp 4165 76
imp 296 4166
imp 4167 76
imp 4168 76
all 4169
imp 4170 76
imp 4171 76
all 4172
imp 4173 76
imp 4133 4174
all 4175
imp 4176 76
imp 4129 4177
imp 4178 76
imp 4179 76
imp 332 4180
imp 4181 76
imp 4182 76
all 4183
imp 4184 76
imp 4185 76
all 4186
imp 4187 76
= 199 353
imp 4189 76
all 4190
imp 4191 76
+ 358 114
= 17 4193
imp 4194 76
all 4195
imp 4196 76
imp 4197 76
imp 4192 4198
imp 4199 76
= 333 934
imp 4201 76
all 4202
imp 4203 76
+ 939 99
= 17 4205
imp 4206 76
all 4207
imp 4208 76
imp 4209 76
imp 4204 4210
imp 4211 76
= 7 462
imp 4213 76
all 4214
imp 4215 76
+ 3926 1
= 4217 375
imp 4218 76
all 4219
imp 4220 76
imp 4221 161
= 381 2415
imp 4223 76
all 4224
imp 4225 76
= 387 404
v n31
= 147 4228
imp 4229 76
all 4230
imp 4231 76
imp 4232 428
all 4233
all 4234
s 1308
* 4236 5
s 4237
= 432 4238
imp 4239 76
all 4240
imp 4241 76
* 1 4238
+ 4243 200
= 17 4244
imp 4245 76
all 4246
imp 4247 76
imp 4248 76
imp 4242 4249
imp 4250 76
imp 4251 76
imp 4235 4252
imp 4253 76
imp 4254 76
imp 403 4255
imp 4256 76
imp 4257 76
all 4258
imp 4259 76
imp 4260 76
all 4261
imp 4262 76
imp 4263 543
imp 4264 76
imp 4265 76
imp 4227 4266
imp 4267 76
imp 4268 76
all 4269
imp 4270 76
imp 4271 76
all 4272
imp 4273 76
imp 4274 76
all 4275
imp 4276 76
imp 4277 76
all 4278
imp 4279 76
imp 4226 4280
imp 4281 76
imp 4222 4282
imp 4283 76
imp 4284 578
imp 4285 76
imp 4286 76
all 4287
imp 4288 76
imp 4289 700
imp 4290 76
imp 4291 76
all 4292
imp 4293 76
imp 4294 76
all 4295
imp 4296 76
* 709 388
s 4298
= 7 4299
imp 4300 76
all 4301
imp 4302 76
* 1 4299
+ 4304 5
= 1111 4305
imp 4306 76
all 4307
imp 4308 76
imp 4309 76
imp 4303 4310
imp 4311 76
imp 4312 727
imp 4313 76
imp 4314 76
imp 4297 4315
imp 4316 76
imp 4317 76
all 4318
imp 4319 76
imp 4320 76
all 4321
imp 4322 76
imp 4323 757
imp 4324 76
imp 4325 76
imp 296 4326
imp 4327 76
imp 4328 76
all 4329
imp 4330 76
imp 4331 76
all 4332
imp 4333 76
imp 4216 4334
all 4335
imp 4336 76
imp 4212 4337
imp 4338 76
imp 4339 76
imp 332 4340
imp 4341 76
imp 4342 76
all 4343
imp 4344 76
imp 4345 76
all 4346
imp 4347 76
imp 4348 757
imp 4349 76
imp 4350 76
imp 296 4351
imp 4352 76
imp 4353 76
all 4354
imp 4355 76
imp 4356 76
all 4357
imp 4358 76
imp 371 4359
all 4360
imp 4361 76
imp 4200 4362
imp 4363 76
imp 4364 76
imp 332 4365
imp 4366 76
imp 4367 76
all 4368
imp 4369 76
imp 4370 76
all 4371
imp 4372 76
= 586 462
imp 4374 76
all 4375
imp 4376 76
imp 4377 161
+ 462 1
= 4379 584
imp 4380 76
all 4381
imp 4382 76
+ 1099 99
= 4384 367
= 199 1494
imp 4386 76
all 4387
imp 4388 76
+ 1499 114
= 17 4390
imp 4391 76
all 4392
imp 4393 76
imp 4394 76
imp 4389 4395
imp 4396 76
imp 4397 76
imp 1491 4398
imp 4399 76
imp 4400 76
imp 403 4401
imp 4402 76
imp 4403 76
all 4404
imp 4405 76
imp 4406 76
all 4407
imp 4408 76
imp 4409 540
imp 4410 76
imp 4411 76
imp 636 4412
imp 4413 76
imp 4414 76
imp 4385 4415
imp 4416 76
imp 4417 76
all 4418
imp 4419 76
imp 4420 76
all 4421
imp 4422 76
imp 4423 76
all 4424
imp 4425 76
imp 4426 76
all 4427
imp 4428 76
imp 4383 4429
imp 4430 76
imp 4378 4431
imp 4432 76
imp 4433 697
imp 4434 76
imp 4435 76
imp 583 4436
imp 4437 76
imp 4438 76
all 4439
imp 4440 76
imp 4441 76
all 4442
imp 4443 76
* 471 462
s 4445
= 7 4446
imp 4447 76
all 4448
imp 4449 76
* 1 4446
+ 4451 5
= 716 4452
imp 4453 76
all 4454
imp 4455 76
imp 4456 76
imp 4450 4457
imp 4458 76
imp 4459 727
imp 4460 76
imp 4461 76
imp 4444 4462
imp 4463 76
imp 4464 76
all 4465
imp 4466 76
imp 4467 76
all 4468
imp 4469 76
imp 4470 757
imp 4471 76
imp 4472 76
imp 296 4473
imp 4474 76
imp 4475 76
all 4476
imp 4477 76
imp 4478 76
all 4479
imp 4480 76
imp 1098 4481
all 4482
imp 4483 76
imp 1094 4484
imp 4485 76
imp 4486 76
imp 332 4487
imp 4488 76
imp 4489 76
all 4490
imp 4491 76
imp 4492 76
all 4493
imp 4494 76
imp 4495 1679
imp 4496 76
imp 4497 76
imp 4373 4498
imp 4499 76
imp 4500 76
all 4501
imp 4502 76
imp 4503 76
all 4504
imp 4505 76
imp 4188 4506
imp 1079 3893
all 4508
imp 4509 76
imp 1075 4510
imp 4511 76
imp 4512 76
imp 332 4513
imp 4514 76
imp 4515 76
all 4516
imp 4517 76
imp 4518 76
all 4519
imp 4520 76
= 333 1938
imp 4522 76
all 4523
imp 4524 76
+ 1943 99
= 17 4526
imp 4527 76
all 4528
imp 4529 76
imp 4530 76
imp 4525 4531
imp 4532 76
= 7 716
imp 4534 76
all 4535
imp 4536 76
+ 434 1
= 4538 375
imp 4539 76
all 4540
imp 4541 76
imp 4542 161
= 381 433
imp 4544 76
all 4545
imp 4546 76
= 387 1113
v n32
= 147 4549
imp 4550 76
all 4551
imp 4552 76
imp 4553 428
all 4554
all 4555
s 3780
* 4557 5
s 4558
= 432 4559
imp 4560 76
all 4561
imp 4562 76
* 1 4559
+ 4564 200
= 17 4565
imp 4566 76
all 4567
imp 4568 76
imp 4569 76
imp 4563 4570
imp 4571 76
imp 4572 76
imp 4556 4573
imp 4574 76
imp 4575 76
imp 403 4576
imp 4577 76
imp 4578 76
all 4579
imp 4580 76
imp 4581 76
all 4582
imp 4583 76
imp 4584 543
imp 4585 76
imp 4586 76
imp 4548 4587
imp 4588 76
imp 4589 76
all 4590
imp 4591 76
imp 4592 76
all 4593
imp 4594 76
imp 4595 76
all 4596
imp 4597 76
imp 4598 76
all 4599
imp 4600 76
imp 4547 4601
imp 4602 76
imp 4543 4603
imp 4604 76
imp 4605 578
imp 4606 76
imp 4607 76
all 4608
imp 4609 76
imp 4610 700
imp 4611 76
imp 4612 76
all 4613
imp 4614 76
imp 4615 76
all 4616
imp 4617 76
* 709 1111
s 4619
= 7 4620
imp 4621 76
all 4622
imp 4623 76
* 1 4620
+ 4625 5
= 2415 4626
imp 4627 76
all 4628
imp 4629 76
imp 4630 76
imp 4624 4631
imp 4632 76
imp 4633 727
imp 4634 76
imp 4635 76
imp 4618 4636
imp 4637 76
imp 4638 76
all 4639
imp 4640 76
imp 4641 76
all 4642
imp 4643 76
imp 4644 757
imp 4645 76
imp 4646 76
imp 296 4647
imp 4648 76
imp 4649 76
all 4650
imp 4651 76
imp 4652 76
all 4653
imp 4654 76
imp 4537 4655
all 4656
imp 4657 76
imp 4533 4658
imp 4659 76
imp 4660 76
imp 332 4661
imp 4662 76
imp 4663 76
all 4664
imp 4665 76
imp 4666 76
all 4667
imp 4668 76
imp 4669 757
imp 4670 76
imp 4671 76
imp 296 4672
imp 4673 76
imp 4674 76
all 4675
imp 4676 76
imp 4677 76
all 4678
imp 4679 76
imp 1275 4680
all 4681
imp 4682 76
imp 1271 4683
imp 4684 76
imp 4685 76
imp 332 4686
imp 4687 76
imp 4688 76
all 4689
imp 4690 76
imp 4691 76
all 4692
imp 4693 76
imp 1175 1618
imp 4695 76
imp 4696 76
all 4697
imp 4698 76
imp 4699 76
all 4700
imp 4701 76
* 967 716
s 4703
= 7 4704
imp 4705 76
all 4706
imp 4707 76
* 1 4704
+ 4709 5
= 372 4710
imp 4711 76
all 4712
imp 4713 76
imp 4714 76
imp 4708 4715
imp 4716 76
imp 4717 727
imp 4718 76
imp 4719 76
imp 4702 4720
imp 4721 76
imp 4722 76
all 4723
imp 4724 76
imp 4725 76
all 4726
imp 4727 76
imp 4728 757
imp 4729 76
imp 4730 76
imp 296 4731
imp 4732 76
imp 4733 76
all 4734
imp 4735 76
imp 4736 76
all 4737
imp 4738 76
imp 2991 4739
all 4740
imp 4741 76
imp 2987 4742
imp 4743 76
imp 4744 76
imp 332 4745
imp 4746 76
imp 4747 76
all 4748
imp 4749 76
imp 4750 76
all 4751
imp 4752 76
imp 4753 1679
imp 4754 76
imp 4755 76
imp 4694 4756
imp 4757 76
imp 4758 76
all 4759
imp 4760 76
imp 4761 76
all 4762
imp 4763 76
imp 4521 4764
all 4765
imp 1098 4334
all 4767
imp 4768 76
imp 1094 4769
imp 4770 76
imp 4771 76
imp 332 4772
imp 4773 76
imp 4774 76
all 4775
imp 4776 76
imp 4777 76
all 4778
imp 4779 76
imp 4780 757
imp 4781 76
imp 4782 76
imp 296 4783
imp 4784 76
imp 4785 76
all 4786
imp 4787 76
imp 4788 76
all 4789
imp 4790 76
imp 1079 4791
all 4792
imp 4793 76
imp 1075 4794
imp 4795 76
imp 4796 76
imp 332 4797
imp 4798 76
imp 4799 76
all 4800
imp 4801 76
imp 4802 76
all 4803
imp 4804 76
+ 1122 1
= 4806 375
imp 4807 76
all 4808
imp 4809 76
imp 4810 161
= 381 1121
imp 4812 76
all 4813
imp 4814 76
= 387 2417
v n33
= 147 4817
imp 4818 76
all 4819
imp 4820 76
imp 4821 428
all 4822
all 4823
s 4228
* 4825 5
s 4826
= 432 4827
imp 4828 76
all 4829
imp 4830 76
* 1 4827
+ 4832 200
= 17 4833
imp 4834 76
all 4835
imp 4836 76
imp 4837 76
imp 4831 4838
imp 4839 76
imp 4840 76
imp 4824 4841
imp 4842 76
imp 4843 76
imp 403 4844
imp 4845 76
imp 4846 76
all 4847
imp 4848 76
imp 4849 76
all 4850
imp 4851 76
imp 4852 543
imp 4853 76
imp 4854 76
imp 4816 4855
imp 4856 76
imp 4857 76
all 4858
imp 4859 76
imp 4860 76
all 4861
imp 4862 76
imp 4863 76
all 4864
imp 4865 76
imp 4866 76
all 4867
imp 4868 76
imp 4815 4869
imp 4870 76
imp 4811 4871
imp 4872 76
imp 4873 578
imp 4874 76
imp 4875 76
all 4876
imp 4877 76
imp 4878 700
imp 4879 76
imp 4880 76
all 4881
imp 4882 76
imp 4883 76
all 4884
imp 4885 76
* 709 2415
s 4887
= 7 4888
imp 4889 76
all 4890
imp 4891 76
* 1 4888
+ 4893 5
= 433 4894
imp 4895 76
all 4896
imp 4897 76
imp 4898 76
imp 4892 4899
imp 4900 76
imp 4901 727
imp 4902 76
imp 4903 76
imp 4886 4904
imp 4905 76
imp 4906 76
all 4907
imp 4908 76
imp 4909 76
all 4910
imp 4911 76
imp 4912 757
imp 4913 76
imp 4914 76
imp 296 4915
imp 4916 76
imp 4917 76
all 4918
imp 4919 76
imp 4920 76
all 4921
imp 4922 76
imp 1295 4923
all 4924
imp 4925 76
imp 1291 4926
imp 4927 76
imp 4928 76
imp 332 4929
imp 4930 76
imp 4931 76
all 4932
imp 4933 76
imp 4934 76
all 4935
imp 4936 76
imp 4937 757
imp 4938 76
imp 4939 76
imp 296 4940
imp 4941 76
imp 4942 76
all 4943
imp 4944 76
imp 4945 76
all 4946
imp 4947 76
imp 1275 4948
all 4949
imp 4950 76
imp 1271 4951
imp 4952 76
imp 4953 76
imp 332 4954
imp 4955 76
imp 4956 76
all 4957
imp 4958 76
imp 4959 76
all 4960
imp 4961 76
imp 2478 1618
imp 4963 76
imp 4964 76
all 4965
imp 4966 76
imp 4967 76
all 4968
imp 4969 76
* 967 372
s 4971
= 7 4972
imp 4973 76
all 4974
imp 4975 76
* 1 4972
+ 4977 5
= 1099 4978
imp 4979 76
all 4980
imp 4981 76
imp 4982 76
imp 4976 4983
imp 4984 76
imp 4985 727
imp 4986 76
imp 4987 76
imp 4970 4988
imp 4989 76
imp 4990 76
all 4991
imp 4992 76
imp 4993 76
all 4994
imp 4995 76
imp 4996 757
imp 4997 76
imp 4998 76
imp 296 4999
imp 5000 76
imp 5001 76
all 5002
imp 5003 76
imp 5004 76
all 5005
imp 5006 76
imp 1472 5007
all 5008
imp 5009 76
imp 1468 5010
imp 5011 76
imp 5012 76
imp 332 5013
imp 5014 76
imp 5015 76
all 5016
imp 5017 76
imp 5018 76
all 5019
imp 5020 76
imp 5021 1679
imp 5022 76
imp 5023 76
imp 4962 5024
imp 5025 76
imp 5026 76
all 5027
imp 5028 76
imp 5029 76
all 5030
imp 5031 76
imp 4805 5032
all 5033
all 5034
imp 1183 4636
imp 5036 76
imp 5037 76
all 5038
imp 5039 76
imp 5040 76
all 5041
imp 5042 76
imp 5043 757
imp 5044 76
imp 5045 76
imp 296 5046
imp 5047 76
imp 5048 76
all 5049
imp 5050 76
imp 5051 76
all 5052
imp 5053 76
imp 1098 5054
all 5055
imp 5056 76
imp 1094 5057
imp 5058 76
imp 5059 76
imp 332 5060
imp 5061 76
imp 5062 76
all 5063
imp 5064 76
imp 5065 76
all 5066
imp 5067 76
imp 5068 757
imp 5069 76
imp 5070 76
imp 296 5071
imp 5072 76
imp 5073 76
all 5074
imp 5075 76
imp 5076 76
all 5077
imp 5078 76
imp 1079 5079
all 5080
imp 5081 76
imp 1075 5082
imp 5083 76
imp 5084 76
imp 332 5085
imp 5086 76
imp 5087 76
all 5088
imp 5089 76
imp 5090 76
all 5091
imp 5092 76
* 709 433
s 5094
= 7 5095
imp 5096 76
all 5097
imp 5098 76
* 1 5095
+ 5100 5
= 1121 5101
imp 5102 76
all 5103
imp 5104 76
imp 5105 76
imp 5099 5106
imp 5107 76
imp 5108 727
imp 5109 76
imp 5110 76
imp 1377 5111
imp 5112 76
imp 5113 76
all 5114
imp 5115 76
imp 5116 76
all 5117
imp 5118 76
imp 5119 757
imp 5120 76
imp 5121 76
imp 296 5122
imp 5123 76
imp 5124 76
all 5125
imp 5126 76
imp 5127 76
all 5128
imp 5129 76
imp 1295 5130
all 5131
imp 5132 76
imp 1291 5133
imp 5134 76
imp 5135 76
imp 332 5136
imp 5137 76
imp 5138 76
all 5139
imp 5140 76
imp 5141 76
all 5142
imp 5143 76
imp 5144 757
imp 5145 76
imp 5146 76
imp 296 5147
imp 5148 76
imp 5149 76
all 5150
imp 5151 76
imp 5152 76
all 5153
imp 5154 76
imp 1275 5155
all 5156
imp 5157 76
imp 1271 5158
imp 5159 76
imp 5160 76
imp 332 5161
imp 5162 76
imp 5163 76
all 5164
imp 5165 76
imp 5166 76
all 5167
imp 5168 76
* 967 1099
s 5170
= 7 5171
imp 5172 76
all 5173
imp 5174 76
* 1 5171
+ 5176 5
= 637 5177
imp 5178 76
all 5179
imp 5180 76
imp 5181 76
imp 5175 5182
imp 5183 76
imp 5184 727
imp 5185 76
imp 5186 76
imp 1626 5187
imp 5188 76
imp 5189 76
all 5190
imp 5191 76
imp 5192 76
all 5193
imp 5194 76
imp 5195 757
imp 5196 76
imp 5197 76
imp 296 5198
imp 5199 76
imp 5200 76
all 5201
imp 5202 76
imp 5203 76
all 5204
imp 5205 76
imp 1472 5206
all 5207
imp 5208 76
imp 1468 5209
imp 5210 76
imp 5211 76
imp 332 5212
imp 5213 76
imp 5214 76
all 5215
imp 5216 76
imp 5217 76
all 5218
imp 5219 76
imp 5220 1679
imp 5221 76
imp 5222 76
imp 5169 5223
imp 5224 76
imp 5225 76
all 5226
imp 5227 76
imp 5228 76
all 5229
imp 5230 76
imp 5093 5231
all 5232
all 5233
all 5234
= 433 1191
imp 5236 76
all 5237
imp 5238 76
imp 5239 76
imp 1189 5240
imp 5241 76
imp 5242 727
imp 5243 76
imp 5244 76
imp 1183 5245
imp 5246 76
imp 5247 76
all 5248
imp 5249 76
imp 5250 76
all 5251
imp 5252 76
imp 5253 757
imp 5254 76
imp 5255 76
imp 296 5256
imp 5257 76
imp 5258 76
all 5259
imp 5260 76
imp 5261 76
all 5262
imp 5263 76
imp 1098 5264
all 5265
imp 5266 76
imp 1094 5267
imp 5268 76
imp 5269 76
imp 332 5270
imp 5271 76
imp 5272 76
all 5273
imp 5274 76
imp 5275 76
all 5276
imp 5277 76
imp 5278 757
imp 5279 76
imp 5280 76
imp 296 5281
imp 5282 76
imp 5283 76
all 5284
imp 5285 76
imp 5286 76
all 5287
imp 5288 76
imp 1079 5289
all 5290
imp 5291 76
imp 1075 5292
imp 5293 76
imp 5294 76
imp 332 5295
imp 5296 76
imp 5297 76
all 5298
imp 5299 76
imp 5300 76
all 5301
imp 5302 76
= 404 1385
imp 5304 76
all 5305
imp 5306 76
imp 5307 76
imp 1383 5308
imp 5309 76
imp 5310 727
imp 5311 76
imp 5312 76
imp 1377 5313
imp 5314 76
imp 5315 76
all 5316
imp 5317 76
imp 5318 76
all 5319
imp 5320 76
imp 5321 757
imp 5322 76
imp 5323 76
imp 296 5324
imp 5325 76
imp 5326 76
all 5327
imp 5328 76
imp 5329 76
all 5330
imp 5331 76
imp 1295 5332
all 5333
imp 5334 76
imp 1291 5335
imp 5336 76
imp 5337 76
imp 332 5338
imp 5339 76
imp 5340 76
all 5341
imp 5342 76
imp 5343 76
all 5344
imp 5345 76
imp 5346 757
imp 5347 76
imp 5348 76
imp 296 5349
imp 5350 76
imp 5351 76
all 5352
imp 5353 76
imp 5354 76
all 5355
imp 5356 76
imp 1275 5357
all 5358
imp 5359 76
imp 1271 5360
imp 5361 76
imp 5362 76
imp 332 5363
imp 5364 76
imp 5365 76
all 5366
imp 5367 76
imp 5368 76
all 5369
imp 5370 76
= 388 1634
imp 5372 76
all 5373
imp 5374 76
imp 5375 76
imp 1632 5376
imp 5377 76
imp 5378 727
imp 5379 76
imp 5380 76
imp 1626 5381
imp 5382 76
imp 5383 76
all 5384
imp 5385 76
imp 5386 76
all 5387
imp 5388 76
imp 5389 757
imp 5390 76
imp 5391 76
imp 296 5392
imp 5393 76
imp 5394 76
all 5395
imp 5396 76
imp 5397 76
all 5398
imp 5399 76
imp 1472 5400
all 5401
imp 5402 76
imp 1468 5403
imp 5404 76
imp 5405 76
imp 332 5406
imp 5407 76
imp 5408 76
all 5409
imp 5410 76
imp 5411 76
all 5412
imp 5413 76
imp 5414 1679
imp 5415 76
imp 5416 76
imp 5371 5417
imp 5418 76
imp 5419 76
all 5420
imp 5421 76
imp 5422 76
all 5423
imp 5424 76
imp 5303 5425
all 5426
all 5427
all 5428
all 5429
spec 1696 506 3417
spec 5430 200 5431
spec 5235 114 5432
spec 5035 114 5433
spec 4766 99 5434
spec 4507 17 5435
mp 2690 5436 3417
= 99 18
+ 99 17
= 114 5439
= 199 1081
imp 5441 76
all 5442
imp 5443 76
+ 1086 114
= 17 5445
imp 5446 76
all 5447
imp 5448 76
imp 5449 76
imp 5444 5450
imp 5451 76
imp 4605 819
imp 5453 76
imp 5454 76
all 5455
imp 5456 76
imp 5457 700
imp 5458 76
imp 5459 76
all 5460
imp 5461 76
imp 5462 76
all 5463
imp 5464 76
imp 5465 4636
imp 5466 76
imp 5467 76
all 5468
imp 5469 76
imp 5470 76
all 5471
imp 5472 76
imp 5473 757
imp 5474 76
imp 5475 76
imp 296 5476
imp 5477 76
imp 5478 76
all 5479
imp 5480 76
imp 5481 76
all 5482
imp 5483 76
imp 4537 5484
all 5485
imp 5486 76
imp 4533 5487
imp 5488 76
imp 5489 76
imp 332 5490
imp 5491 76
imp 5492 76
all 5493
imp 5494 76
imp 5495 76
all 5496
imp 5497 76
imp 5498 757
imp 5499 76
imp 5500 76
imp 296 5501
imp 5502 76
imp 5503 76
all 5504
imp 5505 76
imp 5506 76
all 5507
imp 5508 76
imp 1098 5509
all 5510
imp 5511 76
imp 5452 5512
imp 5513 76
imp 5514 76
imp 332 5515
imp 5516 76
imp 5517 76
all 5518
imp 5519 76
imp 5520 76
all 5521
imp 5522 76
= 586 716
imp 5524 76
all 5525
imp 5526 76
imp 5527 161
+ 716 1
= 5529 584
imp 5530 76
all 5531
imp 5532 76
+ 637 99
= 5534 367
= 199 3928
imp 5536 76
all 5537
imp 5538 76
+ 3933 114
= 17 5540
imp 5541 76
all 5542
imp 5543 76
imp 5544 76
imp 5539 5545
imp 5546 76
imp 5547 76
imp 3925 5548
imp 5549 76
imp 5550 76
imp 403 5551
imp 5552 76
imp 5553 76
all 5554
imp 5555 76
imp 5556 76
all 5557
imp 5558 76
imp 5559 540
imp 5560 76
imp 5561 76
imp 636 5562
imp 5563 76
imp 5564 76
imp 5535 5565
imp 5566 76
imp 5567 76
all 5568
imp 5569 76
imp 5570 76
all 5571
imp 5572 76
imp 5573 76
all 5574
imp 5575 76
imp 5576 76
all 5577
imp 5578 76
imp 5533 5579
imp 5580 76
imp 5528 5581
imp 5582 76
imp 5583 697
imp 5584 76
imp 5585 76
imp 1702 5586
imp 5587 76
imp 5588 76
all 5589
imp 5590 76
imp 5591 76
all 5592
imp 5593 76
* 932 716
s 5595
= 7 5596
imp 5597 76
all 5598
imp 5599 76
* 1 5596
+ 5601 5
= 372 5602
imp 5603 76
all 5604
imp 5605 76
imp 5606 76
imp 5600 5607
imp 5608 76
imp 5609 727
imp 5610 76
imp 5611 76
imp 5594 5612
imp 5613 76
imp 5614 76
all 5615
imp 5616 76
imp 5617 76
all 5618
imp 5619 76
imp 5620 757
imp 5621 76
imp 5622 76
imp 296 5623
imp 5624 76
imp 5625 76
all 5626
imp 5627 76
imp 5628 76
all 5629
imp 5630 76
imp 2991 5631
all 5632
imp 5633 76
imp 2987 5634
imp 5635 76
imp 5636 76
imp 332 5637
imp 5638 76
imp 5639 76
all 5640
imp 5641 76
imp 5642 76
all 5643
imp 5644 76
= 200 8
imp 5646 76
imp 5645 5647
imp 5648 76
imp 5649 76
imp 5523 5650
imp 5651 76
imp 5652 76
all 5653
imp 5654 76
imp 5655 76
all 5656
+ 507 1
s 2242
* 5659 5
s 5660
= 5658 5661
imp 5662 76
all 5663
imp 5664 76
* 1 5661
+ 5666 506
= 17 5667
imp 5668 76
all 5669
imp 5670 76
imp 5671 76
imp 5665 5672
imp 5673 76
= 7 351
imp 5675 76
all 5676
imp 5677 76
imp 3836 819
imp 5679 76
imp 5680 76
all 5681
imp 5682 76
imp 5683 700
imp 5684 76
imp 5685 76
all 5686
imp 5687 76
imp 5688 76
all 5689
imp 5690 76
imp 5691 3283
imp 5692 76
imp 5693 76
all 5694
imp 5695 76
imp 5696 76
all 5697
imp 5698 76
imp 5699 757
imp 5700 76
imp 5701 76
imp 296 5702
imp 5703 76
imp 5704 76
all 5705
imp 5706 76
imp 5707 76
all 5708
imp 5709 76
imp 3768 5710
all 5711
imp 5712 76
imp 3764 5713
imp 5714 76
imp 5715 76
imp 332 5716
imp 5717 76
imp 5718 76
all 5719
imp 5720 76
imp 5721 76
all 5722
imp 5723 76
imp 5724 757
imp 5725 76
imp 5726 76
imp 296 5727
imp 5728 76
imp 5729 76
all 5730
imp 5731 76
imp 5732 76
all 5733
imp 5734 76
imp 5678 5735
all 5736
imp 5737 76
imp 5674 5738
imp 5739 76
imp 5740 76
imp 332 5741
imp 5742 76
imp 5743 76
all 5744
imp 5745 76
imp 5746 76
all 5747
imp 5748 76
s 351
* 5750 5
s 5751
= 333 5752
imp 5753 76
all 5754
imp 5755 76
* 1 5752
+ 5757 99
= 17 5758
imp 5759 76
all 5760
imp 5761 76
imp 5762 76
imp 5756 5763
imp 5764 76
= 7 709
imp 5766 76
all 5767
imp 5768 76
imp 4284 819
imp 5770 76
imp 5771 76
all 5772
imp 5773 76
imp 5774 700
imp 5775 76
imp 5776 76
all 5777
imp 5778 76
imp 5779 76
all 5780
imp 5781 76
imp 5782 4315
imp 5783 76
imp 5784 76
all 5785
imp 5786 76
imp 5787 76
all 5788
imp 5789 76
imp 5790 757
imp 5791 76
imp 5792 76
imp 296 5793
imp 5794 76
imp 5795 76
all 5796
imp 5797 76
imp 5798 76
all 5799
imp 5800 76
imp 4216 5801
all 5802
imp 5803 76
imp 4212 5804
imp 5805 76
imp 5806 76
imp 332 5807
imp 5808 76
imp 5809 76
all 5810
imp 5811 76
imp 5812 76
all 5813
imp 5814 76
imp 5815 757
imp 5816 76
imp 5817 76
imp 296 5818
imp 5819 76
imp 5820 76
all 5821
imp 5822 76
imp 5823 76
all 5824
imp 5825 76
imp 5769 5826
all 5827
imp 5828 76
imp 5765 5829
imp 5830 76
imp 5831 76
imp 332 5832
imp 5833 76
imp 5834 76
all 5835
imp 5836 76
imp 5837 76
all 5838
imp 5839 76
= 333 3117
imp 5841 76
all 5842
imp 5843 76
+ 3122 99
= 17 5845
imp 5846 76
all 5847
imp 5848 76
imp 5849 76
imp 5844 5850
imp 5851 76
= 7 372
imp 5853 76
all 5854
imp 5855 76
imp 4873 819
imp 5857 76
imp 5858 76
all 5859
imp 5860 76
imp 5861 700
imp 5862 76
imp 5863 76
all 5864
imp 5865 76
imp 5866 76
all 5867
imp 5868 76
imp 5869 4904
imp 5870 76
imp 5871 76
all 5872
imp 5873 76
imp 5874 76
all 5875
imp 5876 76
imp 5877 757
imp 5878 76
imp 5879 76
imp 296 5880
imp 5881 76
imp 5882 76
all 5883
imp 5884 76
imp 5885 76
all 5886
imp 5887 76
imp 5856 5888
all 5889
imp 5890 76
imp 5852 5891
imp 5892 76
imp 5893 76
imp 332 5894
imp 5895 76
imp 5896 76
all 5897
imp 5898 76
imp 5899 76
all 5900
imp 5901 76
imp 5902 757
imp 5903 76
imp 5904 76
imp 296 5905
imp 5906 76
imp 5907 76
all 5908
imp 5909 76
imp 5910 76
all 5911
imp 5912 76
imp 2991 5913
all 5914
imp 5915 76
imp 982 5916
imp 5917 76
imp 5918 76
imp 332 5919
imp 5920 76
imp 5921 76
all 5922
imp 5923 76
imp 5924 76
all 5925
imp 5926 76
= 586 372
imp 5928 76
all 5929
imp 5930 76
imp 5931 161
+ 372 1
= 5933 584
imp 5934 76
all 5935
imp 5936 76
+ 388 99
= 5938 367
= 199 436
imp 5940 76
all 5941
imp 5942 76
+ 441 114
= 17 5944
imp 5945 76
all 5946
imp 5947 76
imp 5948 76
imp 5943 5949
imp 5950 76
imp 5951 76
imp 431 5952
imp 5953 76
imp 5954 76
imp 403 5955
imp 5956 76
imp 5957 76
all 5958
imp 5959 76
imp 5960 76
all 5961
imp 5962 76
imp 5963 540
imp 5964 76
imp 5965 76
imp 636 5966
imp 5967 76
imp 5968 76
imp 5939 5969
imp 5970 76
imp 5971 76
all 5972
imp 5973 76
imp 5974 76
all 5975
imp 5976 76
imp 5977 76
all 5978
imp 5979 76
imp 5980 76
all 5981
imp 5982 76
imp 5937 5983
imp 5984 76
imp 5932 5985
imp 5986 76
imp 5987 697
imp 5988 76
imp 5989 76
imp 2567 5990
imp 5991 76
imp 5992 76
all 5993
imp 5994 76
imp 5995 76
all 5996
imp 5997 76
* 1473 372
s 5999
= 7 6000
imp 6001 76
all 6002
imp 6003 76
* 1 6000
+ 6005 5
= 1099 6006
imp 6007 76
all 6008
imp 6009 76
imp 6010 76
imp 6004 6011
imp 6012 76
imp 6013 727
imp 6014 76
imp 6015 76
imp 5998 6016
imp 6017 76
imp 6018 76
all 6019
imp 6020 76
imp 6021 76
all 6022
imp 6023 76
imp 6024 757
imp 6025 76
imp 6026 76
imp 296 6027
imp 6028 76
imp 6029 76
all 6030
imp 6031 76
imp 6032 76
all 6033
imp 6034 76
imp 1295 6035
all 6036
imp 6037 76
imp 1291 6038
imp 6039 76
imp 6040 76
imp 332 6041
imp 6042 76
imp 6043 76
all 6044
imp 6045 76
imp 6046 76
all 6047
imp 6048 76
imp 6049 1679
imp 6050 76
imp 6051 76
imp 5927 6052
imp 6053 76
imp 6054 76
all 6055
imp 6056 76
imp 6057 76
all 6058
imp 6059 76
imp 5840 6060
imp 1079 5509
all 6062
imp 6063 76
imp 1075 6064
imp 6065 76
imp 6066 76
imp 332 6067
imp 6068 76
imp 6069 76
all 6070
imp 6071 76
imp 6072 76
all 6073
imp 6074 76
= 333 646
imp 6076 76
all 6077
imp 6078 76
+ 651 99
= 17 6080
imp 6081 76
all 6082
imp 6083 76
imp 6084 76
imp 6079 6085
imp 6086 76
= 7 1099
imp 6088 76
all 6089
imp 6090 76
+ 2425 1
= 6092 375
imp 6093 76
all 6094
imp 6095 76
imp 6096 161
= 381 404
imp 6098 76
all 6099
imp 6100 76
= 387 1308
v n34
= 147 6103
imp 6104 76
all 6105
imp 6106 76
imp 6107 428
all 6108
all 6109
s 4549
* 6111 5
s 6112
= 432 6113
imp 6114 76
all 6115
imp 6116 76
* 1 6113
+ 6118 200
= 17 6119
imp 6120 76
all 6121
imp 6122 76
imp 6123 76
imp 6117 6124
imp 6125 76
imp 6126 76
imp 6110 6127
imp 6128 76
imp 6129 76
imp 403 6130
imp 6131 76
imp 6132 76
all 6133
imp 6134 76
imp 6135 76
all 6136
imp 6137 76
imp 6138 543
imp 6139 76
imp 6140 76
imp 6102 6141
imp 6142 76
imp 6143 76
all 6144
imp 6145 76
imp 6146 76
all 6147
imp 6148 76
imp 6149 76
all 6150
imp 6151 76
imp 6152 76
all 6153
imp 6154 76
imp 6101 6155
imp 6156 76
imp 6097 6157
imp 6158 76
imp 6159 819
imp 6160 76
imp 6161 76
all 6162
imp 6163 76
imp 6164 700
imp 6165 76
imp 6166 76
all 6167
imp 6168 76
imp 6169 76
all 6170
imp 6171 76
imp 6172 5111
imp 6173 76
imp 6174 76
all 6175
imp 6176 76
imp 6177 76
all 6178
imp 6179 76
imp 6180 757
imp 6181 76
imp 6182 76
imp 296 6183
imp 6184 76
imp 6185 76
all 6186
imp 6187 76
imp 6188 76
all 6189
imp 6190 76
imp 6091 6191
all 6192
imp 6193 76
imp 6087 6194
imp 6195 76
imp 6196 76
imp 332 6197
imp 6198 76
imp 6199 76
all 6200
imp 6201 76
imp 6202 76
all 6203
imp 6204 76
imp 6205 757
imp 6206 76
imp 6207 76
imp 296 6208
imp 6209 76
imp 6210 76
all 6211
imp 6212 76
imp 6213 76
all 6214
imp 6215 76
imp 1275 6216
all 6217
imp 6218 76
imp 1271 6219
imp 6220 76
imp 6221 76
imp 332 6222
imp 6223 76
imp 6224 76
all 6225
imp 6226 76
imp 6227 76
all 6228
imp 6229 76
imp 1773 1618
imp 6231 76
imp 6232 76
all 6233
imp 6234 76
imp 6235 76
all 6236
imp 6237 76
imp 6238 5187
imp 6239 76
imp 6240 76
all 6241
imp 6242 76
imp 6243 76
all 6244
imp 6245 76
imp 6246 757
imp 6247 76
imp 6248 76
imp 296 6249
imp 6250 76
imp 6251 76
all 6252
imp 6253 76
imp 6254 76
all 6255
imp 6256 76
imp 4149 6257
all 6258
imp 6259 76
imp 4145 6260
imp 6261 76
imp 6262 76
imp 332 6263
imp 6264 76
imp 6265 76
all 6266
imp 6267 76
imp 6268 76
all 6269
imp 6270 76
imp 6271 1679
imp 6272 76
imp 6273 76
imp 6230 6274
imp 6275 76
imp 6276 76
all 6277
imp 6278 76
imp 6279 76
all 6280
imp 6281 76
imp 6075 6282
all 6283
imp 1098 5888
all 6285
imp 6286 76
imp 1094 6287
imp 6288 76
imp 6289 76
imp 332 6290
imp 6291 76
imp 6292 76
all 6293
imp 6294 76
imp 6295 76
all 6296
imp 6297 76
imp 6298 757
imp 6299 76
imp 6300 76
imp 296 6301
imp 6302 76
imp 6303 76
all 6304
imp 6305 76
imp 6306 76
all 6307
imp 6308 76
imp 1079 6309
all 6310
imp 6311 76
imp 1075 6312
imp 6313 76
imp 6314 76
imp 332 6315
imp 6316 76
imp 6317 76
all 6318
imp 6319 76
imp 6320 76
all 6321
imp 6322 76
+ 1316 1
= 6324 375
imp 6325 76
all 6326
imp 6327 76
imp 6328 161
= 381 1113
imp 6330 76
all 6331
imp 6332 76
= 387 3780
v n35
= 147 6335
imp 6336 76
all 6337
imp 6338 76
imp 6339 428
all 6340
all 6341
s 4817
* 6343 5
s 6344
= 432 6345
imp 6346 76
all 6347
imp 6348 76
* 1 6345
+ 6350 200
= 17 6351
imp 6352 76
all 6353
imp 6354 76
imp 6355 76
imp 6349 6356
imp 6357 76
imp 6358 76
imp 6342 6359
imp 6360 76
imp 6361 76
imp 403 6362
imp 6363 76
imp 6364 76
all 6365
imp 6366 76
imp 6367 76
all 6368
imp 6369 76
imp 6370 543
imp 6371 76
imp 6372 76
imp 6334 6373
imp 6374 76
imp 6375 76
all 6376
imp 6377 76
imp 6378 76
all 6379
imp 6380 76
imp 6381 76
all 6382
imp 6383 76
imp 6384 76
all 6385
imp 6386 76
imp 6333 6387
imp 6388 76
imp 6329 6389
imp 6390 76
imp 6391 819
imp 6392 76
imp 6393 76
all 6394
imp 6395 76
imp 6396 700
imp 6397 76
imp 6398 76
all 6399
imp 6400 76
imp 6401 76
all 6402
imp 6403 76
* 709 1121
s 6405
= 7 6406
imp 6407 76
all 6408
imp 6409 76
* 1 6406
+ 6411 5
= 404 6412
imp 6413 76
all 6414
imp 6415 76
imp 6416 76
imp 6410 6417
imp 6418 76
imp 6419 727
imp 6420 76
imp 6421 76
imp 6404 6422
imp 6423 76
imp 6424 76
all 6425
imp 6426 76
imp 6427 76
all 6428
imp 6429 76
imp 6430 757
imp 6431 76
imp 6432 76
imp 296 6433
imp 6434 76
imp 6435 76
all 6436
imp 6437 76
imp 6438 76
all 6439
imp 6440 76
imp 1295 6441
all 6442
imp 6443 76
imp 1291 6444
imp 6445 76
imp 6446 76
imp 332 6447
imp 6448 76
imp 6449 76
all 6450
imp 6451 76
imp 6452 76
all 6453
imp 6454 76
imp 6455 757
imp 6456 76
imp 6457 76
imp 296 6458
imp 6459 76
imp 6460 76
all 6461
imp 6462 76
imp 6463 76
all 6464
imp 6465 76
imp 1275 6466
all 6467
imp 6468 76
imp 1271 6469
imp 6470 76
imp 6471 76
imp 332 6472
imp 6473 76
imp 6474 76
all 6475
imp 6476 76
imp 6477 76
all 6478
imp 6479 76
imp 5683 1618
imp 6481 76
imp 6482 76
all 6483
imp 6484 76
imp 6485 76
all 6486
imp 6487 76
* 967 637
s 6489
= 7 6490
imp 6491 76
all 6492
imp 6493 76
* 1 6490
+ 6495 5
= 388 6496
imp 6497 76
all 6498
imp 6499 76
imp 6500 76
imp 6494 6501
imp 6502 76
imp 6503 727
imp 6504 76
imp 6505 76
imp 6488 6506
imp 6507 76
imp 6508 76
all 6509
imp 6510 76
imp 6511 76
all 6512
imp 6513 76
imp 6514 757
imp 6515 76
imp 6516 76
imp 296 6517
imp 6518 76
imp 6519 76
all 6520
imp 6521 76
imp 6522 76
all 6523
imp 6524 76
imp 1472 6525
all 6526
imp 6527 76
imp 1468 6528
imp 6529 76
imp 6530 76
imp 332 6531
imp 6532 76
imp 6533 76
all 6534
imp 6535 76
imp 6536 76
all 6537
imp 6538 76
imp 6539 1679
imp 6540 76
imp 6541 76
imp 6480 6542
imp 6543 76
imp 6544 76
all 6545
imp 6546 76
imp 6547 76
all 6548
imp 6549 76
imp 6323 6550
all 6551
all 6552
imp 1710 5111
imp 6554 76
imp 6555 76
all 6556
imp 6557 76
imp 6558 76
all 6559
imp 6560 76
imp 6561 757
imp 6562 76
imp 6563 76
imp 296 6564
imp 6565 76
imp 6566 76
all 6567
imp 6568 76
imp 6569 76
all 6570
imp 6571 76
imp 1098 6572
all 6573
imp 6574 76
imp 1094 6575
imp 6576 76
imp 6577 76
imp 332 6578
imp 6579 76
imp 6580 76
all 6581
imp 6582 76
imp 6583 76
all 6584
imp 6585 76
imp 6586 757
imp 6587 76
imp 6588 76
imp 296 6589
imp 6590 76
imp 6591 76
all 6592
imp 6593 76
imp 6594 76
all 6595
imp 6596 76
imp 1079 6597
all 6598
imp 6599 76
imp 1075 6600
imp 6601 76
imp 6602 76
imp 332 6603
imp 6604 76
imp 6605 76
all 6606
imp 6607 76
imp 6608 76
all 6609
imp 6610 76
* 709 404
s 6612
= 7 6613
imp 6614 76
all 6615
imp 6616 76
* 1 6613
+ 6618 5
= 1113 6619
imp 6620 76
all 6621
imp 6622 76
imp 6623 76
imp 6617 6624
imp 6625 76
imp 6626 727
imp 6627 76
imp 6628 76
imp 1781 6629
imp 6630 76
imp 6631 76
all 6632
imp 6633 76
imp 6634 76
all 6635
imp 6636 76
imp 6637 757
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
imp 1295 6648
all 6649
imp 6650 76
imp 1291 6651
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
imp 6662 757
imp 6663 76
imp 6664 76
imp 296 6665
imp 6666 76
imp 6667 76
all 6668
imp 6669 76
imp 6670 76
all 6671
imp 6672 76
imp 1275 6673
all 6674
imp 6675 76
imp 1271 6676
imp 6677 76
imp 6678 76
imp 332 6679
imp 6680 76
imp 6681 76
all 6682
imp 6683 76
imp 6684 76
all 6685
imp 6686 76
* 967 388
s 6688
= 7 6689
imp 6690 76
all 6691
imp 6692 76
* 1 6689
+ 6694 5
= 1111 6695
imp 6696 76
all 6697
imp 6698 76
imp 6699 76
imp 6693 6700
imp 6701 76
imp 6702 727
imp 6703 76
imp 6704 76
imp 1852 6705
imp 6706 76
imp 6707 76
all 6708
imp 6709 76
imp 6710 76
all 6711
imp 6712 76
imp 6713 757
imp 6714 76
imp 6715 76
imp 296 6716
imp 6717 76
imp 6718 76
all 6719
imp 6720 76
imp 6721 76
all 6722
imp 6723 76
imp 1472 6724
all 6725
imp 6726 76
imp 1468 6727
imp 6728 76
imp 6729 76
imp 332 6730
imp 6731 76
imp 6732 76
all 6733
imp 6734 76
imp 6735 76
all 6736
imp 6737 76
imp 6738 1679
imp 6739 76
imp 6740 76
imp 6687 6741
imp 6742 76
imp 6743 76
all 6744
imp 6745 76
imp 6746 76
all 6747
imp 6748 76
imp 6611 6749
all 6750
all 6751
all 6752
= 404 1191
imp 6754 76
all 6755
imp 6756 76
imp 6757 76
imp 1189 6758
imp 6759 76
imp 6760 727
imp 6761 76
imp 6762 76
imp 1710 6763
imp 6764 76
imp 6765 76
all 6766
imp 6767 76
imp 6768 76
all 6769
imp 6770 76
imp 6771 757
imp 6772 76
imp 6773 76
imp 296 6774
imp 6775 76
imp 6776 76
all 6777
imp 6778 76
imp 6779 76
all 6780
imp 6781 76
imp 1098 6782
all 6783
imp 6784 76
imp 1094 6785
imp 6786 76
imp 6787 76
imp 332 6788
imp 6789 76
imp 6790 76
all 6791
imp 6792 76
imp 6793 76
all 6794
imp 6795 76
imp 6796 757
imp 6797 76
imp 6798 76
imp 296 6799
imp 6800 76
imp 6801 76
all 6802
imp 6803 76
imp 6804 76
all 6805
imp 6806 76
imp 1079 6807
all 6808
imp 6809 76
imp 1075 6810
imp 6811 76
imp 6812 76
imp 332 6813
imp 6814 76
imp 6815 76
all 6816
imp 6817 76
imp 6818 76
all 6819
imp 6820 76
= 2417 1385
imp 6822 76
all 6823
imp 6824 76
imp 6825 76
imp 1383 6826
imp 6827 76
imp 6828 727
imp 6829 76
imp 6830 76
imp 1781 6831
imp 6832 76
imp 6833 76
all 6834
imp 6835 76
imp 6836 76
all 6837
imp 6838 76
imp 6839 757
imp 6840 76
imp 6841 76
imp 296 6842
imp 6843 76
imp 6844 76
all 6845
imp 6846 76
imp 6847 76
all 6848
imp 6849 76
imp 1295 6850
all 6851
imp 6852 76
imp 1291 6853
imp 6854 76
imp 6855 76
imp 332 6856
imp 6857 76
imp 6858 76
all 6859
imp 6860 76
imp 6861 76
all 6862
imp 6863 76
imp 6864 757
imp 6865 76
imp 6866 76
imp 296 6867
imp 6868 76
imp 6869 76
all 6870
imp 6871 76
imp 6872 76
all 6873
imp 6874 76
imp 1275 6875
all 6876
imp 6877 76
imp 1271 6878
imp 6879 76
imp 6880 76
imp 332 6881
imp 6882 76
imp 6883 76
all 6884
imp 6885 76
imp 6886 76
all 6887
imp 6888 76
= 2415 1634
imp 6890 76
all 6891
imp 6892 76
imp 6893 76
imp 1632 6894
imp 6895 76
imp 6896 727
imp 6897 76
imp 6898 76
imp 1852 6899
imp 6900 76
imp 6901 76
all 6902
imp 6903 76
imp 6904 76
all 6905
imp 6906 76
imp 6907 757
imp 6908 76
imp 6909 76
imp 296 6910
imp 6911 76
imp 6912 76
all 6913
imp 6914 76
imp 6915 76
all 6916
imp 6917 76
imp 1472 6918
all 6919
imp 6920 76
imp 1468 6921
imp 6922 76
imp 6923 76
imp 332 6924
imp 6925 76
imp 6926 76
all 6927
imp 6928 76
imp 6929 76
all 6930
imp 6931 76
imp 6932 1679
imp 6933 76
imp 6934 76
imp 6889 6935
imp 6936 76
imp 6937 76
all 6938
imp 6939 76
imp 6940 76
all 6941
imp 6942 76
imp 6821 6943
all 6944
all 6945
all 6946
all 6947
spec 1902 375 3417
spec 6948 584 6949
spec 6753 506 6950
spec 6553 506 6951
spec 6284 200 6952
spec 6061 99 6953
mp 5749 6954 3417
+ 114 99
= 200 6956
+ 200 114
= 506 6958
* 201 1099
s 6960
= 147 6961
imp 6962 76
all 6963
imp 6964 76
* 1 6961
+ 6966 17
= 637 6967
imp 6968 76
all 6969
imp 6970 76
imp 6971 76
imp 6965 6972
imp 6973 76
= 374 200
imp 6975 76
all 6976
imp 6977 76
imp 6978 161
= 918 372
imp 6980 76
all 6981
imp 6982 76
= 923 388
imp 461 997
imp 6985 76
imp 6986 76
imp 6984 6987
imp 6988 76
imp 6989 76
all 6990
imp 6991 76
imp 6992 76
all 6993
imp 6994 76
imp 6995 76
all 6996
imp 6997 76
imp 6998 76
all 6999
imp 7000 76
imp 6983 7001
imp 7002 76
imp 6979 7003
imp 7004 76
imp 7005 727
imp 7006 76
imp 7007 76
imp 6974 7008
imp 7009 76
imp 7010 76
all 7011
imp 7012 76
imp 7013 76
all 7014
imp 7015 76
imp 7016 757
imp 7017 76
imp 7018 76
imp 296 7019
imp 7020 76
imp 7021 76
all 7022
imp 7023 76
imp 7024 76
all 7025
imp 7026 76
imp 1295 7027
all 7028
imp 7029 76
imp 2173 7030
imp 7031 76
imp 7032 76
imp 332 7033
imp 7034 76
imp 7035 76
all 7036
imp 7037 76
imp 7038 76
all 7039
imp 7040 76
* 1276 470
s 7042
= 147 7043
imp 7044 76
all 7045
imp 7046 76
* 1 7043
+ 7048 17
= 598 7049
imp 7050 76
all 7051
imp 7052 76
imp 7053 76
imp 7047 7054
imp 7055 76
+ 609 1
= 7057 587
imp 7058 76
all 7059
imp 7060 76
imp 7061 161
= 593 608
imp 7063 76
all 7064
imp 7065 76
= 599 462
= 432 1566
imp 7068 76
all 7069
imp 7070 76
+ 1571 200
= 17 7072
imp 7073 76
all 7074
imp 7075 76
imp 7076 76
imp 7071 7077
imp 7078 76
imp 7079 76
imp 1564 7080
imp 7081 76
imp 7082 76
imp 403 7083
imp 7084 76
imp 7085 76
all 7086
imp 7087 76
imp 7088 76
all 7089
imp 7090 76
imp 7091 674
imp 7092 76
imp 7093 76
imp 7067 7094
imp 7095 76
imp 7096 76
all 7097
imp 7098 76
imp 7099 76
all 7100
imp 7101 76
imp 7102 76
all 7103
imp 7104 76
imp 7105 76
all 7106
imp 7107 76
imp 7066 7108
imp 7109 76
imp 7062 7110
imp 7111 76
imp 7112 727
imp 7113 76
imp 7114 76
imp 7056 7115
imp 7116 76
imp 7117 76
all 7118
imp 7119 76
imp 7120 76
all 7121
imp 7122 76
= 506 8
imp 7124 76
imp 7123 7125
imp 7126 76
imp 7127 76
imp 7041 7128
imp 7129 76
imp 7130 76
all 7131
imp 7132 76
imp 7133 76
all 7134
s 709
* 7136 5
s 7137
= 586 7138
imp 7139 76
all 7140
imp 7141 76
* 1 7138
+ 7143 584
= 17 7144
imp 7145 76
all 7146
imp 7147 76
imp 7148 76
imp 7142 7149
imp 7150 76
= 7 967
imp 7152 76
all 7153
imp 7154 76
* 201 716
s 7156
= 147 7157
imp 7158 76
all 7159
imp 7160 76
* 1 7157
+ 7162 17
= 372 7163
imp 7164 76
all 7165
imp 7166 76
imp 7167 76
imp 7161 7168
imp 7169 76
= 1474 200
imp 7171 76
all 7172
imp 7173 76
imp 7174 161
= 918 462
imp 7176 76
all 7177
imp 7178 76
= 923 1099
imp 1519 997
imp 7181 76
imp 7182 76
imp 7180 7183
imp 7184 76
imp 7185 76
all 7186
imp 7187 76
imp 7188 76
all 7189
imp 7190 76
imp 7191 76
all 7192
imp 7193 76
imp 7194 76
all 7195
imp 7196 76
imp 7179 7197
imp 7198 76
imp 7175 7199
imp 7200 76
imp 7201 727
imp 7202 76
imp 7203 76
imp 7170 7204
imp 7205 76
imp 7206 76
all 7207
imp 7208 76
imp 7209 76
all 7210
imp 7211 76
imp 7212 757
imp 7213 76
imp 7214 76
imp 296 7215
imp 7216 76
imp 7217 76
all 7218
imp 7219 76
imp 7220 76
all 7221
imp 7222 76
imp 7155 7223
all 7224
imp 7225 76
imp 7151 7226
imp 7227 76
imp 7228 76
imp 332 7229
imp 7230 76
imp 7231 76
all 7232
imp 7233 76
imp 7234 76
all 7235
imp 7236 76
s 967
* 7238 5
s 7239
= 333 7240
imp 7241 76
all 7242
imp 7243 76
* 1 7240
+ 7245 99
= 17 7246
imp 7247 76
all 7248
imp 7249 76
imp 7250 76
imp 7244 7251
imp 7252 76
= 7 1276
imp 7254 76
all 7255
imp 7256 76
* 201 372
s 7258
= 147 7259
imp 7260 76
all 7261
imp 7262 76
* 1 7259
+ 7264 17
= 1099 7265
imp 7266 76
all 7267
imp 7268 76
imp 7269 76
imp 7263 7270
imp 7271 76
= 3908 200
imp 7273 76
all 7274
imp 7275 76
imp 7276 161
= 918 716
imp 7278 76
all 7279
imp 7280 76
= 923 637
imp 3953 997
imp 7283 76
imp 7284 76
imp 7282 7285
imp 7286 76
imp 7287 76
all 7288
imp 7289 76
imp 7290 76
all 7291
imp 7292 76
imp 7293 76
all 7294
imp 7295 76
imp 7296 76
all 7297
imp 7298 76
imp 7281 7299
imp 7300 76
imp 7277 7301
imp 7302 76
imp 7303 727
imp 7304 76
imp 7305 76
imp 7272 7306
imp 7307 76
imp 7308 76
all 7309
imp 7310 76
imp 7311 76
all 7312
imp 7313 76
imp 7314 757
imp 7315 76
imp 7316 76
imp 296 7317
imp 7318 76
imp 7319 76
all 7320
imp 7321 76
imp 7322 76
all 7323
imp 7324 76
imp 7257 7325
all 7326
imp 7327 76
imp 7253 7328
imp 7329 76
imp 7330 76
imp 332 7331
imp 7332 76
imp 7333 76
all 7334
imp 7335 76
imp 7336 76
all 7337
imp 7338 76
= 199 611
imp 7340 76
all 7341
imp 7342 76
+ 616 114
= 17 7344
imp 7345 76
all 7346
imp 7347 76
imp 7348 76
imp 7343 7349
imp 7350 76
* 201 637
s 7352
= 147 7353
imp 7354 76
all 7355
imp 7356 76
* 1 7353
+ 7358 17
= 388 7359
imp 7360 76
all 7361
imp 7362 76
imp 7363 76
imp 7357 7364
imp 7365 76
= 1101 200
imp 7367 76
all 7368
imp 7369 76
imp 7370 161
= 918 1099
imp 7372 76
all 7373
imp 7374 76
= 923 1111
imp 1149 997
imp 7377 76
imp 7378 76
imp 7376 7379
imp 7380 76
imp 7381 76
all 7382
imp 7383 76
imp 7384 76
all 7385
imp 7386 76
imp 7387 76
all 7388
imp 7389 76
imp 7390 76
all 7391
imp 7392 76
imp 7375 7393
imp 7394 76
imp 7371 7395
imp 7396 76
imp 7397 727
imp 7398 76
imp 7399 76
imp 7366 7400
imp 7401 76
imp 7402 76
all 7403
imp 7404 76
imp 7405 76
all 7406
imp 7407 76
imp 7408 757
imp 7409 76
imp 7410 76
imp 296 7411
imp 7412 76
imp 7413 76
all 7414
imp 7415 76
imp 7416 76
all 7417
imp 7418 76
imp 4149 7419
all 7420
imp 7421 76
imp 7351 7422
imp 7423 76
imp 7424 76
imp 332 7425
imp 7426 76
imp 7427 76
all 7428
imp 7429 76
imp 7430 76
all 7431
imp 7432 76
= 147 4052
imp 7434 76
all 7435
imp 7436 76
+ 4057 17
= 462 7438
imp 7439 76
all 7440
imp 7441 76
imp 7442 76
imp 7437 7443
imp 7444 76
+ 471 1
= 7446 608
imp 7447 76
all 7448
imp 7449 76
imp 7450 161
= 1551 470
imp 7452 76
all 7453
imp 7454 76
= 1556 716
= 147 1111
imp 7457 76
all 7458
imp 7459 76
imp 7460 428
all 7461
all 7462
* 2404 5
s 7464
= 432 7465
imp 7466 76
all 7467
imp 7468 76
* 1 7465
+ 7470 200
= 17 7471
imp 7472 76
all 7473
imp 7474 76
imp 7475 76
imp 7469 7476
imp 7477 76
imp 7478 76
imp 7463 7479
imp 7480 76
imp 7481 76
imp 403 7482
imp 7483 76
imp 7484 76
all 7485
imp 7486 76
imp 7487 76
all 7488
imp 7489 76
imp 7490 1594
imp 7491 76
imp 7492 76
imp 7456 7493
imp 7494 76
imp 7495 76
all 7496
imp 7497 76
imp 7498 76
all 7499
imp 7500 76
imp 7501 76
all 7502
imp 7503 76
imp 7504 76
all 7505
imp 7506 76
imp 7455 7507
imp 7508 76
imp 7451 7509
imp 7510 76
imp 7511 727
imp 7512 76
imp 7513 76
imp 7445 7514
imp 7515 76
imp 7516 76
all 7517
imp 7518 76
imp 7519 76
all 7520
imp 7521 76
imp 7522 1679
imp 7523 76
imp 7524 76
imp 7433 7525
imp 7526 76
imp 7527 76
all 7528
imp 7529 76
imp 7530 76
all 7531
imp 7532 76
imp 7339 7533
imp 1079 7027
all 7535
imp 7536 76
imp 1075 7537
imp 7538 76
imp 7539 76
imp 332 7540
imp 7541 76
imp 7542 76
all 7543
imp 7544 76
imp 7545 76
all 7546
imp 7547 76
* 201 388
s 7549
= 147 7550
imp 7551 76
all 7552
imp 7553 76
* 1 7550
+ 7555 17
= 1111 7556
imp 7557 76
all 7558
imp 7559 76
imp 7560 76
imp 7554 7561
imp 7562 76
= 2405 200
imp 7564 76
all 7565
imp 7566 76
imp 7567 161
= 918 637
imp 7569 76
all 7570
imp 7571 76
= 923 2415
imp 2452 997
imp 7574 76
imp 7575 76
imp 7573 7576
imp 7577 76
imp 7578 76
all 7579
imp 7580 76
imp 7581 76
all 7582
imp 7583 76
imp 7584 76
all 7585
imp 7586 76
imp 7587 76
all 7588
imp 7589 76
imp 7572 7590
imp 7591 76
imp 7568 7592
imp 7593 76
imp 7594 727
imp 7595 76
imp 7596 76
imp 7563 7597
imp 7598 76
imp 7599 76
all 7600
imp 7601 76
imp 7602 76
all 7603
imp 7604 76
imp 7605 757
imp 7606 76
imp 7607 76
imp 296 7608
imp 7609 76
imp 7610 76
all 7611
imp 7612 76
imp 7613 76
all 7614
imp 7615 76
imp 1275 7616
all 7617
imp 7618 76
imp 1271 7619
imp 7620 76
imp 7621 76
imp 332 7622
imp 7623 76
imp 7624 76
all 7625
imp 7626 76
imp 7627 76
all 7628
imp 7629 76
* 507 462
s 7631
= 147 7632
imp 7633 76
all 7634
imp 7635 76
* 1 7632
+ 7637 17
= 716 7638
imp 7639 76
all 7640
imp 7641 76
imp 7642 76
imp 7636 7643
imp 7644 76
= 2768 506
imp 7646 76
all 7647
imp 7648 76
imp 7649 161
= 2148 598
imp 7651 76
all 7652
imp 7653 76
= 2153 372
imp 2812 2188
imp 7656 76
imp 7657 76
imp 7655 7658
imp 7659 76
imp 7660 76
all 7661
imp 7662 76
imp 7663 76
all 7664
imp 7665 76
imp 7666 76
all 7667
imp 7668 76
imp 7669 76
all 7670
imp 7671 76
imp 7654 7672
imp 7673 76
imp 7650 7674
imp 7675 76
imp 7676 727
imp 7677 76
imp 7678 76
imp 7645 7679
imp 7680 76
imp 7681 76
all 7682
imp 7683 76
imp 7684 76
all 7685
imp 7686 76
imp 7687 1679
imp 7688 76
imp 7689 76
imp 7630 7690
imp 7691 76
imp 7692 76
all 7693
imp 7694 76
imp 7695 76
all 7696
imp 7697 76
imp 7548 7698
all 7699
imp 7366 1987
imp 7701 76
imp 7702 76
all 7703
imp 7704 76
imp 7705 76
all 7706
imp 7707 76
imp 7708 757
imp 7709 76
imp 7710 76
imp 296 7711
imp 7712 76
imp 7713 76
all 7714
imp 7715 76
imp 7716 76
all 7717
imp 7718 76
imp 1079 7719
all 7720
imp 7721 76
imp 1075 7722
imp 7723 76
imp 7724 76
imp 332 7725
imp 7726 76
imp 7727 76
all 7728
imp 7729 76
imp 7730 76
all 7731
imp 7732 76
* 201 1111
s 7734
= 147 7735
imp 7736 76
all 7737
imp 7738 76
* 1 7735
+ 7740 17
= 2415 7741
imp 7742 76
all 7743
imp 7744 76
imp 7745 76
imp 7739 7746
imp 7747 76
imp 7748 2094
imp 7749 76
imp 7750 76
all 7751
imp 7752 76
imp 7753 76
all 7754
imp 7755 76
imp 7756 757
imp 7757 76
imp 7758 76
imp 296 7759
imp 7760 76
imp 7761 76
all 7762
imp 7763 76
imp 7764 76
all 7765
imp 7766 76
imp 1275 7767
all 7768
imp 7769 76
imp 1271 7770
imp 7771 76
imp 7772 76
imp 332 7773
imp 7774 76
imp 7775 76
all 7776
imp 7777 76
imp 7778 76
all 7779
imp 7780 76
* 507 716
s 7782
= 147 7783
imp 7784 76
all 7785
imp 7786 76
* 1 7783
+ 7788 17
= 372 7789
imp 7790 76
all 7791
imp 7792 76
imp 7793 76
imp 7787 7794
imp 7795 76
imp 7796 2212
imp 7797 76
imp 7798 76
all 7799
imp 7800 76
imp 7801 76
all 7802
imp 7803 76
imp 7804 1679
imp 7805 76
imp 7806 76
imp 7781 7807
imp 7808 76
imp 7809 76
all 7810
imp 7811 76
imp 7812 76
all 7813
imp 7814 76
imp 7733 7815
all 7816
all 7817
= 1111 1911
imp 7819 76
all 7820
imp 7821 76
imp 7822 76
imp 1909 7823
imp 7824 76
imp 7825 1987
imp 7826 76
imp 7827 76
all 7828
imp 7829 76
imp 7830 76
all 7831
imp 7832 76
imp 7833 757
imp 7834 76
imp 7835 76
imp 296 7836
imp 7837 76
imp 7838 76
all 7839
imp 7840 76
imp 7841 76
all 7842
imp 7843 76
imp 1079 7844
all 7845
imp 7846 76
imp 1075 7847
imp 7848 76
imp 7849 76
imp 332 7850
imp 7851 76
imp 7852 76
all 7853
imp 7854 76
imp 7855 76
all 7856
imp 7857 76
= 433 2028
imp 7859 76
all 7860
imp 7861 76
imp 7862 76
imp 2026 7863
imp 7864 76
imp 7865 2094
imp 7866 76
imp 7867 76
all 7868
imp 7869 76
imp 7870 76
all 7871
imp 7872 76
imp 7873 757
imp 7874 76
imp 7875 76
imp 296 7876
imp 7877 76
imp 7878 76
all 7879
imp 7880 76
imp 7881 76
all 7882
imp 7883 76
imp 1275 7884
all 7885
imp 7886 76
imp 1271 7887
imp 7888 76
imp 7889 76
imp 332 7890
imp 7891 76
imp 7892 76
all 7893
imp 7894 76
imp 7895 76
all 7896
imp 7897 76
= 1099 2135
imp 7899 76
all 7900
imp 7901 76
imp 7902 76
imp 2133 7903
imp 7904 76
imp 7905 2212
imp 7906 76
imp 7907 76
all 7908
imp 7909 76
imp 7910 76
all 7911
imp 7912 76
imp 7913 1679
imp 7914 76
imp 7915 76
imp 7898 7916
imp 7917 76
imp 7918 76
all 7919
imp 7920 76
imp 7921 76
all 7922
imp 7923 76
imp 7858 7924
all 7925
all 7926
all 7927
spec 2236 367 3417
spec 7928 350 7929
spec 7818 375 7930
spec 7700 584 7931
spec 7534 114 7932
mp 7237 7933 3417
+ 506 200
= 584 7935
+ 584 506
= 375 7937
= 200 122
= 114 25
+ 375 584
= 1 7941
= 1 350
refl 375
law 7944
subst 7943 375 6958 3417 7945
+ 1 584
= 7935 7947
= 1 375
refl 584
law 7950
subst 7949 584 5439 3417 7951
+ 6956 1
= 7935 7953
= 1 584
refl 506
law 7956
subst 7955 506 8 3417 7957
= 7935 1
+ 5439 8
+ 122 25
+ 120 122
= 7962 1
+ 17 99
+ 5 7964
+ 1 7965
+ 6956 18
= 1 7967
= 7967 1
+ 7964 13
+ 99 114
+ 5 17
+ 7971 7972
= 7973 1
+ 5 99
+ 1 7975
+ 17 7976
+ 17 114
+ 5 7978
+ 99 7979
= 7980 1
+ 17 7975
+ 1 7982
+ 99 7978
+ 5 7984
= 7985 8
+ 99 25
+ 17 100
= 7987 7988
+ 114 8
+ 5 115
= 7990 7991
all 7992
spec 34 17 3417
spec 7993 5 7994
spec 7989 99 7995
refl 7983
law 7997
subst 7986 7982 7965 7996 7998
+ 99 8
+ 5 100
= 8000 8001
spec 7993 1 7994
spec 8002 7975 8003
subst 7981 7983 7966 7999 8004
+ 99 13
+ 17 8006
+ 114 7972
+ 99 8008
= 8009 100
= 8008 1
+ 1 122
+ 5 120
= 8013 8
+ 1 114
= 115 8015
spec 15 99 3417
spec 8016 5 8017
refl 8012
law 8019
subst 8014 122 7975 8018 8020
+ 200 8
+ 5 918
= 8022 8023
all 8024
spec 34 99 3417
spec 8025 1 8026
spec 7992 5 8027
subst 8011 8012 7976 8021 8028
refl 8007
law 8030
subst 8010 8006 7976 8029 8031
+ 7971 1
+ 99 115
= 8033 8034
+ 114 5
+ 8036 1
= 8037 7990
all 8038
spec 23 17 3417
spec 8039 99 8040
spec 8035 13 8041
subst 7974 8007 7977 8032 8042
subst 7974 7977 7966 8005 8043
+ 7964 8
+ 7971 18
= 8046 8033
= 25 42
spec 15 5 3417
spec 8048 1 8049
refl 8045
law 8051
subst 8047 8 13 8050 8052
+ 1 18
= 7967 8054
spec 8016 17 8017
refl 7960
law 8057
subst 8055 5439 7964 8056 8058
subst 7969 8045 7970 8053 8059
subst 7969 7970 7966 8044 8060
subst 7968 7960 7966 8061 8058
+ 7975 42
+ 7978 7975
= 8064 1
+ 1 7964
+ 5 8066
all 8002
spec 34 5 3417
spec 8068 1 8069
spec 32 7964 8070
+ 99 42
+ 5 8072
+ 114 7975
+ 17 8074
= 8075 25
= 8074 1
+ 1 5439
+ 5 6956
= 8079 8
refl 8078
law 8081
subst 8080 5439 7964 8056 8082
spec 7992 17 8027
subst 8077 8078 8066 8083 8084
refl 8073
law 8086
subst 8076 8072 8066 8085 8087
+ 7978 1
+ 17 115
= 8089 8090
+ 122 1
= 8092 8000
all 8093
spec 23 5 3417
spec 8094 99 8095
spec 8091 42 8096
subst 8065 8073 8067 8088 8097
subst 8065 8067 7966 8071 8098
+ 7975 25
+ 7978 122
= 8101 8089
+ 1 99
= 100 8103
spec 15 17 3417
spec 8104 1 8105
refl 8100
law 8107
subst 8102 25 42 8106 8108
= 7962 8012
refl 7961
law 8111
subst 8110 122 7975 8018 8112
subst 7963 8100 8063 8109 8113
subst 7963 8063 7966 8099 8114
subst 7963 7966 7960 8062 8115
+ 1 200
= 8117 7962
= 1 506
refl 200
law 8120
subst 8119 200 122 3417 8121
= 121 7962
= 1 200
refl 114
law 8125
subst 8124 114 25 3417 8126
subst 8123 25 114 8127 8112
subst 8118 122 200 8122 8128
subst 7959 7961 7960 8116 8129
refl 6958
law 8131
subst 7959 6958 7960 8130 8132
subst 7954 8 506 7958 8133
subst 7948 5439 584 7952 8134
subst 7942 6958 375 7946 8135
intro 8136
= 586 1099
imp 8138 76
all 8139
imp 8140 76
imp 8141 161
+ 1099 1
= 8143 584
imp 8144 76
all 8145
imp 8146 76
+ 1111 99
= 8148 367
= 199 1124
imp 8150 76
all 8151
imp 8152 76
+ 1129 114
= 17 8154
imp 8155 76
all 8156
imp 8157 76
imp 8158 76
imp 8153 8159
imp 8160 76
imp 8161 76
imp 1120 8162
imp 8163 76
imp 8164 76
imp 403 8165
imp 8166 76
imp 8167 76
all 8168
imp 8169 76
imp 8170 76
all 8171
imp 8172 76
imp 8173 540
imp 8174 76
imp 8175 76
imp 636 8176
imp 8177 76
imp 8178 76
imp 8149 8179
imp 8180 76
imp 8181 76
all 8182
imp 8183 76
imp 8184 76
all 8185
imp 8186 76
imp 8187 76
all 8188
imp 8189 76
imp 8190 76
all 8191
imp 8192 76
imp 8147 8193
imp 8194 76
imp 8142 8195
imp 8196 76
imp 8197 697
imp 8198 76
imp 8199 76
imp 1773 8200
imp 8201 76
imp 8202 76
all 8203
imp 8204 76
imp 8205 76
all 8206
imp 8207 76
* 3115 1099
s 8209
= 7 8210
imp 8211 76
all 8212
imp 8213 76
* 1 8210
+ 8215 5
= 637 8216
imp 8217 76
all 8218
imp 8219 76
imp 8220 76
imp 8214 8221
imp 8222 76
imp 8223 727
imp 8224 76
imp 8225 76
imp 8208 8226
imp 8227 76
imp 8228 76
all 8229
imp 8230 76
imp 8231 76
all 8232
imp 8233 76
imp 8234 757
imp 8235 76
imp 8236 76
imp 296 8237
imp 8238 76
imp 8239 76
all 8240
imp 8241 76
imp 8242 76
all 8243
imp 8244 76
imp 4149 8245
all 8246
imp 8247 76
imp 624 8248
imp 8249 76
imp 8250 76
imp 332 8251
imp 8252 76
imp 8253 76
all 8254
imp 8255 76
imp 8256 76
all 8257
imp 8258 76
= 586 611
imp 8260 76
all 8261
imp 8262 76
+ 616 584
= 17 8264
imp 8265 76
all 8266
imp 8267 76
imp 8268 76
imp 8263 8269
imp 8270 76
imp 1369 8200
imp 8272 76
imp 8273 76
all 8274
imp 8275 76
imp 8276 76
all 8277
imp 8278 76
imp 8279 8226
imp 8280 76
imp 8281 76
all 8282
imp 8283 76
imp 8284 76
all 8285
imp 8286 76
imp 8287 757
imp 8288 76
imp 8289 76
imp 296 8290
imp 8291 76
imp 8292 76
all 8293
imp 8294 76
imp 8295 76
all 8296
imp 8297 76
imp 4149 8298
all 8299
imp 8300 76
imp 8271 8301
imp 8302 76
imp 8303 76
imp 332 8304
imp 8305 76
imp 8306 76
all 8307
imp 8308 76
imp 8309 76
all 8310
imp 8311 76
= 1919 709
imp 8313 76
all 8314
imp 8315 76
= 3097 967
imp 8317 76
all 8318
imp 8319 76
= 2317 473
imp 8321 76
all 8322
imp 8323 76
+ 478 375
= 17 8325
imp 8326 76
all 8327
imp 8328 76
imp 8329 76
imp 8324 8330
imp 8331 76
= 586 637
imp 8333 76
all 8334
imp 8335 76
imp 8336 161
+ 637 1
= 8338 584
imp 8339 76
all 8340
imp 8341 76
+ 2415 99
= 8343 367
= 199 2427
imp 8345 76
all 8346
imp 8347 76
+ 2432 114
= 17 8349
imp 8350 76
all 8351
imp 8352 76
imp 8353 76
imp 8348 8354
imp 8355 76
imp 8356 76
imp 2424 8357
imp 8358 76
imp 8359 76
imp 403 8360
imp 8361 76
imp 8362 76
all 8363
imp 8364 76
imp 8365 76
all 8366
imp 8367 76
imp 8368 540
imp 8369 76
imp 8370 76
imp 636 8371
imp 8372 76
imp 8373 76
imp 8344 8374
imp 8375 76
imp 8376 76
all 8377
imp 8378 76
imp 8379 76
all 8380
imp 8381 76
imp 8382 76
all 8383
imp 8384 76
imp 8385 76
all 8386
imp 8387 76
imp 8342 8388
imp 8389 76
imp 8337 8390
imp 8391 76
imp 8392 697
imp 8393 76
imp 8394 76
imp 3841 8395
imp 8396 76
imp 8397 76
all 8398
imp 8399 76
imp 8400 76
all 8401
imp 8402 76
* 373 637
s 8404
= 7 8405
imp 8406 76
all 8407
imp 8408 76
* 1 8405
+ 8410 5
= 388 8411
imp 8412 76
all 8413
imp 8414 76
imp 8415 76
imp 8409 8416
imp 8417 76
imp 8418 727
imp 8419 76
imp 8420 76
imp 8403 8421
imp 8422 76
imp 8423 76
all 8424
imp 8425 76
imp 8426 76
all 8427
imp 8428 76
imp 8429 757
imp 8430 76
imp 8431 76
imp 296 8432
imp 8433 76
imp 8434 76
all 8435
imp 8436 76
imp 8437 76
all 8438
imp 8439 76
imp 3768 8440
all 8441
imp 8442 76
imp 8332 8443
imp 8444 76
imp 8445 76
imp 332 8446
imp 8447 76
imp 8448 76
all 8449
imp 8450 76
imp 8451 76
all 8452
imp 8453 76
= 5658 473
imp 8455 76
all 8456
imp 8457 76
+ 478 506
= 17 8459
imp 8460 76
all 8461
imp 8462 76
imp 8463 76
imp 8458 8464
imp 8465 76
imp 5683 8395
imp 8467 76
imp 8468 76
all 8469
imp 8470 76
imp 8471 76
all 8472
imp 8473 76
imp 8474 8421
imp 8475 76
imp 8476 76
all 8477
imp 8478 76
imp 8479 76
all 8480
imp 8481 76
imp 8482 757
imp 8483 76
imp 8484 76
imp 296 8485
imp 8486 76
imp 8487 76
all 8488
imp 8489 76
imp 8490 76
all 8491
imp 8492 76
imp 3768 8493
all 8494
imp 8495 76
imp 8466 8496
imp 8497 76
imp 8498 76
imp 332 8499
imp 8500 76
imp 8501 76
all 8502
imp 8503 76
imp 8504 76
all 8505
imp 8506 76
= 200 100
imp 7522 8508
imp 8507 8509
imp 8454 8510
imp 8320 8511
= 2036 1276
imp 8513 76
all 8514
imp 8515 76
= 912 934
imp 8517 76
all 8518
imp 8519 76
+ 939 350
= 17 8521
imp 8522 76
all 8523
imp 8524 76
imp 8525 76
imp 8520 8526
imp 8527 76
= 586 388
imp 8529 76
all 8530
imp 8531 76
imp 8532 161
+ 388 1
= 8534 584
imp 8535 76
all 8536
imp 8537 76
+ 433 99
= 8539 367
= 199 1318
imp 8541 76
all 8542
imp 8543 76
+ 1323 114
= 17 8545
imp 8546 76
all 8547
imp 8548 76
imp 8549 76
imp 8544 8550
imp 8551 76
imp 8552 76
imp 1315 8553
imp 8554 76
imp 8555 76
imp 403 8556
imp 8557 76
imp 8558 76
all 8559
imp 8560 76
imp 8561 76
all 8562
imp 8563 76
imp 8564 540
imp 8565 76
imp 8566 76
imp 636 8567
imp 8568 76
imp 8569 76
imp 8540 8570
imp 8571 76
imp 8572 76
all 8573
imp 8574 76
imp 8575 76
all 8576
imp 8577 76
imp 8578 76
all 8579
imp 8580 76
imp 8581 76
all 8582
imp 8583 76
imp 8538 8584
imp 8585 76
imp 8533 8586
imp 8587 76
imp 8588 697
imp 8589 76
imp 8590 76
imp 4289 8591
imp 8592 76
imp 8593 76
all 8594
imp 8595 76
imp 8596 76
all 8597
imp 8598 76
* 1100 388
s 8600
= 7 8601
imp 8602 76
all 8603
imp 8604 76
* 1 8601
+ 8606 5
= 1111 8607
imp 8608 76
all 8609
imp 8610 76
imp 8611 76
imp 8605 8612
imp 8613 76
imp 8614 727
imp 8615 76
imp 8616 76
imp 8599 8617
imp 8618 76
imp 8619 76
all 8620
imp 8621 76
imp 8622 76
all 8623
imp 8624 76
imp 8625 757
imp 8626 76
imp 8627 76
imp 296 8628
imp 8629 76
imp 8630 76
all 8631
imp 8632 76
imp 8633 76
all 8634
imp 8635 76
imp 4216 8636
all 8637
imp 8638 76
imp 8528 8639
imp 8640 76
imp 8641 76
imp 332 8642
imp 8643 76
imp 8644 76
all 8645
imp 8646 76
imp 8647 76
all 8648
imp 8649 76
= 199 934
imp 8651 76
all 8652
imp 8653 76
+ 939 114
= 17 8655
imp 8656 76
all 8657
imp 8658 76
imp 8659 76
imp 8654 8660
imp 8661 76
imp 5774 8591
imp 8663 76
imp 8664 76
all 8665
imp 8666 76
imp 8667 76
all 8668
imp 8669 76
imp 8670 8617
imp 8671 76
imp 8672 76
all 8673
imp 8674 76
imp 8675 76
all 8676
imp 8677 76
imp 8678 757
imp 8679 76
imp 8680 76
imp 296 8681
imp 8682 76
imp 8683 76
all 8684
imp 8685 76
imp 8686 76
all 8687
imp 8688 76
imp 4216 8689
all 8690
imp 8691 76
imp 8662 8692
imp 8693 76
imp 8694 76
imp 332 8695
imp 8696 76
imp 8697 76
all 8698
imp 8699 76
imp 8700 76
all 8701
imp 8702 76
= 147 4446
imp 8704 76
all 8705
imp 8706 76
+ 4451 17
= 716 8708
imp 8709 76
all 8710
imp 8711 76
imp 8712 76
imp 8707 8713
imp 8714 76
= 2768 470
imp 8716 76
all 8717
imp 8718 76
imp 8719 161
+ 470 1
= 8721 598
imp 8722 76
all 8723
imp 8724 76
+ 716 99
= 8726 372
= 199 7465
imp 8728 76
all 8729
imp 8730 76
+ 7470 114
= 17 8732
imp 8733 76
all 8734
imp 8735 76
imp 8736 76
imp 8731 8737
imp 8738 76
imp 8739 76
imp 7463 8740
imp 8741 76
imp 8742 76
imp 403 8743
imp 8744 76
imp 8745 76
all 8746
imp 8747 76
imp 8748 76
all 8749
imp 8750 76
imp 8751 540
imp 8752 76
imp 8753 76
imp 2812 8754
imp 8755 76
imp 8756 76
imp 8727 8757
imp 8758 76
imp 8759 76
all 8760
imp 8761 76
imp 8762 76
all 8763
imp 8764 76
imp 8765 76
all 8766
imp 8767 76
imp 8768 76
all 8769
imp 8770 76
imp 8725 8771
imp 8772 76
imp 8720 8773
imp 8774 76
imp 8775 727
imp 8776 76
imp 8777 76
imp 8715 8778
imp 8779 76
imp 8780 76
all 8781
imp 8782 76
imp 8783 76
all 8784
imp 8785 76
imp 8786 7124
imp 8703 8787
imp 8650 8788
imp 8516 8789
all 8790
= 7057 609
imp 8792 76
all 8793
imp 8794 76
= 586 1111
imp 8796 76
all 8797
imp 8798 76
imp 8799 161
+ 1111 1
= 8801 584
imp 8802 76
all 8803
imp 8804 76
+ 1121 99
= 8806 367
= 199 3790
imp 8808 76
all 8809
imp 8810 76
+ 3795 114
= 17 8812
imp 8813 76
all 8814
imp 8815 76
imp 8816 76
imp 8811 8817
imp 8818 76
imp 8819 76
imp 3787 8820
imp 8821 76
imp 8822 76
imp 403 8823
imp 8824 76
imp 8825 76
all 8826
imp 8827 76
imp 8828 76
all 8829
imp 8830 76
imp 8831 540
imp 8832 76
imp 8833 76
imp 636 8834
imp 8835 76
imp 8836 76
imp 8807 8837
imp 8838 76
imp 8839 76
all 8840
imp 8841 76
imp 8842 76
all 8843
imp 8844 76
imp 8845 76
all 8846
imp 8847 76
imp 8848 76
all 8849
imp 8850 76
imp 8805 8851
imp 8852 76
imp 8800 8853
imp 8854 76
imp 8855 697
imp 8856 76
imp 8857 76
imp 4610 8858
imp 8859 76
imp 8860 76
all 8861
imp 8862 76
imp 8863 76
all 8864
imp 8865 76
* 2404 1111
s 8867
= 7 8868
imp 8869 76
all 8870
imp 8871 76
* 1 8868
+ 8873 5
= 2415 8874
imp 8875 76
all 8876
imp 8877 76
imp 8878 76
imp 8872 8879
imp 8880 76
imp 8881 727
imp 8882 76
imp 8883 76
imp 8866 8884
imp 8885 76
imp 8886 76
all 8887
imp 8888 76
imp 8889 76
all 8890
imp 8891 76
imp 8892 757
imp 8893 76
imp 8894 76
imp 296 8895
imp 8896 76
imp 8897 76
all 8898
imp 8899 76
imp 8900 76
all 8901
imp 8902 76
imp 4537 8903
all 8904
imp 8905 76
imp 1951 8906
imp 8907 76
imp 8908 76
imp 332 8909
imp 8910 76
imp 8911 76
all 8912
imp 8913 76
imp 8914 76
all 8915
imp 8916 76
= 199 1938
imp 8918 76
all 8919
imp 8920 76
+ 1943 114
= 17 8922
imp 8923 76
all 8924
imp 8925 76
imp 8926 76
imp 8921 8927
imp 8928 76
imp 5457 8858
imp 8930 76
imp 8931 76
all 8932
imp 8933 76
imp 8934 76
all 8935
imp 8936 76
imp 8937 8884
imp 8938 76
imp 8939 76
all 8940
imp 8941 76
imp 8942 76
all 8943
imp 8944 76
imp 8945 757
imp 8946 76
imp 8947 76
imp 296 8948
imp 8949 76
imp 8950 76
all 8951
imp 8952 76
imp 8953 76
all 8954
imp 8955 76
imp 4537 8956
all 8957
imp 8958 76
imp 8929 8959
imp 8960 76
imp 8961 76
imp 332 8962
imp 8963 76
imp 8964 76
all 8965
imp 8966 76
imp 8967 76
all 8968
imp 8969 76
= 147 5596
imp 8971 76
all 8972
imp 8973 76
+ 5601 17
= 372 8975
imp 8976 76
all 8977
imp 8978 76
imp 8979 76
imp 8974 8980
imp 8981 76
= 1474 598
imp 8983 76
all 8984
imp 8985 76
imp 8986 161
= 3985 462
imp 8988 76
all 8989
imp 8990 76
= 3990 1099
imp 1519 4018
imp 8993 76
imp 8994 76
imp 8992 8995
imp 8996 76
imp 8997 76
all 8998
imp 8999 76
imp 9000 76
all 9001
imp 9002 76
imp 9003 76
all 9004
imp 9005 76
imp 9006 76
all 9007
imp 9008 76
imp 8991 9009
imp 9010 76
imp 8987 9011
imp 9012 76
imp 9013 727
imp 9014 76
imp 9015 76
imp 8982 9016
imp 9017 76
imp 9018 76
all 9019
imp 9020 76
imp 9021 76
all 9022
imp 9023 76
imp 9024 1678
imp 8970 9025
imp 8917 9026
imp 8795 9027
all 9028
all 9029
= 199 471
imp 9031 76
all 9032
imp 9033 76
imp 4878 1618
imp 9035 76
imp 9036 76
all 9037
imp 9038 76
imp 9039 76
all 9040
imp 9041 76
* 967 2415
s 9043
= 7 9044
imp 9045 76
all 9046
imp 9047 76
* 1 9044
+ 9049 5
= 433 9050
imp 9051 76
all 9052
imp 9053 76
imp 9054 76
imp 9048 9055
imp 9056 76
imp 9057 727
imp 9058 76
imp 9059 76
imp 9042 9060
imp 9061 76
imp 9062 76
all 9063
imp 9064 76
imp 9065 76
all 9066
imp 9067 76
imp 9068 757
imp 9069 76
imp 9070 76
imp 296 9071
imp 9072 76
imp 9073 76
all 9074
imp 9075 76
imp 9076 76
all 9077
imp 9078 76
imp 5856 9079
all 9080
imp 9081 76
imp 3130 9082
imp 9083 76
imp 9084 76
imp 332 9085
imp 9086 76
imp 9087 76
all 9088
imp 9089 76
imp 9090 76
all 9091
imp 9092 76
= 199 3117
imp 9094 76
all 9095
imp 9096 76
+ 3122 114
= 17 9098
imp 9099 76
all 9100
imp 9101 76
imp 9102 76
imp 9097 9103
imp 9104 76
imp 5861 1618
imp 9106 76
imp 9107 76
all 9108
imp 9109 76
imp 9110 76
all 9111
imp 9112 76
imp 9113 9060
imp 9114 76
imp 9115 76
all 9116
imp 9117 76
imp 9118 76
all 9119
imp 9120 76
imp 9121 757
imp 9122 76
imp 9123 76
imp 296 9124
imp 9125 76
imp 9126 76
all 9127
imp 9128 76
imp 9129 76
all 9130
imp 9131 76
imp 5856 9132
all 9133
imp 9134 76
imp 9105 9135
imp 9136 76
imp 9137 76
imp 332 9138
imp 9139 76
imp 9140 76
all 9141
imp 9142 76
imp 9143 76
all 9144
imp 9145 76
* 507 372
s 9147
= 147 9148
imp 9149 76
all 9150
imp 9151 76
* 1 9148
+ 9153 17
= 1099 9154
imp 9155 76
all 9156
imp 9157 76
imp 9158 76
imp 9152 9159
imp 9160 76
= 3908 506
imp 9162 76
all 9163
imp 9164 76
imp 9165 161
= 2148 716
imp 9167 76
all 9168
imp 9169 76
= 2153 637
imp 3953 2188
imp 9172 76
imp 9173 76
imp 9171 9174
imp 9175 76
imp 9176 76
all 9177
imp 9178 76
imp 9179 76
all 9180
imp 9181 76
imp 9182 76
all 9183
imp 9184 76
imp 9185 76
all 9186
imp 9187 76
imp 9170 9188
imp 9189 76
imp 9166 9190
imp 9191 76
imp 9192 727
imp 9193 76
imp 9194 76
imp 9161 9195
imp 9196 76
imp 9197 76
all 9198
imp 9199 76
imp 9200 76
all 9201
imp 9202 76
imp 9203 1678
imp 9146 9204
imp 9093 9205
imp 9034 9206
all 9207
all 9208
all 9209
spec 9210 350 3417
spec 9030 114 9211
spec 8791 17 9212
spec 8512 1 9213
spec 79 351 3417
mp 8316 9214 9215
mp 8312 9216 3417
mp 8259 9217 3417
mp 7123 9218 3417
mp 7940 8137 9219
intro 9220
= 5658 1278
imp 9222 76
all 9223
imp 9224 76
+ 1283 506
= 17 9226
imp 9227 76
all 9228
imp 9229 76
imp 9230 76
imp 9225 9231
imp 9232 76
imp 1295 6216
all 9234
imp 9235 76
imp 9233 9236
imp 9237 76
imp 9238 76
imp 332 9239
imp 9240 76
imp 9241 76
all 9242
imp 9243 76
imp 9244 76
all 9245
imp 9246 76
= 2317 1278
imp 9248 76
all 9249
imp 9250 76
+ 1283 375
= 17 9252
imp 9253 76
all 9254
imp 9255 76
imp 9256 76
imp 9251 9257
imp 9258 76
imp 6159 578
imp 9260 76
imp 9261 76
all 9262
imp 9263 76
imp 9264 700
imp 9265 76
imp 9266 76
all 9267
imp 9268 76
imp 9269 76
all 9270
imp 9271 76
imp 9272 5111
imp 9273 76
imp 9274 76
all 9275
imp 9276 76
imp 9277 76
all 9278
imp 9279 76
imp 9280 757
imp 9281 76
imp 9282 76
imp 296 9283
imp 9284 76
imp 9285 76
all 9286
imp 9287 76
imp 9288 76
all 9289
imp 9290 76
imp 6091 9291
all 9292
imp 9293 76
imp 6087 9294
imp 9295 76
imp 9296 76
imp 332 9297
imp 9298 76
imp 9299 76
all 9300
imp 9301 76
imp 9302 76
all 9303
imp 9304 76
imp 9305 757
imp 9306 76
imp 9307 76
imp 296 9308
imp 9309 76
imp 9310 76
all 9311
imp 9312 76
imp 9313 76
all 9314
imp 9315 76
imp 1295 9316
all 9317
imp 9318 76
imp 9259 9319
imp 9320 76
imp 9321 76
imp 332 9322
imp 9323 76
imp 9324 76
all 9325
imp 9326 76
imp 9327 76
all 9328
imp 9329 76
= 912 611
imp 9331 76
all 9332
imp 9333 76
+ 616 350
= 17 9335
imp 9336 76
all 9337
imp 9338 76
imp 9339 76
imp 9334 9340
imp 9341 76
= 333 1566
imp 9343 76
all 9344
imp 9345 76
+ 1571 99
= 17 9347
imp 9348 76
all 9349
imp 9350 76
imp 9351 76
imp 9346 9352
imp 9353 76
= 7 637
imp 9355 76
all 9356
imp 9357 76
imp 6391 578
imp 9359 76
imp 9360 76
all 9361
imp 9362 76
imp 9363 700
imp 9364 76
imp 9365 76
all 9366
imp 9367 76
imp 9368 76
all 9369
imp 9370 76
imp 9371 6422
imp 9372 76
imp 9373 76
all 9374
imp 9375 76
imp 9376 76
all 9377
imp 9378 76
imp 9379 757
imp 9380 76
imp 9381 76
imp 296 9382
imp 9383 76
imp 9384 76
all 9385
imp 9386 76
imp 9387 76
all 9388
imp 9389 76
imp 9358 9390
all 9391
imp 9392 76
imp 9354 9393
imp 9394 76
imp 9395 76
imp 332 9396
imp 9397 76
imp 9398 76
all 9399
imp 9400 76
imp 9401 76
all 9402
imp 9403 76
imp 9404 757
imp 9405 76
imp 9406 76
imp 296 9407
imp 9408 76
imp 9409 76
all 9410
imp 9411 76
imp 9412 76
all 9413
imp 9414 76
imp 4149 9415
all 9416
imp 9417 76
imp 9342 9418
imp 9419 76
imp 9420 76
imp 332 9421
imp 9422 76
imp 9423 76
all 9424
imp 9425 76
imp 9426 76
all 9427
imp 9428 76
imp 9358 6441
all 9430
imp 9431 76
imp 9354 9432
imp 9433 76
imp 9434 76
imp 332 9435
imp 9436 76
imp 9437 76
all 9438
imp 9439 76
imp 9440 76
all 9441
imp 9442 76
imp 9443 757
imp 9444 76
imp 9445 76
imp 296 9446
imp 9447 76
imp 9448 76
all 9449
imp 9450 76
imp 9451 76
all 9452
imp 9453 76
imp 4149 9454
all 9455
imp 9456 76
imp 8271 9457
imp 9458 76
imp 9459 76
imp 332 9460
imp 9461 76
imp 9462 76
all 9463
imp 9464 76
imp 9465 76
all 9466
imp 9467 76
imp 4145 7422
imp 9469 76
imp 9470 76
imp 332 9471
imp 9472 76
imp 9473 76
all 9474
imp 9475 76
imp 9476 76
all 9477
imp 9478 76
= 506 115
imp 9479 9480
imp 9468 9481
imp 9429 9482
= 1919 473
imp 9484 76
all 9485
imp 9486 76
+ 478 367
= 17 9488
imp 9489 76
all 9490
imp 9491 76
imp 9492 76
imp 9487 9493
imp 9494 76
= 333 7465
imp 9496 76
all 9497
imp 9498 76
+ 7470 99
= 17 9500
imp 9501 76
all 9502
imp 9503 76
imp 9504 76
imp 9499 9505
imp 9506 76
= 7 388
imp 9508 76
all 9509
imp 9510 76
+ 3788 1
= 9512 375
imp 9513 76
all 9514
imp 9515 76
imp 9516 161
= 381 2417
imp 9518 76
all 9519
imp 9520 76
= 387 4228
v n36
= 147 9523
imp 9524 76
all 9525
imp 9526 76
imp 9527 428
all 9528
all 9529
s 6103
* 9531 5
s 9532
= 432 9533
imp 9534 76
all 9535
imp 9536 76
* 1 9533
+ 9538 200
= 17 9539
imp 9540 76
all 9541
imp 9542 76
imp 9543 76
imp 9537 9544
imp 9545 76
imp 9546 76
imp 9530 9547
imp 9548 76
imp 9549 76
imp 403 9550
imp 9551 76
imp 9552 76
all 9553
imp 9554 76
imp 9555 76
all 9556
imp 9557 76
imp 9558 543
imp 9559 76
imp 9560 76
imp 9522 9561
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
imp 9572 76
all 9573
imp 9574 76
imp 9521 9575
imp 9576 76
imp 9517 9577
imp 9578 76
imp 9579 578
imp 9580 76
imp 9581 76
all 9582
imp 9583 76
imp 9584 700
imp 9585 76
imp 9586 76
all 9587
imp 9588 76
imp 9589 76
all 9590
imp 9591 76
imp 9592 6629
imp 9593 76
imp 9594 76
all 9595
imp 9596 76
imp 9597 76
all 9598
imp 9599 76
imp 9600 757
imp 9601 76
imp 9602 76
imp 296 9603
imp 9604 76
imp 9605 76
all 9606
imp 9607 76
imp 9608 76
all 9609
imp 9610 76
imp 9511 9611
all 9612
imp 9613 76
imp 9507 9614
imp 9615 76
imp 9616 76
imp 332 9617
imp 9618 76
imp 9619 76
all 9620
imp 9621 76
imp 9622 76
all 9623
imp 9624 76
imp 9625 757
imp 9626 76
imp 9627 76
imp 296 9628
imp 9629 76
imp 9630 76
all 9631
imp 9632 76
imp 9633 76
all 9634
imp 9635 76
imp 3768 9636
all 9637
imp 9638 76
imp 9495 9639
imp 9640 76
imp 9641 76
imp 332 9642
imp 9643 76
imp 9644 76
all 9645
imp 9646 76
imp 9647 76
all 9648
imp 9649 76
imp 9579 819
imp 9651 76
imp 9652 76
all 9653
imp 9654 76
imp 9655 700
imp 9656 76
imp 9657 76
all 9658
imp 9659 76
imp 9660 76
all 9661
imp 9662 76
imp 9663 6629
imp 9664 76
imp 9665 76
all 9666
imp 9667 76
imp 9668 76
all 9669
imp 9670 76
imp 9671 757
imp 9672 76
imp 9673 76
imp 296 9674
imp 9675 76
imp 9676 76
all 9677
imp 9678 76
imp 9679 76
all 9680
imp 9681 76
imp 9511 9682
all 9683
imp 9684 76
imp 9507 9685
imp 9686 76
imp 9687 76
imp 332 9688
imp 9689 76
imp 9690 76
all 9691
imp 9692 76
imp 9693 76
all 9694
imp 9695 76
imp 9696 757
imp 9697 76
imp 9698 76
imp 296 9699
imp 9700 76
imp 9701 76
all 9702
imp 9703 76
imp 9704 76
all 9705
imp 9706 76
imp 3768 9707
all 9708
imp 9709 76
imp 486 9710
imp 9711 76
imp 9712 76
imp 332 9713
imp 9714 76
imp 9715 76
all 9716
imp 9717 76
imp 9718 76
all 9719
imp 9720 76
imp 3768 7616
all 9722
imp 9723 76
imp 3764 9724
imp 9725 76
imp 9726 76
imp 332 9727
imp 9728 76
imp 9729 76
all 9730
imp 9731 76
imp 9732 76
all 9733
imp 9734 76
= 584 8
imp 9735 9736
imp 9721 9737
imp 9650 9738
all 9739
= 333 2787
imp 9741 76
all 9742
imp 9743 76
+ 2792 99
= 17 9745
imp 9746 76
all 9747
imp 9748 76
imp 9749 76
imp 9744 9750
imp 9751 76
= 7 1111
imp 9753 76
all 9754
imp 9755 76
+ 4236 1
= 9757 375
imp 9758 76
all 9759
imp 9760 76
imp 9761 161
= 381 1308
imp 9763 76
all 9764
imp 9765 76
= 387 4549
v n37
= 147 9768
imp 9769 76
all 9770
imp 9771 76
imp 9772 428
all 9773
all 9774
s 6335
* 9776 5
s 9777
= 432 9778
imp 9779 76
all 9780
imp 9781 76
* 1 9778
+ 9783 200
= 17 9784
imp 9785 76
all 9786
imp 9787 76
imp 9788 76
imp 9782 9789
imp 9790 76
imp 9791 76
imp 9775 9792
imp 9793 76
imp 9794 76
imp 403 9795
imp 9796 76
imp 9797 76
all 9798
imp 9799 76
imp 9800 76
all 9801
imp 9802 76
imp 9803 543
imp 9804 76
imp 9805 76
imp 9767 9806
imp 9807 76
imp 9808 76
all 9809
imp 9810 76
imp 9811 76
all 9812
imp 9813 76
imp 9814 76
all 9815
imp 9816 76
imp 9817 76
all 9818
imp 9819 76
imp 9766 9820
imp 9821 76
imp 9762 9822
imp 9823 76
imp 9824 578
imp 9825 76
imp 9826 76
all 9827
imp 9828 76
imp 9829 700
imp 9830 76
imp 9831 76
all 9832
imp 9833 76
imp 9834 76
all 9835
imp 9836 76
* 709 1113
s 9838
= 7 9839
imp 9840 76
all 9841
imp 9842 76
* 1 9839
+ 9844 5
= 2417 9845
imp 9846 76
all 9847
imp 9848 76
imp 9849 76
imp 9843 9850
imp 9851 76
imp 9852 727
imp 9853 76
imp 9854 76
imp 9837 9855
imp 9856 76
imp 9857 76
all 9858
imp 9859 76
imp 9860 76
all 9861
imp 9862 76
imp 9863 757
imp 9864 76
imp 9865 76
imp 296 9866
imp 9867 76
imp 9868 76
all 9869
imp 9870 76
imp 9871 76
all 9872
imp 9873 76
imp 9756 9874
all 9875
imp 9876 76
imp 9752 9877
imp 9878 76
imp 9879 76
imp 332 9880
imp 9881 76
imp 9882 76
all 9883
imp 9884 76
imp 9885 76
all 9886
imp 9887 76
imp 9888 757
imp 9889 76
imp 9890 76
imp 296 9891
imp 9892 76
imp 9893 76
all 9894
imp 9895 76
imp 9896 76
all 9897
imp 9898 76
imp 4216 9899
all 9900
imp 9901 76
imp 947 9902
imp 9903 76
imp 9904 76
imp 332 9905
imp 9906 76
imp 9907 76
all 9908
imp 9909 76
imp 9910 76
all 9911
imp 9912 76
imp 9824 819
imp 9914 76
imp 9915 76
all 9916
imp 9917 76
imp 9918 700
imp 9919 76
imp 9920 76
all 9921
imp 9922 76
imp 9923 76
all 9924
imp 9925 76
imp 9926 9855
imp 9927 76
imp 9928 76
all 9929
imp 9930 76
imp 9931 76
all 9932
imp 9933 76
imp 9934 757
imp 9935 76
imp 9936 76
imp 296 9937
imp 9938 76
imp 9939 76
all 9940
imp 9941 76
imp 9942 76
all 9943
imp 9944 76
imp 9756 9945
all 9946
imp 9947 76
imp 9752 9948
imp 9949 76
imp 9950 76
imp 332 9951
imp 9952 76
imp 9953 76
all 9954
imp 9955 76
imp 9956 76
all 9957
imp 9958 76
imp 9959 757
imp 9960 76
imp 9961 76
imp 296 9962
imp 9963 76
imp 9964 76
all 9965
imp 9966 76
imp 9967 76
all 9968
imp 9969 76
imp 4216 9970
all 9971
imp 9972 76
imp 8662 9973
imp 9974 76
imp 9975 76
imp 332 9976
imp 9977 76
imp 9978 76
all 9979
imp 9980 76
imp 9981 76
all 9982
imp 9983 76
= 1297 200
imp 9985 76
all 9986
imp 9987 76
imp 9988 161
= 918 388
imp 9990 76
all 9991
imp 9992 76
= 923 433
imp 1343 997
imp 9995 76
imp 9996 76
imp 9994 9997
imp 9998 76
imp 9999 76
all 10000
imp 10001 76
imp 10002 76
all 10003
imp 10004 76
imp 10005 76
all 10006
imp 10007 76
imp 10008 76
all 10009
imp 10010 76
imp 9993 10011
imp 10012 76
imp 9989 10013
imp 10014 76
imp 10015 727
imp 10016 76
imp 10017 76
imp 7748 10018
imp 10019 76
imp 10020 76
all 10021
imp 10022 76
imp 10023 76
all 10024
imp 10025 76
imp 10026 757
imp 10027 76
imp 10028 76
imp 296 10029
imp 10030 76
imp 10031 76
all 10032
imp 10033 76
imp 10034 76
all 10035
imp 10036 76
imp 4216 10037
all 10038
imp 10039 76
imp 4212 10040
imp 10041 76
imp 10042 76
imp 332 10043
imp 10044 76
imp 10045 76
all 10046
imp 10047 76
imp 10048 76
all 10049
imp 10050 76
imp 10051 1678
imp 9984 10052
imp 9913 10053
all 10054
all 10055
= 199 470
imp 10057 76
all 10058
imp 10059 76
imp 10060 9206
all 10061
all 10062
all 10063
all 10064
= 432 932
imp 10066 76
all 10067
imp 10068 76
= 5658 646
imp 10070 76
all 10071
imp 10072 76
+ 651 506
= 17 10074
imp 10075 76
all 10076
imp 10077 76
imp 10078 76
imp 10073 10079
imp 10080 76
= 586 470
imp 10082 76
all 10083
imp 10084 76
imp 10085 161
= 8721 584
imp 10087 76
all 10088
imp 10089 76
= 8726 367
imp 636 8754
imp 10092 76
imp 10093 76
imp 10091 10094
imp 10095 76
imp 10096 76
all 10097
imp 10098 76
imp 10099 76
all 10100
imp 10101 76
imp 10102 76
all 10103
imp 10104 76
imp 10105 76
all 10106
imp 10107 76
imp 10090 10108
imp 10109 76
imp 10086 10110
imp 10111 76
imp 10112 697
imp 10113 76
imp 10114 76
imp 9264 10115
imp 10116 76
imp 10117 76
all 10118
imp 10119 76
imp 10120 76
all 10121
imp 10122 76
* 1276 433
s 10124
= 7 10125
imp 10126 76
all 10127
imp 10128 76
* 1 10125
+ 10130 5
= 1121 10131
imp 10132 76
all 10133
imp 10134 76
imp 10135 76
imp 10129 10136
imp 10137 76
imp 10138 727
imp 10139 76
imp 10140 76
imp 10123 10141
imp 10142 76
imp 10143 76
all 10144
imp 10145 76
imp 10146 76
all 10147
imp 10148 76
imp 10149 757
imp 10150 76
imp 10151 76
imp 296 10152
imp 10153 76
imp 10154 76
all 10155
imp 10156 76
imp 10157 76
all 10158
imp 10159 76
imp 6091 10160
all 10161
imp 10162 76
imp 10081 10163
imp 10164 76
imp 10165 76
imp 332 10166
imp 10167 76
imp 10168 76
all 10169
imp 10170 76
imp 10171 76
all 10172
imp 10173 76
imp 6164 10115
imp 10175 76
imp 10176 76
all 10177
imp 10178 76
imp 10179 76
all 10180
imp 10181 76
imp 10182 10141
imp 10183 76
imp 10184 76
all 10185
imp 10186 76
imp 10187 76
all 10188
imp 10189 76
imp 10190 757
imp 10191 76
imp 10192 76
imp 296 10193
imp 10194 76
imp 10195 76
all 10196
imp 10197 76
imp 10198 76
all 10199
imp 10200 76
imp 6091 10201
all 10202
imp 10203 76
imp 2058 10204
imp 10205 76
imp 10206 76
imp 332 10207
imp 10208 76
imp 10209 76
all 10210
imp 10211 76
imp 10212 76
all 10213
imp 10214 76
* 585 1099
s 10216
= 147 10217
imp 10218 76
all 10219
imp 10220 76
* 1 10217
+ 10222 17
= 637 10223
imp 10224 76
all 10225
imp 10226 76
imp 10227 76
imp 10221 10228
imp 10229 76
= 374 584
imp 10231 76
all 10232
imp 10233 76
imp 10234 161
+ 584 1
= 10236 372
imp 10237 76
all 10238
imp 10239 76
+ 367 99
= 10241 388
imp 7351 76
imp 607 10243
imp 10244 76
imp 10245 76
imp 403 10246
imp 10247 76
imp 10248 76
all 10249
imp 10250 76
imp 10251 76
all 10252
imp 10253 76
imp 10254 540
imp 10255 76
imp 10256 76
imp 461 10257
imp 10258 76
imp 10259 76
imp 10242 10260
imp 10261 76
imp 10262 76
all 10263
imp 10264 76
imp 10265 76
all 10266
imp 10267 76
imp 10268 76
all 10269
imp 10270 76
imp 10271 76
all 10272
imp 10273 76
imp 10240 10274
imp 10275 76
imp 10235 10276
imp 10277 76
imp 10278 727
imp 10279 76
imp 10280 76
imp 10230 10281
imp 10282 76
imp 10283 76
all 10284
imp 10285 76
imp 10286 76
all 10287
imp 10288 76
= 99 25
imp 10289 10290
imp 10215 10291
imp 10174 10292
imp 10069 10293
= 5658 1473
imp 10295 76
all 10296
imp 10297 76
= 586 1566
imp 10299 76
all 10300
imp 10301 76
+ 1571 584
= 17 10303
imp 10304 76
all 10305
imp 10306 76
imp 10307 76
imp 10302 10308
imp 10309 76
imp 9363 4042
imp 10311 76
imp 10312 76
all 10313
imp 10314 76
imp 10315 76
all 10316
imp 10317 76
* 609 1121
s 10319
= 7 10320
imp 10321 76
all 10322
imp 10323 76
* 1 10320
+ 10325 5
= 404 10326
imp 10327 76
all 10328
imp 10329 76
imp 10330 76
imp 10324 10331
imp 10332 76
imp 10333 727
imp 10334 76
imp 10335 76
imp 10318 10336
imp 10337 76
imp 10338 76
all 10339
imp 10340 76
imp 10341 76
all 10342
imp 10343 76
imp 10344 757
imp 10345 76
imp 10346 76
imp 296 10347
imp 10348 76
imp 10349 76
all 10350
imp 10351 76
imp 10352 76
all 10353
imp 10354 76
imp 9358 10355
all 10356
imp 10357 76
imp 10310 10358
imp 10359 76
imp 10360 76
imp 332 10361
imp 10362 76
imp 10363 76
all 10364
imp 10365 76
imp 10366 76
all 10367
imp 10368 76
imp 6396 4042
imp 10370 76
imp 10371 76
all 10372
imp 10373 76
imp 10374 76
all 10375
imp 10376 76
imp 10377 10336
imp 10378 76
imp 10379 76
all 10380
imp 10381 76
imp 10382 76
all 10383
imp 10384 76
imp 10385 757
imp 10386 76
imp 10387 76
imp 296 10388
imp 10389 76
imp 10390 76
all 10391
imp 10392 76
imp 10393 76
all 10394
imp 10395 76
imp 9358 10396
all 10397
imp 10398 76
imp 1579 10399
imp 10400 76
imp 10401 76
imp 332 10402
imp 10403 76
imp 10404 76
all 10405
imp 10406 76
imp 10407 76
all 10408
imp 10409 76
* 2242 637
s 10411
= 147 10412
imp 10413 76
all 10414
imp 10415 76
* 1 10412
+ 10417 17
= 388 10418
imp 10419 76
all 10420
imp 10421 76
imp 10422 76
imp 10416 10423
imp 10424 76
imp 1170 727
imp 10426 76
imp 10427 76
imp 10425 10428
imp 10429 76
imp 10430 76
all 10431
imp 10432 76
imp 10433 76
all 10434
imp 10435 76
imp 10436 4102
imp 10410 10437
imp 10369 10438
imp 10298 10439
all 10440
= 586 3115
imp 10442 76
all 10443
imp 10444 76
imp 9584 4436
imp 10446 76
imp 10447 76
all 10448
imp 10449 76
imp 10450 76
all 10451
imp 10452 76
* 471 404
s 10454
= 7 10455
imp 10456 76
all 10457
imp 10458 76
* 1 10455
+ 10460 5
= 1113 10461
imp 10462 76
all 10463
imp 10464 76
imp 10465 76
imp 10459 10466
imp 10467 76
imp 10468 727
imp 10469 76
imp 10470 76
imp 10453 10471
imp 10472 76
imp 10473 76
all 10474
imp 10475 76
imp 10476 76
all 10477
imp 10478 76
imp 10479 757
imp 10480 76
imp 10481 76
imp 296 10482
imp 10483 76
imp 10484 76
all 10485
imp 10486 76
imp 10487 76
all 10488
imp 10489 76
imp 9511 10490
all 10491
imp 10492 76
imp 7478 10493
imp 10494 76
imp 10495 76
imp 332 10496
imp 10497 76
imp 10498 76
all 10499
imp 10500 76
imp 10501 76
all 10502
imp 10503 76
imp 9655 4436
imp 10505 76
imp 10506 76
all 10507
imp 10508 76
imp 10509 76
all 10510
imp 10511 76
imp 10512 10471
imp 10513 76
imp 10514 76
all 10515
imp 10516 76
imp 10517 76
all 10518
imp 10519 76
imp 10520 757
imp 10521 76
imp 10522 76
imp 296 10523
imp 10524 76
imp 10525 76
all 10526
imp 10527 76
imp 10528 76
all 10529
imp 10530 76
imp 9511 10531
all 10532
imp 10533 76
imp 8739 10534
imp 10535 76
imp 10536 76
imp 332 10537
imp 10538 76
imp 10539 76
all 10540
imp 10541 76
imp 10542 76
all 10543
imp 10544 76
* 351 388
s 10546
= 147 10547
imp 10548 76
all 10549
imp 10550 76
* 1 10547
+ 10552 17
= 1111 10553
imp 10554 76
all 10555
imp 10556 76
imp 10557 76
imp 10551 10558
imp 10559 76
= 2405 350
imp 10561 76
all 10562
imp 10563 76
imp 10564 161
+ 350 1
= 10566 637
imp 10567 76
all 10568
imp 10569 76
+ 587 99
= 10571 2415
imp 8662 76
imp 931 10573
imp 10574 76
imp 10575 76
imp 403 10576
imp 10577 76
imp 10578 76
all 10579
imp 10580 76
imp 10581 76
all 10582
imp 10583 76
imp 10584 540
imp 10585 76
imp 10586 76
imp 2452 10587
imp 10588 76
imp 10589 76
imp 10572 10590
imp 10591 76
imp 10592 76
all 10593
imp 10594 76
imp 10595 76
all 10596
imp 10597 76
imp 10598 76
all 10599
imp 10600 76
imp 10601 76
all 10602
imp 10603 76
imp 10570 10604
imp 10605 76
imp 10565 10606
imp 10607 76
imp 10608 727
imp 10609 76
imp 10610 76
imp 10560 10611
imp 10612 76
imp 10613 76
all 10614
imp 10615 76
imp 10616 76
all 10617
imp 10618 76
imp 10619 1678
imp 10545 10620
imp 10504 10621
imp 10445 10622
all 10623
all 10624
= 199 373
imp 10626 76
all 10627
imp 10628 76
imp 9829 1618
imp 10630 76
imp 10631 76
all 10632
imp 10633 76
imp 10634 76
all 10635
imp 10636 76
* 967 1113
s 10638
= 7 10639
imp 10640 76
all 10641
imp 10642 76
* 1 10639
+ 10644 5
= 2417 10645
imp 10646 76
all 10647
imp 10648 76
imp 10649 76
imp 10643 10650
imp 10651 76
imp 10652 727
imp 10653 76
imp 10654 76
imp 10637 10655
imp 10656 76
imp 10657 76
all 10658
imp 10659 76
imp 10660 76
all 10661
imp 10662 76
imp 10663 757
imp 10664 76
imp 10665 76
imp 296 10666
imp 10667 76
imp 10668 76
all 10669
imp 10670 76
imp 10671 76
all 10672
imp 10673 76
imp 9756 10674
all 10675
imp 10676 76
imp 2800 10677
imp 10678 76
imp 10679 76
imp 332 10680
imp 10681 76
imp 10682 76
all 10683
imp 10684 76
imp 10685 76
all 10686
imp 10687 76
imp 9918 1618
imp 10689 76
imp 10690 76
all 10691
imp 10692 76
imp 10693 76
all 10694
imp 10695 76
imp 10696 10655
imp 10697 76
imp 10698 76
all 10699
imp 10700 76
imp 10701 76
all 10702
imp 10703 76
imp 10704 757
imp 10705 76
imp 10706 76
imp 296 10707
imp 10708 76
imp 10709 76
all 10710
imp 10711 76
imp 10712 76
all 10713
imp 10714 76
imp 9756 10715
all 10716
imp 10717 76
imp 4003 10718
imp 10719 76
imp 10720 76
imp 332 10721
imp 10722 76
imp 10723 76
all 10724
imp 10725 76
imp 10726 76
all 10727
imp 10728 76
* 507 1111
s 10730
= 147 10731
imp 10732 76
all 10733
imp 10734 76
* 1 10731
+ 10736 17
= 2415 10737
imp 10738 76
all 10739
imp 10740 76
imp 10741 76
imp 10735 10742
imp 10743 76
= 1297 506
imp 10745 76
all 10746
imp 10747 76
imp 10748 161
= 2148 388
imp 10750 76
all 10751
imp 10752 76
= 2153 433
imp 1343 2188
imp 10755 76
imp 10756 76
imp 10754 10757
imp 10758 76
imp 10759 76
all 10760
imp 10761 76
imp 10762 76
all 10763
imp 10764 76
imp 10765 76
all 10766
imp 10767 76
imp 10768 76
all 10769
imp 10770 76
imp 10753 10771
imp 10772 76
imp 10749 10773
imp 10774 76
imp 10775 727
imp 10776 76
imp 10777 76
imp 10744 10778
imp 10779 76
imp 10780 76
all 10781
imp 10782 76
imp 10783 76
all 10784
imp 10785 76
imp 10786 1678
imp 10729 10787
imp 10688 10788
imp 10629 10789
all 10790
all 10791
all 10792
spec 10793 99 3417
spec 10625 17 10794
spec 10441 5 10795
spec 10294 1 10796
= 8721 471
imp 10798 76
all 10799
imp 10800 76
= 432 598
imp 10802 76
all 10803
imp 10804 76
= 3985 5
imp 10806 76
all 10807
imp 10808 76
= 432 5
imp 10810 76
all 10811
imp 10812 76
imp 10809 10813
imp 10805 10814
= 5658 17
imp 10816 76
all 10817
imp 10818 76
= 5658 5
imp 10820 76
all 10821
imp 10822 76
imp 95 10823
imp 10819 10824
all 10825
spec 112 221 3417
spec 10826 608 10827
spec 10815 609 10828
mp 10060 10829 3417
spec 89 608 3417
mp 10801 10830 10831
mp 9034 10797 10832
mp 9093 10833 3417
mp 9146 10834 3417
mp 9203 10835 3417
intro 10836
intro 10837
intro 10838
intro 10839
gen 10840
gen 10841
gen 10842
gen 10843
mp 10065 3417 10844
spec 10056 200 10845
spec 9740 99 10846
spec 9483 5 10847
mp 9330 10848 3417
mp 9247 10849 3417
mp 7041 10850 3417
mp 7939 9221 10851
intro 10852
mp 7124 3417 3417
intro 10854
intro 10855
mp 7126 3417 10856
intro 10857
dne 10858
mp 7124 10853 10859
intro 10860
mp 7123 3417 3417
intro 10862
intro 10863
mp 7126 3417 10864
intro 10865
dne 10866
mp 7123 10861 10867
intro 10868
mp 7127 3417 3417
intro 10870
intro 10871
mp 7129 3417 10872
intro 10873
dne 10874
mp 7127 10869 10875
intro 10876
mp 7041 3417 3417
intro 10878
intro 10879
mp 7129 3417 10880
intro 10881
dne 10882
mp 7041 10877 10883
intro 10884
mp 7130 10885 3417
mp 7938 3417 10886
intro 10887
gen 10888
mp 7132 3417 10889
intro 10890
dne 10891
mp 7936 3417 10892
intro 10893
gen 10894
mp 7135 7934 10895
intro 10896
dne 10897
intro 10898
mp 5646 3417 3417
intro 10900
intro 10901
mp 5648 3417 10902
intro 10903
dne 10904
mp 5646 10899 10905
intro 10906
mp 5645 3417 3417
intro 10908
intro 10909
mp 5648 3417 10910
intro 10911
dne 10912
mp 5645 10907 10913
intro 10914
mp 5649 3417 3417
intro 10916
intro 10917
mp 5651 3417 10918
intro 10919
dne 10920
mp 5649 10915 10921
intro 10922
mp 5523 3417 3417
intro 10924
intro 10925
mp 5651 3417 10926
intro 10927
dne 10928
mp 5523 10923 10929
intro 10930
mp 5652 10931 3417
mp 6959 3417 10932
intro 10933
gen 10934
mp 5654 3417 10935
intro 10936
dne 10937
mp 6957 3417 10938
intro 10939
gen 10940
mp 5657 6955 10941
intro 10942
dne 10943
intro 10944
mp 4102 3417 3417
intro 10946
intro 10947
mp 4104 3417 10948
intro 10949
dne 10950
mp 4102 10945 10951
intro 10952
mp 4101 3417 3417
intro 10954
intro 10955
mp 4104 3417 10956
intro 10957
dne 10958
mp 4101 10953 10959
intro 10960
mp 4105 3417 3417
intro 10962
intro 10963
mp 4107 3417 10964
intro 10965
dne 10966
mp 4105 10961 10967
intro 10968
mp 3907 3417 3417
intro 10970
intro 10971
mp 4107 3417 10972
intro 10973
dne 10974
mp 3907 10969 10975
intro 10976
mp 4108 10977 3417
mp 5440 3417 10978
intro 10979
gen 10980
mp 4110 3417 10981
intro 10982
dne 10983
mp 5438 3417 10984
intro 10985
gen 10986
mp 4113 5437 10987
intro 10988
dne 10989
intro 10990
intro 10991
intro 10992
gen 10993
gen 10994
gen 10995
intro 10996
intro 10997
gen 10998
mp 2751 3752 10999
gen 11000
gen 11001
gen 11002
intro 11003
= 7057 200
imp 11005 76
all 11006
imp 11007 76
imp 11008 161
= 918 608
imp 11010 76
all 11011
imp 11012 76
= 923 462
imp 7091 997
imp 11015 76
imp 11016 76
imp 11014 11017
imp 11018 76
imp 11019 76
all 11020
imp 11021 76
imp 11022 76
all 11023
imp 11024 76
imp 11025 76
all 11026
imp 11027 76
imp 11028 76
all 11029
imp 11030 76
imp 11013 11031
imp 11032 76
imp 11009 11033
imp 11034 76
imp 11035 727
imp 11036 76
imp 11037 76
imp 3648 11038
imp 11039 76
imp 11040 76
all 11041
imp 11042 76
imp 11043 76
all 11044
imp 11045 76
imp 11046 757
imp 11047 76
imp 11048 76
imp 296 11049
imp 11050 76
imp 11051 76
all 11052
imp 11053 76
imp 11054 76
all 11055
imp 11056 76
imp 1472 11057
all 11058
imp 11059 76
imp 2909 11060
imp 11061 76
imp 11062 76
imp 332 11063
imp 11064 76
imp 11065 76
all 11066
imp 11067 76
imp 11068 76
all 11069
imp 11070 76
* 585 350
s 11072
= 147 11073
imp 11074 76
all 11075
imp 11076 76
* 1 11073
+ 11078 17
= 367 11079
imp 11080 76
all 11081
imp 11082 76
imp 11083 76
imp 11077 11084
imp 11085 76
= 2317 584
imp 11087 76
all 11088
imp 11089 76
imp 11090 161
= 10236 375
imp 11092 76
all 11093
imp 11094 76
= 10241 386
imp 2351 10257
imp 11097 76
imp 11098 76
imp 11096 11099
imp 11100 76
imp 11101 76
all 11102
imp 11103 76
imp 11104 76
all 11105
imp 11106 76
imp 11107 76
all 11108
imp 11109 76
imp 11110 76
all 11111
imp 11112 76
imp 11095 11113
imp 11114 76
imp 11091 11115
imp 11116 76
imp 11117 727
imp 11118 76
imp 11119 76
imp 11086 11120
imp 11121 76
imp 11122 76
all 11123
imp 11124 76
imp 11125 76
all 11126
imp 11127 76
= 99 8
imp 11129 76
imp 11128 11130
imp 11131 76
imp 11132 76
imp 11071 11133
imp 11134 76
imp 11135 76
all 11136
imp 11137 76
imp 11138 76
all 11139
imp 11140 76
* 201 598
s 11142
= 147 11143
imp 11144 76
all 11145
imp 11146 76
* 1 11143
+ 11148 17
= 462 11149
imp 11150 76
all 11151
imp 11152 76
imp 11153 76
imp 11147 11154
imp 11155 76
= 7446 200
imp 11157 76
all 11158
imp 11159 76
imp 11160 161
= 918 470
imp 11162 76
all 11163
imp 11164 76
= 923 716
imp 7490 997
imp 11167 76
imp 11168 76
imp 11166 11169
imp 11170 76
imp 11171 76
all 11172
imp 11173 76
imp 11174 76
all 11175
imp 11176 76
imp 11177 76
all 11178
imp 11179 76
imp 11180 76
all 11181
imp 11182 76
imp 11165 11183
imp 11184 76
imp 11161 11185
imp 11186 76
imp 11187 727
imp 11188 76
imp 11189 76
imp 11156 11190
imp 11191 76
imp 11192 76
all 11193
imp 11194 76
imp 11195 76
all 11196
imp 11197 76
imp 11198 757
imp 11199 76
imp 11200 76
imp 296 11201
imp 11202 76
imp 11203 76
all 11204
imp 11205 76
imp 11206 76
all 11207
imp 11208 76
imp 2261 11209
all 11210
imp 11211 76
imp 2287 11212
imp 11213 76
imp 11214 76
imp 332 11215
imp 11216 76
imp 11217 76
all 11218
imp 11219 76
imp 11220 76
all 11221
imp 11222 76
* 2242 367
s 11224
= 147 11225
imp 11226 76
all 11227
imp 11228 76
* 1 11225
+ 11230 17
= 386 11231
imp 11232 76
all 11233
imp 11234 76
imp 11235 76
imp 11229 11236
imp 11237 76
= 912 375
imp 11239 76
all 11240
imp 11241 76
imp 11242 161
= 381 350
imp 11244 76
all 11245
imp 11246 76
= 387 587
imp 959 543
imp 11249 76
imp 11250 76
imp 11248 11251
imp 11252 76
imp 11253 76
all 11254
imp 11255 76
imp 11256 76
all 11257
imp 11258 76
imp 11259 76
all 11260
imp 11261 76
imp 11262 76
all 11263
imp 11264 76
imp 11247 11265
imp 11266 76
imp 11243 11267
imp 11268 76
imp 11269 727
imp 11270 76
imp 11271 76
imp 11238 11272
imp 11273 76
imp 11274 76
all 11275
imp 11276 76
imp 11277 76
all 11278
imp 11279 76
imp 11280 4103
imp 11281 76
imp 11282 76
imp 11223 11283
imp 11284 76
imp 11285 76
all 11286
imp 11287 76
imp 11288 76
all 11289
imp 11290 76
* 507 99
s 11292
= 147 11293
imp 11294 76
all 11295
imp 11296 76
* 1 11293
+ 11298 17
= 114 11299
imp 11300 76
all 11301
imp 11302 76
imp 11303 76
imp 11297 11304
imp 11305 76
* 2657 99
s 11307
= 740 11308
imp 11309 76
all 11310
imp 11311 76
* 1 11308
+ 11313 18
= 114 11314
imp 11315 76
all 11316
imp 11317 76
imp 11318 76
imp 11312 11319
imp 11320 76
imp 11321 76
imp 11280 11322
imp 11323 76
imp 11324 76
imp 11306 11325
imp 11326 76
imp 11327 76
all 11328
imp 11329 76
imp 11330 76
all 11331
= 199 198
imp 11333 76
all 11334
imp 11335 76
spec 2007 99 3417
spec 79 221 3417
mp 11336 11337 11338
* 201 462
s 11340
= 147 11341
imp 11342 76
all 11343
imp 11344 76
* 1 11341
+ 11346 17
= 716 11347
imp 11348 76
all 11349
imp 11350 76
imp 11351 76
imp 11345 11352
imp 11353 76
= 2768 200
imp 11355 76
all 11356
imp 11357 76
imp 11358 161
= 918 598
imp 11360 76
all 11361
imp 11362 76
= 923 372
imp 2812 997
imp 11365 76
imp 11366 76
imp 11364 11367
imp 11368 76
imp 11369 76
all 11370
imp 11371 76
imp 11372 76
all 11373
imp 11374 76
imp 11375 76
all 11376
imp 11377 76
imp 11378 76
all 11379
imp 11380 76
imp 11363 11381
imp 11382 76
imp 11359 11383
imp 11384 76
imp 11385 727
imp 11386 76
imp 11387 76
imp 11354 11388
imp 11389 76
imp 11390 76
all 11391
imp 11392 76
imp 11393 76
all 11394
imp 11395 76
imp 11396 757
imp 11397 76
imp 11398 76
imp 296 11399
imp 11400 76
imp 11401 76
all 11402
imp 11403 76
imp 11404 76
all 11405
imp 11406 76
imp 371 11407
all 11408
imp 11409 76
imp 4200 11410
imp 11411 76
imp 11412 76
imp 332 11413
imp 11414 76
imp 11415 76
all 11416
imp 11417 76
imp 11418 76
all 11419
imp 11420 76
* 351 386
s 11422
= 147 11423
imp 11424 76
all 11425
imp 11426 76
* 1 11423
+ 11428 17
= 587 11429
imp 11430 76
all 11431
imp 11432 76
imp 11433 76
imp 11427 11434
imp 11435 76
= 1919 350
imp 11437 76
all 11438
imp 11439 76
imp 11440 161
= 10566 367
imp 11442 76
all 11443
imp 11444 76
= 10571 608
imp 1963 10587
imp 11447 76
imp 11448 76
imp 11446 11449
imp 11450 76
imp 11451 76
all 11452
imp 11453 76
imp 11454 76
all 11455
imp 11456 76
imp 11457 76
all 11458
imp 11459 76
imp 11460 76
all 11461
imp 11462 76
imp 11445 11463
imp 11464 76
imp 11441 11465
imp 11466 76
imp 11467 727
imp 11468 76
imp 11469 76
imp 11436 11470
imp 11471 76
imp 11472 76
all 11473
imp 11474 76
imp 11475 76
all 11476
imp 11477 76
imp 11478 5647
imp 11479 76
imp 11480 76
imp 11421 11481
imp 11482 76
imp 11483 76
all 11484
imp 11485 76
imp 11486 76
all 11487
imp 11488 76
imp 1098 7223
all 11490
imp 11491 76
imp 5452 11492
imp 11493 76
imp 11494 76
imp 332 11495
imp 11496 76
imp 11497 76
all 11498
imp 11499 76
imp 11500 76
all 11501
imp 11502 76
* 709 587
s 11504
= 147 11505
imp 11506 76
all 11507
imp 11508 76
* 1 11505
+ 11510 17
= 608 11511
imp 11512 76
all 11513
imp 11514 76
imp 11515 76
imp 11509 11516
imp 11517 76
= 3097 367
imp 11519 76
all 11520
imp 11521 76
imp 11522 161
+ 367 1
= 11524 386
imp 11525 76
all 11526
imp 11527 76
+ 608 99
= 11529 470
imp 8929 76
imp 1936 11531
imp 11532 76
imp 11533 76
imp 403 11534
imp 11535 76
imp 11536 76
all 11537
imp 11538 76
imp 11539 76
all 11540
imp 11541 76
imp 11542 540
imp 11543 76
imp 11544 76
imp 3142 11545
imp 11546 76
imp 11547 76
imp 11530 11548
imp 11549 76
imp 11550 76
all 11551
imp 11552 76
imp 11553 76
all 11554
imp 11555 76
imp 11556 76
all 11557
imp 11558 76
imp 11559 76
all 11560
imp 11561 76
imp 11528 11562
imp 11563 76
imp 11523 11564
imp 11565 76
imp 11566 727
imp 11567 76
imp 11568 76
imp 11518 11569
imp 11570 76
imp 11571 76
all 11572
imp 11573 76
imp 11574 76
all 11575
imp 11576 76
imp 11577 7125
imp 11578 76
imp 11579 76
imp 11503 11580
imp 11581 76
imp 11582 76
all 11583
imp 11584 76
imp 11585 76
all 11586
imp 11587 76
= 432 353
imp 11589 76
all 11590
imp 11591 76
+ 358 200
= 17 11593
imp 11594 76
all 11595
imp 11596 76
imp 11597 76
imp 11592 11598
imp 11599 76
imp 11600 11410
imp 11601 76
imp 11602 76
imp 332 11603
imp 11604 76
imp 11605 76
all 11606
imp 11607 76
imp 11608 76
all 11609
imp 11610 76
= 200 25
imp 11612 76
imp 11478 11613
imp 11614 76
imp 11615 76
imp 11611 11616
imp 11617 76
imp 11618 76
all 11619
imp 11620 76
spec 11586 5 3417
spec 11619 1 3417
= 200 325
imp 11624 76
all 11625
imp 11626 76
imp 11627 76
imp 323 11628
imp 11629 76
= 200 1461
imp 11631 76
all 11632
imp 11633 76
imp 11634 76
imp 1459 11635
imp 11636 76
= 375 289
imp 11638 76
all 11639
imp 11640 76
imp 11641 76
imp 287 11642
imp 11643 76
= 375 749
imp 11645 76
all 11646
imp 11647 76
imp 11648 76
imp 747 11649
imp 11650 76
imp 11651 76
imp 11046 11652
imp 11653 76
imp 11654 76
imp 11644 11655
imp 11656 76
imp 11657 76
all 11658
imp 11659 76
imp 11660 76
all 11661
imp 11662 76
imp 1472 11663
all 11664
imp 11665 76
imp 11637 11666
imp 11667 76
imp 11668 76
imp 11630 11669
imp 11670 76
imp 11671 76
all 11672
imp 11673 76
spec 11221 99 3417
* 316 99
s 11676
= 317 11677
imp 11678 76
all 11679
imp 11680 76
* 1 11677
+ 11682 0
= 114 11683
imp 11684 76
all 11685
imp 11686 76
imp 11687 76
imp 11681 11688
imp 11689 76
* 221 506
s 11691
= 147 11692
imp 11693 76
all 11694
imp 11695 76
* 1 11692
+ 11697 17
= 584 11698
imp 11699 76
all 11700
imp 11701 76
imp 11702 76
imp 11696 11703
imp 11704 76
* 741 506
s 11706
= 740 11707
imp 11708 76
all 11709
imp 11710 76
* 1 11707
+ 11712 18
= 584 11713
imp 11714 76
all 11715
imp 11716 76
imp 11717 76
imp 11711 11718
imp 11719 76
imp 11720 76
imp 2102 11721
imp 11722 76
imp 11723 76
imp 11705 11724
imp 11725 76
imp 11726 76
all 11727
imp 11728 76
imp 11729 76
all 11730
imp 11731 76
imp 1275 11732
all 11733
imp 11734 76
imp 11306 11735
imp 11736 76
imp 11737 76
imp 11690 11738
imp 11739 76
spec 11672 17 3417
mp 11690 3417 3417
mp 11306 3417 3417
* 221 584
s 11744
= 147 11745
imp 11746 76
all 11747
imp 11748 76
* 1 11745
+ 11750 17
= 375 11751
imp 11752 76
all 11753
imp 11754 76
imp 11755 76
imp 11749 11756
imp 11757 76
* 741 584
s 11759
= 740 11760
imp 11761 76
all 11762
imp 11763 76
* 1 11760
+ 11765 18
= 375 11766
imp 11767 76
all 11768
imp 11769 76
imp 11770 76
imp 11764 11771
imp 11772 76
imp 11773 76
imp 11046 11774
imp 11775 76
imp 11776 76
imp 11758 11777
imp 11778 76
imp 11779 76
all 11780
imp 11781 76
imp 11782 76
all 11783
imp 11784 76
imp 4133 11785
spec 11786 1 3417
= 10236 585
imp 11788 76
all 11789
imp 11790 76
= 381 5
imp 11792 76
all 11793
imp 11794 76
imp 11795 182
imp 502 11796
= 333 17
imp 11798 76
all 11799
imp 11800 76
= 333 5
imp 11802 76
all 11803
imp 11804 76
imp 95 11805
imp 11801 11806
all 11807
spec 112 163 3417
spec 11808 506 11809
spec 11797 507 11810
mp 1275 11811 3417
spec 89 506 3417
mp 11791 11812 11813
mp 2676 11787 11814
intro 11815
gen 11816
mp 11734 11743 11817
intro 11818
mp 11737 11742 11819
intro 11820
mp 11740 11741 11821
intro 11822
mp 11674 11675 11823
intro 11824
mp 11223 3417 11825
mp 11280 3417 3417
= 432 11308
imp 11828 76
all 11829
imp 11830 76
+ 11313 200
= 114 11832
imp 11833 76
all 11834
imp 11835 76
imp 11836 76
imp 11831 11837
imp 11838 76
* 4114 114
s 11840
= 5658 11841
imp 11842 76
all 11843
imp 11844 76
* 1 11841
+ 11846 506
= 200 11847
imp 11848 76
all 11849
imp 11850 76
imp 11851 76
imp 11845 11852
imp 11853 76
= 7 11841
imp 11855 76
all 11856
imp 11857 76
+ 11846 5
= 200 11859
imp 11860 76
all 11861
imp 11862 76
imp 11863 76
imp 11858 11864
imp 11865 76
= 200 1
imp 11866 11867
imp 11854 11868
* 5659 200
s 11870
= 147 11871
imp 11872 76
all 11873
imp 11874 76
* 1 11871
+ 11876 17
= 506 11877
imp 11878 76
all 11879
imp 11880 76
imp 11881 76
imp 11875 11882
imp 11883 76
= 7 11871
imp 11885 76
all 11886
imp 11887 76
+ 11876 5
= 506 11889
imp 11890 76
all 11891
imp 11892 76
imp 11893 76
imp 11888 11894
imp 11895 76
imp 11896 91
imp 11884 11897
all 11898
= 7 11692
imp 11900 76
all 11901
imp 11902 76
+ 11697 5
= 584 11904
imp 11905 76
all 11906
imp 11907 76
imp 11908 76
imp 11903 11909
imp 11910 76
imp 11911 91
imp 11705 11912
all 11913
all 11914
= 375 301
imp 11916 76
all 11917
imp 11918 76
imp 11919 76
imp 300 11920
imp 11921 76
imp 11922 91
imp 11644 11923
all 11924
all 11925
all 11926
spec 314 99 3417
spec 11927 17 11928
spec 11915 201 11929
spec 11899 114 11930
spec 11869 8 11931
mp 11839 11932 3417
mp 11321 11933 3417
mp 4102 11827 11934
intro 11935
mp 11282 11826 11936
intro 11937
mp 11285 11623 11938
intro 11939
mp 11621 11622 11940
intro 11941
intro 11942
mp 11321 3417 3417
intro 11944
intro 11945
mp 11323 3417 11946
intro 11947
dne 11948
mp 11321 11943 11949
intro 11950
intro 11827
intro 11952
mp 11323 3417 11953
intro 11954
dne 11955
mp 11280 11951 11956
intro 11957
mp 11324 3417 3417
intro 11959
intro 11960
mp 11326 3417 11961
intro 11962
dne 11963
mp 11324 11958 11964
intro 11965
intro 11743
intro 11967
mp 11326 3417 11968
intro 11969
dne 11970
mp 11306 11966 11971
intro 11972
mp 11327 11973 3417
mp 11588 3417 11974
intro 11975
gen 11976
mp 11329 3417 11977
intro 11978
dne 11979
mp 11489 3417 11980
intro 11981
gen 11982
mp 11332 11339 11983
intro 11984
dne 11985
intro 11986
mp 2008 3417 3417
intro 11988
intro 11989
mp 2010 3417 11990
intro 11991
dne 11992
mp 2008 11987 11993
intro 11994
mp 1075 3417 3417
intro 11996
intro 11997
mp 2010 3417 11998
intro 11999
dne 12000
mp 1075 11995 12001
intro 12002
mp 2011 3417 3417
intro 12004
intro 12005
mp 2013 3417 12006
intro 12007
dne 12008
mp 2011 12003 12009
intro 12010
mp 332 3417 3417
intro 12012
intro 12013
mp 2013 3417 12014
intro 12015
dne 12016
mp 332 12011 12017
intro 12018
mp 2014 12019 3417
mp 11291 3417 12020
intro 12021
gen 12022
mp 2016 3417 12023
intro 12024
dne 12025
mp 11141 3417 12026
intro 12027
gen 12028
mp 2019 3417 12029
intro 12030
dne 12031
intro 12032
gen 12033
gen 12034
gen 12035
gen 12036
gen 12037
mp 2237 11004 12038
intro 12039
imp 4149 5710
all 12041
imp 12042 76
imp 4145 12043
imp 12044 76
imp 12045 76
imp 332 12046
imp 12047 76
imp 12048 76
all 12049
imp 12050 76
imp 12051 76
all 12052
imp 12053 76
imp 12054 757
imp 12055 76
imp 12056 76
imp 296 12057
imp 12058 76
imp 12059 76
all 12060
imp 12061 76
imp 12062 76
all 12063
imp 12064 76
imp 1472 12065
all 12066
imp 12067 76
imp 2909 12068
imp 12069 76
imp 12070 76
imp 332 12071
imp 12072 76
imp 12073 76
all 12074
imp 12075 76
imp 12076 76
all 12077
imp 12078 76
= 333 2244
imp 12080 76
all 12081
imp 12082 76
+ 2249 99
= 17 12084
imp 12085 76
all 12086
imp 12087 76
imp 12088 76
imp 12083 12089
imp 12090 76
imp 3974 819
imp 12092 76
imp 12093 76
all 12094
imp 12095 76
imp 12096 10115
imp 12097 76
imp 12098 76
all 12099
imp 12100 76
imp 12101 76
all 12102
imp 12103 76
* 1276 598
s 12105
= 7 12106
imp 12107 76
all 12108
imp 12109 76
* 1 12106
+ 12111 5
= 462 12112
imp 12113 76
all 12114
imp 12115 76
imp 12116 76
imp 12110 12117
imp 12118 76
imp 12119 727
imp 12120 76
imp 12121 76
imp 12104 12122
imp 12123 76
imp 12124 76
all 12125
imp 12126 76
imp 12127 76
all 12128
imp 12129 76
imp 12130 757
imp 12131 76
imp 12132 76
imp 296 12133
imp 12134 76
imp 12135 76
all 12136
imp 12137 76
imp 12138 76
all 12139
imp 12140 76
imp 2261 12141
all 12142
imp 12143 76
imp 12091 12144
imp 12145 76
imp 12146 76
imp 332 12147
imp 12148 76
imp 12149 76
all 12150
imp 12151 76
imp 12152 76
all 12153
imp 12154 76
imp 12155 11130
imp 12156 76
imp 12157 76
imp 12079 12158
imp 12159 76
imp 12160 76
all 12161
imp 12162 76
imp 12163 76
all 12164
imp 12165 76
imp 3768 5801
all 12167
imp 12168 76
imp 3764 12169
imp 12170 76
imp 12171 76
imp 332 12172
imp 12173 76
imp 12174 76
all 12175
imp 12176 76
imp 12177 76
all 12178
imp 12179 76
imp 12180 757
imp 12181 76
imp 12182 76
imp 296 12183
imp 12184 76
imp 12185 76
all 12186
imp 12187 76
imp 12188 76
all 12189
imp 12190 76
imp 2261 12191
all 12192
imp 12193 76
imp 2287 12194
imp 12195 76
imp 12196 76
imp 332 12197
imp 12198 76
imp 12199 76
all 12200
imp 12201 76
imp 12202 76
all 12203
imp 12204 76
imp 824 4042
imp 12206 76
imp 12207 76
all 12208
imp 12209 76
imp 12210 76
all 12211
imp 12212 76
* 609 462
s 12214
= 7 12215
imp 12216 76
all 12217
imp 12218 76
* 1 12215
+ 12220 5
= 716 12221
imp 12222 76
all 12223
imp 12224 76
imp 12225 76
imp 12219 12226
imp 12227 76
imp 12228 727
imp 12229 76
imp 12230 76
imp 12213 12231
imp 12232 76
imp 12233 76
all 12234
imp 12235 76
imp 12236 76
all 12237
imp 12238 76
imp 12239 757
imp 12240 76
imp 12241 76
imp 296 12242
imp 12243 76
imp 12244 76
all 12245
imp 12246 76
imp 12247 76
all 12248
imp 12249 76
imp 371 12250
all 12251
imp 12252 76
imp 366 12253
imp 12254 76
imp 12255 76
imp 332 12256
imp 12257 76
imp 12258 76
all 12259
imp 12260 76
imp 12261 76
all 12262
imp 12263 76
imp 12264 4103
imp 12265 76
imp 12266 76
imp 12205 12267
imp 12268 76
imp 12269 76
all 12270
imp 12271 76
imp 12272 76
all 12273
imp 12274 76
imp 12264 11322
imp 12276 76
imp 12277 76
imp 11306 12278
imp 12279 76
imp 12280 76
all 12281
imp 12282 76
imp 12283 76
all 12284
spec 1755 99 3417
mp 11336 12286 11338
imp 4216 5484
all 12288
imp 12289 76
imp 4212 12290
imp 12291 76
imp 12292 76
imp 332 12293
imp 12294 76
imp 12295 76
all 12296
imp 12297 76
imp 12298 76
all 12299
imp 12300 76
imp 12301 757
imp 12302 76
imp 12303 76
imp 296 12304
imp 12305 76
imp 12306 76
all 12307
imp 12308 76
imp 12309 76
all 12310
imp 12311 76
imp 371 12312
all 12313
imp 12314 76
imp 4200 12315
imp 12316 76
imp 12317 76
imp 332 12318
imp 12319 76
imp 12320 76
all 12321
imp 12322 76
imp 12323 76
all 12324
imp 12325 76
imp 1702 4436
imp 12327 76
imp 12328 76
all 12329
imp 12330 76
imp 12331 76
all 12332
imp 12333 76
* 471 716
s 12335
= 7 12336
imp 12337 76
all 12338
imp 12339 76
* 1 12336
+ 12341 5
= 372 12342
imp 12343 76
all 12344
imp 12345 76
imp 12346 76
imp 12340 12347
imp 12348 76
imp 12349 727
imp 12350 76
imp 12351 76
imp 12334 12352
imp 12353 76
imp 12354 76
all 12355
imp 12356 76
imp 12357 76
all 12358
imp 12359 76
imp 12360 757
imp 12361 76
imp 12362 76
imp 296 12363
imp 12364 76
imp 12365 76
all 12366
imp 12367 76
imp 12368 76
all 12369
imp 12370 76
imp 1098 12371
all 12372
imp 12373 76
imp 1094 12374
imp 12375 76
imp 12376 76
imp 332 12377
imp 12378 76
imp 12379 76
all 12380
imp 12381 76
imp 12382 76
all 12383
imp 12384 76
imp 12385 5647
imp 12386 76
imp 12387 76
imp 12326 12388
imp 12389 76
imp 12390 76
all 12391
imp 12392 76
imp 12393 76
all 12394
imp 12395 76
imp 4537 5888
all 12397
imp 12398 76
imp 4533 12399
imp 12400 76
imp 12401 76
imp 332 12402
imp 12403 76
imp 12404 76
all 12405
imp 12406 76
imp 12407 76
all 12408
imp 12409 76
imp 12410 757
imp 12411 76
imp 12412 76
imp 296 12413
imp 12414 76
imp 12415 76
all 12416
imp 12417 76
imp 12418 76
all 12419
imp 12420 76
imp 1098 12421
all 12422
imp 12423 76
imp 5452 12424
imp 12425 76
imp 12426 76
imp 332 12427
imp 12428 76
imp 12429 76
all 12430
imp 12431 76
imp 12432 76
all 12433
imp 12434 76
imp 2567 5586
imp 12436 76
imp 12437 76
all 12438
imp 12439 76
imp 12440 76
all 12441
imp 12442 76
* 932 372
s 12444
= 7 12445
imp 12446 76
all 12447
imp 12448 76
* 1 12445
+ 12450 5
= 1099 12451
imp 12452 76
all 12453
imp 12454 76
imp 12455 76
imp 12449 12456
imp 12457 76
imp 12458 727
imp 12459 76
imp 12460 76
imp 12443 12461
imp 12462 76
imp 12463 76
all 12464
imp 12465 76
imp 12466 76
all 12467
imp 12468 76
imp 12469 757
imp 12470 76
imp 12471 76
imp 296 12472
imp 12473 76
imp 12474 76
all 12475
imp 12476 76
imp 12477 76
all 12478
imp 12479 76
imp 2991 12480
all 12481
imp 12482 76
imp 2987 12483
imp 12484 76
imp 12485 76
imp 332 12486
imp 12487 76
imp 12488 76
all 12489
imp 12490 76
imp 12491 76
all 12492
imp 12493 76
imp 12494 7125
imp 12495 76
imp 12496 76
imp 12435 12497
imp 12498 76
imp 12499 76
all 12500
imp 12501 76
imp 12502 76
all 12503
imp 12504 76
imp 11600 12315
imp 12506 76
imp 12507 76
imp 332 12508
imp 12509 76
imp 12510 76
all 12511
imp 12512 76
imp 12513 76
all 12514
imp 12515 76
imp 12385 11613
imp 12517 76
imp 12518 76
imp 12516 12519
imp 12520 76
imp 12521 76
all 12522
imp 12523 76
spec 12503 5 3417
spec 12522 1 3417
imp 12054 11652
imp 12527 76
imp 12528 76
imp 11644 12529
imp 12530 76
imp 12531 76
all 12532
imp 12533 76
imp 12534 76
all 12535
imp 12536 76
imp 1472 12537
all 12538
imp 12539 76
imp 11637 12540
imp 12541 76
imp 12542 76
imp 11630 12543
imp 12544 76
imp 12545 76
all 12546
imp 12547 76
spec 12203 99 3417
imp 1814 11721
imp 12550 76
imp 12551 76
imp 11705 12552
imp 12553 76
imp 12554 76
all 12555
imp 12556 76
imp 12557 76
all 12558
imp 12559 76
imp 1275 12560
all 12561
imp 12562 76
imp 11306 12563
imp 12564 76
imp 12565 76
imp 11690 12566
imp 12567 76
spec 12546 17 3417
imp 12054 11774
imp 12570 76
imp 12571 76
imp 11758 12572
imp 12573 76
imp 12574 76
all 12575
imp 12576 76
imp 12577 76
all 12578
imp 12579 76
imp 4133 12580
spec 12581 1 3417
mp 2676 12582 11814
intro 12583
gen 12584
mp 12562 11743 12585
intro 12586
mp 12565 11742 12587
intro 12588
mp 12568 12569 12589
intro 12590
mp 12548 12549 12591
intro 12592
mp 12205 3417 12593
mp 12264 3417 3417
mp 4102 12595 11934
intro 12596
mp 12266 12594 12597
intro 12598
mp 12269 12526 12599
intro 12600
mp 12524 12525 12601
intro 12602
intro 12603
mp 12276 3417 11946
intro 12605
dne 12606
mp 11321 12604 12607
intro 12608
intro 12595
intro 12610
mp 12276 3417 12611
intro 12612
dne 12613
mp 12264 12609 12614
intro 12615
mp 12277 3417 3417
intro 12617
intro 12618
mp 12279 3417 12619
intro 12620
dne 12621
mp 12277 12616 12622
intro 12623
mp 12279 3417 11968
intro 12625
dne 12626
mp 11306 12624 12627
intro 12628
mp 12280 12629 3417
mp 12505 3417 12630
intro 12631
gen 12632
mp 12282 3417 12633
intro 12634
dne 12635
mp 12396 3417 12636
intro 12637
gen 12638
mp 12285 12287 12639
intro 12640
dne 12641
intro 12642
mp 1756 3417 3417
intro 12644
intro 12645
mp 1758 3417 12646
intro 12647
dne 12648
mp 1756 12643 12649
intro 12650
mp 1758 3417 11998
intro 12652
dne 12653
mp 1075 12651 12654
intro 12655
mp 1759 3417 3417
intro 12657
intro 12658
mp 1761 3417 12659
intro 12660
dne 12661
mp 1759 12656 12662
intro 12663
mp 1761 3417 12014
intro 12665
dne 12666
mp 332 12664 12667
intro 12668
mp 1762 12669 3417
mp 12275 3417 12670
intro 12671
gen 12672
mp 1764 3417 12673
intro 12674
dne 12675
mp 12166 3417 12676
intro 12677
gen 12678
mp 1767 3417 12679
intro 12680
dne 12681
intro 12682
gen 12683
gen 12684
gen 12685
gen 12686
gen 12687
gen 12688
mp 1903 12040 12689
intro 12690
imp 4149 3868
all 12692
imp 12693 76
imp 4145 12694
imp 12695 76
imp 12696 76
imp 332 12697
imp 12698 76
imp 12699 76
all 12700
imp 12701 76
imp 12702 76
all 12703
imp 12704 76
imp 12705 757
imp 12706 76
imp 12707 76
imp 296 12708
imp 12709 76
imp 12710 76
all 12711
imp 12712 76
imp 12713 76
all 12714
imp 12715 76
imp 1472 12716
all 12717
imp 12718 76
imp 2909 12719
imp 12720 76
imp 12721 76
imp 332 12722
imp 12723 76
imp 12724 76
all 12725
imp 12726 76
imp 12727 76
all 12728
imp 12729 76
imp 3979 10115
imp 12731 76
imp 12732 76
all 12733
imp 12734 76
imp 12735 76
all 12736
imp 12737 76
imp 12738 12122
imp 12739 76
imp 12740 76
all 12741
imp 12742 76
imp 12743 76
all 12744
imp 12745 76
imp 12746 757
imp 12747 76
imp 12748 76
imp 296 12749
imp 12750 76
imp 12751 76
all 12752
imp 12753 76
imp 12754 76
all 12755
imp 12756 76
imp 2261 12757
all 12758
imp 12759 76
imp 12091 12760
imp 12761 76
imp 12762 76
imp 332 12763
imp 12764 76
imp 12765 76
all 12766
imp 12767 76
imp 12768 76
all 12769
imp 12770 76
imp 12771 11130
imp 12772 76
imp 12773 76
imp 12730 12774
imp 12775 76
imp 12776 76
all 12777
imp 12778 76
imp 12779 76
all 12780
imp 12781 76
imp 3768 4334
all 12783
imp 12784 76
imp 3764 12785
imp 12786 76
imp 12787 76
imp 332 12788
imp 12789 76
imp 12790 76
all 12791
imp 12792 76
imp 12793 76
all 12794
imp 12795 76
imp 12796 757
imp 12797 76
imp 12798 76
imp 296 12799
imp 12800 76
imp 12801 76
all 12802
imp 12803 76
imp 12804 76
all 12805
imp 12806 76
imp 2261 12807
all 12808
imp 12809 76
imp 2287 12810
imp 12811 76
imp 12812 76
imp 332 12813
imp 12814 76
imp 12815 76
all 12816
imp 12817 76
imp 12818 76
all 12819
imp 12820 76
imp 583 4042
imp 12822 76
imp 12823 76
all 12824
imp 12825 76
imp 12826 76
all 12827
imp 12828 76
imp 12829 12231
imp 12830 76
imp 12831 76
all 12832
imp 12833 76
imp 12834 76
all 12835
imp 12836 76
imp 12837 757
imp 12838 76
imp 12839 76
imp 296 12840
imp 12841 76
imp 12842 76
all 12843
imp 12844 76
imp 12845 76
all 12846
imp 12847 76
imp 371 12848
all 12849
imp 12850 76
imp 366 12851
imp 12852 76
imp 12853 76
imp 332 12854
imp 12855 76
imp 12856 76
all 12857
imp 12858 76
imp 12859 76
all 12860
imp 12861 76
imp 12862 4103
imp 12863 76
imp 12864 76
imp 12821 12865
imp 12866 76
imp 12867 76
all 12868
imp 12869 76
imp 12870 76
all 12871
imp 12872 76
imp 12862 11322
imp 12874 76
imp 12875 76
imp 11306 12876
imp 12877 76
imp 12878 76
all 12879
imp 12880 76
imp 12881 76
all 12882
spec 1246 99 3417
mp 11336 12884 11338
imp 4216 4655
all 12886
imp 12887 76
imp 4212 12888
imp 12889 76
imp 12890 76
imp 332 12891
imp 12892 76
imp 12893 76
all 12894
imp 12895 76
imp 12896 76
all 12897
imp 12898 76
imp 12899 757
imp 12900 76
imp 12901 76
imp 296 12902
imp 12903 76
imp 12904 76
all 12905
imp 12906 76
imp 12907 76
all 12908
imp 12909 76
imp 371 12910
all 12911
imp 12912 76
imp 4200 12913
imp 12914 76
imp 12915 76
imp 332 12916
imp 12917 76
imp 12918 76
all 12919
imp 12920 76
imp 12921 76
all 12922
imp 12923 76
imp 1175 4436
imp 12925 76
imp 12926 76
all 12927
imp 12928 76
imp 12929 76
all 12930
imp 12931 76
imp 12932 12352
imp 12933 76
imp 12934 76
all 12935
imp 12936 76
imp 12937 76
all 12938
imp 12939 76
imp 12940 757
imp 12941 76
imp 12942 76
imp 296 12943
imp 12944 76
imp 12945 76
all 12946
imp 12947 76
imp 12948 76
all 12949
imp 12950 76
imp 1098 12951
all 12952
imp 12953 76
imp 1094 12954
imp 12955 76
imp 12956 76
imp 332 12957
imp 12958 76
imp 12959 76
all 12960
imp 12961 76
imp 12962 76
all 12963
imp 12964 76
imp 12965 5647
imp 12966 76
imp 12967 76
imp 12924 12968
imp 12969 76
imp 12970 76
all 12971
imp 12972 76
imp 12973 76
all 12974
imp 12975 76
imp 4537 4923
all 12977
imp 12978 76
imp 4533 12979
imp 12980 76
imp 12981 76
imp 332 12982
imp 12983 76
imp 12984 76
all 12985
imp 12986 76
imp 12987 76
all 12988
imp 12989 76
imp 12990 757
imp 12991 76
imp 12992 76
imp 296 12993
imp 12994 76
imp 12995 76
all 12996
imp 12997 76
imp 12998 76
all 12999
imp 13000 76
imp 1098 13001
all 13002
imp 13003 76
imp 5452 13004
imp 13005 76
imp 13006 76
imp 332 13007
imp 13008 76
imp 13009 76
all 13010
imp 13011 76
imp 13012 76
all 13013
imp 13014 76
imp 2478 5586
imp 13016 76
imp 13017 76
all 13018
imp 13019 76
imp 13020 76
all 13021
imp 13022 76
imp 13023 12461
imp 13024 76
imp 13025 76
all 13026
imp 13027 76
imp 13028 76
all 13029
imp 13030 76
imp 13031 757
imp 13032 76
imp 13033 76
imp 296 13034
imp 13035 76
imp 13036 76
all 13037
imp 13038 76
imp 13039 76
all 13040
imp 13041 76
imp 2991 13042
all 13043
imp 13044 76
imp 2987 13045
imp 13046 76
imp 13047 76
imp 332 13048
imp 13049 76
imp 13050 76
all 13051
imp 13052 76
imp 13053 76
all 13054
imp 13055 76
imp 13056 7125
imp 13057 76
imp 13058 76
imp 13015 13059
imp 13060 76
imp 13061 76
all 13062
imp 13063 76
imp 13064 76
all 13065
imp 13066 76
imp 11600 12913
imp 13068 76
imp 13069 76
imp 332 13070
imp 13071 76
imp 13072 76
all 13073
imp 13074 76
imp 13075 76
all 13076
imp 13077 76
imp 12965 11613
imp 13079 76
imp 13080 76
imp 13078 13081
imp 13082 76
imp 13083 76
all 13084
imp 13085 76
spec 13065 5 3417
spec 13084 1 3417
imp 12705 11652
imp 13089 76
imp 13090 76
imp 11644 13091
imp 13092 76
imp 13093 76
all 13094
imp 13095 76
imp 13096 76
all 13097
imp 13098 76
imp 1472 13099
all 13100
imp 13101 76
imp 11637 13102
imp 13103 76
imp 13104 76
imp 11630 13105
imp 13106 76
imp 13107 76
all 13108
imp 13109 76
spec 12819 99 3417
imp 1428 11721
imp 13112 76
imp 13113 76
imp 11705 13114
imp 13115 76
imp 13116 76
all 13117
imp 13118 76
imp 13119 76
all 13120
imp 13121 76
imp 1275 13122
all 13123
imp 13124 76
imp 11306 13125
imp 13126 76
imp 13127 76
imp 11690 13128
imp 13129 76
spec 13108 17 3417
imp 12705 11774
imp 13132 76
imp 13133 76
imp 11758 13134
imp 13135 76
imp 13136 76
all 13137
imp 13138 76
imp 13139 76
all 13140
imp 13141 76
imp 4133 13142
spec 13143 1 3417
mp 2676 13144 11814
intro 13145
gen 13146
mp 13124 11743 13147
intro 13148
mp 13127 11742 13149
intro 13150
mp 13130 13131 13151
intro 13152
mp 13110 13111 13153
intro 13154
mp 12821 3417 13155
mp 12862 3417 3417
mp 4102 13157 11934
intro 13158
mp 12864 13156 13159
intro 13160
mp 12867 13088 13161
intro 13162
mp 13086 13087 13163
intro 13164
intro 13165
mp 12874 3417 11946
intro 13167
dne 13168
mp 11321 13166 13169
intro 13170
intro 13157
intro 13172
mp 12874 3417 13173
intro 13174
dne 13175
mp 12862 13171 13176
intro 13177
mp 12875 3417 3417
intro 13179
intro 13180
mp 12877 3417 13181
intro 13182
dne 13183
mp 12875 13178 13184
intro 13185
mp 12877 3417 11968
intro 13187
dne 13188
mp 11306 13186 13189
intro 13190
mp 12878 13191 3417
mp 13067 3417 13192
intro 13193
gen 13194
mp 12880 3417 13195
intro 13196
dne 13197
mp 12976 3417 13198
intro 13199
gen 13200
mp 12883 12885 13201
intro 13202
dne 13203
intro 13204
mp 1247 3417 3417
intro 13206
intro 13207
mp 1249 3417 13208
intro 13209
dne 13210
mp 1247 13205 13211
intro 13212
mp 1249 3417 11998
intro 13214
dne 13215
mp 1075 13213 13216
intro 13217
mp 1250 3417 3417
intro 13219
intro 13220
mp 1252 3417 13221
intro 13222
dne 13223
mp 1250 13218 13224
intro 13225
mp 1252 3417 12014
intro 13227
dne 13228
mp 332 13226 13229
intro 13230
mp 1253 13231 3417
mp 12873 3417 13232
intro 13233
gen 13234
mp 1255 3417 13235
intro 13236
dne 13237
mp 12782 3417 13238
intro 13239
gen 13240
mp 1258 3417 13241
intro 13242
dne 13243
intro 13244
gen 13245
gen 13246
gen 13247
gen 13248
gen 13249
gen 13250
mp 1697 12691 13251
intro 13252
= 5 0
* 316 17
s 13255
= 199 13256
imp 13257 76
all 13258
imp 13259 76
* 1 13256
+ 13261 114
= 99 13262
imp 13263 76
all 13264
imp 13265 76
imp 13266 76
imp 13260 13267
imp 13268 76
= 7 13256
imp 13270 76
all 13271
imp 13272 76
+ 13261 5
= 99 13274
imp 13275 76
all 13276
imp 13277 76
imp 13278 76
imp 13273 13279
imp 13280 76
= 99 1
imp 13281 13282
imp 13269 13283
= 147 11677
imp 13285 76
all 13286
imp 13287 76
+ 11682 17
= 114 13289
imp 13290 76
all 13291
imp 13292 76
imp 13293 76
imp 13288 13294
imp 13295 76
= 7 11677
imp 13297 76
all 13298
imp 13299 76
+ 11682 5
= 114 13301
imp 13302 76
all 13303
imp 13304 76
imp 13305 76
imp 13300 13306
imp 13307 76
imp 13308 91
imp 13296 13309
all 13310
= 506 289
imp 13312 76
all 13313
imp 13314 76
imp 13315 76
imp 287 13316
imp 13317 76
= 506 301
imp 13319 76
all 13320
imp 13321 76
imp 13322 76
imp 300 13323
imp 13324 76
imp 13325 91
imp 13318 13326
all 13327
all 13328
all 13329
spec 314 5 3417
spec 13330 1 13331
spec 312 0 13332
spec 13311 17 13333
spec 13284 0 13334
mp 345 13335 3417
mp 332 13336 3417
intro 13337
mp 1042 3417 3417
intro 13339
intro 13340
mp 1044 3417 13341
intro 13342
dne 13343
mp 1042 13338 13344
intro 13345
mp 345 3417 3417
intro 13347
intro 13348
mp 1044 3417 13349
intro 13350
dne 13351
mp 345 13346 13352
intro 13353
mp 1045 3417 3417
intro 13355
intro 13356
mp 1047 3417 13357
intro 13358
dne 13359
mp 1045 13354 13360
intro 13361
mp 1047 3417 12014
intro 13363
dne 13364
mp 332 13362 13365
intro 13366
mp 1048 13367 3417
mp 573 3417 13368
intro 13369
gen 13370
mp 1050 3417 13371
intro 13372
dne 13373
mp 13254 3417 13374
intro 13375
gen 13376
mp 1053 3417 13377
intro 13378
dne 13379
intro 13380
gen 13381
gen 13382
gen 13383
gen 13384
mp 1059 13253 13385
intro 13386
mp 878 3417 3417
intro 13388
intro 13389
mp 880 3417 13390
intro 13391
dne 13392
mp 878 13338 13393
intro 13394
mp 880 3417 13349
intro 13396
dne 13397
mp 345 13395 13398
intro 13399
mp 881 3417 3417
intro 13401
intro 13402
mp 883 3417 13403
intro 13404
dne 13405
mp 881 13400 13406
intro 13407
mp 883 3417 12014
intro 13409
dne 13410
mp 332 13408 13411
intro 13412
mp 884 13413 3417
mp 573 3417 13414
intro 13415
gen 13416
mp 886 3417 13417
intro 13418
dne 13419
mp 13254 3417 13420
intro 13421
gen 13422
mp 889 3417 13423
intro 13424
dne 13425
intro 13426
gen 13427
gen 13428
gen 13429
gen 13430
gen 13431
mp 896 13387 13432
intro 13433
mp 795 3417 3417
intro 13435
intro 13436
mp 797 3417 13437
intro 13438
dne 13439
mp 795 13338 13440
intro 13441
mp 797 3417 13349
intro 13443
dne 13444
mp 345 13442 13445
intro 13446
mp 798 3417 3417
intro 13448
intro 13449
mp 800 3417 13450
intro 13451
dne 13452
mp 798 13447 13453
intro 13454
mp 800 3417 12014
intro 13456
dne 13457
mp 332 13455 13458
intro 13459
mp 801 13460 3417
mp 573 3417 13461
intro 13462
gen 13463
mp 803 3417 13464
intro 13465
dne 13466
mp 13254 3417 13467
intro 13468
gen 13469
mp 806 3417 13470
intro 13471
dne 13472
intro 13473
gen 13474
gen 13475
gen 13476
gen 13477
gen 13478
mp 813 13434 13479
intro 13480
* 283 1
+ 13482 5
= 13483 200
imp 13484 76
all 13485
imp 13486 76
imp 13487 76
imp 300 13488
imp 13489 76
+ 13482 17
= 13491 200
imp 13492 76
all 13493
imp 13494 76
imp 13495 76
imp 287 13496
imp 13497 76
* 198 200
s 13499
= 333 13500
imp 13501 76
all 13502
imp 13503 76
* 13500 1
+ 13505 99
= 13506 506
imp 13507 76
all 13508
imp 13509 76
imp 13510 76
imp 13504 13511
imp 13512 76
= 7 13500
imp 13514 76
all 13515
imp 13516 76
+ 13505 5
= 13518 506
imp 13519 76
all 13520
imp 13521 76
imp 13522 76
imp 13517 13523
imp 13524 76
imp 13525 570
imp 13513 13526
* 201 506
s 13528
= 147 13529
imp 13530 76
all 13531
imp 13532 76
* 13529 1
+ 13534 17
= 13535 584
imp 13536 76
all 13537
imp 13538 76
imp 13539 76
imp 13533 13540
imp 13541 76
= 7 13529
imp 13543 76
all 13544
imp 13545 76
+ 13534 5
= 13547 584
imp 13548 76
all 13549
imp 13550 76
imp 13551 76
imp 13546 13552
imp 13553 76
imp 13554 91
imp 13542 13555
all 13556
= 227 375
imp 13558 76
all 13559
imp 13560 76
imp 13561 76
imp 225 13562
imp 13563 76
= 239 375
imp 13565 76
all 13566
imp 13567 76
imp 13568 76
imp 238 13569
imp 13570 76
imp 13571 91
imp 13564 13572
all 13573
all 13574
spec 251 114 3417
spec 13575 253 13576
spec 13557 5 13577
spec 13527 1 13578
* 1 13500
+ 13580 5
= 506 13581
imp 13582 76
all 13583
imp 13584 76
imp 13585 76
imp 13517 13586
imp 13587 76
imp 13588 13525
* 146 506
s 13590
= 7 13591
imp 13592 76
all 13593
imp 13594 76
* 1 13591
+ 13596 5
= 584 13597
imp 13598 76
all 13599
imp 13600 76
imp 13601 76
imp 13595 13602
imp 13603 76
* 13591 1
+ 13605 5
= 13606 584
imp 13607 76
all 13608
imp 13609 76
imp 13610 76
imp 13595 13611
imp 13612 76
imp 13604 13613
all 13614
= 375 260
imp 13616 76
all 13617
imp 13618 76
imp 13619 76
imp 258 13620
imp 13621 76
= 269 375
imp 13623 76
all 13624
imp 13625 76
imp 13626 76
imp 258 13627
imp 13628 76
imp 13622 13629
all 13630
all 13631
spec 280 114 3417
spec 13632 99 13633
spec 13615 17 13634
spec 13589 5 13635
mp 296 13636 3417
mp 13498 13579 13637
spec 13589 1 13635
mp 308 13639 3417
mp 13490 13638 13640
intro 13641
intro 13642
gen 13643
gen 13644
gen 13645
gen 13646
gen 13647
mp 315 13481 13648
intro 13649
mp 258 3417 3417
intro 13651
intro 13652
mp 266 3417 13653
intro 13654
dne 13655
mp 258 3417 13656
mp 264 3417 3417
intro 13658
intro 13659
mp 266 3417 13660
intro 13661
dne 13662
spec 13493 1 3417
* 283 5
+ 13665 17
= 13666 1
subst 8124 114 260 3417 8126
= 13666 42
= 13482 288
spec 59 254 3417
spec 13670 1 13671
refl 269
law 13673
subst 13669 268 259 13672 13674
subst 13667 260 114 13668 13675
mp 270 13664 13676
intro 13677
mp 13495 3417 13678
intro 13679
gen 13680
mp 263 13663 13681
intro 13682
dne 13683
mp 273 13657 13684
intro 13685
intro 13686
gen 13687
gen 13688
gen 13689
gen 13690
mp 281 13650 13691
intro 13692
imp 211 76
all 13694
= 99 17
+ 206 17
= 207 13697
= 8015 8103
= 114 99
imp 13699 13700
= 8117 13
= 200 5
imp 13702 13703
all 13704
spec 46 99 3417
spec 13705 17 13706
spec 13701 206 13707
* 201 17
+ 13709 114
= 13710 1
= 506 1
* 201 1
+ 13713 99
+ 13709 99
= 13714 13715
= 8 99
imp 13717 76
all 13718
imp 13719 76
imp 13720 570
imp 108 13721
spec 189 5 3417
spec 13722 1 13723
= 333 201
imp 13725 76
all 13726
imp 13727 76
= 199 507
imp 13729 76
all 13730
imp 13731 76
* 201 5
+ 13733 99
= 13734 506
+ 13713 114
= 13736 506
imp 13737 174
imp 13735 13738
imp 13732 13739
= 432 585
imp 13741 76
all 13742
imp 13743 76
+ 508 114
= 13745 584
* 507 1
+ 13747 200
= 13748 584
imp 13749 174
imp 13746 13750
imp 13744 13751
all 13752
= 5658 2242
imp 13754 76
all 13755
imp 13756 76
+ 1454 200
= 13758 375
* 585 1
+ 13760 17
= 13761 375
imp 13762 174
imp 13759 13763
imp 13757 13764
all 13765
all 13766
= 199 351
imp 13768 76
all 13769
imp 13770 76
+ 2243 99
= 13772 350
* 2242 1
+ 13774 17
= 13775 350
imp 13776 174
imp 13773 13777
imp 13771 13778
all 13779
all 13780
all 13781
= 207 367
= 210 367
imp 13784 174
imp 13783 13785
imp 205 13786
all 13787
all 13788
all 13789
all 13790
spec 219 200 3417
spec 13791 114 13792
spec 13782 17 13793
spec 13767 99 13794
spec 13753 1 13795
spec 13740 5 13796
mp 13728 13797 3417
mp 211 13798 3417
mp 208 13799 3417
mp 95 13724 13800
= 432 507
imp 13802 76
all 13803
imp 13804 76
= 13710 506
= 13714 506
imp 13807 13720
imp 13806 13808
imp 13805 13809
= 5658 585
imp 13811 76
all 13812
imp 13813 76
+ 508 200
= 13815 584
+ 13747 114
= 13817 584
imp 13818 174
imp 13816 13819
imp 13814 13820
all 13821
= 586 2242
imp 13823 76
all 13824
imp 13825 76
+ 1454 506
= 13827 375
imp 13828 13763
imp 13826 13829
all 13830
all 13831
spec 13782 99 13793
spec 13832 17 13833
spec 13822 5 13834
spec 13810 1 13835
mp 205 13836 3417
mp 208 13837 3417
mp 211 13838 3417
mp 174 13801 13839
subst 3428 5 1 13840 3615
subst 3618 1 5 13841 3733
refl 13697
law 13843
subst 13716 5 1 13842 13844
= 1 13734
refl 210
law 13847
subst 13846 210 200 3417 13848
subst 13712 210 13697 13845 13849
subst 13711 200 13697 13850 3417
mp 13698 13708 13851
mp 13696 3417 13852
intro 13853
gen 13854
mp 13695 3417 13855
intro 13856
dne 13857
mp 37 3417 13858
intro 13859
gen 13860
mp 230 3417 13861
intro 13862
dne 13863
intro 13864
mp 243 3417 3417
intro 13866
intro 13867
mp 245 3417 13868
intro 13869
dne 13870
mp 243 13865 13871
intro 13872
mp 238 3417 3417
intro 13874
intro 13875
mp 245 3417 13876
intro 13877
dne 13878
mp 238 13873 13879
intro 13880
mp 246 13881 3417
intro 13882
mp 231 3417 3417
intro 13884
intro 13885
mp 233 3417 13886
intro 13887
dne 13888
mp 231 13883 13889
intro 13890
mp 225 3417 3417
intro 13892
intro 13893
mp 233 3417 13894
intro 13895
dne 13896
mp 225 13891 13897
intro 13898
mp 234 13899 3417
intro 13900
intro 13901
gen 13902
gen 13903
gen 13904
gen 13905
mp 252 13693 13906
intro 13907
s 13710
+ 13909 1
= 13910 13710
imp 13911 76
all 13912
imp 13913 76
spec 159 207 3417
+ 13734 1
= 13916 13710
imp 13917 76
all 13918
imp 13919 76
= 13910 13734
imp 13921 76
all 13922
imp 13923 76
+ 11292 200
s 13925
+ 13926 1
* 507 17
+ 13928 114
= 13927 13929
imp 13930 76
all 13931
imp 13932 76
+ 13929 1
= 13934 5
imp 13935 76
all 13936
imp 13937 76
= 13927 5
imp 13939 76
all 13940
imp 13941 76
imp 13938 13942
imp 13933 13943
* 585 114
+ 13945 506
s 13946
+ 13947 1
= 13948 17
imp 13949 76
all 13950
imp 13951 76
= 13948 5
imp 13953 76
all 13954
imp 13955 76
imp 95 13956
imp 13952 13957
all 13958
s 207
spec 112 13960 3417
spec 13959 210 13961
spec 13944 207 13962
+ 13709 201
+ 13964 1
= 13965 13734
imp 13966 76
all 13967
imp 13968 76
= 13910 13964
imp 13970 76
all 13971
imp 13972 76
+ 11292 507
= 13927 13974
imp 13975 76
all 13976
imp 13977 76
+ 13974 1
= 13979 5
imp 13980 76
all 13981
imp 13982 76
imp 13983 13942
imp 13978 13984
+ 206 198
spec 13959 13986 13961
spec 13985 210 13987
+ 13709 198
+ 13989 1
= 13990 13964
imp 13991 76
all 13992
imp 13993 76
= 13910 13989
imp 13995 76
all 13996
imp 13997 76
+ 11292 201
= 13927 13999
imp 14000 76
all 14001
imp 14002 76
+ 13999 1
= 14004 5
imp 14005 76
all 14006
imp 14007 76
imp 14008 13942
imp 14003 14009
+ 206 221
spec 13959 14011 13961
spec 14010 13986 14012
= 13960 14011
= 13909 1
imp 14015 13942
spec 97 13960 3417
spec 14016 14011 14017
= 1 13989
addS 206 99
law 14020
refl 14011
law 14022
subst 14019 14011 13960 14021 14023
mp 14014 14018 14024
mp 13998 14013 14025
+ 13709 1
= 14027 13709
imp 14028 76
all 14029
imp 14030 76
+ 11292 1
= 14032 11292
imp 14033 76
all 14034
imp 14035 76
+ 11292 5
= 14004 14037
imp 14038 76
all 14039
imp 14040 76
imp 10813 14041
imp 14036 14042
+ 13945 1
= 14044 13945
imp 14045 76
all 14046
imp 14047 76
+ 13945 17
+ 14049 1
+ 13945 5
= 14050 14051
imp 14052 76
all 14053
imp 14054 76
imp 95 14055
imp 14048 14056
all 14057
* 2242 200
+ 14059 1
= 14060 99
imp 14061 76
all 14062
imp 14063 76
+ 14059 17
+ 14065 1
= 14066 122
imp 14067 76
all 14068
imp 14069 76
imp 95 14070
imp 14064 14071
all 14072
all 14073
spec 131 206 3417
spec 14074 206 14075
spec 14058 221 14076
spec 14043 198 14077
spec 79 206 3417
mp 14031 14078 14079
mp 205 14080 3417
mp 13994 14026 14081
mp 13973 13988 14082
+ 13733 1
= 14084 13734
imp 14085 76
all 14086
imp 14087 76
= 13965 13733
imp 14089 76
all 14090
imp 14091 76
= 13979 13928
imp 14093 76
all 14094
imp 14095 76
+ 13928 1
= 14097 5
imp 14098 76
all 14099
imp 14100 76
imp 14101 13983
imp 14096 14102
+ 13945 585
+ 14104 1
= 14105 17
imp 14106 76
all 14107
imp 14108 76
= 14105 5
imp 14110 76
all 14111
imp 14112 76
imp 95 14113
imp 14109 14114
all 14115
spec 112 13986 3417
spec 14116 209 14117
spec 14103 210 14118
* 201 146
+ 14120 1
= 14121 13733
imp 14122 76
all 14123
imp 14124 76
= 13965 14120
imp 14126 76
all 14127
imp 14128 76
* 507 221
= 13979 14130
imp 14131 76
all 14132
imp 14133 76
+ 14130 1
= 14135 5
imp 14136 76
all 14137
imp 14138 76
imp 14139 13983
imp 14134 14140
* 198 6
spec 14116 14142 14117
spec 14141 209 14143
= 13986 14142
= 13964 1
imp 14146 13983
spec 97 13986 3417
spec 14147 14142 14148
= 1 14120
mulS 198 5
law 14151
refl 14142
law 14153
subst 14150 14142 13986 14152 14154
mp 14145 14149 14155
mp 14129 14144 14156
= 432 201
imp 14158 76
all 14159
imp 14160 76
= 5658 507
imp 14162 76
all 14163
imp 14164 76
= 14135 508
imp 14166 76
all 14167
imp 14168 76
imp 11805 14169
imp 14165 14170
= 586 585
imp 14172 76
all 14173
imp 14174 76
* 585 17
+ 14176 1
= 14177 1454
imp 14178 76
all 14179
imp 14180 76
imp 95 14181
imp 14175 14182
all 14183
= 2317 99
imp 14185 76
all 14186
imp 14187 76
* 2242 17
+ 14189 1
= 14190 135
imp 14191 76
all 14192
imp 14193 76
imp 95 14194
imp 14188 14195
all 14196
all 14197
spec 144 198 3417
spec 14198 198 14199
spec 14184 6 14200
spec 14171 1 14201
spec 79 198 3417
mp 14161 14202 14203
mp 182 14204 3417
mp 14125 14157 14205
mp 14092 14119 14206
= 210 210
spec 14086 17 3417
mp 14208 14209 13848
intro 14210
mp 14088 14207 14211
mp 13969 14083 14212
mp 13924 13963 14213
= 210 207
= 13734 1
imp 14216 13938
spec 97 210 3417
spec 14217 207 14218
= 1 13710
refl 207
law 14221
subst 14220 207 200 3417 14222
subst 14216 200 207 14223 3417
mp 14215 14219 14224
mp 13920 14214 14225
mp 13914 13915 14226
intro 14227
imp 174 76
spec 196 1 3417
spec 195 5 14230
mp 14229 14231 3417
mp 182 14228 14232
intro 14233
dne 14234
intro 14235
intro 14236
intro 14237
gen 14238
gen 14239
gen 14240
gen 14241
gen 14242
gen 14243
mp 220 13908 14244
intro 14245
imp 3618 76
spec 185 1 3417
spec 184 5 14248
imp 108 76
imp 14250 13720
spec 176 5 3417
spec 14251 1 14252
mp 170 14253 3417
mp 174 14249 14254
imp 570 108
spec 97 5 3417
spec 14256 1 14257
subst 3618 1 5 3417 3733
mp 91 14258 14259
mp 95 3417 14260
intro 14261
mp 14247 14255 14262
intro 14263
gen 14264
gen 14265
mp 197 14246 14266
intro 14267
= 147 17
imp 14269 76
all 14270
imp 14271 76
spec 159 5 3417
= 199 17
imp 14274 76
all 14275
imp 14276 76
= 199 5
imp 14278 76
all 14279
imp 14280 76
imp 95 14281
imp 14277 14282
all 14283
spec 112 6 3417
spec 14284 1 14285
spec 11807 5 14286
imp 570 76
imp 14288 11805
imp 108 14289
spec 185 5 3417
spec 14290 1 14291
mp 95 14292 3417
mp 178 14293 3417
mp 182 14287 14294
mp 174 14295 3417
mp 14272 14273 14296
intro 14297
dne 14298
intro 14299
intro 14300
gen 14301
gen 14302
mp 190 14268 14303
intro 14304
spec 168 1 3417
mp 162 14306 3417
= 199 99
imp 14308 76
all 14309
imp 14310 76
spec 14309 1 3417
+ 198 5
= 14313 1
= 1 120
refl 122
law 14316
subst 14315 122 17 3417 14317
subst 3209 17 122 14318 3425
= 14313 115
subst 3428 5 163 3417 3615
+ 316 8103
+ 99 163
+ 114 6
= 1 14324
= 14324 1
+ 99 317
+ 316 5
+ 114 14328
= 14329 1
+ 316 100
+ 316 8036
= 14332 317
spec 8016 1 8017
refl 14331
law 14335
subst 14333 100 8103 14334 14336
+ 114 317
+ 316 115
= 14338 14339
spec 8025 316 8026
spec 14340 1 14341
subst 14330 14331 14322 14337 14342
= 14324 115
= 6 1
+ 1 316
spec 15 1 3417
spec 14 316 14347
+ 5 316
= 1 14349
= 14349 1
+ 1 0
s 14352
+ 5 0
s 14354
= 14355 163
add0 1
law 14357
refl 14353
law 14359
subst 14356 14352 1 14358 14360
addS 1 0
law 14362
subst 14351 14353 163 14361 14363
refl 14346
law 14365
subst 14350 14346 163 14364 14366
subst 14345 14346 317 14348 14367
refl 14323
law 14369
subst 14344 163 317 14368 14370
subst 14326 14327 14322 14343 14371
subst 14325 14323 14322 14372 14370
+ 316 99
+ 14374 1
+ 316 114
+ 14376 5
= 14377 1
+ 14376 1
= 14379 14339
+ 14328 1
+ 316 8
= 14381 14382
all 14383
spec 23 316 3417
spec 14384 99 14385
spec 14380 1 14386
subst 14378 14331 14322 14337 14387
= 14313 13
= 198 1
+ 99 316
spec 8016 316 8017
+ 114 316
= 1 14393
= 14393 1
+ 99 0
s 14396
+ 114 0
s 14398
= 14399 163
add0 99
law 14401
refl 14397
law 14403
subst 14400 14396 99 14402 14404
addS 99 0
law 14406
subst 14395 14397 221 14405 14407
refl 14391
law 14409
subst 14394 14391 221 14408 14410
subst 14390 14391 14374 14392 14411
refl 333
law 14413
subst 14389 221 14374 14412 14414
subst 14314 14375 14322 14388 14415
subst 14314 14322 14323 14373 14416
subst 14320 163 5 14321 14417
subst 14314 122 17 14319 14418
mp 11798 14312 14419
intro 14420
mp 14311 3417 14421
intro 14422
gen 14423
mp 166 14307 14424
intro 14425
dne 14426
mp 11801 3417 14427
intro 14428
= 99 100
subst 3618 1 0 3417 3733
= 1 14396
+ 17 0
add0 17
law 14434
refl 14433
law 14436
subst 14432 14433 17 14435 14437
subst 14430 0 1 14431 14438
subst 13282 25 5 3417 14439
mp 37 3417 14440
intro 14441
dne 14442
mp 11801 3417 14443
intro 14444
mp 162 14429 14445
intro 14446
dne 14447
mp 11801 3417 14448
intro 14449
gen 14450
mp 94 3417 14451
intro 14452
dne 14453
intro 14454
intro 14455
gen 14456
gen 14457
mp 186 14305 14458
intro 14459
imp 182 76
= 8 146
imp 14462 76
all 14463
imp 14464 76
imp 14461 14465
all 14466
imp 176 14467
all 14468
imp 84 76
= 8 0
imp 14471 76
all 14472
imp 14473 76
imp 14470 14474
all 14475
ind 176
spec 84 1 3417
mp 84 3417 14478
intro 14479
dne 14480
intro 14481
gen 14482
mp 14476 14477 14483
= 25 221
imp 14485 76
all 14486
imp 14487 76
= 8 198
imp 14489 76
all 14490
imp 14491 76
spec 153 1 3417
spec 152 17 14493
= 115 5
imp 14495 76
all 14496
imp 14497 76
imp 14498 76
= 8 114
imp 14500 76
all 14501
imp 14502 76
imp 14499 14503
spec 14504 1 3417
= 199 6
imp 14506 76
all 14507
imp 14508 76
imp 14498 14509
spec 153 17 3417
spec 14510 1 14511
mp 108 14512 3417
subst 14281 163 5 14321 14513
mp 11801 3417 14514
intro 14515
mp 14250 14505 14516
mp 13720 14494 14517
subst 14492 163 5 14321 14518
mp 14488 3417 14519
intro 14520
gen 14521
mp 166 14307 14522
intro 14523
dne 14524
mp 14465 3417 14525
intro 14526
= 8 221
imp 14528 76
all 14529
imp 14530 76
spec 84 6 3417
subst 14531 0 1 14431 14532
mp 14465 3417 14533
intro 14534
mp 162 14527 14535
intro 14536
dne 14537
intro 14538
gen 14539
intro 14540
gen 14541
mp 14469 14484 14542
mp 177 14460 14543
intro 14544
= 163 0
imp 14546 76
= 6 163
imp 14548 76
all 14549
imp 14550 76
imp 14547 14551
imp 168 14552
all 14553
= 0 0
imp 14555 76
= 0 163
imp 14557 76
all 14558
imp 14559 76
imp 14556 14560
ind 168
refl 0
law 14563
mp 14555 3417 14564
intro 14565
dne 14566
intro 14567
mp 14561 14562 14568
= 163 163
spec 14549 1 3417
refl 163
law 14572
mp 14570 14571 14573
intro 14574
intro 14575
intro 14576
gen 14577
mp 14554 14569 14578
mp 169 14545 14579
intro 14580
nz 1
law 14582
+ 5 163
= 14584 14354
+ 1 6
= 14586 14352
= 6 0
imp 14587 14588
+ 1 146
= 14590 13
= 146 5
imp 14591 14592
all 14593
spec 46 163 3417
spec 14594 0 14595
spec 14589 5 14596
+ 17 6
= 14598 1
+ 146 5
= 14600 1
= 1 14433
add0 5
law 14603
refl 14354
law 14605
subst 14602 14354 5 14604 14606
subst 14601 5 14354 14607 3417
+ 316 13
= 1 14600
+ 316 17
+ 14611 5
= 14612 1
+ 316 18
= 14614 317
refl 14382
law 14616
subst 14615 8 13 8050 14617
+ 14611 1
+ 316 25
= 14619 14620
spec 14384 5 14385
spec 14621 1 14622
subst 14613 14382 14609 14618 14623
= 14600 13
= 146 1
spec 8048 316 8049
+ 17 316
= 1 14628
= 14628 1
s 14433
= 14631 163
refl 14355
law 14633
subst 14632 14354 5 14604 14634
addS 5 0
law 14636
subst 14630 14355 6 14635 14637
refl 14349
law 14639
subst 14629 14349 6 14638 14640
subst 14626 14349 14328 14627 14641
refl 7
law 14643
subst 14625 6 14328 14642 14644
subst 14601 14381 14609 14624 14645
subst 14610 7 14609 14646 14644
+ 5 317
+ 17 14328
= 14649 1
+ 17 317
= 14651 14620
spec 8068 316 8069
spec 14652 1 14653
subst 14650 14382 14609 14618 14654
= 14598 25
refl 14584
law 14657
subst 14656 163 317 14368 14658
subst 14599 14648 14609 14655 14659
subst 14599 14609 7 14647 14660
subst 14599 7 14354 14608 14661
mp 14585 14597 14662
mp 14546 14583 14663
mp 76 3417 14664
intro 14665
gen 14666
mp 157 3417 14667
intro 14668
dne 14669
intro 14670
gen 14671
mp 160 14581 14672
intro 14673
= 333 146
imp 14675 76
all 14676
imp 14677 76
spec 14676 1 3417
+ 221 5
= 14680 163
= 1 122
refl 25
law 14683
subst 14682 25 5 3417 14684
subst 3428 5 25 14685 3615
= 14680 1
+ 316 42
s 25
s 122
= 1 14690
= 14690 1
+ 42 316
+ 7975 316
= 14694 1
+ 1 14611
= 14648 14382
spec 34 1 3417
spec 33 316 14698
spec 14697 17 14699
+ 1 14628
+ 5 14391
= 14702 8
spec 8104 316 8105
refl 14701
law 14705
subst 14703 14628 14611 14704 14706
+ 7975 1
= 14708 8001
spec 23 1 3417
spec 22 17 14710
spec 14709 316 14711
subst 14695 14701 14696 14707 14712
subst 14695 14696 14688 14700 14713
s 42
= 1 14694
+ 42 0
s 14717
+ 7975 0
s 14719
= 14720 163
add0 42
law 14722
refl 14718
law 14724
subst 14721 14717 42 14723 14725
addS 42 0
law 14727
subst 14695 14718 14715 14726 14728
refl 14693
law 14730
subst 14716 14693 14715 14729 14731
= 14690 163
refl 14689
law 14734
subst 14733 25 42 8106 14735
subst 14692 14715 14693 14732 14736
subst 14692 14693 14688 14714 14737
subst 14691 14689 14688 14738 14735
+ 14374 5
= 14740 1
+ 316 122
= 14742 317
refl 14620
law 14744
subst 14743 25 42 8106 14745
= 14375 14331
spec 14384 17 14385
spec 14747 1 14748
subst 14741 14620 14688 14746 14749
= 14680 13
= 221 1
= 1 14391
= 14391 1
= 14397 163
refl 14631
law 14756
subst 14755 14433 17 14435 14757
addS 17 0
law 14759
subst 14754 14631 146 14758 14760
refl 14628
law 14762
subst 14753 14628 146 14761 14763
subst 14752 14628 14611 14704 14764
refl 147
law 14766
subst 14751 146 14611 14765 14767
subst 14687 14619 14688 14750 14768
subst 14687 14688 14689 14739 14769
subst 14681 25 5 14686 14770
mp 148 14679 14771
intro 14772
mp 14678 3417 14773
intro 14774
gen 14775
mp 94 3417 14776
intro 14777
dne 14778
intro 14779
gen 14780
gen 14781
mp 154 14674 14782
intro 14783
* 200 99
+ 14785 1
= 14786 133
imp 14787 76
all 14788
imp 14789 76
* 506 114
+ 14791 1
= 14792 14785
imp 14793 76
all 14794
imp 14795 76
* 5 99
* 114 1
+ 14797 14798
+ 14785 14799
= 14800 133
spec 14794 14799 3417
* 17 114
+ 14803 57
+ 14791 14804
* 1 99
= 14805 14806
+ 200 5
+ 506 17
= 1 14809
refl 14808
law 14811
subst 14810 14808 114 3417 14812
subst 8124 114 14808 14813 8126
* 14809 5
+ 14803 14815
+ 14791 14816
* 14809 1
= 14817 14818
= 1 8036
refl 100
law 14821
subst 14820 100 17 3417 14822
subst 3209 17 100 14823 3425
= 14817 1
* 1 200
* 99 200
+ 14797 14827
+ 14826 14828
+ 57 14829
* 14808 100
* 14809 8036
= 1 14832
= 14832 1
+ 5 200
* 14835 8103
+ 17 506
+ 5 114
* 14837 14838
= 14839 1
+ 57 14797
+ 14826 14827
+ 14841 14842
* 5 17
+ 14844 14803
* 5 506
* 114 506
+ 14846 14847
+ 14845 14848
= 14849 1
+ 14797 14842
+ 57 14851
+ 14803 14848
+ 14844 14853
+ 14844 1
= 14854 14855
+ 14846 1
+ 14803 14857
+ 14803 1
+ 14846 14859
= 14858 14860
+ 14827 8
+ 14827 1
+ 5 14863
= 14862 14864
all 14865
spec 34 14797 3417
spec 14866 14826 14867
spec 14861 14827 14868
refl 14852
law 14870
subst 14856 14851 14829 14869 14871
+ 14845 1
+ 14844 14859
= 14873 14874
* 17 99
+ 14876 5
+ 14877 1
+ 14876 8
= 14878 14879
all 14880
spec 23 57 3417
spec 14881 14797 14882
spec 14875 14842 14883
subst 14850 14852 14830 14872 14884
* 5 8103
* 200 8103
+ 14886 14887
* 17 14838
* 506 14838
+ 14889 14890
= 14891 1
+ 14841 14887
+ 14845 14890
= 14894 14873
= 14890 1
* 200 1
+ 14897 14785
* 506 5
+ 14899 14791
= 14900 1
+ 14826 14785
+ 14846 14791
= 14903 14857
* 506 1
* 1 506
= 14905 14906
spec 59 200 3417
spec 14907 99 14908
refl 14902
law 14910
subst 14904 14785 14827 14909 14911
+ 1 14791
= 14900 14913
spec 14907 1 14908
refl 14898
law 14916
subst 14914 14897 14826 14915 14917
subst 14901 14902 14842 14912 14918
* 506 8
+ 14899 14905
= 14920 14921
* 584 8
* 584 5
* 584 1
+ 14924 14925
= 14923 14926
all 14927
spec 67 200 3417
spec 14928 1 14929
spec 14922 99 14930
subst 14896 14898 14842 14919 14931
refl 14893
law 14933
subst 14895 14887 14842 14932 14934
+ 1 14890
= 14891 14936
= 14889 1
+ 52 14797
+ 62 14803
+ 1 14803
= 14940 14941
* 1 17
= 63 14943
spec 59 5 3417
spec 14944 1 14945
refl 14939
law 14947
subst 14942 52 57 14946 14948
* 99 8
* 99 1
+ 135 14951
= 14950 14952
all 14953
spec 67 5 3417
spec 14954 1 14955
spec 65 99 14956
subst 14938 14939 14841 14949 14957
refl 14888
law 14959
subst 14937 14886 14841 14958 14960
subst 14892 14893 14843 14935 14961
* 14837 1
+ 63 14905
= 14963 14964
* 122 1
+ 14951 52
= 14966 14967
all 14968
spec 73 5 3417
spec 14969 200 14970
spec 14965 8103 14971
subst 14840 14888 14843 14962 14972
subst 14840 14843 14830 14885 14973
* 14835 100
* 14837 8036
= 14976 14963
refl 14975
law 14978
subst 14977 100 8103 14334 14979
* 1 8036
= 14832 14981
+ 1 506
= 2148 14983
spec 15 200 3417
spec 14984 5 14985
refl 14831
law 14987
subst 14982 14808 14835 14986 14988
subst 14834 14975 14836 14980 14989
subst 14834 14836 14830 14974 14990
subst 14833 14831 14830 14991 14988
+ 14826 14797
+ 57 14993
+ 14827 14994
+ 14846 14803
+ 14844 14996
+ 14847 14997
= 14998 1
+ 14827 14993
+ 57 15000
+ 14847 14996
+ 14844 15002
= 15003 14855
= 15002 1
+ 14827 14797
+ 14826 15006
+ 14847 14803
+ 14846 15008
= 15009 14857
+ 14847 1
+ 1 14847
= 15011 15012
spec 15 14827 3417
spec 15013 14797 15014
refl 15007
law 15016
subst 15010 15006 14828 15015 15017
+ 14847 14857
+ 14846 15011
= 15019 15020
* 200 584
+ 15022 8
+ 15022 1
+ 5 15024
= 15023 15025
all 15026
spec 34 14827 3417
spec 15027 14826 15028
spec 15021 14797 15029
subst 15005 15007 14829 15018 15030
refl 15001
law 15032
subst 15004 15000 14829 15031 15033
+ 14847 14855
+ 14844 15011
= 15035 15036
spec 15027 57 15028
spec 15037 14993 15038
subst 14999 15001 14830 15034 15039
* 14808 1
+ 14797 15041
+ 14827 15042
+ 14847 14816
= 15044 15011
= 14816 1
+ 57 14826
+ 14797 15047
+ 14844 14846
+ 14803 15049
= 15050 1
+ 14797 14826
+ 57 15052
+ 14803 14846
+ 14844 15054
= 15055 14855
= 14859 14941
spec 15 14797 3417
spec 15057 14826 15058
refl 15053
law 15060
subst 15056 15052 14993 15059 15061
+ 14803 14855
= 15063 14874
spec 14866 57 14867
spec 15064 14826 15065
subst 15051 15053 14994 15062 15066
= 14816 14859
= 14815 1
* 14835 1
* 14837 5
= 15071 1
+ 52 14897
+ 62 14899
= 15074 1
+ 57 14897
+ 14844 14899
= 15077 14855
refl 15076
law 15079
subst 15078 14897 14826 14915 15080
+ 1 14899
= 15074 15082
refl 15073
law 15084
subst 15083 52 57 14946 15085
subst 15075 15076 15047 15081 15086
spec 14965 1 14971
subst 15072 15073 15047 15087 15088
= 14815 57
refl 15041
law 15091
subst 15090 14808 14835 14986 15092
subst 15069 15070 15047 15089 15093
refl 15042
law 15095
subst 15068 15041 15047 15094 15096
subst 15046 15048 14994 15067 15097
refl 15043
law 15099
subst 15045 15042 14994 15098 15100
+ 1 14816
= 14817 15102
+ 14785 15042
refl 15104
law 15105
subst 15103 14785 14827 14909 15106
subst 14825 15043 14995 15101 15107
subst 14825 14995 14830 15040 15108
subst 14825 14830 14831 14992 15109
subst 14819 100 17 14824 15110
subst 14807 14808 114 14814 15111
mp 14801 14802 15112
intro 15113
mp 14796 3417 15114
intro 15115
gen 15116
mp 103 3417 15117
intro 15118
dne 15119
mp 14790 3417 15120
intro 15121
gen 15122
mp 118 3417 15123
intro 15124
dne 15125
intro 15126
intro 15127
gen 15128
gen 15129
gen 15130
gen 15131
mp 145 14784 15132
intro 15133
+ 200 99
+ 15135 1
= 15136 120
imp 15137 76
all 15138
imp 15139 76
+ 506 114
+ 15141 1
= 15142 15135
imp 15143 76
all 15144
imp 15145 76
+ 15135 8
= 15147 120
spec 15144 8 3417
+ 15141 18
= 15150 8103
+ 14809 1
= 15150 15152
= 15150 1
+ 99 200
+ 5 15155
+ 1 15156
+ 14808 100
+ 14809 8036
= 1 15159
= 15159 1
+ 14835 8103
+ 14837 14838
= 15163 1
+ 1 15155
+ 5 15165
spec 32 15155 8070
+ 200 8103
+ 5 15168
+ 506 14838
+ 17 15170
= 15171 25
= 15170 1
+ 1 15135
+ 5 15141
= 15175 8
spec 14984 99 14985
refl 15174
law 15178
subst 15176 15135 15155 15177 15179
+ 506 8
+ 5 2148
= 15181 15182
+ 584 8
+ 5 10236
= 15184 15185
all 15186
spec 34 200 3417
spec 15187 1 15188
spec 15183 99 15189
subst 15173 15174 15165 15180 15190
refl 15169
law 15192
subst 15172 15168 15165 15191 15193
+ 14837 1
+ 17 2148
= 15195 15196
spec 8094 200 8095
spec 15197 8103 15198
subst 15164 15169 15166 15194 15199
subst 15164 15166 15157 15167 15200
+ 14835 100
+ 14837 8036
= 15203 15195
refl 15202
law 15205
subst 15204 100 8103 14334 15206
+ 1 8036
= 15159 15208
refl 15158
law 15210
subst 15209 14808 14835 14986 15211
subst 15161 15202 15162 15207 15212
subst 15161 15162 15157 15201 15213
subst 15160 15158 15157 15214 15211
+ 15155 13
+ 114 506
+ 15217 7972
= 15218 1
+ 1 14835
+ 99 15220
+ 5 14837
+ 114 15222
= 15223 1
+ 99 14835
+ 1 15225
+ 114 14837
+ 5 15227
= 15228 8
+ 114 25
= 15230 8090
spec 8025 5 8026
spec 15231 200 15232
refl 15226
law 15234
subst 15229 15225 15156 15233 15235
spec 7992 14835 8027
subst 15224 15226 15157 15236 15237
+ 200 13
+ 99 15239
+ 506 7972
+ 114 15241
= 15242 115
= 15241 1
+ 1 14808
+ 5 14809
= 15246 8
refl 15245
law 15248
subst 15247 14808 14835 14986 15249
spec 15183 5 15189
subst 15244 15245 15220 15250 15251
refl 15240
law 15253
subst 15243 15239 15220 15252 15254
+ 15217 1
+ 114 2148
= 15256 15257
+ 14808 1
= 15259 8022
all 15260
spec 23 99 3417
spec 15261 200 15262
spec 15258 13 15263
subst 15219 15240 15221 15255 15264
subst 15219 15221 15157 15238 15265
+ 15155 8
+ 15217 18
= 15268 15256
refl 15267
law 15270
subst 15269 8 13 8050 15271
= 15150 8054
refl 15147
law 15274
subst 15273 15135 15155 15177 15275
subst 15154 15267 15216 15272 15276
subst 15154 15216 15157 15266 15277
subst 15154 15157 15158 15215 15278
subst 15153 100 17 14824 15279
subst 15151 14808 114 14814 15280
mp 15148 15149 15281
intro 15282
mp 15146 3417 15283
intro 15284
gen 15285
mp 103 3417 15286
intro 15287
dne 15288
mp 15140 3417 15289
intro 15290
gen 15291
mp 118 3417 15292
intro 15293
dne 15294
intro 15295
intro 15296
gen 15297
gen 15298
gen 15299
gen 15300
mp 132 15134 15301
intro 15302
= 115 17
imp 15304 76
all 15305
imp 15306 76
= 918 99
imp 15308 76
all 15309
imp 15310 76
= 7990 17
spec 15309 8 3417
+ 200 18
= 15314 1
= 15314 13
= 1 114
+ 200 17
= 1 15318
refl 8036
law 15320
subst 15319 8036 99 3417 15321
refl 99
law 15323
subst 15317 99 8036 15322 15324
+ 1 14838
+ 15318 5
= 1 15327
= 15327 1
+ 14838 1
+ 17 200
+ 15331 5
= 15332 1
+ 5 8015
spec 32 114 8070
+ 17 14808
= 15336 25
= 918 8117
spec 15 114 3417
spec 15338 1 15339
refl 7991
law 15341
subst 15337 115 8015 15340 15342
+ 15331 1
+ 17 918
= 15344 15345
spec 8094 114 8095
spec 15346 1 15347
subst 15333 7991 15334 15343 15348
subst 15333 15334 15326 15335 15349
= 15327 13
spec 15338 5 15339
refl 8037
law 15353
subst 15351 8036 14838 15352 15354
subst 15329 15330 15326 15350 15355
subst 15328 8037 15326 15356 15354
+ 114 13
+ 200 7972
= 15359 1
+ 5 15318
= 15361 8
refl 15208
law 15363
subst 15362 8036 14838 15352 15364
all 15183
spec 34 114 3417
spec 15366 1 15367
spec 8024 5 15368
subst 15360 15208 15326 15365 15369
= 15314 918
refl 7990
law 15372
subst 15371 8 13 8050 15373
subst 15315 15358 15326 15370 15374
subst 15315 15326 8037 15357 15375
subst 15316 8036 99 15325 15376
subst 15315 100 17 14824 15377
mp 15312 15313 15378
intro 15379
mp 15311 3417 15380
intro 15381
gen 15382
mp 103 3417 15383
intro 15384
dne 15385
mp 15307 3417 15386
intro 15387
gen 15388
mp 103 3417 15389
intro 15390
dne 15391
intro 15392
intro 15393
gen 15394
gen 15395
gen 15396
mp 113 15303 15397
intro 15398
= 14354 1
spec 93 0 3417
= 14433 1
subst 15402 5 1 3417 14604
mp 15400 15401 15403
intro 15404
intro 15405
gen 15406
gen 15407
mp 98 15399 15408
intro 15409
= 14346 163
spec 87 316 3417
= 1 6
subst 15413 163 317 14368 14573
subst 14351 317 163 15414 14348
mp 15411 15412 15415
intro 15416
gen 15417
mp 90 15410 15418
intro 15419
spec 82 1 3417
spec 3 1 3417
mp 3 15421 15422
intro 15423
gen 15424
mp 85 15420 15425
intro 15426
= 14352 1
spec 77 0 3417
mp 15428 15429 14358
intro 15430
gen 15431
mp 80 15427 15432
intro 15433
* 5439 5
= 15435 1
* 1 18
* 5 5439
= 15438 1
+ 14943 57
+ 14797 14844
= 15441 1
+ 63 57
+ 135 14844
+ 135 1
= 15444 15445
spec 59 1 3417
spec 58 5 15447
refl 15443
law 15449
subst 15446 57 52 15448 15450
+ 1 14844
= 15441 15452
spec 58 17 15447
refl 15440
law 15455
subst 15453 14943 63 15454 15456
subst 15442 15443 70 15451 15457
* 5 100
+ 14797 52
= 15459 15460
spec 67 1 3417
spec 66 17 15462
spec 15461 5 15463
subst 15439 15440 70 15458 15464
* 5439 1
* 1 5439
= 15466 15467
spec 59 18 3417
spec 15468 1 15469
subst 15436 15437 70 15465 15470
gen 15471
gen 15472
gen 15473
mp 74 15434 15474
intro 15475
* 17 14584
* 17 163
+ 62 15478
= 15477 15479
imp 65 15480
all 15481
* 5 14352
* 5 0
+ 52 15484
= 15483 15485
ind 65
* 17 14354
= 15488 1
= 62 1
+ 52 0
+ 62 0
+ 62 1
= 15492 15493
* 17 0
= 1 15495
mul0 5
law 15497
refl 15484
law 15499
subst 15496 15484 0 15498 15500
refl 15491
law 15502
subst 15494 0 15484 15501 15503
= 1 15492
add0 52
law 15506
subst 15505 15491 52 15507 15503
subst 15490 15491 15485 15504 15508
= 15488 63
refl 15483
law 15511
subst 15510 14352 1 14358 15512
subst 15489 52 15485 15509 15513
mp 15486 15487 15514
* 99 14598
= 15516 1
* 17 9
* 99 739
= 15519 1
+ 61 17
* 99 18
+ 15522 99
= 15523 1
+ 64 17
* 99 17
+ 15526 135
+ 15527 99
= 15528 1
+ 63 17
+ 62 15530
+ 135 99
+ 15526 15532
+ 15526 1
= 15533 15534
* 99 6
= 1 15536
mulS 17 1
law 15538
refl 15478
law 15540
subst 15537 15478 15530 15539 15541
refl 15531
law 15543
subst 15535 15530 15478 15542 15544
+ 15527 1
+ 15526 15445
= 15546 15547
* 114 99
+ 15549 5
+ 15550 1
+ 15549 8
= 15551 15552
all 15553
spec 23 62 3417
spec 15554 63 15555
spec 15548 17 15556
subst 15529 15531 15479 15545 15557
= 15523 8103
refl 15521
law 15560
subst 15559 61 64 3417 15561
subst 15524 15525 15479 15558 15562
mulS 17 8
law 15564
subst 15520 15521 15479 15563 15565
= 15516 14951
addS 5 1
law 15568
refl 15477
law 15570
subst 15567 14584 9 15569 15571
subst 15517 15518 15479 15566 15572
intro 15573
gen 15574
mp 15482 15515 15575
gen 15576
gen 15577
mp 68 15476 15578
intro 15579
* 5 163
* 163 5
= 15581 15582
imp 58 15583
all 15584
* 1 0
= 15586 48
ind 58
= 15484 1
* 0 5
= 1 15590
spec 49 1 3417
refl 48
law 15593
subst 15591 48 0 15592 15594
mul0 1
law 15596
subst 15589 0 48 15595 15597
mp 15587 15588 15598
* 17 6
= 15600 1
+ 52 5
+ 62 17
= 15603 1
+ 57 5
* 6 17
= 1 15606
spec 55 1 3417
spec 54 5 15608
refl 15582
law 15610
subst 15607 15582 15605 15609 15611
= 15603 42
refl 15602
law 15614
subst 15613 52 57 3417 15615
subst 15604 15605 15582 15612 15616
mulS 5 1
law 15618
subst 15601 15602 15582 15617 15619
intro 15620
gen 15621
mp 15585 15599 15622
gen 15623
mp 60 15580 15624
intro 15625
* 6 163
+ 15581 163
= 15627 15628
imp 54 15629
all 15630
* 163 0
+ 15586 0
= 15632 15633
ind 54
* 6 0
= 15636 1
= 0 1
+ 15484 0
= 1 15639
add0 15586
law 15641
refl 15633
law 15643
subst 15640 15633 15586 15642 15644
= 1 15484
refl 15586
law 15647
subst 15646 15586 0 15597 15648
subst 15638 15586 15633 15645 15649
mul0 163
law 15651
subst 15637 0 15633 15650 15652
mp 15634 15635 15653
* 146 6
= 15655 1
+ 51 6
+ 409 146
= 15658 1
+ 53 6
+ 62 5
+ 15661 146
= 15662 1
+ 53 5
s 15664
+ 15661 17
s 15666
= 15667 1
+ 15602 1
s 15669
+ 15603 5
s 15671
= 15672 1
+ 15602 163
+ 15603 6
= 15675 14586
= 1 15600
refl 15581
law 15678
subst 15677 15581 15602 15619 15679
refl 15674
law 15681
subst 15676 15602 15581 15680 15682
= 1 15675
addS 15602 1
law 15685
subst 15684 15674 15670 15686 15682
subst 15673 15674 15628 15683 15687
= 15667 163
+ 15661 1
+ 15493 5
= 15690 15691
+ 15526 5
+ 15693 1
+ 15534 5
= 15694 15695
all 15696
spec 29 52 3417
spec 15697 1 15698
spec 15692 5 15699
refl 15665
law 15701
subst 15689 15664 15669 15700 15702
subst 15668 15670 15628 15688 15703
addS 53 5
law 15705
subst 15663 15665 15628 15704 15706
= 15658 14590
refl 15657
law 15709
subst 15708 51 53 3417 15710
subst 15659 15660 15628 15707 15711
mulS 6 1
law 15713
subst 15656 15657 15628 15712 15714
intro 15715
gen 15716
mp 15631 15654 15717
gen 15718
mp 56 15626 15719
intro 15720
* 0 163
= 15722 0
imp 49 15723
all 15724
* 0 0
= 15726 0
ind 49
mul0 0
law 15729
mp 15727 15728 15730
* 0 6
= 15732 1
+ 48 0
+ 15590 0
= 15735 1
add0 48
law 15737
subst 15736 48 0 3417 15738
mulS 0 1
law 15740
subst 15733 15734 0 15739 15741
intro 15742
gen 15743
mp 15725 15731 15744
mp 50 15721 15745
intro 15746
= 100 25
imp 15748 13696
= 115 8
= 114 5
imp 15750 15751
all 15752
spec 40 17 3417
spec 15753 5 15754
spec 15749 1 15755
= 122 1
= 7975 1
spec 14 5 14347
subst 15758 13 8 15759 3417
subst 15757 42 8 15760 8106
mp 36 15756 15761
intro 15762
gen 15763
gen 15764
gen 15765
mp 47 15747 15766
intro 15767
+ 17 163
= 15769 14584
imp 15770 37
imp 38 15771
all 15772
= 14354 14352
imp 15774 91
ind 38
subst 15402 14352 1 14358 3417
subst 570 14354 1 15777 14607
intro 15778
mp 15775 15776 15779
= 14689 9
inj 25 8
law 15782
+ 99 6
= 15784 1
subst 15785 14584 9 15569 3417
= 1 15784
addS 17 1
law 15788
refl 15769
law 15790
subst 15787 15769 14689 15789 15791
subst 14692 15769 9 15786 15792
mp 15781 15783 15793
mp 36 3417 15794
intro 15795
intro 15796
gen 15797
mp 15773 15780 15798
gen 15799
gen 15800
mp 41 15768 15801
intro 15802
+ 99 18
= 15804 1
+ 5439 5
= 15806 1
+ 7972 1
+ 7964 1
= 15809 7988
spec 8094 17 8095
spec 15810 1 15811
= 15806 13
spec 8104 5 8105
refl 19
law 15815
subst 15813 18 7972 15814 15816
subst 15807 15808 31 15812 15817
= 1 15806
+ 5439 1
= 15820 7987
spec 8039 5 8040
spec 15821 1 15822
subst 15819 19 20 15823 15816
subst 15805 19 31 15818 15824
gen 15825
gen 15826
gen 15827
mp 35 15803 15828
intro 15829
+ 17 13
+ 122 17
= 1 15832
spec 8039 1 8040
spec 8093 5 15834
refl 26
law 15836
subst 15833 26 15831 15835 15837
= 15804 100
refl 20
law 15840
subst 15839 8 13 8050 15841
subst 15805 15831 26 15838 15842
subst 15807 20 26 15843 15823
gen 15844
gen 15845
gen 15846
mp 30 15830 15847
intro 15848
+ 18 163
+ 17 14584
= 15850 15851
imp 21 15852
all 15853
+ 8 0
+ 5 14352
= 15855 15856
ind 21
+ 18 0
= 15859 1
= 18 25
= 1 14354
refl 14352
law 15863
subst 15862 14352 1 14358 15864
refl 8
law 15866
subst 15861 1 14352 15865 15867
add0 8
law 15869
subst 15860 8 15856 15868 15870
mp 15857 15858 15871
+ 5439 6
= 15873 1
s 19
s 15806
= 15876 1
s 20
s 15804
= 15879 1
+ 17 9
+ 99 739
= 15882 100
= 1 14598
subst 15884 14584 9 15569 14658
refl 15881
law 15886
subst 15883 9 14584 15885 15887
= 1 15882
addS 17 8
law 15890
subst 15889 15881 15878 15891 15887
subst 15880 15881 15851 15888 15892
= 15876 163
refl 15875
law 15895
subst 15894 19 20 3417 15896
subst 15877 15878 15851 15893 15897
addS 18 1
law 15899
subst 15874 15875 15851 15898 15900
intro 15901
gen 15902
mp 15854 15872 15903
gen 15904
gen 15905
mp 24 15849 15906
intro 15907
+ 163 5
= 14584 15909
imp 14 15910
all 15911
= 14352 2
ind 14
+ 0 5
= 1 15915
refl 2
law 15917
subst 15916 2 1 15422 15918
subst 15400 1 2 15919 14358
mp 15913 15914 15920
= 739 1
s 13
+ 6 17
= 1 15924
spec 11 1 3417
spec 10 5 15926
refl 15909
law 15928
subst 15925 15909 15923 15927 15929
= 739 163
refl 9
law 15932
subst 15931 8 13 3417 15933
subst 15922 15923 15909 15930 15934
subst 14599 9 15909 15935 15569
intro 15936
gen 15937
mp 15912 15921 15938
gen 15939
mp 16 15908 15940
intro 15941
+ 6 163
s 14584
= 15943 15944
imp 10 15945
all 15946
+ 163 0
= 15948 14353
ind 10
+ 6 0
= 15951 1
subst 14548 1 14352 15865 14573
add0 163
law 15954
subst 15952 163 14353 15953 15955
mp 15949 15950 15956
+ 146 6
= 15958 1
s 7
s 14600
= 15961 1
s 9
s 739
= 15964 163
refl 15963
law 15966
subst 15965 9 14584 15885 15967
= 15961 163
refl 15960
law 15970
subst 15969 7 9 3417 15971
subst 15962 15963 15944 15968 15972
addS 6 1
law 15974
subst 15959 15960 15944 15973 15975
intro 15976
gen 15977
mp 15947 15957 15978
gen 15979
mp 12 15942 15980
intro 15981
+ 0 163
= 15983 163
imp 3 15984
all 15985
= 3735 0
ind 3
mp 15987 15988 3738
+ 0 6
= 15990 1
s 2
s 15915
= 15993 163
refl 15992
law 15995
subst 15994 2 1 3417 15996
addS 0 1
law 15998
subst 15991 15992 163 15997 15999
intro 16000
gen 16001
mp 15986 15989 16002
mp 4 15982 16003"
run_cmd PeanisMeta.Checked.install ``target ``certificate `Replay.verified
theorem paProof : target.scoped 0 0 ∧ target.firstOrder ∧ Peanis.Derives .pa [] target :=
  (Peanis.accept_iff (m := .pa) (p := target)).mp ⟨certificate,verified⟩
theorem paSound (ρ : Peanis.Env) : Peanis.Holds ρ target :=
  Peanis.accept_sound verified ρ
theorem paConsistent : ¬ Peanis.Derives .pa [] .bot := Peanis.consistent .pa
theorem exportedNegative :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, (((∀ n8 : Nat, ((((Nat.succ n4) + n8) = n3) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n10) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → (n15 = n17)) → (((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → False) → (n15 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n4) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n4 + n17) = n10) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n4 + n17) = n10) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n10 : Nat, ((((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9))) → False)) → False) → (((∀ n10 : Nat, ((n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)) → False)) → False) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, ((((Nat.succ n10) + n11) = n2) → False)) → False) → ((∀ n11 : Nat, (((∀ n12 : Nat, (((((((∀ n13 : Nat, ((((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, (((∀ n14 : Nat, (((((∀ n15 : Nat, (((∀ n16 : Nat, (((((∀ n17 : Nat, ((((((((∀ n18 : Nat, ((((Nat.succ n2) + n18) = n10) → False)) → False) → (n17 = 0)) → ((((∀ n18 : Nat, (((n10 + n18) = n2) → False)) → False) → ((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((∀ n21 : Nat, (((((n10 + n18) = n2) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n2) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n10) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n22 : Nat, (((∀ n23 : Nat, (((((((∀ n24 : Nat, ((((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n24 : Nat, (∀ n25 : Nat, (((∀ n26 : Nat, ((((Nat.succ n24) + n26) = n18) → False)) → False) → (((((∀ n26 : Nat, ((((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)) → False)) → False) → False)) → False) → ((((∀ n26 : Nat, ((((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) → False)) → False) → (((∀ n26 : Nat, ((n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))) → False)) → False) → False)) → False))))) → (((((∀ n24 : Nat, ((((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23))) → False)) → False) → (((∀ n24 : Nat, ((n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n20 * n21) * n17) = n19) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → False) → (n15 = n17)) → ((((∀ n18 : Nat, ((n10 = (n18 + n18)) → False)) → False) → (n15 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n17 : Nat, ((((Nat.succ n10) + n17) = n4) → False)) → False) → (n16 = 0)) → ((((∀ n17 : Nat, (((n4 + n17) = n10) → False)) → False) → ((∀ n17 : Nat, (((∀ n18 : Nat, (((∀ n19 : Nat, (((∀ n20 : Nat, (((((n4 + n17) = n10) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n10) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n4) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n21 : Nat, (((∀ n22 : Nat, (((((((∀ n23 : Nat, ((((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n23 : Nat, (∀ n24 : Nat, (((∀ n25 : Nat, ((((Nat.succ n23) + n25) = n17) → False)) → False) → (((((∀ n25 : Nat, ((((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)) → False)) → False) → False)) → False) → ((((∀ n25 : Nat, ((((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) → False)) → False) → (((∀ n25 : Nat, ((n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))) → False)) → False) → False)) → False))))) → (((((∀ n23 : Nat, ((((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22))) → False)) → False) → (((∀ n23 : Nat, ((n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n19 * n20) * n16) = n18) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n13 = (n15 * n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n15 : Nat, ((((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n15 : Nat, ((n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)) → False)) → False) → False)) → False) → ((n12 = (n13 * n14)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n13 : Nat, ((((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) → False)) → False) → (((∀ n13 : Nat, ((n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n8 : Nat, (((∀ n9 : Nat, (((((((∀ n10 : Nat, ((((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1))) → False)) → False) → (((∀ n10 : Nat, ((n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)) → False)) → False) → False)) → False) → ((((((((∀ n10 : Nat, ((((Nat.succ n2) + n10) = n4) → False)) → False) → (n9 = 0)) → ((((∀ n10 : Nat, (((n4 + n10) = n2) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((∀ n12 : Nat, (((∀ n13 : Nat, (((((n4 + n10) = n2) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n2) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n4) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n14 : Nat, (((∀ n15 : Nat, (((((((∀ n16 : Nat, ((((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n16 : Nat, (∀ n17 : Nat, (((∀ n18 : Nat, ((((Nat.succ n16) + n18) = n10) → False)) → False) → (((((∀ n18 : Nat, ((((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)) → False)) → False) → False)) → False) → ((((∀ n18 : Nat, ((((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) → False)) → False) → (((∀ n18 : Nat, ((n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))) → False)) → False) → False)) → False))))) → (((((∀ n16 : Nat, ((((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15))) → False)) → False) → (((∀ n16 : Nat, ((n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n12 * n13) * n9) = n11) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n7 = (n8 * n9)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n5 = (n6 + n7)))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, ((((((((∀ n22 : Nat, ((((Nat.succ n2) + n22) = n14) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = n2) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = n2) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n2) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → (n19 = n21)) → (((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → False) → (n19 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n14) + n21) = n9) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n9 + n21) = n14) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n9 + n21) = n14) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n9) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n14 : Nat, ((((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13))) → False)) → False) → (((∀ n14 : Nat, ((n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)) → False)) → False) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, ((((Nat.succ n14) + n15) = n2) → False)) → False) → ((∀ n15 : Nat, (((∀ n16 : Nat, (((((((∀ n17 : Nat, ((((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, (((∀ n18 : Nat, (((((∀ n19 : Nat, (((∀ n20 : Nat, (((((∀ n21 : Nat, ((((((((∀ n22 : Nat, ((((Nat.succ n2) + n22) = n14) → False)) → False) → (n21 = 0)) → ((((∀ n22 : Nat, (((n14 + n22) = n2) → False)) → False) → ((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((∀ n25 : Nat, (((((n14 + n22) = n2) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n2) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n14) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n26 : Nat, (((∀ n27 : Nat, (((((((∀ n28 : Nat, ((((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n28 : Nat, (∀ n29 : Nat, (((∀ n30 : Nat, ((((Nat.succ n28) + n30) = n22) → False)) → False) → (((((∀ n30 : Nat, ((((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)) → False)) → False) → False)) → False) → ((((∀ n30 : Nat, ((((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) → False)) → False) → (((∀ n30 : Nat, ((n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))) → False)) → False) → False)) → False))))) → (((((∀ n28 : Nat, ((((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27))) → False)) → False) → (((∀ n28 : Nat, ((n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n24 * n25) * n21) = n23) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → (((((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → False) → (n19 = n21)) → ((((∀ n22 : Nat, ((n14 = (n22 + n22)) → False)) → False) → (n19 = 0)) → False)) → False) → False)) → False) → False)) → False) → ((((((((∀ n21 : Nat, ((((Nat.succ n14) + n21) = n9) → False)) → False) → (n20 = 0)) → ((((∀ n21 : Nat, (((n9 + n21) = n14) → False)) → False) → ((∀ n21 : Nat, (((∀ n22 : Nat, (((∀ n23 : Nat, (((∀ n24 : Nat, (((((n9 + n21) = n14) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n14) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n9) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n25 : Nat, (((∀ n26 : Nat, (((((((∀ n27 : Nat, ((((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n27 : Nat, (∀ n28 : Nat, (((∀ n29 : Nat, ((((Nat.succ n27) + n29) = n21) → False)) → False) → (((((∀ n29 : Nat, ((((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)) → False)) → False) → False)) → False) → ((((∀ n29 : Nat, ((((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) → False)) → False) → (((∀ n29 : Nat, ((n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))) → False)) → False) → False)) → False))))) → (((((∀ n27 : Nat, ((((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26))) → False)) → False) → (((∀ n27 : Nat, ((n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n23 * n24) * n20) = n22) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n17 = (n19 * n20)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((((∀ n19 : Nat, ((((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n19 : Nat, ((n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)) → False)) → False) → False)) → False) → ((n16 = (n17 * n18)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n17 : Nat, ((((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) → False)) → False) → (((∀ n17 : Nat, ((n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((∀ n7 : Nat, (((∀ n8 : Nat, (((((((∀ n9 : Nat, ((((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)) → False)) → False) → False)) → False) → (((((((∀ n9 : Nat, ((((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8))) → False)) → False) → (((∀ n9 : Nat, ((n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)) → False)) → False) → False)) → False) → ((∀ n9 : Nat, (((∀ n10 : Nat, ((((Nat.succ n9) + n10) = n3) → False)) → False) → ((∀ n10 : Nat, (((∀ n11 : Nat, (((((((∀ n12 : Nat, ((((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, (((∀ n13 : Nat, (((((((∀ n14 : Nat, ((((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1))) → False)) → False) → (((∀ n14 : Nat, ((n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)) → False)) → False) → False)) → False) → ((((((((∀ n14 : Nat, ((((Nat.succ n2) + n14) = n9) → False)) → False) → (n13 = 0)) → ((((∀ n14 : Nat, (((n9 + n14) = n2) → False)) → False) → ((∀ n14 : Nat, (((∀ n15 : Nat, (((∀ n16 : Nat, (((∀ n17 : Nat, (((((n9 + n14) = n2) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n2) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n9) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n18 : Nat, (((∀ n19 : Nat, (((((((∀ n20 : Nat, ((((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))) → False)) → False) → False)) → False) → ((((∀ n20 : Nat, (∀ n21 : Nat, (((∀ n22 : Nat, ((((Nat.succ n20) + n22) = n14) → False)) → False) → (((((∀ n22 : Nat, ((((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)) → False)) → False) → False)) → False) → ((((∀ n22 : Nat, ((((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) → False)) → False) → (((∀ n22 : Nat, ((n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))) → False)) → False) → False)) → False))))) → (((((∀ n20 : Nat, ((((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19))) → False)) → False) → (((∀ n20 : Nat, ((n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → ((((n16 * n17) * n13) = n15) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False)) → False)) → False) → ((n11 = (n12 * n13)) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (((((∀ n12 : Nat, ((((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) → False)) → False) → (((∀ n12 : Nat, ((n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → False)) → False))) → False)) → False) → False)) → False) → False)) → False) → False)) → False) → (n4 = (n5 + n6))))))))))))) :=
  Peanis.export_negative verified Peanis.emptyEnv
theorem exported (em : ∀ P : Prop, P ∨ ¬P) :
    (∀ n0 : Nat, (∀ n1 : Nat, (∀ n2 : Nat, (∀ n3 : Nat, ((∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, (∀ n7 : Nat, ((∃ n8 : Nat, (((Nat.succ n4) + n8) = n3)) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n5) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n5)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n10)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ (((∃ n18 : Nat, (n10 = (n18 + n18))) → (n15 = n17)) ∧ (((∃ n18 : Nat, (n10 = (n18 + n18))) → False) → (n15 = 0))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n10) + n17) = n4)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n4 + n17) = n10)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n4 + n17) = n10) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ 0) + n10) = (Nat.succ ((Nat.succ 0) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ 0) * n9))) + 0)))) ∧ (((∃ n10 : Nat, (((Nat.succ n6) + n10) = (Nat.succ ((Nat.succ n2) * n9)))) ∧ (∃ n10 : Nat, (n8 = ((n10 * (Nat.succ ((Nat.succ n2) * n9))) + n6)))) ∧ (∀ n10 : Nat, ((∃ n11 : Nat, (((Nat.succ n10) + n11) = n2)) → (∃ n11 : Nat, (∃ n12 : Nat, (((∃ n13 : Nat, (((Nat.succ n11) + n13) = (Nat.succ ((Nat.succ n10) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ n10) * n9))) + n11)))) ∧ ((∃ n13 : Nat, (∃ n14 : Nat, ((∃ n15 : Nat, (∃ n16 : Nat, ((∃ n17 : Nat, ((((∃ n18 : Nat, (((Nat.succ n2) + n18) = n10)) → (n17 = 0)) ∧ ((∃ n18 : Nat, ((n10 + n18) = n2)) → (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (∃ n21 : Nat, (((n10 + n18) = n2) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n2)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n19) + n24) = (Nat.succ ((Nat.succ n2) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n2) * n23))) + n19)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n10)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n20) + n24) = (Nat.succ ((Nat.succ n10) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n10) * n23))) + n20)))))))) ∧ ((∃ n22 : Nat, (∃ n23 : Nat, (((∃ n24 : Nat, (((Nat.succ (Nat.succ 0)) + n24) = (Nat.succ ((Nat.succ 0) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ 0) * n23))) + (Nat.succ 0))))) ∧ ((∀ n24 : Nat, (∀ n25 : Nat, ((∃ n26 : Nat, (((Nat.succ n24) + n26) = n18)) → (((∃ n26 : Nat, (((Nat.succ n25) + n26) = (Nat.succ ((Nat.succ n24) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ n24) * n23))) + n25)))) → ((∃ n26 : Nat, (((Nat.succ ((Nat.succ n24) * n25)) + n26) = (Nat.succ ((Nat.succ (Nat.succ n24)) * n23)))) ∧ (∃ n26 : Nat, (n22 = ((n26 * (Nat.succ ((Nat.succ (Nat.succ n24)) * n23))) + ((Nat.succ n24) * n25))))))))) ∧ ((∃ n24 : Nat, (((Nat.succ n21) + n24) = (Nat.succ ((Nat.succ n18) * n23)))) ∧ (∃ n24 : Nat, (n22 = ((n24 * (Nat.succ ((Nat.succ n18) * n23))) + n21)))))))) ∧ (((n20 * n21) * n17) = n19))))))))))) ∧ ((((∃ n18 : Nat, (n10 = (n18 + n18))) → False) → (n15 = n17)) ∧ ((∃ n18 : Nat, (n10 = (n18 + n18))) → (n15 = 0))))) ∧ ((((∃ n17 : Nat, (((Nat.succ n10) + n17) = n4)) → (n16 = 0)) ∧ ((∃ n17 : Nat, ((n4 + n17) = n10)) → (∃ n17 : Nat, (∃ n18 : Nat, (∃ n19 : Nat, (∃ n20 : Nat, (((n4 + n17) = n10) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n10)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n18) + n23) = (Nat.succ ((Nat.succ n10) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n10) * n22))) + n18)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n4)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n19) + n23) = (Nat.succ ((Nat.succ n4) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n4) * n22))) + n19)))))))) ∧ ((∃ n21 : Nat, (∃ n22 : Nat, (((∃ n23 : Nat, (((Nat.succ (Nat.succ 0)) + n23) = (Nat.succ ((Nat.succ 0) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ 0) * n22))) + (Nat.succ 0))))) ∧ ((∀ n23 : Nat, (∀ n24 : Nat, ((∃ n25 : Nat, (((Nat.succ n23) + n25) = n17)) → (((∃ n25 : Nat, (((Nat.succ n24) + n25) = (Nat.succ ((Nat.succ n23) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ n23) * n22))) + n24)))) → ((∃ n25 : Nat, (((Nat.succ ((Nat.succ n23) * n24)) + n25) = (Nat.succ ((Nat.succ (Nat.succ n23)) * n22)))) ∧ (∃ n25 : Nat, (n21 = ((n25 * (Nat.succ ((Nat.succ (Nat.succ n23)) * n22))) + ((Nat.succ n23) * n24))))))))) ∧ ((∃ n23 : Nat, (((Nat.succ n20) + n23) = (Nat.succ ((Nat.succ n17) * n22)))) ∧ (∃ n23 : Nat, (n21 = ((n23 * (Nat.succ ((Nat.succ n17) * n22))) + n20)))))))) ∧ (((n19 * n20) * n16) = n18))))))))))) ∧ (n13 = (n15 * n16)))))) ∧ (((∃ n15 : Nat, (((Nat.succ n14) + n15) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n15 : Nat, (n0 = ((n15 * (Nat.succ ((Nat.succ n4) * n1))) + n14)))) ∧ (n12 = (n13 * n14)))))) ∧ ((∃ n13 : Nat, (((Nat.succ (n11 + n12)) + n13) = (Nat.succ ((Nat.succ (Nat.succ n10)) * n9)))) ∧ (∃ n13 : Nat, (n8 = ((n13 * (Nat.succ ((Nat.succ (Nat.succ n10)) * n9))) + (n11 + n12))))))))))))))) → ((∃ n8 : Nat, (∃ n9 : Nat, (((∃ n10 : Nat, (((Nat.succ n8) + n10) = (Nat.succ ((Nat.succ n4) * n1)))) ∧ (∃ n10 : Nat, (n0 = ((n10 * (Nat.succ ((Nat.succ n4) * n1))) + n8)))) ∧ ((((∃ n10 : Nat, (((Nat.succ n2) + n10) = n4)) → (n9 = 0)) ∧ ((∃ n10 : Nat, ((n4 + n10) = n2)) → (∃ n10 : Nat, (∃ n11 : Nat, (∃ n12 : Nat, (∃ n13 : Nat, (((n4 + n10) = n2) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n2)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n11) + n16) = (Nat.succ ((Nat.succ n2) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n2) * n15))) + n11)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n4)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n12) + n16) = (Nat.succ ((Nat.succ n4) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n4) * n15))) + n12)))))))) ∧ ((∃ n14 : Nat, (∃ n15 : Nat, (((∃ n16 : Nat, (((Nat.succ (Nat.succ 0)) + n16) = (Nat.succ ((Nat.succ 0) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ 0) * n15))) + (Nat.succ 0))))) ∧ ((∀ n16 : Nat, (∀ n17 : Nat, ((∃ n18 : Nat, (((Nat.succ n16) + n18) = n10)) → (((∃ n18 : Nat, (((Nat.succ n17) + n18) = (Nat.succ ((Nat.succ n16) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ n16) * n15))) + n17)))) → ((∃ n18 : Nat, (((Nat.succ ((Nat.succ n16) * n17)) + n18) = (Nat.succ ((Nat.succ (Nat.succ n16)) * n15)))) ∧ (∃ n18 : Nat, (n14 = ((n18 * (Nat.succ ((Nat.succ (Nat.succ n16)) * n15))) + ((Nat.succ n16) * n17))))))))) ∧ ((∃ n16 : Nat, (((Nat.succ n13) + n16) = (Nat.succ ((Nat.succ n10) * n15)))) ∧ (∃ n16 : Nat, (n14 = ((n16 * (Nat.succ ((Nat.succ n10) * n15))) + n13)))))))) ∧ (((n12 * n13) * n9) = n11))))))))))) ∧ (n7 = (n8 * n9)))))) → (n5 = (n6 + n7)))))))))) → (∀ n4 : Nat, (∀ n5 : Nat, (∀ n6 : Nat, ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n4) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n4)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ n2) + n22) = n14)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = n2)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = n2) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n2)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ (((∃ n22 : Nat, (n14 = (n22 + n22))) → (n19 = n21)) ∧ (((∃ n22 : Nat, (n14 = (n22 + n22))) → False) → (n19 = 0))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n14) + n21) = n9)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n9 + n21) = n14)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n9 + n21) = n14) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n9)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n17 = (n19 * n20)))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n5) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n5)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ 0) + n14) = (Nat.succ ((Nat.succ 0) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ 0) * n13))) + 0)))) ∧ (((∃ n14 : Nat, (((Nat.succ n11) + n14) = (Nat.succ ((Nat.succ n2) * n13)))) ∧ (∃ n14 : Nat, (n12 = ((n14 * (Nat.succ ((Nat.succ n2) * n13))) + n11)))) ∧ (∀ n14 : Nat, ((∃ n15 : Nat, (((Nat.succ n14) + n15) = n2)) → (∃ n15 : Nat, (∃ n16 : Nat, (((∃ n17 : Nat, (((Nat.succ n15) + n17) = (Nat.succ ((Nat.succ n14) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ n14) * n13))) + n15)))) ∧ ((∃ n17 : Nat, (∃ n18 : Nat, ((∃ n19 : Nat, (∃ n20 : Nat, ((∃ n21 : Nat, ((((∃ n22 : Nat, (((Nat.succ n2) + n22) = n14)) → (n21 = 0)) ∧ ((∃ n22 : Nat, ((n14 + n22) = n2)) → (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (∃ n25 : Nat, (((n14 + n22) = n2) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n2)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n23) + n28) = (Nat.succ ((Nat.succ n2) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n2) * n27))) + n23)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n14)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n24) + n28) = (Nat.succ ((Nat.succ n14) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n14) * n27))) + n24)))))))) ∧ ((∃ n26 : Nat, (∃ n27 : Nat, (((∃ n28 : Nat, (((Nat.succ (Nat.succ 0)) + n28) = (Nat.succ ((Nat.succ 0) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ 0) * n27))) + (Nat.succ 0))))) ∧ ((∀ n28 : Nat, (∀ n29 : Nat, ((∃ n30 : Nat, (((Nat.succ n28) + n30) = n22)) → (((∃ n30 : Nat, (((Nat.succ n29) + n30) = (Nat.succ ((Nat.succ n28) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ n28) * n27))) + n29)))) → ((∃ n30 : Nat, (((Nat.succ ((Nat.succ n28) * n29)) + n30) = (Nat.succ ((Nat.succ (Nat.succ n28)) * n27)))) ∧ (∃ n30 : Nat, (n26 = ((n30 * (Nat.succ ((Nat.succ (Nat.succ n28)) * n27))) + ((Nat.succ n28) * n29))))))))) ∧ ((∃ n28 : Nat, (((Nat.succ n25) + n28) = (Nat.succ ((Nat.succ n22) * n27)))) ∧ (∃ n28 : Nat, (n26 = ((n28 * (Nat.succ ((Nat.succ n22) * n27))) + n25)))))))) ∧ (((n24 * n25) * n21) = n23))))))))))) ∧ ((((∃ n22 : Nat, (n14 = (n22 + n22))) → False) → (n19 = n21)) ∧ ((∃ n22 : Nat, (n14 = (n22 + n22))) → (n19 = 0))))) ∧ ((((∃ n21 : Nat, (((Nat.succ n14) + n21) = n9)) → (n20 = 0)) ∧ ((∃ n21 : Nat, ((n9 + n21) = n14)) → (∃ n21 : Nat, (∃ n22 : Nat, (∃ n23 : Nat, (∃ n24 : Nat, (((n9 + n21) = n14) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n14)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n22) + n27) = (Nat.succ ((Nat.succ n14) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n14) * n26))) + n22)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n9)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n23) + n27) = (Nat.succ ((Nat.succ n9) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n9) * n26))) + n23)))))))) ∧ ((∃ n25 : Nat, (∃ n26 : Nat, (((∃ n27 : Nat, (((Nat.succ (Nat.succ 0)) + n27) = (Nat.succ ((Nat.succ 0) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ 0) * n26))) + (Nat.succ 0))))) ∧ ((∀ n27 : Nat, (∀ n28 : Nat, ((∃ n29 : Nat, (((Nat.succ n27) + n29) = n21)) → (((∃ n29 : Nat, (((Nat.succ n28) + n29) = (Nat.succ ((Nat.succ n27) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ n27) * n26))) + n28)))) → ((∃ n29 : Nat, (((Nat.succ ((Nat.succ n27) * n28)) + n29) = (Nat.succ ((Nat.succ (Nat.succ n27)) * n26)))) ∧ (∃ n29 : Nat, (n25 = ((n29 * (Nat.succ ((Nat.succ (Nat.succ n27)) * n26))) + ((Nat.succ n27) * n28))))))))) ∧ ((∃ n27 : Nat, (((Nat.succ n24) + n27) = (Nat.succ ((Nat.succ n21) * n26)))) ∧ (∃ n27 : Nat, (n25 = ((n27 * (Nat.succ ((Nat.succ n21) * n26))) + n24)))))))) ∧ (((n23 * n24) * n20) = n22))))))))))) ∧ (n17 = (n19 * n20)))))) ∧ (((∃ n19 : Nat, (((Nat.succ n18) + n19) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n19 : Nat, (n0 = ((n19 * (Nat.succ ((Nat.succ n9) * n1))) + n18)))) ∧ (n16 = (n17 * n18)))))) ∧ ((∃ n17 : Nat, (((Nat.succ (n15 + n16)) + n17) = (Nat.succ ((Nat.succ (Nat.succ n14)) * n13)))) ∧ (∃ n17 : Nat, (n12 = ((n17 * (Nat.succ ((Nat.succ (Nat.succ n14)) * n13))) + (n15 + n16))))))))))))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → ((∃ n7 : Nat, (∃ n8 : Nat, (((∃ n9 : Nat, (((Nat.succ 0) + n9) = (Nat.succ ((Nat.succ 0) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ 0) * n8))) + 0)))) ∧ (((∃ n9 : Nat, (((Nat.succ n6) + n9) = (Nat.succ ((Nat.succ n3) * n8)))) ∧ (∃ n9 : Nat, (n7 = ((n9 * (Nat.succ ((Nat.succ n3) * n8))) + n6)))) ∧ (∀ n9 : Nat, ((∃ n10 : Nat, (((Nat.succ n9) + n10) = n3)) → (∃ n10 : Nat, (∃ n11 : Nat, (((∃ n12 : Nat, (((Nat.succ n10) + n12) = (Nat.succ ((Nat.succ n9) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ n9) * n8))) + n10)))) ∧ ((∃ n12 : Nat, (∃ n13 : Nat, (((∃ n14 : Nat, (((Nat.succ n12) + n14) = (Nat.succ ((Nat.succ n9) * n1)))) ∧ (∃ n14 : Nat, (n0 = ((n14 * (Nat.succ ((Nat.succ n9) * n1))) + n12)))) ∧ ((((∃ n14 : Nat, (((Nat.succ n2) + n14) = n9)) → (n13 = 0)) ∧ ((∃ n14 : Nat, ((n9 + n14) = n2)) → (∃ n14 : Nat, (∃ n15 : Nat, (∃ n16 : Nat, (∃ n17 : Nat, (((n9 + n14) = n2) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n2)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n15) + n20) = (Nat.succ ((Nat.succ n2) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n2) * n19))) + n15)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n9)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n16) + n20) = (Nat.succ ((Nat.succ n9) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n9) * n19))) + n16)))))))) ∧ ((∃ n18 : Nat, (∃ n19 : Nat, (((∃ n20 : Nat, (((Nat.succ (Nat.succ 0)) + n20) = (Nat.succ ((Nat.succ 0) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ 0) * n19))) + (Nat.succ 0))))) ∧ ((∀ n20 : Nat, (∀ n21 : Nat, ((∃ n22 : Nat, (((Nat.succ n20) + n22) = n14)) → (((∃ n22 : Nat, (((Nat.succ n21) + n22) = (Nat.succ ((Nat.succ n20) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ n20) * n19))) + n21)))) → ((∃ n22 : Nat, (((Nat.succ ((Nat.succ n20) * n21)) + n22) = (Nat.succ ((Nat.succ (Nat.succ n20)) * n19)))) ∧ (∃ n22 : Nat, (n18 = ((n22 * (Nat.succ ((Nat.succ (Nat.succ n20)) * n19))) + ((Nat.succ n20) * n21))))))))) ∧ ((∃ n20 : Nat, (((Nat.succ n17) + n20) = (Nat.succ ((Nat.succ n14) * n19)))) ∧ (∃ n20 : Nat, (n18 = ((n20 * (Nat.succ ((Nat.succ n14) * n19))) + n17)))))))) ∧ (((n16 * n17) * n13) = n15))))))))))) ∧ (n11 = (n12 * n13)))))) ∧ ((∃ n12 : Nat, (((Nat.succ (n10 + n11)) + n12) = (Nat.succ ((Nat.succ (Nat.succ n9)) * n8)))) ∧ (∃ n12 : Nat, (n7 = ((n12 * (Nat.succ ((Nat.succ (Nat.succ n9)) * n8))) + (n10 + n11))))))))))))))) → (n4 = (n5 + n6))))))))))))) :=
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
