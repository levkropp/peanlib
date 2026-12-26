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
v n0
+ 1 2
v n7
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
v n12
= 50 51
imp 52 6
all 53
imp 54 6
s 20
+ 56 2
v n3
s 58
v n4
* 59 60
s 61
= 57 62
imp 63 6
all 64
imp 65 6
v n5
* 2 62
+ 68 20
= 67 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 66 74
imp 75 6
v n19
s 77
+ 78 2
v n16
= 79 80
imp 81 6
all 82
imp 83 6
= 2 10
imp 84 85
+ 80 2
= 87 77
imp 88 6
all 89
imp 90 6
+ 77 58
v n22
= 92 93
s 11
+ 95 2
= 96 15
imp 97 6
all 98
imp 99 6
+ 21 11
= 20 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 100 106
imp 107 6
v n27
= 57 109
imp 110 6
all 111
imp 112 6
* 56 58
s 114
= 50 115
imp 116 6
all 117
imp 118 6
* 2 115
+ 120 13
= 60 121
imp 122 6
all 123
imp 124 6
imp 125 6
imp 119 126
imp 127 6
* 56 13
s 129
+ 130 2
s 56
* 132 58
s 133
= 131 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 129
= 60 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 128 147
imp 113 148
all 149
all 150
s 67
+ 152 2
v n25
s 154
* 155 13
s 156
= 153 157
imp 158 6
all 159
imp 160 6
* 2 157
+ 162 67
= 20 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 161 168
imp 169 6
imp 170 6
imp 151 171
imp 172 6
imp 173 6
imp 108 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
all 180
imp 181 6
v n24
= 57 183
imp 184 6
all 185
imp 186 6
imp 187 148
all 188
all 189
s 60
+ 191 2
s 93
* 193 13
s 194
= 192 195
imp 196 6
all 197
imp 198 6
* 2 195
+ 200 60
= 20 201
imp 202 6
all 203
imp 204 6
imp 205 6
imp 199 206
imp 207 6
imp 208 6
imp 190 209
imp 210 6
imp 211 6
imp 108 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
v n8
= 57 221
imp 222 6
all 223
imp 224 6
imp 225 148
all 226
all 227
+ 59 2
* 1 13
s 230
= 229 231
imp 232 6
all 233
imp 234 6
* 2 231
+ 236 58
= 20 237
imp 238 6
all 239
imp 240 6
imp 241 6
imp 235 242
imp 243 6
imp 244 6
imp 228 245
imp 246 6
imp 247 6
imp 108 248
imp 249 6
imp 250 6
all 251
imp 252 6
imp 253 6
all 254
imp 255 6
* 13 2
* 257 60
= 258 20
imp 259 6
imp 256 260
imp 261 6
imp 262 6
imp 220 263
imp 264 6
imp 265 6
imp 182 266
imp 267 6
imp 268 6
imp 94 269
imp 270 6
imp 271 6
all 272
imp 273 6
imp 274 6
all 275
imp 276 6
imp 277 6
all 278
imp 279 6
imp 280 6
all 281
imp 282 6
imp 91 283
imp 284 6
imp 86 285
imp 286 6
+ 2 2
= 80 288
imp 289 6
all 290
imp 291 6
= 20 2
imp 292 293
imp 292 6
= 20 10
imp 295 296
imp 297 6
imp 294 298
imp 299 6
imp 300 6
imp 287 301
imp 302 6
imp 303 6
all 304
imp 305 6
v n15
s 307
+ 308 2
= 309 4
imp 310 6
all 311
imp 312 6
imp 313 85
+ 4 2
= 315 307
imp 316 6
all 317
imp 318 6
v n10
+ 320 58
v n18
= 321 322
v n23
= 57 324
imp 325 6
all 326
imp 327 6
imp 328 148
all 329
all 330
v n21
s 332
* 333 13
s 334
= 153 335
imp 336 6
all 337
imp 338 6
* 2 335
+ 340 67
= 20 341
imp 342 6
all 343
imp 344 6
imp 345 6
imp 339 346
imp 347 6
imp 348 6
imp 331 349
imp 350 6
imp 351 6
imp 108 352
imp 353 6
imp 354 6
all 355
imp 356 6
imp 357 6
all 358
imp 359 6
= 57 307
imp 361 6
all 362
imp 363 6
imp 364 148
all 365
all 366
v n13
s 368
* 369 13
s 370
= 192 371
imp 372 6
all 373
imp 374 6
* 2 371
+ 376 60
= 20 377
imp 378 6
all 379
imp 380 6
imp 381 6
imp 375 382
imp 383 6
imp 384 6
imp 367 385
imp 386 6
imp 387 6
imp 108 388
imp 389 6
imp 390 6
all 391
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 263
imp 397 6
imp 398 6
imp 360 399
imp 400 6
imp 401 6
imp 323 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 319 416
imp 417 6
imp 314 418
imp 419 6
= 58 257
imp 421 6
imp 420 422
imp 423 6
imp 424 6
imp 306 425
imp 426 6
imp 427 6
all 428
imp 429 6
imp 430 6
all 431
imp 432 6
* 152 77
s 434
= 50 435
imp 436 6
all 437
imp 438 6
v n20
* 2 435
+ 441 13
= 440 442
imp 443 6
all 444
imp 445 6
imp 446 6
imp 439 447
imp 448 6
= 20 257
imp 450 6
imp 449 451
imp 452 6
imp 453 6
imp 433 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
+ 20 13
s 463
+ 464 2
s 59
* 466 60
s 467
= 465 468
imp 469 6
all 470
imp 471 6
* 2 468
+ 473 463
= 67 474
imp 475 6
all 476
imp 477 6
imp 478 6
imp 472 479
imp 480 6
imp 481 6
imp 462 482
imp 483 6
imp 484 6
imp 76 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 55 493
all 494
imp 495 6
imp 48 496
imp 497 6
imp 498 6
imp 29 499
imp 500 6
imp 501 6
all 502
imp 503 6
imp 504 6
all 505
imp 506 6
= 3 35
imp 508 6
all 509
imp 510 6
+ 40 0
= 20 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 511 517
imp 518 6
v n17
* 152 520
s 521
= 50 522
imp 523 6
all 524
imp 525 6
* 2 522
+ 527 13
= 322 528
imp 529 6
all 530
imp 531 6
imp 532 6
imp 526 533
imp 534 6
imp 535 451
imp 536 6
imp 537 6
imp 433 538
imp 539 6
imp 540 6
all 541
imp 542 6
imp 543 6
all 544
imp 545 6
imp 546 482
imp 547 6
imp 548 6
imp 76 549
imp 550 6
imp 551 6
all 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 55 557
all 558
imp 559 6
imp 519 560
imp 561 6
imp 562 6
imp 29 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 568 6
all 569
imp 570 6
s 51
+ 572 2
v n9
= 573 574
imp 575 6
all 576
imp 577 6
imp 578 85
+ 574 2
= 580 51
imp 581 6
all 582
imp 583 6
+ 51 58
= 585 307
= 57 440
imp 587 6
all 588
imp 589 6
imp 590 148
all 591
all 592
s 322
* 594 13
s 595
= 153 596
imp 597 6
all 598
imp 599 6
* 2 596
+ 601 67
= 20 602
imp 603 6
all 604
imp 605 6
imp 606 6
imp 600 607
imp 608 6
imp 609 6
imp 593 610
imp 611 6
imp 612 6
imp 108 613
imp 614 6
imp 615 6
all 616
imp 617 6
imp 618 6
all 619
imp 620 6
= 57 520
imp 622 6
all 623
imp 624 6
imp 625 148
all 626
all 627
* 308 13
s 629
= 192 630
imp 631 6
all 632
imp 633 6
* 2 630
+ 635 60
= 20 636
imp 637 6
all 638
imp 639 6
imp 640 6
imp 634 641
imp 642 6
imp 643 6
imp 628 644
imp 645 6
imp 646 6
imp 108 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 6
all 653
imp 654 6
imp 655 263
imp 656 6
imp 657 6
imp 621 658
imp 659 6
imp 660 6
imp 586 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 584 675
imp 676 6
imp 579 677
imp 678 6
= 574 288
imp 680 6
all 681
imp 682 6
imp 683 293
imp 683 6
imp 685 296
imp 686 6
imp 684 687
imp 688 6
imp 689 6
imp 679 690
imp 691 6
imp 692 6
all 693
imp 694 6
s 221
v n14
* 696 697
s 698
= 50 699
imp 700 6
all 701
imp 702 6
* 2 699
+ 704 13
= 307 705
imp 706 6
all 707
imp 708 6
imp 709 6
imp 703 710
imp 711 6
= 60 257
imp 713 6
imp 712 714
imp 715 6
imp 716 6
imp 695 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 6
all 723
imp 724 6
* 696 51
s 726
= 50 727
imp 728 6
all 729
imp 730 6
* 2 727
+ 732 13
= 368 733
imp 734 6
all 735
imp 736 6
imp 737 6
imp 731 738
imp 739 6
imp 740 422
imp 741 6
imp 742 6
imp 695 743
imp 744 6
imp 745 6
all 746
imp 747 6
imp 748 6
all 749
imp 750 6
+ 696 2
= 752 11
imp 753 6
all 754
imp 755 6
imp 756 85
= 12 221
imp 758 6
all 759
imp 760 6
+ 11 58
= 762 32
= 57 80
imp 764 6
all 765
imp 766 6
imp 767 148
all 768
all 769
s 697
* 771 13
s 772
= 153 773
imp 774 6
all 775
imp 776 6
* 2 773
+ 778 67
= 20 779
imp 780 6
all 781
imp 782 6
imp 783 6
imp 777 784
imp 785 6
imp 786 6
imp 770 787
imp 788 6
imp 789 6
imp 108 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 6
all 796
imp 797 6
= 57 11
imp 799 6
all 800
imp 801 6
imp 802 148
all 803
all 804
* 95 13
s 806
= 192 807
imp 808 6
all 809
imp 810 6
* 2 807
+ 812 60
= 20 813
imp 814 6
all 815
imp 816 6
imp 817 6
imp 811 818
imp 819 6
imp 820 6
imp 805 821
imp 822 6
imp 823 6
imp 108 824
imp 825 6
imp 826 6
all 827
imp 828 6
imp 829 6
all 830
imp 831 6
imp 832 263
imp 833 6
imp 834 6
imp 798 835
imp 836 6
imp 837 6
imp 763 838
imp 839 6
imp 840 6
all 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 761 852
imp 853 6
imp 757 854
imp 855 6
imp 856 451
imp 857 6
imp 858 6
imp 695 859
imp 860 6
imp 861 6
all 862
imp 863 6
imp 864 6
all 865
imp 866 6
+ 60 13
+ 58 20
* 4 2
+ 869 870
= 868 871
imp 867 872
imp 751 873
imp 725 874
imp 571 875
imp 507 876
imp 9 877
all 878
all 879
all 880
all 881
all 882
all 883
* 696 13
s 885
= 31 886
imp 887 6
all 888
imp 889 6
* 2 886
+ 891 4
= 20 892
imp 893 6
all 894
imp 895 6
imp 896 6
imp 890 897
imp 898 6
= 50 574
imp 900 6
all 901
imp 902 6
= 229 630
imp 904 6
all 905
imp 906 6
+ 635 58
= 20 908
imp 909 6
all 910
imp 911 6
imp 912 6
imp 907 913
imp 914 6
= 50 80
imp 916 6
all 917
imp 918 6
s 324
+ 920 2
= 921 368
imp 922 6
all 923
imp 924 6
imp 925 85
+ 368 2
= 927 324
imp 928 6
all 929
imp 930 6
+ 80 58
v n26
= 932 933
v n31
= 57 935
imp 936 6
all 937
imp 938 6
imp 939 148
all 940
all 941
v n29
s 943
* 944 13
s 945
= 153 946
imp 947 6
all 948
imp 949 6
* 2 946
+ 951 67
= 20 952
imp 953 6
all 954
imp 955 6
imp 956 6
imp 950 957
imp 958 6
imp 959 6
imp 942 960
imp 961 6
imp 962 6
imp 108 963
imp 964 6
imp 965 6
all 966
imp 967 6
imp 968 6
all 969
imp 970 6
= 57 332
imp 972 6
all 973
imp 974 6
imp 975 148
all 976
all 977
* 78 13
s 979
= 192 980
imp 981 6
all 982
imp 983 6
* 2 980
+ 985 60
= 20 986
imp 987 6
all 988
imp 989 6
imp 990 6
imp 984 991
imp 992 6
imp 993 6
imp 978 994
imp 995 6
imp 996 6
imp 108 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 1005 263
imp 1006 6
imp 1007 6
imp 971 1008
imp 1009 6
imp 1010 6
imp 934 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 1022 6
all 1023
imp 1024 6
imp 931 1025
imp 1026 6
imp 926 1027
imp 1028 6
= 368 288
imp 1030 6
all 1031
imp 1032 6
imp 1033 293
imp 1033 6
imp 1035 296
imp 1036 6
imp 1034 1037
imp 1038 6
imp 1039 6
imp 1029 1040
imp 1041 6
imp 1042 6
all 1043
imp 1044 6
= 573 4
imp 1046 6
all 1047
imp 1048 6
imp 1049 85
= 315 51
imp 1051 6
all 1052
imp 1053 6
= 321 307
imp 621 399
imp 1056 6
imp 1057 6
imp 1055 1058
imp 1059 6
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
all 1064
imp 1065 6
imp 1066 6
all 1067
imp 1068 6
imp 1069 6
all 1070
imp 1071 6
imp 1054 1072
imp 1073 6
imp 1050 1074
imp 1075 6
imp 1076 422
imp 1077 6
imp 1078 6
imp 1045 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
* 152 324
s 1088
= 50 1089
imp 1090 6
all 1091
imp 1092 6
* 2 1089
+ 1094 13
= 183 1095
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
imp 1093 1100
imp 1101 6
imp 1102 451
imp 1103 6
imp 1104 6
imp 1087 1105
imp 1106 6
imp 1107 6
all 1108
imp 1109 6
imp 1110 6
all 1111
imp 1112 6
imp 1113 482
imp 1114 6
imp 1115 6
imp 76 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 6
all 1122
imp 1123 6
imp 919 1124
all 1125
imp 1126 6
imp 915 1127
imp 1128 6
imp 1129 6
imp 29 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 482
imp 1139 6
imp 1140 6
imp 76 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 903 1149
all 1150
imp 1151 6
imp 899 1152
imp 1153 6
imp 1154 6
imp 29 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
= 3 886
imp 1164 6
all 1165
imp 1166 6
+ 891 0
= 20 1168
imp 1169 6
all 1170
imp 1171 6
imp 1172 6
imp 1167 1173
imp 1174 6
* 152 332
s 1176
= 50 1177
imp 1178 6
all 1179
imp 1180 6
* 2 1177
+ 1182 13
= 93 1183
imp 1184 6
all 1185
imp 1186 6
imp 1187 6
imp 1181 1188
imp 1189 6
imp 1190 451
imp 1191 6
imp 1192 6
imp 1087 1193
imp 1194 6
imp 1195 6
all 1196
imp 1197 6
imp 1198 6
all 1199
imp 1200 6
imp 1201 482
imp 1202 6
imp 1203 6
imp 76 1204
imp 1205 6
imp 1206 6
all 1207
imp 1208 6
imp 1209 6
all 1210
imp 1211 6
imp 919 1212
all 1213
imp 1214 6
imp 915 1215
imp 1216 6
imp 1217 6
imp 29 1218
imp 1219 6
imp 1220 6
all 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 482
imp 1227 6
imp 1228 6
imp 76 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1234 6
all 1235
imp 1236 6
imp 903 1237
all 1238
imp 1239 6
imp 1175 1240
imp 1241 6
imp 1242 6
imp 29 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
imp 1248 6
all 1249
imp 1250 6
= 153 886
imp 1252 6
all 1253
imp 1254 6
+ 891 67
= 20 1256
imp 1257 6
all 1258
imp 1259 6
imp 1260 6
imp 1255 1261
imp 1262 6
s 80
+ 1264 2
= 1265 0
imp 1266 6
all 1267
imp 1268 6
imp 1269 85
+ 0 2
= 1271 80
imp 1272 6
all 1273
imp 1274 6
+ 574 58
= 1276 77
= 153 195
imp 1278 6
all 1279
imp 1280 6
+ 200 67
= 20 1282
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
imp 1281 1287
imp 1288 6
imp 1289 6
imp 190 1290
imp 1291 6
imp 1292 6
imp 108 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
imp 1298 6
all 1299
imp 1300 6
= 57 697
imp 1302 6
all 1303
imp 1304 6
imp 1305 148
all 1306
all 1307
* 572 13
s 1309
= 192 1310
imp 1311 6
all 1312
imp 1313 6
* 2 1310
+ 1315 60
= 20 1316
imp 1317 6
all 1318
imp 1319 6
imp 1320 6
imp 1314 1321
imp 1322 6
imp 1323 6
imp 1308 1324
imp 1325 6
imp 1326 6
imp 108 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 1335 263
imp 1336 6
imp 1337 6
imp 1301 1338
imp 1339 6
imp 1340 6
imp 1277 1341
imp 1342 6
imp 1343 6
all 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
imp 1275 1355
imp 1356 6
imp 1270 1357
imp 1358 6
= 0 288
imp 1360 6
all 1361
imp 1362 6
imp 1363 293
imp 1363 6
imp 1365 296
imp 1366 6
imp 1364 1367
imp 1368 6
imp 1369 6
imp 1359 1370
imp 1371 6
imp 1372 6
all 1373
imp 1374 6
* 152 322
s 1376
= 50 1377
imp 1378 6
all 1379
imp 1380 6
* 2 1377
+ 1382 13
= 77 1383
imp 1384 6
all 1385
imp 1386 6
imp 1387 6
imp 1381 1388
imp 1389 6
imp 1390 451
imp 1391 6
imp 1392 6
imp 1375 1393
imp 1394 6
imp 1395 6
all 1396
imp 1397 6
imp 1398 6
all 1399
imp 1400 6
imp 1401 482
imp 1402 6
imp 1403 6
imp 76 1404
imp 1405 6
imp 1406 6
all 1407
imp 1408 6
imp 1409 6
all 1410
imp 1411 6
imp 903 1412
all 1413
imp 1414 6
imp 1263 1415
imp 1416 6
imp 1417 6
imp 29 1418
imp 1419 6
imp 1420 6
all 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
= 192 886
imp 1427 6
all 1428
imp 1429 6
+ 891 60
= 20 1431
imp 1432 6
all 1433
imp 1434 6
imp 1435 6
imp 1430 1436
imp 1437 6
* 152 80
s 1439
= 50 1440
imp 1441 6
all 1442
imp 1443 6
* 2 1440
+ 1445 13
= 520 1446
imp 1447 6
all 1448
imp 1449 6
imp 1450 6
imp 1444 1451
imp 1452 6
imp 1453 451
imp 1454 6
imp 1455 6
imp 1375 1456
imp 1457 6
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
all 1462
imp 1463 6
imp 1464 482
imp 1465 6
imp 1466 6
imp 76 1467
imp 1468 6
imp 1469 6
all 1470
imp 1471 6
imp 1472 6
all 1473
imp 1474 6
imp 903 1475
all 1476
imp 1477 6
imp 1438 1478
imp 1479 6
imp 1480 6
imp 29 1481
imp 1482 6
imp 1483 6
all 1484
imp 1485 6
imp 1486 6
all 1487
imp 1488 6
= 229 886
imp 1490 6
all 1491
imp 1492 6
+ 891 58
= 20 1494
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
imp 1493 1499
imp 1500 6
= 153 11
imp 1502 6
all 1503
imp 1504 6
imp 1505 85
= 12 67
imp 1507 6
all 1508
imp 1509 6
= 762 221
= 57 368
imp 1512 6
all 1513
imp 1514 6
imp 1515 148
all 1516
all 1517
= 153 35
imp 1519 6
all 1520
imp 1521 6
+ 40 67
= 20 1523
imp 1524 6
all 1525
imp 1526 6
imp 1527 6
imp 1522 1528
imp 1529 6
imp 1530 6
imp 1518 1531
imp 1532 6
imp 1533 6
imp 108 1534
imp 1535 6
imp 1536 6
all 1537
imp 1538 6
imp 1539 6
all 1540
imp 1541 6
imp 1542 835
imp 1543 6
imp 1544 6
imp 1511 1545
imp 1546 6
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
all 1551
imp 1552 6
imp 1553 6
all 1554
imp 1555 6
imp 1556 6
all 1557
imp 1558 6
imp 1510 1559
imp 1560 6
imp 1506 1561
imp 1562 6
imp 1563 451
imp 1564 6
imp 1565 6
imp 1375 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1574 482
imp 1575 6
imp 1576 6
imp 76 1577
imp 1578 6
imp 1579 6
all 1580
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 903 1585
all 1586
imp 1587 6
imp 1501 1588
imp 1589 6
imp 1590 6
imp 29 1591
imp 1592 6
imp 1593 6
all 1594
imp 1595 6
imp 1596 6
all 1597
imp 1598 6
* 0 2
+ 869 1600
= 868 1601
imp 1599 1602
imp 1489 1603
imp 1426 1604
imp 1251 1605
imp 1163 1606
all 1607
all 1608
all 1609
all 1610
all 1611
imp 884 1612
all 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
= 31 221
imp 1621 6
all 1622
imp 1623 6
+ 58 2
= 1625 32
imp 1626 6
all 1627
imp 1628 6
* 152 13
s 1630
= 192 1631
imp 1632 6
all 1633
imp 1634 6
* 2 1631
+ 1636 60
= 20 1637
imp 1638 6
all 1639
imp 1640 6
imp 1641 6
imp 1635 1642
imp 1643 6
= 50 0
imp 1645 6
all 1646
imp 1647 6
= 57 1177
imp 1649 6
all 1650
imp 1651 6
+ 1182 20
= 93 1653
imp 1654 6
all 1655
imp 1656 6
imp 1657 6
imp 1652 1658
imp 1659 6
s 320
+ 1661 2
= 1662 67
imp 1663 6
all 1664
imp 1665 6
imp 1666 85
+ 67 2
= 1668 320
imp 1669 6
all 1670
imp 1671 6
+ 221 58
= 1673 368
= 57 322
imp 1675 6
all 1676
imp 1677 6
imp 1678 148
all 1679
all 1680
* 1264 13
s 1682
= 153 1683
imp 1684 6
all 1685
imp 1686 6
* 2 1683
+ 1688 67
= 20 1689
imp 1690 6
all 1691
imp 1692 6
imp 1693 6
imp 1687 1694
imp 1695 6
imp 1696 6
imp 1681 1697
imp 1698 6
imp 1699 6
imp 108 1700
imp 1701 6
imp 1702 6
all 1703
imp 1704 6
imp 1705 6
all 1706
imp 1707 6
= 192 35
imp 1709 6
all 1710
imp 1711 6
+ 40 60
= 20 1713
imp 1714 6
all 1715
imp 1716 6
imp 1717 6
imp 1712 1718
imp 1719 6
imp 1720 6
imp 1518 1721
imp 1722 6
imp 1723 6
imp 108 1724
imp 1725 6
imp 1726 6
all 1727
imp 1728 6
imp 1729 6
all 1730
imp 1731 6
imp 1732 263
imp 1733 6
imp 1734 6
imp 1708 1735
imp 1736 6
imp 1737 6
imp 1674 1738
imp 1739 6
imp 1740 6
all 1741
imp 1742 6
imp 1743 6
all 1744
imp 1745 6
imp 1746 6
all 1747
imp 1748 6
imp 1749 6
all 1750
imp 1751 6
imp 1672 1752
imp 1753 6
imp 1667 1754
imp 1755 6
imp 1756 451
imp 1757 6
imp 1758 6
imp 1660 1759
imp 1760 6
imp 1761 6
all 1762
imp 1763 6
imp 1764 6
all 1765
imp 1766 6
imp 1767 482
imp 1768 6
imp 1769 6
imp 76 1770
imp 1771 6
imp 1772 6
all 1773
imp 1774 6
imp 1775 6
all 1776
imp 1777 6
imp 1648 1778
all 1779
imp 1780 6
imp 1644 1781
imp 1782 6
imp 1783 6
imp 29 1784
imp 1785 6
imp 1786 6
all 1787
imp 1788 6
imp 1789 6
all 1790
imp 1791 6
= 229 1631
imp 1793 6
all 1794
imp 1795 6
+ 1636 58
= 20 1797
imp 1798 6
all 1799
imp 1800 6
imp 1801 6
imp 1796 1802
imp 1803 6
= 57 435
imp 1805 6
all 1806
imp 1807 6
+ 441 20
= 440 1809
imp 1810 6
all 1811
imp 1812 6
imp 1813 6
imp 1808 1814
imp 1815 6
imp 1816 1759
imp 1817 6
imp 1818 6
all 1819
imp 1820 6
imp 1821 6
all 1822
imp 1823 6
imp 1824 482
imp 1825 6
imp 1826 6
imp 76 1827
imp 1828 6
imp 1829 6
all 1830
imp 1831 6
imp 1832 6
all 1833
imp 1834 6
imp 1648 1835
all 1836
imp 1837 6
imp 1804 1838
imp 1839 6
imp 1840 6
imp 29 1841
imp 1842 6
imp 1843 6
all 1844
imp 1845 6
imp 1846 6
all 1847
imp 1848 6
* 20 221
+ 2 1850
= 13 1851
imp 1849 1852
imp 1792 1853
imp 1629 1854
all 1855
all 1856
all 1857
* 1661 13
s 1859
= 31 1860
imp 1861 6
all 1862
imp 1863 6
* 2 1860
+ 1865 4
= 20 1866
imp 1867 6
all 1868
imp 1869 6
imp 1870 6
imp 1864 1871
imp 1872 6
= 50 32
imp 1874 6
all 1875
imp 1876 6
+ 594 2
= 1878 520
imp 1879 6
all 1880
imp 1881 6
imp 1882 85
+ 520 2
= 1884 322
imp 1885 6
all 1886
imp 1887 6
+ 440 58
= 1889 332
= 57 933
imp 1891 6
all 1892
imp 1893 6
imp 1894 148
all 1895
all 1896
s 183
* 1898 13
s 1899
= 153 1900
imp 1901 6
all 1902
imp 1903 6
* 2 1900
+ 1905 67
= 20 1906
imp 1907 6
all 1908
imp 1909 6
imp 1910 6
imp 1904 1911
imp 1912 6
imp 1913 6
imp 1897 1914
imp 1915 6
imp 1916 6
imp 108 1917
imp 1918 6
imp 1919 6
all 1920
imp 1921 6
imp 1922 6
all 1923
imp 1924 6
= 57 154
imp 1926 6
all 1927
imp 1928 6
imp 1929 148
all 1930
all 1931
* 920 13
s 1933
= 192 1934
imp 1935 6
all 1936
imp 1937 6
* 2 1934
+ 1939 60
= 20 1940
imp 1941 6
all 1942
imp 1943 6
imp 1944 6
imp 1938 1945
imp 1946 6
imp 1947 6
imp 1932 1948
imp 1949 6
imp 1950 6
imp 108 1951
imp 1952 6
imp 1953 6
all 1954
imp 1955 6
imp 1956 6
all 1957
imp 1958 6
imp 1959 263
imp 1960 6
imp 1961 6
imp 1925 1962
imp 1963 6
imp 1964 6
imp 1890 1965
imp 1966 6
imp 1967 6
all 1968
imp 1969 6
imp 1970 6
all 1971
imp 1972 6
imp 1973 6
all 1974
imp 1975 6
imp 1976 6
all 1977
imp 1978 6
imp 1888 1979
imp 1980 6
imp 1883 1981
imp 1982 6
= 520 288
imp 1984 6
all 1985
imp 1986 6
imp 1987 293
imp 1987 6
imp 1989 296
imp 1990 6
imp 1988 1991
imp 1992 6
imp 1993 6
imp 1983 1994
imp 1995 6
imp 1996 6
all 1997
imp 1998 6
= 1265 4
imp 2000 6
all 2001
imp 2002 6
imp 2003 85
= 315 80
imp 2005 6
all 2006
imp 2007 6
= 321 77
imp 1301 399
imp 2010 6
imp 2011 6
imp 2009 2012
imp 2013 6
imp 2014 6
all 2015
imp 2016 6
imp 2017 6
all 2018
imp 2019 6
imp 2020 6
all 2021
imp 2022 6
imp 2023 6
all 2024
imp 2025 6
imp 2008 2026
imp 2027 6
imp 2004 2028
imp 2029 6
imp 2030 422
imp 2031 6
imp 2032 6
imp 1999 2033
imp 2034 6
imp 2035 6
all 2036
imp 2037 6
imp 2038 6
all 2039
imp 2040 6
imp 2041 1393
imp 2042 6
imp 2043 6
all 2044
imp 2045 6
imp 2046 6
all 2047
imp 2048 6
imp 2049 482
imp 2050 6
imp 2051 6
imp 76 2052
imp 2053 6
imp 2054 6
all 2055
imp 2056 6
imp 2057 6
all 2058
imp 2059 6
imp 1877 2060
all 2061
imp 2062 6
imp 1873 2063
imp 2064 6
imp 2065 6
imp 29 2066
imp 2067 6
imp 2068 6
all 2069
imp 2070 6
imp 2071 6
all 2072
imp 2073 6
= 3 1860
imp 2075 6
all 2076
imp 2077 6
+ 1865 0
= 20 2079
imp 2080 6
all 2081
imp 2082 6
imp 2083 6
imp 2078 2084
imp 2085 6
imp 2041 1456
imp 2087 6
imp 2088 6
all 2089
imp 2090 6
imp 2091 6
all 2092
imp 2093 6
imp 2094 482
imp 2095 6
imp 2096 6
imp 76 2097
imp 2098 6
imp 2099 6
all 2100
imp 2101 6
imp 2102 6
all 2103
imp 2104 6
imp 1877 2105
all 2106
imp 2107 6
imp 2086 2108
imp 2109 6
imp 2110 6
imp 29 2111
imp 2112 6
imp 2113 6
all 2114
imp 2115 6
imp 2116 6
all 2117
imp 2118 6
+ 33 2
= 2120 320
imp 2121 6
all 2122
imp 2123 6
imp 2124 85
+ 320 2
= 2126 32
imp 2127 6
all 2128
imp 2129 6
+ 368 58
= 2131 697
= 57 77
imp 2133 6
all 2134
imp 2135 6
imp 2136 148
all 2137
all 2138
s 520
* 2140 13
s 2141
= 153 2142
imp 2143 6
all 2144
imp 2145 6
* 2 2142
+ 2147 67
= 20 2148
imp 2149 6
all 2150
imp 2151 6
imp 2152 6
imp 2146 2153
imp 2154 6
imp 2155 6
imp 2139 2156
imp 2157 6
imp 2158 6
imp 108 2159
imp 2160 6
imp 2161 6
all 2162
imp 2163 6
imp 2164 6
all 2165
imp 2166 6
= 192 1683
imp 2168 6
all 2169
imp 2170 6
+ 1688 60
= 20 2172
imp 2173 6
all 2174
imp 2175 6
imp 2176 6
imp 2171 2177
imp 2178 6
imp 2179 6
imp 1681 2180
imp 2181 6
imp 2182 6
imp 108 2183
imp 2184 6
imp 2185 6
all 2186
imp 2187 6
imp 2188 6
all 2189
imp 2190 6
imp 2191 263
imp 2192 6
imp 2193 6
imp 2167 2194
imp 2195 6
imp 2196 6
imp 2132 2197
imp 2198 6
imp 2199 6
all 2200
imp 2201 6
imp 2202 6
all 2203
imp 2204 6
imp 2205 6
all 2206
imp 2207 6
imp 2208 6
all 2209
imp 2210 6
imp 2130 2211
imp 2212 6
imp 2125 2213
imp 2214 6
= 320 288
imp 2216 6
all 2217
imp 2218 6
imp 2219 293
imp 2219 6
imp 2221 296
imp 2222 6
imp 2220 2223
imp 2224 6
imp 2225 6
imp 2215 2226
imp 2227 6
imp 2228 6
all 2229
imp 2230 6
s 574
* 2232 368
s 2233
= 50 2234
imp 2235 6
all 2236
imp 2237 6
* 2 2234
+ 2239 13
= 697 2240
imp 2241 6
all 2242
imp 2243 6
imp 2244 6
imp 2238 2245
imp 2246 6
imp 2247 714
imp 2248 6
imp 2249 6
imp 2231 2250
imp 2251 6
imp 2252 6
all 2253
imp 2254 6
imp 2255 6
all 2256
imp 2257 6
* 2232 32
s 2259
= 50 2260
imp 2261 6
all 2262
imp 2263 6
* 2 2260
+ 2265 13
= 51 2266
imp 2267 6
all 2268
imp 2269 6
imp 2270 6
imp 2264 2271
imp 2272 6
imp 2273 422
imp 2274 6
imp 2275 6
imp 2231 2276
imp 2277 6
imp 2278 6
all 2279
imp 2280 6
imp 2281 6
all 2282
imp 2283 6
+ 2232 2
= 2285 11
imp 2286 6
all 2287
imp 2288 6
imp 2289 85
= 12 574
imp 2291 6
all 2292
imp 2293 6
= 762 51
= 153 630
imp 2296 6
all 2297
imp 2298 6
+ 635 67
= 20 2300
imp 2301 6
all 2302
imp 2303 6
imp 2304 6
imp 2299 2305
imp 2306 6
imp 2307 6
imp 628 2308
imp 2309 6
imp 2310 6
imp 108 2311
imp 2312 6
imp 2313 6
all 2314
imp 2315 6
imp 2316 6
all 2317
imp 2318 6
imp 2319 835
imp 2320 6
imp 2321 6
imp 2295 2322
imp 2323 6
imp 2324 6
all 2325
imp 2326 6
imp 2327 6
all 2328
imp 2329 6
imp 2330 6
all 2331
imp 2332 6
imp 2333 6
all 2334
imp 2335 6
imp 2294 2336
imp 2337 6
imp 2290 2338
imp 2339 6
imp 2340 451
imp 2341 6
imp 2342 6
imp 2231 2343
imp 2344 6
imp 2345 6
all 2346
imp 2347 6
imp 2348 6
all 2349
imp 2350 6
* 67 2
+ 869 2352
= 868 2353
imp 2351 2354
imp 2284 2355
imp 2258 2356
imp 2119 2357
imp 2074 2358
imp 1858 2359
imp 1624 2360
all 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
all 2370
all 2371
all 2372
= 1625 320
imp 2374 6
all 2375
imp 2376 6
* 152 440
s 2378
= 57 2379
imp 2380 6
all 2381
imp 2382 6
* 2 2379
+ 2384 20
= 332 2385
imp 2386 6
all 2387
imp 2388 6
imp 2389 6
imp 2383 2390
imp 2391 6
imp 2392 1759
imp 2393 6
imp 2394 6
all 2395
imp 2396 6
imp 2397 6
all 2398
imp 2399 6
imp 2400 482
imp 2401 6
imp 2402 6
imp 76 2403
imp 2404 6
imp 2405 6
all 2406
imp 2407 6
imp 2408 6
all 2409
imp 2410 6
imp 1648 2411
all 2412
imp 2413 6
imp 1644 2414
imp 2415 6
imp 2416 6
imp 29 2417
imp 2418 6
imp 2419 6
all 2420
imp 2421 6
imp 2422 6
all 2423
imp 2424 6
= 57 1377
imp 2426 6
all 2427
imp 2428 6
+ 1382 20
= 77 2430
imp 2431 6
all 2432
imp 2433 6
imp 2434 6
imp 2429 2435
imp 2436 6
imp 2437 1759
imp 2438 6
imp 2439 6
all 2440
imp 2441 6
imp 2442 6
all 2443
imp 2444 6
imp 2445 482
imp 2446 6
imp 2447 6
imp 76 2448
imp 2449 6
imp 2450 6
all 2451
imp 2452 6
imp 2453 6
all 2454
imp 2455 6
imp 1648 2456
all 2457
imp 2458 6
imp 1804 2459
imp 2460 6
imp 2461 6
imp 29 2462
imp 2463 6
imp 2464 6
all 2465
imp 2466 6
imp 2467 6
all 2468
imp 2469 6
imp 2470 1852
imp 2425 2471
imp 2377 2472
all 2473
all 2474
all 2475
* 2232 13
s 2477
= 31 2478
imp 2479 6
all 2480
imp 2481 6
* 2 2478
+ 2483 4
= 20 2484
imp 2485 6
all 2486
imp 2487 6
imp 2488 6
imp 2482 2489
imp 2490 6
= 50 320
imp 2492 6
all 2493
imp 2494 6
= 229 773
imp 2496 6
all 2497
imp 2498 6
+ 778 58
= 20 2500
imp 2501 6
all 2502
imp 2503 6
imp 2504 6
imp 2499 2505
imp 2506 6
= 50 307
imp 2508 6
all 2509
imp 2510 6
+ 193 2
= 2512 368
imp 2513 6
all 2514
imp 2515 6
imp 2516 85
= 927 93
imp 2518 6
all 2519
imp 2520 6
= 932 154
v n30
= 57 2523
imp 2524 6
all 2525
imp 2526 6
imp 2527 148
all 2528
all 2529
v n28
s 2531
* 2532 13
s 2533
= 153 2534
imp 2535 6
all 2536
imp 2537 6
* 2 2534
+ 2539 67
= 20 2540
imp 2541 6
all 2542
imp 2543 6
imp 2544 6
imp 2538 2545
imp 2546 6
imp 2547 6
imp 2530 2548
imp 2549 6
imp 2550 6
imp 108 2551
imp 2552 6
imp 2553 6
all 2554
imp 2555 6
imp 2556 6
all 2557
imp 2558 6
imp 2559 1008
imp 2560 6
imp 2561 6
imp 2522 2562
imp 2563 6
imp 2564 6
all 2565
imp 2566 6
imp 2567 6
all 2568
imp 2569 6
imp 2570 6
all 2571
imp 2572 6
imp 2573 6
all 2574
imp 2575 6
imp 2521 2576
imp 2577 6
imp 2517 2578
imp 2579 6
imp 2580 1040
imp 2581 6
imp 2582 6
all 2583
imp 2584 6
imp 2585 1079
imp 2586 6
imp 2587 6
all 2588
imp 2589 6
imp 2590 6
all 2591
imp 2592 6
* 152 93
s 2594
= 50 2595
imp 2596 6
all 2597
imp 2598 6
* 2 2595
+ 2600 13
= 324 2601
imp 2602 6
all 2603
imp 2604 6
imp 2605 6
imp 2599 2606
imp 2607 6
imp 2608 451
imp 2609 6
imp 2610 6
imp 2593 2611
imp 2612 6
imp 2613 6
all 2614
imp 2615 6
imp 2616 6
all 2617
imp 2618 6
imp 2619 482
imp 2620 6
imp 2621 6
imp 76 2622
imp 2623 6
imp 2624 6
all 2625
imp 2626 6
imp 2627 6
all 2628
imp 2629 6
imp 2511 2630
all 2631
imp 2632 6
imp 2507 2633
imp 2634 6
imp 2635 6
imp 29 2636
imp 2637 6
imp 2638 6
all 2639
imp 2640 6
imp 2641 6
all 2642
imp 2643 6
imp 2644 482
imp 2645 6
imp 2646 6
imp 76 2647
imp 2648 6
imp 2649 6
all 2650
imp 2651 6
imp 2652 6
all 2653
imp 2654 6
imp 2495 2655
all 2656
imp 2657 6
imp 2491 2658
imp 2659 6
imp 2660 6
imp 29 2661
imp 2662 6
imp 2663 6
all 2664
imp 2665 6
imp 2666 6
all 2667
imp 2668 6
= 3 2478
imp 2670 6
all 2671
imp 2672 6
+ 2483 0
= 20 2674
imp 2675 6
all 2676
imp 2677 6
imp 2678 6
imp 2673 2679
imp 2680 6
= 50 2379
imp 2682 6
all 2683
imp 2684 6
+ 2384 13
= 332 2686
imp 2687 6
all 2688
imp 2689 6
imp 2690 6
imp 2685 2691
imp 2692 6
imp 2693 451
imp 2694 6
imp 2695 6
imp 2593 2696
imp 2697 6
imp 2698 6
all 2699
imp 2700 6
imp 2701 6
all 2702
imp 2703 6
imp 2704 482
imp 2705 6
imp 2706 6
imp 76 2707
imp 2708 6
imp 2709 6
all 2710
imp 2711 6
imp 2712 6
all 2713
imp 2714 6
imp 2511 2715
all 2716
imp 2717 6
imp 2507 2718
imp 2719 6
imp 2720 6
imp 29 2721
imp 2722 6
imp 2723 6
all 2724
imp 2725 6
imp 2726 6
all 2727
imp 2728 6
imp 2729 482
imp 2730 6
imp 2731 6
imp 76 2732
imp 2733 6
imp 2734 6
all 2735
imp 2736 6
imp 2737 6
all 2738
imp 2739 6
imp 2495 2740
all 2741
imp 2742 6
imp 2681 2743
imp 2744 6
imp 2745 6
imp 29 2746
imp 2747 6
imp 2748 6
all 2749
imp 2750 6
imp 2751 6
all 2752
imp 2753 6
= 153 2478
imp 2755 6
all 2756
imp 2757 6
+ 2483 67
= 20 2759
imp 2760 6
all 2761
imp 2762 6
imp 2763 6
imp 2758 2764
imp 2765 6
= 309 0
imp 2767 6
all 2768
imp 2769 6
imp 2770 85
= 1271 307
imp 2772 6
all 2773
imp 2774 6
= 1276 322
imp 360 1338
imp 2777 6
imp 2778 6
imp 2776 2779
imp 2780 6
imp 2781 6
all 2782
imp 2783 6
imp 2784 6
all 2785
imp 2786 6
imp 2787 6
all 2788
imp 2789 6
imp 2790 6
all 2791
imp 2792 6
imp 2775 2793
imp 2794 6
imp 2771 2795
imp 2796 6
imp 2797 1370
imp 2798 6
imp 2799 6
all 2800
imp 2801 6
imp 2802 538
imp 2803 6
imp 2804 6
all 2805
imp 2806 6
imp 2807 6
all 2808
imp 2809 6
imp 2810 482
imp 2811 6
imp 2812 6
imp 76 2813
imp 2814 6
imp 2815 6
all 2816
imp 2817 6
imp 2818 6
all 2819
imp 2820 6
imp 2495 2821
all 2822
imp 2823 6
imp 2766 2824
imp 2825 6
imp 2826 6
imp 29 2827
imp 2828 6
imp 2829 6
all 2830
imp 2831 6
imp 2832 6
all 2833
imp 2834 6
= 192 2478
imp 2836 6
all 2837
imp 2838 6
+ 2483 60
= 20 2840
imp 2841 6
all 2842
imp 2843 6
imp 2844 6
imp 2839 2845
imp 2846 6
* 152 307
s 2848
= 50 2849
imp 2850 6
all 2851
imp 2852 6
* 2 2849
+ 2854 13
= 80 2855
imp 2856 6
all 2857
imp 2858 6
imp 2859 6
imp 2853 2860
imp 2861 6
imp 2862 451
imp 2863 6
imp 2864 6
imp 2802 2865
imp 2866 6
imp 2867 6
all 2868
imp 2869 6
imp 2870 6
all 2871
imp 2872 6
imp 2873 482
imp 2874 6
imp 2875 6
imp 76 2876
imp 2877 6
imp 2878 6
all 2879
imp 2880 6
imp 2881 6
all 2882
imp 2883 6
imp 2495 2884
all 2885
imp 2886 6
imp 2847 2887
imp 2888 6
imp 2889 6
imp 29 2890
imp 2891 6
imp 2892 6
all 2893
imp 2894 6
imp 2895 6
all 2896
imp 2897 6
= 229 2478
imp 2899 6
all 2900
imp 2901 6
+ 2483 58
= 20 2903
imp 2904 6
all 2905
imp 2906 6
imp 2907 6
imp 2902 2908
imp 2909 6
imp 2802 1566
imp 2911 6
imp 2912 6
all 2913
imp 2914 6
imp 2915 6
all 2916
imp 2917 6
imp 2918 482
imp 2919 6
imp 2920 6
imp 76 2921
imp 2922 6
imp 2923 6
all 2924
imp 2925 6
imp 2926 6
all 2927
imp 2928 6
imp 2495 2929
all 2930
imp 2931 6
imp 2910 2932
imp 2933 6
imp 2934 6
imp 29 2935
imp 2936 6
imp 2937 6
all 2938
imp 2939 6
imp 2940 6
all 2941
imp 2942 6
imp 2943 2354
imp 2898 2944
imp 2835 2945
imp 2754 2946
imp 2669 2947
imp 2476 2948
all 2949
all 2950
all 2951
all 2952
all 2953
all 2954
all 2955
all 2956
all 2957
all 2958
all 2959
imp 2373 2960
imp 1620 2961"
noncomputable def certificate : Peanis.Proof :=
  peanis_table% "v n6
s 0
v n0
+ 1 2
v n7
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
v n12
= 50 51
imp 52 6
all 53
imp 54 6
s 20
+ 56 2
v n3
s 58
v n4
* 59 60
s 61
= 57 62
imp 63 6
all 64
imp 65 6
v n5
* 2 62
+ 68 20
= 67 69
imp 70 6
all 71
imp 72 6
imp 73 6
imp 66 74
imp 75 6
v n19
s 77
+ 78 2
v n16
= 79 80
imp 81 6
all 82
imp 83 6
= 2 10
imp 84 85
+ 80 2
= 87 77
imp 88 6
all 89
imp 90 6
+ 77 58
v n22
= 92 93
s 11
+ 95 2
= 96 15
imp 97 6
all 98
imp 99 6
+ 21 11
= 20 101
imp 102 6
all 103
imp 104 6
imp 105 6
imp 100 106
imp 107 6
v n27
= 57 109
imp 110 6
all 111
imp 112 6
* 56 58
s 114
= 50 115
imp 116 6
all 117
imp 118 6
* 2 115
+ 120 13
= 60 121
imp 122 6
all 123
imp 124 6
imp 125 6
imp 119 126
imp 127 6
* 56 13
s 129
+ 130 2
s 56
* 132 58
s 133
= 131 134
imp 135 6
all 136
imp 137 6
* 2 134
+ 139 129
= 60 140
imp 141 6
all 142
imp 143 6
imp 144 6
imp 138 145
imp 146 6
imp 128 147
imp 113 148
all 149
all 150
s 67
+ 152 2
v n25
s 154
* 155 13
s 156
= 153 157
imp 158 6
all 159
imp 160 6
* 2 157
+ 162 67
= 20 163
imp 164 6
all 165
imp 166 6
imp 167 6
imp 161 168
imp 169 6
imp 170 6
imp 151 171
imp 172 6
imp 173 6
imp 108 174
imp 175 6
imp 176 6
all 177
imp 178 6
imp 179 6
all 180
imp 181 6
v n24
= 57 183
imp 184 6
all 185
imp 186 6
imp 187 148
all 188
all 189
s 60
+ 191 2
s 93
* 193 13
s 194
= 192 195
imp 196 6
all 197
imp 198 6
* 2 195
+ 200 60
= 20 201
imp 202 6
all 203
imp 204 6
imp 205 6
imp 199 206
imp 207 6
imp 208 6
imp 190 209
imp 210 6
imp 211 6
imp 108 212
imp 213 6
imp 214 6
all 215
imp 216 6
imp 217 6
all 218
imp 219 6
v n8
= 57 221
imp 222 6
all 223
imp 224 6
imp 225 148
all 226
all 227
+ 59 2
* 1 13
s 230
= 229 231
imp 232 6
all 233
imp 234 6
* 2 231
+ 236 58
= 20 237
imp 238 6
all 239
imp 240 6
imp 241 6
imp 235 242
imp 243 6
imp 244 6
imp 228 245
imp 246 6
imp 247 6
imp 108 248
imp 249 6
imp 250 6
all 251
imp 252 6
imp 253 6
all 254
imp 255 6
* 13 2
* 257 60
= 258 20
imp 259 6
imp 256 260
imp 261 6
imp 262 6
imp 220 263
imp 264 6
imp 265 6
imp 182 266
imp 267 6
imp 268 6
imp 94 269
imp 270 6
imp 271 6
all 272
imp 273 6
imp 274 6
all 275
imp 276 6
imp 277 6
all 278
imp 279 6
imp 280 6
all 281
imp 282 6
imp 91 283
imp 284 6
imp 86 285
imp 286 6
+ 2 2
= 80 288
imp 289 6
all 290
imp 291 6
= 20 2
imp 292 293
imp 292 6
= 20 10
imp 295 296
imp 297 6
imp 294 298
imp 299 6
imp 300 6
imp 287 301
imp 302 6
imp 303 6
all 304
imp 305 6
v n15
s 307
+ 308 2
= 309 4
imp 310 6
all 311
imp 312 6
imp 313 85
+ 4 2
= 315 307
imp 316 6
all 317
imp 318 6
v n10
+ 320 58
v n18
= 321 322
v n23
= 57 324
imp 325 6
all 326
imp 327 6
imp 328 148
all 329
all 330
v n21
s 332
* 333 13
s 334
= 153 335
imp 336 6
all 337
imp 338 6
* 2 335
+ 340 67
= 20 341
imp 342 6
all 343
imp 344 6
imp 345 6
imp 339 346
imp 347 6
imp 348 6
imp 331 349
imp 350 6
imp 351 6
imp 108 352
imp 353 6
imp 354 6
all 355
imp 356 6
imp 357 6
all 358
imp 359 6
= 57 307
imp 361 6
all 362
imp 363 6
imp 364 148
all 365
all 366
v n13
s 368
* 369 13
s 370
= 192 371
imp 372 6
all 373
imp 374 6
* 2 371
+ 376 60
= 20 377
imp 378 6
all 379
imp 380 6
imp 381 6
imp 375 382
imp 383 6
imp 384 6
imp 367 385
imp 386 6
imp 387 6
imp 108 388
imp 389 6
imp 390 6
all 391
imp 392 6
imp 393 6
all 394
imp 395 6
imp 396 263
imp 397 6
imp 398 6
imp 360 399
imp 400 6
imp 401 6
imp 323 402
imp 403 6
imp 404 6
all 405
imp 406 6
imp 407 6
all 408
imp 409 6
imp 410 6
all 411
imp 412 6
imp 413 6
all 414
imp 415 6
imp 319 416
imp 417 6
imp 314 418
imp 419 6
= 58 257
imp 421 6
imp 420 422
imp 423 6
imp 424 6
imp 306 425
imp 426 6
imp 427 6
all 428
imp 429 6
imp 430 6
all 431
imp 432 6
* 152 77
s 434
= 50 435
imp 436 6
all 437
imp 438 6
v n20
* 2 435
+ 441 13
= 440 442
imp 443 6
all 444
imp 445 6
imp 446 6
imp 439 447
imp 448 6
= 20 257
imp 450 6
imp 449 451
imp 452 6
imp 453 6
imp 433 454
imp 455 6
imp 456 6
all 457
imp 458 6
imp 459 6
all 460
imp 461 6
+ 20 13
s 463
+ 464 2
s 59
* 466 60
s 467
= 465 468
imp 469 6
all 470
imp 471 6
* 2 468
+ 473 463
= 67 474
imp 475 6
all 476
imp 477 6
imp 478 6
imp 472 479
imp 480 6
imp 481 6
imp 462 482
imp 483 6
imp 484 6
imp 76 485
imp 486 6
imp 487 6
all 488
imp 489 6
imp 490 6
all 491
imp 492 6
imp 55 493
all 494
imp 495 6
imp 48 496
imp 497 6
imp 498 6
imp 29 499
imp 500 6
imp 501 6
all 502
imp 503 6
imp 504 6
all 505
imp 506 6
= 3 35
imp 508 6
all 509
imp 510 6
+ 40 0
= 20 512
imp 513 6
all 514
imp 515 6
imp 516 6
imp 511 517
imp 518 6
v n17
* 152 520
s 521
= 50 522
imp 523 6
all 524
imp 525 6
* 2 522
+ 527 13
= 322 528
imp 529 6
all 530
imp 531 6
imp 532 6
imp 526 533
imp 534 6
imp 535 451
imp 536 6
imp 537 6
imp 433 538
imp 539 6
imp 540 6
all 541
imp 542 6
imp 543 6
all 544
imp 545 6
imp 546 482
imp 547 6
imp 548 6
imp 76 549
imp 550 6
imp 551 6
all 552
imp 553 6
imp 554 6
all 555
imp 556 6
imp 55 557
all 558
imp 559 6
imp 519 560
imp 561 6
imp 562 6
imp 29 563
imp 564 6
imp 565 6
all 566
imp 567 6
imp 568 6
all 569
imp 570 6
s 51
+ 572 2
v n9
= 573 574
imp 575 6
all 576
imp 577 6
imp 578 85
+ 574 2
= 580 51
imp 581 6
all 582
imp 583 6
+ 51 58
= 585 307
= 57 440
imp 587 6
all 588
imp 589 6
imp 590 148
all 591
all 592
s 322
* 594 13
s 595
= 153 596
imp 597 6
all 598
imp 599 6
* 2 596
+ 601 67
= 20 602
imp 603 6
all 604
imp 605 6
imp 606 6
imp 600 607
imp 608 6
imp 609 6
imp 593 610
imp 611 6
imp 612 6
imp 108 613
imp 614 6
imp 615 6
all 616
imp 617 6
imp 618 6
all 619
imp 620 6
= 57 520
imp 622 6
all 623
imp 624 6
imp 625 148
all 626
all 627
* 308 13
s 629
= 192 630
imp 631 6
all 632
imp 633 6
* 2 630
+ 635 60
= 20 636
imp 637 6
all 638
imp 639 6
imp 640 6
imp 634 641
imp 642 6
imp 643 6
imp 628 644
imp 645 6
imp 646 6
imp 108 647
imp 648 6
imp 649 6
all 650
imp 651 6
imp 652 6
all 653
imp 654 6
imp 655 263
imp 656 6
imp 657 6
imp 621 658
imp 659 6
imp 660 6
imp 586 661
imp 662 6
imp 663 6
all 664
imp 665 6
imp 666 6
all 667
imp 668 6
imp 669 6
all 670
imp 671 6
imp 672 6
all 673
imp 674 6
imp 584 675
imp 676 6
imp 579 677
imp 678 6
= 574 288
imp 680 6
all 681
imp 682 6
imp 683 293
imp 683 6
imp 685 296
imp 686 6
imp 684 687
imp 688 6
imp 689 6
imp 679 690
imp 691 6
imp 692 6
all 693
imp 694 6
s 221
v n14
* 696 697
s 698
= 50 699
imp 700 6
all 701
imp 702 6
* 2 699
+ 704 13
= 307 705
imp 706 6
all 707
imp 708 6
imp 709 6
imp 703 710
imp 711 6
= 60 257
imp 713 6
imp 712 714
imp 715 6
imp 716 6
imp 695 717
imp 718 6
imp 719 6
all 720
imp 721 6
imp 722 6
all 723
imp 724 6
* 696 51
s 726
= 50 727
imp 728 6
all 729
imp 730 6
* 2 727
+ 732 13
= 368 733
imp 734 6
all 735
imp 736 6
imp 737 6
imp 731 738
imp 739 6
imp 740 422
imp 741 6
imp 742 6
imp 695 743
imp 744 6
imp 745 6
all 746
imp 747 6
imp 748 6
all 749
imp 750 6
+ 696 2
= 752 11
imp 753 6
all 754
imp 755 6
imp 756 85
= 12 221
imp 758 6
all 759
imp 760 6
+ 11 58
= 762 32
= 57 80
imp 764 6
all 765
imp 766 6
imp 767 148
all 768
all 769
s 697
* 771 13
s 772
= 153 773
imp 774 6
all 775
imp 776 6
* 2 773
+ 778 67
= 20 779
imp 780 6
all 781
imp 782 6
imp 783 6
imp 777 784
imp 785 6
imp 786 6
imp 770 787
imp 788 6
imp 789 6
imp 108 790
imp 791 6
imp 792 6
all 793
imp 794 6
imp 795 6
all 796
imp 797 6
= 57 11
imp 799 6
all 800
imp 801 6
imp 802 148
all 803
all 804
* 95 13
s 806
= 192 807
imp 808 6
all 809
imp 810 6
* 2 807
+ 812 60
= 20 813
imp 814 6
all 815
imp 816 6
imp 817 6
imp 811 818
imp 819 6
imp 820 6
imp 805 821
imp 822 6
imp 823 6
imp 108 824
imp 825 6
imp 826 6
all 827
imp 828 6
imp 829 6
all 830
imp 831 6
imp 832 263
imp 833 6
imp 834 6
imp 798 835
imp 836 6
imp 837 6
imp 763 838
imp 839 6
imp 840 6
all 841
imp 842 6
imp 843 6
all 844
imp 845 6
imp 846 6
all 847
imp 848 6
imp 849 6
all 850
imp 851 6
imp 761 852
imp 853 6
imp 757 854
imp 855 6
imp 856 451
imp 857 6
imp 858 6
imp 695 859
imp 860 6
imp 861 6
all 862
imp 863 6
imp 864 6
all 865
imp 866 6
+ 60 13
+ 58 20
* 4 2
+ 869 870
= 868 871
imp 867 872
imp 751 873
imp 725 874
imp 571 875
imp 507 876
imp 9 877
all 878
all 879
all 880
all 881
all 882
all 883
* 696 13
s 885
= 31 886
imp 887 6
all 888
imp 889 6
* 2 886
+ 891 4
= 20 892
imp 893 6
all 894
imp 895 6
imp 896 6
imp 890 897
imp 898 6
= 50 574
imp 900 6
all 901
imp 902 6
= 229 630
imp 904 6
all 905
imp 906 6
+ 635 58
= 20 908
imp 909 6
all 910
imp 911 6
imp 912 6
imp 907 913
imp 914 6
= 50 80
imp 916 6
all 917
imp 918 6
s 324
+ 920 2
= 921 368
imp 922 6
all 923
imp 924 6
imp 925 85
+ 368 2
= 927 324
imp 928 6
all 929
imp 930 6
+ 80 58
v n26
= 932 933
v n31
= 57 935
imp 936 6
all 937
imp 938 6
imp 939 148
all 940
all 941
v n29
s 943
* 944 13
s 945
= 153 946
imp 947 6
all 948
imp 949 6
* 2 946
+ 951 67
= 20 952
imp 953 6
all 954
imp 955 6
imp 956 6
imp 950 957
imp 958 6
imp 959 6
imp 942 960
imp 961 6
imp 962 6
imp 108 963
imp 964 6
imp 965 6
all 966
imp 967 6
imp 968 6
all 969
imp 970 6
= 57 332
imp 972 6
all 973
imp 974 6
imp 975 148
all 976
all 977
* 78 13
s 979
= 192 980
imp 981 6
all 982
imp 983 6
* 2 980
+ 985 60
= 20 986
imp 987 6
all 988
imp 989 6
imp 990 6
imp 984 991
imp 992 6
imp 993 6
imp 978 994
imp 995 6
imp 996 6
imp 108 997
imp 998 6
imp 999 6
all 1000
imp 1001 6
imp 1002 6
all 1003
imp 1004 6
imp 1005 263
imp 1006 6
imp 1007 6
imp 971 1008
imp 1009 6
imp 1010 6
imp 934 1011
imp 1012 6
imp 1013 6
all 1014
imp 1015 6
imp 1016 6
all 1017
imp 1018 6
imp 1019 6
all 1020
imp 1021 6
imp 1022 6
all 1023
imp 1024 6
imp 931 1025
imp 1026 6
imp 926 1027
imp 1028 6
= 368 288
imp 1030 6
all 1031
imp 1032 6
imp 1033 293
imp 1033 6
imp 1035 296
imp 1036 6
imp 1034 1037
imp 1038 6
imp 1039 6
imp 1029 1040
imp 1041 6
imp 1042 6
all 1043
imp 1044 6
= 573 4
imp 1046 6
all 1047
imp 1048 6
imp 1049 85
= 315 51
imp 1051 6
all 1052
imp 1053 6
= 321 307
imp 621 399
imp 1056 6
imp 1057 6
imp 1055 1058
imp 1059 6
imp 1060 6
all 1061
imp 1062 6
imp 1063 6
all 1064
imp 1065 6
imp 1066 6
all 1067
imp 1068 6
imp 1069 6
all 1070
imp 1071 6
imp 1054 1072
imp 1073 6
imp 1050 1074
imp 1075 6
imp 1076 422
imp 1077 6
imp 1078 6
imp 1045 1079
imp 1080 6
imp 1081 6
all 1082
imp 1083 6
imp 1084 6
all 1085
imp 1086 6
* 152 324
s 1088
= 50 1089
imp 1090 6
all 1091
imp 1092 6
* 2 1089
+ 1094 13
= 183 1095
imp 1096 6
all 1097
imp 1098 6
imp 1099 6
imp 1093 1100
imp 1101 6
imp 1102 451
imp 1103 6
imp 1104 6
imp 1087 1105
imp 1106 6
imp 1107 6
all 1108
imp 1109 6
imp 1110 6
all 1111
imp 1112 6
imp 1113 482
imp 1114 6
imp 1115 6
imp 76 1116
imp 1117 6
imp 1118 6
all 1119
imp 1120 6
imp 1121 6
all 1122
imp 1123 6
imp 919 1124
all 1125
imp 1126 6
imp 915 1127
imp 1128 6
imp 1129 6
imp 29 1130
imp 1131 6
imp 1132 6
all 1133
imp 1134 6
imp 1135 6
all 1136
imp 1137 6
imp 1138 482
imp 1139 6
imp 1140 6
imp 76 1141
imp 1142 6
imp 1143 6
all 1144
imp 1145 6
imp 1146 6
all 1147
imp 1148 6
imp 903 1149
all 1150
imp 1151 6
imp 899 1152
imp 1153 6
imp 1154 6
imp 29 1155
imp 1156 6
imp 1157 6
all 1158
imp 1159 6
imp 1160 6
all 1161
imp 1162 6
= 3 886
imp 1164 6
all 1165
imp 1166 6
+ 891 0
= 20 1168
imp 1169 6
all 1170
imp 1171 6
imp 1172 6
imp 1167 1173
imp 1174 6
* 152 332
s 1176
= 50 1177
imp 1178 6
all 1179
imp 1180 6
* 2 1177
+ 1182 13
= 93 1183
imp 1184 6
all 1185
imp 1186 6
imp 1187 6
imp 1181 1188
imp 1189 6
imp 1190 451
imp 1191 6
imp 1192 6
imp 1087 1193
imp 1194 6
imp 1195 6
all 1196
imp 1197 6
imp 1198 6
all 1199
imp 1200 6
imp 1201 482
imp 1202 6
imp 1203 6
imp 76 1204
imp 1205 6
imp 1206 6
all 1207
imp 1208 6
imp 1209 6
all 1210
imp 1211 6
imp 919 1212
all 1213
imp 1214 6
imp 915 1215
imp 1216 6
imp 1217 6
imp 29 1218
imp 1219 6
imp 1220 6
all 1221
imp 1222 6
imp 1223 6
all 1224
imp 1225 6
imp 1226 482
imp 1227 6
imp 1228 6
imp 76 1229
imp 1230 6
imp 1231 6
all 1232
imp 1233 6
imp 1234 6
all 1235
imp 1236 6
imp 903 1237
all 1238
imp 1239 6
imp 1175 1240
imp 1241 6
imp 1242 6
imp 29 1243
imp 1244 6
imp 1245 6
all 1246
imp 1247 6
imp 1248 6
all 1249
imp 1250 6
= 153 886
imp 1252 6
all 1253
imp 1254 6
+ 891 67
= 20 1256
imp 1257 6
all 1258
imp 1259 6
imp 1260 6
imp 1255 1261
imp 1262 6
s 80
+ 1264 2
= 1265 0
imp 1266 6
all 1267
imp 1268 6
imp 1269 85
+ 0 2
= 1271 80
imp 1272 6
all 1273
imp 1274 6
+ 574 58
= 1276 77
= 153 195
imp 1278 6
all 1279
imp 1280 6
+ 200 67
= 20 1282
imp 1283 6
all 1284
imp 1285 6
imp 1286 6
imp 1281 1287
imp 1288 6
imp 1289 6
imp 190 1290
imp 1291 6
imp 1292 6
imp 108 1293
imp 1294 6
imp 1295 6
all 1296
imp 1297 6
imp 1298 6
all 1299
imp 1300 6
= 57 697
imp 1302 6
all 1303
imp 1304 6
imp 1305 148
all 1306
all 1307
* 572 13
s 1309
= 192 1310
imp 1311 6
all 1312
imp 1313 6
* 2 1310
+ 1315 60
= 20 1316
imp 1317 6
all 1318
imp 1319 6
imp 1320 6
imp 1314 1321
imp 1322 6
imp 1323 6
imp 1308 1324
imp 1325 6
imp 1326 6
imp 108 1327
imp 1328 6
imp 1329 6
all 1330
imp 1331 6
imp 1332 6
all 1333
imp 1334 6
imp 1335 263
imp 1336 6
imp 1337 6
imp 1301 1338
imp 1339 6
imp 1340 6
imp 1277 1341
imp 1342 6
imp 1343 6
all 1344
imp 1345 6
imp 1346 6
all 1347
imp 1348 6
imp 1349 6
all 1350
imp 1351 6
imp 1352 6
all 1353
imp 1354 6
imp 1275 1355
imp 1356 6
imp 1270 1357
imp 1358 6
= 0 288
imp 1360 6
all 1361
imp 1362 6
imp 1363 293
imp 1363 6
imp 1365 296
imp 1366 6
imp 1364 1367
imp 1368 6
imp 1369 6
imp 1359 1370
imp 1371 6
imp 1372 6
all 1373
imp 1374 6
* 152 322
s 1376
= 50 1377
imp 1378 6
all 1379
imp 1380 6
* 2 1377
+ 1382 13
= 77 1383
imp 1384 6
all 1385
imp 1386 6
imp 1387 6
imp 1381 1388
imp 1389 6
imp 1390 451
imp 1391 6
imp 1392 6
imp 1375 1393
imp 1394 6
imp 1395 6
all 1396
imp 1397 6
imp 1398 6
all 1399
imp 1400 6
imp 1401 482
imp 1402 6
imp 1403 6
imp 76 1404
imp 1405 6
imp 1406 6
all 1407
imp 1408 6
imp 1409 6
all 1410
imp 1411 6
imp 903 1412
all 1413
imp 1414 6
imp 1263 1415
imp 1416 6
imp 1417 6
imp 29 1418
imp 1419 6
imp 1420 6
all 1421
imp 1422 6
imp 1423 6
all 1424
imp 1425 6
= 192 886
imp 1427 6
all 1428
imp 1429 6
+ 891 60
= 20 1431
imp 1432 6
all 1433
imp 1434 6
imp 1435 6
imp 1430 1436
imp 1437 6
* 152 80
s 1439
= 50 1440
imp 1441 6
all 1442
imp 1443 6
* 2 1440
+ 1445 13
= 520 1446
imp 1447 6
all 1448
imp 1449 6
imp 1450 6
imp 1444 1451
imp 1452 6
imp 1453 451
imp 1454 6
imp 1455 6
imp 1375 1456
imp 1457 6
imp 1458 6
all 1459
imp 1460 6
imp 1461 6
all 1462
imp 1463 6
imp 1464 482
imp 1465 6
imp 1466 6
imp 76 1467
imp 1468 6
imp 1469 6
all 1470
imp 1471 6
imp 1472 6
all 1473
imp 1474 6
imp 903 1475
all 1476
imp 1477 6
imp 1438 1478
imp 1479 6
imp 1480 6
imp 29 1481
imp 1482 6
imp 1483 6
all 1484
imp 1485 6
imp 1486 6
all 1487
imp 1488 6
= 229 886
imp 1490 6
all 1491
imp 1492 6
+ 891 58
= 20 1494
imp 1495 6
all 1496
imp 1497 6
imp 1498 6
imp 1493 1499
imp 1500 6
= 153 11
imp 1502 6
all 1503
imp 1504 6
imp 1505 85
= 12 67
imp 1507 6
all 1508
imp 1509 6
= 762 221
= 57 368
imp 1512 6
all 1513
imp 1514 6
imp 1515 148
all 1516
all 1517
= 153 35
imp 1519 6
all 1520
imp 1521 6
+ 40 67
= 20 1523
imp 1524 6
all 1525
imp 1526 6
imp 1527 6
imp 1522 1528
imp 1529 6
imp 1530 6
imp 1518 1531
imp 1532 6
imp 1533 6
imp 108 1534
imp 1535 6
imp 1536 6
all 1537
imp 1538 6
imp 1539 6
all 1540
imp 1541 6
imp 1542 835
imp 1543 6
imp 1544 6
imp 1511 1545
imp 1546 6
imp 1547 6
all 1548
imp 1549 6
imp 1550 6
all 1551
imp 1552 6
imp 1553 6
all 1554
imp 1555 6
imp 1556 6
all 1557
imp 1558 6
imp 1510 1559
imp 1560 6
imp 1506 1561
imp 1562 6
imp 1563 451
imp 1564 6
imp 1565 6
imp 1375 1566
imp 1567 6
imp 1568 6
all 1569
imp 1570 6
imp 1571 6
all 1572
imp 1573 6
imp 1574 482
imp 1575 6
imp 1576 6
imp 76 1577
imp 1578 6
imp 1579 6
all 1580
imp 1581 6
imp 1582 6
all 1583
imp 1584 6
imp 903 1585
all 1586
imp 1587 6
imp 1501 1588
imp 1589 6
imp 1590 6
imp 29 1591
imp 1592 6
imp 1593 6
all 1594
imp 1595 6
imp 1596 6
all 1597
imp 1598 6
* 0 2
+ 869 1600
= 868 1601
imp 1599 1602
imp 1489 1603
imp 1426 1604
imp 1251 1605
imp 1163 1606
all 1607
all 1608
all 1609
all 1610
all 1611
imp 884 1612
all 1613
all 1614
all 1615
all 1616
all 1617
all 1618
all 1619
imp 1620 1620
= 31 221
imp 1622 6
all 1623
imp 1624 6
+ 58 2
= 1626 32
imp 1627 6
all 1628
imp 1629 6
* 152 13
s 1631
= 192 1632
imp 1633 6
all 1634
imp 1635 6
* 2 1632
+ 1637 60
= 20 1638
imp 1639 6
all 1640
imp 1641 6
imp 1642 6
imp 1636 1643
imp 1644 6
= 50 0
imp 1646 6
all 1647
imp 1648 6
= 57 1177
imp 1650 6
all 1651
imp 1652 6
+ 1182 20
= 93 1654
imp 1655 6
all 1656
imp 1657 6
imp 1658 6
imp 1653 1659
imp 1660 6
s 320
+ 1662 2
= 1663 67
imp 1664 6
all 1665
imp 1666 6
imp 1667 85
+ 67 2
= 1669 320
imp 1670 6
all 1671
imp 1672 6
+ 221 58
= 1674 368
= 57 322
imp 1676 6
all 1677
imp 1678 6
imp 1679 148
all 1680
all 1681
* 1264 13
s 1683
= 153 1684
imp 1685 6
all 1686
imp 1687 6
* 2 1684
+ 1689 67
= 20 1690
imp 1691 6
all 1692
imp 1693 6
imp 1694 6
imp 1688 1695
imp 1696 6
imp 1697 6
imp 1682 1698
imp 1699 6
imp 1700 6
imp 108 1701
imp 1702 6
imp 1703 6
all 1704
imp 1705 6
imp 1706 6
all 1707
imp 1708 6
= 192 35
imp 1710 6
all 1711
imp 1712 6
+ 40 60
= 20 1714
imp 1715 6
all 1716
imp 1717 6
imp 1718 6
imp 1713 1719
imp 1720 6
imp 1721 6
imp 1518 1722
imp 1723 6
imp 1724 6
imp 108 1725
imp 1726 6
imp 1727 6
all 1728
imp 1729 6
imp 1730 6
all 1731
imp 1732 6
imp 1733 263
imp 1734 6
imp 1735 6
imp 1709 1736
imp 1737 6
imp 1738 6
imp 1675 1739
imp 1740 6
imp 1741 6
all 1742
imp 1743 6
imp 1744 6
all 1745
imp 1746 6
imp 1747 6
all 1748
imp 1749 6
imp 1750 6
all 1751
imp 1752 6
imp 1673 1753
imp 1754 6
imp 1668 1755
imp 1756 6
imp 1757 451
imp 1758 6
imp 1759 6
imp 1661 1760
imp 1761 6
imp 1762 6
all 1763
imp 1764 6
imp 1765 6
all 1766
imp 1767 6
imp 1768 482
imp 1769 6
imp 1770 6
imp 76 1771
imp 1772 6
imp 1773 6
all 1774
imp 1775 6
imp 1776 6
all 1777
imp 1778 6
imp 1649 1779
all 1780
imp 1781 6
imp 1645 1782
imp 1783 6
imp 1784 6
imp 29 1785
imp 1786 6
imp 1787 6
all 1788
imp 1789 6
imp 1790 6
all 1791
imp 1792 6
= 229 1632
imp 1794 6
all 1795
imp 1796 6
+ 1637 58
= 20 1798
imp 1799 6
all 1800
imp 1801 6
imp 1802 6
imp 1797 1803
imp 1804 6
= 57 435
imp 1806 6
all 1807
imp 1808 6
+ 441 20
= 440 1810
imp 1811 6
all 1812
imp 1813 6
imp 1814 6
imp 1809 1815
imp 1816 6
imp 1817 1760
imp 1818 6
imp 1819 6
all 1820
imp 1821 6
imp 1822 6
all 1823
imp 1824 6
imp 1825 482
imp 1826 6
imp 1827 6
imp 76 1828
imp 1829 6
imp 1830 6
all 1831
imp 1832 6
imp 1833 6
all 1834
imp 1835 6
imp 1649 1836
all 1837
imp 1838 6
imp 1805 1839
imp 1840 6
imp 1841 6
imp 29 1842
imp 1843 6
imp 1844 6
all 1845
imp 1846 6
imp 1847 6
all 1848
imp 1849 6
* 20 221
+ 2 1851
= 13 1852
imp 1850 1853
imp 1793 1854
imp 1630 1855
all 1856
all 1857
all 1858
* 1662 13
s 1860
= 31 1861
imp 1862 6
all 1863
imp 1864 6
* 2 1861
+ 1866 4
= 20 1867
imp 1868 6
all 1869
imp 1870 6
imp 1871 6
imp 1865 1872
imp 1873 6
= 50 32
imp 1875 6
all 1876
imp 1877 6
+ 594 2
= 1879 520
imp 1880 6
all 1881
imp 1882 6
imp 1883 85
+ 520 2
= 1885 322
imp 1886 6
all 1887
imp 1888 6
+ 440 58
= 1890 332
= 57 933
imp 1892 6
all 1893
imp 1894 6
imp 1895 148
all 1896
all 1897
s 183
* 1899 13
s 1900
= 153 1901
imp 1902 6
all 1903
imp 1904 6
* 2 1901
+ 1906 67
= 20 1907
imp 1908 6
all 1909
imp 1910 6
imp 1911 6
imp 1905 1912
imp 1913 6
imp 1914 6
imp 1898 1915
imp 1916 6
imp 1917 6
imp 108 1918
imp 1919 6
imp 1920 6
all 1921
imp 1922 6
imp 1923 6
all 1924
imp 1925 6
= 57 154
imp 1927 6
all 1928
imp 1929 6
imp 1930 148
all 1931
all 1932
* 920 13
s 1934
= 192 1935
imp 1936 6
all 1937
imp 1938 6
* 2 1935
+ 1940 60
= 20 1941
imp 1942 6
all 1943
imp 1944 6
imp 1945 6
imp 1939 1946
imp 1947 6
imp 1948 6
imp 1933 1949
imp 1950 6
imp 1951 6
imp 108 1952
imp 1953 6
imp 1954 6
all 1955
imp 1956 6
imp 1957 6
all 1958
imp 1959 6
imp 1960 263
imp 1961 6
imp 1962 6
imp 1926 1963
imp 1964 6
imp 1965 6
imp 1891 1966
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
imp 1977 6
all 1978
imp 1979 6
imp 1889 1980
imp 1981 6
imp 1884 1982
imp 1983 6
= 520 288
imp 1985 6
all 1986
imp 1987 6
imp 1988 293
imp 1988 6
imp 1990 296
imp 1991 6
imp 1989 1992
imp 1993 6
imp 1994 6
imp 1984 1995
imp 1996 6
imp 1997 6
all 1998
imp 1999 6
= 1265 4
imp 2001 6
all 2002
imp 2003 6
imp 2004 85
= 315 80
imp 2006 6
all 2007
imp 2008 6
= 321 77
imp 1301 399
imp 2011 6
imp 2012 6
imp 2010 2013
imp 2014 6
imp 2015 6
all 2016
imp 2017 6
imp 2018 6
all 2019
imp 2020 6
imp 2021 6
all 2022
imp 2023 6
imp 2024 6
all 2025
imp 2026 6
imp 2009 2027
imp 2028 6
imp 2005 2029
imp 2030 6
imp 2031 422
imp 2032 6
imp 2033 6
imp 2000 2034
imp 2035 6
imp 2036 6
all 2037
imp 2038 6
imp 2039 6
all 2040
imp 2041 6
imp 2042 1393
imp 2043 6
imp 2044 6
all 2045
imp 2046 6
imp 2047 6
all 2048
imp 2049 6
imp 2050 482
imp 2051 6
imp 2052 6
imp 76 2053
imp 2054 6
imp 2055 6
all 2056
imp 2057 6
imp 2058 6
all 2059
imp 2060 6
imp 1878 2061
all 2062
imp 2063 6
imp 1874 2064
imp 2065 6
imp 2066 6
imp 29 2067
imp 2068 6
imp 2069 6
all 2070
imp 2071 6
imp 2072 6
all 2073
imp 2074 6
= 3 1861
imp 2076 6
all 2077
imp 2078 6
+ 1866 0
= 20 2080
imp 2081 6
all 2082
imp 2083 6
imp 2084 6
imp 2079 2085
imp 2086 6
imp 2042 1456
imp 2088 6
imp 2089 6
all 2090
imp 2091 6
imp 2092 6
all 2093
imp 2094 6
imp 2095 482
imp 2096 6
imp 2097 6
imp 76 2098
imp 2099 6
imp 2100 6
all 2101
imp 2102 6
imp 2103 6
all 2104
imp 2105 6
imp 1878 2106
all 2107
imp 2108 6
imp 2087 2109
imp 2110 6
imp 2111 6
imp 29 2112
imp 2113 6
imp 2114 6
all 2115
imp 2116 6
imp 2117 6
all 2118
imp 2119 6
+ 33 2
= 2121 320
imp 2122 6
all 2123
imp 2124 6
imp 2125 85
+ 320 2
= 2127 32
imp 2128 6
all 2129
imp 2130 6
+ 368 58
= 2132 697
= 57 77
imp 2134 6
all 2135
imp 2136 6
imp 2137 148
all 2138
all 2139
s 520
* 2141 13
s 2142
= 153 2143
imp 2144 6
all 2145
imp 2146 6
* 2 2143
+ 2148 67
= 20 2149
imp 2150 6
all 2151
imp 2152 6
imp 2153 6
imp 2147 2154
imp 2155 6
imp 2156 6
imp 2140 2157
imp 2158 6
imp 2159 6
imp 108 2160
imp 2161 6
imp 2162 6
all 2163
imp 2164 6
imp 2165 6
all 2166
imp 2167 6
= 192 1684
imp 2169 6
all 2170
imp 2171 6
+ 1689 60
= 20 2173
imp 2174 6
all 2175
imp 2176 6
imp 2177 6
imp 2172 2178
imp 2179 6
imp 2180 6
imp 1682 2181
imp 2182 6
imp 2183 6
imp 108 2184
imp 2185 6
imp 2186 6
all 2187
imp 2188 6
imp 2189 6
all 2190
imp 2191 6
imp 2192 263
imp 2193 6
imp 2194 6
imp 2168 2195
imp 2196 6
imp 2197 6
imp 2133 2198
imp 2199 6
imp 2200 6
all 2201
imp 2202 6
imp 2203 6
all 2204
imp 2205 6
imp 2206 6
all 2207
imp 2208 6
imp 2209 6
all 2210
imp 2211 6
imp 2131 2212
imp 2213 6
imp 2126 2214
imp 2215 6
= 320 288
imp 2217 6
all 2218
imp 2219 6
imp 2220 293
imp 2220 6
imp 2222 296
imp 2223 6
imp 2221 2224
imp 2225 6
imp 2226 6
imp 2216 2227
imp 2228 6
imp 2229 6
all 2230
imp 2231 6
s 574
* 2233 368
s 2234
= 50 2235
imp 2236 6
all 2237
imp 2238 6
* 2 2235
+ 2240 13
= 697 2241
imp 2242 6
all 2243
imp 2244 6
imp 2245 6
imp 2239 2246
imp 2247 6
imp 2248 714
imp 2249 6
imp 2250 6
imp 2232 2251
imp 2252 6
imp 2253 6
all 2254
imp 2255 6
imp 2256 6
all 2257
imp 2258 6
* 2233 32
s 2260
= 50 2261
imp 2262 6
all 2263
imp 2264 6
* 2 2261
+ 2266 13
= 51 2267
imp 2268 6
all 2269
imp 2270 6
imp 2271 6
imp 2265 2272
imp 2273 6
imp 2274 422
imp 2275 6
imp 2276 6
imp 2232 2277
imp 2278 6
imp 2279 6
all 2280
imp 2281 6
imp 2282 6
all 2283
imp 2284 6
+ 2233 2
= 2286 11
imp 2287 6
all 2288
imp 2289 6
imp 2290 85
= 12 574
imp 2292 6
all 2293
imp 2294 6
= 762 51
= 153 630
imp 2297 6
all 2298
imp 2299 6
+ 635 67
= 20 2301
imp 2302 6
all 2303
imp 2304 6
imp 2305 6
imp 2300 2306
imp 2307 6
imp 2308 6
imp 628 2309
imp 2310 6
imp 2311 6
imp 108 2312
imp 2313 6
imp 2314 6
all 2315
imp 2316 6
imp 2317 6
all 2318
imp 2319 6
imp 2320 835
imp 2321 6
imp 2322 6
imp 2296 2323
imp 2324 6
imp 2325 6
all 2326
imp 2327 6
imp 2328 6
all 2329
imp 2330 6
imp 2331 6
all 2332
imp 2333 6
imp 2334 6
all 2335
imp 2336 6
imp 2295 2337
imp 2338 6
imp 2291 2339
imp 2340 6
imp 2341 451
imp 2342 6
imp 2343 6
imp 2232 2344
imp 2345 6
imp 2346 6
all 2347
imp 2348 6
imp 2349 6
all 2350
imp 2351 6
* 67 2
+ 869 2353
= 868 2354
imp 2352 2355
imp 2285 2356
imp 2259 2357
imp 2120 2358
imp 2075 2359
imp 1859 2360
imp 1625 2361
all 2362
all 2363
all 2364
all 2365
all 2366
all 2367
all 2368
all 2369
all 2370
all 2371
all 2372
all 2373
imp 2374 2374
* 2233 13
s 2376
= 229 2377
imp 2378 6
all 2379
imp 2380 6
* 2 2377
+ 2382 58
= 20 2383
imp 2384 6
all 2385
imp 2386 6
imp 2387 6
imp 2381 2388
imp 2389 6
= 50 320
imp 2391 6
all 2392
imp 2393 6
= 309 0
imp 2395 6
all 2396
imp 2397 6
imp 2398 85
= 1271 307
imp 2400 6
all 2401
imp 2402 6
= 1276 322
imp 360 1338
imp 2405 6
imp 2406 6
imp 2404 2407
imp 2408 6
imp 2409 6
all 2410
imp 2411 6
imp 2412 6
all 2413
imp 2414 6
imp 2415 6
all 2416
imp 2417 6
imp 2418 6
all 2419
imp 2420 6
imp 2403 2421
imp 2422 6
imp 2399 2423
imp 2424 6
imp 2425 1370
imp 2426 6
imp 2427 6
all 2428
imp 2429 6
imp 2430 1566
imp 2431 6
imp 2432 6
all 2433
imp 2434 6
imp 2435 6
all 2436
imp 2437 6
imp 2438 482
imp 2439 6
imp 2440 6
imp 76 2441
imp 2442 6
imp 2443 6
all 2444
imp 2445 6
imp 2446 6
all 2447
imp 2448 6
imp 2394 2449
all 2450
imp 2451 6
imp 2390 2452
imp 2453 6
imp 2454 6
imp 29 2455
imp 2456 6
imp 2457 6
all 2458
imp 2459 6
imp 2460 6
all 2461
imp 2462 6
= 192 2377
imp 2464 6
all 2465
imp 2466 6
+ 2382 60
= 20 2468
imp 2469 6
all 2470
imp 2471 6
imp 2472 6
imp 2467 2473
imp 2474 6
* 152 307
s 2476
= 50 2477
imp 2478 6
all 2479
imp 2480 6
* 2 2477
+ 2482 13
= 80 2483
imp 2484 6
all 2485
imp 2486 6
imp 2487 6
imp 2481 2488
imp 2489 6
imp 2490 451
imp 2491 6
imp 2492 6
imp 2430 2493
imp 2494 6
imp 2495 6
all 2496
imp 2497 6
imp 2498 6
all 2499
imp 2500 6
imp 2501 482
imp 2502 6
imp 2503 6
imp 76 2504
imp 2505 6
imp 2506 6
all 2507
imp 2508 6
imp 2509 6
all 2510
imp 2511 6
imp 2394 2512
all 2513
imp 2514 6
imp 2475 2515
imp 2516 6
imp 2517 6
imp 29 2518
imp 2519 6
imp 2520 6
all 2521
imp 2522 6
imp 2523 6
all 2524
imp 2525 6
= 153 2377
imp 2527 6
all 2528
imp 2529 6
+ 2382 67
= 20 2531
imp 2532 6
all 2533
imp 2534 6
imp 2535 6
imp 2530 2536
imp 2537 6
imp 2430 538
imp 2539 6
imp 2540 6
all 2541
imp 2542 6
imp 2543 6
all 2544
imp 2545 6
imp 2546 482
imp 2547 6
imp 2548 6
imp 76 2549
imp 2550 6
imp 2551 6
all 2552
imp 2553 6
imp 2554 6
all 2555
imp 2556 6
imp 2394 2557
all 2558
imp 2559 6
imp 2538 2560
imp 2561 6
imp 2562 6
imp 29 2563
imp 2564 6
imp 2565 6
all 2566
imp 2567 6
imp 2568 6
all 2569
imp 2570 6
= 3 2377
imp 2572 6
all 2573
imp 2574 6
+ 2382 0
= 20 2576
imp 2577 6
all 2578
imp 2579 6
imp 2580 6
imp 2575 2581
imp 2582 6
= 229 773
imp 2584 6
all 2585
imp 2586 6
+ 778 58
= 20 2588
imp 2589 6
all 2590
imp 2591 6
imp 2592 6
imp 2587 2593
imp 2594 6
= 50 307
imp 2596 6
all 2597
imp 2598 6
+ 193 2
= 2600 368
imp 2601 6
all 2602
imp 2603 6
imp 2604 85
= 927 93
imp 2606 6
all 2607
imp 2608 6
= 932 154
v n30
= 57 2611
imp 2612 6
all 2613
imp 2614 6
imp 2615 148
all 2616
all 2617
v n28
s 2619
* 2620 13
s 2621
= 153 2622
imp 2623 6
all 2624
imp 2625 6
* 2 2622
+ 2627 67
= 20 2628
imp 2629 6
all 2630
imp 2631 6
imp 2632 6
imp 2626 2633
imp 2634 6
imp 2635 6
imp 2618 2636
imp 2637 6
imp 2638 6
imp 108 2639
imp 2640 6
imp 2641 6
all 2642
imp 2643 6
imp 2644 6
all 2645
imp 2646 6
imp 2647 1008
imp 2648 6
imp 2649 6
imp 2610 2650
imp 2651 6
imp 2652 6
all 2653
imp 2654 6
imp 2655 6
all 2656
imp 2657 6
imp 2658 6
all 2659
imp 2660 6
imp 2661 6
all 2662
imp 2663 6
imp 2609 2664
imp 2665 6
imp 2605 2666
imp 2667 6
imp 2668 1040
imp 2669 6
imp 2670 6
all 2671
imp 2672 6
imp 2673 1079
imp 2674 6
imp 2675 6
all 2676
imp 2677 6
imp 2678 6
all 2679
imp 2680 6
* 152 440
s 2682
= 50 2683
imp 2684 6
all 2685
imp 2686 6
* 2 2683
+ 2688 13
= 332 2689
imp 2690 6
all 2691
imp 2692 6
imp 2693 6
imp 2687 2694
imp 2695 6
imp 2696 451
imp 2697 6
imp 2698 6
imp 2681 2699
imp 2700 6
imp 2701 6
all 2702
imp 2703 6
imp 2704 6
all 2705
imp 2706 6
imp 2707 482
imp 2708 6
imp 2709 6
imp 76 2710
imp 2711 6
imp 2712 6
all 2713
imp 2714 6
imp 2715 6
all 2716
imp 2717 6
imp 2599 2718
all 2719
imp 2720 6
imp 2595 2721
imp 2722 6
imp 2723 6
imp 29 2724
imp 2725 6
imp 2726 6
all 2727
imp 2728 6
imp 2729 6
all 2730
imp 2731 6
imp 2732 482
imp 2733 6
imp 2734 6
imp 76 2735
imp 2736 6
imp 2737 6
all 2738
imp 2739 6
imp 2740 6
all 2741
imp 2742 6
imp 2394 2743
all 2744
imp 2745 6
imp 2583 2746
imp 2747 6
imp 2748 6
imp 29 2749
imp 2750 6
imp 2751 6
all 2752
imp 2753 6
imp 2754 6
all 2755
imp 2756 6
= 31 2377
imp 2758 6
all 2759
imp 2760 6
+ 2382 4
= 20 2762
imp 2763 6
all 2764
imp 2765 6
imp 2766 6
imp 2761 2767
imp 2768 6
* 152 93
s 2770
= 50 2771
imp 2772 6
all 2773
imp 2774 6
* 2 2771
+ 2776 13
= 324 2777
imp 2778 6
all 2779
imp 2780 6
imp 2781 6
imp 2775 2782
imp 2783 6
imp 2784 451
imp 2785 6
imp 2786 6
imp 2681 2787
imp 2788 6
imp 2789 6
all 2790
imp 2791 6
imp 2792 6
all 2793
imp 2794 6
imp 2795 482
imp 2796 6
imp 2797 6
imp 76 2798
imp 2799 6
imp 2800 6
all 2801
imp 2802 6
imp 2803 6
all 2804
imp 2805 6
imp 2599 2806
all 2807
imp 2808 6
imp 2595 2809
imp 2810 6
imp 2811 6
imp 29 2812
imp 2813 6
imp 2814 6
all 2815
imp 2816 6
imp 2817 6
all 2818
imp 2819 6
imp 2820 482
imp 2821 6
imp 2822 6
imp 76 2823
imp 2824 6
imp 2825 6
all 2826
imp 2827 6
imp 2828 6
all 2829
imp 2830 6
imp 2394 2831
all 2832
imp 2833 6
imp 2769 2834
imp 2835 6
imp 2836 6
imp 29 2837
imp 2838 6
imp 2839 6
all 2840
imp 2841 6
imp 2842 6
all 2843
imp 2844 6
= 752 1861
imp 2846 6
all 2847
imp 2848 6
+ 1866 221
= 20 2850
imp 2851 6
all 2852
imp 2853 6
imp 2854 6
imp 2849 2855
imp 2856 6
imp 1878 1149
all 2858
imp 2859 6
imp 2857 2860
imp 2861 6
imp 2862 6
imp 29 2863
imp 2864 6
imp 2865 6
all 2866
imp 2867 6
imp 2868 6
all 2869
imp 2870 6
imp 1878 1237
all 2872
imp 2873 6
imp 1874 2874
imp 2875 6
imp 2876 6
imp 29 2877
imp 2878 6
imp 2879 6
all 2880
imp 2881 6
imp 2882 6
all 2883
imp 2884 6
imp 1878 1412
all 2886
imp 2887 6
imp 2087 2888
imp 2889 6
imp 2890 6
imp 29 2891
imp 2892 6
imp 2893 6
all 2894
imp 2895 6
imp 2896 6
all 2897
imp 2898 6
= 153 1861
imp 2900 6
all 2901
imp 2902 6
+ 1866 67
= 20 2904
imp 2905 6
all 2906
imp 2907 6
imp 2908 6
imp 2903 2909
imp 2910 6
imp 1878 1475
all 2912
imp 2913 6
imp 2911 2914
imp 2915 6
imp 2916 6
imp 29 2917
imp 2918 6
imp 2919 6
all 2920
imp 2921 6
imp 2922 6
all 2923
imp 2924 6
= 229 1861
imp 2926 6
all 2927
imp 2928 6
+ 1866 58
= 20 2930
imp 2931 6
all 2932
imp 2933 6
imp 2934 6
imp 2929 2935
imp 2936 6
imp 1878 1585
all 2938
imp 2939 6
imp 2937 2940
imp 2941 6
imp 2942 6
imp 29 2943
imp 2944 6
imp 2945 6
all 2946
imp 2947 6
imp 2948 6
all 2949
imp 2950 6
+ 67 20
+ 60 58
+ 2953 1600
= 2952 2954
imp 2951 2955
imp 2925 2956
imp 2899 2957
imp 2885 2958
imp 2871 2959
= 2286 35
imp 2961 6
all 2962
imp 2963 6
+ 40 574
= 20 2965
imp 2966 6
all 2967
imp 2968 6
imp 2969 6
imp 2964 2970
imp 2971 6
= 229 1684
imp 2973 6
all 2974
imp 2975 6
+ 1689 58
= 20 2977
imp 2978 6
all 2979
imp 2980 6
imp 2981 6
imp 2976 2982
imp 2983 6
= 50 520
imp 2985 6
all 2986
imp 2987 6
+ 1899 2
= 2989 368
imp 2990 6
all 2991
imp 2992 6
imp 2993 85
= 927 183
imp 2995 6
all 2996
imp 2997 6
= 932 109
v n32
= 57 3000
imp 3001 6
all 3002
imp 3003 6
imp 3004 148
all 3005
all 3006
s 2611
* 3008 13
s 3009
= 153 3010
imp 3011 6
all 3012
imp 3013 6
* 2 3010
+ 3015 67
= 20 3016
imp 3017 6
all 3018
imp 3019 6
imp 3020 6
imp 3014 3021
imp 3022 6
imp 3023 6
imp 3007 3024
imp 3025 6
imp 3026 6
imp 108 3027
imp 3028 6
imp 3029 6
all 3030
imp 3031 6
imp 3032 6
all 3033
imp 3034 6
imp 3035 1008
imp 3036 6
imp 3037 6
imp 2999 3038
imp 3039 6
imp 3040 6
all 3041
imp 3042 6
imp 3043 6
all 3044
imp 3045 6
imp 3046 6
all 3047
imp 3048 6
imp 3049 6
all 3050
imp 3051 6
imp 2998 3052
imp 3053 6
imp 2994 3054
imp 3055 6
imp 3056 1040
imp 3057 6
imp 3058 6
all 3059
imp 3060 6
imp 3061 1079
imp 3062 6
imp 3063 6
all 3064
imp 3065 6
imp 3066 6
all 3067
imp 3068 6
* 152 183
s 3070
= 50 3071
imp 3072 6
all 3073
imp 3074 6
* 2 3071
+ 3076 13
= 154 3077
imp 3078 6
all 3079
imp 3080 6
imp 3081 6
imp 3075 3082
imp 3083 6
imp 3084 451
imp 3085 6
imp 3086 6
imp 3069 3087
imp 3088 6
imp 3089 6
all 3090
imp 3091 6
imp 3092 6
all 3093
imp 3094 6
imp 3095 482
imp 3096 6
imp 3097 6
imp 76 3098
imp 3099 6
imp 3100 6
all 3101
imp 3102 6
imp 3103 6
all 3104
imp 3105 6
imp 2988 3106
all 3107
imp 3108 6
imp 2984 3109
imp 3110 6
imp 3111 6
imp 29 3112
imp 3113 6
imp 3114 6
all 3115
imp 3116 6
imp 3117 6
all 3118
imp 3119 6
imp 3120 482
imp 3121 6
imp 3122 6
imp 76 3123
imp 3124 6
imp 3125 6
all 3126
imp 3127 6
imp 3128 6
all 3129
imp 3130 6
imp 55 3131
all 3132
imp 3133 6
imp 2972 3134
imp 3135 6
imp 3136 6
imp 29 3137
imp 3138 6
imp 3139 6
all 3140
imp 3141 6
imp 3142 6
all 3143
imp 3144 6
= 752 35
imp 3146 6
all 3147
imp 3148 6
+ 40 221
= 20 3150
imp 3151 6
all 3152
imp 3153 6
imp 3154 6
imp 3149 3155
imp 3156 6
imp 3069 2787
imp 3158 6
imp 3159 6
all 3160
imp 3161 6
imp 3162 6
all 3163
imp 3164 6
imp 3165 482
imp 3166 6
imp 3167 6
imp 76 3168
imp 3169 6
imp 3170 6
all 3171
imp 3172 6
imp 3173 6
all 3174
imp 3175 6
imp 2988 3176
all 3177
imp 3178 6
imp 2984 3179
imp 3180 6
imp 3181 6
imp 29 3182
imp 3183 6
imp 3184 6
all 3185
imp 3186 6
imp 3187 6
all 3188
imp 3189 6
imp 3190 482
imp 3191 6
imp 3192 6
imp 76 3193
imp 3194 6
imp 3195 6
all 3196
imp 3197 6
imp 3198 6
all 3199
imp 3200 6
imp 55 3201
all 3202
imp 3203 6
imp 3157 3204
imp 3205 6
imp 3206 6
imp 29 3207
imp 3208 6
imp 3209 6
all 3210
imp 3211 6
imp 3212 6
all 3213
imp 3214 6
+ 2141 2
= 3216 0
imp 3217 6
all 3218
imp 3219 6
imp 3220 85
= 1271 520
imp 3222 6
all 3223
imp 3224 6
= 1276 440
= 153 1935
imp 3227 6
all 3228
imp 3229 6
+ 1940 67
= 20 3231
imp 3232 6
all 3233
imp 3234 6
imp 3235 6
imp 3230 3236
imp 3237 6
imp 3238 6
imp 1933 3239
imp 3240 6
imp 3241 6
imp 108 3242
imp 3243 6
imp 3244 6
all 3245
imp 3246 6
imp 3247 6
all 3248
imp 3249 6
imp 3250 1338
imp 3251 6
imp 3252 6
imp 3226 3253
imp 3254 6
imp 3255 6
all 3256
imp 3257 6
imp 3258 6
all 3259
imp 3260 6
imp 3261 6
all 3262
imp 3263 6
imp 3264 6
all 3265
imp 3266 6
imp 3225 3267
imp 3268 6
imp 3221 3269
imp 3270 6
imp 3271 1370
imp 3272 6
imp 3273 6
all 3274
imp 3275 6
imp 3276 454
imp 3277 6
imp 3278 6
all 3279
imp 3280 6
imp 3281 6
all 3282
imp 3283 6
imp 3284 482
imp 3285 6
imp 3286 6
imp 76 3287
imp 3288 6
imp 3289 6
all 3290
imp 3291 6
imp 3292 6
all 3293
imp 3294 6
imp 55 3295
all 3296
imp 3297 6
imp 48 3298
imp 3299 6
imp 3300 6
imp 29 3301
imp 3302 6
imp 3303 6
all 3304
imp 3305 6
imp 3306 6
all 3307
imp 3308 6
imp 3276 538
imp 3310 6
imp 3311 6
all 3312
imp 3313 6
imp 3314 6
all 3315
imp 3316 6
imp 3317 482
imp 3318 6
imp 3319 6
imp 76 3320
imp 3321 6
imp 3322 6
all 3323
imp 3324 6
imp 3325 6
all 3326
imp 3327 6
imp 55 3328
all 3329
imp 3330 6
imp 1721 3331
imp 3332 6
imp 3333 6
imp 29 3334
imp 3335 6
imp 3336 6
all 3337
imp 3338 6
imp 3339 6
all 3340
imp 3341 6
= 229 35
imp 3343 6
all 3344
imp 3345 6
+ 40 58
= 20 3347
imp 3348 6
all 3349
imp 3350 6
imp 3351 6
imp 3346 3352
imp 3353 6
imp 3276 1566
imp 3355 6
imp 3356 6
all 3357
imp 3358 6
imp 3359 6
all 3360
imp 3361 6
imp 3362 482
imp 3363 6
imp 3364 6
imp 76 3365
imp 3366 6
imp 3367 6
all 3368
imp 3369 6
imp 3370 6
all 3371
imp 3372 6
imp 55 3373
all 3374
imp 3375 6
imp 3354 3376
imp 3377 6
imp 3378 6
imp 29 3379
imp 3380 6
imp 3381 6
all 3382
imp 3383 6
imp 3384 6
all 3385
imp 3386 6
+ 0 13
+ 67 60
+ 3389 870
= 3388 3390
imp 3387 3391
imp 3342 3392
imp 3309 3393
imp 3215 3394
imp 3145 3395
all 3396
= 1663 1310
imp 3398 6
all 3399
imp 3400 6
+ 1315 320
= 20 3402
imp 3403 6
all 3404
imp 3405 6
imp 3406 6
imp 3401 3407
imp 3408 6
= 50 368
imp 3410 6
all 3411
imp 3412 6
= 229 2143
imp 3414 6
all 3415
imp 3416 6
+ 2148 58
= 20 3418
imp 3419 6
all 3420
imp 3421 6
imp 3422 6
imp 3417 3423
imp 3424 6
= 50 322
imp 3426 6
all 3427
imp 3428 6
+ 155 2
= 3430 368
imp 3431 6
all 3432
imp 3433 6
imp 3434 85
= 927 154
imp 3436 6
all 3437
imp 3438 6
= 932 2619
v n33
= 57 3441
imp 3442 6
all 3443
imp 3444 6
imp 3445 148
all 3446
all 3447
s 935
* 3449 13
s 3450
= 153 3451
imp 3452 6
all 3453
imp 3454 6
* 2 3451
+ 3456 67
= 20 3457
imp 3458 6
all 3459
imp 3460 6
imp 3461 6
imp 3455 3462
imp 3463 6
imp 3464 6
imp 3448 3465
imp 3466 6
imp 3467 6
imp 108 3468
imp 3469 6
imp 3470 6
all 3471
imp 3472 6
imp 3473 6
all 3474
imp 3475 6
imp 3476 1008
imp 3477 6
imp 3478 6
imp 3440 3479
imp 3480 6
imp 3481 6
all 3482
imp 3483 6
imp 3484 6
all 3485
imp 3486 6
imp 3487 6
all 3488
imp 3489 6
imp 3490 6
all 3491
imp 3492 6
imp 3439 3493
imp 3494 6
imp 3435 3495
imp 3496 6
imp 3497 1040
imp 3498 6
imp 3499 6
all 3500
imp 3501 6
imp 3502 1079
imp 3503 6
imp 3504 6
all 3505
imp 3506 6
imp 3507 6
all 3508
imp 3509 6
* 152 154
s 3511
= 50 3512
imp 3513 6
all 3514
imp 3515 6
* 2 3512
+ 3517 13
= 933 3518
imp 3519 6
all 3520
imp 3521 6
imp 3522 6
imp 3516 3523
imp 3524 6
imp 3525 451
imp 3526 6
imp 3527 6
imp 3510 3528
imp 3529 6
imp 3530 6
all 3531
imp 3532 6
imp 3533 6
all 3534
imp 3535 6
imp 3536 482
imp 3537 6
imp 3538 6
imp 76 3539
imp 3540 6
imp 3541 6
all 3542
imp 3543 6
imp 3544 6
all 3545
imp 3546 6
imp 3429 3547
all 3548
imp 3549 6
imp 3425 3550
imp 3551 6
imp 3552 6
imp 29 3553
imp 3554 6
imp 3555 6
all 3556
imp 3557 6
imp 3558 6
all 3559
imp 3560 6
imp 3561 482
imp 3562 6
imp 3563 6
imp 76 3564
imp 3565 6
imp 3566 6
all 3567
imp 3568 6
imp 3569 6
all 3570
imp 3571 6
imp 3413 3572
all 3573
imp 3574 6
imp 3409 3575
imp 3576 6
imp 3577 6
imp 29 3578
imp 3579 6
imp 3580 6
all 3581
imp 3582 6
imp 3583 6
all 3584
imp 3585 6
= 2286 1310
imp 3587 6
all 3588
imp 3589 6
+ 1315 574
= 20 3591
imp 3592 6
all 3593
imp 3594 6
imp 3595 6
imp 3590 3596
imp 3597 6
imp 3510 1105
imp 3599 6
imp 3600 6
all 3601
imp 3602 6
imp 3603 6
all 3604
imp 3605 6
imp 3606 482
imp 3607 6
imp 3608 6
imp 76 3609
imp 3610 6
imp 3611 6
all 3612
imp 3613 6
imp 3614 6
all 3615
imp 3616 6
imp 3429 3617
all 3618
imp 3619 6
imp 3425 3620
imp 3621 6
imp 3622 6
imp 29 3623
imp 3624 6
imp 3625 6
all 3626
imp 3627 6
imp 3628 6
all 3629
imp 3630 6
imp 3631 482
imp 3632 6
imp 3633 6
imp 76 3634
imp 3635 6
imp 3636 6
all 3637
imp 3638 6
imp 3639 6
all 3640
imp 3641 6
imp 3413 3642
all 3643
imp 3644 6
imp 3598 3645
imp 3646 6
imp 3647 6
imp 29 3648
imp 3649 6
imp 3650 6
all 3651
imp 3652 6
imp 3653 6
all 3654
imp 3655 6
= 153 1310
imp 3657 6
all 3658
imp 3659 6
+ 1315 67
= 20 3661
imp 3662 6
all 3663
imp 3664 6
imp 3665 6
imp 3660 3666
imp 3667 6
= 1879 0
imp 3669 6
all 3670
imp 3671 6
imp 3672 85
= 1271 322
imp 3674 6
all 3675
imp 3676 6
= 1276 332
imp 1926 1338
imp 3679 6
imp 3680 6
imp 3678 3681
imp 3682 6
imp 3683 6
all 3684
imp 3685 6
imp 3686 6
all 3687
imp 3688 6
imp 3689 6
all 3690
imp 3691 6
imp 3692 6
all 3693
imp 3694 6
imp 3677 3695
imp 3696 6
imp 3673 3697
imp 3698 6
imp 3699 1370
imp 3700 6
imp 3701 6
all 3702
imp 3703 6
imp 3704 2699
imp 3705 6
imp 3706 6
all 3707
imp 3708 6
imp 3709 6
all 3710
imp 3711 6
imp 3712 482
imp 3713 6
imp 3714 6
imp 76 3715
imp 3716 6
imp 3717 6
all 3718
imp 3719 6
imp 3720 6
all 3721
imp 3722 6
imp 3413 3723
all 3724
imp 3725 6
imp 3668 3726
imp 3727 6
imp 3728 6
imp 29 3729
imp 3730 6
imp 3731 6
all 3732
imp 3733 6
imp 3734 6
all 3735
imp 3736 6
imp 3704 1393
imp 3738 6
imp 3739 6
all 3740
imp 3741 6
imp 3742 6
all 3743
imp 3744 6
imp 3745 482
imp 3746 6
imp 3747 6
imp 76 3748
imp 3749 6
imp 3750 6
all 3751
imp 3752 6
imp 3753 6
all 3754
imp 3755 6
imp 3413 3756
all 3757
imp 3758 6
imp 1323 3759
imp 3760 6
imp 3761 6
imp 29 3762
imp 3763 6
imp 3764 6
all 3765
imp 3766 6
imp 3767 6
all 3768
imp 3769 6
= 229 1310
imp 3771 6
all 3772
imp 3773 6
+ 1315 58
= 20 3775
imp 3776 6
all 3777
imp 3778 6
imp 3779 6
imp 3774 3780
imp 3781 6
imp 3704 1566
imp 3783 6
imp 3784 6
all 3785
imp 3786 6
imp 3787 6
all 3788
imp 3789 6
imp 3790 482
imp 3791 6
imp 3792 6
imp 76 3793
imp 3794 6
imp 3795 6
all 3796
imp 3797 6
imp 3798 6
all 3799
imp 3800 6
imp 3413 3801
all 3802
imp 3803 6
imp 3782 3804
imp 3805 6
imp 3806 6
imp 29 3807
imp 3808 6
imp 3809 6
all 3810
imp 3811 6
imp 3812 6
all 3813
imp 3814 6
+ 4 13
+ 0 20
* 221 2
+ 3817 3818
= 3816 3819
imp 3815 3820
imp 3770 3821
imp 3737 3822
imp 3656 3823
imp 3586 3824
all 3825
all 3826
= 2121 371
imp 3828 6
all 3829
imp 3830 6
+ 376 32
= 20 3832
imp 3833 6
all 3834
imp 3835 6
imp 3836 6
imp 3831 3837
imp 3838 6
= 50 697
imp 3840 6
all 3841
imp 3842 6
= 229 596
imp 3844 6
all 3845
imp 3846 6
+ 601 58
= 20 3848
imp 3849 6
all 3850
imp 3851 6
imp 3852 6
imp 3847 3853
imp 3854 6
= 50 77
imp 3856 6
all 3857
imp 3858 6
s 933
+ 3860 2
= 3861 368
imp 3862 6
all 3863
imp 3864 6
imp 3865 85
= 927 933
imp 3867 6
all 3868
imp 3869 6
= 932 943
v n34
= 57 3872
imp 3873 6
all 3874
imp 3875 6
imp 3876 148
all 3877
all 3878
s 3000
* 3880 13
s 3881
= 153 3882
imp 3883 6
all 3884
imp 3885 6
* 2 3882
+ 3887 67
= 20 3888
imp 3889 6
all 3890
imp 3891 6
imp 3892 6
imp 3886 3893
imp 3894 6
imp 3895 6
imp 3879 3896
imp 3897 6
imp 3898 6
imp 108 3899
imp 3900 6
imp 3901 6
all 3902
imp 3903 6
imp 3904 6
all 3905
imp 3906 6
imp 3907 1008
imp 3908 6
imp 3909 6
imp 3871 3910
imp 3911 6
imp 3912 6
all 3913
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
imp 3870 3924
imp 3925 6
imp 3866 3926
imp 3927 6
imp 3928 1040
imp 3929 6
imp 3930 6
all 3931
imp 3932 6
imp 3933 1079
imp 3934 6
imp 3935 6
all 3936
imp 3937 6
imp 3938 6
all 3939
imp 3940 6
* 152 933
s 3942
= 50 3943
imp 3944 6
all 3945
imp 3946 6
* 2 3943
+ 3948 13
= 109 3949
imp 3950 6
all 3951
imp 3952 6
imp 3953 6
imp 3947 3954
imp 3955 6
imp 3956 451
imp 3957 6
imp 3958 6
imp 3941 3959
imp 3960 6
imp 3961 6
all 3962
imp 3963 6
imp 3964 6
all 3965
imp 3966 6
imp 3967 482
imp 3968 6
imp 3969 6
imp 76 3970
imp 3971 6
imp 3972 6
all 3973
imp 3974 6
imp 3975 6
all 3976
imp 3977 6
imp 3859 3978
all 3979
imp 3980 6
imp 3855 3981
imp 3982 6
imp 3983 6
imp 29 3984
imp 3985 6
imp 3986 6
all 3987
imp 3988 6
imp 3989 6
all 3990
imp 3991 6
imp 3992 482
imp 3993 6
imp 3994 6
imp 76 3995
imp 3996 6
imp 3997 6
all 3998
imp 3999 6
imp 4000 6
all 4001
imp 4002 6
imp 3843 4003
all 4004
imp 4005 6
imp 3839 4006
imp 4007 6
imp 4008 6
imp 29 4009
imp 4010 6
imp 4011 6
all 4012
imp 4013 6
imp 4014 6
all 4015
imp 4016 6
= 3 371
imp 4018 6
all 4019
imp 4020 6
+ 376 0
= 20 4022
imp 4023 6
all 4024
imp 4025 6
imp 4026 6
imp 4021 4027
imp 4028 6
imp 3941 3087
imp 4030 6
imp 4031 6
all 4032
imp 4033 6
imp 4034 6
all 4035
imp 4036 6
imp 4037 482
imp 4038 6
imp 4039 6
imp 76 4040
imp 4041 6
imp 4042 6
all 4043
imp 4044 6
imp 4045 6
all 4046
imp 4047 6
imp 3859 4048
all 4049
imp 4050 6
imp 3855 4051
imp 4052 6
imp 4053 6
imp 29 4054
imp 4055 6
imp 4056 6
all 4057
imp 4058 6
imp 4059 6
all 4060
imp 4061 6
imp 4062 482
imp 4063 6
imp 4064 6
imp 76 4065
imp 4066 6
imp 4067 6
all 4068
imp 4069 6
imp 4070 6
all 4071
imp 4072 6
imp 3843 4073
all 4074
imp 4075 6
imp 4029 4076
imp 4077 6
imp 4078 6
imp 29 4079
imp 4080 6
imp 4081 6
all 4082
imp 4083 6
imp 4084 6
all 4085
imp 4086 6
= 153 371
imp 4088 6
all 4089
imp 4090 6
+ 376 67
= 20 4092
imp 4093 6
all 4094
imp 4095 6
imp 4096 6
imp 4091 4097
imp 4098 6
= 79 0
imp 4100 6
all 4101
imp 4102 6
imp 4103 85
= 1271 77
imp 4105 6
all 4106
imp 4107 6
= 1276 93
imp 182 1338
imp 4110 6
imp 4111 6
imp 4109 4112
imp 4113 6
imp 4114 6
all 4115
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
imp 4108 4126
imp 4127 6
imp 4104 4128
imp 4129 6
imp 4130 1370
imp 4131 6
imp 4132 6
all 4133
imp 4134 6
imp 4135 1193
imp 4136 6
imp 4137 6
all 4138
imp 4139 6
imp 4140 6
all 4141
imp 4142 6
imp 4143 482
imp 4144 6
imp 4145 6
imp 76 4146
imp 4147 6
imp 4148 6
all 4149
imp 4150 6
imp 4151 6
all 4152
imp 4153 6
imp 3843 4154
all 4155
imp 4156 6
imp 4099 4157
imp 4158 6
imp 4159 6
imp 29 4160
imp 4161 6
imp 4162 6
all 4163
imp 4164 6
imp 4165 6
all 4166
imp 4167 6
imp 4135 454
imp 4169 6
imp 4170 6
all 4171
imp 4172 6
imp 4173 6
all 4174
imp 4175 6
imp 4176 482
imp 4177 6
imp 4178 6
imp 76 4179
imp 4180 6
imp 4181 6
all 4182
imp 4183 6
imp 4184 6
all 4185
imp 4186 6
imp 3843 4187
all 4188
imp 4189 6
imp 384 4190
imp 4191 6
imp 4192 6
imp 29 4193
imp 4194 6
imp 4195 6
all 4196
imp 4197 6
imp 4198 6
all 4199
imp 4200 6
= 229 371
imp 4202 6
all 4203
imp 4204 6
+ 376 58
= 20 4206
imp 4207 6
all 4208
imp 4209 6
imp 4210 6
imp 4205 4211
imp 4212 6
imp 4135 1566
imp 4214 6
imp 4215 6
all 4216
imp 4217 6
imp 4218 6
all 4219
imp 4220 6
imp 4221 482
imp 4222 6
imp 4223 6
imp 76 4224
imp 4225 6
imp 4226 6
all 4227
imp 4228 6
imp 4229 6
all 4230
imp 4231 6
imp 3843 4232
all 4233
imp 4234 6
imp 4213 4235
imp 4236 6
imp 4237 6
imp 29 4238
imp 4239 6
imp 4240 6
all 4241
imp 4242 6
imp 4243 6
all 4244
imp 4245 6
+ 221 13
* 574 2
+ 869 4248
= 4247 4249
imp 4246 4250
imp 4201 4251
imp 4168 4252
imp 4087 4253
imp 4017 4254
all 4255
all 4256
all 4257
= 31 773
imp 4259 6
all 4260
imp 4261 6
+ 778 4
= 20 4263
imp 4264 6
all 4265
imp 4266 6
imp 4267 6
imp 4262 4268
imp 4269 6
= 229 980
imp 4271 6
all 4272
imp 4273 6
+ 985 58
= 20 4275
imp 4276 6
all 4277
imp 4278 6
imp 4279 6
imp 4274 4280
imp 4281 6
= 50 440
imp 4283 6
all 4284
imp 4285 6
s 109
+ 4287 2
= 4288 368
imp 4289 6
all 4290
imp 4291 6
imp 4292 85
= 927 109
imp 4294 6
all 4295
imp 4296 6
= 932 2611
v n35
= 57 4299
imp 4300 6
all 4301
imp 4302 6
imp 4303 148
all 4304
all 4305
s 3441
* 4307 13
s 4308
= 153 4309
imp 4310 6
all 4311
imp 4312 6
* 2 4309
+ 4314 67
= 20 4315
imp 4316 6
all 4317
imp 4318 6
imp 4319 6
imp 4313 4320
imp 4321 6
imp 4322 6
imp 4306 4323
imp 4324 6
imp 4325 6
imp 108 4326
imp 4327 6
imp 4328 6
all 4329
imp 4330 6
imp 4331 6
all 4332
imp 4333 6
imp 4334 1008
imp 4335 6
imp 4336 6
imp 4298 4337
imp 4338 6
imp 4339 6
all 4340
imp 4341 6
imp 4342 6
all 4343
imp 4344 6
imp 4345 6
all 4346
imp 4347 6
imp 4348 6
all 4349
imp 4350 6
imp 4297 4351
imp 4352 6
imp 4293 4353
imp 4354 6
imp 4355 1040
imp 4356 6
imp 4357 6
all 4358
imp 4359 6
imp 4360 1079
imp 4361 6
imp 4362 6
all 4363
imp 4364 6
imp 4365 6
all 4366
imp 4367 6
* 152 109
s 4369
= 50 4370
imp 4371 6
all 4372
imp 4373 6
* 2 4370
+ 4375 13
= 2619 4376
imp 4377 6
all 4378
imp 4379 6
imp 4380 6
imp 4374 4381
imp 4382 6
imp 4383 451
imp 4384 6
imp 4385 6
imp 4368 4386
imp 4387 6
imp 4388 6
all 4389
imp 4390 6
imp 4391 6
all 4392
imp 4393 6
imp 4394 482
imp 4395 6
imp 4396 6
imp 76 4397
imp 4398 6
imp 4399 6
all 4400
imp 4401 6
imp 4402 6
all 4403
imp 4404 6
imp 4286 4405
all 4406
imp 4407 6
imp 4282 4408
imp 4409 6
imp 4410 6
imp 29 4411
imp 4412 6
imp 4413 6
all 4414
imp 4415 6
imp 4416 6
all 4417
imp 4418 6
imp 4419 482
imp 4420 6
imp 4421 6
imp 76 4422
imp 4423 6
imp 4424 6
all 4425
imp 4426 6
imp 4427 6
all 4428
imp 4429 6
imp 2599 4430
all 4431
imp 4432 6
imp 4270 4433
imp 4434 6
imp 4435 6
imp 29 4436
imp 4437 6
imp 4438 6
all 4439
imp 4440 6
imp 4441 6
all 4442
imp 4443 6
= 3 773
imp 4445 6
all 4446
imp 4447 6
+ 778 0
= 20 4449
imp 4450 6
all 4451
imp 4452 6
imp 4453 6
imp 4448 4454
imp 4455 6
imp 4368 3528
imp 4457 6
imp 4458 6
all 4459
imp 4460 6
imp 4461 6
all 4462
imp 4463 6
imp 4464 482
imp 4465 6
imp 4466 6
imp 76 4467
imp 4468 6
imp 4469 6
all 4470
imp 4471 6
imp 4472 6
all 4473
imp 4474 6
imp 4286 4475
all 4476
imp 4477 6
imp 4282 4478
imp 4479 6
imp 4480 6
imp 29 4481
imp 4482 6
imp 4483 6
all 4484
imp 4485 6
imp 4486 6
all 4487
imp 4488 6
imp 4489 482
imp 4490 6
imp 4491 6
imp 76 4492
imp 4493 6
imp 4494 6
all 4495
imp 4496 6
imp 4497 6
all 4498
imp 4499 6
imp 2599 4500
all 4501
imp 4502 6
imp 4456 4503
imp 4504 6
imp 4505 6
imp 29 4506
imp 4507 6
imp 4508 6
all 4509
imp 4510 6
imp 4511 6
all 4512
imp 4513 6
s 440
+ 4515 2
= 4516 0
imp 4517 6
all 4518
imp 4519 6
imp 4520 85
= 1271 440
imp 4522 6
all 4523
imp 4524 6
= 1276 324
= 57 2619
imp 4527 6
all 4528
imp 4529 6
imp 4530 148
all 4531
all 4532
* 3860 13
s 4534
= 153 4535
imp 4536 6
all 4537
imp 4538 6
* 2 4535
+ 4540 67
= 20 4541
imp 4542 6
all 4543
imp 4544 6
imp 4545 6
imp 4539 4546
imp 4547 6
imp 4548 6
imp 4533 4549
imp 4550 6
imp 4551 6
imp 108 4552
imp 4553 6
imp 4554 6
all 4555
imp 4556 6
imp 4557 6
all 4558
imp 4559 6
imp 4560 1338
imp 4561 6
imp 4562 6
imp 4526 4563
imp 4564 6
imp 4565 6
all 4566
imp 4567 6
imp 4568 6
all 4569
imp 4570 6
imp 4571 6
all 4572
imp 4573 6
imp 4574 6
all 4575
imp 4576 6
imp 4525 4577
imp 4578 6
imp 4521 4579
imp 4580 6
imp 4581 1370
imp 4582 6
imp 4583 6
all 4584
imp 4585 6
imp 4586 2787
imp 4587 6
imp 4588 6
all 4589
imp 4590 6
imp 4591 6
all 4592
imp 4593 6
imp 4594 482
imp 4595 6
imp 4596 6
imp 76 4597
imp 4598 6
imp 4599 6
all 4600
imp 4601 6
imp 4602 6
all 4603
imp 4604 6
imp 2599 4605
all 4606
imp 4607 6
imp 786 4608
imp 4609 6
imp 4610 6
imp 29 4611
imp 4612 6
imp 4613 6
all 4614
imp 4615 6
imp 4616 6
all 4617
imp 4618 6
= 192 773
imp 4620 6
all 4621
imp 4622 6
+ 778 60
= 20 4624
imp 4625 6
all 4626
imp 4627 6
imp 4628 6
imp 4623 4629
imp 4630 6
imp 4586 2699
imp 4632 6
imp 4633 6
all 4634
imp 4635 6
imp 4636 6
all 4637
imp 4638 6
imp 4639 482
imp 4640 6
imp 4641 6
imp 76 4642
imp 4643 6
imp 4644 6
all 4645
imp 4646 6
imp 4647 6
all 4648
imp 4649 6
imp 2599 4650
all 4651
imp 4652 6
imp 4631 4653
imp 4654 6
imp 4655 6
imp 29 4656
imp 4657 6
imp 4658 6
all 4659
imp 4660 6
imp 4661 6
all 4662
imp 4663 6
imp 4586 1566
imp 4665 6
imp 4666 6
all 4667
imp 4668 6
imp 4669 6
all 4670
imp 4671 6
imp 4672 482
imp 4673 6
imp 4674 6
imp 76 4675
imp 4676 6
imp 4677 6
all 4678
imp 4679 6
imp 4680 6
all 4681
imp 4682 6
imp 2599 4683
all 4684
imp 4685 6
imp 2595 4686
imp 4687 6
imp 4688 6
imp 29 4689
imp 4690 6
imp 4691 6
all 4692
imp 4693 6
imp 4694 6
all 4695
imp 4696 6
* 320 2
+ 869 4698
= 868 4699
imp 4697 4700
imp 4664 4701
imp 4619 4702
imp 4514 4703
imp 4444 4704
all 4705
all 4706
all 4707
all 4708
= 3 368
imp 4710 6
all 4711
imp 4712 6
= 31 630
imp 4714 6
all 4715
imp 4716 6
+ 635 4
= 20 4718
imp 4719 6
all 4720
imp 4721 6
imp 4722 6
imp 4717 4723
imp 4724 6
= 921 80
imp 4726 6
all 4727
imp 4728 6
imp 4729 85
= 87 324
imp 4731 6
all 4732
imp 4733 6
= 92 933
imp 971 266
imp 4736 6
imp 4737 6
imp 4735 4738
imp 4739 6
imp 4740 6
all 4741
imp 4742 6
imp 4743 6
all 4744
imp 4745 6
imp 4746 6
all 4747
imp 4748 6
imp 4749 6
all 4750
imp 4751 6
imp 4734 4752
imp 4753 6
imp 4730 4754
imp 4755 6
imp 4756 301
imp 4757 6
imp 4758 6
all 4759
imp 4760 6
imp 4761 425
imp 4762 6
imp 4763 6
all 4764
imp 4765 6
imp 4766 6
all 4767
imp 4768 6
imp 4769 1105
imp 4770 6
imp 4771 6
all 4772
imp 4773 6
imp 4774 6
all 4775
imp 4776 6
imp 4777 482
imp 4778 6
imp 4779 6
imp 76 4780
imp 4781 6
imp 4782 6
all 4783
imp 4784 6
imp 4785 6
all 4786
imp 4787 6
imp 919 4788
all 4789
imp 4790 6
imp 4725 4791
imp 4792 6
imp 4793 6
imp 29 4794
imp 4795 6
imp 4796 6
all 4797
imp 4798 6
imp 4799 6
all 4800
imp 4801 6
= 3 630
imp 4803 6
all 4804
imp 4805 6
+ 635 0
= 20 4807
imp 4808 6
all 4809
imp 4810 6
imp 4811 6
imp 4806 4812
imp 4813 6
imp 4769 1193
imp 4815 6
imp 4816 6
all 4817
imp 4818 6
imp 4819 6
all 4820
imp 4821 6
imp 4822 482
imp 4823 6
imp 4824 6
imp 76 4825
imp 4826 6
imp 4827 6
all 4828
imp 4829 6
imp 4830 6
all 4831
imp 4832 6
imp 919 4833
all 4834
imp 4835 6
imp 4814 4836
imp 4837 6
imp 4838 6
imp 29 4839
imp 4840 6
imp 4841 6
all 4842
imp 4843 6
imp 4844 6
all 4845
imp 4846 6
= 1265 574
imp 4848 6
all 4849
imp 4850 6
imp 4851 85
= 580 80
imp 4853 6
all 4854
imp 4855 6
= 585 77
imp 1301 658
imp 4858 6
imp 4859 6
imp 4857 4860
imp 4861 6
imp 4862 6
all 4863
imp 4864 6
imp 4865 6
all 4866
imp 4867 6
imp 4868 6
all 4869
imp 4870 6
imp 4871 6
all 4872
imp 4873 6
imp 4856 4874
imp 4875 6
imp 4852 4876
imp 4877 6
imp 4878 690
imp 4879 6
imp 4880 6
all 4881
imp 4882 6
* 696 322
s 4884
= 50 4885
imp 4886 6
all 4887
imp 4888 6
* 2 4885
+ 4890 13
= 77 4891
imp 4892 6
all 4893
imp 4894 6
imp 4895 6
imp 4889 4896
imp 4897 6
imp 4898 714
imp 4899 6
imp 4900 6
imp 4883 4901
imp 4902 6
imp 4903 6
all 4904
imp 4905 6
imp 4906 6
all 4907
imp 4908 6
* 696 80
s 4910
= 50 4911
imp 4912 6
all 4913
imp 4914 6
* 2 4911
+ 4916 13
= 520 4917
imp 4918 6
all 4919
imp 4920 6
imp 4921 6
imp 4915 4922
imp 4923 6
imp 4924 422
imp 4925 6
imp 4926 6
imp 4883 4927
imp 4928 6
imp 4929 6
all 4930
imp 4931 6
imp 4932 6
all 4933
imp 4934 6
imp 4883 859
imp 4936 6
imp 4937 6
all 4938
imp 4939 6
imp 4940 6
all 4941
imp 4942 6
* 32 2
+ 869 4944
= 868 4945
imp 4943 4946
imp 4935 4947
imp 4909 4948
imp 4847 4949
imp 4802 4950
imp 4713 4951
all 4952
all 4953
all 4954
all 4955
all 4956
all 4957
= 31 1684
imp 4959 6
all 4960
imp 4961 6
+ 1689 4
= 20 4963
imp 4964 6
all 4965
imp 4966 6
imp 4967 6
imp 4962 4968
imp 4969 6
= 2989 80
imp 4971 6
all 4972
imp 4973 6
imp 4974 85
= 87 183
imp 4976 6
all 4977
imp 4978 6
= 92 109
imp 3035 266
imp 4981 6
imp 4982 6
imp 4980 4983
imp 4984 6
imp 4985 6
all 4986
imp 4987 6
imp 4988 6
all 4989
imp 4990 6
imp 4991 6
all 4992
imp 4993 6
imp 4994 6
all 4995
imp 4996 6
imp 4979 4997
imp 4998 6
imp 4975 4999
imp 5000 6
imp 5001 301
imp 5002 6
imp 5003 6
all 5004
imp 5005 6
imp 5006 425
imp 5007 6
imp 5008 6
all 5009
imp 5010 6
imp 5011 6
all 5012
imp 5013 6
imp 5014 3087
imp 5015 6
imp 5016 6
all 5017
imp 5018 6
imp 5019 6
all 5020
imp 5021 6
imp 5022 482
imp 5023 6
imp 5024 6
imp 76 5025
imp 5026 6
imp 5027 6
all 5028
imp 5029 6
imp 5030 6
all 5031
imp 5032 6
imp 2988 5033
all 5034
imp 5035 6
imp 4970 5036
imp 5037 6
imp 5038 6
imp 29 5039
imp 5040 6
imp 5041 6
all 5042
imp 5043 6
imp 5044 6
all 5045
imp 5046 6
= 3 1684
imp 5048 6
all 5049
imp 5050 6
+ 1689 0
= 20 5052
imp 5053 6
all 5054
imp 5055 6
imp 5056 6
imp 5051 5057
imp 5058 6
imp 5014 2787
imp 5060 6
imp 5061 6
all 5062
imp 5063 6
imp 5064 6
all 5065
imp 5066 6
imp 5067 482
imp 5068 6
imp 5069 6
imp 76 5070
imp 5071 6
imp 5072 6
all 5073
imp 5074 6
imp 5075 6
all 5076
imp 5077 6
imp 2988 5078
all 5079
imp 5080 6
imp 5059 5081
imp 5082 6
imp 5083 6
imp 29 5084
imp 5085 6
imp 5086 6
all 5087
imp 5088 6
imp 5089 6
all 5090
imp 5091 6
= 3216 574
imp 5093 6
all 5094
imp 5095 6
imp 5096 85
= 580 520
imp 5098 6
all 5099
imp 5100 6
= 585 440
imp 3250 658
imp 5103 6
imp 5104 6
imp 5102 5105
imp 5106 6
imp 5107 6
all 5108
imp 5109 6
imp 5110 6
all 5111
imp 5112 6
imp 5113 6
all 5114
imp 5115 6
imp 5116 6
all 5117
imp 5118 6
imp 5101 5119
imp 5120 6
imp 5097 5121
imp 5122 6
imp 5123 690
imp 5124 6
imp 5125 6
all 5126
imp 5127 6
* 696 77
s 5129
= 50 5130
imp 5131 6
all 5132
imp 5133 6
* 2 5130
+ 5135 13
= 440 5136
imp 5137 6
all 5138
imp 5139 6
imp 5140 6
imp 5134 5141
imp 5142 6
imp 5143 714
imp 5144 6
imp 5145 6
imp 5128 5146
imp 5147 6
imp 5148 6
all 5149
imp 5150 6
imp 5151 6
all 5152
imp 5153 6
* 696 520
s 5155
= 50 5156
imp 5157 6
all 5158
imp 5159 6
* 2 5156
+ 5161 13
= 322 5162
imp 5163 6
all 5164
imp 5165 6
imp 5166 6
imp 5160 5167
imp 5168 6
imp 5169 422
imp 5170 6
imp 5171 6
imp 5128 5172
imp 5173 6
imp 5174 6
all 5175
imp 5176 6
imp 5177 6
all 5178
imp 5179 6
imp 5128 859
imp 5181 6
imp 5182 6
all 5183
imp 5184 6
imp 5185 6
all 5186
imp 5187 6
* 51 2
+ 869 5189
= 868 5190
imp 5188 5191
imp 5180 5192
imp 5154 5193
imp 5092 5194
imp 5047 5195
imp 9 5196
all 5197
all 5198
all 5199
all 5200
all 5201
all 5202
* 4515 13
s 5204
= 229 5205
imp 5206 6
all 5207
imp 5208 6
* 2 5205
+ 5210 58
= 20 5211
imp 5212 6
all 5213
imp 5214 6
imp 5215 6
imp 5209 5216
imp 5217 6
= 50 332
imp 5219 6
all 5220
imp 5221 6
+ 2620 2
= 5223 368
imp 5224 6
all 5225
imp 5226 6
imp 5227 85
= 927 2619
imp 5229 6
all 5230
imp 5231 6
= 932 935
v n36
= 57 5234
imp 5235 6
all 5236
imp 5237 6
imp 5238 148
all 5239
all 5240
s 3872
* 5242 13
s 5243
= 153 5244
imp 5245 6
all 5246
imp 5247 6
* 2 5244
+ 5249 67
= 20 5250
imp 5251 6
all 5252
imp 5253 6
imp 5254 6
imp 5248 5255
imp 5256 6
imp 5257 6
imp 5241 5258
imp 5259 6
imp 5260 6
imp 108 5261
imp 5262 6
imp 5263 6
all 5264
imp 5265 6
imp 5266 6
all 5267
imp 5268 6
imp 5269 1008
imp 5270 6
imp 5271 6
imp 5233 5272
imp 5273 6
imp 5274 6
all 5275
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
imp 5232 5286
imp 5287 6
imp 5228 5288
imp 5289 6
imp 5290 1040
imp 5291 6
imp 5292 6
all 5293
imp 5294 6
imp 5295 1079
imp 5296 6
imp 5297 6
all 5298
imp 5299 6
imp 5300 6
all 5301
imp 5302 6
* 152 2619
s 5304
= 50 5305
imp 5306 6
all 5307
imp 5308 6
* 2 5305
+ 5310 13
= 943 5311
imp 5312 6
all 5313
imp 5314 6
imp 5315 6
imp 5309 5316
imp 5317 6
imp 5318 451
imp 5319 6
imp 5320 6
imp 5303 5321
imp 5322 6
imp 5323 6
all 5324
imp 5325 6
imp 5326 6
all 5327
imp 5328 6
imp 5329 482
imp 5330 6
imp 5331 6
imp 76 5332
imp 5333 6
imp 5334 6
all 5335
imp 5336 6
imp 5337 6
all 5338
imp 5339 6
imp 5222 5340
all 5341
imp 5342 6
imp 5218 5343
imp 5344 6
imp 5345 6
imp 29 5346
imp 5347 6
imp 5348 6
all 5349
imp 5350 6
imp 5351 6
all 5352
imp 5353 6
imp 5354 482
imp 5355 6
imp 5356 6
imp 76 5357
imp 5358 6
imp 5359 6
all 5360
imp 5361 6
imp 5362 6
all 5363
imp 5364 6
imp 903 5365
all 5366
imp 5367 6
imp 899 5368
imp 5369 6
imp 5370 6
imp 29 5371
imp 5372 6
imp 5373 6
all 5374
imp 5375 6
imp 5376 6
all 5377
imp 5378 6
imp 5303 3959
imp 5380 6
imp 5381 6
all 5382
imp 5383 6
imp 5384 6
all 5385
imp 5386 6
imp 5387 482
imp 5388 6
imp 5389 6
imp 76 5390
imp 5391 6
imp 5392 6
all 5393
imp 5394 6
imp 5395 6
all 5396
imp 5397 6
imp 5222 5398
all 5399
imp 5400 6
imp 5218 5401
imp 5402 6
imp 5403 6
imp 29 5404
imp 5405 6
imp 5406 6
all 5407
imp 5408 6
imp 5409 6
all 5410
imp 5411 6
imp 5412 482
imp 5413 6
imp 5414 6
imp 76 5415
imp 5416 6
imp 5417 6
all 5418
imp 5419 6
imp 5420 6
all 5421
imp 5422 6
imp 903 5423
all 5424
imp 5425 6
imp 1175 5426
imp 5427 6
imp 5428 6
imp 29 5429
imp 5430 6
imp 5431 6
all 5432
imp 5433 6
imp 5434 6
all 5435
imp 5436 6
+ 333 2
= 5438 0
imp 5439 6
all 5440
imp 5441 6
imp 5442 85
= 1271 332
imp 5444 6
all 5445
imp 5446 6
= 1276 183
= 57 943
imp 5449 6
all 5450
imp 5451 6
imp 5452 148
all 5453
all 5454
* 4287 13
s 5456
= 153 5457
imp 5458 6
all 5459
imp 5460 6
* 2 5457
+ 5462 67
= 20 5463
imp 5464 6
all 5465
imp 5466 6
imp 5467 6
imp 5461 5468
imp 5469 6
imp 5470 6
imp 5455 5471
imp 5472 6
imp 5473 6
imp 108 5474
imp 5475 6
imp 5476 6
all 5477
imp 5478 6
imp 5479 6
all 5480
imp 5481 6
imp 5482 1338
imp 5483 6
imp 5484 6
imp 5448 5485
imp 5486 6
imp 5487 6
all 5488
imp 5489 6
imp 5490 6
all 5491
imp 5492 6
imp 5493 6
all 5494
imp 5495 6
imp 5496 6
all 5497
imp 5498 6
imp 5447 5499
imp 5500 6
imp 5443 5501
imp 5502 6
imp 5503 1370
imp 5504 6
imp 5505 6
all 5506
imp 5507 6
imp 5508 1105
imp 5509 6
imp 5510 6
all 5511
imp 5512 6
imp 5513 6
all 5514
imp 5515 6
imp 5516 482
imp 5517 6
imp 5518 6
imp 76 5519
imp 5520 6
imp 5521 6
all 5522
imp 5523 6
imp 5524 6
all 5525
imp 5526 6
imp 903 5527
all 5528
imp 5529 6
imp 1263 5530
imp 5531 6
imp 5532 6
imp 29 5533
imp 5534 6
imp 5535 6
all 5536
imp 5537 6
imp 5538 6
all 5539
imp 5540 6
imp 5508 1193
imp 5542 6
imp 5543 6
all 5544
imp 5545 6
imp 5546 6
all 5547
imp 5548 6
imp 5549 482
imp 5550 6
imp 5551 6
imp 76 5552
imp 5553 6
imp 5554 6
all 5555
imp 5556 6
imp 5557 6
all 5558
imp 5559 6
imp 903 5560
all 5561
imp 5562 6
imp 1438 5563
imp 5564 6
imp 5565 6
imp 29 5566
imp 5567 6
imp 5568 6
all 5569
imp 5570 6
imp 5571 6
all 5572
imp 5573 6
imp 5508 1566
imp 5575 6
imp 5576 6
all 5577
imp 5578 6
imp 5579 6
all 5580
imp 5581 6
imp 5582 482
imp 5583 6
imp 5584 6
imp 76 5585
imp 5586 6
imp 5587 6
all 5588
imp 5589 6
imp 5590 6
all 5591
imp 5592 6
imp 903 5593
all 5594
imp 5595 6
imp 1501 5596
imp 5597 6
imp 5598 6
imp 29 5599
imp 5600 6
imp 5601 6
all 5602
imp 5603 6
imp 5604 6
all 5605
imp 5606 6
imp 5607 4946
imp 5574 5608
imp 5541 5609
imp 5437 5610
imp 5379 5611
all 5612
all 5613
all 5614
all 5615
all 5616
imp 5203 5617
= 31 2143
imp 5619 6
all 5620
imp 5621 6
+ 2148 4
= 20 5623
imp 5624 6
all 5625
imp 5626 6
imp 5627 6
imp 5622 5628
imp 5629 6
= 3430 80
imp 5631 6
all 5632
imp 5633 6
imp 5634 85
= 87 154
imp 5636 6
all 5637
imp 5638 6
= 92 2619
imp 3476 266
imp 5641 6
imp 5642 6
imp 5640 5643
imp 5644 6
imp 5645 6
all 5646
imp 5647 6
imp 5648 6
all 5649
imp 5650 6
imp 5651 6
all 5652
imp 5653 6
imp 5654 6
all 5655
imp 5656 6
imp 5639 5657
imp 5658 6
imp 5635 5659
imp 5660 6
imp 5661 301
imp 5662 6
imp 5663 6
all 5664
imp 5665 6
imp 5666 425
imp 5667 6
imp 5668 6
all 5669
imp 5670 6
imp 5671 6
all 5672
imp 5673 6
imp 5674 3528
imp 5675 6
imp 5676 6
all 5677
imp 5678 6
imp 5679 6
all 5680
imp 5681 6
imp 5682 482
imp 5683 6
imp 5684 6
imp 76 5685
imp 5686 6
imp 5687 6
all 5688
imp 5689 6
imp 5690 6
all 5691
imp 5692 6
imp 3429 5693
all 5694
imp 5695 6
imp 5630 5696
imp 5697 6
imp 5698 6
imp 29 5699
imp 5700 6
imp 5701 6
all 5702
imp 5703 6
imp 5704 6
all 5705
imp 5706 6
= 3 2143
imp 5708 6
all 5709
imp 5710 6
+ 2148 0
= 20 5712
imp 5713 6
all 5714
imp 5715 6
imp 5716 6
imp 5711 5717
imp 5718 6
imp 5674 1105
imp 5720 6
imp 5721 6
all 5722
imp 5723 6
imp 5724 6
all 5725
imp 5726 6
imp 5727 482
imp 5728 6
imp 5729 6
imp 76 5730
imp 5731 6
imp 5732 6
all 5733
imp 5734 6
imp 5735 6
all 5736
imp 5737 6
imp 3429 5738
all 5739
imp 5740 6
imp 5719 5741
imp 5742 6
imp 5743 6
imp 29 5744
imp 5745 6
imp 5746 6
all 5747
imp 5748 6
imp 5749 6
all 5750
imp 5751 6
= 1879 574
imp 5753 6
all 5754
imp 5755 6
imp 5756 85
= 580 322
imp 5758 6
all 5759
imp 5760 6
= 585 332
imp 1926 658
imp 5763 6
imp 5764 6
imp 5762 5765
imp 5766 6
imp 5767 6
all 5768
imp 5769 6
imp 5770 6
all 5771
imp 5772 6
imp 5773 6
all 5774
imp 5775 6
imp 5776 6
all 5777
imp 5778 6
imp 5761 5779
imp 5780 6
imp 5757 5781
imp 5782 6
imp 5783 690
imp 5784 6
imp 5785 6
all 5786
imp 5787 6
* 696 440
s 5789
= 50 5790
imp 5791 6
all 5792
imp 5793 6
* 2 5790
+ 5795 13
= 332 5796
imp 5797 6
all 5798
imp 5799 6
imp 5800 6
imp 5794 5801
imp 5802 6
imp 5803 714
imp 5804 6
imp 5805 6
imp 5788 5806
imp 5807 6
imp 5808 6
all 5809
imp 5810 6
imp 5811 6
all 5812
imp 5813 6
imp 4898 422
imp 5815 6
imp 5816 6
imp 5788 5817
imp 5818 6
imp 5819 6
all 5820
imp 5821 6
imp 5822 6
all 5823
imp 5824 6
imp 5788 859
imp 5826 6
imp 5827 6
all 5828
imp 5829 6
imp 5830 6
all 5831
imp 5832 6
imp 5833 872
imp 5825 5834
imp 5814 5835
imp 5752 5836
imp 5707 5837
imp 9 5838
all 5839
all 5840
all 5841
all 5842
all 5843
all 5844
= 229 335
imp 5846 6
all 5847
imp 5848 6
+ 340 58
= 20 5850
imp 5851 6
all 5852
imp 5853 6
imp 5854 6
imp 5849 5855
imp 5856 6
= 50 93
imp 5858 6
all 5859
imp 5860 6
+ 944 2
= 5862 368
imp 5863 6
all 5864
imp 5865 6
imp 5866 85
= 927 943
imp 5868 6
all 5869
imp 5870 6
= 932 3000
v n37
= 57 5873
imp 5874 6
all 5875
imp 5876 6
imp 5877 148
all 5878
all 5879
s 4299
* 5881 13
s 5882
= 153 5883
imp 5884 6
all 5885
imp 5886 6
* 2 5883
+ 5888 67
= 20 5889
imp 5890 6
all 5891
imp 5892 6
imp 5893 6
imp 5887 5894
imp 5895 6
imp 5896 6
imp 5880 5897
imp 5898 6
imp 5899 6
imp 108 5900
imp 5901 6
imp 5902 6
all 5903
imp 5904 6
imp 5905 6
all 5906
imp 5907 6
imp 5908 1008
imp 5909 6
imp 5910 6
imp 5872 5911
imp 5912 6
imp 5913 6
all 5914
imp 5915 6
imp 5916 6
all 5917
imp 5918 6
imp 5919 6
all 5920
imp 5921 6
imp 5922 6
all 5923
imp 5924 6
imp 5871 5925
imp 5926 6
imp 5867 5927
imp 5928 6
imp 5929 1040
imp 5930 6
imp 5931 6
all 5932
imp 5933 6
imp 5934 1079
imp 5935 6
imp 5936 6
all 5937
imp 5938 6
imp 5939 6
all 5940
imp 5941 6
* 152 943
s 5943
= 50 5944
imp 5945 6
all 5946
imp 5947 6
* 2 5944
+ 5949 13
= 2611 5950
imp 5951 6
all 5952
imp 5953 6
imp 5954 6
imp 5948 5955
imp 5956 6
imp 5957 451
imp 5958 6
imp 5959 6
imp 5942 5960
imp 5961 6
imp 5962 6
all 5963
imp 5964 6
imp 5965 6
all 5966
imp 5967 6
imp 5968 482
imp 5969 6
imp 5970 6
imp 76 5971
imp 5972 6
imp 5973 6
all 5974
imp 5975 6
imp 5976 6
all 5977
imp 5978 6
imp 5861 5979
all 5980
imp 5981 6
imp 5857 5982
imp 5983 6
imp 5984 6
imp 29 5985
imp 5986 6
imp 5987 6
all 5988
imp 5989 6
imp 5990 6
all 5991
imp 5992 6
imp 5993 482
imp 5994 6
imp 5995 6
imp 76 5996
imp 5997 6
imp 5998 6
all 5999
imp 6000 6
imp 6001 6
all 6002
imp 6003 6
imp 903 6004
all 6005
imp 6006 6
imp 899 6007
imp 6008 6
imp 6009 6
imp 29 6010
imp 6011 6
imp 6012 6
all 6013
imp 6014 6
imp 6015 6
all 6016
imp 6017 6
imp 5942 4386
imp 6019 6
imp 6020 6
all 6021
imp 6022 6
imp 6023 6
all 6024
imp 6025 6
imp 6026 482
imp 6027 6
imp 6028 6
imp 76 6029
imp 6030 6
imp 6031 6
all 6032
imp 6033 6
imp 6034 6
all 6035
imp 6036 6
imp 5861 6037
all 6038
imp 6039 6
imp 5857 6040
imp 6041 6
imp 6042 6
imp 29 6043
imp 6044 6
imp 6045 6
all 6046
imp 6047 6
imp 6048 6
all 6049
imp 6050 6
imp 6051 482
imp 6052 6
imp 6053 6
imp 76 6054
imp 6055 6
imp 6056 6
all 6057
imp 6058 6
imp 6059 6
all 6060
imp 6061 6
imp 903 6062
all 6063
imp 6064 6
imp 1175 6065
imp 6066 6
imp 6067 6
imp 29 6068
imp 6069 6
imp 6070 6
all 6071
imp 6072 6
imp 6073 6
all 6074
imp 6075 6
= 2600 0
imp 6077 6
all 6078
imp 6079 6
imp 6080 85
= 1271 93
imp 6082 6
all 6083
imp 6084 6
= 1276 154
imp 2647 1338
imp 6087 6
imp 6088 6
imp 6086 6089
imp 6090 6
imp 6091 6
all 6092
imp 6093 6
imp 6094 6
all 6095
imp 6096 6
imp 6097 6
all 6098
imp 6099 6
imp 6100 6
all 6101
imp 6102 6
imp 6085 6103
imp 6104 6
imp 6081 6105
imp 6106 6
imp 6107 1370
imp 6108 6
imp 6109 6
all 6110
imp 6111 6
imp 6112 3087
imp 6113 6
imp 6114 6
all 6115
imp 6116 6
imp 6117 6
all 6118
imp 6119 6
imp 6120 482
imp 6121 6
imp 6122 6
imp 76 6123
imp 6124 6
imp 6125 6
all 6126
imp 6127 6
imp 6128 6
all 6129
imp 6130 6
imp 903 6131
all 6132
imp 6133 6
imp 1263 6134
imp 6135 6
imp 6136 6
imp 29 6137
imp 6138 6
imp 6139 6
all 6140
imp 6141 6
imp 6142 6
all 6143
imp 6144 6
imp 6112 2787
imp 6146 6
imp 6147 6
all 6148
imp 6149 6
imp 6150 6
all 6151
imp 6152 6
imp 6153 482
imp 6154 6
imp 6155 6
imp 76 6156
imp 6157 6
imp 6158 6
all 6159
imp 6160 6
imp 6161 6
all 6162
imp 6163 6
imp 903 6164
all 6165
imp 6166 6
imp 1438 6167
imp 6168 6
imp 6169 6
imp 29 6170
imp 6171 6
imp 6172 6
all 6173
imp 6174 6
imp 6175 6
all 6176
imp 6177 6
imp 6112 1566
imp 6179 6
imp 6180 6
all 6181
imp 6182 6
imp 6183 6
all 6184
imp 6185 6
imp 6186 482
imp 6187 6
imp 6188 6
imp 76 6189
imp 6190 6
imp 6191 6
all 6192
imp 6193 6
imp 6194 6
all 6195
imp 6196 6
imp 903 6197
all 6198
imp 6199 6
imp 1501 6200
imp 6201 6
imp 6202 6
imp 29 6203
imp 6204 6
imp 6205 6
all 6206
imp 6207 6
imp 6208 6
all 6209
imp 6210 6
imp 6211 1602
imp 6178 6212
imp 6145 6213
imp 6076 6214
imp 6018 6215
all 6216
all 6217
all 6218
all 6219
all 6220
imp 5845 6221
all 6222
imp 433 3959
imp 6224 6
imp 6225 6
all 6226
imp 6227 6
imp 6228 6
all 6229
imp 6230 6
imp 6231 482
imp 6232 6
imp 6233 6
imp 76 6234
imp 6235 6
imp 6236 6
all 6237
imp 6238 6
imp 6239 6
all 6240
imp 6241 6
imp 55 6242
all 6243
imp 6244 6
imp 48 6245
imp 6246 6
imp 6247 6
imp 29 6248
imp 6249 6
imp 6250 6
all 6251
imp 6252 6
imp 6253 6
all 6254
imp 6255 6
imp 433 3087
imp 6257 6
imp 6258 6
all 6259
imp 6260 6
imp 6261 6
all 6262
imp 6263 6
imp 6264 482
imp 6265 6
imp 6266 6
imp 76 6267
imp 6268 6
imp 6269 6
all 6270
imp 6271 6
imp 6272 6
all 6273
imp 6274 6
imp 55 6275
all 6276
imp 6277 6
imp 519 6278
imp 6279 6
imp 6280 6
imp 29 6281
imp 6282 6
imp 6283 6
all 6284
imp 6285 6
imp 6286 6
all 6287
imp 6288 6
* 696 332
s 6290
= 50 6291
imp 6292 6
all 6293
imp 6294 6
* 2 6291
+ 6296 13
= 93 6297
imp 6298 6
all 6299
imp 6300 6
imp 6301 6
imp 6295 6302
imp 6303 6
imp 6304 714
imp 6305 6
imp 6306 6
imp 695 6307
imp 6308 6
imp 6309 6
all 6310
imp 6311 6
imp 6312 6
all 6313
imp 6314 6
imp 5143 422
imp 6316 6
imp 6317 6
imp 695 6318
imp 6319 6
imp 6320 6
all 6321
imp 6322 6
imp 6323 6
all 6324
imp 6325 6
imp 6326 873
imp 6315 6327
imp 6289 6328
imp 6256 6329
imp 9 6330
all 6331
all 6332
all 6333
all 6334
all 6335
all 6336
* 152 2611
s 6338
= 50 6339
imp 6340 6
all 6341
imp 6342 6
* 2 6339
+ 6344 13
= 935 6345
imp 6346 6
all 6347
imp 6348 6
imp 6349 6
imp 6343 6350
imp 6351 6
imp 6352 451
imp 6353 6
imp 6354 6
imp 1087 6355
imp 6356 6
imp 6357 6
all 6358
imp 6359 6
imp 6360 6
all 6361
imp 6362 6
imp 6363 482
imp 6364 6
imp 6365 6
imp 76 6366
imp 6367 6
imp 6368 6
all 6369
imp 6370 6
imp 6371 6
all 6372
imp 6373 6
imp 919 6374
all 6375
imp 6376 6
imp 915 6377
imp 6378 6
imp 6379 6
imp 29 6380
imp 6381 6
imp 6382 6
all 6383
imp 6384 6
imp 6385 6
all 6386
imp 6387 6
imp 6388 482
imp 6389 6
imp 6390 6
imp 76 6391
imp 6392 6
imp 6393 6
all 6394
imp 6395 6
imp 6396 6
all 6397
imp 6398 6
imp 903 6399
all 6400
imp 6401 6
imp 899 6402
imp 6403 6
imp 6404 6
imp 29 6405
imp 6406 6
imp 6407 6
all 6408
imp 6409 6
imp 6410 6
all 6411
imp 6412 6
imp 1087 5321
imp 6414 6
imp 6415 6
all 6416
imp 6417 6
imp 6418 6
all 6419
imp 6420 6
imp 6421 482
imp 6422 6
imp 6423 6
imp 76 6424
imp 6425 6
imp 6426 6
all 6427
imp 6428 6
imp 6429 6
all 6430
imp 6431 6
imp 919 6432
all 6433
imp 6434 6
imp 915 6435
imp 6436 6
imp 6437 6
imp 29 6438
imp 6439 6
imp 6440 6
all 6441
imp 6442 6
imp 6443 6
all 6444
imp 6445 6
imp 6446 482
imp 6447 6
imp 6448 6
imp 76 6449
imp 6450 6
imp 6451 6
all 6452
imp 6453 6
imp 6454 6
all 6455
imp 6456 6
imp 903 6457
all 6458
imp 6459 6
imp 1175 6460
imp 6461 6
imp 6462 6
imp 29 6463
imp 6464 6
imp 6465 6
all 6466
imp 6467 6
imp 6468 6
all 6469
imp 6470 6
imp 1375 3528
imp 6472 6
imp 6473 6
all 6474
imp 6475 6
imp 6476 6
all 6477
imp 6478 6
imp 6479 482
imp 6480 6
imp 6481 6
imp 76 6482
imp 6483 6
imp 6484 6
all 6485
imp 6486 6
imp 6487 6
all 6488
imp 6489 6
imp 903 6490
all 6491
imp 6492 6
imp 1263 6493
imp 6494 6
imp 6495 6
imp 29 6496
imp 6497 6
imp 6498 6
all 6499
imp 6500 6
imp 6501 6
all 6502
imp 6503 6
imp 1375 1105
imp 6505 6
imp 6506 6
all 6507
imp 6508 6
imp 6509 6
all 6510
imp 6511 6
imp 6512 482
imp 6513 6
imp 6514 6
imp 76 6515
imp 6516 6
imp 6517 6
all 6518
imp 6519 6
imp 6520 6
all 6521
imp 6522 6
imp 903 6523
all 6524
imp 6525 6
imp 1438 6526
imp 6527 6
imp 6528 6
imp 29 6529
imp 6530 6
imp 6531 6
all 6532
imp 6533 6
imp 6534 6
all 6535
imp 6536 6
imp 6537 1603
imp 6504 6538
imp 6471 6539
imp 6413 6540
all 6541
all 6542
all 6543
all 6544
all 6545
imp 6337 6546
all 6547
all 6548
imp 433 4386
imp 6550 6
imp 6551 6
all 6552
imp 6553 6
imp 6554 6
all 6555
imp 6556 6
imp 6557 482
imp 6558 6
imp 6559 6
imp 76 6560
imp 6561 6
imp 6562 6
all 6563
imp 6564 6
imp 6565 6
all 6566
imp 6567 6
imp 55 6568
all 6569
imp 6570 6
imp 48 6571
imp 6572 6
imp 6573 6
imp 29 6574
imp 6575 6
imp 6576 6
all 6577
imp 6578 6
imp 6579 6
all 6580
imp 6581 6
= 933 528
imp 6583 6
all 6584
imp 6585 6
imp 6586 6
imp 526 6587
imp 6588 6
imp 6589 451
imp 6590 6
imp 6591 6
imp 433 6592
imp 6593 6
imp 6594 6
all 6595
imp 6596 6
imp 6597 6
all 6598
imp 6599 6
imp 6600 482
imp 6601 6
imp 6602 6
imp 76 6603
imp 6604 6
imp 6605 6
all 6606
imp 6607 6
imp 6608 6
all 6609
imp 6610 6
imp 55 6611
all 6612
imp 6613 6
imp 519 6614
imp 6615 6
imp 6616 6
imp 29 6617
imp 6618 6
imp 6619 6
all 6620
imp 6621 6
imp 6622 6
all 6623
imp 6624 6
* 696 93
s 6626
= 50 6627
imp 6628 6
all 6629
imp 6630 6
* 2 6627
+ 6632 13
= 324 6633
imp 6634 6
all 6635
imp 6636 6
imp 6637 6
imp 6631 6638
imp 6639 6
imp 6640 714
imp 6641 6
imp 6642 6
imp 695 6643
imp 6644 6
imp 6645 6
all 6646
imp 6647 6
imp 6648 6
all 6649
imp 6650 6
= 332 733
imp 6652 6
all 6653
imp 6654 6
imp 6655 6
imp 731 6656
imp 6657 6
imp 6658 422
imp 6659 6
imp 6660 6
imp 695 6661
imp 6662 6
imp 6663 6
all 6664
imp 6665 6
imp 6666 6
all 6667
imp 6668 6
imp 6669 873
imp 6651 6670
imp 6625 6671
imp 6582 6672
imp 9 6673
all 6674
all 6675
all 6676
all 6677
all 6678
all 6679
* 152 935
s 6681
= 50 6682
imp 6683 6
all 6684
imp 6685 6
* 2 6682
+ 6687 13
= 3000 6688
imp 6689 6
all 6690
imp 6691 6
imp 6692 6
imp 6686 6693
imp 6694 6
imp 6695 451
imp 6696 6
imp 6697 6
imp 1087 6698
imp 6699 6
imp 6700 6
all 6701
imp 6702 6
imp 6703 6
all 6704
imp 6705 6
imp 6706 482
imp 6707 6
imp 6708 6
imp 76 6709
imp 6710 6
imp 6711 6
all 6712
imp 6713 6
imp 6714 6
all 6715
imp 6716 6
imp 919 6717
all 6718
imp 6719 6
imp 915 6720
imp 6721 6
imp 6722 6
imp 29 6723
imp 6724 6
imp 6725 6
all 6726
imp 6727 6
imp 6728 6
all 6729
imp 6730 6
imp 6731 482
imp 6732 6
imp 6733 6
imp 76 6734
imp 6735 6
imp 6736 6
all 6737
imp 6738 6
imp 6739 6
all 6740
imp 6741 6
imp 903 6742
all 6743
imp 6744 6
imp 899 6745
imp 6746 6
imp 6747 6
imp 29 6748
imp 6749 6
imp 6750 6
all 6751
imp 6752 6
imp 6753 6
all 6754
imp 6755 6
= 2611 1183
imp 6757 6
all 6758
imp 6759 6
imp 6760 6
imp 1181 6761
imp 6762 6
imp 6763 451
imp 6764 6
imp 6765 6
imp 1087 6766
imp 6767 6
imp 6768 6
all 6769
imp 6770 6
imp 6771 6
all 6772
imp 6773 6
imp 6774 482
imp 6775 6
imp 6776 6
imp 76 6777
imp 6778 6
imp 6779 6
all 6780
imp 6781 6
imp 6782 6
all 6783
imp 6784 6
imp 919 6785
all 6786
imp 6787 6
imp 915 6788
imp 6789 6
imp 6790 6
imp 29 6791
imp 6792 6
imp 6793 6
all 6794
imp 6795 6
imp 6796 6
all 6797
imp 6798 6
imp 6799 482
imp 6800 6
imp 6801 6
imp 76 6802
imp 6803 6
imp 6804 6
all 6805
imp 6806 6
imp 6807 6
all 6808
imp 6809 6
imp 903 6810
all 6811
imp 6812 6
imp 1175 6813
imp 6814 6
imp 6815 6
imp 29 6816
imp 6817 6
imp 6818 6
all 6819
imp 6820 6
imp 6821 6
all 6822
imp 6823 6
imp 1375 3959
imp 6825 6
imp 6826 6
all 6827
imp 6828 6
imp 6829 6
all 6830
imp 6831 6
imp 6832 482
imp 6833 6
imp 6834 6
imp 76 6835
imp 6836 6
imp 6837 6
all 6838
imp 6839 6
imp 6840 6
all 6841
imp 6842 6
imp 903 6843
all 6844
imp 6845 6
imp 1263 6846
imp 6847 6
imp 6848 6
imp 29 6849
imp 6850 6
imp 6851 6
all 6852
imp 6853 6
imp 6854 6
all 6855
imp 6856 6
= 154 1446
imp 6858 6
all 6859
imp 6860 6
imp 6861 6
imp 1444 6862
imp 6863 6
imp 6864 451
imp 6865 6
imp 6866 6
imp 1375 6867
imp 6868 6
imp 6869 6
all 6870
imp 6871 6
imp 6872 6
all 6873
imp 6874 6
imp 6875 482
imp 6876 6
imp 6877 6
imp 76 6878
imp 6879 6
imp 6880 6
all 6881
imp 6882 6
imp 6883 6
all 6884
imp 6885 6
imp 903 6886
all 6887
imp 6888 6
imp 1438 6889
imp 6890 6
imp 6891 6
imp 29 6892
imp 6893 6
imp 6894 6
all 6895
imp 6896 6
imp 6897 6
all 6898
imp 6899 6
imp 6900 1603
imp 6857 6901
imp 6824 6902
imp 6756 6903
all 6904
all 6905
all 6906
all 6907
all 6908
imp 6680 6909
all 6910
all 6911
all 6912
imp 433 5321
imp 6914 6
imp 6915 6
all 6916
imp 6917 6
imp 6918 6
all 6919
imp 6920 6
imp 6921 482
imp 6922 6
imp 6923 6
imp 76 6924
imp 6925 6
imp 6926 6
all 6927
imp 6928 6
imp 6929 6
all 6930
imp 6931 6
imp 55 6932
all 6933
imp 6934 6
imp 48 6935
imp 6936 6
imp 6937 6
imp 29 6938
imp 6939 6
imp 6940 6
all 6941
imp 6942 6
imp 6943 6
all 6944
imp 6945 6
* 696 324
s 6947
= 50 6948
imp 6949 6
all 6950
imp 6951 6
* 2 6948
+ 6953 13
= 183 6954
imp 6955 6
all 6956
imp 6957 6
imp 6958 6
imp 6952 6959
imp 6960 6
imp 6961 714
imp 6962 6
imp 6963 6
imp 695 6964
imp 6965 6
imp 6966 6
all 6967
imp 6968 6
imp 6969 6
all 6970
imp 6971 6
imp 6972 874
imp 571 6973
imp 6946 6974
imp 9 6975
all 6976
all 6977
all 6978
all 6979
all 6980
all 6981
* 152 3000
s 6983
= 50 6984
imp 6985 6
all 6986
imp 6987 6
* 2 6984
+ 6989 13
= 3441 6990
imp 6991 6
all 6992
imp 6993 6
imp 6994 6
imp 6988 6995
imp 6996 6
imp 6997 451
imp 6998 6
imp 6999 6
imp 1087 7000
imp 7001 6
imp 7002 6
all 7003
imp 7004 6
imp 7005 6
all 7006
imp 7007 6
imp 7008 482
imp 7009 6
imp 7010 6
imp 76 7011
imp 7012 6
imp 7013 6
all 7014
imp 7015 6
imp 7016 6
all 7017
imp 7018 6
imp 919 7019
all 7020
imp 7021 6
imp 915 7022
imp 7023 6
imp 7024 6
imp 29 7025
imp 7026 6
imp 7027 6
all 7028
imp 7029 6
imp 7030 6
all 7031
imp 7032 6
imp 7033 482
imp 7034 6
imp 7035 6
imp 76 7036
imp 7037 6
imp 7038 6
all 7039
imp 7040 6
imp 7041 6
all 7042
imp 7043 6
imp 903 7044
all 7045
imp 7046 6
imp 899 7047
imp 7048 6
imp 7049 6
imp 29 7050
imp 7051 6
imp 7052 6
all 7053
imp 7054 6
imp 7055 6
all 7056
imp 7057 6
imp 1375 4386
imp 7059 6
imp 7060 6
all 7061
imp 7062 6
imp 7063 6
all 7064
imp 7065 6
imp 7066 482
imp 7067 6
imp 7068 6
imp 76 7069
imp 7070 6
imp 7071 6
all 7072
imp 7073 6
imp 7074 6
all 7075
imp 7076 6
imp 903 7077
all 7078
imp 7079 6
imp 1263 7080
imp 7081 6
imp 7082 6
imp 29 7083
imp 7084 6
imp 7085 6
all 7086
imp 7087 6
imp 7088 6
all 7089
imp 7090 6
imp 7091 1604
imp 1251 7092
imp 7058 7093
all 7094
all 7095
all 7096
all 7097
all 7098
imp 6982 7099
all 7100
all 7101
all 7102
all 7103
= 2611 442
imp 7105 6
all 7106
imp 7107 6
imp 7108 6
imp 439 7109
imp 7110 6
imp 7111 451
imp 7112 6
imp 7113 6
imp 433 7114
imp 7115 6
imp 7116 6
all 7117
imp 7118 6
imp 7119 6
all 7120
imp 7121 6
imp 7122 482
imp 7123 6
imp 7124 6
imp 76 7125
imp 7126 6
imp 7127 6
all 7128
imp 7129 6
imp 7130 6
all 7131
imp 7132 6
imp 55 7133
all 7134
imp 7135 6
imp 48 7136
imp 7137 6
imp 7138 6
imp 29 7139
imp 7140 6
imp 7141 6
all 7142
imp 7143 6
imp 7144 6
all 7145
imp 7146 6
= 154 705
imp 7148 6
all 7149
imp 7150 6
imp 7151 6
imp 703 7152
imp 7153 6
imp 7154 714
imp 7155 6
imp 7156 6
imp 695 7157
imp 7158 6
imp 7159 6
all 7160
imp 7161 6
imp 7162 6
all 7163
imp 7164 6
imp 7165 874
imp 571 7166
imp 7147 7167
imp 9 7168
all 7169
all 7170
all 7171
all 7172
all 7173
all 7174
= 3872 1095
imp 7176 6
all 7177
imp 7178 6
imp 7179 6
imp 1093 7180
imp 7181 6
imp 7182 451
imp 7183 6
imp 7184 6
imp 1087 7185
imp 7186 6
imp 7187 6
all 7188
imp 7189 6
imp 7190 6
all 7191
imp 7192 6
imp 7193 482
imp 7194 6
imp 7195 6
imp 76 7196
imp 7197 6
imp 7198 6
all 7199
imp 7200 6
imp 7201 6
all 7202
imp 7203 6
imp 919 7204
all 7205
imp 7206 6
imp 915 7207
imp 7208 6
imp 7209 6
imp 29 7210
imp 7211 6
imp 7212 6
all 7213
imp 7214 6
imp 7215 6
all 7216
imp 7217 6
imp 7218 482
imp 7219 6
imp 7220 6
imp 76 7221
imp 7222 6
imp 7223 6
all 7224
imp 7225 6
imp 7226 6
all 7227
imp 7228 6
imp 903 7229
all 7230
imp 7231 6
imp 899 7232
imp 7233 6
imp 7234 6
imp 29 7235
imp 7236 6
imp 7237 6
all 7238
imp 7239 6
imp 7240 6
all 7241
imp 7242 6
= 943 1383
imp 7244 6
all 7245
imp 7246 6
imp 7247 6
imp 1381 7248
imp 7249 6
imp 7250 451
imp 7251 6
imp 7252 6
imp 1375 7253
imp 7254 6
imp 7255 6
all 7256
imp 7257 6
imp 7258 6
all 7259
imp 7260 6
imp 7261 482
imp 7262 6
imp 7263 6
imp 76 7264
imp 7265 6
imp 7266 6
all 7267
imp 7268 6
imp 7269 6
all 7270
imp 7271 6
imp 903 7272
all 7273
imp 7274 6
imp 1263 7275
imp 7276 6
imp 7277 6
imp 29 7278
imp 7279 6
imp 7280 6
all 7281
imp 7282 6
imp 7283 6
all 7284
imp 7285 6
imp 7286 1604
imp 1251 7287
imp 7243 7288
all 7289
all 7290
all 7291
all 7292
all 7293
imp 7175 7294
all 7295
all 7296
all 7297
all 7298
all 7299
hyp
mp 1620 7301 7301
spec 1619 320 7302
spec 7300 574 7303
spec 7104 221 7304
spec 6913 4 7305
spec 6549 0 7306
spec 6223 67 7307
spec 5618 0 7308
= 1626 80
imp 7310 6
all 7311
imp 7312 6
= 57 3943
imp 7314 6
all 7315
imp 7316 6
+ 3948 20
= 109 7318
imp 7319 6
all 7320
imp 7321 6
imp 7322 6
imp 7317 7323
imp 7324 6
imp 7325 1760
imp 7326 6
imp 7327 6
all 7328
imp 7329 6
imp 7330 6
all 7331
imp 7332 6
imp 7333 482
imp 7334 6
imp 7335 6
imp 76 7336
imp 7337 6
imp 7338 6
all 7339
imp 7340 6
imp 7341 6
all 7342
imp 7343 6
imp 1649 7344
all 7345
imp 7346 6
imp 1645 7347
imp 7348 6
imp 7349 6
imp 29 7350
imp 7351 6
imp 7352 6
all 7353
imp 7354 6
imp 7355 6
all 7356
imp 7357 6
= 57 3071
imp 7359 6
all 7360
imp 7361 6
+ 3076 20
= 154 7363
imp 7364 6
all 7365
imp 7366 6
imp 7367 6
imp 7362 7368
imp 7369 6
imp 7370 1760
imp 7371 6
imp 7372 6
all 7373
imp 7374 6
imp 7375 6
all 7376
imp 7377 6
imp 7378 482
imp 7379 6
imp 7380 6
imp 76 7381
imp 7382 6
imp 7383 6
all 7384
imp 7385 6
imp 7386 6
all 7387
imp 7388 6
imp 1649 7389
all 7390
imp 7391 6
imp 1805 7392
imp 7393 6
imp 7394 6
imp 29 7395
imp 7396 6
imp 7397 6
all 7398
imp 7399 6
imp 7400 6
all 7401
imp 7402 6
* 20 697
+ 2 7404
= 13 7405
imp 7403 7406
imp 7358 7407
imp 7313 7408
all 7409
all 7410
all 7411
= 31 697
imp 7413 6
all 7414
imp 7415 6
= 1626 520
imp 7417 6
all 7418
imp 7419 6
= 57 4370
imp 7421 6
all 7422
imp 7423 6
+ 4375 20
= 2619 7425
imp 7426 6
all 7427
imp 7428 6
imp 7429 6
imp 7424 7430
imp 7431 6
imp 7432 1760
imp 7433 6
imp 7434 6
all 7435
imp 7436 6
imp 7437 6
all 7438
imp 7439 6
imp 7440 482
imp 7441 6
imp 7442 6
imp 76 7443
imp 7444 6
imp 7445 6
all 7446
imp 7447 6
imp 7448 6
all 7449
imp 7450 6
imp 1649 7451
all 7452
imp 7453 6
imp 1645 7454
imp 7455 6
imp 7456 6
imp 29 7457
imp 7458 6
imp 7459 6
all 7460
imp 7461 6
imp 7462 6
all 7463
imp 7464 6
= 57 3512
imp 7466 6
all 7467
imp 7468 6
+ 3517 20
= 933 7470
imp 7471 6
all 7472
imp 7473 6
imp 7474 6
imp 7469 7475
imp 7476 6
imp 7477 1760
imp 7478 6
imp 7479 6
all 7480
imp 7481 6
imp 7482 6
all 7483
imp 7484 6
imp 7485 482
imp 7486 6
imp 7487 6
imp 76 7488
imp 7489 6
imp 7490 6
all 7491
imp 7492 6
imp 7493 6
all 7494
imp 7495 6
imp 1649 7496
all 7497
imp 7498 6
imp 1805 7499
imp 7500 6
imp 7501 6
imp 29 7502
imp 7503 6
imp 7504 6
all 7505
imp 7506 6
imp 7507 6
all 7508
imp 7509 6
* 20 307
+ 2 7511
= 13 7512
imp 7510 7513
imp 7465 7514
imp 7420 7515
all 7516
all 7517
all 7518
= 752 1684
imp 7520 6
all 7521
imp 7522 6
+ 1689 221
= 20 7524
imp 7525 6
all 7526
imp 7527 6
imp 7528 6
imp 7523 7529
imp 7530 6
= 2989 520
imp 7532 6
all 7533
imp 7534 6
imp 7535 85
= 1885 183
imp 7537 6
all 7538
imp 7539 6
= 1890 109
imp 3035 1963
imp 7542 6
imp 7543 6
imp 7541 7544
imp 7545 6
imp 7546 6
all 7547
imp 7548 6
imp 7549 6
all 7550
imp 7551 6
imp 7552 6
all 7553
imp 7554 6
imp 7555 6
all 7556
imp 7557 6
imp 7540 7558
imp 7559 6
imp 7536 7560
imp 7561 6
imp 7562 1995
imp 7563 6
imp 7564 6
all 7565
imp 7566 6
imp 7567 2034
imp 7568 6
imp 7569 6
all 7570
imp 7571 6
imp 7572 6
all 7573
imp 7574 6
imp 7575 3087
imp 7576 6
imp 7577 6
all 7578
imp 7579 6
imp 7580 6
all 7581
imp 7582 6
imp 7583 482
imp 7584 6
imp 7585 6
imp 76 7586
imp 7587 6
imp 7588 6
all 7589
imp 7590 6
imp 7591 6
all 7592
imp 7593 6
imp 2988 7594
all 7595
imp 7596 6
imp 7531 7597
imp 7598 6
imp 7599 6
imp 29 7600
imp 7601 6
imp 7602 6
all 7603
imp 7604 6
imp 7605 6
all 7606
imp 7607 6
imp 7575 2787
imp 7609 6
imp 7610 6
all 7611
imp 7612 6
imp 7613 6
all 7614
imp 7615 6
imp 7616 482
imp 7617 6
imp 7618 6
imp 76 7619
imp 7620 6
imp 7621 6
all 7622
imp 7623 6
imp 7624 6
all 7625
imp 7626 6
imp 2988 7627
all 7628
imp 7629 6
imp 4970 7630
imp 7631 6
imp 7632 6
imp 29 7633
imp 7634 6
imp 7635 6
all 7636
imp 7637 6
imp 7638 6
all 7639
imp 7640 6
= 3216 320
imp 7642 6
all 7643
imp 7644 6
imp 7645 85
= 2127 520
imp 7647 6
all 7648
imp 7649 6
= 2132 440
imp 3250 2195
imp 7652 6
imp 7653 6
imp 7651 7654
imp 7655 6
imp 7656 6
all 7657
imp 7658 6
imp 7659 6
all 7660
imp 7661 6
imp 7662 6
all 7663
imp 7664 6
imp 7665 6
all 7666
imp 7667 6
imp 7650 7668
imp 7669 6
imp 7646 7670
imp 7671 6
imp 7672 2227
imp 7673 6
imp 7674 6
all 7675
imp 7676 6
* 2233 77
s 7678
= 50 7679
imp 7680 6
all 7681
imp 7682 6
* 2 7679
+ 7684 13
= 440 7685
imp 7686 6
all 7687
imp 7688 6
imp 7689 6
imp 7683 7690
imp 7691 6
= 67 257
imp 7693 6
imp 7692 7694
imp 7695 6
imp 7696 6
imp 7677 7697
imp 7698 6
imp 7699 6
all 7700
imp 7701 6
imp 7702 6
all 7703
imp 7704 6
* 2233 520
s 7706
= 50 7707
imp 7708 6
all 7709
imp 7710 6
* 2 7707
+ 7712 13
= 322 7713
imp 7714 6
all 7715
imp 7716 6
imp 7717 6
imp 7711 7718
imp 7719 6
imp 7720 714
imp 7721 6
imp 7722 6
imp 7677 7723
imp 7724 6
imp 7725 6
all 7726
imp 7727 6
imp 7728 6
all 7729
imp 7730 6
imp 7677 2344
imp 7732 6
imp 7733 6
all 7734
imp 7735 6
imp 7736 6
all 7737
imp 7738 6
+ 2953 5189
= 2952 7740
imp 7739 7741
imp 7731 7742
imp 7705 7743
imp 7641 7744
imp 7608 7745
imp 7519 7746
imp 7416 7747
= 752 307
imp 7749 6
all 7750
imp 7751 6
= 1626 322
imp 7753 6
all 7754
imp 7755 6
= 57 5305
imp 7757 6
all 7758
imp 7759 6
+ 5310 20
= 943 7761
imp 7762 6
all 7763
imp 7764 6
imp 7765 6
imp 7760 7766
imp 7767 6
imp 7768 1760
imp 7769 6
imp 7770 6
all 7771
imp 7772 6
imp 7773 6
all 7774
imp 7775 6
imp 7776 482
imp 7777 6
imp 7778 6
imp 76 7779
imp 7780 6
imp 7781 6
all 7782
imp 7783 6
imp 7784 6
all 7785
imp 7786 6
imp 1649 7787
all 7788
imp 7789 6
imp 1645 7790
imp 7791 6
imp 7792 6
imp 29 7793
imp 7794 6
imp 7795 6
all 7796
imp 7797 6
imp 7798 6
all 7799
imp 7800 6
imp 1805 7347
imp 7802 6
imp 7803 6
imp 29 7804
imp 7805 6
imp 7806 6
all 7807
imp 7808 6
imp 7809 6
all 7810
imp 7811 6
* 20 80
+ 2 7813
= 13 7814
imp 7812 7815
imp 7801 7816
imp 7756 7817
all 7818
all 7819
all 7820
= 2286 2143
imp 7822 6
all 7823
imp 7824 6
+ 2148 574
= 20 7826
imp 7827 6
all 7828
imp 7829 6
imp 7830 6
imp 7825 7831
imp 7832 6
= 3430 322
imp 7834 6
all 7835
imp 7836 6
imp 7837 85
+ 322 2
= 7839 154
imp 7840 6
all 7841
imp 7842 6
+ 332 58
= 7844 2619
= 192 1901
imp 7846 6
all 7847
imp 7848 6
+ 1906 60
= 20 7850
imp 7851 6
all 7852
imp 7853 6
imp 7854 6
imp 7849 7855
imp 7856 6
imp 7857 6
imp 1898 7858
imp 7859 6
imp 7860 6
imp 108 7861
imp 7862 6
imp 7863 6
all 7864
imp 7865 6
imp 7866 6
all 7867
imp 7868 6
imp 7869 263
imp 7870 6
imp 7871 6
imp 3476 7872
imp 7873 6
imp 7874 6
imp 7845 7875
imp 7876 6
imp 7877 6
all 7878
imp 7879 6
imp 7880 6
all 7881
imp 7882 6
imp 7883 6
all 7884
imp 7885 6
imp 7886 6
all 7887
imp 7888 6
imp 7843 7889
imp 7890 6
imp 7838 7891
imp 7892 6
= 322 288
imp 7894 6
all 7895
imp 7896 6
imp 7897 293
imp 7897 6
imp 7899 296
imp 7900 6
imp 7898 7901
imp 7902 6
imp 7903 6
imp 7893 7904
imp 7905 6
imp 7906 6
all 7907
imp 7908 6
= 3216 4
imp 7910 6
all 7911
imp 7912 6
imp 7913 85
= 315 520
imp 7915 6
all 7916
imp 7917 6
= 321 440
imp 3250 399
imp 7920 6
imp 7921 6
imp 7919 7922
imp 7923 6
imp 7924 6
all 7925
imp 7926 6
imp 7927 6
all 7928
imp 7929 6
imp 7930 6
all 7931
imp 7932 6
imp 7933 6
all 7934
imp 7935 6
imp 7918 7936
imp 7937 6
imp 7914 7938
imp 7939 6
imp 7940 422
imp 7941 6
imp 7942 6
imp 7909 7943
imp 7944 6
imp 7945 6
all 7946
imp 7947 6
imp 7948 6
all 7949
imp 7950 6
imp 7951 3528
imp 7952 6
imp 7953 6
all 7954
imp 7955 6
imp 7956 6
all 7957
imp 7958 6
imp 7959 482
imp 7960 6
imp 7961 6
imp 76 7962
imp 7963 6
imp 7964 6
all 7965
imp 7966 6
imp 7967 6
all 7968
imp 7969 6
imp 3429 7970
all 7971
imp 7972 6
imp 7833 7973
imp 7974 6
imp 7975 6
imp 29 7976
imp 7977 6
imp 7978 6
all 7979
imp 7980 6
imp 7981 6
all 7982
imp 7983 6
= 752 2143
imp 7985 6
all 7986
imp 7987 6
+ 2148 221
= 20 7989
imp 7990 6
all 7991
imp 7992 6
imp 7993 6
imp 7988 7994
imp 7995 6
imp 7951 1105
imp 7997 6
imp 7998 6
all 7999
imp 8000 6
imp 8001 6
all 8002
imp 8003 6
imp 8004 482
imp 8005 6
imp 8006 6
imp 76 8007
imp 8008 6
imp 8009 6
all 8010
imp 8011 6
imp 8012 6
all 8013
imp 8014 6
imp 3429 8015
all 8016
imp 8017 6
imp 7996 8018
imp 8019 6
imp 8020 6
imp 29 8021
imp 8022 6
imp 8023 6
all 8024
imp 8025 6
imp 8026 6
all 8027
imp 8028 6
= 1879 32
imp 8030 6
all 8031
imp 8032 6
imp 8033 85
+ 32 2
= 8035 322
imp 8036 6
all 8037
imp 8038 6
+ 697 58
= 8040 332
= 192 2143
imp 8042 6
all 8043
imp 8044 6
+ 2148 60
= 20 8046
imp 8047 6
all 8048
imp 8049 6
imp 8050 6
imp 8045 8051
imp 8052 6
imp 8053 6
imp 2140 8054
imp 8055 6
imp 8056 6
imp 108 8057
imp 8058 6
imp 8059 6
all 8060
imp 8061 6
imp 8062 6
all 8063
imp 8064 6
imp 8065 263
imp 8066 6
imp 8067 6
imp 1926 8068
imp 8069 6
imp 8070 6
imp 8041 8071
imp 8072 6
imp 8073 6
all 8074
imp 8075 6
imp 8076 6
all 8077
imp 8078 6
imp 8079 6
all 8080
imp 8081 6
imp 8082 6
all 8083
imp 8084 6
imp 8039 8085
imp 8086 6
imp 8034 8087
imp 8088 6
= 32 288
imp 8090 6
all 8091
imp 8092 6
imp 8093 293
imp 8093 6
imp 8095 296
imp 8096 6
imp 8094 8097
imp 8098 6
imp 8099 6
imp 8089 8100
imp 8101 6
imp 8102 6
all 8103
imp 8104 6
* 1662 440
s 8106
= 50 8107
imp 8108 6
all 8109
imp 8110 6
* 2 8107
+ 8112 13
= 332 8113
imp 8114 6
all 8115
imp 8116 6
imp 8117 6
imp 8111 8118
imp 8119 6
= 0 257
imp 8121 6
imp 8120 8122
imp 8123 6
imp 8124 6
imp 8105 8125
imp 8126 6
imp 8127 6
all 8128
imp 8129 6
imp 8130 6
all 8131
imp 8132 6
* 1662 322
s 8134
= 50 8135
imp 8136 6
all 8137
imp 8138 6
* 2 8135
+ 8140 13
= 77 8141
imp 8142 6
all 8143
imp 8144 6
imp 8145 6
imp 8139 8146
imp 8147 6
imp 8148 422
imp 8149 6
imp 8150 6
imp 8105 8151
imp 8152 6
imp 8153 6
all 8154
imp 8155 6
imp 8156 6
all 8157
imp 8158 6
= 1663 11
imp 8160 6
all 8161
imp 8162 6
imp 8163 85
= 12 320
imp 8165 6
all 8166
imp 8167 6
= 762 368
imp 1709 835
imp 8170 6
imp 8171 6
imp 8169 8172
imp 8173 6
imp 8174 6
all 8175
imp 8176 6
imp 8177 6
all 8178
imp 8179 6
imp 8180 6
all 8181
imp 8182 6
imp 8183 6
all 8184
imp 8185 6
imp 8168 8186
imp 8187 6
imp 8164 8188
imp 8189 6
imp 8190 451
imp 8191 6
imp 8192 6
imp 8105 8193
imp 8194 6
imp 8195 6
all 8196
imp 8197 6
imp 8198 6
all 8199
imp 8200 6
* 368 2
+ 3389 8202
= 3388 8203
imp 8201 8204
imp 8159 8205
imp 8133 8206
imp 8029 8207
imp 7984 8208
imp 7821 8209
imp 7752 8210
all 8211
= 2286 80
imp 8213 6
all 8214
imp 8215 6
= 1626 77
imp 8217 6
all 8218
imp 8219 6
= 57 5944
imp 8221 6
all 8222
imp 8223 6
+ 5949 20
= 2611 8225
imp 8226 6
all 8227
imp 8228 6
imp 8229 6
imp 8224 8230
imp 8231 6
imp 8232 1760
imp 8233 6
imp 8234 6
all 8235
imp 8236 6
imp 8237 6
all 8238
imp 8239 6
imp 8240 482
imp 8241 6
imp 8242 6
imp 76 8243
imp 8244 6
imp 8245 6
all 8246
imp 8247 6
imp 8248 6
all 8249
imp 8250 6
imp 1649 8251
all 8252
imp 8253 6
imp 1645 8254
imp 8255 6
imp 8256 6
imp 29 8257
imp 8258 6
imp 8259 6
all 8260
imp 8261 6
imp 8262 6
all 8263
imp 8264 6
imp 1805 7454
imp 8266 6
imp 8267 6
imp 29 8268
imp 8269 6
imp 8270 6
all 8271
imp 8272 6
imp 8273 6
all 8274
imp 8275 6
* 20 520
+ 2 8277
= 13 8278
imp 8276 8279
imp 8265 8280
imp 8220 8281
all 8282
all 8283
all 8284
= 1663 596
imp 8286 6
all 8287
imp 8288 6
+ 601 320
= 20 8290
imp 8291 6
all 8292
imp 8293 6
imp 8294 6
imp 8289 8295
imp 8296 6
= 3861 77
imp 8298 6
all 8299
imp 8300 6
imp 8301 85
+ 77 2
= 8303 933
imp 8304 6
all 8305
imp 8306 6
+ 93 58
= 8308 943
= 192 157
imp 8310 6
all 8311
imp 8312 6
+ 162 60
= 20 8314
imp 8315 6
all 8316
imp 8317 6
imp 8318 6
imp 8313 8319
imp 8320 6
imp 8321 6
imp 151 8322
imp 8323 6
imp 8324 6
imp 108 8325
imp 8326 6
imp 8327 6
all 8328
imp 8329 6
imp 8330 6
all 8331
imp 8332 6
imp 8333 263
imp 8334 6
imp 8335 6
imp 3907 8336
imp 8337 6
imp 8338 6
imp 8309 8339
imp 8340 6
imp 8341 6
all 8342
imp 8343 6
imp 8344 6
all 8345
imp 8346 6
imp 8347 6
all 8348
imp 8349 6
imp 8350 6
all 8351
imp 8352 6
imp 8307 8353
imp 8354 6
imp 8302 8355
imp 8356 6
= 77 288
imp 8358 6
all 8359
imp 8360 6
imp 8361 293
imp 8361 6
imp 8363 296
imp 8364 6
imp 8362 8365
imp 8366 6
imp 8367 6
imp 8357 8368
imp 8369 6
imp 8370 6
all 8371
imp 8372 6
= 1879 4
imp 8374 6
all 8375
imp 8376 6
imp 8377 85
= 315 322
imp 8379 6
all 8380
imp 8381 6
= 321 332
imp 1926 399
imp 8384 6
imp 8385 6
imp 8383 8386
imp 8387 6
imp 8388 6
all 8389
imp 8390 6
imp 8391 6
all 8392
imp 8393 6
imp 8394 6
all 8395
imp 8396 6
imp 8397 6
all 8398
imp 8399 6
imp 8382 8400
imp 8401 6
imp 8378 8402
imp 8403 6
imp 8404 422
imp 8405 6
imp 8406 6
imp 8373 8407
imp 8408 6
imp 8409 6
all 8410
imp 8411 6
imp 8412 6
all 8413
imp 8414 6
imp 8415 3959
imp 8416 6
imp 8417 6
all 8418
imp 8419 6
imp 8420 6
all 8421
imp 8422 6
imp 8423 482
imp 8424 6
imp 8425 6
imp 76 8426
imp 8427 6
imp 8428 6
all 8429
imp 8430 6
imp 8431 6
all 8432
imp 8433 6
imp 3859 8434
all 8435
imp 8436 6
imp 8297 8437
imp 8438 6
imp 8439 6
imp 29 8440
imp 8441 6
imp 8442 6
all 8443
imp 8444 6
imp 8445 6
all 8446
imp 8447 6
= 2286 596
imp 8449 6
all 8450
imp 8451 6
+ 601 574
= 20 8453
imp 8454 6
all 8455
imp 8456 6
imp 8457 6
imp 8452 8458
imp 8459 6
imp 8415 3087
imp 8461 6
imp 8462 6
all 8463
imp 8464 6
imp 8465 6
all 8466
imp 8467 6
imp 8468 482
imp 8469 6
imp 8470 6
imp 76 8471
imp 8472 6
imp 8473 6
all 8474
imp 8475 6
imp 8476 6
all 8477
imp 8478 6
imp 3859 8479
all 8480
imp 8481 6
imp 8460 8482
imp 8483 6
imp 8484 6
imp 29 8485
imp 8486 6
imp 8487 6
all 8488
imp 8489 6
imp 8490 6
all 8491
imp 8492 6
= 79 51
imp 8494 6
all 8495
imp 8496 6
imp 8497 85
+ 51 2
= 8499 77
imp 8500 6
all 8501
imp 8502 6
+ 307 58
= 8504 93
= 192 596
imp 8506 6
all 8507
imp 8508 6
+ 601 60
= 20 8510
imp 8511 6
all 8512
imp 8513 6
imp 8514 6
imp 8509 8515
imp 8516 6
imp 8517 6
imp 593 8518
imp 8519 6
imp 8520 6
imp 108 8521
imp 8522 6
imp 8523 6
all 8524
imp 8525 6
imp 8526 6
all 8527
imp 8528 6
imp 8529 263
imp 8530 6
imp 8531 6
imp 182 8532
imp 8533 6
imp 8534 6
imp 8505 8535
imp 8536 6
imp 8537 6
all 8538
imp 8539 6
imp 8540 6
all 8541
imp 8542 6
imp 8543 6
all 8544
imp 8545 6
imp 8546 6
all 8547
imp 8548 6
imp 8503 8549
imp 8550 6
imp 8498 8551
imp 8552 6
= 51 288
imp 8554 6
all 8555
imp 8556 6
imp 8557 293
imp 8557 6
imp 8559 296
imp 8560 6
imp 8558 8561
imp 8562 6
imp 8563 6
imp 8553 8564
imp 8565 6
imp 8566 6
all 8567
imp 8568 6
* 33 332
s 8570
= 50 8571
imp 8572 6
all 8573
imp 8574 6
* 2 8571
+ 8576 13
= 93 8577
imp 8578 6
all 8579
imp 8580 6
imp 8581 6
imp 8575 8582
imp 8583 6
imp 8584 714
imp 8585 6
imp 8586 6
imp 8569 8587
imp 8588 6
imp 8589 6
all 8590
imp 8591 6
imp 8592 6
all 8593
imp 8594 6
* 33 77
s 8596
= 50 8597
imp 8598 6
all 8599
imp 8600 6
* 2 8597
+ 8602 13
= 440 8603
imp 8604 6
all 8605
imp 8606 6
imp 8607 6
imp 8601 8608
imp 8609 6
imp 8610 422
imp 8611 6
imp 8612 6
imp 8569 8613
imp 8614 6
imp 8615 6
all 8616
imp 8617 6
imp 8618 6
all 8619
imp 8620 6
= 2121 11
imp 8622 6
all 8623
imp 8624 6
imp 8625 85
= 12 32
imp 8627 6
all 8628
imp 8629 6
= 762 697
imp 2168 835
imp 8632 6
imp 8633 6
imp 8631 8634
imp 8635 6
imp 8636 6
all 8637
imp 8638 6
imp 8639 6
all 8640
imp 8641 6
imp 8642 6
all 8643
imp 8644 6
imp 8645 6
all 8646
imp 8647 6
imp 8630 8648
imp 8649 6
imp 8626 8650
imp 8651 6
imp 8652 451
imp 8653 6
imp 8654 6
imp 8569 8655
imp 8656 6
imp 8657 6
all 8658
imp 8659 6
imp 8660 6
all 8661
imp 8662 6
* 697 2
+ 3817 8664
= 3816 8665
imp 8663 8666
imp 8621 8667
imp 8595 8668
imp 8493 8669
imp 8448 8670
imp 8285 8671
imp 8216 8672
all 8673
all 8674
= 1663 520
imp 8676 6
all 8677
imp 8678 6
= 1626 440
imp 8680 6
all 8681
imp 8682 6
= 57 6339
imp 8684 6
all 8685
imp 8686 6
+ 6344 20
= 935 8688
imp 8689 6
all 8690
imp 8691 6
imp 8692 6
imp 8687 8693
imp 8694 6
imp 8695 1760
imp 8696 6
imp 8697 6
all 8698
imp 8699 6
imp 8700 6
all 8701
imp 8702 6
imp 8703 482
imp 8704 6
imp 8705 6
imp 76 8706
imp 8707 6
imp 8708 6
all 8709
imp 8710 6
imp 8711 6
all 8712
imp 8713 6
imp 1649 8714
all 8715
imp 8716 6
imp 1645 8717
imp 8718 6
imp 8719 6
imp 29 8720
imp 8721 6
imp 8722 6
all 8723
imp 8724 6
imp 8725 6
all 8726
imp 8727 6
imp 1805 7790
imp 8729 6
imp 8730 6
imp 29 8731
imp 8732 6
imp 8733 6
all 8734
imp 8735 6
imp 8736 6
all 8737
imp 8738 6
* 20 322
+ 2 8740
= 13 8741
imp 8739 8742
imp 8728 8743
imp 8683 8744
all 8745
all 8746
all 8747
= 2121 980
imp 8749 6
all 8750
imp 8751 6
+ 985 32
= 20 8753
imp 8754 6
all 8755
imp 8756 6
imp 8757 6
imp 8752 8758
imp 8759 6
= 4288 440
imp 8761 6
all 8762
imp 8763 6
imp 8764 85
+ 440 2
= 8766 109
imp 8767 6
all 8768
imp 8769 6
+ 324 58
= 8771 2611
= 192 4535
imp 8773 6
all 8774
imp 8775 6
+ 4540 60
= 20 8777
imp 8778 6
all 8779
imp 8780 6
imp 8781 6
imp 8776 8782
imp 8783 6
imp 8784 6
imp 4533 8785
imp 8786 6
imp 8787 6
imp 108 8788
imp 8789 6
imp 8790 6
all 8791
imp 8792 6
imp 8793 6
all 8794
imp 8795 6
imp 8796 263
imp 8797 6
imp 8798 6
imp 4334 8799
imp 8800 6
imp 8801 6
imp 8772 8802
imp 8803 6
imp 8804 6
all 8805
imp 8806 6
imp 8807 6
all 8808
imp 8809 6
imp 8810 6
all 8811
imp 8812 6
imp 8813 6
all 8814
imp 8815 6
imp 8770 8816
imp 8817 6
imp 8765 8818
imp 8819 6
= 440 288
imp 8821 6
all 8822
imp 8823 6
imp 8824 293
imp 8824 6
imp 8826 296
imp 8827 6
imp 8825 8828
imp 8829 6
imp 8830 6
imp 8820 8831
imp 8832 6
imp 8833 6
all 8834
imp 8835 6
= 79 4
imp 8837 6
all 8838
imp 8839 6
imp 8840 85
= 315 77
imp 8842 6
all 8843
imp 8844 6
= 321 93
imp 182 399
imp 8847 6
imp 8848 6
imp 8846 8849
imp 8850 6
imp 8851 6
all 8852
imp 8853 6
imp 8854 6
all 8855
imp 8856 6
imp 8857 6
all 8858
imp 8859 6
imp 8860 6
all 8861
imp 8862 6
imp 8845 8863
imp 8864 6
imp 8841 8865
imp 8866 6
imp 8867 422
imp 8868 6
imp 8869 6
imp 8836 8870
imp 8871 6
imp 8872 6
all 8873
imp 8874 6
imp 8875 6
all 8876
imp 8877 6
imp 8878 4386
imp 8879 6
imp 8880 6
all 8881
imp 8882 6
imp 8883 6
all 8884
imp 8885 6
imp 8886 482
imp 8887 6
imp 8888 6
imp 76 8889
imp 8890 6
imp 8891 6
all 8892
imp 8893 6
imp 8894 6
all 8895
imp 8896 6
imp 4286 8897
all 8898
imp 8899 6
imp 8760 8900
imp 8901 6
imp 8902 6
imp 29 8903
imp 8904 6
imp 8905 6
all 8906
imp 8907 6
imp 8908 6
all 8909
imp 8910 6
= 3 980
imp 8912 6
all 8913
imp 8914 6
+ 985 0
= 20 8916
imp 8917 6
all 8918
imp 8919 6
imp 8920 6
imp 8915 8921
imp 8922 6
imp 8878 3528
imp 8924 6
imp 8925 6
all 8926
imp 8927 6
imp 8928 6
all 8929
imp 8930 6
imp 8931 482
imp 8932 6
imp 8933 6
imp 76 8934
imp 8935 6
imp 8936 6
all 8937
imp 8938 6
imp 8939 6
all 8940
imp 8941 6
imp 4286 8942
all 8943
imp 8944 6
imp 8923 8945
imp 8946 6
imp 8947 6
imp 29 8948
imp 8949 6
imp 8950 6
all 8951
imp 8952 6
imp 8953 6
all 8954
imp 8955 6
= 4516 368
imp 8957 6
all 8958
imp 8959 6
imp 8960 85
= 927 440
imp 8962 6
all 8963
imp 8964 6
= 932 324
imp 4560 1008
imp 8967 6
imp 8968 6
imp 8966 8969
imp 8970 6
imp 8971 6
all 8972
imp 8973 6
imp 8974 6
all 8975
imp 8976 6
imp 8977 6
all 8978
imp 8979 6
imp 8980 6
all 8981
imp 8982 6
imp 8965 8983
imp 8984 6
imp 8961 8985
imp 8986 6
imp 8987 1040
imp 8988 6
imp 8989 6
all 8990
imp 8991 6
* 572 93
s 8993
= 50 8994
imp 8995 6
all 8996
imp 8997 6
* 2 8994
+ 8999 13
= 324 9000
imp 9001 6
all 9002
imp 9003 6
imp 9004 6
imp 8998 9005
imp 9006 6
imp 9007 714
imp 9008 6
imp 9009 6
imp 8992 9010
imp 9011 6
imp 9012 6
all 9013
imp 9014 6
imp 9015 6
all 9016
imp 9017 6
* 572 440
s 9019
= 50 9020
imp 9021 6
all 9022
imp 9023 6
* 2 9020
+ 9025 13
= 332 9026
imp 9027 6
all 9028
imp 9029 6
imp 9030 6
imp 9024 9031
imp 9032 6
imp 9033 422
imp 9034 6
imp 9035 6
imp 8992 9036
imp 9037 6
imp 9038 6
all 9039
imp 9040 6
imp 9041 6
all 9042
imp 9043 6
= 573 11
imp 9045 6
all 9046
imp 9047 6
imp 9048 85
= 12 51
imp 9050 6
all 9051
imp 9052 6
= 762 307
imp 621 835
imp 9055 6
imp 9056 6
imp 9054 9057
imp 9058 6
imp 9059 6
all 9060
imp 9061 6
imp 9062 6
all 9063
imp 9064 6
imp 9065 6
all 9066
imp 9067 6
imp 9068 6
all 9069
imp 9070 6
imp 9053 9071
imp 9072 6
imp 9049 9073
imp 9074 6
imp 9075 451
imp 9076 6
imp 9077 6
imp 8992 9078
imp 9079 6
imp 9080 6
all 9081
imp 9082 6
imp 9083 6
all 9084
imp 9085 6
* 307 2
+ 869 9087
= 4247 9088
imp 9086 9089
imp 9044 9090
imp 9018 9091
imp 8956 9092
imp 8911 9093
imp 8748 9094
imp 8679 9095
all 9096
all 9097
all 9098
= 2121 322
imp 9100 6
all 9101
imp 9102 6
= 1626 332
imp 9104 6
all 9105
imp 9106 6
= 57 6682
imp 9108 6
all 9109
imp 9110 6
+ 6687 20
= 3000 9112
imp 9113 6
all 9114
imp 9115 6
imp 9116 6
imp 9111 9117
imp 9118 6
imp 9119 1760
imp 9120 6
imp 9121 6
all 9122
imp 9123 6
imp 9124 6
all 9125
imp 9126 6
imp 9127 482
imp 9128 6
imp 9129 6
imp 76 9130
imp 9131 6
imp 9132 6
all 9133
imp 9134 6
imp 9135 6
all 9136
imp 9137 6
imp 1649 9138
all 9139
imp 9140 6
imp 1645 9141
imp 9142 6
imp 9143 6
imp 29 9144
imp 9145 6
imp 9146 6
all 9147
imp 9148 6
imp 9149 6
all 9150
imp 9151 6
imp 1805 8254
imp 9153 6
imp 9154 6
imp 29 9155
imp 9156 6
imp 9157 6
all 9158
imp 9159 6
imp 9160 6
all 9161
imp 9162 6
* 20 77
+ 2 9164
= 13 9165
imp 9163 9166
imp 9152 9167
imp 9107 9168
all 9169
all 9170
all 9171
= 31 5205
imp 9173 6
all 9174
imp 9175 6
+ 5210 4
= 20 9177
imp 9178 6
all 9179
imp 9180 6
imp 9181 6
imp 9176 9182
imp 9183 6
= 5223 332
imp 9185 6
all 9186
imp 9187 6
imp 9188 85
+ 332 2
= 9190 2619
imp 9191 6
all 9192
imp 9193 6
+ 183 58
= 9195 935
= 192 5457
imp 9197 6
all 9198
imp 9199 6
+ 5462 60
= 20 9201
imp 9202 6
all 9203
imp 9204 6
imp 9205 6
imp 9200 9206
imp 9207 6
imp 9208 6
imp 5455 9209
imp 9210 6
imp 9211 6
imp 108 9212
imp 9213 6
imp 9214 6
all 9215
imp 9216 6
imp 9217 6
all 9218
imp 9219 6
imp 9220 263
imp 9221 6
imp 9222 6
imp 5269 9223
imp 9224 6
imp 9225 6
imp 9196 9226
imp 9227 6
imp 9228 6
all 9229
imp 9230 6
imp 9231 6
all 9232
imp 9233 6
imp 9234 6
all 9235
imp 9236 6
imp 9237 6
all 9238
imp 9239 6
imp 9194 9240
imp 9241 6
imp 9189 9242
imp 9243 6
= 332 288
imp 9245 6
all 9246
imp 9247 6
imp 9248 293
imp 9248 6
imp 9250 296
imp 9251 6
imp 9249 9252
imp 9253 6
imp 9254 6
imp 9244 9255
imp 9256 6
imp 9257 6
all 9258
imp 9259 6
= 4516 4
imp 9261 6
all 9262
imp 9263 6
imp 9264 85
= 315 440
imp 9266 6
all 9267
imp 9268 6
= 321 324
imp 4560 399
imp 9271 6
imp 9272 6
imp 9270 9273
imp 9274 6
imp 9275 6
all 9276
imp 9277 6
imp 9278 6
all 9279
imp 9280 6
imp 9281 6
all 9282
imp 9283 6
imp 9284 6
all 9285
imp 9286 6
imp 9269 9287
imp 9288 6
imp 9265 9289
imp 9290 6
imp 9291 422
imp 9292 6
imp 9293 6
imp 9260 9294
imp 9295 6
imp 9296 6
all 9297
imp 9298 6
imp 9299 6
all 9300
imp 9301 6
imp 9302 5321
imp 9303 6
imp 9304 6
all 9305
imp 9306 6
imp 9307 6
all 9308
imp 9309 6
imp 9310 482
imp 9311 6
imp 9312 6
imp 76 9313
imp 9314 6
imp 9315 6
all 9316
imp 9317 6
imp 9318 6
all 9319
imp 9320 6
imp 5222 9321
all 9322
imp 9323 6
imp 9184 9324
imp 9325 6
imp 9326 6
imp 29 9327
imp 9328 6
imp 9329 6
all 9330
imp 9331 6
imp 9332 6
all 9333
imp 9334 6
= 3 5205
imp 9336 6
all 9337
imp 9338 6
+ 5210 0
= 20 9340
imp 9341 6
all 9342
imp 9343 6
imp 9344 6
imp 9339 9345
imp 9346 6
imp 9302 3959
imp 9348 6
imp 9349 6
all 9350
imp 9351 6
imp 9352 6
all 9353
imp 9354 6
imp 9355 482
imp 9356 6
imp 9357 6
imp 76 9358
imp 9359 6
imp 9360 6
all 9361
imp 9362 6
imp 9363 6
all 9364
imp 9365 6
imp 5222 9366
all 9367
imp 9368 6
imp 9347 9369
imp 9370 6
imp 9371 6
imp 29 9372
imp 9373 6
imp 9374 6
all 9375
imp 9376 6
imp 9377 6
all 9378
imp 9379 6
= 5438 697
imp 9381 6
all 9382
imp 9383 6
imp 9384 85
+ 697 2
= 9386 332
imp 9387 6
all 9388
imp 9389 6
+ 520 58
= 9391 183
= 57 93
imp 9393 6
all 9394
imp 9395 6
imp 9396 148
all 9397
all 9398
= 192 5205
imp 9400 6
all 9401
imp 9402 6
+ 5210 60
= 20 9404
imp 9405 6
all 9406
imp 9407 6
imp 9408 6
imp 9403 9409
imp 9410 6
imp 9411 6
imp 9399 9412
imp 9413 6
imp 9414 6
imp 108 9415
imp 9416 6
imp 9417 6
all 9418
imp 9419 6
imp 9420 6
all 9421
imp 9422 6
imp 9423 263
imp 9424 6
imp 9425 6
imp 5482 9426
imp 9427 6
imp 9428 6
imp 9392 9429
imp 9430 6
imp 9431 6
all 9432
imp 9433 6
imp 9434 6
all 9435
imp 9436 6
imp 9437 6
all 9438
imp 9439 6
imp 9440 6
all 9441
imp 9442 6
imp 9390 9443
imp 9444 6
imp 9385 9445
imp 9446 6
= 697 288
imp 9448 6
all 9449
imp 9450 6
imp 9451 293
imp 9451 6
imp 9453 296
imp 9454 6
imp 9452 9455
imp 9456 6
imp 9457 6
imp 9447 9458
imp 9459 6
imp 9460 6
all 9461
imp 9462 6
* 369 324
s 9464
= 50 9465
imp 9466 6
all 9467
imp 9468 6
* 2 9465
+ 9470 13
= 183 9471
imp 9472 6
all 9473
imp 9474 6
imp 9475 6
imp 9469 9476
imp 9477 6
imp 9478 714
imp 9479 6
imp 9480 6
imp 9463 9481
imp 9482 6
imp 9483 6
all 9484
imp 9485 6
imp 9486 6
all 9487
imp 9488 6
* 369 332
s 9490
= 50 9491
imp 9492 6
all 9493
imp 9494 6
* 2 9491
+ 9496 13
= 93 9497
imp 9498 6
all 9499
imp 9500 6
imp 9501 6
imp 9495 9502
imp 9503 6
imp 9504 422
imp 9505 6
imp 9506 6
imp 9463 9507
imp 9508 6
imp 9509 6
all 9510
imp 9511 6
imp 9512 6
all 9513
imp 9514 6
+ 369 2
= 9516 11
imp 9517 6
all 9518
imp 9519 6
imp 9520 85
= 12 368
imp 9522 6
all 9523
imp 9524 6
= 762 80
= 153 980
imp 9527 6
all 9528
imp 9529 6
+ 985 67
= 20 9531
imp 9532 6
all 9533
imp 9534 6
imp 9535 6
imp 9530 9536
imp 9537 6
imp 9538 6
imp 978 9539
imp 9540 6
imp 9541 6
imp 108 9542
imp 9543 6
imp 9544 6
all 9545
imp 9546 6
imp 9547 6
all 9548
imp 9549 6
imp 9550 835
imp 9551 6
imp 9552 6
imp 9526 9553
imp 9554 6
imp 9555 6
all 9556
imp 9557 6
imp 9558 6
all 9559
imp 9560 6
imp 9561 6
all 9562
imp 9563 6
imp 9564 6
all 9565
imp 9566 6
imp 9525 9567
imp 9568 6
imp 9521 9569
imp 9570 6
imp 9571 451
imp 9572 6
imp 9573 6
imp 9463 9574
imp 9575 6
imp 9576 6
all 9577
imp 9578 6
imp 9579 6
all 9580
imp 9581 6
* 80 2
+ 869 9583
= 868 9584
imp 9582 9585
imp 9515 9586
imp 9489 9587
imp 9380 9588
imp 9335 9589
imp 9172 9590
imp 9103 9591
all 9592
all 9593
all 9594
all 9595
= 573 77
imp 9597 6
all 9598
imp 9599 6
= 1626 93
imp 9601 6
all 9602
imp 9603 6
= 57 6984
imp 9605 6
all 9606
imp 9607 6
+ 6989 20
= 3441 9609
imp 9610 6
all 9611
imp 9612 6
imp 9613 6
imp 9608 9614
imp 9615 6
imp 9616 1760
imp 9617 6
imp 9618 6
all 9619
imp 9620 6
imp 9621 6
all 9622
imp 9623 6
imp 9624 482
imp 9625 6
imp 9626 6
imp 76 9627
imp 9628 6
imp 9629 6
all 9630
imp 9631 6
imp 9632 6
all 9633
imp 9634 6
imp 1649 9635
all 9636
imp 9637 6
imp 1645 9638
imp 9639 6
imp 9640 6
imp 29 9641
imp 9642 6
imp 9643 6
all 9644
imp 9645 6
imp 9646 6
all 9647
imp 9648 6
imp 1805 8717
imp 9650 6
imp 9651 6
imp 29 9652
imp 9653 6
imp 9654 6
all 9655
imp 9656 6
imp 9657 6
all 9658
imp 9659 6
imp 9660 1853
imp 9649 9661
imp 9604 9662
all 9663
all 9664
all 9665
= 31 335
imp 9667 6
all 9668
imp 9669 6
+ 340 4
= 20 9671
imp 9672 6
all 9673
imp 9674 6
imp 9675 6
imp 9670 9676
imp 9677 6
= 5862 93
imp 9679 6
all 9680
imp 9681 6
imp 9682 85
+ 93 2
= 9684 943
imp 9685 6
all 9686
imp 9687 6
+ 154 58
= 9689 3000
= 192 2622
imp 9691 6
all 9692
imp 9693 6
+ 2627 60
= 20 9695
imp 9696 6
all 9697
imp 9698 6
imp 9699 6
imp 9694 9700
imp 9701 6
imp 9702 6
imp 2618 9703
imp 9704 6
imp 9705 6
imp 108 9706
imp 9707 6
imp 9708 6
all 9709
imp 9710 6
imp 9711 6
all 9712
imp 9713 6
imp 9714 263
imp 9715 6
imp 9716 6
imp 5908 9717
imp 9718 6
imp 9719 6
imp 9690 9720
imp 9721 6
imp 9722 6
all 9723
imp 9724 6
imp 9725 6
all 9726
imp 9727 6
imp 9728 6
all 9729
imp 9730 6
imp 9731 6
all 9732
imp 9733 6
imp 9688 9734
imp 9735 6
imp 9683 9736
imp 9737 6
= 93 288
imp 9739 6
all 9740
imp 9741 6
imp 9742 293
imp 9742 6
imp 9744 296
imp 9745 6
imp 9743 9746
imp 9747 6
imp 9748 6
imp 9738 9749
imp 9750 6
imp 9751 6
all 9752
imp 9753 6
= 5438 4
imp 9755 6
all 9756
imp 9757 6
imp 9758 85
= 315 332
imp 9760 6
all 9761
imp 9762 6
= 321 183
imp 5482 399
imp 9765 6
imp 9766 6
imp 9764 9767
imp 9768 6
imp 9769 6
all 9770
imp 9771 6
imp 9772 6
all 9773
imp 9774 6
imp 9775 6
all 9776
imp 9777 6
imp 9778 6
all 9779
imp 9780 6
imp 9763 9781
imp 9782 6
imp 9759 9783
imp 9784 6
imp 9785 422
imp 9786 6
imp 9787 6
imp 9754 9788
imp 9789 6
imp 9790 6
all 9791
imp 9792 6
imp 9793 6
all 9794
imp 9795 6
imp 9796 5960
imp 9797 6
imp 9798 6
all 9799
imp 9800 6
imp 9801 6
all 9802
imp 9803 6
imp 9804 482
imp 9805 6
imp 9806 6
imp 76 9807
imp 9808 6
imp 9809 6
all 9810
imp 9811 6
imp 9812 6
all 9813
imp 9814 6
imp 5861 9815
all 9816
imp 9817 6
imp 9678 9818
imp 9819 6
imp 9820 6
imp 29 9821
imp 9822 6
imp 9823 6
all 9824
imp 9825 6
imp 9826 6
all 9827
imp 9828 6
= 3 335
imp 9830 6
all 9831
imp 9832 6
+ 340 0
= 20 9834
imp 9835 6
all 9836
imp 9837 6
imp 9838 6
imp 9833 9839
imp 9840 6
imp 9796 4386
imp 9842 6
imp 9843 6
all 9844
imp 9845 6
imp 9846 6
all 9847
imp 9848 6
imp 9849 482
imp 9850 6
imp 9851 6
imp 76 9852
imp 9853 6
imp 9854 6
all 9855
imp 9856 6
imp 9857 6
all 9858
imp 9859 6
imp 5861 9860
all 9861
imp 9862 6
imp 9841 9863
imp 9864 6
imp 9865 6
imp 29 9866
imp 9867 6
imp 9868 6
all 9869
imp 9870 6
imp 9871 6
all 9872
imp 9873 6
= 2600 307
imp 9875 6
all 9876
imp 9877 6
imp 9878 85
+ 307 2
= 9880 93
imp 9881 6
all 9882
imp 9883 6
+ 322 58
= 9885 154
= 192 335
imp 9887 6
all 9888
imp 9889 6
+ 340 60
= 20 9891
imp 9892 6
all 9893
imp 9894 6
imp 9895 6
imp 9890 9896
imp 9897 6
imp 9898 6
imp 331 9899
imp 9900 6
imp 9901 6
imp 108 9902
imp 9903 6
imp 9904 6
all 9905
imp 9906 6
imp 9907 6
all 9908
imp 9909 6
imp 9910 263
imp 9911 6
imp 9912 6
imp 2647 9913
imp 9914 6
imp 9915 6
imp 9886 9916
imp 9917 6
imp 9918 6
all 9919
imp 9920 6
imp 9921 6
all 9922
imp 9923 6
imp 9924 6
all 9925
imp 9926 6
imp 9927 6
all 9928
imp 9929 6
imp 9884 9930
imp 9931 6
imp 9879 9932
imp 9933 6
= 307 288
imp 9935 6
all 9936
imp 9937 6
imp 9938 293
imp 9938 6
imp 9940 296
imp 9941 6
imp 9939 9942
imp 9943 6
imp 9944 6
imp 9934 9945
imp 9946 6
imp 9947 6
all 9948
imp 9949 6
* 771 183
s 9951
= 50 9952
imp 9953 6
all 9954
imp 9955 6
* 2 9952
+ 9957 13
= 154 9958
imp 9959 6
all 9960
imp 9961 6
imp 9962 6
imp 9956 9963
imp 9964 6
imp 9965 714
imp 9966 6
imp 9967 6
imp 9950 9968
imp 9969 6
imp 9970 6
all 9971
imp 9972 6
imp 9973 6
all 9974
imp 9975 6
* 771 93
s 9977
= 50 9978
imp 9979 6
all 9980
imp 9981 6
* 2 9978
+ 9983 13
= 324 9984
imp 9985 6
all 9986
imp 9987 6
imp 9988 6
imp 9982 9989
imp 9990 6
imp 9991 422
imp 9992 6
imp 9993 6
imp 9950 9994
imp 9995 6
imp 9996 6
all 9997
imp 9998 6
imp 9999 6
all 10000
imp 10001 6
+ 771 2
= 10003 11
imp 10004 6
all 10005
imp 10006 6
imp 10007 85
= 12 697
imp 10009 6
all 10010
imp 10011 6
= 762 520
= 153 5205
imp 10014 6
all 10015
imp 10016 6
+ 5210 67
= 20 10018
imp 10019 6
all 10020
imp 10021 6
imp 10022 6
imp 10017 10023
imp 10024 6
imp 10025 6
imp 9399 10026
imp 10027 6
imp 10028 6
imp 108 10029
imp 10030 6
imp 10031 6
all 10032
imp 10033 6
imp 10034 6
all 10035
imp 10036 6
imp 10037 835
imp 10038 6
imp 10039 6
imp 10013 10040
imp 10041 6
imp 10042 6
all 10043
imp 10044 6
imp 10045 6
all 10046
imp 10047 6
imp 10048 6
all 10049
imp 10050 6
imp 10051 6
all 10052
imp 10053 6
imp 10012 10054
imp 10055 6
imp 10008 10056
imp 10057 6
imp 10058 451
imp 10059 6
imp 10060 6
imp 9950 10061
imp 10062 6
imp 10063 6
all 10064
imp 10065 6
imp 10066 6
all 10067
imp 10068 6
imp 10069 2355
imp 10002 10070
imp 9976 10071
imp 9874 10072
imp 9829 10073
imp 9666 10074
imp 9600 10075
all 10076
all 10077
all 10078
all 10079
all 10080
= 31 440
imp 10082 6
all 10083
imp 10084 6
= 1626 324
imp 10086 6
all 10087
imp 10088 6
* 152 3441
s 10090
= 57 10091
imp 10092 6
all 10093
imp 10094 6
* 2 10091
+ 10096 20
= 3872 10097
imp 10098 6
all 10099
imp 10100 6
imp 10101 6
imp 10095 10102
imp 10103 6
imp 10104 1760
imp 10105 6
imp 10106 6
all 10107
imp 10108 6
imp 10109 6
all 10110
imp 10111 6
imp 10112 482
imp 10113 6
imp 10114 6
imp 76 10115
imp 10116 6
imp 10117 6
all 10118
imp 10119 6
imp 10120 6
all 10121
imp 10122 6
imp 1649 10123
all 10124
imp 10125 6
imp 1645 10126
imp 10127 6
imp 10128 6
imp 29 10129
imp 10130 6
imp 10131 6
all 10132
imp 10133 6
imp 10134 6
all 10135
imp 10136 6
imp 1805 9141
imp 10138 6
imp 10139 6
imp 29 10140
imp 10141 6
imp 10142 6
all 10143
imp 10144 6
imp 10145 6
all 10146
imp 10147 6
imp 10148 1853
imp 10137 10149
imp 10089 10150
all 10151
all 10152
all 10153
= 31 195
imp 10155 6
all 10156
imp 10157 6
+ 200 4
= 20 10159
imp 10160 6
all 10161
imp 10162 6
imp 10163 6
imp 10158 10164
imp 10165 6
= 50 324
imp 10167 6
all 10168
imp 10169 6
+ 3008 2
= 10171 520
imp 10172 6
all 10173
imp 10174 6
imp 10175 85
= 1885 2611
imp 10177 6
all 10178
imp 10179 6
= 1890 3441
v n38
= 57 10182
imp 10183 6
all 10184
imp 10185 6
imp 10186 148
all 10187
all 10188
s 5234
* 10190 13
s 10191
= 153 10192
imp 10193 6
all 10194
imp 10195 6
* 2 10192
+ 10197 67
= 20 10198
imp 10199 6
all 10200
imp 10201 6
imp 10202 6
imp 10196 10203
imp 10204 6
imp 10205 6
imp 10189 10206
imp 10207 6
imp 10208 6
imp 108 10209
imp 10210 6
imp 10211 6
all 10212
imp 10213 6
imp 10214 6
all 10215
imp 10216 6
imp 10217 1963
imp 10218 6
imp 10219 6
imp 10181 10220
imp 10221 6
imp 10222 6
all 10223
imp 10224 6
imp 10225 6
all 10226
imp 10227 6
imp 10228 6
all 10229
imp 10230 6
imp 10231 6
all 10232
imp 10233 6
imp 10180 10234
imp 10235 6
imp 10176 10236
imp 10237 6
imp 10238 1995
imp 10239 6
imp 10240 6
all 10241
imp 10242 6
imp 10243 2034
imp 10244 6
imp 10245 6
all 10246
imp 10247 6
imp 10248 6
all 10249
imp 10250 6
imp 10251 6355
imp 10252 6
imp 10253 6
all 10254
imp 10255 6
imp 10256 6
all 10257
imp 10258 6
imp 10259 482
imp 10260 6
imp 10261 6
imp 76 10262
imp 10263 6
imp 10264 6
all 10265
imp 10266 6
imp 10267 6
all 10268
imp 10269 6
imp 10170 10270
all 10271
imp 10272 6
imp 10166 10273
imp 10274 6
imp 10275 6
imp 29 10276
imp 10277 6
imp 10278 6
all 10279
imp 10280 6
imp 10281 6
all 10282
imp 10283 6
= 3 195
imp 10285 6
all 10286
imp 10287 6
+ 200 0
= 20 10289
imp 10290 6
all 10291
imp 10292 6
imp 10293 6
imp 10288 10294
imp 10295 6
imp 10251 5321
imp 10297 6
imp 10298 6
all 10299
imp 10300 6
imp 10301 6
all 10302
imp 10303 6
imp 10304 482
imp 10305 6
imp 10306 6
imp 76 10307
imp 10308 6
imp 10309 6
all 10310
imp 10311 6
imp 10312 6
all 10313
imp 10314 6
imp 10170 10315
all 10316
imp 10317 6
imp 10296 10318
imp 10319 6
imp 10320 6
imp 29 10321
imp 10322 6
imp 10323 6
all 10324
imp 10325 6
imp 10326 6
all 10327
imp 10328 6
= 921 320
imp 10330 6
all 10331
imp 10332 6
imp 10333 85
= 2127 324
imp 10335 6
all 10336
imp 10337 6
= 2132 933
imp 971 2195
imp 10340 6
imp 10341 6
imp 10339 10342
imp 10343 6
imp 10344 6
all 10345
imp 10346 6
imp 10347 6
all 10348
imp 10349 6
imp 10350 6
all 10351
imp 10352 6
imp 10353 6
all 10354
imp 10355 6
imp 10338 10356
imp 10357 6
imp 10334 10358
imp 10359 6
imp 10360 2227
imp 10361 6
imp 10362 6
all 10363
imp 10364 6
* 2233 154
s 10366
= 50 10367
imp 10368 6
all 10369
imp 10370 6
* 2 10367
+ 10372 13
= 933 10373
imp 10374 6
all 10375
imp 10376 6
imp 10377 6
imp 10371 10378
imp 10379 6
imp 10380 714
imp 10381 6
imp 10382 6
imp 10365 10383
imp 10384 6
imp 10385 6
all 10386
imp 10387 6
imp 10388 6
all 10389
imp 10390 6
* 2233 324
s 10392
= 50 10393
imp 10394 6
all 10395
imp 10396 6
* 2 10393
+ 10398 13
= 183 10399
imp 10400 6
all 10401
imp 10402 6
imp 10403 6
imp 10397 10404
imp 10405 6
imp 10406 422
imp 10407 6
imp 10408 6
imp 10365 10409
imp 10410 6
imp 10411 6
all 10412
imp 10413 6
imp 10414 6
all 10415
imp 10416 6
imp 10365 2344
imp 10418 6
imp 10419 6
all 10420
imp 10421 6
imp 10422 6
all 10423
imp 10424 6
imp 10425 2355
imp 10417 10426
imp 10391 10427
imp 10329 10428
imp 10284 10429
imp 10154 10430
imp 10085 10431
all 10432
all 10433
all 10434
all 10435
all 10436
all 10437
* 152 3872
s 10439
= 57 10440
imp 10441 6
all 10442
imp 10443 6
* 2 10440
+ 10445 20
= 4299 10446
imp 10447 6
all 10448
imp 10449 6
imp 10450 6
imp 10444 10451
imp 10452 6
imp 10453 1760
imp 10454 6
imp 10455 6
all 10456
imp 10457 6
imp 10458 6
all 10459
imp 10460 6
imp 10461 482
imp 10462 6
imp 10463 6
imp 76 10464
imp 10465 6
imp 10466 6
all 10467
imp 10468 6
imp 10469 6
all 10470
imp 10471 6
imp 1649 10472
all 10473
imp 10474 6
imp 1645 10475
imp 10476 6
imp 10477 6
imp 29 10478
imp 10479 6
imp 10480 6
all 10481
imp 10482 6
imp 10483 6
all 10484
imp 10485 6
imp 1805 9638
imp 10487 6
imp 10488 6
imp 29 10489
imp 10490 6
imp 10491 6
all 10492
imp 10493 6
imp 10494 6
all 10495
imp 10496 6
imp 10497 1853
imp 10486 10498
imp 1630 10499
all 10500
all 10501
all 10502
imp 2042 6698
imp 10504 6
imp 10505 6
all 10506
imp 10507 6
imp 10508 6
all 10509
imp 10510 6
imp 10511 482
imp 10512 6
imp 10513 6
imp 76 10514
imp 10515 6
imp 10516 6
all 10517
imp 10518 6
imp 10519 6
all 10520
imp 10521 6
imp 1878 10522
all 10523
imp 10524 6
imp 1874 10525
imp 10526 6
imp 10527 6
imp 29 10528
imp 10529 6
imp 10530 6
all 10531
imp 10532 6
imp 10533 6
all 10534
imp 10535 6
imp 2042 5960
imp 10537 6
imp 10538 6
all 10539
imp 10540 6
imp 10541 6
all 10542
imp 10543 6
imp 10544 482
imp 10545 6
imp 10546 6
imp 76 10547
imp 10548 6
imp 10549 6
all 10550
imp 10551 6
imp 10552 6
all 10553
imp 10554 6
imp 1878 10555
all 10556
imp 10557 6
imp 2087 10558
imp 10559 6
imp 10560 6
imp 29 10561
imp 10562 6
imp 10563 6
all 10564
imp 10565 6
imp 10566 6
all 10567
imp 10568 6
* 2233 933
s 10570
= 50 10571
imp 10572 6
all 10573
imp 10574 6
* 2 10571
+ 10576 13
= 109 10577
imp 10578 6
all 10579
imp 10580 6
imp 10581 6
imp 10575 10582
imp 10583 6
imp 10584 714
imp 10585 6
imp 10586 6
imp 2232 10587
imp 10588 6
imp 10589 6
all 10590
imp 10591 6
imp 10592 6
all 10593
imp 10594 6
* 2233 183
s 10596
= 50 10597
imp 10598 6
all 10599
imp 10600 6
* 2 10597
+ 10602 13
= 154 10603
imp 10604 6
all 10605
imp 10606 6
imp 10607 6
imp 10601 10608
imp 10609 6
imp 10610 422
imp 10611 6
imp 10612 6
imp 2232 10613
imp 10614 6
imp 10615 6
all 10616
imp 10617 6
imp 10618 6
all 10619
imp 10620 6
imp 10621 2356
imp 10595 10622
imp 10569 10623
imp 10536 10624
imp 10503 10625
imp 1625 10626
all 10627
all 10628
all 10629
all 10630
all 10631
all 10632
all 10633
* 152 4299
s 10635
= 57 10636
imp 10637 6
all 10638
imp 10639 6
* 2 10636
+ 10641 20
= 5234 10642
imp 10643 6
all 10644
imp 10645 6
imp 10646 6
imp 10640 10647
imp 10648 6
imp 10649 1760
imp 10650 6
imp 10651 6
all 10652
imp 10653 6
imp 10654 6
all 10655
imp 10656 6
imp 10657 482
imp 10658 6
imp 10659 6
imp 76 10660
imp 10661 6
imp 10662 6
all 10663
imp 10664 6
imp 10665 6
all 10666
imp 10667 6
imp 1649 10668
all 10669
imp 10670 6
imp 1645 10671
imp 10672 6
imp 10673 6
imp 29 10674
imp 10675 6
imp 10676 6
all 10677
imp 10678 6
imp 10679 6
all 10680
imp 10681 6
= 3872 1810
imp 10683 6
all 10684
imp 10685 6
imp 10686 6
imp 1809 10687
imp 10688 6
imp 10689 1760
imp 10690 6
imp 10691 6
all 10692
imp 10693 6
imp 10694 6
all 10695
imp 10696 6
imp 10697 482
imp 10698 6
imp 10699 6
imp 76 10700
imp 10701 6
imp 10702 6
all 10703
imp 10704 6
imp 10705 6
all 10706
imp 10707 6
imp 1649 10708
all 10709
imp 10710 6
imp 1805 10711
imp 10712 6
imp 10713 6
imp 29 10714
imp 10715 6
imp 10716 6
all 10717
imp 10718 6
imp 10719 6
all 10720
imp 10721 6
imp 10722 1853
imp 10682 10723
imp 1630 10724
all 10725
all 10726
all 10727
imp 2042 7000
imp 10729 6
imp 10730 6
all 10731
imp 10732 6
imp 10733 6
all 10734
imp 10735 6
imp 10736 482
imp 10737 6
imp 10738 6
imp 76 10739
imp 10740 6
imp 10741 6
all 10742
imp 10743 6
imp 10744 6
all 10745
imp 10746 6
imp 1878 10747
all 10748
imp 10749 6
imp 1874 10750
imp 10751 6
imp 10752 6
imp 29 10753
imp 10754 6
imp 10755 6
all 10756
imp 10757 6
imp 10758 6
all 10759
imp 10760 6
= 935 1446
imp 10762 6
all 10763
imp 10764 6
imp 10765 6
imp 1444 10766
imp 10767 6
imp 10768 451
imp 10769 6
imp 10770 6
imp 2042 10771
imp 10772 6
imp 10773 6
all 10774
imp 10775 6
imp 10776 6
all 10777
imp 10778 6
imp 10779 482
imp 10780 6
imp 10781 6
imp 76 10782
imp 10783 6
imp 10784 6
all 10785
imp 10786 6
imp 10787 6
all 10788
imp 10789 6
imp 1878 10790
all 10791
imp 10792 6
imp 2087 10793
imp 10794 6
imp 10795 6
imp 29 10796
imp 10797 6
imp 10798 6
all 10799
imp 10800 6
imp 10801 6
all 10802
imp 10803 6
* 2233 109
s 10805
= 50 10806
imp 10807 6
all 10808
imp 10809 6
* 2 10806
+ 10811 13
= 2619 10812
imp 10813 6
all 10814
imp 10815 6
imp 10816 6
imp 10810 10817
imp 10818 6
imp 10819 714
imp 10820 6
imp 10821 6
imp 2232 10822
imp 10823 6
imp 10824 6
all 10825
imp 10826 6
imp 10827 6
all 10828
imp 10829 6
= 933 2267
imp 10831 6
all 10832
imp 10833 6
imp 10834 6
imp 2265 10835
imp 10836 6
imp 10837 422
imp 10838 6
imp 10839 6
imp 2232 10840
imp 10841 6
imp 10842 6
all 10843
imp 10844 6
imp 10845 6
all 10846
imp 10847 6
imp 10848 2356
imp 10830 10849
imp 10804 10850
imp 10761 10851
imp 10728 10852
imp 1625 10853
all 10854
all 10855
all 10856
all 10857
all 10858
all 10859
all 10860
all 10861
* 152 5234
s 10863
= 57 10864
imp 10865 6
all 10866
imp 10867 6
* 2 10864
+ 10869 20
= 5873 10870
imp 10871 6
all 10872
imp 10873 6
imp 10874 6
imp 10868 10875
imp 10876 6
imp 10877 1760
imp 10878 6
imp 10879 6
all 10880
imp 10881 6
imp 10882 6
all 10883
imp 10884 6
imp 10885 482
imp 10886 6
imp 10887 6
imp 76 10888
imp 10889 6
imp 10890 6
all 10891
imp 10892 6
imp 10893 6
all 10894
imp 10895 6
imp 1649 10896
all 10897
imp 10898 6
imp 1645 10899
imp 10900 6
imp 10901 6
imp 29 10902
imp 10903 6
imp 10904 6
all 10905
imp 10906 6
imp 10907 6
all 10908
imp 10909 6
imp 10910 1854
imp 1630 10911
all 10912
all 10913
all 10914
= 50 10091
imp 10916 6
all 10917
imp 10918 6
+ 10096 13
= 3872 10920
imp 10921 6
all 10922
imp 10923 6
imp 10924 6
imp 10919 10925
imp 10926 6
imp 10927 451
imp 10928 6
imp 10929 6
imp 2042 10930
imp 10931 6
imp 10932 6
all 10933
imp 10934 6
imp 10935 6
all 10936
imp 10937 6
imp 10938 482
imp 10939 6
imp 10940 6
imp 76 10941
imp 10942 6
imp 10943 6
all 10944
imp 10945 6
imp 10946 6
all 10947
imp 10948 6
imp 1878 10949
all 10950
imp 10951 6
imp 1874 10952
imp 10953 6
imp 10954 6
imp 29 10955
imp 10956 6
imp 10957 6
all 10958
imp 10959 6
imp 10960 6
all 10961
imp 10962 6
* 2233 2619
s 10964
= 50 10965
imp 10966 6
all 10967
imp 10968 6
* 2 10965
+ 10970 13
= 943 10971
imp 10972 6
all 10973
imp 10974 6
imp 10975 6
imp 10969 10976
imp 10977 6
imp 10978 714
imp 10979 6
imp 10980 6
imp 2232 10981
imp 10982 6
imp 10983 6
all 10984
imp 10985 6
imp 10986 6
all 10987
imp 10988 6
imp 10989 2357
imp 2120 10990
imp 10963 10991
imp 10915 10992
imp 1625 10993
all 10994
all 10995
all 10996
all 10997
all 10998
all 10999
all 11000
all 11001
all 11002
= 10182 1654
imp 11004 6
all 11005
imp 11006 6
imp 11007 6
imp 1653 11008
imp 11009 6
imp 11010 1760
imp 11011 6
imp 11012 6
all 11013
imp 11014 6
imp 11015 6
all 11016
imp 11017 6
imp 11018 482
imp 11019 6
imp 11020 6
imp 76 11021
imp 11022 6
imp 11023 6
all 11024
imp 11025 6
imp 11026 6
all 11027
imp 11028 6
imp 1649 11029
all 11030
imp 11031 6
imp 1645 11032
imp 11033 6
imp 11034 6
imp 29 11035
imp 11036 6
imp 11037 6
all 11038
imp 11039 6
imp 11040 6
all 11041
imp 11042 6
imp 11043 1854
imp 1630 11044
all 11045
all 11046
all 11047
= 4299 1383
imp 11049 6
all 11050
imp 11051 6
imp 11052 6
imp 1381 11053
imp 11054 6
imp 11055 451
imp 11056 6
imp 11057 6
imp 2042 11058
imp 11059 6
imp 11060 6
all 11061
imp 11062 6
imp 11063 6
all 11064
imp 11065 6
imp 11066 482
imp 11067 6
imp 11068 6
imp 76 11069
imp 11070 6
imp 11071 6
all 11072
imp 11073 6
imp 11074 6
all 11075
imp 11076 6
imp 1878 11077
all 11078
imp 11079 6
imp 1874 11080
imp 11081 6
imp 11082 6
imp 29 11083
imp 11084 6
imp 11085 6
all 11086
imp 11087 6
imp 11088 6
all 11089
imp 11090 6
= 2611 2241
imp 11092 6
all 11093
imp 11094 6
imp 11095 6
imp 2239 11096
imp 11097 6
imp 11098 714
imp 11099 6
imp 11100 6
imp 2232 11101
imp 11102 6
imp 11103 6
all 11104
imp 11105 6
imp 11106 6
all 11107
imp 11108 6
imp 11109 2357
imp 2120 11110
imp 11091 11111
imp 11048 11112
imp 1625 11113
all 11114
all 11115
all 11116
all 11117
all 11118
all 11119
all 11120
all 11121
all 11122
all 11123
mp 2374 7301 7301
spec 2373 80 11125
spec 11124 307 11126
spec 11003 697 11127
spec 10862 368 11128
spec 10634 51 11129
spec 10438 67 11130
spec 10081 32 11131
spec 9596 60 11132
spec 9099 58 11133
spec 8675 20 11134
spec 8212 13 11135
spec 7748 2 11136
mp 4713 11137 7301
mp 7412 11138 7301
mp 4802 11139 7301
mp 4847 11140 7301
mp 4909 11141 7301
mp 4935 11142 7301
mp 4943 11143 7301
intro 11144
intro 11145
intro 11146
intro 11147
intro 11148
intro 11149
gen 11150
gen 11151
gen 11152
gen 11153
gen 11154
gen 11155
mp 4958 7309 11156
spec 4709 60 11157
spec 4258 58 11158
spec 3827 20 11159
spec 3397 13 11160
spec 2960 2 11161
mp 2845 11162 7301
mp 2757 11163 7301
mp 2571 11164 7301
mp 2526 11165 7301
mp 2463 11166 7301
intro 11167
intro 11168
intro 11169
intro 11170
intro 11171
intro 11172
gen 11173
gen 11174
gen 11175
gen 11176
gen 11177
gen 11178
gen 11179
gen 11180
gen 11181
gen 11182
gen 11183
intro 11184
intro 11185
intro 11186
intro 7301
mp 2375 11187 11188
intro 11189
mp 1621 11190 11188"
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
